import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s2722759 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13087703092) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957384) (lf 100949364644900102929432590) (lf 7315628093)) (node (node (lf 95118293082253) (lf 15301697636) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766673) (lf 136904298930329) (lf 3522841)) (node (lf 3691192343) (lf 4362575901) (lf 59930162274341) (lf 3424613)) (node (lf 123705863938201) (lf 811075) (lf 69826572574767) (lf 15771828248))) (node (node (node (lf 2483200005) (lf 12214689846) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 7583965261) (lf 140204578693311)) (node (node (lf 10035389073414974177288) (lf 16644964464) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12550840499) (lf 6241755165) (lf 3260715)) (node (lf 1261021641035644936) (lf 69823350956091) (lf 131407277777095) (lf 3482023)) (node (lf 1351843) (lf 6912794631) (lf 62129856946225) (lf 131951865233436))) (node (node (node (lf 1543626759) (lf 1753155) (lf 1543626759) (lf 1543626759)) (lf 7449485359) (lf 1794259) (lf 141303419248833)) (node (lf 12013723795) (lf 103366241173668) (lf 8523604047) (lf 3506487)) (node (lf 3959660571) (lf 140200686117047) (lf 132506789388457) (lf 3359103)) (node (lf 125905692565637) (lf 1679555) (lf 9445818464107209818288) (lf 15033172003))) (node (node (node (lf 1677795333) (lf 15034138720) (lf 1677795333) (lf 1677795333)) (lf 62126769446959) (lf 118211661586583) (lf 3457285)) (node (lf 12147925139) (lf 855784546461073558) (lf 193520556818512) (lf 3244363)) (node (lf 6936696433977169445004) (lf 106115691421857) (lf 62129722662957) (lf 16644177936)) (node (lf 127005875364007) (lf 15906513101) (lf 141303956185305) (lf 12215189558)))) (node (node (node (node (lf 1597573) (lf 126455917625396) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 14027448463) (lf 1711434935858593852)) (node (node (lf 112711552966797) (lf 139653278580836) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607913) (lf 16846135515) (lf 3522845)) (node (lf 100615582834835) (lf 106115557187765) (lf 130307497681093) (lf 3359079)) (node (lf 106113677861009) (lf 1859779) (lf 132507192058063) (lf 10469269532))) (node (node (node (lf 10000343173) (lf 139650191573046) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 7583965201) (lf 1153061709118423230)) (node (lf 7674638247921714299016) (lf 12550824083) (lf 14832853149) (lf 3211569)) (node (lf 153933305774088) (lf 4362592303) (lf 1071984270166999238) (lf 3391859)) (node (lf 1351717) (lf 127008023044231) (lf 13577312605488510795824) (lf 1376419))) (node (node (node (lf 10134560903) (lf 15301640259) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 14698569875) (lf 1157561459784024256)) (node (lf 29138736029715) (lf 103366241058964) (lf 140202833862871) (lf 3408193)) (node (lf 120407060603027) (lf 864796144299327662) (lf 1080992019110461608) (lf 3473791)) (node (lf 8412526040113556504708) (lf 1925327) (lf 1007699) (lf 15435874339))) (node (node (node (lf 92919001325703) (lf 1925334) (lf 92919001325703) (lf 92919001325703)) (lf 11215908654132681342992) (lf 972895731106496662) (lf 3244301)) (node (lf 99516071190661) (lf 16845889723) (lf 123709890961617) (lf 3457359)) (node (lf 4228079639) (lf 106115557105825) (lf 7315693613) (lf 10939990040)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 16712007896) (lf 1753256)))) (node (node (node (node (lf 1335443) (lf 139650057355316) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 16040845519) (lf 1720444884832075838)) (node (node (lf 3154255887) (lf 16644882534) (lf 3154255887) (lf 3154255887)) (lf 8855301943827497320592) (lf 16846119067) (lf 3178789)) (node (lf 118209782161559) (lf 106115557138589) (lf 1044961022799544484) (lf 3506535)) (node (lf 864779649611399312) (lf 11953940561512599404548) (lf 140203773452495) (lf 100066027552796))) (node (node (node (lf 11074117765) (lf 123158187999296) (lf 11074117765) (lf 11074117765)) (lf 12684992653) (lf 132505178595473) (lf 141304358969569)) (node (lf 1204243) (lf 11363464594523139899412) (lf 1008927827197264028) (lf 3424565)) (node (lf 720660063086346376) (lf 8523341883) (lf 1071983720075411622) (lf 3219847)) (node (lf 10773348923200854310916) (lf 5436399685) (lf 132507192107185) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 1925187) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 120960776290500) (lf 3227907)) (node (lf 29139004465157) (lf 1396146124410372118) (lf 1008928926708973774) (lf 3522881)) (node (lf 51129237069845) (lf 1144019321196298414) (lf 1007723) (lf 10939924496)) (node (lf 10846928735012479320070) (lf 1679437) (lf 1666398938913718322) (lf 1925283))) (node (node (node (lf 92919001391241) (lf 125359358771296) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 16711885015) (lf 3358995)) (node (lf 10537312389) (lf 35738222026805) (lf 9445746397716005191888) (lf 3408225)) (node (lf 6375858191) (lf 1153027620231151776) (lf 132507057627309) (lf 105563317338136)) (node (lf 128104984289447) (lf 1695823) (lf 1007707) (lf 1376363)))) (node (node (node (node (lf 1409359877) (lf 14362787894) (lf 1409359877) (lf 1409359877)) (lf 3288703013) (lf 6510223439) (lf 141304358887647)) (node (node (lf 26939175854089) (lf 2031723) (lf 26939175854089) (lf 26939175854089)) (lf 3557187603) (lf 53332555816989) (lf 3227943)) (node (lf 963853893275631750) (lf 851282596235411612) (lf 1612349146651181094) (lf 3285391)) (node (lf 303139) (lf 15369543813) (lf 8855513644349823500462) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 15772155968) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 132506252353681) (lf 141304358772929)) (node (lf 10134659219) (lf 11363464594523139899412) (lf 69825498701903) (lf 3359031)) (node (lf 972865490711134344) (lf 8523341871) (lf 136905372803303) (lf 3441021)) (node (lf 99517145063557) (lf 180325276237832) (lf 141303419347121) (lf 1335363))) (node (node (node (lf 13356032135) (lf 2031683) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 120960776175764) (lf 3318163)) (node (lf 99516071190675) (lf 104465887019174) (lf 1585320401457348688) (lf 3408201)) (node (lf 10478164998020038557708) (lf 175926223028284) (lf 2056427) (lf 105562780467216)) (node (lf 127005338443943) (lf 7315496973) (lf 1859795) (lf 2031779))) (node (node (node (lf 9887797121271134789636) (lf 131956428636256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030849681) (lf 136903762043033) (lf 3408153)) (node (lf 1237015) (lf 35738221977645) (lf 6913040483) (lf 3514795)) (node (lf 1288081174635429902) (lf 1597507) (lf 1957999) (lf 123155503644696)) (node (lf 792726454291169416) (lf 6375989319) (lf 17114816731) (lf 17047027838))))) (node (node (node (node (node (lf 1106053) (lf 14362771508) (lf 1106053) (lf 1106053)) (lf 1044931881915941000) (lf 14027448519) (lf 208915397443676)) (node (node (lf 112710479126669) (lf 15772450916) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607917) (lf 1117015867454570648) (lf 3244315)) (node (lf 30238247673863) (lf 4094074925) (lf 1603340847750594628) (lf 3457381)) (node (lf 106113677893777) (lf 1614019) (lf 69826438291535) (lf 131951596797976))) (node (node (node (lf 4630814725) (lf 15772074038) (lf 4630814725) (lf 4630814725)) (lf 7315234829) (lf 62128917192781) (lf 140203773386943)) (node (node (lf 10035389090457605750792) (lf 139654083887216) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12148170899) (lf 12839366271999406604316) (lf 3309867)) (node (lf 153933305790484) (lf 35738356211759) (lf 128108608413863) (lf 3506545)) (node (lf 1368227) (lf 127008023109831) (lf 62129722499121) (lf 16644276252))) (node (node (node (lf 2617434119) (lf 1753283) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 1728659) (lf 1157564758855909600)) (node (lf 14161207443) (lf 103366241173652) (lf 123710025195735) (lf 3522871)) (node (lf 6107144219) (lf 140200686117039) (lf 136904835899561) (lf 3383707)) (node (lf 125906229436549) (lf 1794253) (lf 9445818464106941382832) (lf 15033720928))) (node (node (node (lf 1677860873) (lf 15302574180) (lf 1677860873) (lf 1677860873)) (lf 35737416605713) (lf 122609976533143) (lf 3514795)) (node (lf 86321931657349) (lf 4228341787) (lf 193520556802128) (lf 3293515)) (node (lf 8117414157133615939724) (lf 106115691323553) (lf 7584194637) (lf 139647641436176)) (node (lf 127005338427527) (lf 14027432077) (lf 140754200363224) (lf 12886278208)))) (node (node (node (node (lf 1204359) (lf 12080472116) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 14966972615) (lf 208914457788476)) (node (node (lf 918828891648401540) (lf 15435915366) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030800529) (lf 14832853147) (lf 3359007)) (node (lf 118207768879251) (lf 106115557187741) (lf 128108474179749) (lf 3408231)) (node (lf 123705863905425) (lf 1613893) (lf 132507192058031) (lf 10940022812))) (node (node (node (lf 11074084997) (lf 12885450816) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 62128917192721) (lf 1153061708313116862)) (node (lf 7674638256168252850316) (lf 6863008549520194945170) (lf 15101305037) (lf 3326257)) (node (lf 88520954929301) (lf 69823350956079) (lf 1071984270166999206) (lf 3252619)) (node (lf 55528894341157) (lf 963883583311200390) (lf 1657386792661942320) (lf 12080021539))) (node (node (node (lf 11208302727) (lf 15302418532) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 14832787653) (lf 3162371)) (node (lf 29139004465171) (lf 1499191) (lf 140202833862863) (lf 3440961)) (node (lf 119859250954395) (lf 1144019871287689398) (lf 1925227) (lf 3506559)) (node (lf 1368103) (lf 1794243) (lf 1007667) (lf 15436374118))) (node (node (node (lf 84122371432581) (lf 16107880560) (lf 84122371432581) (lf 84122371432581)) (lf 11216124835161333678124) (lf 999917878962077846) (lf 3293453)) (node (lf 10268876933) (lf 12550824091) (lf 141302345474257) (lf 3178845)) (node (lf 6375563287) (lf 141300197728417) (lf 110016382146554406048989228) (lf 11275534360)) (node (lf 8486322024707295297670) (lf 15906611405) (lf 140754200363224) (lf 15033761888)))) (node (node (node (node (lf 1597587) (lf 105565330604086) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 14966972559) (lf 1720444884831944766)) (node (node (lf 96216999387271) (lf 139653412798566) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 9224371956933029675162) (lf 3227941)) (node (lf 118209782145171) (lf 106115557073053) (lf 1062977070777794724) (lf 3539303)) (node (lf 1008894837687255184) (lf 15369609413) (lf 140203773452463) (lf 105563585773596))) (node (node (node (lf 13221601413) (lf 125357211287616) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 132506252353741) (lf 141304358969537)) (node (lf 1543675923) (lf 1387141674136125476) (lf 1826911) (lf 3473717)) (node (lf 7969714099905612644488) (lf 4228309039) (lf 132506789404901) (lf 3375485)) (node (lf 99517413531813) (lf 180325276237892) (lf 141303419363561) (lf 12885426211))) (node (node (node (lf 13355835527) (lf 1597547) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 120960776290452) (lf 3252619)) (node (lf 10182728842672787832836) (lf 1396149973036613654) (lf 1144037465621479630) (lf 3547567)) (node (lf 51131384569883) (lf 1581121) (lf 1941739) (lf 11275468816)) (node (lf 10847144907794593103878) (lf 6241787981) (lf 2056419) (lf 16107044899))) (node (node (node (lf 684626317392527492) (lf 126458870415456) (lf 684626317392527492) (lf 684626317392527492)) (lf 132503030849705) (lf 14564384921) (lf 3178773)) (node (lf 12147990677) (lf 4362575931) (lf 9445746397716005191840) (lf 3440993)) (node (lf 1288063580033433614) (lf 9445602264933595480224) (lf 130307497500845) (lf 10201096216)) (node (lf 97318121808009) (lf 5436465223) (lf 1007675) (lf 1925288)))) (node (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 4094042157) (lf 7583965263) (lf 141304358887615)) (node (node (lf 44533509398543) (lf 2031851) (lf 44533509398543) (lf 44533509398543)) (lf 3959873587) (lf 6241869853) (lf 3162411)) (node (lf 963870385950048390) (lf 1564735) (lf 1612345298024710182) (lf 3375473)) (node (lf 319523) (lf 1026932878448541828) (lf 9372026984762365821102) (lf 125354795368476))) (node (node (node (lf 7231862348606289805445) (lf 131954281152576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 1080987069898670284) (lf 141303956250849)) (node (lf 12013707411) (lf 1387141674136010772) (lf 6510338127) (lf 3408183)) (node (lf 972865490711117960) (lf 106115691405495) (lf 132506789404841) (lf 3473789)) (node (lf 125906229469349) (lf 180325276221448) (lf 141303419314385) (lf 1597603))) (node (node (node (lf 7305658333200028598407) (lf 2031811) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 122610110881991) (lf 3326211)) (node (lf 10268876947) (lf 104465887019158) (lf 1585320401457348688) (lf 3424585)) (node (lf 88521223348365) (lf 1441187619047702576) (lf 1941613) (lf 13087408144)) (node (lf 100616656707719) (lf 100344827939109294114897932) (lf 1859763) (lf 17046683683))) (node (node (node (lf 86321394720901) (lf 16644833376) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766697) (lf 16711950553) (lf 3424537)) (node (lf 1677910035) (lf 35738221977629) (lf 15504023779) (lf 3539297)) (node (lf 1288081174635397134) (lf 565315) (lf 69826572574823) (lf 125354526933016)) (node (lf 1044931881915957412) (lf 7449731143) (lf 17114816699) (lf 100067638165556))))) (node (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 14966989007) (lf 208915397443644)) (node (node (lf 112711552868493) (lf 131956697071716) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833297) (lf 6376104027) (lf 3277083)) (node (lf 3691175955) (lf 4094074909) (lf 1603340847750594596) (lf 3506533)) (node (lf 123705863938193) (lf 1630403) (lf 69826438291503) (lf 16644243480))) (node (node (node (lf 78582687194285503361908741) (lf 131953610063926) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879686309) (lf 7584096337) (lf 1153061709118554334)) (node (node (lf 6493974569610265067656) (lf 17047683198) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550856883) (lf 15101305051) (lf 3326251)) (node (lf 1261021641035644936) (lf 4362592311) (lf 127008828350631) (lf 3539313)) (node (lf 1466531) (lf 118211393151111) (lf 1657386792662171728) (lf 139648446742556))) (node (node (node (lf 4764917767) (lf 15033172035) (lf 4764917767) (lf 4764917767)) (lf 3154436111) (lf 14698602707) (lf 1157564758855909568)) (node (lf 7748434236364146507923) (lf 99517749035156) (lf 140202833862875) (lf 3350935)) (node (lf 10404369013426366930962) (lf 140200551866551) (lf 136905372803241) (lf 3408255)) (node (lf 6641602578041397330052) (lf 1695939) (lf 9445818463007429755056) (lf 15301640227))) (node (node (node (lf 84122371432583) (lf 15436791910) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446957) (lf 999917878962176198) (lf 3547567)) (node (lf 99516339658901) (lf 12819341499) (lf 141302345490653) (lf 3342667)) (node (lf 8117414155484147122316) (lf 141300197744817) (lf 7584194605) (lf 85772107743256)) (node (lf 127005875298439) (lf 14832738501) (lf 17181909224) (lf 1376323)))) (node (node (node (node (lf 1335431) (lf 131953475846196) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 16040714439) (lf 2089087)) (node (node (lf 918828892453707908) (lf 15772467302) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607889) (lf 14967070931) (lf 3490079)) (node (lf 100615582834823) (lf 103916399665309) (lf 1062977070778040516) (lf 3424615)) (node (lf 123708011454617) (lf 6778626117) (lf 140203907735759) (lf 11275567132))) (node (node (node (lf 13221568645) (lf 13087801408) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 132506252353743) (lf 1148555359906676926)) (node (lf 7674638256168252850312) (lf 1482805) (lf 15101304989) (lf 3375413)) (node (lf 119307817394327) (lf 8523358271) (lf 1044962122311188646) (lf 3449251)) (node (lf 55528894275589) (lf 1035941177349128326) (lf 1657386792527724592) (lf 12080930868))) (node (node (node (lf 13355786375) (lf 15435874371) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 14161584277) (lf 3187075)) (node (lf 29139004497941) (lf 1396149973036711974) (lf 140202699612375) (lf 3473729)) (node (lf 119859250946194) (lf 1144019871287689390) (lf 893035) (lf 3539327)) (node (lf 56628540203047) (lf 1925339) (lf 811059) (lf 1925155))) (node (node (node (lf 92918464454789) (lf 2031830) (lf 92918464454789) (lf 92918464454789)) (lf 11216124826914795126800) (lf 999917328870719638) (lf 3457297)) (node (lf 12147957909) (lf 16845856923) (lf 141302345474209) (lf 3318163)) (node (lf 6375858203) (lf 869299194305052832) (lf 132507057823949) (lf 98966247473176)) (node (lf 92919941079177) (lf 15906480269) (lf 2056315) (lf 15302197348)))) (node (node (node (node (lf 873787397950718084) (lf 12214362166) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430754) (lf 16040714383) (lf 1720444884026638398)) (node (node (lf 113261375774854) (lf 16107044971) (lf 113261375774854) (lf 113261375774854)) (lf 3691421747) (lf 1810525) (lf 3309861)) (node (lf 118209782145159) (lf 103915996946589) (lf 1892455) (lf 3178861)) (node (lf 1008911880453062800) (lf 13758931077) (lf 131407143362735) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 126456722931776) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 123709085556881) (lf 141304358904033)) (node (lf 1812111379) (lf 1387141674136125460) (lf 69825498701915) (lf 3506485)) (node (lf 972865490711134356) (lf 69823216672815) (lf 136904835916005) (lf 3391869)) (node (lf 95119098552453) (lf 1477224662940811272) (lf 132507192074449) (lf 12886237248))) (node (node (node (lf 11208417415) (lf 16107044931) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 118761350267028) (lf 3260675)) (node (lf 10182836931262867980292) (lf 100617327796375) (lf 1843297) (lf 3178821)) (node (lf 33537050976269) (lf 35738356260913) (lf 1958123) (lf 98965710602256)) (node (lf 100617059377319) (lf 7315529805) (lf 2056403) (lf 16107462768))) (node (node (node (lf 1155085) (lf 15033262176) (lf 1155085) (lf 1155085)) (lf 106114751783057) (lf 136904298930391) (lf 3277077)) (node (lf 12147925125) (lf 4094124085) (lf 9445746397715736690848) (lf 3473761)) (node (lf 1288081172219478030) (lf 1153027620231053472) (lf 1080994218401956012) (lf 13087473688)) (node (lf 128104984289445) (lf 6376005711) (lf 8523833435) (lf 16107503728)))) (node (node (node (node (lf 1409392645) (lf 125356540198966) (lf 1409392645) (lf 1409392645)) (lf 7315267629) (lf 62128917192783) (lf 141304358756543)) (node (node (lf 26939175837705) (lf 17046683755) (lf 26939175837705) (lf 26939175837705)) (lf 3691405331) (lf 6510321741) (lf 3195179)) (node (lf 1253401) (lf 35738356244535) (lf 1612349146650951718) (lf 3408241)) (node (lf 417827) (lf 1630279) (lf 9372022478413690945710) (lf 126454307012636))) (node (node (node (lf 1105927) (lf 16644571200) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 1080978823360118928) (lf 141303956250817)) (node (lf 14161191059) (lf 103915996995749) (lf 8523620447) (lf 3424567)) (node (lf 1269787) (lf 140200686117051) (lf 136904835915945) (lf 3506557)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 9445818464107210014896) (lf 1753123))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 122610110881943) (lf 3350935)) (node (lf 99516339626131) (lf 100617260679318) (lf 193520556818524) (lf 3457353)) (node (lf 121508719763613) (lf 175926223028272) (lf 7584194661) (lf 14362476560)) (node (lf 127005875314855) (lf 14027432133) (lf 1728691) (lf 17046986878))) (node (node (node (lf 95117487743109) (lf 139653010145376) (lf 95117487743109) (lf 95117487743109)) (lf 97318390276241) (lf 15101272217) (lf 3473689)) (node (lf 30238247673875) (lf 4362575925) (lf 8634112179769926238370) (lf 3375461)) (node (lf 88521223381137) (lf 581699) (lf 62129856897103) (lf 126454038577176)) (node (lf 8560081976655523119240) (lf 7449862223) (lf 16846119099) (lf 105565196386356))))) (node (node (node (node (node (lf 1335429) (lf 125356405981236) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 16040730831) (lf 208915397312572)) (node (node (lf 95118293049477) (lf 16644866148) (lf 95118293049477) (lf 95118293049477)) (lf 106114751733905) (lf 14967087323) (lf 3490077)) (node (lf 3691175943) (lf 4094009373) (lf 1603336999258325028) (lf 3539301)) (node (lf 123708011454621) (lf 1728707) (lf 140203907735783) (lf 139648178307096))) (node (node (node (lf 9463472261) (lf 16644489270) (lf 9463472261) (lf 9463472261)) (lf 12685025453) (lf 6510223377) (lf 1153061709118554302)) (node (lf 7674566190327676371080) (lf 12282388627) (lf 123709890977949) (lf 3178801)) (node (lf 153933305790472) (lf 69823350956087) (lf 131407143297191) (lf 3359091)) (node (lf 1859747) (lf 127007486173319) (lf 1657386792662171696) (lf 1376291))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 14430134419) (lf 1157564758318907584)) (node (lf 1220629) (lf 846776247694688404) (lf 123710025162959) (lf 3375425)) (node (lf 102814874558611) (lf 140200551833775) (lf 1117024664621465828) (lf 3441023)) (node (lf 8412490009117514285188) (lf 1794255) (lf 1007715) (lf 15302156388))) (node (node (node (lf 92918464454791) (lf 1753195) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446929) (lf 999917878962176150) (lf 3383707)) (node (lf 10537345173) (lf 16845873339) (lf 141302345490593) (lf 3490125)) (node (lf 8117414157133615890572) (lf 141300197744801) (lf 7315693645) (lf 10200834072)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 17181909208) (lf 1597608)))) (node (node (node (node (lf 1597575) (lf 16644472884) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 13893165199) (lf 1720444884832075870)) (node (node (lf 1171471) (lf 131956831289446) (lf 1171471) (lf 1171471)) (lf 8855301943827497320616) (lf 14967070875) (lf 3522847)) (node (lf 118207768879239) (lf 106115557138605) (lf 1062977070778040484) (lf 3457383)) (node (lf 123708011454609) (lf 6778560517) (lf 140203907735727) (lf 98966515908636))) (node (node (node (lf 10000375941) (lf 14362869824) (lf 10000375941) (lf 10000375941)) (lf 15906218149) (lf 123709085573265) (lf 141304358969585)) (node (lf 7674638256168252833928) (lf 33538661720085) (lf 14832738461) (lf 3391797)) (node (lf 119307280507017) (lf 69823216705591) (lf 1071984270166769830) (lf 3187075)) (node (lf 10773132750418740527108) (lf 1035945575395639430) (lf 141303419363565) (lf 12214255651))) (node (node (node (lf 10134610055) (lf 15436636262) (lf 10134610055) (lf 10134610055)) (lf 16040468655) (lf 14564237461) (lf 3195139)) (node (lf 29138736029701) (lf 1396149973036711958) (lf 140202699579599) (lf 3506497)) (node (lf 1286173) (lf 1144019871287656622) (lf 909419) (lf 83572547584016)) (node (lf 56628540137479) (lf 1053962173398220994) (lf 679987) (lf 1335403))) (node (node (node (lf 92919001325701) (lf 17047404670) (lf 92919001325701) (lf 92919001325701)) (lf 106114751783081) (lf 15101272279) (lf 3522833)) (node (lf 99516339626117) (lf 1548349) (lf 141302345441441) (lf 3375457)) (node (lf 6375858199) (lf 1153027620231151792) (lf 132507057823917) (lf 100065759117336)) (node (lf 128104447402149) (lf 8707854109071898083468) (lf 1040507) (lf 15436415078)))) (node (node (node (node (lf 1089541) (lf 13087719478) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 1712209) (lf 141304358985951)) (node (node (lf 1187857) (lf 16108052592) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 6510321755) (lf 3211559)) (node (lf 819738705199775878) (lf 864795044787617948) (lf 1612349146651181126) (lf 3309933)) (node (lf 1335331) (lf 125907840311429) (lf 140203773255855) (lf 14362574876))) (node (node (node (lf 13221666949) (lf 12885778496) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 132505178579089) (lf 141304358904001)) (node (lf 82814444134824463330082835) (lf 1387137825643986964) (lf 6510338139) (lf 3522869)) (node (lf 972861642219094152) (lf 8523341879) (lf 128108608659625) (lf 3416479)) (node (lf 125905692598437) (lf 180324605132808) (lf 141303419363505) (lf 1597475))) (node (node (node (lf 13355901063) (lf 16107724912) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 120960373522580) (lf 3293443)) (node (lf 86321931657363) (lf 105015642742935) (lf 53332690051153) (lf 3227973)) (node (lf 10478164998020038606868) (lf 1441187619047702576) (lf 1925347) (lf 100065222246416)) (node (lf 96218610196615) (lf 7315628109) (lf 2056371) (lf 2031651))) (node (node (node (lf 9887797121270329483268) (lf 15772418144) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607919) (lf 123709622509721) (lf 3375385)) (node (lf 6641530511650192507012) (lf 4094124061) (lf 9445746396616225063072) (lf 3490145)) (node (lf 1288081174635429910) (lf 1153027620096835744) (lf 1067481769849749676) (lf 14362542104)) (node (lf 128104447385737) (lf 5436465167) (lf 8523833403) (lf 2031784)))) (node (node (node (node (lf 2483134469) (lf 126456051843126) (lf 2483134469) (lf 2483134469)) (lf 7315234853) (lf 6510223437) (lf 140204578824383)) (node (node (lf 44533509398537) (lf 17047576702) (lf 44533509398537) (lf 44533509398537)) (lf 12282405043) (lf 6510321693) (lf 3244331)) (node (lf 1261021641035644936) (lf 4362592315) (lf 128108608643271) (lf 3457393)) (node (lf 811043) (lf 6912860231) (lf 1974385) (lf 10469859356))) (node (node (node (lf 1543577607) (lf 139650862661696) (lf 1543577607) (lf 1543577607)) (lf 3288719375) (lf 1761491) (lf 141303956119745)) (node (lf 10403111059) (lf 99517816152213) (lf 8523604059) (lf 3473719)) (node (lf 1946378259) (lf 106115691372719) (lf 136905372803301) (lf 3539325)) (node (lf 125906229502117) (lf 1695949) (lf 8892402629997261095088) (lf 1753251))) (node (node (node (lf 1677795335) (lf 17047249022) (lf 1677795335) (lf 1677795335)) (lf 35737416622097) (lf 119311441649815) (lf 3416479)) (node (lf 10537312403) (lf 104465886920854) (lf 1585320401457348688) (lf 3162443)) (node (lf 121508719730829) (lf 175926223011888) (lf 62129722662989) (lf 131951059927056)) (node (lf 127004935774343) (lf 14832771277) (lf 137454121795762) (lf 12080971828))) (node (node (node (lf 112709673787525) (lf 126459138850916) (lf 112709673787525) (lf 112709673787525)) (lf 132503030833321) (lf 16711884953) (lf 3490073)) (node (lf 1677910023) (lf 4362575917) (lf 1876069) (lf 3391845)) (node (lf 106113677893785) (lf 680003) (lf 62129856897071) (lf 10201423896)) (node (lf 1044928033423917192) (lf 7449731087) (lf 1144052309766652090) (lf 12080144436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bca453c32506b1 0xb6a454c67b0e5a 0x6e416448ab853e 0x17bc30948ad81de) (w 0x852458c337115f 0x1bfa19ec33d0686 0x22ce38e86ff8e6e 0xb0a045c3e90115)) (q (w 0x133c23248b58622 0x22e63a186b8916f 0x48c16788bb8cee 0x12f445848bd852a) (w 0x230639b8734917f 0x231630188c38de2 0x1a440d848c789ba 0x1a46000864b0c9a))) (q (q (w 0x1842464c5db0a55 0x175431248cb8af6 0x184c2e582ce919b 0xdc06f8014919f) (w 0xb3a468c45108a6 0x1d0c3a048d3852a 0x1c7246bc73311ab 0x169430188d99182)) (q (w 0x237606682b491b7 0x114a46fc4f90a2d 0x1c9c2e848e181da 0x1cdc36447278cce) (w 0x1d043a186ee91c7 0x13ca473c4e111cb 0x18c42f548e98c72 0x1ac639686b091d7)))) (q (q (q (w 0x23b633186f709c1 0x161c31348ef8d9e 0x197c35782b691e3 0x23d637c86f691e7) (w 0x238c35748f78d9e 0x23ee47a84de91f3 0x184a47ec5ef0c1d 0x1cdc37848ff91ce)) (q (w 0x240e2f786109203 0x17bc482c3270c25 0x24263a186c6920f 0x1d0433386c706b9) (w 0x24363a187329217 0x852487c8b90d8d 0x3b43c749118366 0x245613d82149227))) (q (q (w 0x1f7a158c2950561 0x1d0c38d491781da 0x246e33186869233 0x1c7248ec0ed1021) (w 0x1bb4371491f8e6e 0x248610283bd0d46 0x248e2aa858f0429 0xb0a492c1db05b9)) (q (w 0x24a607089278546 0xdba495c0e10029 0x1974352492d8512 0x10fc22946a5840a) (w 0x24c60ed82de925f 0x244a499c2a705b5 0x15ec30a491381ce 0x12a425783ce926b))))) (q (q (q (q (w 0x24e614f82c2926f 0x1aba49dc2250429 0x216c00a493d8e6e 0x1be435a485b8fb2) (w 0x25060ee852e927f 0x1d024a1c3450429 0x242c30a49099212 0x6840d181fe9217)) (q (w 0x251e3a18708928b 0xb722fac5f50c25 0x1a8c10249498bba 0x196610b86590d47) (w 0x16ac48cc9190e81 0x253648c86109297 0x124a4a7c40d0b39 0x80a4a8c4490292))) (q (q (w 0x8024a9c27b0366 0x46c10a805504de 0x254c4a280c10542 0x255e24f815892ab) (w 0x68c0d282dd0f61 0x434084801492b3 0xd624adc85f1052 0x1ae4168495d921e)) (q (w 0x1ac439c495f8cce 0xc1430382b50d63 0x23424b0c0cd093e 0x1cb439c48d1926e) (w 0x258e3588606926f 0x3d449549658576 0x259e24f86069257 0x18124b4c71d0b59)))) (q (q (q (w 0xc941ab496b91ae 0x25be19382cc92db 0x25c6193895d0599 0xd64471c8e30e69) (w 0x25d6071813a92e7 0x1cfa2fec5fd0bbd 0x23424bbc6070cca 0x68c1c283ab087e)) (q (w 0x1254228497980b2 0x25f629185e892f7 0x1bcc36dc72d0db5 0x13844c0c3b912ff) (w 0x1af639686bc9307 0x184c16689858e8e 0x1a7c3958650930f 0x8bc2ba49898002))) (q (q (w 0x1362117c50d0a22 0x1cd430348c5918a 0x230c303498b8cbe 0xb124c7c4e3131b) (w 0xe6411749119222 0x264e14a82b29323 0xb124cac5c70a09 0x11c43bb4997853e)) (q (w 0xa8410a499992fa 0x2676193835c9337 0xb324cfc5cd0599 0x94c04a49a1852a) (w 0x268e472861284a7 0x23fe19684bd11fd 0x5232dc65d0cb5 0xa7c16180ef01ba)))))) (q (q (q (q (q (w 0xbf4180876d0eca 0x23ec3a5465d85de 0x269e45f84bd134b 0x249a4d4c6f109b9) (w 0xa9410a492781ba 0x26b619389a09357 0x261a4d7c5ef0c0d 0x261e2f784bd066e)) (q (w 0x138c480c9010d5d 0x109427049b1856a 0x26d646184e29367 0xeaa4dbc33b06e1) (w 0x240415a49b9870a 0x20742ae88249203 0x26f64b986069377 0xad44dfc8f906b1))) (q (q (w 0x270e21284e29383 0x16f42018571079d 0x17924e2c3850b86 0x263426e49c78a46) (w 0x272623885e2931b 0x18124e5c5fb0429 0xbf41af89cd91c6 0x27462b28604939f)) (q (w 0x1a022d0c5a10c09 0xa544c346818cca 0x194c328800093a7 0x194e0e589d28ca3) (w 0x48a2fec4450bf9 0x26ac16d49d381f2 0xb024eac1a303c2 0x109c3aa49d7853e)))) (q (q (q (w 0x1b0e33286c293b3 0x22b44edc2a30029 0x76410a48ad8586 0x277e18d861093bb) (w 0x1ada4f0c425134d 0x262410246b78cca 0x278e4bf84e29313 0x8124f2c4250765)) (q (w 0x171c281469f8d3e 0x1b8637083bc93cf 0x8524f4c3090429 0x22b418ac315061a) (w 0xb0c0dc89da915b 0x238c30549db8592 0x175c173891091c7 0x1c8438f49118ab2))) (q (q (w 0x16b44f5c6f50e3f 0x25fc1d949ed89c6 0x27c621284e313df 0x48a4f9c20b0691) (w 0x1cdc33c49f58202 0x1bfc36c49f78d5e 0x16b4332872493f3 0xd416146658da2)) (q (w 0x27f611582c293f7 0x19f436ec7210db9 0x24162e5890493ff 0x199c35c874112de) (w 0x1ae603187528ccf 0x184a500c10105a5 0x22ec0934a038b96 0x19343258000940b))))) (q (q (q (q (w 0x193606185de8c97 0xb424e5c5591395 0x12cc4d44a078202 0x22b40f349a98cbe) (w 0x1cb433d48ad8346 0x48a504c6cb0cf7 0xb4a505c0f9018e 0x11c43f44a0d864a)) (q (w 0x2846212886a941f 0xa8c22b802d0029 0x89c16282030bba 0x284e49589db0366) (w 0x177c0dc84430029 0x284c4cd892b058a 0xf1c1e488ad0962 0x244423883ab077e))) (q (q (w 0x7740ec89db0bd2 0x16449585250a46 0x17a2292c3850346 0x1494456c523141e) (w 0xe64288492b89aa 0x276e50481269337 0x26f24bbc9770da1 0x270a509c5ef064e)) (q (w 0x285636786630dee 0x157432f87350c05 0x28660678128942f 0x1e4a4aec95d1341) (w 0x17a2468c83911a2 0x28762918a1b88e2 0x206250fc0591371 0x2aa329ca1d0ca6)))) (q (q (q (w 0x172c3034a1d8102 0x1abc39a8a21856a 0xe8c40c4a238cbe 0xc6c3648358944b) (w 0x17b4357862d0cbe 0x33417e8961056a 0x1d40548756944f 0x17404f825d082e)) (q (w 0x4a41af84e312ae 0x19e436486f10d0e 0x1cd439e865f0cc6 0x26a43574075893e) (w 0x33417e82b5144e 0x94c03a409f893e 0x127c04f85cb0c0e 0x25e203ac2fd019a))) (q (q (w 0x1e4404fca1f08e2 0x18cc4098a2500ea 0x149c02c88231052 0xeaa03ac6531332) (w 0x1641d5c3851436 0xbf44ae46638a46 0x138c1d18a108d0f 0x181c39a865f0de2)) (q (w 0x1b8c32c89ca8eaf 0x219c3f483bd03b2 0x127424b88410f7a 0xc7431685ed0eae) (w 0x18bc343831b0646 0xbf429381cb0346 0x21bc20583a307e2 0x1d432986630746))))))) (q (q (q (q (q (q (w 0x19fc49f82b48cb3 0xc144d846638246 0x234421280cd093e 0x20bc1d18471087e) (w 0x196441f862f1076 0x266402c81a3070a 0x196603a82950ca6 0x197c343c6f11385)) (q (w 0x33418282b50d5e 0xe8c437465f852a 0x197c3abc7a5013e 0x1d5a32fc89f1332) (w 0x228c44f865f093e 0x1d432c86330c7a 0x27fc09340758ca6 0x1d40ee88ac8ca7))) (q (q (w 0x197e1cc84588cb3 0x1d5e22182a70bbd 0x196649586590fbd 0x19640ee80751005) (w 0x148c2f283a31256 0x1d602c85230756 0xeae39e86b51441 0x29a32cc8f709c5)) (q (w 0x11fc2f4482380d6 0x234623c85e8915b 0x2b405283e30875 0x24ae0be875c87c7) (w 0x1fa249fc3251341 0x72c4c3495780de 0x25e64df82b292bb 0x180a4c3c3051319)))) (q (q (q (w 0x10fc23349998aba 0x1d429188ac9353 0xbb417585de80eb 0x1594181860485d7) (w 0x26c603d882285db 0xd7a4dfc26706b5 0x138c37b86f90d9e 0x27fe18287928def)) (q (w 0xc5a4f4c30f13d1 0x127c4c34a118456 0x169a50fc5ef130f 0x143a510c60f1232) (w 0x17a2512c51107ce 0xe2c22c4a278902 0x28a62e384950a06 0x1d443e847b12f9))) (q (q (w 0x33404f879892fb 0x115204fc07510ee 0xc041af4a2b887e 0x25f43188860945b) (w 0x1faa517c075138e 0x271c4be86310a4a 0x229c418452580ea 0x1b24318881b0c66)) (q (w 0x27c15a86af0e6e 0x149440282fd052a 0x77440d86331062 0x18c451783a30fd6) (w 0x27e03a89c712fa 0x28bc04f88d10ef1 0x25f431880750a46 0x1d0c37e409f938e))))) (q (q (q (q (w 0x170c1f085bc8a4b 0x4045028a008b7b 0x25364a685a68d5f 0xee24bec4750bcd) (w 0x15ec30749c78852 0x5040a189209403 0x149629287408283 0x1d1a3a0c94b0c1d)) (q (w 0x11ec2f3494b8e5a 0x1792517c63f140b 0x82c1a64a318c76 0x13ec2964a33840e) (w 0xc08c4a358a6a 0x18fc4be4a37800a 0x24de49b87009473 0xb9418b4a3b8c0a))) (q (q (w 0x28fe2638464947b 0x27ee14f89fb13ad 0x2906089844708d1 0x18a2521c11310b5) (w 0x2292522c3410992 0xc4c10a4a478bde 0x2434384430b8616 0x13e42ae85190c0a)) (q (w 0x24360c383768e13 0x292602b805905b9 0x2482525c40d0b35 0x14aa526c5830b0a) (w 0x9440f44a4f89f6 0x7a62ee894905b6 0x1c22528c04b0271 0x169a384c5ef0af6)))) (q (q (q (w 0x9dc1ba4a539166 0xddc19f830a94ab 0xc2c4db4a5786ea 0x295c1418277042a) (w 0x29662e38516936f 0x1c32380c72d0e01 0x17bc3a0494b9296 0x1c3e390870e8e83)) (q (w 0x25620b6c16d02ad 0x131c27a4a5b8222 0x129c2794a5d885a 0x157430244a78986) (w 0x11a429182dc94bf 0x1c0e39087028a47 0x298609c80290269 0x17a2531c49508b1))) (q (q (w 0x14e42f54a658a6a 0x2842534c63b14cf 0x284616282c305ca 0xcec19f82830429) (w 0xb62535c37106ee 0xcec10a4a6d83c2 0x29c61a082d894df 0x2912539c46f1351)) (q (w 0x93449d4a458c72 0x29d6026852c9277 0x16b253bc0ed08a9 0x144253cc60311b2) (w 0xd441b64a7b805a 0x29f62e9862686a3 0xb1253fc5db0581 0x10fc53b4a818bb6)))))) (q (q (q (q (q (w 0x2a1612786269507 0x29e232dc65b0001 0x9dc4f44a798bde 0x2a260f282dc950f) (w 0xddc1ba833f13d1 0x2a36172834c9517 0xc5a4a1c3471285 0x70c1624a8f8422)) (q (w 0x2a4e12a82d89523 0xa7c455825105b9 0x2a5e27c8518952b 0x2a364558a951519) (w 0x119a4fec9fd0589 0xc08d4a998992 0xc6c16f411b800a 0x169a54ec1cb1537))) (q (q (w 0x4ea39ac735123e 0x1b4c368491f89da 0x1d341adc35b0da3 0x2a8618d82d8953f) (w 0x22aa551c4290b59 0x10e40574aa59286 0x2a9e112828e8873 0x2aa614f8a8d0585)) (q (w 0x179a555c3411155 0x2f42ef4aad8c7e 0x2ac602a82d8955f 0x296a386c72d0e19) (w 0x14c4448472d8596 0x81c10883189567 0x2ad62eb86268633 0x115255bc4fb0a51)))) (q (q (q (w 0x1b4c3474ab9805a 0x25ae4b588ae8d1f 0x272a55dc3010f21 0x2af631586290b1e) (w 0x29aa55fc3010f39 0xdda535ca8b150e 0x22a141c30f0506 0x144129408b8066)) (q (w 0xaae0d282aa84a7 0x16722acc5590bfd 0x15542cc459d8aaa 0xeb61c283ac8b33) (w 0xe6a27ec38909f9 0x68c0f3439b8706 0x7ae0d181ea83cf 0x166a1d7c385075d))) (q (q (w 0x154c2ba459b8aaa 0x154e2a985768aeb 0x7120e3c1a1038d 0x6840e441c58342) (w 0x15de2aa894e8393 0x24ea2ffc4731505 0x1554525493b8342 0x22d607288b48aab)) (q (w 0x7422b5c54d0ad5 0x66c0e941d18336 0xe461bd839083a7 0x6c20d7c199035d) (w 0x1f744ad41b18332 0x256e0be89b0929f 0x2932106c20d1389 0x1dd432e49b18a9e))))) (q (q (q (q (w 0x1a460cc86908cbb 0x232bc6570001 0x1954000464f8c9e 0x9633080248003) (w 0x81205bc671016d 0x1a7410246558d36 0x81635082048cc3 0xef2338c6df0779)) (q (w 0x1b941de469b8dc6 0xf6e37383da877b 0x1742200c6e90801 0x1d0c34545d18e52) (w 0x2de3a180b68d17 0x19b22e8c7370ba1 0x1c84012466d8e42 0x10063908400804b))) (q (q (w 0x1a3233fc6f90cfd 0x1be41ed468d8df2 0x1a26369868887b7 0x1952337c6d30cdd) (w 0x1cbc33846558e5e 0x193e398864e8ce3 0x1a4a330c7310cc1 0x1cac34c46938e56)) (q (w 0x1a7639586d68d33 0x812000c7190001 0x1bb433542058e32 0x195e37686568cd7) (w 0x1aaa34dc6ed0d35 0xf1400a46a18d8a 0xe1e1c38014878b 0x521c1c3830029)))) (q (q (q (w 0x214c00a46ab8f6e 0xde61bc80148d8b 0x521c2c3850029 0xf0400a43898712) (w 0xf2e1e580148783 0x52369c7e70029 0x20b400a46d79096 0x1b8e42f80148dbf)) (q (w 0x52372c8570029 0x205c00a46e79086 0x1bb642780148dd3 0x5237cc7750029) (w 0x200400a4719908e 0x1ca63ad80148e43 0xf3a00ac7950029 0x1eec1e740138026))) (q (q (w 0x2600483ce8e57 0x1caa007c00f079d 0x69c27e43cf8fa2 0x1aae0cb86aa89fb) (w 0xde2362c7cf0d89 0x69c1c443798f72 0x1b4e3d486d28713 0x1b7a36bc7c70dad)) (q (w 0x1f7437146df8f6a 0x1b963ea86e48dc7 0x1ba2373c7bf0dcd 0x1f2c37646e98f62) (w 0x1be63b486f88ddb 0x1c8238cc7c30e31 0x1d4439447218f5a 0x563c580148e53)))))))) (q (q (q (q (q (q (q (w 0x1972395c9d505bd 0xa7c4aa465d8ed2 0xa6414b89888e5f 0x27f401581c68e63) (w 0x4c42d4737858a 0x1d0e44d8009001e 0x1d46086810910b5 0xb3a3adc1dd0a59)) (q (w 0x3a3bac74d0d86 0xa423cac4c50996 0xc5c16147b1849a 0x1ede2eb85fb13fa) (w 0x1eee0dd82a30589 0x1b4a3e8c94305b5 0x2a8a3f3c0db01d6 0x2022400c2670aba))) (q (q (w 0xb1240bc80d0af6 0x210e14f882d8372 0x211e17e83010f1d 0x212e4a481db070d) (w 0x132c427c42d09e1 0x215e221838290a7 0x2de14c813f016d 0x23043058a2914bd)) (q (w 0x20042ae871d0dfe 0x43408486d2827f 0x434084872090bf 0x9d41408a6e92ab) (w 0xb024c4c37706e2 0x171c30149c5806a 0x275637f88c10a0a 0x179a4f1c9e30775)))) (q (q (q (w 0x9d410a4a2988e2 0x3f43284a4b8502 0x17d625a85f4949b 0x108e20e84230779) (w 0x1d82537c4b709b9 0x2a0e3ec889b1496 0xb3a543c8e509b9 0x1d0a07ec0fd053a)) (q (w 0x433a4a8b899a 0x2a8e07984528ceb 0x145a560c0f508a5 0x1b7a561c4f90af6) (w 0x2b16004800f0026 0x184a563c0810149 0x3fc09343318662 0x15342a785a49593))) (q (q (w 0x67c28287c49597 0x40c5264acd8332 0x2b3e08082ce949b 0x2b463a6868f02ed) (w 0x1bbc36188d5119d 0x157428148cf8df6 0xdec1c0884915a7 0x2b562f78a5e9093)) (q (w 0x181a56bc5510c05 0x2b6e17b8ad98be6 0x1842521c1151485 0x4a256ec23d0482) (w 0x8ec1694adf818e 0x153456b4ae1847a 0x2b8e10d860a95af 0xbcc56c4ae58ad2))))) (q (q (q (q (w 0x35633a80d495cf 0x2a5a022c0450a35 0x11233ac2410476 0x161c2e140458086) (w 0x2bae27c850295d3 0x1812576c43f08ad 0xd62577c5690436 0x279c3024af18642)) (q (w 0x2bd601c838295e7 0xd6257bc43f1545 0x5ca57cc2f3063e 0xeea11fc23d047e) (w 0x26545774afb884e 0x8745714aef8ad2 0x18b42c3864895c7 0x3cc22b4afd8c52))) (q (q (w 0xc6c3094aff887e 0x2bd60d08af49603 0xd72562c8391589 0x17dc3084b038652) (w 0x11541f284b0960b 0x1a6c38b856a960f 0x2bc61798af08e2f 0x2c262c581e10a55)) (q (w 0x4c004800f0dcd 0x25fc1dd4b0b90d2 0x174c316497f89c2 0x2c3e5218466961b) (w 0x138a588c43f08d9 0x2b7c57649819302 0x25fc37d838b0d02 0x1b2c1ac4adf89c2)))) (q (q (q (w 0x28240944b138cf6 0x235448282ce9413 0xcf455e49059172 0x1b741dd4abd8c6e) (w 0x49c21383bb8cfa 0x14142e38608962b 0x1bfc10e82190436 0xe3c1db46099182)) (q (w 0xede46a8612871f 0x11aa58bc9370a05 0x261445f4b19873a 0x11541f2839a9637) (w 0x140708b1d88a6 0x25ce4b989ae963f 0x71a543ca87115d 0x14ba590c9d713f6))) (q (q (w 0x3e44ed4b238b16 0x119402b811693b7 0x17bc4c64b2588ce 0x18842ef4b27897a) (w 0x2a345198b208c43 0x241cd4a8d9156 0x114c22a83e51653 0x1c4e36187129657)) (q (w 0x2cb624f83011379 0x1a6a4e6c9cd06b1 0xb4a597c4b9096a 0x12d437048bb9176) (w 0x11c42294b318972 0xc943574b33887e 0x2cd62ae85ac8d5f 0x47a59bc4030875)))))) (q (q (q (q (q (w 0x6841604b398cf6 0x22a42704b3b834a 0x3d400a4b3d8252 0xc441644b3f81e6) (w 0x2d0e37f85029683 0x1b1c5a2c8b9059d 0x2d260708384968f 0x2d2e2d689eb09bd)) (q (w 0xd7a5a6c5f10c05 0x238e17f856511c6 0x241259fc0e1167d 0x9540f34905864e) (w 0x13f25a7c52d0a52 0x185c2ef44fd8aae 0x155e52084650712 0xb2c230895903d1))) (q (q (w 0x11864e282c283d3 0x15622ccc2590b31 0x111c1c349598912 0x1374472860e938b) (w 0x2d4e041816696a3 0xb0a5aac58f0c4d 0x178a5abc0f3062a 0x23944574b598c5e)) (q (w 0x2d6e203859a91cb 0x138257dc06315f5 0x2d7620c83b307f2 0x140a12fc25f1605) (w 0xb3a2b3c38d0ace 0xe6a581c101064a 0x172c5a24b5f87ce 0xc944538b2d0d8e)))) (q (q (q (w 0xc940bd4b458202 0x7341664b618202 0x98c1af4b638646 0x2d9625d84e084c7) (w 0x11925b3c1d505b1 0x5bc26e4b69899a 0x28360808a0c96d7 0x1834294809f0a55)) (q (w 0x2db617e8604813f 0x1486290840d0759 0x129405c80090709 0x15c22884550956) (w 0x102c23189b896df 0x11e42f34b7180ae 0x2dd621384e096e7 0x2ac05680270119))) (q (q (w 0x15ec2f788da804f 0x15ec2f78a2096ef 0x1d144608a5e9443 0xd2c108834e96f3) (w 0xd3e31885e68697 0x2525bdc73f0c15 0x25325bec413009e 0x4d24a6c55d0bde)) (q (w 0x1341d64b7f8222 0x29d60258a749703 0x137a5c1c6330bcd 0x2c5c3054b859186) (w 0x2cda58bc2fd0aba 0x23412680a90b76 0x28cc0ca834d0786 0xa9416f861d09a6))))) (q (q (q (q (w 0x29241d2805900a6 0x23621f846908ce 0x287a5c3c11108cd 0x262c3a24a1f897a) (w 0xc14457898b8bde 0x1ac42f4b89893e 0x4444a4846890bf 0x2e3620583ac9717)) (q (w 0x111c5c7c46908ce 0x15f41cf85169723 0x16ac4f584e29727 0xa0c19e8370972b) (w 0x2e5e087813886e3 0x2e6601c850b038d 0x4ea5cdc9370c15 0x182a5cec1350092))) (q (q (w 0x27f40e349b5936a 0x143a5cfc2c5038f 0x17925d0c56f037e 0x1d42954ba38a72) (w 0x14fc2f24ba58a52 0x14d427d850c974f 0x2a4e12c8a929753 0x1b4a5d5c43f08d1)) (q (w 0x28d25d6c0f501c2 0x2ac44554baf83ca 0x268c26e4ab1853e 0x14d427d8ba49347) (w 0x2ece29a85e49763 0x1b82569c4f915a5 0x16925dac1af0d26 0x15ec50089199232)))) (q (q (q (w 0x2ee6237892e976f 0x2eaa5ddc94b0c21 0x13e42824bbd822a 0x2f06461860a977f) (w 0x2f0e24e85631386 0xbfc571cae306bd 0x66c0ce82cc978b 0x2f1e27d85de859b)) (q (w 0x119a5e4c2950569 0x18fc2794bcb822e 0x114401b8452979b 0x2f4608e8116979f) (w 0x5da5e6c18d1799 0x12f43a6868f066e 0x1bc4ba4bd3917e 0xb0c1518af492eb))) (q (q (w 0x3340914bd58592 0x2f66192835c97af 0x1ccc1ab85a10c21 0x174439386c90e8a) (w 0xe041bf829505fa 0x2f322d0c3270bde 0x11f447045d18902 0x2f360dd82c891c3)) (q (w 0x18aa5edc5870c49 0x2f7e2c68bdd8996 0x1c1a5f0c42f09e9 0x102c2344be38d6e) (w 0x11c42334be588ce 0x2b3e14a8ace97cf 0x2fa622983e508a9 0x4ea583cb0708a5))))))) (q (q (q (q (q (q (w 0xe8c45b4beb805a 0x2fbe31985e497db 0xd625f8c4cf17cd 0x2fce17e8b47968e) (w 0x2fd6240863f0bd5 0x15ec465894b0a2d 0x1f925fbc38106fa 0x14d42f14bf98a7a)) (q (w 0x2ff619b8ace97f7 0x150c3f24bff8d86 0x300e31885e49803 0x3016232805708cd) (w 0x3012247c48f0299 0x1b02603c43f08e2 0x1542344c098d1a 0x140c45985a49817))) (q (q (w 0x15ce2b981c49167 0x21225fccbf90bd1 0xdec1be83b313f2 0x27e6031812686f7) (w 0x166631285990c51 0x802606c5ef1401 0x17546024c0f80d2 0x5dc60482ce9823)) (q (w 0x304e18083589813 0x36415184470189 0x13242784c158216 0x30662218452982f) (w 0x28fa60dc18b0275 0x274260ec3a3087e 0x179c42c49d185fe 0x99c21485aa983f)))) (q (q (q (w 0x308e11985749843 0x2fde2f78bf710a9 0xc9c5fb8bf91099 0x18ec31f885d1056) (w 0x216440a8c1f0c62 0x2fde2228c04902b 0x178a5fcc0db06f1 0x309631d8c1f8a8a)) (q (w 0xdea613c53d0bd1 0x11ec40a437b8a86 0xdec3f2481590b2 0x30a617e82b286f7) (w 0x1094420837b1435 0x18521bdc815108a 0x3ac5fc481591ce 0x30ae0738b3297f3))) (q (q (w 0x2102041c083015d 0x21543f285451436 0xeb4232437b86f6 0x12c41e38487185b) (w 0xdec42c4c2f97d2 0x3b4239892e86f7 0x30ce22284669863 0x7fa61ac2fd06b1)) (q (w 0x17a442c4c3783ba 0x30ee368835e9873 0x4e416f83670119 0x301c026805909ca) (w 0x30e2046c10d177a 0x2162600c8591802 0x30066008c3988fe 0x18bc61ec47f0bcd))))) (q (q (q (q (w 0x310629c88ac987f 0x2a32621c34105bd 0x4442a4863d0c5e 0x39c0468bf88a93) (w 0x10fc22a845101d6 0x11e41bd8a29115a 0x77416e408d9082 0x2360468858951b)) (q (w 0x4da622c0ed0589 0x2e2a01bc02d006e 0x134a623c04b009a 0x110c5f44c498786) (w 0x7941cd837917f2 0xdf40e5851b109a 0xdf6046837b0702 0x217430e84671081))) (q (q (w 0xb7414987270bde 0x251c1be894905be 0x216461e88490dfa 0xe041bf8c39006e) (w 0xde600808d06f6 0x2164046c5451159 0xde01b88550fca 0xdec01b81111081)) (q (w 0x6ec06c82c4806f 0x11240a480c486fb 0xdfe0dd89968293 0x27121c0c44f0a21) (w 0x112623584670752 0x2452127c24f0b35 0x9cc100472784de 0x12141de484d83b2)))) (q (q (q (w 0x161c297491587ae 0x2fe627d875a938b 0x300614f80f30589 0x2400780130df1) (w 0x1cc415a47818f02 0x2da62228b688e63 0x259e2f7830512cd 0x2fe261cc0e913f9)) (q (w 0x87c3054bf98a6e 0x230449e83030566 0x6640ce8c289897 0x31362a187a69853) (w 0x1e9a03cc3d900f1 0x3e45544c4f86fe 0x31460948127018e 0x2aba629c1150f79))) (q (q (w 0x85435584fd05d2 0x65c0d981db03ba 0x1f22557c29f0f9a 0x2c4c0914c558af6) (w 0xc0406380f91627 0x2ac418d80f30f12 0x316607a86aa98af 0x2b3262bc0b918ae)) (q (w 0x1f142ae8a5f126e 0x1f6c3e985ef189e 0xb0c17786310c76 0x14f43d34c4f853e) (w 0x313e6278a0498b7 0x191a62eca290f79 0x7bc2a282d91286 0xd4c3d387cd032e)))))) (q (q (q (q (q (w 0x19ec02e8c5098bf 0xd6449d86cb0402 0xb6418d82e51286 0xd4c14f87cd032e) (w 0x13f43264c5185de 0x7540ee86ab1222 0xdfc0dc8c5100aa 0x317462f81970f4e)) (q (w 0x265c4fe82c3189e 0x2602326c29f18ae 0x314c3554911884a 0xa7c4fd82c30172) (w 0x260619f8b668d57 0x1ecc3d386ab13d2 0xa7c3e681970c9a 0xc540708a108c9b))) (q (q (w 0x2a543e689e91156 0x316414f864d032e 0xc5450882dd03b6 0x65c45589e9053e) (w 0x1e9c3e6864d152a 0x2abe0dd8aae8d57 0x2b6056815b0151 0xb0c1608aaf0f4d)) (q (w 0x2a5416e86ab13f6 0x56e14f864d1156 0x19360ad8c3d0ecd 0x1aae0ad847f0ecd) (w 0x364524884b03d1 0x30e423584670892 0x22ac552861d13fa 0xa7c3e681970222)))) (q (q (q (w 0x1aac326815b0ece 0x12041a741978f7a 0x1d244ef88aa83d3 0x14643de870f0222) (w 0x1f4c62d87c90af6 0x120451385e70c76 0x56c3b3819f0336 0x19360cb87db0bde)) (q (w 0x1c3c3a484bd1401 0x67c0cd857b0a32 0x1f3623f8a768d57 0x14fc3de854916e5) (w 0x1d9c35587d30a8a 0x19343e085ef02b6 0x22b40cb87db0f92 0x1d9a2a4c15b0ece))) (q (q (w 0x180a355c15b115a 0x22d439d8789093e 0x179c56686470e06 0x1f4c3e2847f0aba) (w 0x152435585390a6a 0x1f6c2f7864d0f82 0xa7c0ad8767032e 0x2b3449b860282b7)) (q (w 0x11a20cbc7c50aba 0x3d441645498222 0x1aae08a89248c9b 0xa60dc802903fd) (w 0x293a0adc15b0fad 0x311c09c476783c2 0x212e2ee82c4905b 0xb3636183250599))))) (q (q (q (q (w 0xc9c45ac9850c21 0x6740cd85ef12de 0x17920cec15b0f5e 0x1c1a49bc5450c5e) (w 0x1f142ae8505059a 0x1ebc0cf81990a86 0x56e3d38a1b02b6 0x17940ccc5450f4d)) (q (w 0x56e0ad87d30c5e 0x191a166c475069d 0x13542f385e90332 0x6660ad835308e2) (w 0x18ec62d8c550fa5 0x1f0423a897d0bd2 0x56c3ed819d0332 0x6663198a2882b7))) (q (q (w 0x1e220cec15b0f66 0x125424f8b3301e6 0x1e2462681968f13 0x17a40ce87db0bde) (w 0x11c42f3863d0fa6 0x1f020cbc15b0f66 0x56c3d981971472 0x65e23d85e882b7)) (q (w 0x1ef20cec63d0bc9 0x127c271415b82b6 0x56e0ad87d68f13 0x11923d7c4271305) (w 0x76459147c188e6 0x27a419e8a5492df 0x26e2141c3710506 0x260e2958371881a)))) (q (q (q (w 0x1f14566855d0fa5 0x1eaa3e2c5430a8a 0x27a0adc15b1852 0xa9416c47ab8b0e) (w 0x293e2ea845693bf 0x138252ac32d06b1 0x18bc5d14aa5882e 0x1eae29c87aa955f)) (q (w 0x1e9c566c5451435 0x31c22a4b238f7a 0x1ef2614c38b16cf 0x2f8c3e24c399436) (w 0x28a431987b302b6 0x56e3d38c390f7a 0x146438586ff0f89 0x1f240ad87db0af6))) (q (q (w 0x66c3d38c390a7a 0x1f5c59187d3033e 0x66e1f4839a82b7 0x28020cfc0eb160d) (w 0xd9c16f47a79296 0xdc3b947b38272 0x1dce21f8be6806f 0x2fc23dec63510a5)) (q (w 0x14ec42647c5887e 0x1f4e2a689148f93 0x2da3ebc53b12dd 0x2c5c840b78196) (w 0xa0e31b82828fb7 0x238a426c21915dd 0xa8c1be485384ca 0x238e2218b1e86fb))))))))) (q (q (q (q (q (q (q (q (w 0x179248ac1ad056d 0x267c28c496f8a8a 0xe4285839a933f 0x3b453b8be90a17) (w 0x10942ae89b495df 0x1cdc0348386963f 0x1cde0d085dd0056 0x2c8e03481db03fd)) (q (w 0x15744e189d50de1 0x43c08586e29723 0x2d2607a8b4897cf 0x4d25f8c44508d9) (w 0x311261cc10b01b2 0x30ba0e3c0ed038e 0x21840768c3108e6 0x27a439381f903b2))) (q (q (w 0xa84037800710ee 0x3b40dc82c90622 0x4ea626c64d0bba 0x30ba627c47d031a) (w 0x46c0fc89e903b2 0x4dc5838369079a 0xc003813b179e 0xb24188829f00de)) (q (w 0x19342ee80ed0372 0x21bc24f8b26985f 0x95612a86270f2e 0x7e412a889b13d1) (w 0x1c1b0836906d6 0xc4417785d700de 0x193407681b90592 0x46a12ac47f08e6)))) (q (q (q (w 0x954098864d053e 0x1bc6178473189a 0x115a098c0ed0006 0xf041e583830962) (w 0x30be1cd845684ab 0x26d2626c4bd10dd 0x3146212855d093e 0x684076873704a9)) (q (w 0x1094213875e8e6f 0x3156239886c98a7 0x11fc4364c5788fe 0x11042cb84d098b3) (w 0x13462ef86270c52 0x297a62dc1d703f1 0xdf44714995932a 0x3b45ce871906fb))) (q (q (w 0xdf662b837c98bb 0xb242ee8aef0e5d 0x317e1b58c3c8e5f 0x21ec62f872f0585) (w 0x1c640348137021e 0x3b443b8c5d06fa 0x2c721becc570262 0x2f34161872f8bba)) (q (w 0x2e6c5df4bcd81da 0x13444d388a49737 0x17542ec843f084e 0x1e8c10a849f15de) (w 0x1d443b0889b104e 0x6241b0836b18be 0x3b40fb813b026e 0x6841888309061e))))) (q (q (q (q (w 0x315c1be8bcd057a 0x303c39b42bd8262 0x6ec18881310402 0xda40f9813a86c3) (w 0x6ec471836083e7 0x7ce0768c5703e6 0x1542f588e310b5 0x7b409d813706d6)) (q (w 0x3b40dd82bd03e6 0x7b60988c57179a 0x1a43938c5b0429 0xa8c5838255079a) (w 0x7b416281a50bba 0x2f3418783090622 0x4c662b813101da 0x7b611d82470b55))) (q (q (w 0x30f20f9c8e71401 0x1eec47142558c8e 0x13423542bd81c2 0xd6c39f43618092) (w 0xdae2ec845686b7 0xdf627083d309b9 0x26c20a0c15b0281 0x56c32543cd82b6)) (q (w 0x60ad800087a7 0x196a268c15b0c9d 0x56c328464b82b6 0x19460ad86568c9f) (w 0x1a9232bc15b0d45 0x56c34f465b82b6 0x19560ad86548d3f 0x812330c15b0cc1)))) (q (q (q (w 0x56c490420582b6 0x3560ad80d48d47 0x1cc2352c15b1499 0x1064351415b82b6) (w 0x1cde62a87848e63 0x1d46238847f0eed 0x11fc3c147378e6e 0x35c071885a8f77)) (q (w 0x23e647c82b29243 0x1060bb804102f1 0x22ba0bbc48709a5 0x195a4d8c32d097a) (w 0x232416e4a4d8ca2 0x77429b852a95df 0x1c40fc4bcd89f6 0x31560e581f8981f))) (q (q (w 0x13e428383b10a35 0x1d1c38687450dfe 0x1d3436883588a37 0x26c619689b118b7) (w 0x4e262ec14d02c9 0x1a640e84c5f80e2 0x10942d541d18d3e 0x31862a185e88d33)) (q (w 0x4c004800f0e31 0x192c1de4c6390ee 0x2436185890c98cb 0x26821b9c18306e5) (w 0x7342c28335116a 0x111c0898466916b 0x80401581fa98cf 0x27760d189dc98d3)))))) (q (q (q (q (q (w 0x44416d4c6b8a5e 0x4444d44c6d8bba 0x19c437584a29353 0x11241d6846a8947) (w 0xad401086908dd7 0x1f405246918566 0x144a525c06b1496 0x7544d541c18382)) (q (w 0x18b24d5c2df0fa2 0x243c4534c6f9286 0x31c61928b46921f 0x26e2639c53d0fe5) (w 0x1642944c75809a 0x44416e4c778a56 0x4e405c813a98f3 0x31f6075813a98f7))) (q (q (w 0x253263fc5ef1195 0x150c2f2494d8af6 0x301c21f8c2c9903 0x147658c851c9907) (w 0x189a58cc5650d45 0x3ac62746278c66 0x321e50d8868990b 0x4da528c05514a1)) (q (w 0x4e2644c10b01b6 0x25242334c8b8222 0x323e14f82d8991b 0xc5a648c47110d1) (w 0x324e16082c501ca 0x220a64ac2ff0d45 0x1a7a64bc5430aba 0x302a64cc1af0d26)))) (q (q (q (w 0x1641d64c0b80b2 0x32760d482b29937 0x24fa64fc57f0d45 0x17aa49fc6c71172) (w 0xbf44d84ca188fe 0xb3c05986909947 0x297c0e78295056a 0x17bc17e89ad13a2)) (q (w 0x23043a686b70d86 0x26b61938c7f0e8a 0x1fca4e8cc73190d 0x23ea639c8830a86) (w 0x32442f34ca5884a 0x2edc2598c829923 0x17bc44683c9084a 0x227c44b88690aba))) (q (q (w 0x32442f086330c7a 0x21da4e8cc8713a2 0x321c63989d1145e 0x31ce25e81f293a3) (w 0x15ec2f78b790c21 0x169c1aa88ca994f 0x230438d874914be 0x157438589470e1e)) (q (w 0x1a8a1aac5ef0af6 0x12544628ae70be2 0x15f42bf826508a2 0x140c2d285ad0716) (w 0x1bfc460871f0ace 0x12cc27086f10dea 0x152c1e4843f1906 0x109444684f910a2))))) (q (q (q (q (w 0x115407384b08793 0xf24434454b88a2 0x20e43188c9710ee 0x150c441853d13a2) (w 0x32442f08545112e 0x16921e4cc870fe6 0x1bfc38f85030762 0xcb463f87450e92)) (q (w 0x15ec2ae83551586 0x225c27c83c9113e 0x150c2a2888d1106 0x20e464387f30a7a) (w 0x39c09a43c993a2 0x1c3e1aa8ac28b5b 0x298a032c0650271 0xd6c52f47f38716))) (q (q (w 0x20e602983ac86b7 0x183a428c0c918c9 0x2832434c4b90b06 0x15a45da48778d86) (w 0x1c5632a87149107 0x18402f84d10d51 0xc84582488d84da 0x17cc17a8604912f)) (q (w 0x274654683ac913f 0x298e17f826506ad 0x2ed62d5821d0b49 0x1692330c6610d2d) (w 0x19840e946978aba 0xf261e4889a83a7 0x2804330c5c70a31 0x92428c489b8af6)))) (q (q (q (w 0x3ac09b42498486 0x321e0bf85ac98cb 0x1812648c49509c5 0x169444a4c978be6) (w 0x32ae19386109953 0xaea656c1c30da5 0x325a657c2f90356 0x2a7449a4c9785e6)) (q (w 0x7942964a9d9136 0xcfc0d182149963 0xf2416d82dd0676 0xfcc1fd85a49967) (w 0xcc62fb833087e7 0xf241a087b51285 0xc7c194869e87f7 0x6940d182d8996b))) (q (q (w 0xa6614c864a996f 0xcf265cc3410c51 0xf2410a433d8792 0x26461e48990842b) (w 0xc52395c3c90e55 0xf2411743158792 0x27a61e489e8845f 0x295a185c3c90615)) (q (w 0xf245354a578792 0x24ee1e4893a94d7 0x1f424a1c3c91285 0xf2400447d18792) (w 0x26261e489888013 0x4a007c3c9001d 0xf243ca40138792 0x2cae1e48b2a8f2b))))))) (q (q (q (q (q (q (w 0x2ca255ec3c91579 0xf245ab4b298792 0x2dbe1e48b6e96af 0x26da141c3c90505) (w 0xf2439349b78792 0x24361e4890c8e4f 0x31aa637c3c918dd 0xf245254c6b8792)) (q (w 0x27761e489dc9497 0x1e621e4c3c91355 0x29aa4d5c17f031a 0x243904a6b8c82) (w 0x143a65dc013001e 0x32f62a081b70ade 0x32fe00480130da5 0x182a01dc07b0075))) (q (q (w 0x172c1594cc185fa 0xbc417c86569987 0x3316180878c85e3 0xb12663ccc30c0d) (w 0x141a664c1a50342 0x15e43154ccb89f2 0x333e038813a999b 0x852498c10d1261)) (q (w 0x275a668c27304fe 0x10343124cd38376 0xf264a183c899ab 0x24009800f0029) (w 0x335e1538a8c802b 0x85265fc00f197d 0xa7c5464cd98676 0x2a342ed875a99b7)))) (q (q (q (w 0xa5417e82b499bb 0x33860ee82d899bf 0x72219fc33f19b1 0x33660fc82010a82) (w 0x338e5fc85551799 0x169a4dbc641136d 0x2a343e54ce58b02 0x14ec66e4ce7834a)) (q (w 0x260e4c1852c99bb 0x15542954ce98a7a 0x604240813499d7 0x33be4f585aa99db) (w 0xa7c4fe8cb31551 0x26064c089e899e3 0x26024b7c63b12dd 0x9cc6344981853e))) (q (q (w 0x31d41004cf38a8a 0x103410a827f19eb 0x23243ad82590aaa 0xa942ed82df0a7a) (w 0x85c3514cf785ba 0x33ee29e85e499f3 0x14aa46cc8d914bd 0x10d43a1458b8b16)) (q (w 0x18c3b0442f885e 0x29662bd8a5899fb 0x26621b6c18306d9 0x1b4439249e793ce) (w 0xa840d9821499ff 0xc54680c2c30592 0x341601e86509a07 0x341e2bf81cd0a31))))) (q (q (q (q (w 0xd7258cc5631631 0x91c3084d0999fe 0xeee1dd81269a17 0x33d2686c4811849) (w 0xa94464840d19a2 0x33760ee8a8d19ba 0x33a2672c26119c9 0x186c4644cf583ba)) (q (w 0x343e0ee8a8d05be 0x2efa5ddcbbb152d 0x29241c24d118352 0x345629e8d0e9a27) (w 0x80c0ff824b03d5 0x345e0e582d08497 0x15aa68cc537186d 0xd944ef456b8e2a))) (q (q (w 0x328c45243658e4e 0x346e3278cb48e2b 0xd6268ec43309ed 0x68c0fd4a099412) (w 0x252c49a4d1f8342 0x3486133835c9297 0x3482691c66506ad 0xd7a477c42b11de)) (q (w 0xcb449a4d2584ca 0x30ee61d87249a4f 0x27ae2d289eb09c1 0xb721b8c371169d) (w 0x2a845014d298172 0x1542964aa18526 0x251439382009a57 0x25162c9852a8e4f)))) (q (q (q (w 0x226e4a388d51135 0xaea675cceb0a59 0x27744a24d2d93ee 0x24245014945842a) (w 0x183c19083cc9407 0x2354580460f8c26 0x294e5298bbe9603 0x327a697c26105e1)) (q (w 0x280c4e04c9f8afa 0x34c62c888cc9407 0x19325f8c4cd17e1 0x11cc4d4464d853e) (w 0x32262398c889353 0x26da641c4711905 0x332468149b7830e 0x340659d8d009a07))) (q (q (w 0x2c62525c0071495 0x153c64f4b198a9a 0x337629d8cdc993f 0x4a2525c1891495) (w 0x175c1704d3380c6 0x257e4af86769a6b 0x3152501ca0306b1 0x19646904c5584ba)) (q (w 0x164404f46598856 0x196a04fc4fb0a6a 0x1f8232dc26504c2 0x8344a24d21864e) (w 0x161c295420d99a2 0x33460d181a70fba 0xb642ed82a51289 0x338a4a2c1dd1286)))))) (q (q (q (q (q (w 0x6b40ad4ce384b2 0x1382657ccaf0576 0x22a40914cef99de 0x116269cc4e11a6f) (w 0xe644cd8d3b806a 0x6940d182dc9a7b 0xd64697835c9a7f 0x1ec07881669a5f)) (q (w 0x34546738cf69a83 0x1d6a673c1dd0a2a 0x33d629e8cf500ae 0x280a67bc24d0429) (w 0xe143ad4d43865a 0x338c5e64d458712 0xe3421083da99c7 0xf741cd43db8abe))) (q (q (w 0xa5e14b82b48843 0xd7a2afc0df0e41 0xbe617c82bb0432 0xf3c00780130705) (w 0xb7a1e7c3990726 0x339c2f24d4780ae 0x25440094ce78a7a 0x33a667487a892a3)) (q (w 0xdc1e9867301a5 0xf4e133875281a7 0x16a339c10919ad 0x335e1d38531082a) (w 0x352606d80eb0e31 0x1faa3d8ca330f61 0x7c0d84d4b984e 0x48c4fb8bc8803f)))) (q (q (q (w 0x27ce10389f29a9b 0x4a25f1cbe3177d 0x34b617d80cd1a5a 0x2f6a329c6530771) (w 0xd0c5ee4d4f898a 0x354e14d8a4c9aa3 0x14c22cbc5971aa1 0x78e2ca81e3074e)) (q (w 0x3da02dc09300b5 0x9e410a43a78172 0xa3e113828e84f3 0x108a59dcb3b0f59) (w 0x108e27084dd0932 0x6840d18c0f0e51 0x12660088007001a 0x303e2a6854f1951))) (q (q (w 0xee41d9801b0721 0x33c064864a8037 0x32a618d8cb68767 0x1432552c8f51549) (w 0xf8621d83e107ba 0x277e393833b13bd 0xd6248ec91d0f0d 0x1841c74d5185f6)) (q (w 0x323e0ee8c8e871f 0x355613686550d4d 0x1fe26abc3210d45 0xbec4d84d219a42) (w 0x23be19688ee9ab3 0x1792607c425181d 0x2a4268ac53d1a2a 0x1c7c6074a9181ea))))) (q (q (q (q (w 0x20dc44a8b6d0e76 0x11c45148b830c5e 0x303e44e85510a9a 0x125424f8af70f3d) (w 0x2b2c39188f51386 0x179c3178895084a 0x303c405847110ce 0x219c44c82cd10ea)) (q (w 0x11bc2324723913a 0x12cc30a4acb887e 0x2bde16f8c8d0636 0x1b1255bc589156d) (w 0x193614f86ab0c9a 0xbf439f86d114a9 0x19344058c0f96da 0x319c2a8854d0fe2))) (q (q (w 0x28e441b889908ea 0x208443387231132 0x27ec17e880a8c9b 0x1aac36249fb85de) (w 0x202c3cf829f124e 0x2db4177830113f6 0x1fc436888c114aa 0xcb430a874d0e8a)) (q (w 0x15442a6863f106e 0x153e44c85e70a9e 0x12cc2a784751131 0x208443387230c9a) (w 0x222c21281f28a9f 0x154429e8545112a 0x22643f884bd1436 0x219c391854f10ea)))) (q (q (q (w 0x1b8424d80d28a9f 0x182a326c0370c9e 0xf6403b47239182 0xf662a28b5880ef) (w 0x162422f8a491371 0x1e7e295852d05ba 0x208619a81cd1775 0x14ac294805903cd)) (q (w 0x16a667f85a883cf 0x27ee0d281a70bbd 0x2baa5ddc05905c1 0x1cc1004d5b8dfe) (w 0x10342e04d5d98d2 0x100c00783ac9abf 0x2f862638be09ac3 0x45a6b1c93d1791))) (q (q (w 0x12342694d658006 0x14a2246c46b08d2 0xe0a6b3c5910746 0x1a426b4c1150226) (w 0x48a348c5650aba 0x1a7a00cc1270032 0x166a6b5cbc515ce 0x12ac2284d6d8c46)) (q (w 0x17745f44d6f879e 0x70c540899a9ae3 0x35d65a484529ae7 0x2ee26bbc4970779) (w 0x44c0624bb981e6 0xd6a6bcc447054e 0x33021adc3270bde 0x105c46084f1092a)))))))) (q (q (q (q (q (q (q (w 0x35ee1ab8d230d92 0x17542f1852108c9 0x35ec18d86290c56 0xd6c37184c90c62) (w 0xb0a1adc4750aba 0xab417783011226 0xede1db86c68a43 0x2bba6bdc5350a21)) (q (w 0x81c0f0872b04b2 0x35f62408a688e57 0x35fe2f985f11631 0x16924b4c25d12d1) (w 0x15142f44d81993e 0x30de29e8c369b07 0x36162f7855d181d 0x35126c3c4751849))) (q (q (w 0x7740ff8b2300de 0x27a46804b238ce6 0x191c2a985be9b13 0xb0c16282e51276) (w 0x200a6c5ca331006 0xb646c5894313fa 0x1f7a2f0cbb10bc2 0xba42ac834716ae)) (q (w 0x442f2851f0eae 0x12c416c8cfb0182 0x115c03a80c1078e 0x142068bb10736) (w 0x2e402b89b9077e 0x100c23d85e10186 0x103403a80c10022 0x2e402b89b9077e)))) (q (q (q (w 0x133465d407586a6 0x824649451f899e 0x178610981a1034a 0x7ec12580710521) (w 0x68c0d0800d0412 0x30ec610424b841e 0x25b2148c2fd04ce 0x9742d387250da2)) (q (w 0x1ba42ae82910932 0x4400680070e5a 0x31843e3429185fa 0x1c36984790522) (w 0x1b4a148c011001a 0xa44372872587b2 0x11e4008800d000e 0x1c00887248523))) (q (q (w 0xc946914725801a 0x441ad87c3084a 0x157417e800d000e 0x974133849886b7) (w 0x92c2a187c68933 0x1ea424c851506b6 0x1cb437487250faa 0x1b7c23c85e10e42)) (q (w 0x92e00680070022 0x92c3e5853d0a55 0x1c8414885790f52 0x1b7c0d381a30bc2) (w 0x92e008800d000e 0x1c0088a5b0dd1 0x15143694291801a 0x1c00889ad0dca))))) (q (q (q (q (w 0x1b4a1adc7b9001a 0xd6c3e584998a7a 0xd6e00680070022 0x23441ad85e10f59) (w 0x3400380110dbe 0x92e148824b0fba 0x1efa148c5430da5 0x92e3b487d90496)) (q (w 0x1ba21adc47709e9 0x344c145e1864a 0x6a392c1a70346 0x2b2a2d1c55d0b46) (w 0x1254305496d8992 0x694622498388b2 0x6842874a5b8342 0x2e342344c21834e))) (q (q (w 0x11cc21f81111352 0xe2c2808982971b 0x260e5f4839a8a03 0x1a8a52dca5b0f59) (w 0x27843ee43f987f2 0x278631e86330faa 0x1e2c24a8c2b0dcd 0x18fc3e18a1f13c2)) (q (w 0x11fc1258b830fba 0x4400680070ed2 0x1e2c5b987be8f17 0x10943c4478b8ed2) (w 0x1c3c5885a93c3 0x11b23c5c00d0022 0x18ac2ea858d075a 0x100c1d64c3b8c52)))) (q (q (q (w 0x348e31e8c3c9927 0x1ba43b4872d0f7d 0x1e2c008800d000e 0x1eb462287688e5b) (w 0x1cb60d281a10e5a 0xd6a3b4c4bb09b1 0x2cea1adc6390992 0x28923c5c2ef05fa)) (q (w 0x1a62512c1a70342 0x28942ba46999a12 0x12642954a258a1e 0x1b443c583589a13) (w 0x2cfc162478b8df6 0x2cfe0d0800d034a 0x1b9c3b98a0b1665 0x1f6461a86cb0cf6))) (q (q (w 0x109427084b3092a 0xd4c125878b1386 0x282e0068011000e 0x127c5058b3f0f59) (w 0x32a43c5c78b1386 0x3400380110bc2 0x3cc18b478b8f16 0x8243d68b3b058a)) (q (w 0x69610981a1034a 0x24d42bc8d090f95 0x138437788d50c2a 0xc6c21281a70346) (w 0x8241fd87dd097a 0x1ba43ec878b196e 0x1f2e008800d000e 0x69c0d082091449)))))) (q (q (q (q (q (w 0x442cf82098522 0xa463ec800d000e 0xe6c1e18b830ab1 0x11c4003821308a2) (w 0x1bc2109c43f13f6 0x84c24a84d9142e 0x109421f89fb0bda 0x1b9c3ec878b0f6a)) (q (w 0x1c00882910dae 0x9042d24213801a 0x1cb45e887728523 0x1b9c42d800d0022) (w 0xb2c00680070022 0x84e10984b30f96 0x11b2197c32f1609 0x125c5a6478b822e))) (q (q (w 0x84c50287c28f97 0x27ee10987c30c7e 0x29ca505c4ad08b1 0x23ac2aa4a178992) (w 0x68c2cf852b0a5a 0x1f0c23a820f034e 0x1c00884990426 0x68c0d38ce9001a)) (q (w 0x27ec0d241a7801a 0x23642d341a5855a 0x83e2ae857b0bde 0x74446a831b1609) (w 0x9940238733196e 0x237c52f86e90476 0x17bc4d68709041e 0x1f3c3dc83550af6)))) (q (q (q (w 0x1b7c17e81a70dda 0x34003801113f6 0x1b7e3188a04834f 0x69c3ee82130f86) (w 0x1c00881a50e42 0x8243e341a5801a 0x1c008859f034a 0x129427941a5801a)) (q (w 0x99c1af41a78986 0x84e2568bb88413 0x2f2c20683410c55 0x1ee631c84c9075a) (w 0x4400381a510b5 0x11d423241a5801a 0x72c29886ec8f8f 0x6941c2896c8f9f))) (q (q (w 0x236614a8bf28fbb 0x1b1c45c88d30dd1 0x234e07c82fd06b2 0x155e2f3829f0aad) (w 0x155c23485ff022d 0xe1c1c2838308e2 0xf041e583c50e86 0x234c234496d834a)) (q (w 0x1be45b38b1291a7 0x11a446980f90222 0x25b439082fd08e2 0x1d0c1c383850706) (w 0x6941e083cb078a 0x216a4b6c32511a7 0x155c42d49fb88e2 0xe144b686e913f6))))) (q (q (q (q (w 0x6c22abc1a5070e 0x641598cc10aba 0x1a4c34086b71182 0x32d437d86f10b96) (w 0xbf442984dd131a 0xe1c1c186c512f6 0x3e408886f9034a 0xe1423284690966)) (q (w 0xf143ee8c63070e 0x234c0d283cb0782 0x17844fd85570e42 0x12645d2455791a6) (w 0x349c30a86ed0af2 0x109427086ef11aa 0x1b8c1968389097a 0x14f46a244998aae))) (q (q (w 0x140e1d885028bc3 0x157456184f9176e 0x17a42f785430dae 0x1d143a386ff0e1a) (w 0x1b4c2f086ed1a4e 0x318c23a87c70966 0xf141c283cb0932 0x1b8c0d283870782)) (q (w 0x15e43e744998aae 0xe244858667126a 0x1b1c46a81a5070a 0x354a333c32706ba) (w 0x6407e82cf00be 0x1af633d86bd024e 0xe1c1c284b30f15 0x1be624c811d034a)))) (q (q (q (w 0x15e4376853d0a51 0xe141c48615126a 0x3e435e47cf834a 0x11d44d98c628d7b) (w 0x1d2c47a86bd08d2 0x99413087cf0e8e 0xc9c36986f90cce 0xde436284990dd2)) (q (w 0xf041e283850796 0x155c37181a5070e 0x11e442d437990b6 0xf141e083790f02) (w 0x5224cc1a50796 0xbf4180872101ca 0x1b4c038818b0276 0xd641ae82670e52))) (q (q (w 0xf141e589050d8e 0x134c37481a50782 0xe1423480f90222 0x1e042ab86e3070e) (w 0xf2c1e283c106f2 0x562598499034a 0xe1c1c2849908c9 0x1b8c1968015034a)) (q (w 0x2e4c35140158aae 0x126619b86e886f3 0x216a2abc47108a9 0x12640d286d30bc2) (w 0x17862128c728933 0x1a5a333c543045d 0x303234bc71b084a 0x199c36b869711aa))))))) (q (q (q (q (q (q (w 0xe0c1c4859f0da6 0x318c24c86ed0af6 0x5456287431472 0x6941e583c1078a) (w 0x1d0c51c8c63097a 0xf2c1e28015158a 0x1b4a24cc1a50782 0x138437788d50f9e)) (q (w 0x126624c84bd084a 0x2b1424c8a2f18c5 0xf041e583c5002a 0x11bc2284499834a) (w 0x126624c885a8ccf 0x2b1424c81990dc5 0xf041e583c5002a 0x330a00ac85b034a))) (q (q (w 0x126617683030356 0xf041e280151615 0x152a00ac1a50796 0x11f4505454b88fe) (w 0x1af60c688e88d2f 0x17e42fd820d0a51 0x2f6c2c3853b0ba6 0x154538420d8c6a)) (q (w 0x1b9a362c29f1556 0x1b9a36bc0d901d2 0xb0a376c109021a 0x1bc37346f981da) (w 0x324268472980d2 0x2fa428584548f03 0x331a3e7c2c90a17 0x1f323eec93d1182)))) (q (q (q (w 0x21ba3e6c47f1306 0x23a658e88d3887e 0x242e24d84a10d45 0x24d641486ab10dd) (w 0x266417b83071215 0x10fc2ef85ed0c0a 0x24d46838b9310de 0x1bf438189470e76)) (q (w 0x1514451855d0a0a 0x6a442e889d0bd2 0x1b8c613889309f2 0x3cc07082bf0f4a) (w 0x6e461384fd11d2 0x2e4217bc1bb1112 0x11c443748e9893e 0xbde452881105ee))) (q (q (w 0x107e20f849d09c5 0x1fe2485c3a3156d 0xe469d42f785ee 0x25b631e8ba6926b) (w 0x25ee4e187dd0de1 0xc2a4c1c56d0a19 0xbf44bc427584ea 0xac48f893492f3)) (q (w 0x18fc61e49b381d6 0x179a505c83f13f7 0x31c2512c47f1366 0x4dc07c894f052a) (w 0x1adc1588828929f 0x2efc37187071262 0x157451980c701b6 0x7dc44481c9129e))))) (q (q (q (q (w 0xbf451288ad0a86 0x30944518a0b06a6 0x309c44982ad0352 0xd4c12a42b188fe) (w 0x4444374255811a 0x95615882549263 0x22b40f789310f65 0x1e920f7c47f187a)) (q (w 0x31c07382b9060a 0x234e469850a9263 0x81c105822b06a1 0x234c075812b0392) (w 0x7bc23f854303ea 0x23ec35a412b915a 0x286c6268931093e 0x15745f141f5914a))) (q (q (w 0x7d42a188891262 0x1e940c487630856 0x4ac6438139026e 0x6a40f78829052a) (w 0x11fc6138893055a 0x95441f82b110fa 0x4ae45188a50ff2 0x4ac2a2863d1941)) (q (w 0x1fe44528255107e 0x4ac0fb88ac8257 0x49a095c8a50ff2 0x7be02f81cf12be) (w 0x1cec15985cb14bd 0x2efc38387030d6e 0x318444441f58aba 0x11ec613889303ea)))) (q (q (q (w 0x155a12ac2fd10fa 0xd42ab42b1887e 0x21ba1a8c43f0072 0x23b438245579452) (w 0x15746038bbf0966 0x224c06f88890dc6 0x286c613850b0a86 0x21bc238843f06a2)) (q (w 0x18f443e88a3084a 0x1d8e0d485570c7e 0x167c469c6470aad 0x21ba476c76309aa) (w 0x228c2a288fb9436 0x95445148ed91da 0x23b412ac87d12de 0x22940d48763107e))) (q (q (w 0x95441f47638ff2 0x9560d4887d145e 0x12cc6c184231145 0x21bc3b9864b08e2) (w 0x3e407d80ff00c2 0x19fc47a8bd71a5a 0x227417d82bb0d6a 0x108e06681a910ba)) (q (w 0xc1424f897b1145 0x6a42ab883f0c7a 0x1e943c382550846 0xbdc3fc812b0ec6) (w 0xa9410a412b914a 0x12ac6b042559966 0xbde27984f5094a 0x108e206841108d5)))))) (q (q (q (q (q (w 0x49a2abc05f1591 0x2d3a3b1c05f0086 0x12a400448ed9a56 0xe8c51f4931895e) (w 0x257e2558d1c929f 0x2fe05c80bf02c1 0x182a0a6c48b0299 0x1372183c3070aca)) (q (w 0x25da4b7c8f5189a 0x18ec27849778b96 0x13ec6bd497b885a 0x289607387a49417) (w 0x1a5a01dc3990075 0x11fc09a469781ce 0x110c0708452947f 0x86c10c82ba9557))) (q (q (w 0xd405d83848437 0xa5406689c08177 0x241c1fe86108577 0x32c02188d50c9a) (w 0x2d1c25086c70042 0x284c1ac89791382 0xaec2f7829512e2 0x2faa021c301064e)) (q (w 0xaee5e7845509da 0x4ec229802d10ad 0x6042568697173a 0x3042858c448d2f) (w 0x13b409a8b9d0706 0x1162060c45314ee 0x31145ce8b9909da 0x1774221838713fa)))) (q (q (q (w 0x212c15d40c18182 0x1712060c0c11366 0x12c215dc56d0a82 0x32ea42bc3bf078e) (w 0x25c6243840507be 0x125424f891308a5 0x29de51787fc9367 0x262e423898b120d)) (q (w 0x1c7255bcd0d0fbd 0x150c51347238e46 0x309c3ef4ac58fbe 0x306a582c4811593) (w 0x99c1018755006a 0x203201ac06f04ba 0x96c04a4b0b956e 0x2cee24088ea84b7))) (q (q (w 0xd40ff81a914a5 0x2a5c0e587df00de 0x203440b855d06aa 0x2cec40885eb0c76) (w 0x1ff456288070902 0xd6582880917ea 0xbe09d802f015d 0x1d54037818b18f9)) (q (w 0x2adc40682670fbe 0x7a440845eb8902 0x1d542148a7914a7 0x17ac240813b00d6) (w 0x1254403855d01d6 0x1c8c40045eb958a 0x62c0c08755108e 0x2b14403855d0bd6))))) (q (q (q (q (w 0xcb44b945eb892a 0x29dc2f58b0a8e47 0x22c446b89988bd7 0x18c469848d78bde) (w 0x29e62928c7e92e7 0x2b0c1ce8acb1005 0x17ac2e887fd06aa 0x14f44048ac5100e)) (q (w 0x1f7c0f48811006a 0x1d540c5802e8ba3 0x288420b842904ba 0x17bc2e884b3176e) (w 0x1bc40481e91022 0x12042ae87df0a7a 0xbe01a8ac5100e 0x2c2a01ac3010e45))) (q (q (w 0x172c5a3402f805e 0x1a43ef45d1939a 0x33b409c80d70e42 0x1fec4aa84810302) (w 0x2a6c45745eb805e 0x1ccc39088d514a2 0x211c09a8a5f01b6 0x17ac61e8a7709ce)) (q (w 0xbc24087fb12aa 0x2b1440385ef0966 0x211c5bc45eb94a6 0x201c53b85ef120e) (w 0x17ac52984b3158a 0x1eb407386968bd7 0x16922f5c5eb0902 0x17ac58548478836)))) (q (q (q (w 0x43c08587208bd7 0xe74387880892ab 0x1eb44aa846b0892 0x203431f87fd1006) (w 0x201c01785eb0c76 0x18c44088481158a 0x171c5a1402f940a 0x15742d288db0e3a)) (q (w 0x17ae25e88d688d7 0x85246dc47f1591 0x15545774a5184b2 0x3da395c45f0e56) (w 0xe9c58e4a538006 0x1b0c386899e94ef 0x2a6e21483ba933f 0x294255bca391005))) (q (q (w 0xb942e285c30466 0x2b1613d81c894a3 0x251c380850311bd 0x140e27c87330e72) (w 0x2e92582c3a91779 0x6644014a7d94fa 0x267c3a34b0b901e 0x299a4cfc6110e9a)) (q (w 0x12f45db4a678c7a 0x15746138809084a 0x2c2c40885ef100e 0x203c63087df101e) (w 0x18f460f4b0b8fbe 0x1f7c585880d1677 0x200c4078471101e 0x295c13a89889617)))))))))) (q (q (q (q (q (q (w 0x2c2c55b880484eb 0x12442ac4989901e 0x22ba175c2eb0bbe 0xaa40624491953e) (w 0xaa66b78cba818b 0x119a52bcd3709c5 0x2fdc1d64a9f8a3e 0x105412d4ab796d2)) (q (w 0x18402f864e84b7 0x1f0621f87c09617 0x22da59fc63717b5 0x179c40748cd919a) (w 0x13a640284e909d6 0x101e20384031199 0x179431285b50875 0x13a426a83df12e2))) (q (q (w 0x122624483c7101e 0x12f419688e509bd 0x13a420b88fe89d7 0x20442f789890ffa) (w 0x10fc23244898912 0x100c40185b588e2 0xf7c4b884891976 0x2cdc2da4489901e)) (q (w 0x100c2da48e587be 0x204424a84ea966f 0x200c24488e50c5e 0x105c4b889890ffa) (w 0x105e27484d5101e 0x12261e384c31905 0x145a274c18b18bd 0x10ac26f44eb993e)))) (q (q (q (w 0x239625e84e08857 0xb562ee82d508d9 0x3122023c04703a1 0xa341b941d1877e) (w 0x242e299890a86e7 0x25c61008ac503fd 0xb72562c3a908d1 0x2ae25a1c2a70226)) (q (w 0x356c38e4ab981d6 0x28a25a6c8010aba 0x2d344068b4f8c5e 0x1d5421389a71022) (w 0xeb442b840f12b6 0xe2c08887fb021e 0x105c24a88db1012 0x1ff4239843f179e))) (q (q (w 0x201c01788051312 0x3ac40782b10732 0x256c4ec48db92aa 0x12c44088413134e) (w 0x1194243851f09a6 0x201424a841711b6 0x203c0178bcf17d2 0x25540758473087e)) (q (w 0x4ea209c1110ff6 0x1a8a20bc0eb02fe 0x2d3c40848db896e 0x150c4564955901e) (w 0x157440387df13b3 0x137c37888c10c16 0xc044aa880d084a 0x204454f8be91226))))) (q (q (q (q (w 0x26cc20987730966 0xbc402843f08e6 0x25564c487fd101e 0xbc54fc6471451) (w 0x203c4aa860d1312 0x244c0bb845296cf 0x1ccc58082de9227 0x326c4c589af0ff6)) (q (w 0x53c18085ef1882 0x25543068b671226 0x2f9425988051366 0x1dcc01787fd08d2) (w 0x11cc209880f1312 0xd5446f402f887e 0x104c63088068827 0x10fc3e387df073a))) (q (q (w 0x2624323880d0ffa 0x202440b860d1452 0x1bfc56944139592 0x1d14403838b0f8f) (w 0x139460682a908a2 0x104c25984c3098e 0x20343238ac91012 0x28a44c4860d087e)) (q (w 0x104e0e8839a8553 0xaa61548d830fbd 0x154a2afc0f10abd 0x2e41c24235846a) (w 0x205e2da8c070ee6 0x1372489c5390bd1 0x2c5294955897a 0xaa6154880e8017)))) (q (q (q (w 0xaa61548471101d 0x2bb24c5c5f90b31 0xfdc35149b38732 0x2d8450684e1048a) (w 0x1a0434588b90df6 0x48c17f82f30cee 0x2ccc24b80c71626 0x125440587ff101e)) (q (w 0x201428f83d10966 0xbc3b681010992 0xaa440887fb064a 0x220a529c9890ffa) (w 0x2bac283838f16ba 0x1a0437f86dd0df6 0xe3e27c86790cfa 0x2b43ef827d0791))) (q (q (w 0x31c3d68d330eaa 0xf2630e82de815b 0x134404838f0159 0x201c562839d00a6) (w 0xe4c6b483dd177a 0x2ccc228855f0716 0x202c3ff8471179e 0x147c52983d10f5a)) (q (w 0x10fc017876d092a 0x201424f878f092e 0x2b615488110992 0xd741af83291929) (w 0x2b4407435d95f2 0x2f3c40b8b32815b 0x203c1c7c43f08e2 0x2b63d68495015a)))))) (q (q (q (q (w 0x1b84283c41916c9 0x157e4918c6e8a3f 0x270a12bc2570129 0x116c31646dd9186) (w 0x1e3e39b84528eab 0x1ffe37f88c115e5 0x1e02404c2590b35 0x175c16c4781819e)) (q (w 0x89c67b480b8c5a 0xa44cb422785ca 0xa60dc81dd0a7a 0x220e5f28b8108d1) (w 0x230e07d80ff1a35 0x248e07d80ff0c9d 0x7843b3825905c1 0x294e17289388ecf))) (q (q (w 0x2f452980c31155 0x24e405c88aa817b 0x2f42ef82e705d2 0x275a05ec29f09f6) (w 0x8540df850f0466 0x2f400884fb03c2 0x30c14f8d288187 0x143c11982c69157)) (q (w 0x2a4c10a4a53837e 0x30c29588ab14a6 0xa7c27d8011017a 0xf3c4c1800e817b) (w 0xb8417485df0882 0xa7c29389b900ae 0x13ec5848ba1042a 0xe0a061c5890e4a)))) (q (q (w 0x1b4a293c5111336 0x79429381c317f2 0x13ec05e80c30a5a 0x70c29340c38e4a) (w 0x14ac29481e5070a 0x22ae39280bd09f6 0x70c372c0150dc9 0x113428841c38a4e)) (q (w 0x250c2ef81bf14a6 0x1d9c17085550c3e 0x70c0f2852d00ae 0x1c9405e829f09f6) (w 0x30e45580c31156 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,810733705035423879),(7,119860593524871),(9,119860593524883),(10,80273342496881),(12,153933305790469),(13,12102523333613684621382),(15,1315106069726666765),(18,128450877253388956818538501),(19,515044718053547161499015979150),(20,9187518980838741319813),(23,118209580834868),(26,69825162911773),(27,548888),(29,69217054412140212074381445),(32,1288081174635429895),(33,4685950412020546707485),(34,1612345298024325127),(35,32039153918684608174850087),(45,59848285179029953738506375),(50,7969714099905612619911),(58,338959623313445781535389545468260572995636),(59,9887945740058032709636),(60,9887945740058838016004),(65,62871706577752443885592712),(69,108313439240333),(70,136905372278937),(79,1148554809681158351),(86,118209580343348),(91,15237379929192538488851),(93,7342610376390283010182),(94,8560329707621518319763),(95,6936696433976968110220),(96,5213156216206833448169182579597460),(97,8560329707623598710965),(98,7748474768760792842387),(105,1033125766064871882756),(106,19949194611137382822494212),(126,1396149973036507155),(141,117659959222405),(149,17047003262),(152,1008912431551160473),(159,65287455004398081054048273),(160,262466865186185465618499870747),(164,8080475631340185878675),(166,121508518387858),(173,51177427936563469212387987540404125700),(182,85837238488378480580075540),(187,1144037465621504206),(203,16712007905),(204,140204444410049),(205,125357547167876),(206,136905372795073),(207,67707889651728349851230341),(210,1335409),(211,9445746396066469306528),(215,1315079681447600132),(216,1315106069726666756),(224,8707908163811694452869),(226,810742502202318980),(227,8412530547011920011396),(228,1026919682631049348),(232,139653010940109),(233,32040297616812779986280454),(241,1040455772629491847),(243,71939646596776408078729384),(244,140204444491929),(245,1035927981531652230),(246,1657386790648406055),(247,3800277004653141606407),(249,38387896287281850679541840),(250,4169428086949341995044),(258,1806001728584532012),(260,1441214007528095761),(262,77077913371531361771659426),(263,4685981958111746293808),(265,123709488013469),(266,102266259734690),(269,1387137825576951828),(275,105016045478050),(279,8855482116403384385732),(282,130307430383757),(287,1288056434617171990),(292,1612345298024652847),(293,12886237208),(295,1144046262788145329),(297,13825794191),(298,7121267466852751392918),(299,113262516625542),(301,16040190086),(303,175926222905361),(305,1441187618913361937),(314,77378373722796522057474193),(316,8892168410377017901201),(321,9408924951217087725728),(327,8855301950424768430248),(328,13577312604387119865903),(331,1387141674538803220),(332,15089733919010300411908),(340,118209580621876),(341,837769598330101906),(344,136903627669652),(349,77380144817418472820965545),(350,118759403888787),(358,140204444491991),(362,8191322751510859112615),(373,1144038564260364443),(374,1711434936193818669),(376,14905446628856040955950),(379,77379738971042150021128352),(380,11807303351597028188180),(387,1711429986982141981),(389,869298643609600157),(394,851279847053607069),(396,103915929854108),(407,1720444884026351671),(408,210015244501051),(414,1148524020670759074),(415,869299743725289634),(421,139650863194294),(423,140204444491992),(424,136903627415685),(426,13245334264205454123073),(429,77077323003654061233012889),(430,792313664997628419433094979632),(432,999917878961578119),(434,77680605177708426292412578),(437,124809335308436),(438,7121298999746992775313),(440,591805464999363113123472277638),(441,77380144655278989489971345),(444,487303126926414804873430394193598350737452),(445,1491011),(446,193520556818509),(447,1031424932129874068),(448,8560320698775277699221),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(455,1121518367771648162),(456,1459221259950268420),(461,125358017388676),(467,6641530511650326749316),(469,1927591222076416020),(470,126457663250566),(471,126458200121478),(473,15089733919008555704326),(475,1445725307562344510),(477,360325355262885896),(478,15053020595190753755202),(480,923326993851793540),(482,932334193106534532),(484,9482774994399517786262),(485,986377388634980484),(486,314470321470415540720478142508),(487,125908712800453),(489,756683909819277361),(492,1148554810352140457),(493,15827815377532200001548),(496,72544109497576526230200526),(497,594278926303732231058777817224),(505,1657386792527716423),(508,2150170653798176453410861072367660),(509,1148522920622260288),(512,128452427041132916653998094),(515,77380661294731738014687439),(521,9371972933319761895556),(523,7969862720892540354693),(527,23623114829),(528,125358352932996),(529,1076479072627450006),(533,12987016787982040137745),(535,1117016417277452433),(540,72846082459336082153635976),(548,69823657410009289765077124),(560,103366241173637),(565,4169459612148881293380),(580,1121522766153736407),(582,76775054659769705311027350),(583,122608030015634),(584,4685896368825488080944),(588,14020912666833674739757),(593,262472305979671133941301526556),(595,77379554476576516559077533),(616,1769950938648330244),(628,8302007703607811686545),(629,59485244978705468047328412357676711980),(638,15436906723),(640,114855922523417888942424101),(641,14056914439506230026321),(643,23623114831),(645,1049457474527338644),(653,14130669886753909030948),(654,886432171481282684980134993958),(655,119696643127111072675889218),(656,815249399357120573),(657,576949881743031782161245421718),(658,3137893),(659,70126147164337937719640198),(676,7969961829224420925593),(677,75263897394255869184082073),(679,876598),(681,130307430383788),(682,1144046262788087982),(683,18790686727),(684,139654822838458),(687,631424986791600399434116333730),(691,195719848542285),(693,277331515939669825596911108140),(697,71637304344289428509073540),(698,131957301805228),(699,1144045712428294318),(709,8892375605650314879142),(715,9445881507353221144751),(716,77380661420845722727334094),(717,1144046262788145326),(718,1144045712428351662),(720,4685981938318121033781),(721,99143871207526042492780593),(724,11843318662559812943920),(726,972865490979594390),(730,136904097587398),(734,9445818464106941358256),(744,3984789487985929674774),(752,572024230469492833),(757,4685981957011966492727),(762,1720444883154198590),(766,1017933926738911410),(767,118210654806169),(772,1878056576125116461),(775,63473212966837899587181743815665393708),(784,9408857413717297979570),(787,9408965514403885097150),(805,1842008532686258180),(806,2150165698411241641351949769031684),(807,1787965337157812228),(808,1823994134176776196),(809,360326454774513672),(810,1751958533056086060),(811,1819512527466643500),(812,4169401060404111065105),(813,15089945617330784911409),(814,6752192951792697843736),(815,1031445275443626117),(816,1612356293946564646),(817,2213848007114865426452),(818,1445717610041311280),(819,1013430876867543236),(821,3318029),(822,3481873),(823,3547409),(824,14352044320389790793794),(825,1040432130579177619),(826,1612345298225864751),(829,3449113),(831,3514649),(832,3547417),(835,228706002673756),(836,3547421),(837,3383583),(838,3514655),(839,3547423),(840,6247261965319256811479373325680646),(841,3252517),(843,8302007699759789449364),(844,4169459609948045951024),(845,14942340130748496445506),(846,3252549),(847,1783483730447679532),(848,3350833),(849,262470492037476332793191841836),(850,14647012062339038109700),(853,968374537145360519),(855,292764214899187720),(856,3121461),(859,3547445),(860,92368640614409),(862,77077323035185857238147225),(865,3547447),(866,1148524020133961863),(872,3547457),(873,92368775725188),(875,963869836328476806),(877,3449161),(878,209464549187676),(879,17114800353),(880,14610298737421724516418),(881,1143994578694602878),(882,131951194325124),(883,117657543164036),(884,819735405523927094),(885,549710667369995814319500083332),(886,963870935840120964),(891,3579082725450198777904),(892,103366241173657),(895,3416421),(896,3449189),(897,3481957),(900,4685981958111746293798),(902,3449191),(903,4685981958111746375745),(905,2941239),(906,1144050651304042549),(907,2271899778577775274351287710793772),(908,1008886589873487968),(911,3481969),(912,810728206269186100),(913,69825162911804),(915,8560158547195238596744),(916,963863239258685577),(917,5152326320672602181024429347627174),(918,1335320),(919,1026939474309972100),(920,2150175605558518084890695901233196),(922,1715933587817988144),(923,1777688),(928,4685981961959567392816),(929,136354073264332),(936,16711884824),(938,77078245444445487419154622),(939,137454121574547),(941,8560329705973257527465),(945,153934245339143),(948,1585320401323032655),(953,136904097587350),(954,1724912745834758166),(960,14499438108649850052614),(964,193520556703773),(965,549710364954037452123342520454),(967,120960373129240),(970,1148541615004549255),(975,596757225156504635872403407014),(979,13245334269153927553118),(981,1148554810352263394),(983,436900845599203336),(984,9372026958920956649616),(985,636366469308212113727013699720),(987,9408969986663605567636),(988,347126234128313064970096546819989669298310),(989,1121528263174127640),(990,9408924968811891458255),(992,122060220711065),(994,1148554808607236246),(995,1878063173933506628),(996,1085494515534733448),(997,208914457829467),(998,75264044932163715499982980),(999,8597155631329501946004),(1000,9408663734191759048854),(1001,15053034108739421585474),(1003,1085494517078286505),(1005,1035946675980648595),(1006,1878051626175340580),(1011,92369245610118),(1017,118757188673605),(1023,1878060425019949116),(1024,1657386792057839633),(1028,1144046262788145343),(1029,9408911456361728368806),(1034,4685968444013859700798),(1035,9187478466033005797508),(1040,38387896273771052065546287),(1041,62870046267194771252543621),(1046,65289927183388373549236359),(1052,126457663250575),(1057,824258248953725061),(1059,1657386792662171727),(1060,195728371490883),(1061,116010624778388),(1062,1711563578248929325),(1063,77380144799411771899838671),(1064,17614096554156082120614521895129235460),(1065,62128581517357),(1067,123160135065756),(1069,136349240836228),(1071,6752265019837868286089),(1076,14093884496543895789647),(1083,1950094376470626329),(1089,8486475169637499846793),(1094,2271793298505211346584496205070345),(1099,1720444884026400827),(1101,15237582624166085640230),(1103,208914457518133),(1107,175926223011895),(1108,2892057),(1110,16712007833),(1111,210015244501054),(1112,210015244501047),(1113,34156213174253781957345348),(1114,4686022490505305563183),(1115,9408812373322977894598),(1116,3383607),(1117,1265545583842869270),(1118,2287643992258225815572),(1119,210015244525623),(1120,3416445),(1121,262463238002884740209696759812),(1122,4501491996077509541968),(1123,549498534677430364),(1124,1071984270166614182),(1125,14093884496544566927422),(1126,633902377916765230322947842246),(1127,13023973324872827199510),(1128,136904768675993),(1129,9372067517708096766078),(1130,3383679),(1131,4685981957011765166135),(1132,292768064330965014),(1133,2150175607069564678944540112306220),(1134,11363464594523139842073),(1135,1612349146651205702),(1136,1013430876531761305),(1137,125358822563987),(1138,193522570109008),(1139,210562987049040),(1140,508962289739923485),(1141,1148554809748234456),(1142,70126220951332925597876375),(1143,4685981954812741689361),(1144,9445881521099398504638),(1145,1878030185027371028),(1146,3514721),(1147,2892097),(1148,1445688469291941924),(1149,139654688735358),(1150,210015244632158),(1151,572024229395562561),(1152,1589803657367797780),(1153,210015244632126),(1154,15237582613718174720022),(1155,1720444882952658999),(1156,3137857),(1157,1085494519158989007),(1158,77379554359460933263442077),(1159,170978420686903),(1160,508960090381402120),(1161,136905372786904),(1162,11363649242107861958661),(1163,92369245610036),(1164,1724940787072729168),(1165,3514653),(1166,1143996227424518168),(1167,77681785940487368946647176),(1168,1116979029519540358),(1169,1787965337627713540),(1170,824256599686299783),(1171,103366241001619),(1172,12617949331),(1173,963858841480667152),(1174,9445818439365111021737),(1175,120960776331412),(1176,121509860581509),(1177,104465886789779),(1178,120960775921797),(1179,140204444623017),(1180,103366375415956),(1181,105015844151461),(1182,3416373),(1183,1445691218205253670),(1184,8781695141206178586793),(1185,1148522920622260386),(1186,77077581330114941900103842),(1187,3383655),(1188,116010759012502),(1189,13245334264205454065726),(1190,4685981958111746310192),(1191,8523409190731657134287),(1192,75566055071188231870718099),(1193,8560158544446727987336),(1194,193522570109020),(1195,117658012950661),(1196,139654822863034),(1197,7674552683927042113669),(1198,752170963269247026),(1199,9445818456959042035872),(1200,4501442432289399349273),(1201,169882734526524),(1202,4501419918139754577940),(1203,1711437683899146269),(1204,1873594759349370960),(1205,4686022493256701952060),(1206,136905372770497),(1207,1932183892480761948),(1208,574473094121388434720839237764),(1209,77078208519436541124829391),(1210,7969754636151019479173),(1211,176477790765107),(1212,292768064196722724),(1213,75264524615086170844102863),(1214,140754200305879),(1215,436900846270709768),(1216,7121294493398921978018),(1218,3137847),(1219,549492487161815069),(1220,12953485364),(1221,77380661375804228358594766),(1222,549492487162134588),(1223,549492487027818556),(1224,8855482116403384385669),(1225,1387141674270367780),(1226,114861087454136391097090084),(1227,100617461989524),(1228,1711434936194211932),(1229,1044961022799282309),(1230,1441221704109449264),(1231,38387896273771049448300582),(1232,1396149973036736550),(1233,4686022487209388245054),(1234,1724931989905834064),(1235,572010485164671031),(1236,122060220588185),(1237,869283249036984348),(1238,38387564200832184520990773),(1239,208915732856892),(1240,69825498456124),(1241,1031445275376517253),(1242,486442092244631612),(1243,8892344059559316570269),(1244,117661570228358),(1245,1080989267109191734),(1246,549489736436662332),(1247,11806425149670295044113),(1248,2398355985748044693524),(1249,193521630584924),(1250,9408924972660920205478),(1251,1477242804882251784),(1252,140754200363223),(1253,1148555905367113890),(1254,549498532529684540),(1255,549498532529610800),(1256,62267022338551338585211014),(1257,153941761531924),(1258,1878060425020145700),(1259,103366375415972),(1260,136904566972569),(1261,176481749901320),(1262,1040433780048076967),(1263,8560158545545971155080),(1264,193521630584861),(1265,436899746759081992),(1266,1477242806694625348),(1267,114861087454136391097352260),(1268,869298644079460514),(1269,4169459615997507649616),(1270,4169450602750603296816),(1271,194069171585092),(1272,508960090381402180),(1273,105565935550637),(1274,153935319080980),(1275,2531609),(1276,153933305790481),(1277,136904298733721),(1278,99517749108884),(1279,864776894657568821),(1280,14093884496544566927454),(1281,38386863053418398359134228),(1282,17181909217),(1283,1396146124410372121),(1284,2398355985746165399560),(1285,1121523316177797284),(1286,1396151622304055321),(1287,16711884968),(1288,7084410011351044554900),(1289,572007734573498423),(1290,176479200354396),(1291,140202833797270),(1292,1261037034399662085),(1293,16712007895),(1294,62870636653085369849487502),(1295,69825498357789),(1296,4685981960860659859504),(1297,1878051626175340564),(1298,1143998427991883804),(1299,136904768757913),(1300,17181909207),(1301,118761685811348),(1302,175926222913565),(1303,16711950529),(1304,136905372795105),(1305,139650863194285),(1306,1121523316177813670),(1307,117657945956485),(1308,136904298913985),(1309,196271013724220),(1310,864796144500572316),(1311,1121484278414360724),(1312,972895730301067411),(1313,1117010917370028164),(1314,9408965501208202059959),(1315,17047683195),(1316,109413689344135),(1317,58337533764408135539343493),(1318,262463237744553761983627837444),(1319,138003474841748),(1320,633898146454972586095898132642),(1322,175930383802428),(1323,3579082725447514112020),(1324,13208440781556264263750),(1325,10939998260),(1326,77380144799408473029337248),(1327,1711434936194211900),(1328,972865490711134341),(1329,1441214007528112173),(1330,136904701681880),(1331,1121528813870317761),(1332,1121528813870391512),(1333,72846082535909922618753184),(1334,1040435979809603759),(1335,193520556802139),(1336,1148524020133937318),(1337,123709958054038),(1338,1044962122310688903),(1339,564565947656835839992481898628),(1340,1607854893543776318),(1341,8560320698771720708229),(1342,633902378322665666335762530401),(1343,124807187701924),(1344,124806717800596),(1345,1116998822943662096),(1346,9445881521095975510191),(1347,572010485298987070),(1348,1040432131183132807),(1349,9408956492909435797708),(1350,1040432131183288470),(1351,864795044049420444),(1352,125906229543045),(1353,131403921899695),(1354,100617462079638),(1355,1612349146651205670),(1356,9408852906269715611798),(1357,4169270419178391740424),(1358,945894395627069980082441085022),(1359,9372067517708096954560),(1360,14094136722313894936627),(1361,990910679371653277),(1362,235859270705246),(1363,8855301943827497287845),(1364,9371810781190369230996),(1365,120960776052883),(1366,136904298922177),(1367,140204444623079),(1368,104465887043719),(1369,9150657041529354633318),(1370,1153061708312854707),(1371,77077507502626044578029774),(1372,972892978501722245),(1373,819740898450972726),(1374,9408924967160811716770),(1375,1035913683047817277),(1376,990910679371653253),(1377,13208440776058035019846),(1378,8523368657784918950023),(1379,53199119357155448965939336),(1381,123709958054086),(1382,136905372655785),(1383,1396149973036736537),(1384,1724930338490368022),(1385,1603343596663906372),(1386,1711437684973281340),(1387,25502244956),(1388,208913383784507),(1389,208913383776285),(1390,1720444884831576111),(1391,66498852615657145986392072),(1392,1396146124343336982),(1393,14020966698481915232301),(1394,1711423389912408109),(1395,208913383825467),(1396,77380661380308928101482672),(1398,120960709066900),(1399,8781695141205171814550),(1400,175930383802427),(1402,108312969494662),(1403,945851479941213921694813511790),(1404,21475369019),(1405,1477234008655077393),(1406,631424987049895369756034728126),(1407,990910128676315293),(1409,1396151622304153625),(1410,1040450275608289415),(1411,8265123248501995831444),(1412,8892375605650314944687),(1413,1787965337627672585),(1414,1148548762098712766),(1415,74961592143371466979074180),(1416,122060220711062),(1417,2398355985746165415956),(1418,3578974608819686088712),(1419,34155881087819509095997493),(1420,34156176199688194714189870),(1421,170982581739575),(1422,1026939476390346884),(1423,508962289740382268),(1424,8412562074958963245224),(1425,70126220757662197494333593),(1426,67103352950441142543122578),(1427,69825498677308),(1428,1026940575633998021),(1429,8412697201091672653972),(1430,549492485215731741),(1431,122408425186410819356295234),(1432,119688342092277903713206338),(1433,136903963369620),(1434,1657386792057962544),(1435,1121518367436054735),(1436,1896029188494884872),(1437,1121528812863496361),(1438,3579091732646768836616),(1439,9408965510005369061569),(1440,869294244891959444),(1441,118209782268051),(1442,3578961117264472154137),(1443,2398355985748178911254),(1444,896315842521899142),(1445,34156139337734042524713008),(1446,4169428086949878964241),(1447,140204444623063),(1448,4686022494356415168604),(1449,66498484090639526938181777),(1450,9445881521099398168751),(1451,815249400767201437),(1452,1148554810352271576),(1453,1144046262788169902),(1455,130307430326404),(1457,11437445232199360462895),(1458,193520556703823),(1461,1585320401322893335),(1462,1711434935858372661),(1463,557138307421240675575851663511),(1464,14966907031),(1465,140754200223897),(1466,193520556818449),(1467,4685981960860659843152),(1469,237501760110652),(1470,122607224676495),(1471,7969961814378463568020),(1473,140204444418241),(1474,1715924790651093072),(1475,8191327264458147291289),(1476,4685909895567288737821),(1477,7969961822626344386713),(1478,1035946124077375622),(1479,8486475169637499846790),(1480,508962289740382244),(1481,1612350795918622799),(1482,4169459609949858037808),(1483,7969961801733609947271),(1485,3984960646214394019876),(1486,972865490711117959),(1487,8412530547011919970436),(1488,8892375604550803300525),(1489,140754200436967),(1490,9187550532977523703905),(1492,1121526065091354820),(1493,118761685827734),(1494,99517077823622),(1495,9187519006128649724039),(1496,1121527164602982497),(1497,140754200355045),(1498,1657386792661942317),(1501,7342659925882862485639),(1502,972895730301067399),(1503,1603340847884836900),(1504,194071050813500),(1505,62128917159996),(1506,1711543786435780653),(1507,1126026915805282482),(1508,1387141674270367764),(1510,1071983720276615337),(1511,120960776290437),(1513,572010482681200662),(1514,887312492832915590),(1515,1261037034668236822),(1516,175926222970928),(1518,9445881514501254799550),(1519,9445881516150522241214),(1520,77379554463065167384281233),(1522,972895731106570390),(1523,9371914347487110922366),(1524,118761350340756),(1526,9408879927867479834831),(1527,140204444549313),(1528,1148538315932745878),(1531,999919528296767623),(1532,1040457421293019305),(1533,1153058409308528856),(1534,1396185707164639257),(1535,1950128461331210265),(1536,100617461989533),(1537,140204444549345),(1538,999917878962176135),(1539,136904097587335),(1540,3468267139274218094614),(1541,972895731106242695),(1542,1720444884228038750),(1543,572024230133637173),(1544,1130525566757953671),(1545,175926223028253),(1546,968373436022988947),(1547,77380661308244735987212496),(1548,120960775782547),(1550,1040455223477985487),(1552,129757943210147),(1553,131957301805245),(1555,136904701575337),(1556,118761349226517),(1557,1121517267924000921),(1558,69521425955105635693084806),(1559,8412706204991989383300),(1560,120960708944025),(1561,999919528296767638),(1562,175926223028277),(1563,9187518980837935972488),(1564,7969961813278951940243),(1565,5192928280801130306443336580513926),(1566,17181909145),(1567,140204444623001),(1568,136905372786841),(1569,1148524020133838998),(1571,7969961814377993674887),(1573,1878051625705553965),(1574,139652338819167),(1575,1013416029299310728),(1576,508962289740120093),(1577,131951059804241),(1578,761198506106298407),(1579,1777817),(1580,14564376729),(1581,210560839303228),(1582,544759510679549845812714553484),(1584,136904567357609),(1585,1008926177124515936),(1586,972861642218995845),(1587,999917878961954963),(1588,1044931881915957381),(1589,71939646596761015184359593),(1590,968389931113570457),(1591,77078245444448234050519202),(1592,292766964819312662),(1593,4686022496006085288016),(1594,117661570228361),(1595,1071984270166999175),(1596,968374537145335961),(1597,972865490711109768),(1599,1720444884228038718),(1600,140754200338601),(1601,1121522765952377038),(1602,1013416029299212421),(1603,972883632921452694),(1604,118207768846472),(1605,7969961814378463568008),(1606,8191327264456335212694),(1607,1040435979809628329),(1608,193528878342224),(1609,126457864577158),(1610,2150158270771006118245676865765422),(1611,208914457567291),(1612,32038674276312695781498884),(1613,126457663250599),(1614,1387199398966370354),(1615,279808000370424893023302664236),(1617,69825498456117),(1618,1932106369059242076),(1619,4685981958111746310204),(1621,14093884496544365289527),(1622,8449424029661579591814),(1623,51177428023221085793878941840464576518),(1624,8560329705973257527431),(1626,1783483730917580844),(1628,9445881521098123124919),(1630,1085493419445690537),(1631,119860593524904),(1632,1711427238203236405),(1634,92369446248509),(1636,12148039828),(1637,1603338098971279396),(1638,1153061707239112815),(1639,7969754636150751002769),(1640,1085495069048594558),(1641,1031427681043259561),(1642,9445881521098123239623),(1643,69823804943402543954854023),(1644,596741507091464576815783280772),(1645,1040432131384615062),(1646,72846303991414398502846614),(1647,1387144423049437204),(1648,1040435979809603753),(1649,76775645023141754001875113),(1650,13577375657532561301551),(1651,9187518997881305768086),(1653,76775645027646455489609894),(1655,4169459609949992255536),(1656,1144014922813980820),(1657,9187564012436163182725),(1658,75264155684703895750516887),(1660,428359293447726618612752400430),(1661,140754200354985),(1662,136349105725449),(1663,3023169),(1664,846776247426293908),(1665,815247201408360596),(1666,1824032070549258244),(1667,13208377720165357772847),(1669,14093884496541143916583),(1670,1121528813467279513),(1671,77682892794679635771465878),(1672,1603372184301789285),(1673,7342628397935618048132),(1674,9408961000904961892502),(1675,1396207697397170198),(1676,8523427186985137373320),(1679,127555161366691),(1680,1144014372185055295),(1681,136905372475545),(1682,1441214007528095789),(1687,122113314206249757130080309),(1690,1130507972356915350),(1692,3579091732646768853012),(1694,8560320698775479451781),(1695,12282257558),(1696,8117414157133615865989),(1697,4685896368825353805844),(1698,574474000446768720772995268740),(1699,896320791733649543),(1700,1008890439170834528),(1701,1121523315842416736),(1702,2213857015963387609108),(1703,77380661420846272550281435),(1704,1441187619047645213),(1706,33853833920188962826453008),(1707,21103644591356310488466182758950354988),(1708,572010483352510493),(1709,1878060425154437188),(1710,70124191552762044587573382),(1711,77380144848943670346965168),(1712,1035947775090065607),(1713,1878034033653751828),(1714,819738705199775877),(1715,9408884439714182652111),(1717,119697677108554468604518446),(1718,8855513638300898812078),(1720,118761014583444),(1721,1044961019779252357),(1722,66498890018109782437937286),(1723,123314344747336098625716290),(1724,968374535534575763),(1726,1121528813870391449),(1727,4538408008819061309486),(1728,61146779985817524438604509915531132972),(1729,136905372663977),(1730,572019281861550133),(1731,1121528813467656361),(1732,7121258459653295325332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722759,get4 s2722759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f429381bb1959 0x7ec36941bf89f6 0x1f54610852b0b62 0x1c0d081a3034a) (w 0x2f627d80bd037e 0x2f40d1c3a91961 0x1f5205ec4fb0186 0x14d43fb40c3834a)) (q (w 0x2f605e81a58a6e 0x6fe2ac83c70b35 0x2aa20e1c1151511 0x113614f89fd0fa2) (w 0x1432293c2fd13fd 0x2a40ca450d879e 0x1144257800a8ab3 0x282a2d8c5dd1ae2))) (q (q (w 0x13ec1e7850d0ae6 0xfa45d4450d8a6a 0x3ac1e243ed87da 0x12ac65f457381b6) (w 0xa9449d461f894a 0x8f41ea86a28e4b 0x2b9c1af83590c16 0x63c5f043d5978a)) (q (w 0x138424b87308ecf 0x1a8a1bec37d09ba 0x27445204731883e 0x18123eac6ab0226) (w 0xd5e17f8357043a 0x22ae25284ab0e85 0x165a49dccd10185 0x88c03b45978c72)))) (q (q (q (w 0x260e12c8d6c80ef 0x2ea376c1110dd9 0x82c52540bb8342 0x274607a8d728343) (w 0x25ca1adc18d06b5 0x133c20349738996 0x16862d089ac880f 0x294201dc0f10075)) (q (w 0x43441649ad844e 0x233626788cc905b 0x1f324ffc405166d 0x332422647cd81da) (w 0x292e0318a9a889b 0x35aa081c10303dd 0x1ee41d741ef95ae 0xf5656b83d4875f))) (q (q (w 0x353a3dcc33f19c1 0x522528c6350bf2 0xbfc1314149854e 0x294e3eb8d0284c7) (w 0x2a3a544c0090dc9 0x15243744a8f840e 0x181a2a4c385070e 0xfba242c5f1090a)) (q (w 0x2662044c0890ae2 0xc1446e43ef8bde 0x42c08787188ae3 0x58e04081628dd3) (w 0x32aa38cc4c91809 0x306246ec32718b6 0x3044616499981be 0x295254dc5d5077e))))) (q (q (q (q (w 0x2aa619683b7876e 0x176c1528cbd0429 0x13d620384f49593 0x333a18bc9f3062d) (w 0xa544e04ad78316 0x8044a989dc95cf 0x1e7e0ee879e92a7 0x1c9c206872b18e9)) (q (w 0xa9446485e90eb6 0x1c9e0ee8bef0bb6 0x2776317858714f9 0x71a53ec63715d1) (w 0x71e53287cd0bba 0x110622084a511c1 0x3b455c802b1095 0x42c2238a9891c3))) (q (q (w 0x6a45cd4a9988ee 0x157416182c505de 0x277e0ee89de95d3 0x2d1a575c2671459) (w 0x1162579c2f30536 0xa1413c4b01872a 0xa164be880284f3 0xa1431882a91021)) (q (w 0x12f44d142859006 0x7ba154c5ef065a 0x98436888c10d26 0x1bec37882ff035e) (w 0x157458f8b9113da 0x360c40684251386 0xa144028c61100e 0x5c05689890ffa)))) (q (q (q (w 0x319c20587d4835f 0x7be35587211482 0x45460583c91809 0x360c2f386e50c8e) (w 0x26240f785dd054e 0x1db20f7c1af050a 0x172c01786c31606 0x12cc26c88c50df6)) (q (w 0x109405689890ffa 0xbe2ae8285100a 0x2b621f88171639 0x150c4068807005e) (w 0x6bc3d685e90a8a 0xbe3ef81ef0ff6 0x31420d7c53f16b1 0x127c37b41ef8602))) (q (q (w 0xbc40142858602 0x345422f8bf8805f 0xbc238880289b3 0x14dc0db8b22805f) (w 0x1cc01681c08def 0x7ec68c827d0452 0x15c4a281b70dee 0x7060ee8bf90a6e)) (q (w 0x262a114c04b03d5 0xbc4074537878e 0x1bde2078838805f 0xba141c283005d) (w 0x14cc5d0472193d2 0x11bc0d3453389f6 0x1db62fc8628834f 0xe0653f83810591)))))) (q (q (q (q (q (w 0x84082810701a5 0x1eb64bc89c1168e 0x8523eac325052a 0x7403c42e785ce) (w 0x2a2a00ec22102aa 0x7046714079899e 0x5560ee82d9151a 0x28020e0cac50dc9)) (q (w 0x12ac580422194b2 0x1fee0878ac48fbf 0x2e223dbc7b7005d 0x1b923fec4bd066e) (w 0x25aa401c0f101be 0x9440f548058bde 0x94658d8bfc83d7 0x201e0c384ad09e5))) (q (q (w 0x20365fe89851161 0x2c1c407c4cd1865 0x45408986e49023 0x25161f585529073) (w 0x25ae025804905bd 0x33c24c2c89f0d45 0xdba08cc4430232 0x18cc2cd498984ee)) (q (w 0xe4c2ba459b8c7a 0x14d427d8a0b0a1e 0x12f446241c5838a 0x290623888189317) (w 0x16a41af4a5994ca 0x214606788508b53 0x16dc68f8ac90f3d 0x13ec29a8b091902)))) (q (q (q (w 0x7946a38bae9517 0x143c651812a83cb 0x13ec5d287ab0b5e 0x2ecc05e802f0a6a) (w 0x13ec0d187e88b5f 0xfac5d447ab8a6a 0x13ec69e89910732 0x33d467343eb8a6a)) (q (w 0x27c28680129593 0x13ec3ab81bf0bf2 0x2f40e2820b040e 0x6fc3d586e4837f) (w 0x14d427d8ba51592 0x143653284710b5e 0x23e23d5c47114c9 0xbf44e7835f0b96))) (q (q (w 0x6f40d4855b07a6 0x2ea405e802f1416 0x6f43fa850d072e 0x14342d783971416) (w 0x2f412980a8817b 0x26e429681e1154e 0x282c0de802b0f56 0xefc1f6839707c2)) (q (w 0xd4c26a853509f6 0x264428680030b5e 0x14342d7853509f6 0x2b2426c872a817b) (w 0x13ec0ee8c6117f2 0x2f452c42538a6a 0xe5e5458c60817b 0x14d427d8ba50fc6))))) (q (q (q (q (w 0xf4e52c896d017a 0x29641e982530fc5 0x6fc1e240bd817a 0x15541df8baf1322) (w 0x30c29a84fb0b36 0x26e20dfcbb30c66 0x165412c8a3503ca 0x299423881bf03c2)) (q (w 0x14d43938154837f 0xf4c05e81bf0186 0x296429a84fb174a 0x5562e58b6c817b) (w 0x2f4532847b0fd5 0x6fe2f78c0e817b 0x94a0f0c6b116d9 0x296405e8bcd072e))) (q (q (w 0x1d6c22f8ac8817b 0x186c16c81e58bb6 0x17942f481dd1a1e 0x79416f42538a7a) (w 0x14f42f481dd05b2 0x65e29e819683cb 0x30c1b2847b0c8d 0x94c2f485e503ba)) (q (w 0xd9c05543978a7a 0x34021e9ca33045a 0xf4c10a81c905ca 0x1240398d450172) (w 0xe5c63481fb0402 0x2d6c2f281dd0186 0x176c5468809082a 0x79412c85550eb6)))) (q (q (q (w 0xb9629e80bd04a6 0x35143d880311045 0x4bc08689df0402 0xb945918673025a) (w 0x10543ad85db151a 0x964404855516b6 0x17a40ee80c304a6 0x1ec2129c1e50a7a)) (q (w 0x277c1008031014e 0x19cc096812f1a26 0xc60ee80c31646 0x30c1b281970c8d) (w 0x29e0ee853d0bca 0x9c055815f185d 0x9c2778646804f 0xf4c3dc81c90586))) (q (q (w 0x7ec6ae83850172 0x30c01880a718d2 0x17640f285e503ba 0x26e42078403077e) (w 0x15c29e85e908be 0x7ec13e8072804f 0xc60ee853d186e 0x29e41d89111061)) (q (w 0xbf409387dd0cf1 0x244443540ab8ef2 0x4b40d480aa825b 0x894100805d014e) (w 0x19cc22b84950062 0x77406183850736 0x26e41df839d0a7a 0x28dc0da8b228063))))))) (q (q (q (q (q (q (w 0x27f4018802e814f 0x300c05383850172 0x3e40138bef18de 0x15c22f85d30bb2) (w 0x14ac57788c916e2 0x7742f482531282 0x9e29e80c3017a 0x2902018c63319f5)) (q (w 0x274a013cc27004e 0xe8c46640a78d02 0x10d427b40ab8b22 0x4be01387e0825b) (w 0x1dac060c0ed0181 0x9c06185e70bd2 0x281431f87e282bf 0x28fc42f813a832f))) (q (q (w 0x1f9c01e8cae8393 0x1d4c0c581c9018e 0x1adc38f880119ca 0x1fe456a873f0e76) (w 0xbf43f8876b03d2 0x4bc0af802f032e 0x1fb42ae8037004e 0x1daa0afc027017a)) (q (w 0x57e013815f0902 0x173c2e481e10569 0x55415a41c985fa 0x132452a87f882ab) (w 0x1cfc36887e9071e 0x78625682fd0186 0x2b543fc82cd0fd1 0x65c3f682fd03c2)))) (q (q (q (w 0x2e7a0cbc027017a 0x300425680f3126a 0x65c017829f08f6 0x65e013812f017a) (w 0x2ac45198a3d1641 0x142c1a8811883c3 0x7845d686d3132e 0x238c2f4834f155a)) (q (w 0x9c09780bd08f6 0x4660cb815f023a 0x18fc3fc81bf0fc5 0x157423d8a05069e) (w 0xbc01380bd0fda 0x46601387f50232 0x7020afc34714d9 0xa9c29141979072))) (q (q (w 0x1fd20e0c839032e 0x7bc3c641e1804e 0x2f3c0cb80df03cb 0x89621f84711666) (w 0x89424a86dd1981 0x8963f687e30aba 0x28a45ab815f0c8d 0x7bc3c6829f0186)) (q (w 0x1fb43f18225005e 0x2f3c24a898a82bf 0x1fe40e084250bde 0x664238843f1436) (w 0x2f43f6855d02be 0x78408c812f004e 0x4240358014817b 0x5f451f813b173a))))) (q (q (q (q (w 0x1fa2097c0e708fe 0x265205ec027017a 0x57e2ae86ff1182 0x1faa0a6c14d02c1) (w 0x9e0138119017a 0x218405ec5391435 0x2e46894119804e 0x16dc11389411272)) (q (w 0x58666d8c8f053e 0x9c29c8a310231 0x2f605e80268233 0x2e8c01341c19032) (w 0x8964988bce83c3 0x94e2c483a30a5d 0x18f429c8a1b105d 0x1e7a12cc02703c2))) (q (q (w 0xa42f481c30712 0x2d0c0138539053e 0x1fa2172c1c103ba 0x294c50840bd817a) (w 0x1246a280e100ea 0x17a43df81610402 0xa46478cdb05ca 0x46429c802f053e)) (q (w 0x77401381e10c7a 0x96408c8ca30382 0x31040134029817a 0x2f6489802680eb) (w 0xa2c0248a3700e5 0x11c40fd8c3719ba 0x2f429c893b0256 0xa43fc81dd00ea)))) (q (q (q (w 0x70401381e10c5e 0xa629c819c804f 0x1fe203ac1d90b15 0x8cc2a940bd984e) (w 0xa8c07082c68233 0x76413781fa82c3 0x21bc23880bc8383 0x7864a78b2a817b)) (q (w 0x157437f88c113cd 0x10fc238845084b3 0xbc0798b4085cb 0xe4c611838086a3) (w 0xd9627d850f1416 0x2c021c2c2251639 0xd921cbc0091262 0x1b3c57143658376))) (q (q (w 0xbfc33c867f1182 0xf8618e8af287a7 0x1dda1f6c325004d 0x1f5220ac53d1436) (w 0x22b420a443585fa 0xbb44c244158a7a 0x13be0028d6489b3 0x1faa286c10f0dc9)) (q (w 0x1eec5564523882a 0x27ec3b5455390f2 0x155620a87eb082a 0x2f722c4c4150ed5) (w 0x33fc40045958b22 0xc943f145af95d6 0x17262aa8415004e 0x16242918d7d0fe9)))))) (q (q (q (q (q (w 0x143422445cf882a 0x289c06085e68a1b 0x120420a85550496 0x2732060c5890a46) (w 0xbf42f786738aba 0x2994060802f0fda 0x172429185cf0902 0x2f2060c4150b12)) (q (w 0x162429180c103d2 0x30620a85550fc6 0x2f3c06d87fb0705 0x148e21f8b3305ca) (w 0x25421d85590275 0x2a3c14780030066 0xf945f683851572 0x10fc07687cf038e))) (q (q (w 0x30426a84150a46 0x71e4688a650496 0x92e286810b0891 0x148a147c4150fc5) (w 0x11e453380c3092a 0x10ec46b87f48877 0x11e45338415097a 0x10543f680c1004e)) (q (w 0x268a21dc47914ca 0x2f2286c4bd066e 0x1fa221dc43b0332 0xa3c21d8523882a) (w 0x71610381c4851f 0xa3e20a828f0ed5 0x15743ff850102bd 0x31042c4443b9182)))) (q (q (q (w 0x71e0e385fe8a03 0xb2c1bd86911981 0x1b24460893d052a 0x34a2aac2fd06b2) (w 0x2cc0838555093e 0xc944e089790042 0xbc46c829505fa 0x3041478027064a)) (q (w 0x2dcc0e386468167 0x135414783530a46 0x1dac3a880b30182 0x140420a87f5082a) (w 0x30618088dc8167 0x212a069cc270da5 0x71e56080f5126a 0x1fd2069caab01a6))) (q (q (w 0x1fac3f187ed03ca 0xe6c30c81d083cb 0x16d460582e50a62 0x1fa2147c003087e) (w 0x17745cf4415984e 0xa3c20a4501963a 0xa3e29a80d30bce 0x16d40e8863303c9)) (q (w 0x3cc29c8c27082a 0x1764228839b163a 0x14d40698003051e 0x1052147c5e90bce) (w 0x34e069828f0752 0x17bc3cb80c1105d 0xa3e1d4852e8183 0x1d343688c130f19))))) (q (q (q (q (w 0x2b2291c907064e 0x19cc3fa452f8992 0x15563f187ed1a42 0x1e5a2acccc50fc5) (w 0x15522c4c82f0602 0x140407985558ab2 0x2f431f85ef038e 0x29a4532834f0bce)) (q (w 0x309c01382cb01a6 0xb2c2aa40d3805e 0x12b45348c27004e 0x140631880bd0bde) (w 0x79c5e3821112b1 0xb2c37283710546 0x79e29a84fb004e 0x31dc2bc80c1004d))) (q (q (w 0x253c0f3853509f6 0xfac117844b079e 0x2f428084fb0a6a 0x12945348c270c62) (w 0x1552060c4ad0956 0x16440f3c0bd0bde 0xdc65fd80270596 0x79a225c523105d)) (q (w 0x14065fd80270596 0xba42e981e30691 0x14043ca85950c4a 0x78e1b880270596) (w 0xb1c17789bd0fc5 0x142c18d85d70bda 0x178c4b985950c4a 0x1b9407a8c2706e2)))) (q (q (q (w 0x79c5348bfb11c6 0x29a461380270596 0x112c05e41e797f6 0x78c0f384b30996) (w 0x29a46138495004e 0x78e06084ad0956 0x78a0f3c00f1511 0x2fec47181e7183a)) (q (w 0x12ac2528a690182 0x309c3f580c1955a 0xba636e83ee83c7 0x2f40f187ed0fea) (w 0x309c0148b8314ca 0x309c0f241e3892a 0x299406981e30182 0x79601785e90a72))) (q (q (w 0x8bc323809f079d 0x27e27d853517f6 0x10fc5f28d651639 0x27c47181e70fd2) (w 0x3cc25484af1226 0x34c06081e303ca 0x2cc08e80270596 0x79a04fc02f184e)) (q (w 0x61409640c18026 0x129c5f080c081a7 0x108a069c18501a6 0x49a096c3a311da) (w 0x11d441741e38202 0xd9404f41e59062 0x8be017802903cf 0x3d407081df0dc9)))))))) (q (q (q (q (q (q (q (w 0x29fc0618d8919d6 0x70606181c113d2 0xd2604f847110c1 0xd261a4847b013d) (w 0x254a1b2ca0f013d 0x84413785db14ea 0x249c6c482c30dca 0x6e4061831101e6)) (q (w 0xa429e80310382 0xdc4474879686e3 0x70443588630352 0x14f40188471045e) (w 0xa41a4809f06ca 0x11c44174029805e 0x78a0e0c029013e 0xd64117c6cb0cf6))) (q (q (w 0x1341c4892705de 0x1d43e48cf300ba 0x2cc01781d90fae 0x2f401381c1064e) (w 0xd241b2853d13ba 0xe240ef828e80eb 0x340a147c53d174a 0xd94017807501e6)) (q (w 0x340c2c9864680eb 0xa426a837181e6 0xd9429e802f0bca 0xba1c4c34900ea) (w 0x57c378442381e6 0x218c259842509c2 0x191c3aa862d10d6 0x8440d48c6b05de)))) (q (q (q (w 0x340c54089fd0586 0x2e942e985db0846 0xd2426a809f0712 0x14f401785e50052) (w 0x2ec20afc07506ca 0xa41a484d506e2 0xd9429e802f0bca 0xd2a03ac15f00ea)) (q (w 0x174117415f8c36 0x934177820106b2 0x176c68182c303b2 0x7040af8ba50846) (w 0x9c165853d0bca 0xa41a4802f0166 0x1d61b280750636 0x20bc19385ef1659))) (q (q (w 0x2abc05e84710f2e 0xa403a809f004e 0x79c017415f8692 0x7bc43141c18a7a) (w 0x79e3cb882f10d6 0xd940af81c108e2 0x1d40148349013e 0x8ec12386988053)) (q (w 0xc601887e880eb 0x18450c89f71229 0x233c472409f819e 0x40425e833702bf) (w 0x12cc3b941c1884a 0x8be1c584548423 0x15c435a867f13e9 0x3340138295049b))))) (q (q (q (q (w 0x2ca21a4c0b30052 0x2dbc25284ab079e 0x30c5658a73071e 0xd2e21f894f14d2) (w 0x11c458e80df051d 0x45c5f2428f887e 0xb2c0028003044a 0x11c4059811d004e)) (q (w 0x18644e44117887e 0x2f43f1853d051e 0xa405684b3101a 0x2cc08b87b5004e) (w 0x1e4c2388a6508e2 0x49c0648b0a844b 0xa5458180b2851f 0x1b1c45c80270052))) (q (q (w 0xd961f68029186a 0x1fd2112c349044a 0xdc62388c2714ce 0x2b1407c84251a71) (w 0x1b9406f878c8713 0x2c7425980c70712 0x10fc23880b3015a 0x45c3c643898186)) (q (w 0x309c53383710712 0x7142cd411788e2 0x2ec45fd83eb025a 0x9c16584fb0a6a) (w 0x309c5338029055a 0xd24112811708e2 0x4b62388d4a822f 0x12cc264880d0179)))) (q (q (q (w 0x9c09684750696 0x45e08b80290166 0x4b608b847b0829 0x2f20e2c32511b1) (w 0x9c01482510062 0x20bc059812d10c2 0x49a013c11706ca 0x13e458b40299616)) (q (w 0x29544848c7e8063 0x1d3463f40b3865a 0x2f65fe83370d86 0x45e14a83271381) (w 0x4b63a986b91629 0x8963f4863d1451 0x1142188c311005d 0xd2e30f8349879e))) (q (q (w 0x14da1b2c34f0ff1 0x30321b8c027098a 0x158c00d4389934a 0x12f45a8401b8aba) (w 0x2e0a1f5c57b0bde 0x1c4c50343ed941e 0x178220ac1cd1a0e 0x1fbc1f687f90bde)) (q (w 0x1fd451787eb004e 0x121c6414225844a 0x17e458343ed90ae 0x129e11287f68897) (w 0x20e0c1828d0105 0xba146c25b0149 0x33c092446188c2 0x10444c1412580c2)))))) (q (q (q (q (q (w 0x2940268c928957 0x131637b8081143a 0x8d21eac48507a9 0x170c2e080a90a7e) (w 0x84c017423584f2 0x156417e84228427 0x40458942798fc6 0x9e43f18325018e)) (q (w 0x358c48b4485894e 0x12141ac876b0d92 0x129c3f1832504f2 0x2f9465f4485818e) (w 0x12bc1c744a7901e 0x1d343688a550ab2 0x134c19684bd115e 0xf0c1df84d50f52))) (q (q (w 0x8943f18b4f0ff2 0x89415487e28997 0x1406574802e89a7 0x12cc24f8ca50755) (w 0x1f9c0738c070f1a 0x31c26587f5122e 0x11c421f8be904f2 0x9840ad450b844a)) (q (w 0x1b4435b835f0436 0x2cf437d806100be 0x320c21284b309c2 0x1f8c01387f10fca) (w 0x9e406383bf044a 0x894238843f17d2 0x2ac445387e082b7 0x8943f183590636)))) (q (q (q (w 0x2eb43c6849f142a 0x1dac0ad802f01e6 0x10fc5f482790a16 0x89426587f508e2) (w 0x2c2c50c40f38fd2 0x396072802e82b7 0x89413c89b10fc5 0x215c2668c82877f)) (q (w 0x1b4c0788bcf0962 0x135401380b9022a 0x1fe424287e1087e 0x1fe425380f3077e) (w 0x11c4079843f077e 0x133455b40b98fd2 0x10944f743bf878e 0x129e4f887f4890b))) (q (q (w 0x11c43d480ad035e 0x8d42fd8624815b 0x1ea4253812d0c5e 0x103c20680f913fe) (w 0x22dc1ce80ad005a 0x32fc3e284cf087e 0xe2c5998495077e 0x3cc05c84710562)) (q (w 0x30fc3fa412d804e 0x1dac4ad8753169a 0x2b41cc87ed025a 0x133c4ff839d081e) (w 0xefc65f8b07116e 0x8943f180270fde 0x10fc23880f309aa 0x2ccc24a82b10716))))) (q (q (q (q (w 0x125426940ad8172 0x2b43fc80b91666 0x2e6151802e815b 0x3ce2f884971319) (w 0x4b62c08add0b55 0x8d61ad8639080d 0xaaa0d9c1b3005d 0xb0401742a3855a)) (q (w 0xb06162802e8557 0xba161c2c3005d 0xc3c01742c58612 0x3b6076802e8613) (w 0xba163c2c7005d 0xab407b42c98592 0x3be077802e81ef 0xba06ec0dd005d))) (q (q (w 0x38401740d981b2 0x3a6074802e81c3 0xba07ac0f5005d 0xa7c01741b98372) (w 0xafe15f802e853f 0xba150c2a1005d 0x6ec017430d861a 0xc3e4eb802e8377)) (q (w 0xba18ac315005d 0x17fc017440f932e 0x132e4fe802e894f 0xba269ca95005d) (w 0xab418c450b9502 0x148e57f802e8633 0xba29ac8e3005d 0x2ac4017453796ae)))) (q (q (q (w 0x14f65ea802e8a73 0xba29fcc15005d 0x30c4017437f86fe 0x1606600802e8aab) (w 0xba098c131005d 0xaf401745919872 0x164e5a4802e857b 0xba2caccf1005d)) (q (w 0xab466c459b9302 0x1726669802e8b6b 0xba2e7ca6b005d 0x1be401745e1924e) (w 0x1486290802e8bff 0xba30cc9d1005d 0xab41d3461b9aea 0x187e3e6802e874f))) (q (q (w 0x29da339c929005d 0x1b140174691855a 0x16c615685b08d33 0x25c2226c44d005d) (w 0xab400546b1855a 0xab6548802e8017 0xba220c441005d 0x210c01746b99096)) (q (w 0x1b4e470802e8d8b 0xba36bc6d7005d 0x58401743818702 0x14ce299802e82c3) (w 0xba0e3c1c7005d 0x11dc1df402f9546 0x12a425780c08dbb 0x1c9e2f789608df3))))))) (q (q (q (q (q (q (w 0x1cae43089fb10d9 0x177a3a9c43b0d91 0xb1a3aac5fb0542 0x52a186c2a1061a) (w 0x10fc1a4414b8916 0x142c288434988de 0xc0c0d581f48917 0x1dae26388aa8eb7)) (q (w 0x1e3624383df0e85 0x1e5624f8b8512cd 0x55232fc0eb0cbd 0x2c2a0aac93d1182) (w 0x285c07c811f016e 0x7241328cb510da 0x1b241ac8a2d0cf2 0x1ab42a880cd02aa))) (q (q (w 0x21ec2f788a510b2 0x1adc39f860b093e 0x2de2e582fb0ae2 0x2dc450863511e1) (w 0x55436483590636 0x127c43d85ed019a 0x15c435b873f0c16 0x17bc45282fb0b96)) (q (w 0x18a4264886c816f 0xde20e4c5ed0c6a 0x22440e488a104ca 0x8f418d870b016e) (w 0x5543648359145a 0x17c42e38551019a 0x229442c84a10be6 0x182c24f887b0bde)))) (q (q (q (w 0xbec2b886b70e7e 0x350c45240b78b96 0xcdc53c8ad28393 0x2b6c0118c988aa3) (w 0x157446089d504b2 0x18941b3862c8f3f 0x17e4266862486cf 0x1ed631d8b728f57)) (q (w 0x2b1a27ac4c909e9 0x1ee610587611506 0x82c189814d02cd 0xd6c1ef86bc829b) (w 0x18dc4c441678992 0x1af6213879487bf 0x1cae26a872b105d 0x2b5c09fc13f0eb9))) (q (q (w 0x31842d788628f77 0x2b5c0c0875d0f2e 0x343443580eb0276 0x255c3f4872b0902) (w 0x2004274875c8b5f 0x1eec06381550e3a 0x120437682fd0aba 0x13a6686886b0b5e)) (q (w 0x21ac2d081e910dd 0x206401388651a1a 0x21b443187e909d2 0x3b434b858889d3) (w 0x16be1a984810f7e 0x21ac2d780ed0f75 0x1fa443184811a1a 0x20ba274c86d09d2))))) (q (q (q (q (w 0x21b427485af945e 0x1a5e49f88a689d3 0x12042748c610fd1 0x234436448190da) (w 0x23630684810c8e 0x13a607389751639 0x236436808d1879 0x24aa08dc11b0c3d)) (q (w 0xc943648797137e 0x1484280843b093e 0x4ec09b811b0bba 0xaf42a1872910c6) (w 0x21ac3a880ed115a 0x9c432811d126e 0x120443082cb10da 0xd7c62a82d08237))) (q (q (w 0x4dc36486bb01f2 0x127c5bd42bd8876 0x39c15a87970d6e 0x110c58e42d1818e) (w 0xb4415e806f0e52 0x218c2ae81f50352 0x22b41ec854310d6 0x9c432811d0ea2)) (q (w 0xa54240886110da 0x234437811b05fa 0x328c437408d905e 0x1204430886d07b2) (w 0x2be464f411b905e 0x16940d584df096e 0x1c0438f88f50a0a 0x1ce439d873d0da2)))) (q (q (q (w 0x2c5c305838d0e7e 0x157417e84f91082 0x20bc08d886b084a 0x12044308c6110c6) (w 0x7d6436802710ca 0x1e5c09780e7027d 0x46c43581f5093e 0x20bc240886105fa)) (q (w 0x23440c8c6110c6 0x4743a8411b90da 0x249208dc86d0236 0xa7c07486d70dda) (w 0x1b14376844c825f 0x23440c811b025e 0x109424f8b76811b 0x120443080e70f2e))) (q (q (w 0x21942ae863310de 0x23431e886b004e 0x31844318c3d10da 0x21b408e875110da) (w 0x4be4ec886c8237 0x22ca09fcc3d10d9 0x15ec2128b770fe6 0x157409f863310de)) (q (w 0x13e462c8b3b10d6 0x219408d812f10c6 0x21b42408861004e 0x4ea046c7e9011a) (w 0x24dc3f4411b81ca 0x288a097c86b10da 0x1e5209fc305093e 0x5a408f41f5897a)))))) (q (q (q (q (q (w 0xb460808818857b 0x2d5202bc0571775 0x38416043d98c6e 0x12fc26084a28887) (w 0x128e31a8bde8903 0x2d4a25fc0f918e1 0x11c41b24501895e 0xd963fb80ad0fd6)) (q (w 0x12541b287230fc5 0x1ea41c784ad0ab2 0x1fdc11280ad0fd6 0x22bc13c8c5a8a43) (w 0xcb4261834b1656 0x1f8c29084b3098e 0x1fac238843f044a 0x1fa43fb8365015a))) (q (q (w 0x7b60f68660815b 0x11942788a9b1ac1 0xff444b42258baa 0x198213cc7170ad6) (w 0x12221a5cadd0476 0x9241bc4365804e 0xfd417e83d486f3 0xfd61778d4c87ab)) (q (w 0x1d0a137c26f0159 0x361c05643fd8986 0x14860dc82c88913 0x26822acc7a71585) (w 0xcd445c88d51a16 0xdfe1bf80ac866b 0x2b20dbc1b70159 0x98402345418a82)))) (q (q (q (w 0x2b228bc5190a2e 0x141c46d45198b92 0x77405645c986fa 0x132410680ac83bb) (w 0x1c603880ac841b 0x184a2eac9190c21 0x14ec05645dd95a2 0x4c609880ac8a77)) (q (w 0xc44162814b0a7d 0x155452d853d0706 0x12c20a5c0ed094e 0x321c0c68361090e) (w 0x3b40878b9d026e 0x155425383e508e6 0x2ae4627813086c3 0x11cc21f83610296))) (q (q (w 0x2b2098c08d01da 0x80c056414b8372 0x80e29080ac8373 0x2b20d9c1b30159) (w 0x150c056406980d2 0x77e0ef80ac86c3 0x2b21f2c5d919ad 0x9dc1bb41bb8376)) (q (w 0x2e416042778c82 0x11e463040d981b2 0x42c087885a8a43 0x14fe0fc80ac8a7b) (w 0x1920ecc1d90159 0x3a410140658312 0x150e37f8cca8407 0xdba2ecc5d70585))))) (q (q (q (q (w 0x198619e8215150a 0x2b2362c9370159 0x127c28646d798c2 0x1c5e2f788270f46) (w 0x2b22cdc59b0159 0x2cec05647299a1a 0x1d4618d8a868e57 0x2523d3c5210159)) (q (w 0xa040d080af0812 0x1ae0358189040e 0x62631f863310f9 0x11e4013810b0fb5) (w 0x2e3460587b28343 0x137a140c43f0222 0x5fc27444099782 0x1d1446089670f36))) (q (q (w 0x148421f84bd181a 0x157423f8131011a 0x1574517887089d3 0x13a623f84e918c2) (w 0x18fc2d2842510e1 0xe2c5698c3d18c2 0xdda22cc47f08b2 0x9744d587990c7e)) (q (w 0x39c2d285a7084a 0xbbc182849508b2 0x1bf438d86050c06 0x206a22cc1310e66) (w 0xcdc0468a391352 0x31fc60684b3097a 0x17bc274845911aa 0x220c14044598af6)))) (q (q (q (w 0x2dcc23f80270222 0x11640564281887e 0xa06140808c88b3 0xa0440f87fd0261) (w 0x22fa274c459004e 0x3e4290c3370eea 0x11fc274879d190e 0xa0440f8131052a)) (q (w 0x21ca140c459004e 0x9c22c828113f6 0x17bc4c381308503 0x4440464459897a) (w 0x209414a852089d3 0x1e8464380f909d2 0x11fc0988d2308b2 0x4742a944598502))) (q (q (w 0xa061408d2308b2 0x1166182849f0c15 0x10fc4418ab917cd 0x137c09f86f089d3) (w 0x12cc0638c53093e 0x1dcc03281370f4a 0x4c45f386e3190e 0x32245b981890c7a)) (q (w 0x11fc5c1828109d2 0x12c20c4c08d004e 0x4ec5f4817f07da 0x10fc51c80eb179e) (w 0x2e0c140808d09d2 0x6260c4802708fe 0x310c4134281914a 0x152408781891816))))))))) (q (q (q (q (q (q (q (q (w 0x21ea1f6c11d0e5a 0x12cc3d187610d7a 0xa040c48131180a 0x634643806507da) (w 0x1cb42a4810f0272 0x24b2140cc89023a 0x82c11582a30c42 0x18dc14485b503f2)) (q (w 0x13f405686b10a8e 0x7e60c482cb0262 0x8ae31b82890575 0x181c0a185c709d5) (w 0x251c0ab830715b6 0x1bc437786891182 0x50e24f842b0df6 0x50c450822b0159))) (q (q (w 0x7e41e784510f1a 0x2294407807907a2 0x47401b83050f2a 0x4dc0638c890262) (w 0x1fec4488c870f46 0x63443d84270502 0x1940c487610272 0x102c1ce84b3021e)) (q (w 0x1960878bab00b2 0x22920a1c1ff0159 0x19423341f98ffa 0x174c59f4065821e) (w 0x8d20ffc4cf1ace 0x127c4c7422b88ee 0xbb41bc8c7e846b 0x23044a388d5113e)))) (q (q (q (w 0x127424b871d0e36 0x157427c8b770b4a 0xa062bd84250bde 0xa8e2b1849d16ed) (w 0x2b215dc02710c9 0x2b21bcc29f0d56 0x2b4c44941db83b6 0x3021f6c8a31112)) (q (w 0x305a205c4cd099e 0x7f4056442b8c6a 0x2b456686e483fb 0xe0c37387d909d3) (w 0x13ae2a280ac8707 0xdc2027c04f04ad 0x9c3ed42578c62 0x14860138c8286e3))) (q (q (w 0x20a1cbc0f1072d 0x11dc0b34083886e 0xf7e1a183de82cf 0x16621a1c34307b1) (w 0x60c13a43d9804e 0x95669f825484eb 0x15aa125c0c30495 0xc03545458a9a)) (q (w 0x15260138afc80d7 0xd2a2a6c5851041 0xbf40aa434b8482 0x154e19e876c82ab) (w 0x168a03ac24300e9 0xb9c2ec42438ac6 0x2b2173c5d70996 0x9f4056427b84f6))))) (q (q (q (q (w 0x9fe13f80ac84fb 0x2b20dac1b50159 0xa240564287850e 0xa2e14580ac8513) (w 0x2b2139c2730159 0x7c4056427184e2 0x1be03780ac83e3 0x2b2036c06d0159)) (q (w 0x754056406780ce 0x75e0eb80ac83ab 0x2b20dec1bd0159 0x7ec05641f783ee) (w 0x2b610080ac83f7 0x1442100c49714dd 0xa2405644cb8376 0x14b60ee852c8a23))) (q (q (w 0xb622b1c4eb0bc9 0x1504265456b956a 0x1b94394854a8b33 0xf2c1e083870706) (w 0xe0e08e885b0e5a 0x286a1c3c2fd1425 0x2c2c28f43c189d6 0x13241d78aca8797)) (q (w 0x216a1d7c46f087e 0x13ac2f1451f89d2 0xa241ba454b8c76 0x158e31e85628b47) (w 0x152a28fc51f0dcd 0x61421c45a788f6 0x147a0c2c07b0516 0x16d601584399686)))) (q (q (q (w 0x16fa21cc06f0871 0x9c44545bf8a82 0x4b435145d39132 0x17bc24e84b909ae) (w 0x9fc1398214825b 0x1d2c388822084e7 0x17c022811e8bb3 0x19e4385823d195e)) (q (w 0x13e40aa89cd139e 0x11617e82b50b96 0xff20aac2fd0391 0x3c422b423d898e) (w 0x29c21cac43f072a 0xe4c28943fd83ba 0x10fc33344578ada 0x19042a085c48a27))) (q (q (w 0x33f44e345e38512 0x15b42f146038ec2 0x15f4423456d8866 0x188619285d08bc7) (w 0x18ee27d81a50a1d 0x4ea31ec49b1631 0x36c09a463f80de 0x1aae0378c848ccf)) (q (w 0x31ec09c810d0a3d 0x4260848666821b 0x434333c0690a3d 0x1af6153851e8d63) (w 0x42608486ab0d61 0x147a358c1bd03f5 0x2dfc530882d01ae 0x31b46058b8e81af)))))) (q (q (q (q (q (w 0x3192371c11105be 0x129406046e580de 0x1bf603480648dcf 0x1c460ed811505bd) (w 0x147a394c0710271 0x5ac309472d81b6 0xad40ab85cb02d2 0x5ae1a0837482d3)) (q (w 0x2b9a062c1470189 0x18742f34147864a 0x2e1c2348c9b05be 0x1121bac0270222) (w 0x66441845cb8aba 0x1c1c35b85cb0c27 0x17a4275887915a6 0x9c4398875108a))) (q (q (w 0xe2c1e788710ef2 0x31c21185cb88a2 0x1f146318be9095e 0x1dd621f8027077e) (w 0x2fa425780c70b95 0x172e21f84cf18c6 0x179a3c6c0f1102d 0x20c458b88790c5e)) (q (w 0x9c43984f91706 0x206c0e286128c5f 0x21c40d783991072 0xe3c24a80f90c5e) (w 0x1e34515838b0f86 0x9c1df87c30b96 0x13bc58e41af8eea 0x6bc211877509fe)))) (q (q (q (w 0xd8450d41c5887e 0xb2c0e288710b97 0x2bd42c041c590f6 0x71440d45818226) (w 0x318c45b83a50b02 0xbc21184af1456 0x10fc01383bf035e 0x55a017c87b0eea)) (q (w 0x97429f41418282 0x187416f881a835f 0x205c0a386e91816 0x31c0758d4901da) (w 0x1f0c21f83bf160e 0x1e641808c3d004e 0x2a20e2c87b10c2 0x6f44cd4581886e))) (q (q (w 0xe9a309c1a509f6 0xe64515462f979e 0x12cc0e5851c8eeb 0x251c46a8a9d15ee) (w 0x311c032451d8af6 0x1bf2032c43f0006 0x9ca37ec003087e 0x1e3663c80ad054a)) (q (w 0x12321ccc399094d 0xf963fd83a907ca 0x147a246c1bb0581 0x2b0a253cd13177a) (w 0x1dcc1ce84b31296 0x10fc5c747959756 0x1240268baa8f53 0x10e60ee84388f67))))) (q (q (q (q (w 0x123629a80b90919 0x2b23ddc4eb1159 0x1c9616f82dd0e4a 0xa9416f81d50429) (w 0x2b23dfc7d11286 0x1aa056c1dd0a76 0xbd414b406b80fa 0x7dc06c851e852f)) (q (w 0x50a0fbc06900de 0x161448147258e4a 0x9241fc47c38656 0xf3430888df11fa) (w 0x1412124c5ef09f2 0x28ec0d5c5690356 0x357a1e6c3030ad2 0x11741cb43f98806))) (q (q (w 0xd04144836e8807 0x18461d68b108a0b 0x6e23e4c3410e21 0x75c02582150366) (w 0x163420385c28097 0x163c0ea856a8b87 0xc6618c83de8ad7 0x76629d81d90b15)) (q (w 0xa322c5c4c7109d 0x1702146c00300da 0xfe423247cd84e6 0x15bc13f85c488cb) (w 0x1c64616456f8a82 0x11bc05547cf8992 0x10f403585528157 0xd6c0b3824b0182)))) (q (q (q (w 0x1324061822b08ee 0x1cc0db853e80d7 0x165c17383668183 0x1c64206859305ee) (w 0x10fc2378acb0f9e 0x10343e740c38992 0x10fc2378acb0c56 0x6341bb42e78992)) (q (w 0x114c5f486e685ef 0x3c28f435b8b26 0x1b74004c0090026 0x1ca007c1670456) (w 0x12c0fd401383ae 0x16f421680088097 0x294429d828914fa 0x257c00440738b0e))) (q (q (w 0x11f40c6810882cf 0x29740d381668213 0x1bc28f416788de 0x19c29f422b80d2) (w 0x1944697437783b6 0x196c1de442d9186 0x11f620c8768887b 0x11141d689510f15)) (q (w 0xeb61e383c30bf2 0xf1e13280611185 0xd04282856b0615 0x154e2bc862c888b) (w 0x125c24e86011b01 0x107620e8b648ad7 0x5122c9c3251869 0x5ce0bd8173096e))))))) (q (q (q (q (q (q (w 0x14fa08dc1810235 0xdb216bc2d7044e 0x444646436d850e 0x118c170459788ee) (w 0x271429588c9161a 0x196e219800888c7 0x222a9c5530b49 0x161c31b87ab03fe)) (q (w 0x18e4039806a83ff 0xff42eb8a4480d7 0x14ec2de81fe80e7 0x7fe14486370b0e) (w 0x17f22cbc4c90b2d 0x107c2e445bd8542 0x204c098876e8bfb 0x18a42fc80088dcf))) (q (q (w 0x128e26486350946 0x17223b4c2f515b1 0xfc4351478b863e 0x1f46031888c8f57) (w 0x15aa3eac4730dc5 0x3ec21647d78e3e 0x326c02a846c885b 0x6ec2a081fc8fb3)) (q (w 0x11b402a80490fb7 0x3428f43a5874a 0x202a003c011000e 0x18e4061400d83aa) (w 0x60c1f14011800e 0xee0de803a8187 0x11b417083a90d79 0xd6a1f1c1dd1072)))) (q (q (q (w 0x11bc38c8acb129e 0x26ca1adc007087e 0x18dc0b546bd81e2 0xa9464d82e082d7) (w 0x1c637855f0b1a 0x34d40ea89ca8abf 0x1a422afc0070abe 0x8cc4f982f709de)) (q (w 0x170c1fc8541128a 0x189425685fb04e6 0x1f3c173858d0f7a 0x2b2c2378a17087e) (w 0x832119c0070c6a 0x1b4054420d800e 0x644348807d05ef 0xd044d482730ade))) (q (q (w 0x285c11983451286 0x1bdc31a82e702ce 0x12b456587191926 0x10fc10687cf0f7a) (w 0x201a03ec00708de 0x3ac1c141918c72 0xe0e1e78aec8467 0x147a1fccb43032d)) (q (w 0x2bb22b7c8391266 0x2fa22e1c6f91006 0x17ee21f847301da 0x7743c68b430455) (w 0x1adc17c46258a76 0x1c31242f98da2 0x1a4645d81228c4b 0x1d8467e842715bd))))) (q (q (q (q (w 0x12f4080815e8f1b 0x109424284e082bf 0x1bec0538baa890b 0x109424284e1073a) (w 0x36c3fd851e814f 0x29245de4485887e 0x1e1421a8827171a 0x39c3c747cf8e6e)) (q (w 0x10fc3d1878f8f0a 0x1f8e0808c708fc3 0xbf441387e5852a 0x1f9e24a849f0fc2) (w 0x30d40448aa50d9d 0x226003831b1286 0xd1430e86230f99 0x230c3314345800e))) (q (q (w 0x23dc61a461d9382 0x1b8465a85070c47 0x85c30e80c90c9e 0xa4c1528215013e) (w 0x76c05482e10126 0x24cc28f803d00ce 0x221c3c6828b068a 0xe0c1f383dd07d2)) (q (w 0xbf442c889915da 0x133c26680790966 0xf2c094403d800e 0x1ad407d867f11ea) (w 0xb8414982b50cc6 0x37c044851f03b6 0xe5401e80c7089e 0x2264259807908ba)))) (q (q (q (w 0x2c4a01ec2fd10b2 0x56c4914089851e 0x141c370808901f6 0x1b2c367867b11ea) (w 0x33e2044c2fd186a 0x2c44308855f07e2 0xb542db853e8127 0x3ee2ef86290c5a)) (q (w 0x17e41e687ab0e85 0x24c22f80fb0bda 0x13f4016803909f2 0x26cc1ca8aed110e) (w 0x216444c800301e2 0x327201cc891087e 0x16cc37d81fd0d6e 0xa4c314862d0f16))) (q (q (w 0x15c69a821704fe 0x24c02c855f009a 0xc7c01c8a431622 0xf4044831b0652) (w 0x127417e88591132 0x127c3f087a3092e 0x1e3201cc7e7092a 0x9cc1f483dd0152)) (q (w 0x1ecc02b82a50b62 0x290c5d587a90dee 0x12cc03c84cf072e 0xf600383bf023a) (w 0xf402bcbcf161d 0x1f9c01c80890636 0x125c24e88591132 0x22943f0843f0f46)))))) (q (q (q (q (q (w 0x118a01cc495093e 0xc6c192882703ba 0x14ec42c88990112 0x22943f080390b0e) (w 0x127c24b849d092a 0x10fc3c740399946 0x178c34e8242807b 0x99421e8cb5073e)) (q (w 0x1b4436d871f06be 0xc7c37d86f30dea 0x12cc66685a88127 0x10742708b19087a) (w 0x2264049889081f7 0x324682415b90b2 0xad41ca851f0042 0x8614982a70566))) (q (q (w 0x8417084031485 0x8642c8079099a 0x1db41f183950e85 0xfc40ad81dd0042) (w 0xd7c132843d0cae 0x3ec37d86d10d6e 0xc94194831f104e 0x26c404488a50636)) (q (w 0x10fc17e88591132 0x192401e88a1084a 0x127424b87a30072 0x13541a98495093e) (w 0x20e41e48a288043 0xe405388248073 0x3ee1c584b308e2 0x2f3c07d80a71145)))) (q (q (q (w 0xe3c2598471087e 0x2ccc06382e50716 0xe43b740a7800e 0x2f3c1c780a70f0e) (w 0x2ccc4018c0b01ce 0x29e003843f08e2 0x29a07dc2fd028d 0x2ccc06380fb1946)) (q (w 0xe40ed87a8814f 0x51c3d287911072 0x29c23880271362 0xe3c238843f179e) (w 0x1c17e8b33018e 0x1382053c495093e 0x109417e80890126 0x2c64332835c8127))) (q (q (w 0x12ec194831f087a 0x24e21280930112 0x1792053c0a70041 0x27c35240fb86c2) (w 0x841e080a682b7 0x29e51287868043 0x90e25982fd1a85 0x21f2132c3650cb5)) (q (w 0xa3e238802f0486 0x157438386b70089 0x29c44e885d07da 0x90c44988a31112) (w 0x131c26184c9079e 0x2ccc1c580c7051e 0x53c013838f05ca 0x8941ec40a7800e))))) (q (q (q (q (w 0x95c26484f1080e 0xf0405342258c62 0x29e01084951856 0x28843a0841b1631) (w 0x9c11242438af6 0xe9c3d4422588ea 0x11c45998bcf0016 0x99212bc027087e)) (q (w 0x132411284f112f6 0x95a112c4750c62 0x1f52132c0a7092a 0x45c3ca881b0636) (w 0x11e417e802710e6 0x13ac43c87a710e2 0x71443e4117915a 0x2f3c06386e9022e))) (q (q (w 0x45e23c843f1666 0x147c273822b172d 0x2ccc5e78c3d01b6 0x1c23c843f071e) (w 0x29c132811701b7 0x1202053c021092a 0xcb40df83b707ae 0x17bc17e88591132)) (q (w 0x45e0538021029e 0x1f40dfc80308a5 0x45c45284c90e32 0x21ec24a843f08de) (w 0x240a08bc0a70042 0xf1c09441c591aa 0x19e41ac835f0246 0x17bc55442658d92)))) (q (q (q (w 0xbf425984c9114a 0x35e08880d6851f 0xbec25984c90391 0x7263d18785019a) (w 0x119c36580f91671 0x1e1406682fb14aa 0x10fc010887b0392 0x72605381170f46)) (q (w 0x13044e082990779 0x18402f8155065a 0x18bc22941558392 0x126c25081548393) (w 0x33417d88591132 0x183408b87a30f0a 0x8443d846f014e 0x72450b4155814e))) (q (q (w 0x229414cc43f08de 0x8443d849502aa 0x1ca20aac0a7022e 0xffc326418b8316) (w 0x23540bc80410c2a 0x3440a886c70d16 0xcb45018d510196 0x47417d88990966)) (q (w 0x45c3d184a102aa 0x10c4134041814e 0x55444c80411352 0x10605381170f46) (w 0x10cc0048a51077d 0x221a065c42b0f7a 0x197c1928c350ea6 0x26a429e882701d6)))))))) (q (q (q (q (q (q (q (w 0x132406588a1142e 0x55423b8041114a 0x21ec08b87a305f6 0x8624a8021014e) (w 0x25fa020c57b0ba9 0x1dea053c75f00c6 0x1b5c20941178502 0xe3c1728471179e)) (q (w 0x1c3068495087e 0x226c02385d882a3 0x23d42fb83390ac2 0x7cc40a89eb0dde) (w 0xa5c18186a282ab 0x2ed409642a59792 0x1acc46a871f065e 0x40c1d982a50d5a))) (q (q (w 0x22d426b82950af6 0x12d424e83bd0bde 0x2641dc412d8972 0x106c1cf840104d2) (w 0x90c32a86a30d4e 0x1d1c36d87490af6 0x19d40234099981a 0xbb410d87348487)) (q (w 0xa5c04c421b8aca 0x30343a686b70436 0xe204cc5ef0af6 0x356c33c40398d8a) (w 0x4046a681230c02 0x302c41980391026 0xe2c06384e9079e 0x95c4cc84cd099e)))) (q (q (q (w 0xb942388b33179e 0x20fc41a843f071e 0xe60038027092a 0xa961cf83a110a1) (w 0x157437f842512d1 0xfb43d98c0b0a7e 0x200c451812b1112 0x6641c5872b0dae)) (q (w 0xb942388b3304ae 0x19f2159c027087e 0x353409182f50fae 0x1254159803885ab) (w 0xe415987708073 0xe60a88021092a 0xe4418819910f9 0xe4201cc02102a2))) (q (q (w 0x54c15a40238046 0xcdc35d8c09127a 0x33414a8bfd0202 0x77444d889082a3) (w 0x55427042b58396 0x9d43c641558af6 0x125425e8251104e 0x127c3d18021107a)) (q (w 0x21ec3c28643000e 0x21a2170c60d0072 0x144218fc41911ce 0x16fa197c1db009a) (w 0x7741c985771ac2 0xbac0ea85090292 0xa9c5a18d7915da 0x10fc197851f01be))))) (q (q (q (q (w 0xcbe35e85410512 0x1c440fd81b7067d 0x16fa19cc00703b6 0x1d0c2848411080a) (w 0x35e40a48aed05d6 0xce428f80df054e 0x290c197846d03a2 0xa2421f85410d7a)) (q (w 0x1d8467e87ae8293 0x7542dd851085d7 0x1ec036830b015e 0xa240c182751a82) (w 0xf3412440af800e 0x251c2f784f90662 0xac0fd424991aa 0x224429d81dd015a))) (q (q (w 0x1d845ba86ef0492 0xa2442c8899015e 0xbac0c180a48057 0x13429f833f045a) (w 0x76c388839d00a6 0xac521851f08da 0xa241288827087e 0x60c0b1404d800e)) (q (w 0x92455940a58626 0x2dd440a86ef0af2 0x116c0528761084e 0xcec2ed848f08a2) (w 0x1c4416e831b067e 0x290c28f839b03b6 0x10fc42c88990056 0x221c0268251104e)))) (q (q (q (w 0x183402681d1000e 0x146a015c88710f6 0xfdc1de864b035a 0x1a3c47a817911ca) (w 0x17743a6874b01fe 0x4f418d8891115e 0x35e416d81cb03ba 0x37c08982a71686)) (q (w 0x524443802b0162 0x216444c8251104e 0x12f443d85ef0c1a 0x1274010883d092a) (w 0x21ec24f87a3092e 0xae01c878505c2 0xecc0c183f51a81 0xe74329805f19fa))) (q (q (w 0x216441384ef1622 0x1c7c2a9404d8f0a 0x27e41c5867d149e 0xa3400640a59496) (w 0xa1c6a0807b0616 0xd0405287610306 0x15740788785009a 0x228400386bd110e)) (q (w 0x12ec1de86e11246 0x5c42c88990966 0x363c288a1084a 0xfcc134809705d5) (w 0x213432a86a30d4e 0x1c7c44f8b350482 0x1bc437a86ff1182 0x20f400689eb09c2)))))) (q (q (q (q (q (w 0x1e1442c88990042 0xac4528497093a 0x228421288870aba 0x21ec24f87a30d7a) (w 0xada006c4950072 0x24f41c88023019e 0x49403086790776 0x19e40d888f2802f)) (q (w 0xecc6a681230606 0x5c1c883bb00be 0x13fc42c8101052a 0x1f241a0856e802f) (w 0x1a5436a80168047 0x12ec34d83bd0ce2 0x228421288591132 0x4f40ba401790f6))) (q (q (w 0x30c2fc8493011e 0xe4c1f880790e86 0xa1c1d98aed077a 0x1d8402e805f018e) (w 0x1a3c4fc81270246 0x5c27086fb0d02 0x10fc3d188591132 0x21ec45084250202)) (q (w 0x169412085c8802f 0x1bec24c889f166a 0x1a0449e88c10e3e 0x157421286790cfa) (w 0x5d444f8144809b 0x1bc4047868f1182 0x12ec20e80c30df6 0x41de868507e2)))) (q (q (q (w 0x17c06482870766 0x49c091876100ba 0x157404f804d13f2 0x216444c8017110e) (w 0xa5443d88a10f46 0x125c24e84950202 0x343c28023104e 0x21ec24f802b114a)) (q (w 0x601c8021107a 0x21c28283ad18b9 0x7fc55e820b0626 0x1c00180050c6e) (w 0x341ca8078801b 0x21ec24f87a301e2 0xac4528001092a 0x3601c8021107a))) (q (q (w 0x22f417a83330d45 0x4041de83b31a9a 0x1d0c0278bf0802f 0x20c26283730f72) (w 0x1740318cfd0306 0xfc420c839f0ca6 0xa540808103002e 0x85c1898505104e)) (q (w 0xa2431b88591132 0x3532027c1ff1122 0xef400b83b30606 0x20c67e40178202) (w 0x1064329407b80ba 0x4040818017073e 0x290c3df4083852a 0x1e403d8083104e))))) (q (q (q (q (w 0x2264006804f157a 0x1e1424b849d10b2 0x224443d849f0f46 0xac452800103fe) (w 0x1c01c8021107a 0x209c05e88908003 0x2f3c0e48b0f0892 0x11bc21f8785092a)) (q (w 0xd22006c0070002 0x15c2015c4c3098e 0x1adc46a82b51542 0x221c52f873f0e66) (w 0x12cc0a888270056 0x3418285ef092a 0x228400087a30f0a 0x114c6028802801b))) (q (q (w 0x15a01cc46f087e 0xe2027c46f087e 0x7741fc4057892a 0x11a41ce85591122) (w 0x221c40688271486 0x131c261802b072e 0x10fc23780570966 0x15e45085ef092a)) (q (w 0xe8c28f824f0d61 0x14b40d18b430a56 0x3203dc4fb03ba 0x4452878500ae) (w 0x15e0d2807a801b 0x1ee00084950531 0x1ec0c3846f09e5 0x125400684c90c72)))) (q (q (q (w 0x360008021107a 0x10fc23786bd161d 0x20e26086a280f7 0x114c0e4800b0dd5) (w 0x162c003843f179e 0x4320849508de 0x2e0068021107a 0x59a047c007136d)) (q (w 0x190400580a5830e 0x34010883d0002 0x1704549859c8017 0x18142b8855b0526) (w 0x17bc12487330d5a 0x22640a88827060a 0x12cc144864110b2 0x126c21983d1098e))) (q (q (w 0x224445287850f46 0x2c11e856d110e 0x8441e800d0002 0x17141f38512815f) (w 0x190424a80af0a76 0x10cc010883d0512 0x4006800b047a 0x23c4068826815f)) (q (w 0x229400584b3015e 0x8441e800d0f0a 0x132403e400b8002 0x34000800b015f) (w 0x360008a390017 0x30e0038495071d 0x2a5c510889f0485 0x1b5c419855d0ab2))))))) (q (q (q (q (w 0x2f4460870d05da 0x12cc60687450e8e 0x20ec2bd85ef0186 0x20fc41b8771106a) (w 0x11d40138021001a 0x1254000800b044a 0x400584750a96 0x1a40ef83e48003)) (q (w 0x2e07189210a7a 0x8aa006c06f0a79 0x409d81350216 0x1cdc073817f017b) (w 0x47443d849f0f46 0x30e010883d0002 0x11dc37e86ab0e59 0x30c0c68477017a))) (q (q (w 0x2f6010883d0002 0x2f40c4849f1061 0x1e4a061c0210002 0x8424a80c31856) (w 0x8600080bd0312 0x2f4010849501b5 0x4fc34340018002 0x33443d88a10002)) (q (w 0x1a8a010c7850f46 0x1c7c5c98c9f03da 0x17c42f98565128e 0x26d437786f50b8e) (w 0x10944e18bc3131e 0x2c4205ec8591132 0x27e430180f9073a 0x1f2c6c04097812e)))) (q (q (w 0xb4c12281728187 0x2c2c341869f0666 0x230462581270ed2 0x32436186810d1e) (w 0x270c52b86fb0de2 0x37e0808295084a 0x228442c88990002 0x21ec0108785029e)) (w 0x1c7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429167669),(3,163),(4,14631420108),(5,5152346127410741033284536060027029),(6,1117010915356762249),(7,9408875429215654650009),(8,9408875429215654649908),(9,6457112610508662448260),(10,80273342496881),(11,2150158270771006118240178770485254),(12,153933305790469),(13,12102523340762456391750),(14,1207024627612819469),(15,1315106069726666765),(16,74962256262186913917763637),(17,9408920459712893739140),(18,128450877253388956818538501),(19,2040039),(20,14647975838706609340434),(21,1031448024693047511),(23,77077286114673359315992672),(24,34155954888306602816315445),(26,69825162911773),(27,548888),(28,8855450587357299531933),(29,1031410636062523525),(30,1117013668296630296),(32,38387896287284599861149758),(33,4685950412020546707485),(34,51177468600430877382097629306215931924),(35,32039153918684608174850087),(37,70124560519167617329586228),(38,695756458143952488287697387573),(39,9150598492536652357815),(43,9372026980363983839415),(45,59848285179029953738506375),(50,7969961819877565210759),(51,9731907719),(52,10268778631),(53,9408879932815282020505),(54,9731907717),(55,10268778629),(56,10268844169),(57,9408879932815282020535),(58,508960088569274407),(59,1207024624592855044),(60,1148554259388358860),(61,614087478790756307117500981405),(62,9408924968812025667637),(65,2576128491667399616550149602787372),(68,2150175605558333572413413044690969),(69,108313439240333),(70,1753241),(71,1085491218207924381),(73,18777495630924891646501447649448075289),(75,812173299729167462258352267281),(76,1416251145350903098772246014460033035112136724),(79,454892702778204165),(82,9445818456958974828701),(83,594254744318996231959079321625),(85,9445881510652964167887),(86,1085494516071661704),(87,1148550411231879221),(89,572019281995767868),(91,74957939201573638822404121),(92,12013690932),(93,896314743211597958),(94,9150094023949189611580),(95,6936696433976968110220),(96,567029737112088340201682813060),(97,517290344499812281989026262223235146268716),(98,7748474770410060284051),(101,9408924968811891458263),(105,633897843965317322347839201425),(106,19949194611137382822494212),(107,7969961814378463600793),(108,90170222338100),(109,1121520017039089817),(110,86321663205428),(111,2292174757820812882356453586993177),(112,10000425012),(113,74962256262186913648533557),(114,86321931657268),(116,84122639835188),(118,10268876852),(119,86321663090740),(121,53332622925884),(122,10000310324),(123,5756068780064155664437),(125,17181909221),(126,1396149973036507155),(129,463901001544572935),(132,123708011634841),(134,7969817686545534091396),(139,37886081120600783475727312017535967256),(140,130307430383805),(141,8302007697010741805108),(149,17047003262),(150,172882219891467664331225346024917789220889),(151,17114513520),(152,12953264180),(160,386578382959305069783817540949022127398932),(161,127554490237064),(163,292766964819337236),(165,11074052148),(166,58337054090517623159799948),(170,2576145826152975343767180400001078),(173,982954919004755152506145939479),(175,4685909887870707359769),(176,103365100068916),(179,1153054010859249824),(180,63476884484075986748987278179986235412),(181,9408924951217222058144),(182,85837238488378480580075540),(187,1144037465621504206),(194,8892344039765556920453),(196,16711688345),(197,1013428673683046545),(200,9408852909568317464733),(203,594281042293027106009832898692),(204,140204444410049),(205,125357547167876),(206,136905372795073),(207,67707889651728349851230341),(208,136903627317395),(210,15638257893),(211,1153045214363574432),(213,1603336999258202157),(215,91270472073265),(216,1315106069726666756),(217,11611185204),(218,11611185285),(219,15369347237),(220,127555161325704),(221,15369281588),(222,15369281669),(223,8855428066059956232326),(224,572019281593032729),(225,1040449723704950919),(226,227057674862654),(227,120960775659572),(228,66498890018086140991692853),(233,32040297616812779986280454),(234,12282355879),(235,11745419399),(236,132506655146159),(237,12282290311),(238,15503646887),(240,571997215223580457516104564884),(241,153935319080968),(242,1121515617112555584),(243,8855464093756255600737),(244,140204444491929),(245,1035932929870848134),(246,911232072313303401007386591279),(247,508962289740161053),(248,15637815463),(249,38387896287281850679541840),(250,572010484359143453),(251,128103373414452),(252,9372062935482045472797),(253,127555161342116),(254,1044931881714614408),(255,1148550411634532545),(256,23623114843),(257,103364361756724),(258,1806001728584532012),(260,1441214007528095761),(262,1148550411634614487),(263,4685981958111746293808),(264,136903627292767),(265,123709487816756),(266,102266259734690),(269,93091789624847666172502036),(272,115465624213973144219402310),(275,105016045478050),(276,1035927981531652233),(277,10268852361),(279,118761349873733),(281,84122639941766),(282,549492486222348317),(286,1117016417613045964),(287,1288056434617171990),(293,72544072572557683256926340),(294,2029380566378038370324),(296,572010482681421849),(297,8892375605649576943782),(298,869295345074798742),(299,9187469458833348427829),(300,1878063173799215172),(301,16040190086),(303,175926222905361),(305,175926222888977),(306,1030000268750847518930242838548),(311,12953460911),(312,11879702673),(313,132503634845858),(314,9445602261083559796881),(315,8892344059559652221088),(316,34894767841060027128888498719814821849828503699500),(317,12953460909),(318,11879686289),(319,16174686381),(320,314470926044064373018454409269),(321,9408924951215812640820),(322,436893148682518557),(323,12953460881),(324,16174817457),(325,16174686353),(327,9150598493086071398453),(328,13577312604387119865903),(331,169328750534676),(335,12282388532),(336,12550823988),(337,4685981958111478022221),(338,2150190460838805019495259122638869),(340,69825498677313),(341,103366039732276),(342,125906027847732),(344,136903627669652),(345,616560638417167411498902626357),(346,124830741284521571779485790),(349,16711860326),(350,10330460422898958106632),(351,98417364869172),(352,97867541938228),(353,103366039601204),(354,106115557187636),(355,846774597487591476),(356,103365100077108),(358,140204444491991),(360,117659958190103),(362,1260132316170927545219315148116030458337345556),(363,57733181580107307937882248),(370,136903963369668),(371,9445881510103208353982),(372,572019281861812316),(376,14905446628856040955950),(379,7674638247921714299013),(380,1950094376336465940),(387,1711429986982141981),(388,106115557072948),(389,869298643609600157),(390,842263300809064500),(391,103366375276596),(392,106115556941876),(394,851275997957562420),(395,7084410015749628149916),(396,9408924951216685023285),(399,4686022490508124471375),(410,15237582629110666403887),(414,1148524020670759074),(417,1148555360107765935),(421,14094924830806597050415),(423,140204444491992),(424,106113879220276),(426,13245334264205454123073),(427,14020966714974589665325),(429,77077876478043214352932916),(432,16712016101),(435,9408965508355497402529),(437,124809335308436),(438,869299194304897169),(440,1121515068900688019),(441,77380144655278989489971345),(442,631424683637776780089636610201),(443,824255499839086727),(444,118209782014004),(445,1491011),(446,871541827770219226154515415084),(447,125906363514932),(448,8560320693825529217076),(450,8412688190593614192788),(451,572007734573457461),(452,38387564200849228897681488),(455,1121518367771648162),(459,981903479848280197),(460,1031442522436575284),(461,125358017388676),(466,4888627758121361310770538675757108),(469,1927591222076416020),(471,631418941572174994578355667078),(475,4686022485558174400572),(477,360325355262885896),(479,1148544363515281623),(480,16712081623),(482,932334193106534532),(487,125908712800453),(489,154487558250541),(490,940931147427753928962494439477),(493,15827815377532200001548),(495,1148550409084174511),(496,35738087776278),(501,572019281996030044),(502,107603769972681810709037124),(503,1711437684973281372),(509,1148522920622260288),(510,1148544911525994674),(516,3984933620768339263548),(517,1148549861341847756),(519,100616321007668),(521,9371972933319761895556),(522,34155954874775461760983065),(523,7969862720892540354693),(527,23623114829),(528,125358352932996),(529,10537312308),(534,435580207154340540889087120703751435894788),(535,1117016417277452433),(538,292764215905845272),(540,8523364136589280223366),(541,15385557416364722659388),(542,2292174755704676234238833057022001),(544,123709756219444),(545,97867541930036),(546,77380661380287484403138717),(549,77078282274882689963360404),(550,864791743836618804),(555,1085495068914720932),(556,1711427238538682397),(560,103366039478324),(562,5192893616968577866350577162248368),(565,4169459612148881293380),(574,193520556802127),(578,8523368657781093736580),(580,136905372737751),(581,8560320682279046381620),(582,118757189115956),(584,4685896368825488080944),(593,9408924968811555815614),(595,65289927183398269757833348),(597,131957436178623),(607,680079281887830066),(610,69520577224711166858862737),(613,1044961022799544372),(616,1769950938648330244),(617,100617059221556),(620,517249470738941896732370571442872218198062),(629,16712081641),(631,100065759912069),(634,77380661308242536896782496),(638,15436906723),(640,7564011834922329342097),(641,14056914439506230026321),(642,9445881516148374601911),(643,23623114831),(645,124805576818740),(646,572024229395660855),(649,123709823836356),(651,487303127007551872439725161050508355837996),(652,125906699345972),(654,1022603762376907489940922572903),(655,9798992004),(656,136904097587406),(657,990910128676118580),(658,3137893),(659,105563585749045),(663,631424684080543677154078244996),(665,1085494519158644788),(666,125358822285364),(667,801736402056486964),(668,104465886666804),(669,16175145191),(670,1117010915356762244),(671,96768164659336),(672,16175145189),(673,1878057676240879652),(674,33853944789819433645621292),(676,77078245412924138787963070),(678,4686022490508392587311),(679,876598),(680,4685981958111746359351),(682,120960708714548),(683,18790686727),(689,16712081601),(691,195719848542285),(693,61146779973436310767701744167141457964),(697,932334193576419462),(698,131957301805228),(704,72845344589564887233036424),(708,117660630351933),(712,7969961801733610037300),(713,175926222970933),(714,1144014920733589556),(715,9408852905717811953817),(716,1085493419445878836),(717,869298644213579828),(720,4685981958109330333749),(721,1153054008711561376),(723,16712081633),(726,972865490979594390),(727,136904298905664),(730,7932924201697455186054),(734,1017933926738911284),(737,8855405542563321716870),(741,16711983319),(743,72846082535909921343668276),(744,3984789487985929674774),(745,876646),(750,4686022485557972779030),(752,103364630306868),(753,1657386792527913039),(757,4685981957011966492727),(762,1720444883154198590),(765,118211258556468),(766,106389383272716445430431788),(767,103366039642164),(772,1878056576125116461),(775,63473212966837899587181743815665393708),(777,15504023685),(780,127558717841460),(781,66498890018109781162639412),(783,9187505484881386831924),(784,486424497910898710),(785,194068164886581),(786,1085494518219202713),(787,9408965514403885097150),(797,129757876101284),(798,279807395538526155540900724765),(799,972865490711117957),(805,1842008532686258180),(807,1787965337157812228),(808,1823994134176776196),(810,1751958533056086060),(811,1819512527466643500),(812,4169401060404111065105),(814,6752192951792697843736),(816,633902378359356468307674103970),(819,84122438541444),(821,3318029),(822,3481873),(823,3547409),(825,12617670708),(826,1612345298225864751),(829,3449113),(831,3514649),(832,3547417),(836,3547421),(838,3514655),(839,3547423),(840,2287643984011888607252),(841,3252517),(843,292766964819337254),(844,1148524020133584948),(846,3252549),(847,1783483730447679532),(848,3350833),(849,262470492037476332793191841836),(850,14647012062339038109700),(853,123708011389061),(855,292764214899187720),(859,3547445),(860,116009483796532),(865,3547447),(866,17114800369),(872,3547457),(873,972861641346555956),(875,16711983320),(877,3449161),(878,9408875429215923265689),(879,17114800353),(880,14610298737421724516418),(881,8486475169636157939865),(882,118757524684933),(883,819690320177823768),(886,100615582834820),(891,15436669071),(892,131956228079773),(894,972895729965277319),(895,3416421),(896,3449189),(897,3481957),(900,4685981958111746293798),(902,3449191),(903,4685981958111746375745),(904,118210252169351),(905,2941239),(906,1144050651304042549),(907,1116992773616033889),(908,9408852906269715611783),(911,3481969),(912,869298643609600052),(913,69825162911804),(914,1044935730005196936),(915,4685909873026494865433),(919,1026939474309972100),(920,7139670653093488380752794984235052),(923,1777688),(929,136354073264332),(936,860257354326458460),(938,1148542163887808564),(939,137454121574547),(941,508963389520125997),(945,153934245339143),(947,77379554463065167384551569),(948,208913383776309),(949,1117016417613095127),(950,1153061707239350462),(953,136904097587350),(954,1031443076353261701),(960,14499438108649850052614),(964,193520556703773),(975,8458044611211885939178449555259421),(979,136904567349401),(980,1035946675980648582),(982,160950945671160478454159474712),(984,9372026958920956649616),(985,118761685328007),(986,1121528813467656345),(987,9408969986661927780404),(989,16712081561),(991,1148518521837469846),(992,122060220711065),(993,1720444883556638767),(994,1148554808607236246),(995,1878063173933506628),(996,1148536115432972423),(997,208914457829467),(998,77380144857966262831497378),(999,614087780653078085693975265304),(1000,277318517883936931956115259401),(1001,15053034108739421585474),(1004,69521425950599287017889927),(1005,8892362064610836152372),(1006,1878051626175340580),(1007,1013428677172691077),(1009,292766964819312665),(1010,292766964819337241),(1021,8523368657784918974599),(1022,572010482681421853),(1023,1878060425019949116),(1024,1657386792057839633),(1025,131951932645510),(1026,572016532612694076),(1032,631417127851404188653938983060),(1035,9187478466033005797508),(1060,195728371490883),(1065,62128581517357),(1067,123160135065756),(1069,136349240836228),(1083,1950094376470626329),(1107,175926223011895),(1108,2892057),(1109,136354543149262),(1110,16712007833),(1112,210015244501047),(1114,4686022490505305563183),(1115,9408812373322977894598),(1116,3383607),(1118,2287643992258225815572),(1119,210015244525623),(1120,3416445),(1121,262463238002884740209696759812),(1122,4501491996077509541968),(1123,549498534677430364),(1125,14093884496544566927422),(1128,136904768675993),(1129,9372067517708096766078),(1130,3383679),(1131,4685981957011765166135),(1132,292768064330965014),(1134,4686022494354267406391),(1141,1148554809748234456),(1143,4685981954812741689361),(1146,3514721),(1149,139654688735358),(1151,572024229395562561),(1152,1589803657367797780),(1154,15237582613718174720022),(1155,1720444882952658999),(1157,1085494519158989007),(1158,77379554359460933263442077),(1159,170978420686903),(1165,3514653),(1166,1143996227424518168),(1167,77681785940487368946647176),(1169,1787965337627713540),(1175,120960776331412),(1182,3416373),(1185,1148522920622260386),(1186,130307430523052),(1187,3383655),(1188,116010759012502),(1190,4685981958111746310192),(1191,8523409190731657134287),(1194,193522570109020),(1198,752170963269247026),(1201,169882734526524),(1202,4501419918139754577940),(1203,1711437683899146269),(1205,104465886683271),(1207,1932183892480761948),(1211,176477790765107),(1214,140754200305879),(1222,549492487162134588),(1223,549492487027818556),(1225,1387141674270367780),(1230,1441221704109449264),(1231,38387896273771049448300582),(1235,572010485164671031),(1236,122060220588185),(1238,77380144830929270763659426),(1239,208915732856892),(1242,486442092244631612),(1245,1080989267109191734),(1249,193521630584924),(1250,9408924972660920205478),(1253,1148555905367113890),(1254,549498532529684540),(1255,549498532529610800),(1261,176481749901320),(1264,193521630584861),(1265,436899746759081992),(1266,1477242806694625348),(1269,4169459615997507649616),(1270,4169450602750603296816),(1273,105565935550637),(1274,153935319080980),(1276,153933305790481),(1279,136903627776207),(1280,14093884496544566927454),(1282,17181909217),(1284,2398355985746165399560),(1286,1396151622304055321),(1289,572007734573498423),(1291,140202833797270),(1295,69825498357789),(1297,1878051626175340564),(1300,17181909207),(1302,175926222913565),(1303,16711950529),(1304,136905372795105),(1307,117657945956485),(1308,136904298913985),(1313,1117010917370028164),(1315,17047683195),(1318,262463237744553761983627837444),(1323,3579082725447514112020),(1328,972865490711134341),(1329,1441214007528112173),(1336,1148524020133937318),(1338,1044962122310688903),(1341,8560320698771720708229),(1347,572010485298987070),(1351,105565801275548),(1353,131403921899695),(1355,1612349146651205670),(1356,1148541614467260563),(1359,9372067517708096954560),(1364,572024229194113084),(1373,819740898450972726),(1374,9408924967160811716770),(1375,1035913683047817277),(1381,123709958054086),(1383,1396149973036736537),(1385,1603343596663906372),(1392,1396146124343336982),(1394,1711423389912408109),(1397,1441214007527841809),(1398,120960709066900),(1400,175930383802427),(1402,108312969494662),(1405,1477234008655077393),(1409,1396151622304153625),(1410,1040450275608289415),(1411,8265123248501995831444),(1413,1787965337627672585),(1415,74961592143371466979074180),(1416,122060220711062),(1420,34156176199688194714189870),(1422,1026939476390346884),(1423,508962289740382268),(1426,67103352950441142543122578),(1427,69825498677308),(1429,8412697201091672653972),(1430,549492485215731741),(1431,122408425186410819356295234),(1432,119688342092277903713206338),(1434,1657386792057962544),(1441,118209782268051),(1442,3578961117264472154137),(1443,2398355985748178911254),(1445,34156139337734042524713008),(1455,130307430326404),(1457,11437445232199360462895),(1461,1585320401322893335),(1466,193520556818449),(1467,4685981960860659843152),(1470,122607224676495),(1477,7969961822626344386713),(1478,1035946124077375622),(1480,508962289740382244),(1481,1612350795918622799),(1482,4169459609949858037808),(1493,118761685827734),(1498,1657386792661942317),(1503,1603340847884836900),(1505,62128917159996),(1506,1711543786435780653),(1508,1387141674270367764),(1511,120960776290437),(1513,572010482681200662),(1515,1261037034668236822),(1516,175926222970928),(1522,972895731106570390),(1524,118761350340756),(1526,9408879927867479834831),(1528,1148538315932745878),(1531,999919528296767623),(1535,1950128461331210265),(1539,136904097587335),(1541,972895731106242695),(1542,1720444884228038750),(1553,131957301805245),(1556,118761349226517),(1562,175926223028277),(1565,5192928280801130306443336580513926),(1573,1878051625705553965),(1574,139652338819167),(1577,131951059804241),(1579,1777817),(1582,544759510679549845812714553484),(1591,77078245444448234050519202),(1592,292766964819312662),(1593,4686022496006085288016),(1595,1071984270166999175),(1599,1720444884228038718),(1605,7969961814378463568008),(1608,193528878342224),(1609,126457864577158),(1610,2150158270771006118245676865765422),(1611,208914457567291),(1615,279808000370424893023302664236),(1617,69825498456117),(1619,4685981958111746310204),(1623,51177428023221085793878941840464576518),(1626,1783483730917580844),(1628,9445881521098123124919),(1632,1711427238203236405),(1642,9445881521098123239623),(1647,1387144423049437204),(1655,4169459609949992255536),(1662,136349105725449),(1667,13208377720165357772847),(1672,1603372184301789285),(1675,1396207697397170198),(1682,1441214007528095789),(1687,122113314206249757130080309),(1702,2213857015963387609108),(1706,33853833920188962826453008),(1707,21103644591356310488466182758950354988),(1708,572010483352510493),(1715,9408884439714182652111),(1720,118761014583444),(1723,123314344747336098625716290),(1727,4538408008819061309486),(1730,572019281861550133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2c04b84cf0b85 0x1a0436d876115f6 0xbbc37d86f306da 0xd043e480bd1386) (w 0x228444883eb114a 0x157446340978002 0x15c2f784bd110e 0x295a078c8a1114a)) (q (w 0x109458f8b91055e 0x50a07fc001110e 0x3fc0d281bd14f6 0xff416f85db01f2) (w 0x407880230682 0x209c04b81dd1142 0x21ec3c2802101c6 0x1e8c066824c8043))) (q (q (w 0x25417b4023852a 0x1e4267851f086e 0x1efc61d82a70462 0x2a204ac00705b6) (w 0x1e45be843700fe 0x96c2c0874280ff 0x18ac2fc82310b1a 0x1b403f8cb9157a)) (q (w 0xc640c980951486 0x5ac28287c90682 0xa2450f88a50c6e 0x1e8c43d8023104e) (w 0x8e00380210f0a 0x16d415c82930385 0x77405681fb0352 0x1cfc35b8bc9104e)))) (q (q (q (w 0x14ec452830512ce 0x1e8c066802303fe 0x84144887b0f0a 0x1fe4b18bc88047) (w 0x25614a815b1179 0x25e25784a90011 0x2b617a83030d3d 0x1a0419a89f90d4a)) (q (w 0x263c27186fb0dde 0x136a071c5ef084e 0x33f421380a302e2 0x1a9c13580a38ec2) (w 0x19b437d83730caa 0x19f4340831b0666 0x22f417782f50606 0x22640008d4d0246))) (q (q (w 0x18dc080859f06a6 0x264a078c251114a 0xccc1358219015a 0x19b437d8acf0146) (w 0x19f4340893d1172 0x1d844fc86790cee 0x168a051c1011132 0x2c4207fc1830c6e)) (q (w 0x14040a68079017e 0xcf41898081098a 0x1aa4051818301fe 0x32408187810c9e) (w 0x407880c7019e 0xa242cf835310b2 0x22940ff8891052a 0x21ec3c2800704a2))))) (q (q (q (q (w 0x8da040c0230042 0x95428f8087036a 0xb7c16d81d5054e 0x48407c87510e22) (w 0xbbc2ad86fb0d02 0x17bc59388c509c2 0x1112043c289097a 0x21a051c0070c6e)) (q (w 0x22943b08cfd084e 0x1d441b640878146 0x2fe05188a5097a 0x229459382ef010e) (w 0x282043c0010146 0x19a4056801d0122 0x33f421389f91246 0x33c3b088591132))) (q (q (w 0x1a0433780bf010e 0x255446382ef0df6 0x17bc25e8001164e 0x20441380a3114a) (w 0x21ec3c280210046 0xfc030842c803b 0x1a0452b82f90252 0x10944e186fb0da2)) (q (w 0x216443d883d1142 0x3492010c0011132 0x34bc1948cb505e2 0x3242ab86510c9e) (w 0x1b443408021019e 0x20f445089c30df6 0x444c885910f6 0x138a010c785003a)))) (q (q (q (w 0x1b3c37d84dd07aa 0x19e433f86811182 0x1bc45b58c348047 0xbf451181230d92) (w 0xfe00088590046 0x224370816f0051 0x137420f847d0402 0x230c09340298046)) (q (w 0xd7c5e283290fa2 0x1bc436888c1186a 0x33c06480290df6 0x417e8023007e) (w 0x21ec41e88591132 0x1e1400e80210b3e 0x31fc0b68a00803b 0x1a2446a80571122))) (q (q (w 0x1fc39f8733104e 0x445285ef0c0e 0xc143c280cd1142 0x7ac00280c08043) (w 0xebc1b18341067a 0x2ac27a876705ce 0x285c38c81c91156 0x10fc3d180210c72)) (q (w 0x86003801d08de 0xa6066816917ad 0x1cfc34486b70d02 0xc14305873311aa) (w 0x22ac21784f6807f 0x63c2378767034e 0x157401f878480af 0xb9a01fc0011142)))))) (q (q (q (q (q (w 0x229431c80730682 0x1adc5e48827007e 0x221c2ae860b0e7e 0x33445080010042) (w 0x743d183050f0a 0xe601580388043 0x221c1f78bff0e7d 0x7425687850072)) (q (w 0x224201fc0011142 0x30341cb8b43032e 0x12cc26384c3056a 0x11bc21f88a1009e) (w 0x209a027c8d5095a 0xfbc399804f007e 0x22840008039110e 0xe6010801d095a))) (q (q (w 0xe445284c90321 0x20f4010801d08de 0xe6003833c8043 0x272a01fc0070429) (w 0x1c18a404f800e 0x206003872080e7 0x250a043c0070615 0x1c1e24089800e)) (q (w 0x2860038abc8123 0xa0a051c0070a6d 0x1c48640ab800e 0x3060038c6e817f) (w 0x186a078c0070b9d 0x1c13a40ff800e 0x49600389ac8243 0x15ca094c007102d)))) (q (q (q (w 0x1c113413f800e 0x536003838e8293 0x19820a8c0070a5d 0x1c253415b800e) (w 0x5a600382d682c7 0x12a0b5c00704e5 0x1c3e6404b800e 0x5be003859a82db)) (q (w 0x2292003c0070f7d 0x1fc2f780af815e 0x43d180cd060a 0x2943c28021003a) (w 0x20f4010801d0c82 0x1a040148784814b 0x235439f86890d6e 0x42f786070e66))) (q (q (w 0x23c014c7a3060a 0x20f401080a5104e 0x8400e80af003a 0x1dc03082bc8043) (w 0x1a4c00f8965016e 0xb8c32b869f0cd6 0x2bac516835904c2 0x246c364815702b2)) (q (w 0xeac51188530cfe 0x228444c800109fe 0x1e8c17d8785019a 0x17c15e401f8042) (w 0x9840ab86b7195e 0x19fc48d89cd0e7e 0xeac05b8cc1139e 0xbec00f88870aba))))) (q (q (q (q (w 0x226400087a3019a 0x22843c2802110b2 0x1c64523807e803f 0x1ec0638803104e) (w 0xbf4000802b08a6 0x12b4237843f0042 0x1c640df402b803a 0x8243b080d30c8a)) (q (w 0x1574660873f0da2 0x11bc256802b110e 0x228400f82fd087e 0x841a9801d0002) (w 0x7401480ae803f 0x1c8c4524029803e 0x11bc25680cb0057 0x8417e801d0002))) (q (q (w 0xc200ec01f0052 0xbf4391401f8716 0xefc0cf853c8043 0x47439b843f0f52) (w 0x14f424288108053 0x1cdc21f80290c26 0x112c1b34077823a 0x14f411580eb0276)) (q (w 0x15e425984670216 0x1c7c47a85a509be 0x157422c873b0e7a 0x7d44528077110e) (w 0x421f87370dfa 0x10943d1801d023a 0x1ee41e88a110f6 0x1c6a047c0c7160d)))) (q (q (q (w 0x315c00e40a58a3a 0x3442f98a4c816f 0x2cb40e78075020a 0xc9434b8c71028e) (w 0x1d6429829505f6 0x1e8c42c88990002 0x6dc1bb40cb9122 0x1c940ca854704fa)) (q (w 0x1b9403481db021a 0x4440038111171a 0x229405b80cb104e 0x1e8c1a9801d1ab2) (w 0x32e43d88a100f6 0x221c36480c70875 0x1fec03b88a7028e 0x356445280b7087e))) (q (q (w 0x1ec3d182fb003a 0x1de065887b1142 0xea428f87370dc9 0x12ac298407b823a) (w 0x25242ed807b08da 0x7745a182df05ba 0x7403b88270222 0xcdc41340778196)) (q (w 0x235463f831b0dc6 0x22942f786070e66 0x11dc0008891001e 0x1aac125400f803a) (w 0x235423b88b10966 0x22942f786070e66 0x74182800100d6 0x1ac084882680d7))))))) (q (q (q (q (q (q (w 0x20f418288a1001e 0x1684450400f803a 0x1ee25f8a1680d7 0x2294007829505f6) (w 0x1e8c03b800f00d6 0x2942d5406b9122 0x285c45240a58af6 0x3c1338891014a)) (q (w 0x4440c587610852 0x209c450801d08ee 0x1ae3d1807700d6 0x2964138001070d) (w 0xbec052807b1149 0x1ee0078827052a 0xea409b80bb0a7d 0xb745c5822b0f62))) (q (q (w 0x62c2cb8b4305be 0x1ac03d811103ba 0x3c1a9801d08ee 0x232a007c7a300ee) (w 0x17bc39988d5065a 0x21ec3fe87a280d7 0x1bf40144077904e 0x7408e8737107a)) (q (w 0x7e2014c077114a 0x20f400787a303fe 0xa6413802910f6 0x47439b80651719) (w 0x740148625003a 0x59a014c83d001e 0x20f4014818d0c82 0x2932014c00f003a)))) (q (q (q (w 0x1b2406885f31896 0x2cb40838105039a 0x31c434b88a7028e 0x216444c8001064a) (w 0xa43d1829505f6 0x226402180ae80cb 0x21ec014800f0f46 0x1e8a032c89100ca)) (q (w 0x160203bc0291ab2 0x1c0ca827f010a 0x229403c81111916 0x2eac3d9805300ee) (w 0x47439b8b8d1352 0x4440148353001e 0x21ec00e8065104e 0x450b802a800f))) (q (q (w 0xa417d801d0222 0x1c03288270f46 0x2d1c07c88108057 0x10fc1928147018e) (w 0xa5417d801d08e6 0x1e8c44c8043114a 0x189441340538052 0x1c007801d00a6)) (q (w 0x1e8c44c8042800f 0x7431288270052 0x1c015820d114a 0x8ac20b4007801e) (w 0x3e2d6810b0a7a 0x1c41e817f016e 0x1e44d44029803a 0x10d43e788271ae2))))) (q (q (q (q (w 0x53c00e811d01ce 0x3a015c0b7000e 0x3e00e800702fe 0xa401587150051) (w 0x3c41e402b90f6 0x35c41385a1001f 0x74015818108ee 0x10e44888a1000e)) (q (w 0x209c00780c7028d 0x740c0847701ae 0x3e446c4053800e 0xbf419280530266) (w 0x10c4528a990456 0x11dc06b8827001e 0x1c00e802b0302 0x3c06b80a48087))) (q (q (w 0x1c00e84770302 0x14c03e88a480a7 0x11dc0078043051e 0x23ba007c01d0056) (w 0xae0be8761097a 0x1d8441383270cb1 0x403480710872 0x4ca021c00f003a)) (q (w 0x2dc01580430016 0x3c003801d114a 0x2e43d80291142 0x10fc5f686f90079) (w 0x3c003801d023a 0x138a005c00b016e 0x44441383250c46 0x228421280290016)))) (q (q (q (w 0x2e43d801d0002 0x47417e83250f59 0xa414a8007029e 0x740058625104e) (w 0xbd458c400b801e 0x12b4073892e801f 0x74005800708ee 0x2e1828234800f)) (q (w 0x1a00ec5ef18e5 0x18cc07d402988e2 0x224c174887e8057 0x3da01ec027111e) (w 0x88458e82b30df2 0x1ea41ce84b30006 0x2eac5f2877306e2 0x1bbc07c894711aa))) (q (q (w 0x1b5c01389c314ae 0x1482021c425087e 0x14e12b885702ee 0x2543af831b06d9) (w 0xbbc05687a101c6 0x1fc2a68727013e 0x17bc44a8855052a 0x314c11780a680cb)) (q (w 0xc6c388836d1006 0x12f45938a8705de 0x1354032882500a6 0x228c36b8885087e) (w 0xd2c13440438086 0x15ec3548b95176a 0x1c7c42483ed09a2 0x18c37f894711aa)))))) (q (q (q (q (q (w 0x1bc437786f500be 0x32421284e313c6 0x31c22a838b019e 0x10fc36b803d0086) (w 0x150a029c02706a6 0x255459386f1055e 0xe2c02988a3110a 0x10fc02180c708aa)) (q (w 0xa400086d7007a 0x45c3c3403d800e 0xdc3bf877d0f06 0x1c01386d7007a) (w 0x2a7c003403d8052 0x288a01ec03d09aa 0x10e4e186f105fa 0x14e4f2839d116d))) (q (q (w 0x19600380290dad 0x1a601e8199000d 0x230438f85670185 0x1bd417a83030dfe) (w 0x10944e18b1f0de2 0x20cc038c55d09f2 0x1de013882b106a 0x1154595838b00a5)) (q (w 0x1bcc36d8043018e 0xefc21f80771386 0x40328069004e 0x10e01e8029000e) (w 0x1bc407c821109b9 0x302029ca230246 0x9f413884ef009e 0x3e44fc875f0152)))) (q (q (q (w 0x2f944ff86f7081a 0xb4019840b116e 0x11545f48b1d1656 0xbf40118053018e) (w 0x1b5c0cc883b087e 0xefc000804310aa 0x1c0138029007a 0x200c0a087648047)) (q (w 0x9843a7876f06ee 0x178c66f81a904ba 0x6ac5df8b351002 0x1a24380871f018e) (w 0x1ce439d84550d6e 0x33041c5838d0e7e 0x6643b882fd0062 0x1dec27c855d087e))) (q (q (w 0x1df43c1842500ca 0xf401180370efe 0xa400380270002 0x2e4c6bf8cc08047) (w 0x1aec385873f16c6 0x1fc51186b70b8e 0xb617e829519be 0x15741f7850316ed)) (q (w 0x21f443880338af6 0xcc41a403d90e6 0xc2021c833107e 0x224c444802d1852) (w 0xf451c8043070e 0x10fc01382cb06f6 0x9c51c803c809f 0x224c6c2887e807b))))) (q (q (q (q (w 0x1adc063804480a7 0x33041c5873f08aa 0x2174444855d0062 0x10c17e80530166) (w 0x1b5c027854f007a 0x26ba01ec43f004e 0x28e43b882fd00d6 0xf43be87790f0e)) (q (w 0x8441d403d804e 0xf443c88a31472 0x1e64066802c8043 0x44398831005e) (w 0xb2c1bd8007004e 0xd842778150805b 0xb2c0168a1711d6 0x992016c0070332))) (q (q (w 0xbf43cc80cd1446 0x44228831005e 0x664016854f059a 0x401480230042) (w 0xb343bc402d800e 0xa40118021005a 0x21e2016c0070002 0x4010802d059a)) (q (w 0x860118029000e 0x1c0108189153d 0x12cc29384088047 0x11e409b877301ce) (w 0xf6c35140298312 0x1da43e58ae5013a 0x1c7439d83b5166a 0x1c14381857f0db2)))) (q (q (q (w 0x11ac12c8759073a 0x5f41f888b715a6 0x2c1c09d83850716 0x43c00a80eb08aa) (w 0x20d441b855d0052 0x47401b81891066 0xefc0d0822b0f4e 0x109421f8479004e)) (q (w 0x1b442c9881e805b 0x182c014873f0222 0x9c43f82fd0aba 0x220403a8434807b) (w 0x240426f4037806e 0x1dcc06384b305fa 0x1152021c479026e 0x43c00a80eb003e))) (q (q (w 0x47414a80370086 0x109401e843f08f2 0x5200fc7a70456 0xe2c087845501d6) (w 0x20744dd80310052 0x10fc11587a708f2 0x4443e28374802b 0x52014c43f08f2)) (q (w 0x1094016803d003e 0xa40d0822b0f4e 0x51c0a7808e802b 0x20ec41282fd086a) (w 0x47421f8029002a 0x11e40c48027077e 0x31c66f881a802b 0x1cfc15880290d6e)))))))) (q (q (q (q (q (q (q (w 0x15740188cc10716 0x21cc43c883110e2 0x9c0008023002a 0x8400387a70312) (w 0x148409f813a8003 0x36c27284ed180e 0x6841158479140a 0x840038001002b)) (q (w 0x2440878be48003 0x1c1e08000803f 0x7ec11481b88003 0x2cac27787c4800f) (w 0x11c41df843f163a 0x86c3514021804e 0x136439f86b7052e 0xa6000886c8047))) (q (q (w 0xb64fc88a916e9 0x15d2018c7dd0db1 0xde0dc850f04f6 0x2e4c58c8c9f03d9) (w 0x17cc2b289470e3e 0x1bbc37a85c70be2 0x138c00589b51786 0x21942128305093e)) (q (w 0x9c000886b1082 0x2e00087970052 0x2c01ec00110c1 0x10e50280288017) (w 0xa4022c0010b5d 0x2343bb404f8016 0x2e4c11d8d5680a7 0x83c3ad849b0942)))) (q (q (q (w 0x13e43848355194e 0xa2032c2fb0066 0x1b5c431406988f6 0x2194433884100ca) (w 0x1960008029004e 0x19443786310085 0x21ac014800100d2 0x2e027800b0002)) (q (w 0x2e00580010f2d 0x4b4011800f00fd 0xa8c2bd84b50972 0x3e2f788b5084a) (w 0x3c1c484970131 0x17bc45a84250546 0x6c17a8030801f 0x1a742b28b190362))) (q (q (w 0x2cc41528b770d2a 0x12d425c812d165e 0x22d421282a30502 0x3c0f980cf0bde) (w 0x33ba007c4250bde 0x12ec2be89f904d2 0x1e0400b804d0d52 0x40c24e849705aa)) (q (w 0x13e43ad841501be 0x21bc015886305a2 0x53c1658295001e 0x20bc43388410016) (w 0x1094014802710ca 0x74432400f8002 0x10940008029004e 0x21c0f8836e802f))))) (q (q (q (q (w 0x18ac2eb8a9314e2 0x136200dc3411972 0x15fc46086270bda 0x27ac37885790afa) (w 0x125c00d84b316ea 0x1d742ae8071093a 0xd0409085e510c6 0x5c43786330056)) (q (w 0x2c212800f1032 0x9c43288671082 0x21840148001105e 0x12dc049400b8002) (w 0x9c43288671082 0xbf40008bc30052 0x3cc049400f8016 0x219c4328bc3001e))) (q (q (w 0xbf401480271082 0x2e01e80010016 0x2c007c00110d5 0x114005c00100a6) (w 0xbf43f240178052 0xc84023401b802e 0x1c3c65387090656 0xd3c431886f0eb6)) (q (w 0x443388650dae 0x5c17e8029004e 0xa4005847b0036 0x2e007800100a6) (w 0x13ac000819d105d 0xc7a007c0290016 0x328c00740178972 0x3c5188860801f)))) (q (q (q (w 0x4014800b09d6 0x3c362886e801f 0x601480010016 0x22005c207000d) (w 0x75416c400f886e 0x76097886e8037 0x2408c84c708c9 0xa624e8d768047)) (q (w 0x31416d81d50699 0xae15384471686 0x11cc076848d003d 0x7e0008399087e) (w 0x16f2018c1110b29 0x16641e7803f0002 0x13ec299890b03b2 0x29d428f403d8002))) (q (q (w 0xf9c61180370ce6 0x69431d86130996 0xde00081bb09f6 0xdfc15680e10a3d) (w 0x10e000829f06f2 0x2fda022c0f50ee9 0x364004851f090e 0x7c23985550732)) (q (w 0x42fd80010376 0x6e40c78012803f 0x59c30c81fb000e 0xf42a082890c82) (w 0x4e000801f0376 0x7e3c2801f0119 0xd42023c0b90885 0x4022404d8002)))))) (q (q (q (q (q (w 0x13e080801e808b 0x3543ed829d12b9 0x48c00c805d00be 0xb2c1bd804f024e) (w 0x108c186816b003e 0x19600081bb0f46 0x17d457883570e61 0x235436786fb0f86)) (q (w 0x19dc33f86811182 0xb2c1bd80650cf2 0x17bc00b83271132 0xc9c596803d1122) (w 0x1c5a032c87b0bde 0xb2c032883d009a 0x19600081bb10f6 0x2c442d83a50fb1))) (q (q (w 0x33f406a803b0fb6 0x48c00c805d00be 0x7c165837b024e 0xc340b5803d087e) (w 0x40dd87a30846 0x141c0e68c948077 0xdec50688a70402 0x1b3c37d841f0596)) (q (w 0x19dc33f86811172 0x13c1f0803b00d3 0x1e401e88911132 0x7c0dd854108ae) (w 0x243c506403b8002 0xc0400f81cb00d7 0x33f414587da80e3 0x49a03ac00100ba)))) (q (q (q (w 0xec0388075009e 0x1512038c01f1142 0xd6420f831d0646 0x230436786fb0c16) (w 0x19e433f868107a6 0xec24f830100e2 0x28201dc8a109fe 0xec41e82890016)) (q (w 0xf403288a500f2 0xb2c450854108ae 0x2e000887b0376 0xee00f887b0382) (w 0x1c7c47a856b1385 0x1f8c35f86c105fe 0x1094165837b1606 0x17c06a829d00cb))) (q (q (w 0xdec09381230032 0x7c02783e10596 0x4448887b0016 0x224402783e100d2) (w 0x13e00f887b1132 0x102c2ba89f30ed9 0x359c26583e7079e 0x6ec27d81a50c76)) (q (w 0xc0405e40698002 0x1a4448804f093e 0xd4c324803b114a 0x21ec005859f0596) (w 0x14fc1498d168077 0x33f406382870582 0x404093812300ba 0x1e2437d86c30d02))))) (q (q (q (q (w 0xec41e804d0f46 0x7c43d800b084a 0x92005c0010376 0xe2c063821f0446) (w 0x114c13c864b00ea 0x1f4c0e581cf0a26 0xb4c24a849b0942 0x3f40808a130ba2)) (q (w 0x1b1c36688b911aa 0xd641db85830b0a 0x13fc2f7832711ba 0x11bc21f889906f6) (w 0x4c41e8301003e 0x2c10987a30596 0x21b4450803d1122 0x4940b040138002))) (q (q (w 0x1c64565885b1926 0x4c45286350946 0x150422b803d047a 0x11421f81bb1142) (w 0x4436800b08de 0x14a445580fe8027 0x13ec0d2894f18ee 0x23742bc857b1122)) (q (w 0xc04237843f0bde 0x9600082130f46 0x12546388977114d 0x1c6456580f901fe) (w 0x9445284c9142e 0x1e8c237843f0602 0x4c436800b0426 0x18f430240258002)))) (q (q (q (w 0xaac5c982ef0c0e 0xb3c14985cd0536 0x73436188c10e1a 0x267c3a687450e8e) (w 0x15ec080833718fe 0x224400888a50bde 0x167c012883d006e 0x2c10987a30026)) (q (w 0x7c165837b10da 0x11a005c0010376 0x324429140118002 0xeec340838b0df6) (w 0x4e0008101024e 0x7e00080ed0061 0x7ec0a1814912d5 0x10c436402583b6))) (q (q (w 0x2aa2005c00b104e 0x172c0294031897a 0x172c00540378016 0xf636b800a8077) (w 0x143c15085b90095 0x31c28582c101f6 0x107c5988b0b1412 0x1b3c45c88f501fa)) (q (w 0xc9c1db83590d8e 0x219c362886f0bde 0x441b086190a3e 0x10e00081bb0016) (w 0x142c1c98c230a1d 0x1a022c0010916 0x1e5c547828504ba 0x21ac21280450846))))))) (q (q (q (q (q (q (w 0xd841c082ef0086 0xd4c1bd80270376 0xf423d88611032 0x401b803b0016) (w 0x204137804a800f 0x147c2f48381058a 0xd84008882f0c32 0x400581bb0b96)) (q (w 0x9428f4007800e 0xab40dd85190022 0x2c1b08001053e 0x4c44174007800e) (w 0xaaa005c0010eee 0x416040258002 0xee00082c2806f 0xb2201ec0010611))) (q (q (w 0x421140438002 0x11e00080e0808b 0x3d2025c00101d1 0x405c404f8002) (w 0x1c6000829e80d3 0xa8203ac001057d 0x418740778002 0x1ce000807280f7)) (q (w 0x20203ec001081d 0x4269407f8002 0x21e00087b68103 0x14d2046c0010a45) (w 0x406a408f8002 0x24e00080a28123 0x2aa04ac0010a71 0x423040998002)))) (q (q (q (w 0x27e0008554813b 0x1652051c0010b21 0x407840a58002 0x2ae00085e0814f) (w 0x84a056c0011239 0x42ff40af8002 0x2e6000861e816f 0x1a6205dc0010ce5)) (q (w 0x422640bd8002 0x30e00086b88183 0x1102062c0010da5 0x406e40c98002) (w 0x33600080e48197 0x71a067c00101d9 0x418840d18002 0x35600080ee81a7))) (q (q (w 0x1d5206bc0010f3d 0x409840d98002 0x376000814a81b7 0x7da06fc0010365) (w 0x410140e18002 0x396000811a81c7 0xde2073c001058d 0x40b740e98002)) (q (w 0x3b600086e681d7 0x17ea077c00106b5 0x8e401f40018002 0x35606a851e81e3) (w 0xea036c06d0309 0x28e43b840f381a6 0x28e444840f58f0a 0xaec43640f7906a))))) (q (q (q (q (w 0x394006813481f3 0x3623b80cd0302 0x3e0548431001d 0x314071815d0275) (w 0x11cc067843f163a 0xaa2054c007013e 0x3b2062c09f092a 0x12542f780c50a1a)) (q (w 0x21ec0298785013e 0x26c24b89a6818b 0x1a9c342826d028a 0x2b840bd8655040a) (w 0x1b0c347899d01fa 0x24143a682ff0d8e 0xc45968bd307c2 0xc9c08084bd117e))) (q (q (w 0x20f42f788271132 0x147a018c87b018a 0x147a04dc0bb013a 0xda062c047009e) (w 0x30201bc04f01ba 0xdc521851f008e 0x21b4018807101d2 0x11c08980c08063)) (q (w 0x1c407480370a3e 0x221c2f58826808f 0x1c3c2809f092a 0xc9c212815e8183) (w 0x21b401880c1104e 0x21b4023883d10f6 0x9ec06f853e8063 0x33606e80428183)))) (q (q (q (w 0x3ac04d40ed8a3e 0x33204dc07101d2 0x3b2066c51f009e 0x11407940ed9006) (w 0x2ee05d80cc81e7 0x66a065c0cb01a9 0x134046816501ba 0x2a1c09e8495008a)) (q (w 0x12f4080833717a6 0x1c06980db0f0a 0xb2c43d871710f6 0x33404d8826819b) (w 0xf04018c03110da 0xa4c5b1837c819b 0xbfc36188f50076 0x1d343a582ef05e6))) (q (q (w 0x219c4208907076e 0x12f419380f90bde 0x87413640d5808a 0x124440284270d42) (w 0x263418d88ff0052 0x5c17782d9189a 0x24c01d823903aa 0x219c420860d008a)) (q (w 0x206403880f90bde 0x167c066882f01aa 0xb740ed80c4802f 0x26bc4b7873c8053) (w 0x3343cb8589093e 0x55200bc60d002e 0x21ac06a8c4d084a 0x20bc07c886310ce)))))) (q (q (q (q (q (w 0x336003860d1452 0x1e5c435849f0065 0x33451480f910c6 0xc430680170c8e) (w 0xf044304017800e 0x5c4308a9f0062 0x148200bc0310c1a 0x2c72066c14d10ae)) (q (w 0x1c21f8471008a 0x34c05580ed0006 0xe01880170ac6 0x18345e7841305c9) (w 0x1c0668471087e 0x2ac42b81768157 0xc01880cd0c1a 0x5c2b1886a8007))) (q (q (w 0x132018c0030062 0x1c743cb86ff1a22 0x109401985a5093e 0x2184018857b0aba) (w 0x5c00180f910c6 0x4440524003800e 0xc60038886802f 0x1cba055c0db0f09)) (q (w 0x13402280f301ba 0x25406240d5800e 0x1c401480a4812b 0x33c06481e08053) (w 0x2960038477087e 0xa00fc60d003d 0x1c44288870b4e 0x4e453086668193)))) (q (q (q (w 0x284c24a809e81f7 0x343d180ff8602 0x3fc3d041038006 0x122446880e101ca) (w 0x39600184770206 0x3fe1a98047104d 0x6840748233002d 0x39407f8489104a)) (q (w 0x1e1200bc0030c1a 0x14c00b87830912 0x23c59240178006 0x20f2072c007087e) (w 0x3d406d883b0f6a 0x2e00180170016 0x2fa00bc0471025 0x19040c380d304ee))) (q (q (w 0x2bc00140bf8512 0x15a4123808281b7 0x23741db84a10936 0x284c035c9cd00d6) (w 0xf8406d87a30602 0x3242f7800b0202 0xc9c44c82cb06f6 0x19dc2bc81c48107)) (q (w 0x2d7c210811f0b82 0x144c22980d1018e 0x1c001846f087e 0x3d43b580e481eb) (w 0xcdc08082cb023a 0x15c67e800308de 0x20f400186410512 0xc244800b0106))))) (q (q (q (q (w 0x290c015851e80af 0x202015c0e90196 0xbbc039835913b6 0x374036804319fa) (w 0x20f419680cb0056 0xc30680bf01d2 0x10e02b88270016 0x2c14259860f1121)) (q (w 0x114c5e780c5161e 0x1b1c46a843f08de 0x1254250849b0ad2 0xc0401a89cd06b2) (w 0x21642f78003065a 0xda4252802280db 0x27402780d10fbe 0x10fc237808f02c6))) (q (q (w 0x1b441e8641014e 0x209c03880430f46 0x1c02b80c90006 0x1aa011c0030912) (w 0x17bc180803507c2 0x21b201ac3370202 0x8e00180230b4e 0x10e01180db10d5)) (q (w 0x1e8401a80471049 0x225442a80c90086 0xc4508a391076 0x2e005802310d6) (w 0x8e067891f013d 0x14a021c0ab1079 0x15e41387850206 0x15c029801f0f09)))) (q (q (q (w 0x8e070802280af 0xc02b801500a5 0x1d141d887c6802b 0x1063878c7f0082) (w 0x1df419385ef0aba 0x2c00a877b0ede 0x560038057004e 0xc6c08a865d194d)) (q (w 0x2a5c0e582d905ba 0x1dec3be857b06aa 0x14c00a8071003e 0x1c0058057004e) (w 0x14f4025863e802b 0x1e8a00fc0a301f6 0x22641bd8015006a 0x2bc0038887104e))) (q (q (w 0x1407640358006 0xbbc18087a30056 0x1834074832d139a 0x15742f783530b3e) (w 0xd4003800b110e 0x21fc18080b2800b 0xae003800b0f36 0x241c01ac52515a5)) (q (w 0x15744e68abb157e 0x1394289838b0056 0xc05780e50966 0xcb42f7811d0016) (w 0x11d44be8015004e 0x11a002c0050006 0x21b4002c00506a6 0x9c0208864802b))))))))) (q (q (q (q (q (q (w 0x2c2f7855d002a 0x1c193800510c6 0x145a00ac0051032 0x27344a682f305fe) (w 0x2a5c0e582d90636 0x3e42bd84f906aa 0x218c00585ef0aba 0x1c4165800510ce)) (q (w 0x1dc2002c007002a 0x7944be85e90046 0xc26a80431472 0x28e44194015800a) (w 0x3032011c007110e 0x144c259838b006a 0x12540058003029a 0x20f401380f70066))) (q (q (w 0x2c00180050046 0x144c1c585508057 0xc0118033092a 0x1ffa019c0050016) (w 0x17741c5874502a6 0x40428988d71162 0x1e8c45584b3066e 0x2bc047894f164a)) (q (w 0x17bc001843f08de 0x2c413811d0aba 0x209c01980f7000e 0x8c00a802b1472) (w 0x5a005c003000a 0x2c002809b0596 0x142d7886c8017 0x2ea001c00b0006)))) (q (q (q (w 0x38c397400581d6 0x12c2005c007016e 0x4054809f077e 0x145426a80158e6e) (w 0xc4368785114a 0x242768cd4802f 0x404f87c1010e 0x7c36e84c9019e)) (q (w 0x5c43d800d08ee 0xd4c452878510da 0xd62004c0030a2a 0x4a006c2f3063a) (w 0x2b8200bc063084e 0x5c6aa86750e26 0x4044538bd905fe 0x21b44138899001a))) (q (q (w 0x24200bc0090062 0x48c00c80fd039e 0x19ec0808325141a 0x5c36386cb1172) (w 0x53c004882706f6 0x37c078869e802f 0xa4c14e80e71616 0x174403282ef05fe)) (q (w 0x404192801307c2 0x10fc06c8045084a 0x145427e80170aba 0x21b4413889906f6) (w 0xc0048031114a 0xc045a24017800e 0x5c011c7a3003f 0x39200bc8270012))))) (q (q (q (q (w 0x1324004811d08de 0x2294436801710f6 0x21c3ab40098006 0xd1c00d40178a3e) (w 0x31400b401b80e2 0x37c0b4807a802f 0xb7416c80490112 0xdc049801703b6)) (q (w 0x229400bc01b00e2 0xd4c28a84fd0012 0xc5a004c0070006 0x21c01b854900ee) (w 0x33c0058b1d00f2 0x2a421f87370002 0x1c3c2886d114a 0x22441a984d50006))) (q (q (w 0x29443d40018012 0x2444887850002 0x98c398400190da 0x1b3c37d825f001a) (w 0x12dc25d867f0d02 0x2e080802d13f2 0x17c11f80b50121 0x1abc348868d00c2)) (q (w 0x3554570823b0d82 0xd640068bd905fe 0x209c00583250202 0x2bd200dc37b1132) (w 0x25c1b583a90162 0x14ac4e281fd0122 0x72c3b1805d04a6 0xb4c09181e30032)))) (q (q (q (w 0x1b1c36588b90cf6 0x2c3b0828b0036 0x22641bd8101064a 0x161c29d859f104e) (w 0x83443d8045029e 0x2444888a510da 0x209c01180030002 0x21b4106887b0002)) (q (w 0xc0048891114a 0x74c43b86fa8017 0x2f6453182610bfa 0x10f2006c325001a) (w 0x1f2c59a841f0a0e 0x230438f88f5192e 0x3436486cd0d9e 0x1574212801300be))) (q (q (w 0x22641bd80af10f6 0x21b40048827110e 0x1c00588a10002 0x21ec26480ee801b) (w 0x4005800d0046 0x224441388a510da 0x38a000c0030012 0x2e376806f02d2)) (q (w 0x9428f804902d1 0x28dc006c0710022 0x22406f800b008e 0x22440ee82dd05b2) (w 0x240008071114a 0x1eec000c00306a6 0x191a004c0030f0e 0x179c05c8bcf09da)))))) (q (q (q (q (q (w 0x2b423f813b0186 0x1e1c00083530256 0x260048003000e 0x1e1c00480e11159) (w 0x14a004c0030002 0x240f48027002a 0x84029400b8002 0x4004800b000e)) (q (w 0x1140f787648023 0x1b143c187790022 0x2c3bd80010012 0x2400086df000e) (w 0x427588fa8013 0x1354469400b8006 0x46001800106a6 0x1e9418081010c41))) (q (q (w 0xc444855d015e 0x4443e886f000e 0x24414800b1146 0x1c010400b8006) (w 0x11400f87a08023 0x4e435811d0022 0x138437d868113e9 0x31c02781290966)) (q (w 0x4c212811d0022 0x4004800b0d8a 0xbbc149803a802b 0xc941f085d100ca) (w 0x79c2ae80450202 0x9c1a9886310ca 0x2400586c50026 0x4e00380150002)))) (q (q (q (w 0x1e4402280111031 0x4c40e882503de 0x2c3628009023a 0x1f8a009c0070002) (w 0xc0430b85df0526 0x11c40178799019a 0x47427e843f1452 0x218400380270dbe)) (q (w 0x2400986df1036 0x252004c0010016 0xa401b807d001a 0xc00480710256) (w 0x9c27e8353002e 0x600380090002 0x56a004c0031149 0x34c02685d701be))) (q (q (w 0x21403c400b81e6 0x1445f88b11001e 0xfc060805900aa 0xa2405d83df00ce) (w 0x20f40ff84fd01b2 0x1c21f80090002 0x19c0eb805a801f 0x1144062845b08ba)) (q (w 0x5b45af894515da 0x175c03c8037086e 0xf42c783430142 0x2c0c9800f00fe) (w 0x10fc0ff84fd01b2 0x26431b8043023a 0x1c000883d0012 0x3e26a88a110da))))) (q (q (q (q (w 0xe6c04583c318b9 0xe424a836d011a 0x6a406f80dd1722 0x134022806900ee) (w 0x221c00480f301a6 0x4e0038001107a 0x182438f829101ad 0x127c4f686f10dea)) (q (w 0x1e8c2ae801593c2 0x226421280130033 0x62009c007110e 0x474009848301aa) (w 0x22644438043107a 0x426a800f084a 0xc1c06b400f800e 0x132407240139182))) (q (q (w 0x21ec08e886d08de 0x24000800f0086 0xfec06f800c801f 0x40ee82d905ba) (w 0x12006c071006e 0x13f400b8005817a 0x1c004800f001a 0x2405480108013)) (q (w 0x441f882f008a 0x302c0d7400d8006 0x3145a580750f66 0x12cc30b8b070bbe) (w 0x28a423880cd077e 0x109401384fd087e 0x2441f86c51076 0x1c00180011062)))) (q (q (q (w 0x343c9849f105e 0x1b1441d88330aba 0x44188009107e 0x13f400b80070006) (w 0x4004883f004e 0x20fc36f80070006 0x600180090002 0x3600085630011)) (q (w 0x1bbc00989471a0d 0x3e24f89e10de2 0x2274414800d1146 0x9c449888909f2) (w 0x4095804d0f4a 0x3600380030012 0x4ac00680eb00f5 0xc43e80030002))) (q (q (w 0x3cc03b800a801b 0x2e00480010c66 0x2400681990039 0x218a001c0030002) (w 0x3400480010332 0x3c3cb4007800e 0x66427c881910ce 0x3e00580090002)) (q (w 0x3c2e980150f39 0x2401384250aba 0x2184003800d0016 0x24000800d0332) (w 0x1400040038006 0x4517800d0006 0x12 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h15 h16 h20 h28 h36 h43 h44 h52 h58 h59 h60 h62 h64 h79 h92 h106 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722759 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4037,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1040 u92 92),Z1983,(R u62 Z3178 62)⟩,⟨⟨Z287,Z4142,Z287,Z287⟩,Z1222,Z2268,Z3439⟩,⟨(R u15 Z518 15),(R u62 Z1516 62),Z2560,Z3778⟩,⟨Z816,(R u37 (R u1 Z1678 1) 37),Z2815,Z3935⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4059,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),(R u36 Z2023 36),Z3253⟩,⟨⟨(R Z375 u16 16),(R Z4162 u60 60),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u121 Z1268 121),(R u62 Z2349 62),Z3522⟩,⟨(R (R Z587 u16 16) u44 44),Z1557,Z2626,Z3830⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1775 36),Z2863,Z3957⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4083 u43 43),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1133 21),(R u121 (R u106 Z2096 106) 121),Z3310⟩,⟨(R u65 Z446 65),(R (R Z1336 u92 92) u122 122),(R u15 Z2402 15),Z3578⟩,⟨(R u15 Z621 15),Z1586,Z2686,Z3880⟩,⟨Z928,(R u101 Z1890 101),Z2909,Z3999⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4124 u43 43),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1191,Z2211,Z3334⟩,⟨(R u106 Z495 106),(R Z1393 u123 123),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3665⟩,⟨Z718,Z1635,Z2766,(R Z3915 u60 60)⟩,⟨Z980,(R u101 Z1934 101),Z3095,(R Z4018 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4043,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u101 Z1988 101),(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z293,Z4147,Z293,Z293⟩,Z1226,(R u101 Z2310 101),Z3458⟩,⟨Z541,Z1527,Z2573,Z3784⟩,⟨Z820,(R u101 (R u65 Z1704 65) 101),Z2838,Z3941⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4064,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),(R u36 Z2030 36),(R Z3260 u123 123)⟩,⟨Z402,(R u121 Z1280 121),(R u106 Z2362 106),Z3546⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u15 Z1561 15),(R Z2641 u123 123),Z3835⟩,⟨Z883,Z1811,(R Z2883 u64 64),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4087,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),(R u121 Z2109 121),(R Z3316 u126 126)⟩,⟨Z462,(R (R Z1340 u92 92) u122 122),Z2414,Z3615⟩,⟨Z651,(R Z1600 u79 79),(R Z2696 u100 100),Z3884⟩,⟨Z934,(R u101 Z1896 101),(R u57 Z2924 57),Z4003⟩⟩,⟨⟨⟨Z175,(R Z4128 u43 43),Z175,Z175⟩,(R Z1203 u20 20),(R Z2220 u123 123),Z3375⟩,⟨Z499,(R u85 Z1488 85),Z2472,Z3684⟩,⟨(R u15 Z736 15),Z1646,(R u62 Z2771 62),Z3921⟩,⟨Z985,(R u101 Z1938 101),(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R Z4024 u20 20) u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u101 Z1998 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u15 Z308 15),(R Z4151 u60 60),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1232,(R u101 Z2322 101),Z3488⟩,⟨Z548,Z1538,(R Z2591 u122 122),Z3791⟩,⟨(R Z824 u79 79),(R Z1737 u42 42),Z2849,Z3945⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1110 85),Z2047,Z3296⟩,⟨Z406,(R Z1309 u28 28),(R Z2379 u126 126),Z3566⟩,⟨(R Z612 u92 92),(R u15 Z1569 15),(R Z2646 u123 123),Z3868⟩,⟨(R Z906 u20 20),(R u36 Z1819 36),Z2889,Z3986⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4092,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),(R (R u106 Z2164 106) u122 122),Z3321⟩,⟨Z476,(R (R Z1365 u28 28) u59 59),(R Z2430 u79 79),Z3619⟩,⟨Z678,(R Z1605 u79 79),(R u37 (R u21 Z2720 21) 37),Z3899⟩,⟨(R Z957 u20 20),Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4008⟩⟩,⟨⟨⟨Z184,Z4133,Z184,Z184⟩,Z1214,(R u106 Z2252 106),Z3401⟩,⟨(R u106 Z503 106),Z1501,Z2482,Z3759⟩,⟨(R u15 Z744 15),(R Z1655 u92 92),Z2795,Z3925⟩,⟨Z1022,Z1958,(R u62 (R u57 Z3111 57) 62),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4055 u43 43),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1077 21),(R u36 Z2016 36),Z3245⟩,⟨⟨Z359,(R Z4156 u60 60),Z359,Z359⟩,(R u57 Z1245 57),Z2333,Z3501⟩,⟨(R Z560 u79 79),(R Z1551 u126 126),(R (R Z2616 u52 52) u59 59),Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1758 106),Z2855,Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,Z2057,Z3300⟩,⟨(R u65 Z434 65),(R Z1313 u58 58),Z2390,Z3572⟩,⟨(R Z616 u92 92),(R u15 Z1573 15),Z2678,Z3876⟩,⟨Z923,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2900,Z3991⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4097 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R (R u106 Z2169 106) u122 122),Z3326⟩,⟨Z488,(R (R Z1389 u92 92) u123 123),(R (R Z2456 u44 44) u64 64),Z3653⟩,⟨(R Z697 u16 16),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3903⟩,⟨Z969,(R u37 Z1915 37),(R u121 Z2942 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4137,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1218,Z2259,Z3433⟩,⟨Z512,Z1511,(R u57 Z2490 57),Z3763⟩,⟨(R (R u15 Z748 15) u16 16),Z1659,Z2806,Z3931⟩,⟨(R Z1036 u92 92),(R u37 Z1969 37),(R u121 Z3143 121),(R Z4033 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4040 u43 43),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1041 u92 92),(R u101 Z1985 101),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z288,Z4143,Z288,Z288⟩,Z1223,(R Z2274 u100 100),Z3445⟩,⟨Z520,(R u62 Z1518 62),(R (R Z2562 u52 52) u58 58),Z3780⟩,⟨Z817,(R u101 (R u65 Z1692 65) 101),Z2823,Z3936⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4060,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1086 21),Z2025,Z3257⟩,⟨⟨(R Z378 u16 16),Z4164,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u121 Z1271 121),(R Z2351 u42 42),Z3524⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1558,Z2630,Z3831⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,Z2875,(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4084 u43 43),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),(R u121 (R u106 Z2100 106) 121),(R Z3311 u126 126)⟩,⟨(R u65 Z447 65),(R (R Z1337 u92 92) u122 122),Z2409,Z3579⟩,⟨(R u15 Z622 15),Z1588,Z2688,Z3881⟩,⟨Z929,(R u101 Z1891 101),Z2910,Z4000⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4125 u43 43),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1196,Z2214,Z3337⟩,⟨Z496,(R u21 Z1461 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3668⟩,⟨Z721,Z1640,(R u62 Z2767 62),Z3917⟩,⟨Z981,(R u101 Z1935 101),(R (R Z3099 u122 122) u123 123),(R Z4019 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u101 Z1995 101),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4148,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1227,(R u101 Z2311 101),Z3460⟩,⟨Z542,Z1529,Z2583,Z3786⟩,⟨Z821,Z1712,Z2839,Z3942⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4065,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),Z2031,(R Z3262 u123 123)⟩,⟨Z403,Z1282,(R u106 Z2366 106),Z3551⟩,⟨Z592,Z1562,(R Z2642 u123 123),Z3854⟩,⟨Z901,(R Z1813 u100 100),(R (R Z2884 u52 52) u64 64),Z3983⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4088,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R u106 Z2148 106),Z3317⟩,⟨Z465,Z1341,Z2416,Z3616⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1602 u79 79),Z2700,Z3885⟩,⟨Z936,(R u101 Z1898 101),(R u57 Z2925 57),Z4004⟩⟩,⟨⟨⟨Z178,(R Z4129 u43 43),Z178,Z178⟩,(R Z1204 u20 20),(R Z2221 u123 123),Z3378⟩,⟨(R u106 Z500 106),(R u85 Z1490 85),Z2475,Z3742⟩,⟨(R u15 Z737 15),Z1648,Z2776,(R Z3922 u20 20)⟩,⟨Z988,(R u101 Z1939 101),(R (R Z3104 u92 92) u122 122),(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4050,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R u101 Z1999 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z332,Z4153,Z332,Z332⟩,Z1235,Z2325,Z3491⟩,⟨Z554,Z1540,(R Z2593 u122 122),Z3792⟩,⟨(R Z825 u79 79),(R u106 Z1755 106),Z2850,Z3946⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),Z2051,Z3297⟩,⟨(R u1 Z408 1),(R (R Z1310 u28 28) u58 58),Z2382,Z3568⟩,⟨Z613,(R u15 Z1570 15),Z2674,Z3873⟩,⟨Z920,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2890,Z3987⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4093,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),(R (R u106 Z2166 106) u122 122),Z3322⟩,⟨(R Z481 u42 42),(R (R Z1366 u28 28) u59 59),(R Z2432 u79 79),Z3620⟩,⟨Z681,Z1606,(R u101 (R u85 Z2736 85) 101),(R Z3900 u20 20)⟩,⟨(R Z959 u20 20),(R u37 Z1907 37),(R u121 Z2939 121),Z4009⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4134,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1215,(R u106 Z2253 106),Z3412⟩,⟨(R u106 Z504 106),(R u62 Z1504 62),Z2484,Z3760⟩,⟨(R (R u15 Z745 15) u16 16),Z1656,Z2798,Z3926⟩,⟨Z1027,(R u37 Z1959 37),(R u62 (R u57 Z3112 57) 62),(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1078 21),(R u36 Z2017 36),Z3246⟩,⟨⟨Z363,(R Z4157 u60 60),Z363,Z363⟩,(R u57 Z1248 57),(R u62 Z2339 62),Z3517⟩,⟨(R Z564 u79 79),Z1553,(R (R Z2618 u52 52) u59 59),Z3826⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1761 u100 100),Z2856,Z3953⟩⟩,⟨⟨⟨Z87,Z4075,Z87,Z87⟩,(R u21 Z1130 21),(R Z2058 u100 100),Z3307⟩,⟨(R u65 Z440 65),(R (R Z1314 u28 28) u58 58),(R u15 Z2391 15),Z3574⟩,⟨(R Z617 u92 92),Z1580,Z2680,Z3877⟩,⟨Z924,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2902,Z3992⟩⟩,⟨⟨⟨Z139,(R Z4098 u60 60),Z139,Z139⟩,(R u85 Z1171 85),Z2201,Z3327⟩,⟨(R u106 Z489 106),(R (R Z1390 u92 92) u123 123),(R (R Z2457 u16 16) u44 44),Z3654⟩,⟨Z708,(R (R Z1630 u16 16) u64 64),Z2753,Z3905⟩,⟨Z970,Z1931,(R u121 Z2943 121),Z4015⟩⟩,⟨⟨⟨Z284,(R Z4138 u60 60),Z284,Z284⟩,Z1219,(R u106 Z2261 106),Z3434⟩,⟨(R u15 Z513 15),Z1512,(R u121 Z2516 121),Z3764⟩,⟨(R (R u15 Z749 15) u16 16),(R u37 (R u1 Z1666 1) 37),Z2811,Z3932⟩,⟨(R Z1037 u92 92),(R u37 Z1970 37),(R u121 Z3144 121),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z289,Z4144,Z289,Z289⟩,Z1224,(R u37 Z2278 37),Z3446⟩,⟨(R u15 Z524 15),(R u62 Z1519 62),(R (R Z2563 u52 52) u58 58),Z3782⟩,⟨Z818,(R u101 (R u65 Z1698 65) 101),Z2824,(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z61,Z4061,Z61,Z61⟩,(R u85 Z1103 85),(R u36 Z2028 36),(R Z3258 u123 123)⟩,⟨⟨Z400,(R Z4166 u60 60),Z400,Z400⟩,(R u121 Z1274 121),(R u106 Z2356 106),Z3525⟩,⟨(R (R Z589 u28 28) u44 44),(R u15 Z1559 15),Z2636,Z3832⟩,⟨(R u85 (R u65 Z873 65) 85),Z1809,(R (R Z2880 u52 52) u64 64),Z3960⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4085,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1141 21),(R u121 Z2102 121),(R Z3312 u126 126)⟩,⟨Z455,(R (R Z1338 u92 92) u122 122),Z2411,Z3613⟩,⟨(R Z643 u5 5),Z1592,Z2691,Z3882⟩,⟨Z930,(R u101 Z1894 101),Z2911,Z4001⟩⟩,⟨⟨⟨Z172,(R Z4126 u43 43),Z172,Z172⟩,Z1197,(R Z2217 u123 123),Z3339⟩,⟨Z497,(R u85 Z1475 85),Z2464,Z3670⟩,⟨Z722,Z1641,(R u62 Z2768 62),Z3918⟩,⟨Z982,(R u101 Z1936 101),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),(R u101 Z1996 101),Z3211⟩,⟨⟨(R Z298 u69 69),Z4149,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1228,(R u101 Z2313 101),Z3465⟩,⟨Z546,Z1532,(R Z2588 u122 122),Z3787⟩,⟨Z822,(R u36 Z1724 36),Z2840,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4066,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),Z2045,(R Z3263 u123 123)⟩,⟨Z404,Z1288,(R u106 Z2368 106),Z3563⟩,⟨Z598,(R u15 Z1563 15),(R Z2644 u123 123),Z3861⟩,⟨Z903,(R Z1814 u100 100),(R (R Z2885 u52 52) u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4089,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),(R u106 Z2152 106),Z3318⟩,⟨Z471,(R (R Z1363 u28 28) u59 59),Z2420,Z3617⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1603 u79 79),(R u37 (R u21 Z2710 21) 37),Z3886⟩,⟨Z954,(R u101 Z1901 101),(R u57 Z2927 57),Z4006⟩⟩,⟨⟨⟨Z179,(R (R Z4130 u43 43) u60 60),Z179,Z179⟩,(R Z1205 u20 20),(R Z2222 u123 123),Z3395⟩,⟨(R u106 Z501 106),(R u85 Z1493 85),Z2477,Z3756⟩,⟨(R u15 Z740 15),(R Z1653 u92 92),Z2791,Z3923⟩,⟨Z1018,(R u101 Z1941 101),Z3105,(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4051,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4154,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 Z1239 57),Z2329,Z3495⟩,⟨Z558,Z1543,Z2594,Z3810⟩,⟨(R Z827 u79 79),(R u106 Z1756 106),Z2851,Z3948⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),Z2052,Z3298⟩,⟨(R u1 Z411 1),(R (R Z1311 u28 28) u58 58),Z2385,Z3569⟩,⟨(R Z614 u92 92),Z1571,Z2675,Z3874⟩,⟨Z921,(R (R u36 Z1841 36) u52 52),Z2891,Z3988⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4095,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R (R u106 Z2167 106) u122 122),Z3323⟩,⟨(R Z484 u42 42),Z1381,Z2435,Z3632⟩,⟨Z688,Z1608,(R u101 (R u85 Z2742 85) 101),Z3901⟩,⟨Z967,(R u37 Z1908 37),(R u121 Z2940 121),Z4010⟩⟩,⟨⟨⟨Z247,Z4135,Z247,Z247⟩,Z1216,Z2255,Z3417⟩,⟨(R u106 Z505 106),(R u62 Z1507 62),Z2486,Z3761⟩,⟨(R (R u15 Z746 15) u16 16),(R Z1657 u92 92),(R Z2803 u126 126),Z3927⟩,⟨Z1028,(R u37 Z1960 37),(R u57 Z3117 57),(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4057,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1080 21),Z2019,Z3247⟩,⟨⟨Z365,Z4160,Z365,Z365⟩,(R u57 Z1251 57),(R u62 Z2343 62),Z3519⟩,⟨Z565,Z1554,(R (R Z2619 u52 52) u59 59),Z3827⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,Z2858,Z3954⟩⟩,⟨⟨⟨Z88,(R Z4076 u60 60),Z88,Z88⟩,(R u21 Z1131 21),(R Z2060 u100 100),Z3308⟩,⟨(R u65 Z441 65),Z1319,(R u15 Z2392 15),Z3575⟩,⟨Z618,Z1583,Z2682,Z3878⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),Z2907,(R Z3997 u43 43)⟩⟩,⟨⟨⟨Z141,Z4101,Z141,Z141⟩,Z1182,Z2203,Z3328⟩,⟨Z491,(R (R Z1391 u92 92) u123 123),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3656⟩,⟨Z713,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u62 Z2764 62),(R Z3908 u43 43)⟩,⟨Z971,(R u101 Z1932 101),(R u121 Z2944 121),Z4016⟩⟩,⟨⟨⟨Z285,Z4140,Z285,Z285⟩,Z1220,(R u106 Z2262 106),Z3436⟩,⟨Z515,(R u62 Z1513 62),Z2537,Z3775⟩,⟨Z814,(R u37 (R u1 Z1672 1) 37),Z2812,Z3933⟩,⟨Z1038,(R u37 Z1972 37),(R u121 Z3150 121),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u101 Z1987 101),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨Z290,(R Z4145 u60 60),Z290,Z290⟩,Z1225,(R u101 Z2304 101),Z3456⟩,⟨(R u15 Z529 15),(R u62 Z1520 62),(R (R Z2565 u52 52) u58 58),Z3783⟩,⟨Z819,(R u101 (R u65 Z1703 65) 101),Z2837,Z3939⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4062 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1104 85),(R u36 Z2029 36),(R Z3259 u123 123)⟩,⟨Z401,(R u121 Z1277 121),Z2359,Z3545⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1560,Z2639,Z3833⟩,⟨(R u85 (R u65 Z875 65) 85),Z1810,(R (R Z2881 u52 52) u64 64),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4086,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),(R u121 Z2106 121),(R Z3314 u126 126)⟩,⟨Z459,(R Z1339 u122 122),Z2413,Z3614⟩,⟨Z650,Z1597,(R Z2694 u100 100),Z3883⟩,⟨Z932,(R u101 Z1895 101),(R u57 Z2923 57),Z4002⟩⟩,⟨⟨⟨Z173,(R Z4127 u43 43),Z173,Z173⟩,Z1202,(R Z2219 u123 123),Z3341⟩,⟨(R u106 Z498 106),(R u85 Z1482 85),Z2471,Z3677⟩,⟨Z723,Z1642,(R u62 Z2770 62),Z3920⟩,⟨Z983,(R u101 Z1937 101),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4021 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4047 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u101 Z1997 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z300,Z4150,Z300,Z300⟩,Z1230,(R u101 Z2317 101),Z3467⟩,⟨Z547,Z1537,(R Z2589 u122 122),Z3789⟩,⟨Z823,(R u36 Z1728 36),Z2841,Z3944⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4069 u43 43),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1109 85),Z2046,Z3295⟩,⟨Z405,Z1305,(R u106 Z2373 106),Z3564⟩,⟨Z600,Z1566,(R Z2645 u123 123),Z3866⟩,⟨(R Z904 u20 20),(R Z1815 u100 100),Z2887,Z3985⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4090,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1159 85),(R u106 Z2158 106),Z3319⟩,⟨Z473,(R (R Z1364 u28 28) u59 59),Z2425,Z3618⟩,⟨Z671,(R Z1604 u79 79),(R u37 (R u21 Z2716 21) 37),Z3895⟩,⟨Z956,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4007⟩⟩,⟨⟨⟨Z181,(R Z4132 u43 43),Z181,Z181⟩,Z1213,(R u106 Z2250 106),Z3399⟩,⟨Z502,Z1500,Z2480,Z3758⟩,⟨(R u15 Z743 15),(R Z1654 u92 92),Z2792,Z3924⟩,⟨Z1019,Z1957,(R u62 (R u57 Z3106 57) 62),(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4052,Z35,Z35⟩,Z1076,Z2011,Z3240⟩,⟨⟨Z353,Z4155,Z353,Z353⟩,(R u57 Z1242 57),(R u62 Z2332 62),Z3500⟩,⟨(R Z559 u79 79),(R Z1550 u126 126),(R (R Z2615 u52 52) u59 59),Z3816⟩,⟨Z830,Z1757,Z2852,(R Z3951 u43 43)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4073,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,Z2053,Z3299⟩,⟨Z429,(R (R Z1312 u28 28) u58 58),(R u15 Z2386 15),Z3570⟩,⟨(R Z615 u92 92),(R u15 Z1572 15),Z2677,Z3875⟩,⟨Z922,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2894,Z3990⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4096,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),(R (R u106 Z2168 106) u122 122),Z3325⟩,⟨Z486,Z1384,Z2437,Z3635⟩,⟨(R Z694 u16 16),(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3902⟩,⟨Z968,(R u37 Z1913 37),(R u121 Z2941 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4136,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1217,Z2256,Z3432⟩,⟨Z506,(R u62 Z1510 62),Z2487,Z3762⟩,⟨(R (R u15 Z747 15) u16 16),(R Z1658 u92 92),(R Z2804 u126 126),(R Z3930 u43 43)⟩,⟨Z1031,(R u37 Z1962 37),(R u57 Z3118 57),(R (R Z4031 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4058,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1083 21),(R u36 Z2022 36),Z3252⟩,⟨⟨Z372,Z4161,Z372,Z372⟩,(R u121 Z1265 121),(R u62 Z2345 62),Z3521⟩,⟨(R (R Z586 u16 16) u28 28),(R u15 Z1556 15),Z2623,Z3829⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1771 36),Z2859,Z3955⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4078,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1132 21),(R u121 (R u106 Z2093 106) 121),Z3309⟩,⟨(R u65 Z443 65),Z1322,(R u15 Z2398 15),Z3577⟩,⟨(R u15 Z619 15),Z1584,Z2684,Z3879⟩,⟨Z927,(R u101 Z1889 101),Z2908,(R Z3998 u43 43)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4102,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1190,Z2205,Z3331⟩,⟨(R u106 Z492 106),(R (R Z1392 u92 92) u123 123),(R (R Z2459 u16 16) u64 64),Z3661⟩,⟨Z717,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2765,Z3914⟩,⟨Z972,(R u101 Z1933 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z286,Z4141,Z286,Z286⟩,Z1221,(R u106 Z2265 106),Z3437⟩,⟨(R u15 Z517 15),(R u62 Z1515 62),Z2541,Z3776⟩,⟨Z815,(R u37 (R u1 Z1677 1) 37),Z2813,Z3934⟩,⟨(R Z1039 u92 92),(R u37 Z1974 37),(R Z3155 u126 126),Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
