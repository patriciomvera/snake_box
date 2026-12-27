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
private def s2722759 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819226791) (lf 8255152219) (lf 3359031)) (node (lf 792713258540826760) (lf 104465887019158) (lf 1044961022799544484) (lf 3449251)) (node (lf 118757524684948) (lf 1597507) (lf 140203907735727) (lf 12080930868)) (node (lf 56628540203047) (lf 14027448519) (lf 1720444884831944766) (lf 12885778496))) (node (node (lf 9463472261) (lf 132504104607919) (lf 1008927827197264028) (lf 3424585)) (node (lf 29139004497941) (lf 4094124085) (lf 1071984270166769830) (lf 3539327)) (node (lf 778267) (lf 1026932878448541828) (lf 132507192107185) (lf 1925155)) (node (lf 128104984289447) (lf 123709085573265) (lf 141304358904033) (lf 2031683))) (node (node (lf 10134610055) (lf 3959873587) (lf 140202833862863) (lf 3342685)) (node (lf 12147990677) (lf 103915996946589) (lf 909419) (lf 10939990040)) (node (lf 6509797393) (lf 180325276221448) (lf 679987) (lf 15302197348)) (node (lf 1433763) (lf 14564237461) (lf 3391749) (lf 16644833376))) (node (node (lf 92919001391241) (lf 99517816152213) (lf 1153045214564909264) (lf 3424615)) (node (lf 100615582834835) (lf 140200686117039) (lf 1080994218402152652) (lf 10469269532)) (node (lf 55528894341157) (lf 7315497029) (lf 1040507) (lf 105565330604086)) (node (lf 12684992653) (lf 972895731106496662) (lf 3211559) (lf 17046683755)))) (node (node (node (lf 1597573) (lf 16040583343) (lf 1810525) (lf 3506487)) (node (lf 936845489248239752) (lf 1531963) (lf 61029808136231) (lf 3391869)) (node (lf 6107127827) (lf 811075) (lf 140203773255855) (lf 12886237248)) (node (lf 100617059377319) (lf 14966972615) (lf 141304358887647) (lf 139650862661696))) (node (node (lf 11074117765) (lf 106114751766673) (lf 69825498701911) (lf 3195211)) (node (lf 10268876947) (lf 4362575917) (lf 128108608659625) (lf 11275468816)) (node (lf 237585) (lf 6912925767) (lf 141303419314385) (lf 16107462768)) (node (lf 128104447385737) (lf 132506252353681) (lf 141303956250817) (lf 123159664394326))) (node (node (lf 13355901063) (lf 12148170899) (lf 1144037465621479630) (lf 3490145)) (node (lf 30238247673875) (lf 4362592311) (lf 1925347) (lf 105563317338136)) (node (lf 6510092313) (lf 1679555) (lf 2056371) (lf 16107503728)) (node (lf 1417261) (lf 120960373522580) (lf 3547567) (lf 131956697071716))) (node (node (lf 95117487743109) (lf 846776247694688404) (lf 106993846205060452603936802) (lf 3244399)) (node (lf 118209782161559) (lf 1144019321196298414) (lf 69826572574823) (lf 105563585773596)) (node (lf 95119098552453) (lf 15906513101) (lf 17114816731) (lf 123157516910646)) (node (lf 1433647) (lf 16711885015) (lf 3195179) (lf 17047683198)))) (node (node (node (lf 1335443) (lf 62126769446959) (lf 6510321693) (lf 3408193)) (node (lf 14161191059) (lf 16845873339) (lf 1612349146650951718) (lf 3506557)) (node (lf 1286173) (lf 1859779) (lf 1974385) (lf 14362001443)) (node (lf 127005875314855) (lf 16040714383) (lf 1153061709118554334) (lf 15033983072))) (node (node (lf 1105927) (lf 132503030800529) (lf 6376087639) (lf 3359055)) (node (lf 86321931657349) (lf 4094009373) (lf 136905372803301) (lf 123154966773776)) (node (lf 532505) (lf 127008023109831) (lf 9445818464107209818288) (lf 17046986878)) (node (lf 1044928033423917192) (lf 6107619411) (lf 1157564758318907584) (lf 131955757547606))) (node (node (lf 1140924421) (lf 1482805) (lf 1585320401457348688) (lf 3375461)) (node (lf 30238247673863) (lf 69823216705591) (lf 62129722662989) (lf 123155503644696)) (node (lf 319523) (lf 1925327) (lf 137454121795762) (lf 13087703092)) (node (lf 7315234853) (lf 1540282755446358086) (lf 3375385) (lf 15772467302))) (node (node (lf 112711552966797) (lf 1396149973036711974) (lf 59930162274341) (lf 3441009)) (node (lf 963853893275631750) (lf 141300197744829) (lf 69826572574767) (lf 125354795368476)) (node (lf 125905424130181) (lf 15906480269) (lf 208915397443676) (lf 16644489270)) (node (lf 4228243495) (lf 136903762043033) (lf 3178801) (lf 4228243495)))) (node (node (node (lf 2483101701) (lf 106114751783081) (lf 14832853149) (lf 3227973)) (node (lf 12013756563) (lf 9224227824150620029082) (lf 131407143297191) (lf 3408255)) (node (lf 990878240020267148) (lf 11953940561512599404548) (lf 13577312605488510795824) (lf 15301640227)) (node (lf 6715398561535624495238) (lf 7583965261) (lf 1148555359906676926) (lf 15436636262))) (node (node (lf 9597689991) (lf 1466419) (lf 123710025195735) (lf 3473751)) (node (lf 10268876933) (lf 103916399665309) (lf 1117024664621465828) (lf 16644177936)) (node (lf 794689) (lf 5436399685) (lf 1007699) (lf 1376323)) (node (lf 10994736881380318609442) (lf 1728659) (lf 3252619) (lf 126458870415456))) (node (node (lf 92919001325703) (lf 1387141674136125460) (lf 9445746397716005191888) (lf 3506533)) (node (lf 47832446984211) (lf 106115691405495) (lf 7315693613) (lf 15771828248)) (node (lf 1368227) (lf 1679437) (lf 17181909208) (lf 126455917625396)) (node (lf 15906250925) (lf 119311441649815) (lf 3522841) (lf 16107044971))) (node (node (lf 113809185431687) (lf 11437260579116744491030) (lf 1603340847750348836) (lf 3359091)) (node (lf 1677893641) (lf 140750441922748) (lf 110621361574202983892762670) (lf 139648446742556)) (node (lf 6641602578041397330052) (lf 6375989319) (lf 2089087) (lf 117660629778496)) (node (lf 11879702695) (lf 136904298930329) (lf 3424565) (lf 11879702695))))) (node (node (node (node (lf 1106053) (lf 11745419407) (lf 14967087323) (lf 3408183)) (node (lf 936828446616682632) (lf 100617260679318) (lf 1062975421309026468) (lf 3187075)) (node (lf 972861642219094152) (lf 565315) (lf 140203773452495) (lf 12214255651)) (node (lf 56628540137479) (lf 14966989007) (lf 1720444884026638398) (lf 15772155968))) (node (node (lf 10000343173) (lf 106114751766697) (lf 1826911) (lf 3457353)) (node (lf 29138736029701) (lf 4094124061) (lf 1071983720075411622) (lf 83572547584016)) (node (lf 778303) (lf 1630279) (lf 132507192074417) (lf 1335403)) (node (lf 128104447402121) (lf 132506252353741) (lf 141304358904001) (lf 2031811))) (node (node (lf 11208351879) (lf 3691405331) (lf 140202699612375) (lf 3318163)) (node (lf 12147925125) (lf 864795044787617948) (lf 876643) (lf 11275534360)) (node (lf 6510092317) (lf 745551) (lf 1666398938913718322) (lf 15436415078)) (node (lf 1532079) (lf 120960776290500) (lf 3416479) (lf 139653010145376))) (node (node (lf 684626317392527492) (lf 103366241173668) (lf 1153045214430691536) (lf 3457383)) (node (lf 118207768879251) (lf 140200551866551) (lf 1080994218401956012) (lf 10940022812)) (node (lf 55528894275589) (lf 7315628109) (lf 1007707) (lf 12214362166)) (node (lf 15906349229) (lf 999917878962077846) (lf 3227943) (lf 17047576702)))) (node (node (node (lf 1204359) (lf 16040452239) (lf 6510321755) (lf 3522871)) (node (lf 1543675923) (lf 12819341499) (lf 1612349146651181126) (lf 3416479)) (node (lf 10404369013426366930962) (lf 1614019) (lf 8855513644349823500462) (lf 1597475)) (node (lf 96218610196615) (lf 16040714439) (lf 141304358887615) (lf 14362001475))) (node (node (lf 11074183301) (lf 132504104607917) (lf 6510338135) (lf 3244363)) (node (lf 99516339626131) (lf 4362575901) (lf 136905372803303) (lf 105562780467216)) (node (lf 532509) (lf 5839052807) (lf 9445818464107210014928) (lf 2031651)) (node (lf 792726454291169416) (lf 1080987069898670284) (lf 141303956119745) (lf 125358687682646))) (node (node (lf 13356032135) (lf 12550856883) (lf 1144036915530088654) (lf 3514795)) (node (lf 47830433718291) (lf 69823350956087) (lf 2056427) (lf 10201096216)) (node (lf 6510092305) (lf 1794253) (lf 1859795) (lf 2031784)) (node (lf 3288703013) (lf 120960776175764) (lf 3383707) (lf 16644866148))) (node (node (lf 95118293082253) (lf 103366241058964) (lf 15504023779) (lf 3342703)) (node (lf 118209782145171) (lf 1581121) (lf 62129856897103) (lf 13087506460)) (node (lf 125905692598437) (lf 14027432077) (lf 17114816699) (lf 125356540198966)) (node (lf 3288719399) (lf 14564384921) (lf 3244331) (lf 3288719399)))) (node (node (node (lf 1597587) (lf 62126769446957) (lf 6241755165) (lf 3522881)) (node (lf 10403111059) (lf 12819325083) (lf 131407277777095) (lf 3539325)) (node (lf 6241624093) (lf 1613893) (lf 62129856946225) (lf 14362632278)) (node (lf 127004935774343) (lf 1712209) (lf 1153061709118554302) (lf 15301640259))) (node (node (lf 2617434119) (lf 132504104607889) (lf 69825364418639) (lf 3359063)) (node (lf 99516339658901) (lf 95507501207548606221221916) (lf 132506789388457) (lf 125353990062096)) (node (lf 794649) (lf 127008023044231) (lf 9445818464106941382832) (lf 12080971828)) (node (lf 1044931881915957384) (lf 5839151123) (lf 3162371) (lf 16644751446))) (node (node (lf 1677795333) (lf 33538661834789) (lf 141302345490653) (lf 3391845)) (node (lf 47830433718279) (lf 4228309039) (lf 7584194637) (lf 125354526933016)) (node (lf 417827) (lf 1794243) (lf 141303956185305) (lf 117659824472116)) (node (lf 7315365933) (lf 1540282755446358038) (lf 3408153) (lf 131956831289446))) (node (node (lf 774704907479523460) (lf 1396149973036711958) (lf 1603340847750594628) (lf 3457393)) (node (lf 963870385950048390) (lf 141300197744817) (lf 69826438291535) (lf 126454307012636)) (node (lf 125906229502117) (lf 8707854109071898083468) (lf 208915397443644) (lf 139650191573046)) (node (lf 7449468967) (lf 16711950553) (lf 3211569) (lf 7449468967)))) (node (node (node (lf 4630585349) (lf 97318524493969) (lf 15101305037) (lf 3342661)) (node (lf 7748434236364146507923) (lf 1548349) (lf 1071984270166999238) (lf 3441023)) (node (lf 990895282651873428) (lf 15369609413) (lf 1657386792661942320) (lf 15302156388)) (node (lf 8486285992611741450374) (lf 7584096337) (lf 141304358969585) (lf 1597547))) (node (node (lf 10134560903) (lf 3691421747) (lf 140202833862875) (lf 3490135)) (node (lf 12147957909) (lf 106115557138605) (lf 1080992019110461608) (lf 139647641436176)) (node (lf 1946361873) (lf 180325276237892) (lf 1007667) (lf 1597608)) (node (lf 1433773) (lf 14698602707) (lf 3293443) (lf 15033262176))) (node (node (lf 84122371432581) (lf 1387137825643986964) (lf 1013431976714764496) (lf 3539301)) (node (lf 5838659591) (lf 140200686117051) (lf 132507057823949) (lf 131951596797976)) (node (lf 1466531) (lf 6241787981) (lf 16712007896) (lf 131953475846196)) (node (lf 12684992677) (lf 122609976533143) (lf 3244315) (lf 16108052592))) (node (node (lf 113811198713999) (lf 105015642841239) (lf 128108474179749) (lf 3391859)) (node (lf 1261021641035644936) (lf 1153027620231151792) (lf 140203907735783) (lf 1376291)) (node (lf 8412490009117514285188) (lf 5302181903) (lf 69826438225983) (lf 123158187999296)) (node (lf 12819243183) (lf 1117015867454570648) (lf 3473717) (lf 12819243183))))) (node (node (node (node (lf 1204357) (lf 16040452263) (lf 16846135515) (lf 3424567)) (node (lf 936845489248256140) (lf 104465886920854) (lf 1062977070777794724) (lf 3219847)) (node (lf 118757524684936) (lf 581699) (lf 140203773452463) (lf 12215148598)) (node (lf 10846928735012479320070) (lf 16040730831) (lf 14093884496544365527102) (lf 131954281152576))) (node (node (lf 11074084997) (lf 97318390276241) (lf 53332690034775) (lf 3490121)) (node (lf 29139004465157) (lf 35738221977645) (lf 132506789404901) (lf 85771570872336)) (node (lf 10551960982613441822734) (lf 5839118407) (lf 141303419363505) (lf 1925283)) (node (lf 97318121808009) (lf 123709085556881) (lf 141304358772929) (lf 17046683715))) (node (node (lf 13355835527) (lf 12282405043) (lf 140202699579599) (lf 3375457)) (node (lf 6641530511650192507012) (lf 851282596235411612) (lf 1941739) (lf 98966247473176)) (node (lf 4362280977) (lf 12175328519692063703106) (lf 2056419) (lf 1376363)) (node (lf 1532067) (lf 120960776290452) (lf 3449251) (lf 126459138850916))) (node (node (lf 15944059559941) (lf 103366241173652) (lf 1859683) (lf 3506535)) (node (lf 100615582834823) (lf 140200551833775) (lf 1067481769849749676) (lf 11275567132)) (node (lf 10773348923200854310916) (lf 14027432133) (lf 1007675) (lf 13087719478)) (node (lf 15906218125) (lf 999917328870719638) (lf 3309863) (lf 16644964464)))) (node (node (node (lf 1335431) (lf 8781505959783715618958) (lf 6241869853) (lf 3178813)) (node (lf 82814444134824463330082835) (lf 12685107379) (lf 1612349146651181094) (lf 3441021)) (node (lf 119859250954395) (lf 1630403) (lf 9372026984762365821102) (lf 1335363)) (node (lf 127005338443943) (lf 13893165199) (lf 141304358756543) (lf 14362894422))) (node (node (lf 13221666949) (lf 106114751733905) (lf 8523620447) (lf 3293515)) (node (lf 10537312403) (lf 4094074925) (lf 132506789404841) (lf 13087408144)) (node (lf 794653) (lf 56630687948871) (lf 9445818464107210014896) (lf 2031779)) (node (lf 1044931881915957412) (lf 1080978823360118928) (lf 141303419248833) (lf 126458199326806))) (node (node (lf 1122313) (lf 12282388627) (lf 1843297) (lf 3539297)) (node (lf 3691192343) (lf 8523358271) (lf 1941613) (lf 13087473688)) (node (lf 1335331) (lf 1695939) (lf 1859763) (lf 17047027838)) (node (lf 4094042157) (lf 1761367) (lf 3490067) (lf 139653278580836))) (node (node (lf 112710479126669) (lf 1499191) (lf 8634112179769926238370) (lf 3375473)) (node (lf 118209782145159) (lf 35738356260913) (lf 62129856897071) (lf 117658213859356)) (node (lf 99517145063557) (lf 14832738501) (lf 1144052309766652090) (lf 126456051843126)) (node (lf 4228259887) (lf 136904298930391) (lf 3309867) (lf 4228259887)))) (node (node (node (lf 873787397950718084) (lf 62126769446929) (lf 12839366271999406604316) (lf 3547567)) (node (lf 12013723795) (lf 16845889723) (lf 128108608413863) (lf 3359103)) (node (lf 121508719730829) (lf 6778626117) (lf 1657386792662171728) (lf 15033172003)) (node (lf 127005875364007) (lf 6510223439) (lf 1153061709118423230) (lf 15302418532))) (node (node (lf 4764917767) (lf 8855234388183685070992) (lf 6376054863) (lf 3408215)) (node (lf 10537345173) (lf 106115557187765) (lf 136904835899561) (lf 126453501706256)) (node (lf 532497) (lf 963883583311200390) (lf 9445818463007429755056) (lf 12215189558)) (node (lf 1044931881915941000) (lf 1761491) (lf 3187075) (lf 139652339056726))) (node (node (lf 1677860873) (lf 11363464594523139899412) (lf 123710025179345) (lf 3424613)) (node (lf 47832447000599) (lf 69823216672815) (lf 7584194605) (lf 126454038577176)) (node (lf 811043) (lf 1925339) (lf 140754200363224) (lf 123157382692916)) (node (lf 11879686309) (lf 1540278906820018198) (lf 3473689) (lf 16644882534))) (node (node (lf 918828892453707908) (lf 1396146124410372118) (lf 1603340847750594596) (lf 3482023)) (node (lf 1253401) (lf 106115624304816) (lf 69826438291503) (lf 131951865233436)) (node (lf 125905692565637) (lf 1695823) (lf 208915397312572) (lf 12885450816)) (node (lf 7449600047) (lf 15101272217) (lf 3375413) (lf 7449600047)))) (node (node (node (lf 2483200005) (lf 132503030849705) (lf 15101304989) (lf 3375433)) (node (lf 1220629) (lf 35738222026805) (lf 1071984270166999206) (lf 3473791)) (node (lf 990895282651873420) (lf 13758931077) (lf 1657386792527724592) (lf 15435874339)) (node (lf 8486322024707295297670) (lf 7583965201) (lf 141304358969569) (lf 16107044931))) (node (node (lf 11208302727) (lf 3959857203) (lf 123710025162959) (lf 3539287)) (node (lf 99516339626117) (lf 106115557138589) (lf 1117024664621449384) (lf 85772107743256)) (node (lf 4362313753) (lf 180324605132808) (lf 811091) (lf 14362673238)) (node (lf 1417379) (lf 14430134419) (lf 3326211) (lf 15772418144))) (node (node (lf 92918464454789) (lf 11363464594523139899412) (lf 1153045214564942040) (lf 3359079)) (node (lf 5838921751) (lf 106115691372719) (lf 132507057823917) (lf 16644243480)) (node (lf 1859747) (lf 7315529805) (lf 140754200363224) (lf 16644472884)) (node (lf 11611185293) (lf 999917878962176198) (lf 3490079) (lf 2031723))) (node (node (lf 113261375774854) (lf 105015642742935) (lf 1062977070778040516) (lf 3473779)) (node (lf 119307280507017) (lf 140750441922736) (lf 132507192058063) (lf 1376419)) (node (lf 8412526040113556504708) (lf 7449731087) (lf 1720444884832075870) (lf 125357211287616)) (node (lf 11879702671) (lf 6376104027) (lf 3506485) (lf 11879702671))))) (node (node (node (node (lf 1335429) (lf 12819226767) (lf 14832853147) (lf 3473719)) (node (lf 936845489248256136) (lf 855784546461073558) (lf 1892455) (lf 3375485)) (node (lf 118757524668552) (lf 680003) (lf 131407143362735) (lf 12885426211)) (node (lf 10847144907794593103878) (lf 14027448463) (lf 141304358985919) (lf 16644571200))) (node (node (lf 13221568645) (lf 132503030833321) (lf 53332690001999) (lf 3162443)) (node (lf 99516071190675) (lf 4362575925) (lf 136904835916005) (lf 10939924496)) (node (lf 237593) (lf 6912860231) (lf 141303419347121) (lf 16107044899)) (node (lf 128104984289445) (lf 132505178579089) (lf 141303956250849) (lf 17047249022))) (node (node (lf 11208417415) (lf 12550840499) (lf 1008928926708973774) (lf 3408225)) (node (lf 1237015) (lf 1564735) (lf 1958123) (lf 100065759117336)) (node (lf 6509764625) (lf 1695949) (lf 2056403) (lf 1925288)) (node (lf 1053944579064430754) (lf 118761350267028) (lf 3514795) (lf 15772450916))) (node (node (lf 86321394720901) (lf 99517749035156) (lf 6913040483) (lf 3539303)) (node (lf 118207768879239) (lf 1144019871287689390) (lf 1957999) (lf 98966515908636)) (node (lf 99517413531813) (lf 14832771277) (lf 8523833403) (lf 117659958689846)) (node (lf 8707709976289488437388) (lf 15101272279) (lf 3162411) (lf 139654083887216)))) (node (node (node (lf 1597575) (lf 1450033) (lf 6510321741) (lf 3375425)) (node (lf 10134659219) (lf 12685107355) (lf 1612345298024710182) (lf 3473789)) (node (lf 119859250946194) (lf 1728707) (lf 9372022478413690945710) (lf 1597603)) (node (lf 100616656707719) (lf 16040845519) (lf 140204578824383) (lf 15033172035))) (node (node (lf 13221798021) (lf 132504104607913) (lf 69825364451415) (lf 3342667)) (node (lf 12147925139) (lf 4094074909) (lf 136904835915945) (lf 117657408552976)) (node (lf 204817) (lf 56630687883271) (lf 8892402629997261095088) (lf 17046683683)) (node (lf 8560081976655523119240) (lf 1728595) (lf 1157564758855909600) (lf 15772336214))) (node (node (lf 1677795335) (lf 6863008549520194945170) (lf 6510338141) (lf 3228003)) (node (lf 5838675991) (lf 4228341815) (lf 7584194661) (lf 117657945423896)) (node (lf 303139) (lf 1794255) (lf 1728691) (lf 105565196386356)) (node (lf 4094009381) (lf 52232641470487) (lf 3522835) (lf 15435915366))) (node (node (lf 112711552868493) (lf 34638307581975) (lf 1876069) (lf 3408241)) (node (lf 819738705199775878) (lf 1441187619047702576) (lf 69826572574799) (lf 123155772080156)) (node (lf 125906229469349) (lf 15906480325) (lf 7315628093) (lf 131953610063926)) (node (lf 7449485359) (lf 123709622509721) (lf 3326251) (lf 7449485359)))) (node (node (node (lf 1089541) (lf 11215908654132681342992) (lf 15101305051) (lf 3178821)) (node (lf 14161207443) (lf 12550824091) (lf 127008828350631) (lf 3383707)) (node (lf 846763051944411276) (lf 6778560517) (lf 1657386792662171696) (lf 15033720928)) (node (lf 127005875298439) (lf 7583965263) (lf 1153061708313116862) (lf 15435874371))) (node (node (lf 4765048839) (lf 8855301943827497320592) (lf 8523604055) (lf 3424599)) (node (lf 99516071190661) (lf 106115557187741) (lf 136905372803241) (lf 131951059927056)) (node (lf 794641) (lf 1035941177349128326) (lf 1007715) (lf 12886278208)) (node (lf 483375) (lf 1794259) (lf 3227907) (lf 125359358771296))) (node (node (lf 92918464454791) (lf 1387141674136125476) (lf 141302345441489) (lf 3457381)) (node (lf 5838659603) (lf 8523341879) (lf 7315693645) (lf 10201423896)) (node (lf 1351843) (lf 1053962173398220994) (lf 17181909224) (lf 125356405981236)) (node (lf 12685025453) (lf 1540282755446259734) (lf 3490073) (lf 139653412798566))) (node (node (lf 96216999387271) (lf 1396149973036613654) (lf 1603336999258325028) (lf 3539313)) (node (lf 1677910025) (lf 1153027620231151792) (lf 110620845065368920025317422) (lf 16644276252)) (node (lf 125906229436549) (lf 7449747535) (lf 208914457788476) (lf 13087801408)) (node (lf 7449468943) (lf 16711884953) (lf 3391797) (lf 7449468943)))) (node (node (node (lf 78582687194285503361908741) (lf 106114751783057) (lf 14832738461) (lf 3408201)) (node (lf 29138736029715) (lf 4362575931) (lf 1044962122311188646) (lf 3506559)) (node (lf 990895282651824268) (lf 15369543813) (lf 141303419363565) (lf 15436374118)) (node (lf 92919941079177) (lf 132506252353743) (lf 141304358969537) (lf 16107724912))) (node (node (lf 13355786375) (lf 3557187603) (lf 140202833862871) (lf 3178845)) (node (lf 10537312389) (lf 106115557073053) (lf 893035) (lf 10200834072)) (node (lf 6509797401) (lf 180325276237832) (lf 811059) (lf 15033761888)) (node (lf 1532077) (lf 14161584277) (lf 3350935) (lf 131956428636256))) (node (node (lf 92919001325701) (lf 1387141674136010772) (lf 1153045214564942032) (lf 3408231)) (node (lf 47832446984199) (lf 140200686117047) (lf 130307497500845) (lf 139648178307096)) (node (lf 1351717) (lf 6241755205) (lf 2056315) (lf 139650057355316)) (node (lf 15906218149) (lf 999917878962176150) (lf 3178789) (lf 2031851))) (node (node (lf 3288473609) (lf 104465887019174) (lf 1062977070778040484) (lf 3252619)) (node (lf 84122707067016) (lf 140750441906352) (lf 132507192058031) (lf 12080021539)) (node (lf 1368103) (lf 100949364644900102929432590) (lf 1720444884832075838) (lf 126456722931776)) (node (lf 16040468655) (lf 6241869907) (lf 3522869) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa023f5c32907a1 0x5b413547ed848a 0x15842c047ef817a 0x45a3f9c2d70fe3) (w 0x71a3fac1db03ba 0x160216dc2db05c2 0x1a2c32947f78a72 0xf5a3fcc66f0ca7)) (q (w 0xaf413247fb8856 0x1ffe22283dc8ffb 0x1874400c6970c65 0x1802402c3d71007) (w 0x10b43f948078d2e 0x202e34586889013 0x203e2b8880d8c8e 0x16cc2da85df02c9))) (q (q (w 0x153424e41658002 0x177e274857e8b67 0x43a408c5470b21 0x46608c811f051e) (w 0x18242c0853b04e5 0x18ec2e285c70d36 0x15041e948138c6e 0xb40568014902b)) (q (w 0x9ca40bc3c3078a 0x206e06e88198476 0x1a1c40ec6970d29 0x10dc2ba8581103f) (w 0x202c33748218ac2 0x209628a85711047 0x1fea413c0a104b1 0x119c24547fb819e)))) (q (q (q (w 0x172c33c85429053 0x20ae34586108cf3 0x1912416c3f50e7d 0x20c634a882f8d2e) (w 0x1572419c5a508b9 0x1a042fc48358b3a 0x198c33a86388bf3 0x20e640385f4906f)) (q (w 0x1cdc3c384b50ef9 0x20be41786329077 0x17da324c64b0c91 0x15842be482b9056) (w 0x20fe29c857c907b 0x15842bf484187a2 0x211616585809087 0x1a5c34348478ac2))) (q (q (w 0x212e0b381c69093 0x71a426c0bb0dcd 0x8bc17f484f8446 0x95611d825490a3) (w 0x1974429c6970cd9 0x215e05d875e90ab 0x18b242cc7f90a39 0x6e41a285ed0c86)) (q (w 0x21760c7828290b7 0x2bc42fc24904c9 0x218e057801490c3 0xdee1bd837d1081) (w 0x17ba1bec16704d5 0xf122f7c1b90b7e 0x1fdc1e84841876a 0x219e0c7828490cb))))) (q (q (q (q (w 0xd5a426c0b51099 0x992434c419083e 0x7540e3486b848a 0x21b634585f683ab) (w 0x1e8e39687a30029 0x71a437c1910941 0x5640d8487185c6 0x1a5c32e487382ae)) (q (w 0xa0a43bc65110eb 0x17b40dc48798a9e 0x214e42986948bdb 0x21ee11181670369) (w 0x1c1243ec7f707a5 0x21fe0ac815b0506 0x1dcc07280e10029 0x17e434648818f4e))) (q (q (w 0x205e43488168bf3 0x15d2434c6810d19 0x30c43148838bf2 0x2216208857490c7) (w 0x1472443c04d020d 0x207c2b948898cde 0x223640386869117 0x1584165857504e2)) (q (w 0x224616482ee911f 0xbd2449c2cb04e1 0x41a44ac20103f2 0x172434948978162) (w 0x226e21583d09133 0xc3419a83b5102d 0x219240bc04b02b2 0x17142e3869b0c76)))) (q (q (q (w 0x10a413886050c12 0x10241e145c58596 0x1a0431b45c78ae2 0xf44432c69b0c6f) (w 0x14ec2a08845113b 0x156a2e2c4290b8a 0x1a043104845892a 0x182c44c8572913f)) (q (w 0x1a6c34086049133 0x22862c082710c0b 0x42f5867f0b6d 0x229634a88089147) (w 0x1fc27881cd042d 0x133c28e85150ae6 0x16d42f886170632 0x103c20583450c4e))) (q (q (w 0xcfc19d84510036 0x1874322866d0d0e 0x1b2c36b88a50b96 0x16d62b0839b0852) (w 0x11f424081df09c5 0x6442da86c683bf 0xc3419a83750d86 0xfa436783230096)) (q (w 0x17143634375908a 0x5fc19185b58322 0xfa436783750d86 0x16d43614375908a) (w 0xdd436d85a90d92 0xfa4367855702fe 0xdd624a8323108a 0x15d22dac80f08a1)))))) (q (q (q (q (q (w 0x15d22e2c5c30d12 0x4e436445cb901a 0x203644682748c2f 0x77a407c84b04cd) (w 0x19fc315484b863e 0x229629b8474911b 0xdd436f859f0c2d 0xf421bac4950aae)) (q (w 0x91c0e348a78852 0x22ae29f82709153 0x1f2456c23b04e1 0x16fc2de42038406) (w 0x16fe124809a8b7b 0x99405e80ab0029 0xaac36286bd048a 0x1542457c29b054e))) (q (q (w 0x192422848b18496 0x10b4459c69f0c93 0x192c31d48b59012 0x217a45bc6090c77) (w 0x92c0e3485f8156 0x22ee16588ac9173 0x228245ec5610ae9 0x22fe2b0842d05ae)) (q (w 0xcd2460c2d905f1 0xa6c17d48c3861a 0x231e24a8556918b 0x111a464c8b707ad) (w 0x15ac0e348cb8ad2 0x22de45b8274919b 0x233e06a823b07ae 0x1892468c4d50ae5)))) (q (q (q (w 0x144c2b948d38c96 0x17662e485d891ab 0x16de2dc85b70001 0x16e610081f905ed) (w 0x14b4299836909c9 0xd861b0857091af 0x5640ca88b90501 0x236612282629173)) (q (w 0x52305c5c90c15 0x9943f788db8492 0x237e0c681c691bb 0x133c3a485a90e6d) (w 0xb1c2bf48e18e82 0x22d61cd88b491c7 0x6e22ffc5c90bfd 0x5cc46c48a39146))) (q (q (w 0x239e1cd833a91cb 0x11ca2f5c5eb0371 0x18ac1a248e98a6e 0x23ae15a81c68c57) (w 0x23b616082b9038d 0x5b446d48dd91ba 0x203a46dc26b04ca 0x203e26585490522)) (q (w 0x174a339c6750ce5 0x187a477c5f70d16 0x172433b461f8ca6 0x9922e4c6130a3a) (w 0x76c13248f18056 0x188e33a862291e7 0x26412745d58baa 0x93e09f86e88133))))) (q (q (q (q (w 0x8ec47ac8b707a9 0x132c46648f781aa 0x56446e8198919b 0x23760c887368333) (w 0x23e604e84090789 0x5247dc42b0f69 0x153c12483c9004e 0x59c0eb8267036a)) (q (w 0x5247ec86311b6 0x99c2a8816d0772 0x108447e88a910c6 0xd1c1a783510332) (w 0x156c40783e9066a 0x12540c8818d11b6 0x5640258863092e 0x4fc3724199861a))) (q (q (w 0xf542a08274866b 0x218e18f8480901f 0x203a454c54107a9 0x15c2300c6010c66) (w 0x203e26785c30d12 0x15d246dc3e90ab5 0x17dc34482590a76 0x4cc1ba45c38b86)) (q (w 0x1cf4214874c86eb 0xee412685508bef 0x237646e876091fb 0x156a47fc05b0105) (w 0xfc42ad490187ee 0x2041b583aa9207 0x1840434905810e 0x242602f873c920f)))) (q (q (q (w 0x191c485c39b08a1 0x15c2344c6890d16 0xed41ef490d899e 0x244624a8900921f) (w 0xab42b9437586ea 0x20bc228491389aa 0x245602f8106905f 0xb0a475c2bb11d5)) (q (w 0x8c4483491783b6 0x246620885b4920f 0x246e2be88530a2d 0x1334267847f0f6d) (w 0x180434b86870ae6 0x1d543bd80d5054e 0x247636887690f52 0x157241cc83904b1))) (q (q (w 0xdbc23f491f87e6 0xfe42ad49218902 0x11cc18983ca9247 0x2112492c5370812) (w 0x21161ba87c307e6 0x95c29c815f1239 0x1d54153823b11ee 0x180434b85f50ef6)) (q (w 0x1da43d486d101aa 0xc8c0bf89110332 0x1efc2cf8497092a 0x167439f81910b36) (w 0x6661ba88c7108a 0x205c24bc12b0ddd 0x167c3bd87bd07d2 0x21140cc83310b3a))))))) (q (q (q (q (q (q (w 0x19420ccc375118e 0xb342c046018d2e 0xda42964817886e 0x10dc1eb452d8a66) (w 0x14f424548458652 0x87c47548c787aa 0xb6a47bc2fd05f2 0x244617c82ff0452)) (q (w 0xcfa48ec3ed0ab1 0x13a42be4927873a 0x1a5630086949253 0x1562495c6810d35) (w 0x24be2d5892d87e6 0xb9a498c5a70aad 0x127a499c1bb037e 0x3c249ac4a708d6))) (q (q (w 0x47a49bc0050006 0x14140e3493980d6 0x7fc0eb82349277 0x24720ffc2fd05f2) (w 0x21a432a493d8b56 0x24fe21e83dc90d3 0x23c612288f111b1 0x71a4a0c0eb0f45)) (q (w 0x19724a1c2b7057e 0x133c24685731092 0x12c141465d88ce 0xe2c28648498092) (w 0x251e401833c928b 0x19c24a4c46b0939 0xf408246718d02 0x1584274865c9297)))) (q (q (q (w 0x41c01282668cbb 0x10dc3f940b7816e 0x21de43b8474929b 0xbf417f82dd1285) (w 0x71c4a188c0929f 0x23064a7822b0442 0x198232ac6810ca9 0x18e41e8492b9256)) (q (w 0x198e33a866292a3 0x21fa4a9c39f08c1 0x10f4230487f81d2 0x133c2b94955873e) (w 0x256619184a292af 0x12561f084950505 0x40232bc6750cad 0xf2a011c1050046))) (q (q (w 0x129c2ad46758812 0x2576255855c92b7 0xa2c48b495f8b4e 0x128a48bc26704ca) (w 0x19c431049618092 0x19c60fc82fc8c43 0xb6416e822b038d 0x127a4b1c2f905fe)) (q (w 0xb640e349658646 0x25a616f827e92cf 0x1ec24b5c3e7121d 0x1804319496d8652) (w 0x7560fd81d48c03 0xcfa319c03f093d 0xf1a312c64b0c4a 0x208c28e496f8176))))) (q (q (q (q (w 0xba417a49718ae2 0x25d62a6826292e7 0x99a4bbc39d0681 0xed44b749798a9a) (w 0x25f616b882092f7 0x25c22dec5bd0001 0x88447549718ac2 0xb74338827e92ff)) (q (w 0xbf416e88ea8ce3 0xa2c173498185fe 0x261616688209307 0x99a438c2e510e1) (w 0x81413f498782ee 0x1fb410082829313 0x119c2464201848a 0x1fb410089829317))) (q (q (w 0x23ce47982669307 0x2636002800301e5 0x9fa309c6150c25 0x7e4142498f858e) (w 0x264e1ce851c9323 0x123a4cac8710fd9 0x9924cbc32908ce 0x164a4ccc2451306)) (q (w 0x16ac2ac499b919a 0x267e0488550933b 0x19824d0c04704fd 0x9b443f46618d02) (w 0x6ec0e182c48d03 0x26962a485929347 0x264616e899105f9 0xf1a4d3c803067d)))) (q (q (q (w 0x222c3f849a9804e 0x205e2b088169117 0x165c2ca85011199 0x26b615586f29357) (w 0x157c13982c70b29 0x223430c49af8a76 0x25fc4b14619868a 0x1514241488d9302)) (q (w 0x25fe21b87f092c7 0x15b2021c0430405 0x131c28742038996 0x142e263850a8a1f) (w 0x11b219bc30d066d 0xc2c190446d8622 0x6760ac819c8643 0x14320cdc1590335))) (q (q (w 0x1314270450d898e 0x138e26284e289c3 0x5ea262c4c509c9 0x55c0bc417b82ae) (w 0x5f60ab817c82f3 0x25ea04cc2970131 0x55c0ea429787d6 0x1396263894483ab)) (q (w 0x6122b6c0b30ff9 0x5440c3418582a2 0xc661818318830f 0x13da27cc4c109f1) (w 0x130c23444f78982 0x130e398888088d3 0xdea3fec0cf1089 0x1b34457437b8866)))))) (q (q (q (q (q (w 0x5960a78164908b 0x7a000c5bb0001 0x1734046401f8b82 0x2362e7808c8b77) (w 0x6e22e0c5e70371 0x189c1a241b98bd2 0x173e31483448b9b 0xd122f3c62d0689)) (q (w 0x18c41bf43458c5e 0x11a6327846886ff 0x150a2f4c67b0a85 0x1a5c1bf45438cfa) (w 0x7e345801e86ff 0x175a2f4c68b0bd1 0x192c2ee45d78c96 0x16ee32585ba8bbb))) (q (q (w 0x1702046c6150119 0x1a0c2e645c18d06 0x6e634281b88b9b 0x178a2e7c6850b9d) (w 0x19fc23445e38cfe 0x6321800088d3 0x522f3c6430bcd 0xc3c00a434d869a)) (q (w 0xc2e1858014861f 0x5230ac70b0029 0xc0400a46278f36 0xc3618680148603) (w 0x52188c3110029 0xd4c00a43498692 0x18a639d801486a7 0x52316c7950029)))) (q (q (q (w 0x1e9c00a462f8eee 0x190e3cf80148c63 0x52325c78d0029 0x1e6400a464f8eca) (w 0x19f636680148cf7 0x5233fc7910029 0x1ab400a46838ea2 0x5637580148d0b)) (q (w 0xd5a009c01306ad 0x241ab468b8e1e 0x3e00783568013 0x11b21abc7250d15) (w 0x56c04c446d82ba 0x18560a686148133 0xc02313c7230c4d 0x57418843018e1a))) (q (q (w 0x11a60aa84688623 0x18b2314c6fd0c51 0x1c24317462d8e36 0x18c639886308c5f) (w 0x192a321c7290c85 0x1c14327464b8e26 0x19ee38f867a8c9f 0x19fa33ec6c10cf9)) (q (w 0x1c04341467f8e2e 0x1a1635386848d07 0xa1200ac6e30029 0x1b04422468b9172) (w 0x8fc11e88a28d2f 0x23cc012817a847b 0x4c3d1423f84ce 0x1a9e3ef8009001e))))) (q (q (q (q (w 0x1ab607280e10615 0x1b3607280e10f45 0x1bae16480dd04e5 0x9ca382c191093d) (w 0x2534385c6a10c16 0x1c3e06e823b05ae 0x992392c1fb046d 0x15242b588f30586)) (q (w 0x5bc12482668e77 0x1d9643882808ea3 0x1dde05480b90c51 0x1e3610a84cf1325) (w 0x16da3c8c3290eb1 0xf4c1eb83b30656 0x10d421885e68f2b 0x1d6c27487588bcf))) (q (q (w 0x1bae11d86ea8f33 0x9143cdc16d04cd 0x1e9e1dc830a8f3f 0x202c2bb892512ad) (w 0x1e34267866f0ca6 0x8ec41c881a908b 0x39407086289103 0x22be17082fc9147)) (q (w 0xbe410f822912cd 0xfa42ac48b985fe 0x8a410f81c6924b 0x259e06485b6928b) (w 0x25ee27384230b21 0x3244c0c24304e5 0x264e06083c48193 0x122a4d8c0c30789)))) (q (q (q (w 0x18ba4d9c46709d2 0x26d6004800f0026 0x53c0aa84750e31 0x3460688966936f) (w 0x11ca4b3c0cd04e5 0xc243c989b9899e 0x15844ab47938606 0xace30682b29377)) (q (w 0x2502306c5650ae9 0x7bc2bf494181da 0x7ac13b49bd83da 0xd424741ed83da) (w 0x7bc0f5898a806b 0xd60198034937f 0x11ca299c4fb0a65 0x119c01a49c188ce))) (q (q (w 0x13640e68572806b 0x23a64748572839b 0xc2a1cac395067d 0x22940e649c3805e) (w 0x3c31641cd89b2 0x270a4e2c0090026 0x1e0c4da49c382ae 0x159e2b3857e936b)) (q (w 0x271e1e3836d0841 0x272627f81950939 0x4c004800f0c95 0x25041ef49cb8f5e) (w 0x168c16d89aa939b 0x88416d899a9357 0xcf24cdc5a30456 0x30443549cf862e)))))))) (q (q (q (q (q (q (q (w 0x21a423949d1857a 0x2756302880893a7 0xf141e3836d0641 0x276600280af13af) (w 0x276e46c88f102f5 0x276a4eec4ff0941 0x260e3f689831266 0xdb44edc0090641)) (q (w 0x199a4efc3c5078e 0xfa41e249e18c16 0x133c28e49e3876a 0x279e1c5859893cb) (w 0x8ae1158221038d 0x132e26585910fc5 0x27a60ad815704c5 0x52265c4c70995))) (q (q (w 0x9aa4f5c0c10186 0x201c13949ed857a 0x2bc4f549ef8c1e 0x11b6264846c93d7) (w 0xc3a4f8c2090a15 0x1b408f49f3877a 0x304476826493eb 0x27e62cd855493ef)) (q (w 0x11ca4fdc3850a19 0x9d226bc31509ae 0x17ac00080d10306 0x62413f40d18bda) (w 0x27fe22183dc93fb 0x15e424d81990939 0x280615385728333 0x124e249838b066d)))) (q (q (q (w 0x105c04780090619 0x1241e183c70836 0xe241ed88c29407 0x24c08743db8092) (w 0x161c14a8202940b 0x281e1f885588b0f 0x214043802100e9 0x1d606382848043)) (q (w 0x282627485611049 0x246e27485611235 0x282e34c880b12ad 0x23a2506c59d0ab1) (w 0xfc19b4a0f899e 0x18ce01e86329423 0x1562509c0270c51 0xa9c5074a158b3e))) (q (q (w 0x285e29c83d2941f 0xa9c26789d30aed 0x286607483de93a7 0x1fc42b085c50d31) (w 0x228a2e2c411055e 0xe2419b48a380b6 0x28761f083df1437 0xc9c2454a1f877a)) (q (w 0x39c082432789d6 0x288e43485769443 0x2896080803b020d 0x5ee13388f302f5) (w 0x289e26e817308fd 0x1272514c4ab0aad 0x155a1bac49b06ea 0x8244c44a2b8962))))) (q (q (q (q (w 0x28b61da83e09313 0x1fb2517c1971269 0x1cf24d0c2451342 0xca41eb4a31924a) (w 0x14144d289689467 0x11c0cd49a5832a 0x129c23583748337 0x28de2538556946b)) (q (w 0x1e5406580d30b79 0xdfa51cc62b068a 0x2004277832506f6 0x20dc245437b903a) (w 0x26e251dc3d706ff 0x20dc24749b988ce 0x31c0bf83d7147b 0x145251fc28104fe))) (q (q (w 0x13a4494885390a6 0x290e40e857c9483 0x25da522c3e71081 0x21d44634a4780aa) (w 0xb640ea48c79002 0x187419f41d591b2 0x292e495857e9493 0x11d2526c0ed1459)) (q (w 0x54c1384a4f88ce 0x3541ea427182a2 0x294e235855094a3 0xf1252ac23b04b1) (w 0x3ba52bc3c3005a 0x17c44b4a5981ea 0x99412489c2912f 0xb2c4094a5b84d6)))) (q (q (q (w 0x12dc39c4a5d8852 0xcec1cd8a5f8f3a 0x29863118303060a 0x1a1c17788d50afd) (w 0x17a433c86110d32 0xc24183823b054e 0x28d246ac2cb0ac2 0xc145284a6389ce)) (q (w 0x5bc1354a65860e 0x29a627d859094cf 0x196a535c4410b2d 0xe241f04a6d8bfe) (w 0xfa41ef4a6f87be 0x259e11d896694e3 0xdb61e2836d078d 0x41a4e3c9c70789))) (q (q (w 0x167c2ab4a73804e 0x29de2228a7094eb 0x122a53cc3f101dd 0xc1427485df1256) (w 0x12bc39c4a7b8612 0x29fe253855494fb 0x2a0631a86530f25 0x182c4b3c2d712cd)) (q (w 0x2a1620d83ca9507 0x155a543c4b50e71 0x1241ef4a898b3a 0xed41f48a8b87ba) (w 0x2a3e02383e0951b 0x1fe623987f90a29 0x156a548c4df02f1 0x29844a84a7d94fa)))))) (q (q (q (q (q (w 0x1e4a4a8c307060a 0xc0c182833b0c3e 0x5241fb86ca8607 0x2a56258855c9527) (w 0x27c62c889f10b29 0x1dd454bc429108d 0x21942cd85a90f4a 0xc142cd87a5114e)) (q (w 0x15844944865860e 0x6ca54dc4291533 0x151c5454a9d80b2 0x9241de809a953f) (w 0xf1204dc0e3014e 0x79427143bd8772 0x2a86235848083cb 0x2a8e1c183850b2d))) (q (q (w 0x1e82468c2a911a1 0xb2c1394aa58ab2 0x354554c23b154f 0x2ab60f184e29557) (w 0x29ee2b08a7b0f39 0xb2c53d8a7d0f2d 0x169c2d587a50eea 0x1e843b18aa50b3a)) (q (w 0x29f61dd8a8a94f7 0x1552552c0a90601 0x2ac62d38aaf896e 0xc0a559c4af0ab5) (w 0xfcc53d4ab5896a 0xe6c1814a7b8f42 0x12d453d878f0607 0x2ad439c4ab78e72)))) (q (q (q (w 0x2ade55b8556956b 0x2ae631d869f1079 0x1e5c2738a350f25 0x194c34f8a9b0afa) (w 0xc141e886350c76 0x29ec3c78429060e 0x2adc2cf87a50ac2 0x2ade15382569537)) (q (w 0x1dd44a88a930ab5 0x10ac53d878f1536 0x236a4a8ca7b0f1e 0xe6c4a8878b156a) (w 0x2a924a8ca7b0f1e 0x254452f4a938172 0x2a6e05a89e294bf 0x297e1fb8a5f0ab5))) (q (q (w 0x155a552c3c104cd 0x2194532863914c2 0x29ec3c789510f3a 0x1d8e52f86cb0ec6) (w 0x1e2a432c06d0111 0x1ce425b876311b6 0xf723b1c9510f3a 0x1d8c3d04951866e)) (q (w 0x2ec1f588408ec7 0x297e12682829083 0x1e82530c1910361 0xfc0824a658ab6) (w 0x2992526c0e5149a 0x1e82532c7a1150e 0xc1444d4a7b87ee 0x29ec532489b860e))))) (q (q (q (q (w 0x1562181c30314cb 0x2ad62cd8a8787ee 0xb1c2f48239147d 0x18ec34f87f10ac2) (w 0x1e9421488a70c6a 0xc241838305156a 0x12ac48048a78ec6 0x1e844538797147f)) (q (w 0xa12181c3030f3a 0x166c4c148a785be 0x260e07484bb0b52 0xed41e38a4d1525) (w 0x1e84526c3f10ec6 0x205a181c3030f16 0x1e4c3288abb903a 0x16ac3d2879d0eea))) (q (q (w 0x29942ac8a0d0b4e 0x1e2c181878f07f2 0x2aec3434303949a 0xa0a526c56112ae) (w 0xc0c3d04abb8322 0x2af605d82668607 0xb6013802d0205 0xdb255fc34b0891)) (q (w 0xc841808a930772 0x5fc2478797032e 0xc0c3b18309060a 0x16341ef878a8f2f) (w 0x1e94506878f1136 0xa0c11c86790ac2 0x21d43cb8879050a 0x2a1c3c986511002)))) (q (q (q (w 0xc1c53d802d0f42 0x299418187630612 0x1e4e25b89008cf3 0x1e823cbc54d0505) (w 0x19e43ce87390f26 0x1e7454083d48cf3 0x31c18383050f26 0x1ab418f80e90f16)) (q (w 0x1d8c181870d0cf2 0x1202181c7390f42 0x205413a43c18782 0xf7c19989f28cf3) (w 0x113c45043df87c6 0xf8e1658561111e 0x6ca3c5c219109d 0x216a3cec18d043a))) (q (q (w 0x612168c2d105aa 0x7ce245848f03e6 0xcfa427c46b0e09 0x4c33e40f781ee) (w 0x21e636c8009001e 0x16fe1dc80af0b7d 0x201c06a881504e5 0x8f412c488f9002)) (q (w 0xeee1dd89fe847b 0x22162b082af1109 0x19c2427c4a9109d 0x10a443e46718a92) (w 0x54c55b489b8596 0x17c37d49f3829e 0x22fc38180e10c2a 0x41c01d815302a2))))))) (q (q (q (q (q (q (w 0x1cbc38a83f70202 0x1bea45fc59f0b56 0x183c17749ff896a 0x265c41b83d694cb) (w 0x1c6438e8a7b8652 0x1c4425a84af086e 0x54401d80ed0366 0xa544cf4a81818e)) (q (w 0x6440e3861508da 0x1c840a68167031e 0x13a438e499f848a 0x21c4540872e9527) (w 0x1c840a68167034e 0x1852540c0471342 0x12bc37d4ab78186 0x2b0e0a487149583))) (q (q (w 0x11c54081d50365 0x23c30a89a10076 0x1c84478826504c6 0xb744fe41d5848a) (w 0x1bec0ea88eb0c2b 0x1c840a681310e0e 0x2bc48b41d5848a 0x1c8447587ed11da)) (q (w 0x9140ea814d0402 0x245c141818f156e 0x1fb4475824511da 0x1c840ea8201029a) (w 0x5bc4cf414d8df6 0x23c413282630df6 0x1fb41008283029a 0x1afa0a6c24503aa)))) (q (q (q (w 0x123a0eac14d150e 0x8060aa81510652 0x1c1a390c4cf08e9 0x7560ea859f0272) (w 0x1c54478c3f91419 0x7560a686bf03aa 0x1234331869d102d 0x267e0aa815109d2)) (q (w 0x3a434e88e30fd9 0x267c24687110cc6 0x1c9c560871d09d2 0x26742ac87070b4e) (w 0x5540a883f91246 0x1cbc2b0814d0d7e 0x10b449448e383aa 0x13a424686630d3a))) (q (q (w 0x25ba4cfc15502a2 0xebc18989a187ee 0x54c32985e908ee 0x281a4fec155029e) (w 0x197c10087111306 0x12dc258871913fa 0x53435f899f0e4e 0x1c7447187150ac2)) (q (w 0x1afc48081d50e5e 0x240435f4983829a 0x10442b8499f829a 0x195c2b6868f0dc2) (w 0x133c2ac89b70b62 0x129c393871907ee 0x1c544c1899f0956 0x754397856111c6))))) (q (q (q (q (w 0x536122814d0d7e 0x133c4db88690ae1 0x3a41f041d58e32 0x1e6e061879a8adb) (w 0x2af2471c0ed10b9 0x5343954983848a 0x25260ca8948829b 0xf4a4cfc3a9010d)) (q (w 0x153c133483f907e 0x53406e870293fb 0x2ade06a82749503 0x1c7245bc8b707a5) (w 0xb241384ac58402 0x18142bf42718c16 0x15844498ac78596 0x534381815302a2))) (q (q (w 0x2b262cd85569127 0x9c432d4acb896e 0x12d438c84cf08ea 0x5343818155029e) (w 0x1bea138c6fb11b6 0x166c2ab8acd896e 0x2832138c2710e4e 0x2b342d84acf87da)) (q (w 0xfa422685590ab6 0x1c9a566c27105d6 0x156c2d38ac11526 0x2b3438a83ed123a) (w 0x9c6138872f1126 0x1c1c449c59f1249 0x3043704a9384e2 0x2b36204841113c6)))) (q (q (q (w 0x158456689ff03a9 0x1c9c2ad8a930e5e 0x1c1c1f485590b52 0x24f438a49ff84e2) (w 0x9c6138870713fe 0x9e24ffc5ab123d 0x283439782cb1502 0x1c0c0a9815107f2)) (q (w 0x1c1c1388711029a 0x2adc35f4a81925e 0x54c0a88a811527 0x9c4388814d0e06) (w 0x2b065608ac49503 0x2b04562c3f30ab5 0x1c4454086070cc6 0x21dc1004a8184e2))) (q (q (w 0x1c9c38c871d099e 0x1bec25b84b5095e 0x9c43888155029e 0x5444808a9290ef) (w 0x1c440a6870302a6 0x196c305887704e2 0x53c0aa84cf08ea 0x54c0a88ab69527)) (q (w 0x2b0e5408ac2956f 0x15f4531ca630e39 0x182c33186a10402 0x298a100c4290c0e) (w 0x9d2531c57d1252 0x167c39785610402 0x1c540a981510aae 0x9c438880d51502)))))) (q (q (q (q (q (w 0x2b0c383814d0e06 0x1c6443b89010d7e 0x10a42be42019526 0x16a42ab4a938ac2) (w 0x21dc10087271587 0x2b4643b8900959b 0x1a8444d8ac90e5d 0x2adc304860b0c76)) (q (w 0x1c1c56886bf01aa 0x21dc1008727159a 0x9c43888a810e2a 0x536395814d0e06) (w 0x1b82100c18d13b9 0x27405a825d055e 0x53437f814f02a6 0x12741c588c284e3))) (q (q (w 0xfdc45f85588e07 0x9c44f987070e56 0x9c60a686ff10da 0x1c64531839b1165) (w 0x1c5423b87270852 0x107418985a90e5e 0xf1c2ac8a150812 0x21de0aa814f078a)) (q (w 0x754228883114c5 0x20c6273851483ab 0x1c7434e8a350ce6 0x15bc4db8a4114c6) (w 0x1cbc1cd842903aa 0x133c39341d58e4e 0x12d425b8719136e 0x5344f986fe8e33)))) (q (q (q (w 0x167c0ea87149137 0x21dc2ab83f30b52 0x1b8439586fb0e32 0x96c12b809d0142) (w 0x9c435f889b0e0e 0x53c0a985e9075e 0x21b40a686ff02aa 0x21b444d414d8ca6)) (q (w 0x155c38c86fa829f 0x1cbc0a787070b3e 0x53439586530ac2 0x197c5608900829b) (w 0x1afa0a7c72b029a 0xfcc38a814f0266 0x197c560872b0ab6 0x9fa0a6c72b029a))) (q (q (w 0x17fc12b414f8496 0x7562a383c882a7 0x28a2138c38308c5 0x12dc46d46bf8b36) (w 0x1b860a687110df6 0x1bfe0a688db0e21 0x1c1c44d8a6d0e31 0x53438889250b3e)) (q (w 0x1c620a6c6fb0dfe 0x13a4246865f0ca6 0x12bc38e814d0e5e 0x5540a886fb0dfe) (w 0x53639586e10e4e 0x24a20a8c0b9138d 0xc0c36541559256 0xc2618484688607))))) (q (q (q (q (w 0x29c20f2c37103c9 0xed453b4469876a 0x1b86256879c8d97 0x287a100c4ad0401) (w 0x72c0e646fb8016 0xdee219837a839b 0x269237fc3b913b1 0xe5c1bd470785ca)) (q (w 0x201c400867886f7 0xecc06583d48cf3 0x12dc2ab47118652 0x1c6625a81ac8e2b) (w 0xc8238ec8ab0919 0xc3a23dc02f08f6 0x153c012823f00b2 0xca4245423f82ae))) (q (q (w 0x2712393c4670917 0x32c1e9472b8f8e 0x1640c781b08e5f 0x39c07186308f3b) (w 0x226e19483d490ef 0x14f418a84d108e5 0x22fe0638a7a9157 0x2452495c3f5020d)) (q (w 0x9144c649a58176 0x26941f580ff0f36 0xf224d2c0bb00be 0xd241a9830b0842) (w 0x271619083c8936f 0x1bda47dc42d11f5 0xfdc15e89d9825a 0x27ce1fb87de93bb)))) (q (q (q (w 0x55c05d823f136d 0x287e28284a0847f 0x9241fb8a9d0f45 0x298e10c80bb04ca) (w 0x9241fb818b0f45 0x2582536c0bb04ca 0x3fc17a80f30412 0x29b453181a90972)) (q (w 0xfdc1f589a50432 0x9242a6886b14ce 0x2ec4ee826b04ca 0x12e43ef81c68973) (w 0x59c132824713d2 0xfdc05d89dd04d6 0x241c29481b28973 0x4dc35c490780c2))) (q (q (w 0x2254103890712c3 0x71c11783f705ea 0x12e44f98265048e 0x27a405d826b02ce) (w 0x277425c885113ba 0x10dc16b887c8973 0x62c0d5485181ba 0x22964528956912b)) (q (w 0x12e61fb84b90f81 0x994483c54f13ad 0x293a4eec0bb14ce 0x6a408349f39446) (w 0x298e25c80bb1447 0x26940d98a9d047d 0x41a11fc16f057a 0x1bfc11f41a5834a))))))))) (q (q (q (q (q (q (q (q (w 0x2ec25c81a502de 0x6940cf8106834b 0x12e44ee80bb14c6 0x22540e3419f934a) (w 0x26dc1aa80590f16 0x56c2a78249138e 0xad415e819f04ce 0x269405d89dd0576)) (q (w 0x4dc352419f8972 0x131c49d41a5825a 0xa9c1f1423f8946 0x9c422e43e38476) (w 0x8ec4f782ee84e3 0x16c454344b98596 0x2bc3a886fe912b 0x33c21883d28ea3))) (q (q (w 0x10bc219885a9277 0x184c17749a5829a 0x152c1e449b78d26 0x16f60a685bc938f) (w 0x22dbc14d0b6d 0x5342f64001829a 0x17be0a685ee8bdb 0x17022f5c14d0bd5)) (q (w 0x5340dc45c1829a 0x1e560a687948373 0x34242dc14d10b5 0x53451c40d1829a) (w 0xb460a682d093bb 0x1eca0a6c14d0479 0x1b3a11ec6dd07d6 0x8f44f7c3e907ee)))) (q (q (q (w 0x28e6499817c847b 0x298e42d831508e5 0x61a533c3f70db5 0x1122536c0010bca) (w 0x42f64a718806 0x2a062d9828294ef 0x11ac0c884a90939 0x2ade03081aa953b)) (q (w 0x412560c50f0a5d 0x178c0c24ac980c2 0x12d42ad41858bd6 0x24007867e8bc7) (w 0xd12566c7bd0026 0x250c17f4ad18b7a 0x6cc01281ac95a7 0x237e0ac88de95ab))) (q (q (w 0x3a41404ad78942 0x3a44874ad98a9e 0x173431f8414921f 0x96400e81648b9b) (w 0x1a4040401d84ae 0x12120b2c05b128a 0x21c42cc417582ea 0x2b6e2578746928b)) (q (w 0x2b7611d80d504e5 0x2b7e21b80cf07a5 0xa0a570c03f1185 0x111c2654ae381d2) (w 0x41a1aac35506a2 0x41a265c105011e 0x15842ef4ae58172 0x2ba625a855695cf))))) (q (q (q (q (w 0x2bae54683b512a1 0x164a576c4d510b5 0x66c1404aef8b3e 0x2e4495419b84fe) (w 0x2bce194833a95e3 0x2146400881d10a1 0xf5a57ac0d50cf1 0x57c23f4af781aa)) (q (w 0xc2618485e895f3 0x252a57dc0d907a5 0x2a4081494b808e 0x3a40824afd81c6) (w 0x10a452e83d695ff 0x2c0e20e845e9603 0xbba582c1390f05 0x74c23a4b07854e))) (q (q (w 0x3a414241cf839e 0x20743fb87ea83a7 0x20ac1774b099002 0x99c05982c29057) (w 0x240436c4b0b84c6 0x1d61638074961b 0x19aa547c04b151d 0x12c19b466b8bde)) (q (w 0x2c3e276885a8097 0x1572588c1490f05 0x236c3d74b1387ee 0xca407b83d6962b) (w 0x1a6c31b889f0736 0x1f8c21484e91526 0xdd43e88b0d0b3e 0x16a43ed84c9098e)))) (q (q (q (w 0x2c542ab85ab0f7a 0x2054385858281ef 0x10a406a82cb14ba 0x9cc045801c898f) (w 0x255c0c1823b04b2 0x158415388bb11a2 0x202c35085ff0c16 0x22e1658ae70d32)) (q (w 0x1ef2264c8011135 0x42f248bb8292 0xfcc45d400183e6 0x240436c80f70f06) (w 0x122445040f78ab6 0x10a452e8b01102a 0x7ce06a82cb098e 0x1d1a263cadb01ed))) (q (q (w 0x19222f2c7c7096a 0xf0a324c4290736 0x12dc3a348a18642 0x290245dc0f70fb6) (w 0x2b6e26788d18736 0xd542b084291176 0x1eba1aac44d079a 0x1f442ac835507d2)) (q (w 0x108c5754355898e 0x1f441a8839b1482 0xd463d784cf0ac2 0x133c2b0842911a1) (w 0x167c3f185a90fb6 0x16a43f187db06a2 0x1f441aa85530b3e 0x1ef21a8c0f7098e)))))) (q (q (q (q (q (w 0x3dc2f28351125e 0x1fac29e848a86a3 0x2a4c34d86370cc2 0x282c2bf43558852) (w 0x1142263c4e90ac2 0x2c422f2c39b0852 0x24b43de47af86a2 0x2a1c36c47af8f5e)) (q (w 0xbb42ef46d98f5e 0x19b434e89570a2e 0x197c43a86631016 0xbb62b084e9099e) (w 0x187e239861f0675 0xf0c1e380b50841 0x167458287bc8f5f 0x145236cc6d906a2))) (q (q (w 0x19cc23987bd8672 0x2b9c34c869d0ca6 0x133c17689b3059a 0x119c36c87e309d2) (w 0x12dc3e887c70fb6 0x3dc3a384af096a 0x40207bc3510f06 0x20543854351816a)) (q (w 0x35442388130db3 0x227449447478596 0x1f1e17689b28f07 0x122a3e8c3990a39) (w 0x1e0c34d853d0cc2 0x1e0e19484e91252 0x255a33ac3130ce9 0x10a457b47db936e)))) (q (q (q (w 0xec421783d08fc7 0xecc2db48158652 0x32c06985bc913b 0x159415085728197) (w 0x22ee0dc85e081a7 0x61a468c5a50b2d 0x3dc3ef48bb9176 0x14c61d4853081ef)) (q (w 0x13a449485370919 0x26de0fa851a8fbf 0x1232505c0df0b6d 0x127a0fac1f103ea) (w 0x15942b94a9382fe 0x2c06165857e95ef 0x18a2582c2150a39 0xcac2de4b0d82ee))) (q (q (w 0x58412f4b11868a 0xa7c57b4b15854a 0x2c660cb849e962f 0xb6416e8159038d) (w 0x2c6e07b82810506 0x3dc16f870910e1 0x56c0ac827e963b 0x16ee06c85ba963f)) (q (w 0x11f2590c2df0b29 0x3644c04b23894a 0x2c8e2358b229303 0x71a16dc0f705b5) (w 0x3dc42541c781ee 0x1a2e07b868a9097 0x23b246bc0f711ad 0x3dc0ef48ed81ee))))) (q (q (q (q (w 0x23ae07b88ea83bf 0x253a4a1c0f71285 0x3dc446494f81ee 0x21c607b8870911b) (w 0x23da4cac0f71329 0x3dc3b248f781ee 0x2607b80088ecb 0x244245cc0f71171)) (q (w 0x3dc007491181ee 0x4e07b8012801f 0x277a4cdc0f71335 0x3dc4d549df81ee) (w 0x276e07b89da9357 0x8aa4fbc0f713ed 0x3dc501422b81ee 0x230607b88c09407))) (q (q (w 0x2b4a3c5c0f70f15 0x3dc4a24ad381ee 0x2b5e07b8ad6928b 0x237a0b2c0f702c9) (w 0x16b444640f781ee 0x237e0048682911b 0xaca592c9690c9d 0xb3c42d42b38b82)) (q (w 0x4c007867a964f 0xaec16d4b298012 0xace2b282b29657 0x1596009800f11bd) (w 0xbe417f822305b5 0x5ac26e847e91bf 0x56459244dd8966 0x440ad8007001a)))) (q (q (q (w 0x240098628964b 0xb6c3c582fc965b 0x2cc61538576965f 0x2a82599c53b04ad) (w 0x72c1774aa18952 0x99a59ac257003a 0x165a59bc15b02ae 0x1840834b3989ce)) (q (w 0x11e626784789677 0xdf2550c16f1541 0xdf6172887111da 0x2cba59ec0930235) (w 0x169446f82b7057e 0x219e0728866856f 0x237e10e8227038d 0x52597c16f11b1))) (q (q (w 0x2cfe0048013001e 0x1af405580bd0cf9 0x2f6122885c8157 0xa96152816104ad) (w 0x2cb242ec24d1575 0xb640e34b2d801e 0x2aec2a687049683 0x8ec15382589687)) (q (w 0x2d0616e8b40968b 0x2a725a3c4f10afd 0x23025a4c84f09ca 0x13c428b4b4b8b5a) (w 0x56c55d871e969b 0x2d0e2568b42969f 0x127a5a8c35b0675 0x2d4e25787038e06))))))) (q (q (q (q (q (q (w 0x1f025aac4e50939 0x20dc4d94b578856 0x23cc58d8998906f 0x18544754b1b848a) (w 0xb9e1738b1e8c2b 0x185238ac5a70e29 0x2b840d94615848a 0xe2c0e3822716b3)) (q (w 0x16cc382820909ca 0x92c2a68285095e 0x12bc2ab4b5b8506 0x208e411895696bb) (w 0x1a9a5afc4ff0939 0x29425b0c3a1074a 0xf43d14a3d947a 0xdec1928a4896c7))) (q (q (w 0x15602a86b89493 0x2d9625785050331 0x187a5b3c4e906a9 0x2d325b4c39b099e) (w 0x59c0e349bd937a 0x2dae132826b048e 0x167c3eb4b6d91da 0x6042464b6f8efe)) (q (w 0x134c576448d89da 0x2dc63198b5295db 0x145a4bbc89f12ed 0x29421bbc51d06ee) (w 0x13c4d34947928e 0x2dce1fc8ab0934f 0x2dd621d84410d4d 0x2dde0e380f716bd)))) (q (q (q (w 0x16cc1c588df16b1 0x64455d8b430496 0x8461088b4c91bf 0x2d6a250c4e70941) (w 0xca44d94b438322 0x10cc1968a3a969b 0x32e065834496b3 0x1ae25bcc5131401)) (q (w 0x140c4614b7b828a 0x184c2ff8b3496fb 0x2dfe0c88b52966b 0x16ca5c0c4370f05) (w 0x64455d82850b16 0x292e525898a9707 0xc325c2c15f149d 0x12bc5c14b879092))) (q (q (w 0x7e60fc819c9713 0x2e025c5c1b50362 0x12a45304b818ac2 0xe6c41787ea971b) (w 0x1fac29b837e905f 0x53a1bfc7830652 0x2a5a179c78b05e6 0x118a29bc8bd103e)) (q (w 0x4bc35c4b8f8746 0x1576257855c9723 0x2e4e0ab81590359 0x12825cacad502f9) (w 0x6419e44a18646 0x17262e482ee867b 0x23125cbc6210a29 0x42c09248c5858e))))) (q (q (q (q (w 0x4962728a348217 0x266a1bfc4e906fd 0x23c14145238a46 0x9fc2dc819a9337) (w 0x2e66102850a8b73 0x6ca477c8ef01f5 0x12723c5c8730f16 0x20743ef48738a0a)) (q (w 0x2d5424f47df90ea 0x2e6e1178b9296ab 0x21ce0e380f710e5 0x12825cec13d0ddd) (w 0x139c52144a182fe 0x2c3e2758b0e9487 0x8ec165882b04b1 0x1e6e122879a9057))) (q (q (w 0x2bf2487c3eb121d 0xec449d4afd87d6 0x2bae1f48aea9277 0x2db2121c2430b75) (w 0x27a45b545bb966e 0x596003816496d7 0x2c3a25fc4bf15d9 0xe5c5244aed8982)) (q (w 0x237e25688de9493 0x2cb2121c3b30485 0x4c436e4b0f8742 0x123e4f0848e96db) (w 0x1af227cc66b09f1 0x23d2335c1430292 0x278606a8a3d0a7e 0x11ac25385030331)))) (q (q (q (w 0x28f633986068333 0x57439884fb0939 0x2b8456b4b9f82b2 0x1b860e184ff0dc2) (w 0x9fc2a6824b10e5 0x2d22439c19110e2 0x31c5544ad78412 0x97c0b1814c9693)) (q (w 0xac1e5414d962a 0x56c0ac82828057 0x19c05f811e962b 0x7440e5851c9743) (w 0x2e245a78b5a8397 0x1c120e8c191090e 0x2d3e2578b7f0092 0x1e1a0fdc1fb038d))) (q (q (w 0xc343824b5b8262 0x2b5c54e4b7f8622 0xec4455862a95af 0x9fa5d1c3d30f2a) (w 0x139c16384a30a9a 0xf5c41f87f70646 0x2e96400881d07a6 0x1fdc273895907a1)) (q (w 0x128441f45838b06 0x182c35085808943 0x1fde1db844a8b03 0xd5c00780130615) (w 0x2c4241fc31f0636 0xd061a0833f062a 0xc16182830707a1 0x155a183c0490509)))))) (q (q (q (q (q (w 0x21f20e8c4af03a2 0xb2c5548a5d0c0a 0x2d4c37e43d18852 0x340ac815d12b3) (w 0xd1c1a584469623 0x2e9e1d883d2888f 0x36c3ca4ba9885e 0xecc57d40db8b6e)) (q (w 0x2176070885c8b6f 0x2bee05480b90cfd 0x1cfa392c9330e49 0x232440d4bab9566) (w 0xba2464c2d701ba 0x22fa174c1bb037e 0x22fe13f828102fe 0x23d413a853d091d))) (q (q (w 0x23ee47d83d6891f 0x123e4f08541091d 0x23224f0c43b14d1 0x90453b48c9886e) (w 0x123e06a848e94ef 0x2b425d6c3af1135 0x1c441938ad18762 0x23c0624baf9136)) (q (w 0x20e641c8adc9763 0x2e121abc357061d 0x4cc3614bb38ca6 0x204c36c887c976b) (w 0x1b9236cc2d701ba 0x4b437c4813825a 0x1e0c29c837e90fb 0x1e0e4f4870086ff)))) (q (q (q (w 0x35e3ca80d701b5 0x36e275832d1051 0x2e8a4f4c22d0355 0x2adc3424ba3864a) (w 0x1c006815702b2 0x3645054ab78022 0x130439387ce9417 0xcec00d83188f9f)) (q (w 0x27c2de401b867e 0xd9423e433b8146 0xb640a74bb786d2 0x215c36f414f8f16) (w 0x1b6621b86d885b3 0x1cba4e7c053139d 0x1c44000472f8766 0x9bc24840018652))) (q (q (w 0xf5a137c875118e 0xdfc3c247119746 0x285a5d1c4290efe 0x10a406a81f314ba) (w 0x41c5128a1283e7 0x194028801e9427 0x7e0b18317014a 0x58c0dc829d04ad)) (q (w 0xa940c38a6d0bc2 0x22b44c0827301be 0x14611d860b0bfe 0x1962578b890aad) (w 0xf72052c0c3130d 0x15fa0b1c3b507ce 0x17fc40e869316f2 0x8ec12c882b0bea))))) (q (q (q (q (w 0x12dc4fc41878ac2 0x1c9c0b08aec84af 0x18e43298663149e 0x14e42b183d50c6a) (w 0xca4267857315ee 0xa76343865109ae 0x13f41ec88491185 0xa9624e849f0506)) (q (w 0x178616a81811495 0x20ae0ad815d0aa1 0x2126098812f0d55 0x6ca456c37f0fa9) (w 0xcda4c0cad500c6 0x3ba4c3c381001e 0xcc424d49f98006 0x133c00e4a4b8a06))) (q (q (w 0xcbc247401d89aa 0xa7c4d2432f8306 0x106c1e1429f8552 0x25e443142a9907e) (w 0x30452244d582ee 0xc3418783dc948b 0xb2c2b087da94bb 0x11642048b308fb7)) (q (w 0x172430883931016 0x124c1ee461185de 0x16542cb85470aaa 0x10fc2ce8611058e) (w 0xfb426787db0c62 0x15dc15985708927 0x184642682648567 0x18423edc2ed1699)))) (q (q (q (w 0x1846128829b0556 0x18ca426c4a70901 0x82454047978f2e 0x2bde0dd81950d16) (w 0x205a5bcc3f912bd 0x8aa5c4c63b0d3e 0x66c17e822b8496 0x222610788889773)) (q (w 0xf5a14ec4670539 0x25ee40088c712f6 0x156a5ddc94305f1 0x12bc5304bbd896e) (w 0x2efe1f68ab094c3 0x2b061a383651581 0x2dfa41cc23b1071 0x6440d8879d00be))) (q (q (w 0x23ac5b5479d90ba 0x2f0e262852e9783 0x2c2a5e2c4b71725 0x7140ab815b037a) (w 0x2e2c03082369617 0x55c00681bd035a 0x1c5a11bc1c102b2 0x4410a84930296)) (q (w 0x2e2e153800d000e 0x145c33b86131121 0x133c5c58ab7041e 0x3400386810c9e) (w 0x1c6a33bc2a70022 0x18a41f886770bc6 0x19de008800d000e 0x190c12bc2570c51)))))))) (q (q (q (q (q (q (q (w 0x4400680070cee 0x4412b467787e2 0x172212bc00d000e 0x124c38b839b0592) (w 0xa9c00680070022 0x85455b4493899e 0x12d438d45c9841e 0x17242438493046e)) (q (w 0x193c12b87290dfa 0xfc458586830d02 0x3400380110c5e 0x1c7c257849c846f) (w 0x19dc27386fd046e 0x5740ac8b0b0d06 0x4400680070c5e 0x4443f864e846f))) (q (q (w 0x18a212bc00d000e 0x440458643096e 0x124e386800d000e 0x1c7c2e4c4af0c51) (w 0x3400380110926 0x124c58587008927 0x1c008862f1206 0x95c11b8731001a)) (q (w 0x124e25a8628846f 0x7040ac81251269 0x2c241538a64824b 0x2f1438b820f0852) (w 0x19de16586fd16e6 0x1c00882e70c9d 0xb9e0e281c1001a 0x1c4c31787310cee)))) (q (q (q (w 0x345858683046e 0x19de55a8011000e 0x127c24e84fd1185 0x56433b871f0956) (w 0x34396823702ba 0x15e404582e68cef 0x2c2c341870d0c5e 0x1ca40088007001a)) (q (w 0x158c57642e78cee 0x167409c87168cef 0x18bc1738631150e 0x44003800d0e5a) (w 0x345a942e78d82 0x1c7c314815d02b2 0x1b04396823705ce 0x8de00680070022))) (q (q (w 0x3400380110c51 0x21fe1f7846085cf 0x5740ac800d0e05 0x22461af8b508e07) (w 0x15da532c3630b99 0x2af255ac3cb0812 0x11fa55bc15702b6 0xf82585c15d02ae)) (q (w 0xed4074890f1436 0x11c455a4a1b87d6 0x2adc38044718626 0x2ade09a8684956b) (w 0x19925a8c2af0029 0x1cc2312c39d0c4a 0x16a42cf8729116a 0x102454d864a916b))))) (q (q (q (q (w 0x4b445a8b670dc6 0x16ac2d487170e52 0xfdc11b8a150e62 0x4400680070d82) (w 0x1ca441b83d68dc7 0x37421b83290c5a 0x2c4c38984b5096e 0x1cc417386e3140e)) (q (w 0x1c00883f7142a 0x1e8c11b86c1001a 0xb9e0068011000e 0x2a1a371c92f046d) (w 0x2d9c32188378b52 0x1c00886e30e2e 0x8dc3408713001a 0x8dc59287310d82))) (q (q (w 0x4400680070c9e 0x2b9c03a88c68d03 0x1e8a03ac81d09d2 0x1c00882e70d02) (w 0x167c54342e7801a 0x1b8e11982fc8d03 0x21fe2d2843f10fd 0x138c0ae81571241)) (q (w 0x52411b48b588fe 0x304161492185d6 0x6f4380878304ce 0x56e0e2815702b6) (w 0x95c3c1c1330cf9 0x95e008800d000e 0x18a2589c32507ad 0x1c4c1bf871f169e)))) (q (q (q (w 0x10b43968b1504ae 0x193c58f8b1d0e62 0x340038011037a 0x128a12bc92102ba) (w 0xe6c0ae81591062 0x18ac38f84d11063 0xc8c19483250cde 0xf5c3ca86530762)) (q (w 0x1c8c386871107a6 0x2c461e68b1089a3 0x1344f44b158e5a 0x51c19f86fd0d0a) (w 0x2c5433d82e70652 0x55c00680070022 0x2484384839b02b2 0x20c24f4c6390c46))) (q (q (w 0x133c23986530cde 0xc8c19483170e3e 0xf4c1eb84d10a7a 0x66446144d193d2) (w 0x5640068125126a 0x1bf41168718824b 0x19ec17381470d0a 0x1c0088511024a)) (q (w 0x1c240ac8157001a 0x134438d83cd1242 0x55c0de88b4824b 0x4943d141bd82ba) (w 0x4960068011000e 0x3541738b110e3d 0x443d18257024a 0x85a092c00d000e)))))) (q (q (q (q (q (w 0x7bc0dcc1b90be6 0x133c150851d0a2a 0x6f624981bc89a3 0x3400380110a22) (w 0x256c38f44938e5a 0x20c636082e707e2 0xc841a58a150405 0xfa400381c50786)) (q (w 0xf1a45ac3b51056 0x203c32349e9818a 0x157c45a840908a2 0x1c241cd83b51056) (w 0x494325872d1242 0x1c00884930c5a 0x10144504125801a 0xed441582030696))) (q (q (w 0x4439884290c96 0x28540e2800d000e 0x7164908709024a 0x7141f4842b0e25) (w 0x1c00887a3024a 0x296423441c5801a 0x1e8c00680111062 0x3400380110c96)) (q (w 0x494211825704da 0x496092842b038a 0x16ac092892d0e2d 0xf2a0e2c1250e2e) (w 0x20d42724257883a 0x564288849d093e 0x1c5c1f681c102ba 0x1c00885c9024a)))) (q (q (q (w 0x5640ae8959001a 0x7140ad415d801a 0x208c28b415b84a2 0x101626784e90ac2) (w 0x61440e82c70acd 0x84c01b8687163e 0x20a44ab864f03d6 0x1584045865d080a)) (q (w 0x1c8c38682ed09d2 0x18bc153815d0cf6 0x340038011038a 0x7162ce892c82bb) (w 0x57439881250e2e 0x1c008815b0d06 0x6f438d4125801a 0x1c0088511024a))) (q (q (w 0x105c22e4125801a 0x1074522415b8872 0x1c09287a282bb 0xf72092c00d0022) (w 0xc343d181bd87da 0x18a2202c125061e 0x1a0c059810700c2 0x211c350860b1552)) (q (w 0xf8406380e90c9e 0x21e459f868507de 0x18c4098812b026a 0xd4c2028423087e) (w 0xc3c1a4834d061a 0x4e45664405824a 0xd241a68353080a 0x12bc5bf4405824a))))) (q (q (q (q (w 0x159e19c84728927 0x14322e4c32710b5 0x1c3624f849b040a 0x77a38dc3e9078d) (w 0x3a43c141df896a 0x1c8c22483e48e47 0x15e4187830d089a 0x1c8e0928353069a)) (q (w 0x26d4391892f1599 0xd241a9834d080a 0x281c0774723824a 0xc342d583ed07c2) (w 0xd3420289b5061e 0x1c8c092834906a6 0x203c2bc8448901f 0x11260928353069a))) (q (q (w 0x11241f28a7914b9 0x494391830f061a 0x11261f383c287cb 0x18c21f2c3e50f45) (w 0x10144da83e51126 0x4941a48353069a 0x10741e143e58f46 0xab40b08b32880b)) (q (w 0x27ac1e447239226 0x2b32407c4090822 0x2a2433e862f0292 0x1c34411c90114ea) (w 0xc341888511095e 0x4941a98349069a 0xd241a688229057 0x2eba411c12506a6)))) (q (q (q (w 0xaca418c80110ea 0x15dc0a481cf027e 0x60441886870ca2 0xc5406a848f065e) (w 0x119c1cd861f062e 0x9444078329099e 0xacc0e28acc8567 0xc0441184b50c5a)) (q (w 0x268433e882b0cf6 0xd241a683e51396 0xc2c187862706a6 0x77c39542b3824a) (w 0x1a1c1e18409121a 0x13a456688c707e6 0xacc3188b670ac2 0x19ec19483110a22))) (q (q (w 0x268433e80d51056 0xf944e5830b061e 0x4941a98349069a 0x26d44e88b3e8567) (w 0x268433e8149027e 0xd241a6830b061e 0xacc327812506a6 0x18b40bf865c8e57)) (q (w 0x27ac25a82ab04fe 0x156c31785870c62 0x26744968a0d078e 0x15443958acd07e6) (w 0x19ec159864f048a 0xc3c18583111056 0x4941a98349069a 0x51c26842b38c52))))))) (q (q (q (q (q (q (w 0x2004339829d055a 0x19ec1cd889b0c72 0x2d743168acd0cfa 0x167c0ef892d150e) (w 0xc0431383110a22 0xd341f289cb0616 0x1a0c09283530692 0x171a268c2eb0566)) (q (w 0x18d4566880b07e6 0x161e2b0889b16ce 0x161c33d84af0e19 0xc4428884d10c62) (w 0x272c187830d0616 0xd4c1a4834d07ca 0x94c2b944d1824a 0x194c40585e9149e))) (q (q (w 0x133c2b08b4d0cbe 0x33c33e425388ce 0x94c318859f150e 0xd341f289cb0cf6) (w 0x18b4159868306a6 0x494185834903be 0x1c322c3c5110622 0x161c2578b5d0b3e)) (q (w 0x133c1a6830d09a2 0xc2c1a481df0c5a 0x13462888311024a 0x202c33987bd141d) (w 0x23d430186070ca6 0x240433e80d504ea 0x5fc24d823b09ce 0x124c5a984af0c9e)))) (q (q (q (w 0xd341f289cb061a 0x133c159868306a6 0xc2c1a481df0c5a 0x18bc2888311024a) (w 0x132414e458789a2 0xfdc47887ae8993 0x19ec26480cf10f2 0x272c18783010b0e)) (q (w 0x18b41a9834d07ca 0x494185834903be 0x18bc15385110622 0x1326159868309a2) (w 0x18c412985870cf5 0x14440ef862d0992 0xf944e5830b0622 0x4941a98349069a))) (q (q (w 0x2d42129c2b30d06 0xf3c14e83f3080a 0xd541bf8875159a 0xc2c18084e9169a) (w 0xd341f289cb061e 0x1a0c09283530692 0x10144f4429d8566 0x20c2264c3f311e2)) (q (w 0x19f444f8341009e 0x1a1c34684eb079e 0x15c441285b5016a 0xf0c1e384090842) (w 0xc3c18583010c4e 0xc541d883b30a72 0x2b341cd861f062e 0xd341f289cb0652))))) (q (q (q (q (w 0x133c09283530692 0xfdc3c1404f8a7a 0x18c42648acd009e 0xc440ef862d053a) (w 0xc3c15982530a22 0xd4c1a4834d0616 0x28f428a404f824a 0x2b3406a839b04ea)) (q (w 0x240427384c90cfa 0x193c0bf849b0e1a 0x19ec2498b53095e 0x77c31684cf009e) (w 0xc3418583110a22 0xd341f289cb061e 0xacc09283530692 0x1eba027c2530a82))) (q (q (w 0x13c31441df87ee 0x94e274848a809f 0x12f214ec9bd10b5 0xace251849b0322) (w 0x1e8a12bc3f504ad 0x14e41ea404f809e 0xd0636c87e88603 0x118a1e7c18f0355)) (q (w 0x17ba1eac5ad0752 0xf9615182b1137a 0x192a05ec0e50179 0x992249c0e101ca) (w 0x11ec1e344bd8176 0x1326135847b86da 0xfdc3a68a231201 0x273c00044d190ae)))) (q (q (q (w 0x21d44698a510003 0x119c32886591002 0xed43da87210652 0x275c23387a5075e) (w 0x1f9c3a886310062 0x2acc3eb87cd096e 0x104c42d453d8ab6 0xca40004587881a)) (q (w 0x1e943b988e30f6a 0x20c2000c03108ce 0xc044e7890d1122 0x2004233832901aa) (w 0xa8c15885868b8f 0x157c2b9890d0547 0x171c3da83b50aa2 0x1a3c000848d064e))) (q (q (w 0x195c400887511a6 0x133c23a86510cb2 0x1f842ad84b70fce 0x1f5c233815f0f4a) (w 0x1be431880311566 0x14f406080af04c2 0x5b40af8ab308da 0x1f0a000c16f0f9a)) (q (w 0x12361f982618266 0x229ec1330dbd 0x134436f875f091a 0xaa000c74d0fd2) (w 0xe1c040402b805e 0x16a4515402f8112 0x123626d847c8103 0x41a10fc21f1285)))))) (q (q (q (q (q (w 0x2a1a268c0b9004a 0x171e3c485878b56 0x1dca30fc3f709a1 0x196c43385ff04aa) (w 0x2740548a4f0c62 0x5f408384cf1266 0x240425a81a90f9a 0x171c17582a70c3e)) (q (w 0x9440af8ab10fce 0x9561fb8ab30fae 0x9543c982eb1129 0x130c05c891484ab) (w 0x130e1fb826d020a 0x6ec0df81db12e5 0x69c08380b902fa 0x240426183f7096a))) (q (q (w 0x1d3412a878904a2 0x6a448042558fd2 0x9563f4874d04aa 0x1c6a261c3010ae1) (w 0x24b413045c7876a 0x16ac130461f8dbe 0x1b7a130c6df0c3e 0x1fa413087890262)) (q (w 0x261a000c00104aa 0x117423084170836 0x107c20c800884ab 0xcc6198893e84c3) (w 0x45a30fc41b171d 0x43a313c08f0126 0x169c54a410f880e 0xe7c2d384588c5b)))) (q (q (q (w 0x192e235884c8c63 0xf1232ec0b50df1 0xecc568467b8832 0x95e05a82568d07) (w 0xf12386c3f70201 0xf1a38dc3b9015e 0x9c3d3472194e6 0x95c5128107078a)) (q (w 0x11ec55e472b883a 0x404512830b012a 0x2894187409592de 0x1c8204ac0950772) (w 0x25604a84d113fa 0x10861a3834f0841 0x1cca23dc31b1509 0x82c03e44d19566))) (q (q (w 0x1fcc40f890c8417 0x7fc2c947218ac2 0x1e0e1cb851483ff 0x1e4e1fb8a150e9d) (w 0xf6457b84e51501 0x31600180c48f4b 0x1c7630586610e39 0x1cca3d3c55d0e65)) (q (w 0x2e043ad47af896e 0x24f43a987590f5e 0x5fc03a47af93fe 0x159c41440758922) (w 0x1a1c34688750caa 0x167c371449188ce 0xadc399456785be 0x4cc3aa47018e02))))) (q (q (q (q (w 0x1e4c36247018e02 0x1c063ae82eb0e02 0xbda2e5c5cb08a1 0x22bc569422b8456) (w 0x1d5409f86c48f7b 0x1e4c38086e707e6 0x1d72373c2eb0eba 0x1a6a373c6e7142a)) (q (w 0x1c062bf86a10e3a 0x290238ec5a912b9 0x2acc3ac839b085a 0x1d7c2b08757099e) (w 0x178c399875d0dce 0x2aba3c9c7330eba 0x1e4c3ad87e18b52 0x2b0a3c9c75d0e66))) (q (q (w 0x4cc362480f896e 0x1b163ae879307ee 0x87e4a7821f1171 0x1ebc2d583f30f4d) (w 0x1d7c3ae86c50eaa 0xaa42b246c58dce 0x20fc26d8b228acb 0xeec53e83368dcf)) (q (w 0x82e1c8820a866f 0x1d3a1ddc5a314d1 0x20443ff47938272 0xf723d3c3850702) (w 0x2baa3d7c3e9076a 0x6123ffc34f0872 0xd1c55f4185806e 0x209611982fa9047)))) (q (q (q (w 0xf82415c4370e41 0x3ac14148318666 0x16b42984847849a 0x227431545318466) (w 0x213621484f30fd6 0x249242bc0b91351 0xbb441448678b62 0x21e42f1875690f3)) (q (w 0xed40de87330646 0x1b142d8875b0e9e 0x1d643cc8579124a 0x194c4dc41bd89a2) (w 0x1a643ab83130f33 0x114c54c85650786 0x6f42118439087a 0x1d6c2d884d10eb2))) (q (q (w 0x24943628579076a 0x13464118320837b 0x6f60de8bbd0e65 0x2a34234808f0619) (w 0x12ac2ad45658f5e 0x2e00580c490f3 0x1d72062c1bd0eb9 0x27c2062c0c507d2)) (q (w 0x15944f141bd8ad2 0x22561da83e914ae 0xf1244ec20700f9 0x202c47448a1847a) (w 0x145433788af8ca6 0x82428648b5899e 0xa2c0eb81fa91c7 0x29bc50883e083f7)))))))))) (q (q (q (q (q (w 0xd1c1c08bc291d3 0x27dc10e82010dc2 0x12dc46d83750a9a 0xec401a884c91eb) (w 0x11dc3f583d7062e 0x194c31b866109ae 0x119c21486990d36 0xcf201ac3550652)) (q (w 0xcc1d8884d062e 0x1fac39383d709ae 0x10a41948035132e 0x227c31b86990ca6) (w 0xd6233869b0cc2 0x198418184870f9e 0xe244f3433d8d36 0x82414343899186))) (q (q (w 0x21aa23bc1951292 0x25c3f647278516 0x1fb2048c0910e4e 0xa4414a886b011e) (w 0x91423580910aa2 0x11fc0f188d88123 0x11ac0ca81c702e6 0x266a04bc0910022)) (q (w 0x9a2148c097048a 0x9a60b9847f03c6 0xa441348989038d 0x440488097093a) (w 0x3a048c24508d6 0x15441db883f091a 0x230c0248287052a 0x289c0e382450932)))) (q (q (q (w 0x13f4381846b1392 0x1204431830a812f 0x5dc42786288523 0x25c24f81970522) (w 0x25e381846b0122 0x65c18681770521 0x244235849d0936 0x13c32142958e06)) (q (w 0x5de1488177091b 0x5cc13483bf0901 0x13942c788710aa2 0x127c0248477050e) (w 0x9142358177032e 0x25c14a87030122 0x5bc5864097852a 0x5de23580910522))) (q (q (w 0x127429081ad0c51 0x56409287291616 0x2440bb800702ae 0xccc58c409188d6) (w 0x24623580970122 0x1d2a04bc1250e51 0x244092c4a9094e 0x80c1a7850c8123)) (q (w 0x2d0447588e482af 0x23cc3b2899882ef 0x4d43584203848a 0xa1e41f847c84d3) (w 0x20fc1438a910c95 0xd32148c4a708d6 0x2cb214ac0a90172 0x1a9a23bc4170836))))) (q (q (q (q (w 0x25a23ec4170836 0x2e6c04b4499973e 0x124e07484928937 0x13520b2c1bf02c9) (w 0xfcc20244d58186 0x13f622287a6880b 0x22a0bbc2dd02ed 0x13cc5ac408b91aa)) (q (w 0x14861b78ac085bb 0x1e52101cb370405 0x6ec3704551860a 0x35e18280d68b1f) (w 0x1f2182c3050e21 0x7f6044808303fa 0x190e2d0856913c1 0x1232370c5a508bd))) (q (q (w 0x15b432747038012 0x24322b6c30d061e 0xabc413464f8ac2 0x476035811c8e23) (w 0x2c9a1dec0ad0779 0x9d41e9837903e2 0x201c4008a5115ba 0x25421bcc0d50476)) (q (w 0x1c9e2a38347153e 0x153412584dd038d 0x17562ea80fa89bb 0x3de0d9887b01ed) (w 0x2b82152c1910549 0x1c143c5838b0f4a 0x153412585b30ab6 0x8d21c5c19114ea)))) (q (q (q (w 0xbe40eb81ff0ce2 0x2da0ffc2df05fa 0x14ca05bc8570a9e 0x57c4f942358b46) (w 0x133c13282670536 0x53e0c8814e8a67 0x133c1cc885909ad 0xe5619283948ce3)) (q (w 0x201c40088a904e5 0xc7618e83ca8e53 0x1d643c887c70ead 0x1d3c2ad8ab3096a) (w 0x1d3e1f987330d8a 0xfcc3a78a0d0ebd 0x66e4c4819a8e9f 0x1ccc3a787150eb5))) (w 0x1ccc48e87528e67 0x1674062875e8e9f 0x31639987530e9e 0x77c00501dd)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17047003262),(4,119860593524869),(5,810733705035423879),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,12102523333613684621382),(14,6247261965319256811479373325680646),(15,15385039450175134900229),(16,62871669684270893469147278),(17,118757524684933),(21,120960775921797),(22,972885831676248197),(23,932341889620869256),(26,948300457398547724968917655618),(33,13825794191),(37,126457663250599),(39,80273342496881),(40,589386673847065438610858665177499052711982),(42,136349105725449),(50,9408961000904961892502),(58,8377521586689310446698287468306502),(64,136905372770497),(69,4685981958109330333749),(70,130869245464505973024653331),(72,127008962437301),(74,8597155615384838283412),(75,1966243),(76,100067639189659),(77,968373436022988947),(82,125906229543045),(85,6678405983748827086872),(91,972877035583119493),(94,824258248953766023),(98,136904298627124),(100,1396149973036507155),(101,2150158273491163044391430960373764),(104,3456759802610970293228846808983953707041439748),(105,208914457518133),(107,1788117074863382532),(109,13208377720165559361615),(119,819738705199677573),(123,574474000815780173888225616008),(133,47525620721578902731620965680362438670),(135,121508518387858),(140,8117549263472565567628),(142,8117414164280441520273),(146,15638257893),(166,51177428023221085793878941840464576518),(167,8560329687830308921480),(168,67707889651728349851230341),(169,1950091627557437476),(170,13245334269153927553118),(171,9372076524908358090926),(173,1153045214363582679),(174,123709488013469),(177,123709958054086),(178,7121222419309793493125),(186,8707908163811694452869),(187,8449478085502700003490),(188,810742502202318980),(189,8412530547011919970436),(190,1026919682631049348),(194,32039153918684608174850087),(195,314470924531246688846741938196),(204,1148554809681158351),(205,8818579599613347905704),(206,1035927981531652230),(207,1008912431551160473),(210,10470162529),(220,32038895664264827462058000),(222,77380661375804228358594766),(226,17114800353),(227,102266259734690),(229,1657386790648389669),(230,1711563578248929325),(231,1603336999258267693),(232,9187518997881305768086),(233,968378385771577497),(234,138003474841748),(239,75263897394255869184082073),(242,16108069005),(246,1396146124343336982),(249,38387195238940657437827097),(250,1612345298024652847),(252,1035927981732978822),(253,105016045478050),(254,7674773355910401163398),(255,77380661375783884775817360),(256,1085494517078286505),(257,864791745917010068),(261,16040190086),(264,13577375657532561301551),(271,9445602261083559796881),(277,633898145016045481903590367394),(282,77077913376038258994585776),(283,12886237208),(286,14563328024),(287,631419243840446821342454792354),(289,15827698258648691277843),(295,864776896872185881),(297,13208440776058034995287),(298,9445768917363543703751),(299,123708212748441),(304,121509860581509),(308,123154966773825),(311,124825649622825273462874167),(312,1153045214430691535),(323,8707908163813708087502),(328,5050891988826462662457761843183748),(330,932334193576419462),(331,118210654806169),(334,34897455101275552221723189660698893114725278105644),(335,2576128491667288936085707815362606),(337,32039965665502442018947101),(338,596757225156504635872403407017),(340,69219305189674169667272909),(345,614090803816416130059610931383),(347,9408852893622244491421),(360,2576128490155799620174094440783916),(364,1143996227424518168),(365,1148524020670759074),(366,4685936919365754150934),(371,10939588632),(372,139650796011693),(374,13245334264205454123073),(377,77680605177708426292412578),(384,1540298698364862486),(385,548888),(386,7221384604042931439805398318759940),(387,896320791733649543),(388,126045163959114853190877234),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(396,1459221259950268420),(398,990910679035838597),(400,125358017388676),(403,1612350795918622799),(407,463918594066161671),(408,8523409190731657134287),(410,92369446510617),(411,77077507502626044578029774),(413,15089733919008555704326),(414,115759333165021759170863128),(416,139654620438583),(418,15053020595190753755202),(420,923326993851793540),(422,932334193106534532),(424,118757793144982),(425,986377388634980484),(426,572017632728588375),(427,65894242622850078675615876),(432,1711434934784729157),(438,118761350340756),(442,9187550532977523703905),(443,1657386792527716400),(444,562164084249966782458080325710832329916441),(445,1860056472676393039),(446,631407152995754114171500994708),(447,572019281996005463),(452,9408965495159814340742),(453,616566683673625942480555237545),(458,1477234009930588168),(477,9408965510005369061569),(478,120960775856275),(480,8560320698775277699221),(487,6752301057431852613767),(488,38386973832963681350492182),(490,8892344074404938391697),(493,14966907031),(495,69823657410009289765077124),(497,4685909879623900373030),(498,67964530076134675750636250732641624093),(514,1121520016367845533),(528,123160135065756),(547,123160269340877),(548,1013430876867543236),(564,136904097587350),(566,15436906723),(568,114855922523417888942424101),(571,123709890871464),(572,1603343596529418276),(573,1031448024223162516),(574,136354543149262),(581,1612349146651181143),(582,131951194325124),(583,3800421130838347137049),(584,14056914439506230026321),(585,824242854582845526),(586,576949881743031782161245421718),(587,123155772080193),(588,127558852305022),(589,127556302217379),(592,63477573957288180182837350397078986774),(604,38385793119740276307787798),(606,103366241173657),(607,34156176199688194714189870),(609,114860570922775532060327958),(610,130307430383788),(611,4685981958111746310204),(612,8597155631329501946004),(613,118757524660360),(616,9371972933319761895556),(618,127558718234757),(619,195719848542285),(622,72846230064824316528500898),(624,131957302001868),(625,131957301805228),(626,1144046262788087982),(635,13503521126143398363182),(636,311994441502579288907440308268),(638,9445881502405955821775),(645,1080995317645164718),(646,1144046262788145326),(647,1144045712428351662),(656,628946386297930151885222052014),(657,9408924973208125710498),(662,9445818464106941358256),(664,8892402629996791210129),(665,54710461045047084926672988),(667,38386973855493774786396215),(670,139648178307169),(673,1909593318791725106),(680,14648255077280829849604),(686,1153058409308422313),(690,9187478466033005797508),(691,9408961006403191234705),(694,534855082711522775972787028022),(704,1400689311288639550),(705,7748727289405614060789395989651518),(707,136904298733721),(711,72846340961480784500613289),(729,1071984270166614182),(730,4501491996077509541968),(731,1540282755446136851),(732,633894820470041541673359917224),(733,815247201408360596),(734,1842008532686258180),(735,99516138307731),(736,1751958533056086060),(737,1878051626175340564),(738,4685909895567288737821),(739,136903627669652),(740,487303126926414804873430394193598350737452),(741,4501442454832206708796),(742,262472305979671133941301526556),(743,14499618272979467206722),(746,1481698022776799240),(747,3514649),(748,3547417),(750,3514655),(751,14093884496544566927422),(752,38387896273771052065546287),(753,136904567357609),(754,12987079847173117673559),(755,14942340133497879494722),(756,1878068121400131634),(757,1783483730447679532),(758,1819512527466643500),(759,1842030525603495980),(763,1144031964371361887),(764,3121461),(767,3547445),(768,2924887),(770,3137847),(773,3547447),(774,208913383784507),(776,815249399357120573),(777,3547457),(778,7121294493398921978018),(779,105563317608472),(780,11990861078954968186946),(783,1153054010859258061),(784,3023177),(785,3481929),(786,1616854393330737160),(787,846763051743076492),(788,92368775725188),(789,14610298737421724516418),(790,1121528813736173784),(791,864771401797632064),(792,75264524615086170844102863),(793,1044962122310688903),(795,3449175),(797,3514711),(801,1148550411634614491),(804,15827878434524388622423),(805,1121523316177797284),(807,1711437684973281372),(809,3416421),(810,3449189),(811,3481957),(814,1143998427991883804),(816,3449191),(817,3481959),(821,85772108308545),(824,508962289807368240),(825,3481969),(826,118757188673605),(827,304567405914248757810381144108),(828,15237433991081509568534),(829,986407079744086164),(830,684627416702812184),(831,1008886589873487968),(832,140204444229785),(833,262469585527588075255755751428),(834,657604719426961424),(836,1715933586945458268),(837,1040435979809554582),(842,3137893),(843,6752192951792697843736),(851,136354073264332),(854,7268841412844082880644),(863,140204444623079),(866,12953485364),(869,1148554808607236246),(870,1116993323170717828),(876,8523538487),(880,9408852909568586023105),(881,1153054008711561361),(883,8892371100950639263949),(885,1396163717603188789),(893,1035946675980648595),(895,125358822563987),(896,38387896273771049448300582),(897,8855419053362740609158),(898,8560329705973257527465),(899,9445881510650816422063),(901,1724912745834758166),(902,136899466543252),(903,69824827285557),(904,1387137825643929625),(906,136905372737705),(908,9187509969790390550692),(909,120960776052883),(910,1121528813870317761),(912,4685981957011765166135),(913,14020912666833674739757),(914,9372026958920956649616),(915,9261301474976778084557),(916,15237402456538739040278),(917,8302007699759789449364),(919,1540282755445891091),(925,9408969986663605567636),(931,4685896380920317272089),(936,118759403888787),(945,1491011),(955,92369245610118),(961,1657386792662171727),(965,8560158547195238596744),(966,1657386792057839633),(969,105565196656692),(971,70126220757660547287163015),(972,1878063173933506628),(973,100617462030469),(974,70126220757662197494333593),(975,824258248953725061),(977,136349240836228),(978,5152326320672602181024429347627174),(983,136904097587398),(990,9445881489758954471581),(995,4685981958111746375745),(1000,1657386792527700016),(1005,4685981958111746515009),(1007,15237582624166085640230),(1008,1121528812863496361),(1009,103367843486942513972305945),(1014,104465887043734),(1015,846776247090651269),(1016,210015244501054),(1017,210015244501047),(1018,779213455781740692),(1019,1144036915261628622),(1020,34156213174253781957345348),(1021,1540284404713701401),(1022,1540300898461999129),(1023,1121522766153736407),(1024,3383639),(1025,2810185),(1026,1481735960290443286),(1027,3383607),(1028,210015244525623),(1029,3416445),(1030,1715901697953677334),(1031,136905372475561),(1032,1153061708313116883),(1033,11275567201),(1034,1540300898462031959),(1035,210015244443713),(1036,1396149973036736534),(1037,1396163717401862197),(1038,3383679),(1039,3137917),(1040,572007736049909820),(1041,139653010940109),(1042,9445818439365111021713),(1044,1612349146651205702),(1045,4685981957011630907447),(1046,119308287156320),(1047,34155954870293305429254226),(1048,8523368657784918950023),(1049,9408852909568586088641),(1050,1148554809748234456),(1051,136905372475545),(1052,26296424243129542303227924),(1053,128105990357056),(1054,210015244632158),(1055,125908712800453),(1056,120960708944025),(1057,210015244632126),(1058,65287455004398081054048273),(1059,118209782268051),(1060,12886081561),(1061,8855482116403384385669),(1063,1040457421293019305),(1064,227057674674231),(1065,1724940787072729168),(1066,3023207),(1067,972892978501722245),(1069,262470492037476332793191841836),(1070,1040432130579177619),(1071,103366241001619),(1072,12617949331),(1073,1044961022799282309),(1074,7674768869354344947848),(1075,9372067517708096954560),(1076,3121509),(1078,3416373),(1079,8781695141206178586793),(1080,1148522920622260386),(1081,77077581330114941900103842),(1082,3383655),(1083,9371914347487110922366),(1084,136905372786904),(1086,139648446742625),(1087,9408852905719489896601),(1088,3210012724991399206932),(1089,169882734526524),(1090,1711437683899146269),(1091,118757524668425),(1092,1873594759349370960),(1093,4686022493256701952060),(1094,8892344059559316725922),(1095,15237433991081979469849),(1096,180326148710470),(1097,140204444410049),(1098,1121518367771648162),(1099,972870438781919365),(1100,170982246285372),(1101,1540287703248683030),(1102,113262516625542),(1103,3449161),(1104,990907376675242008),(1105,6752265019837868286089),(1106,114861087454136391097090084),(1107,1148524020133838998),(1109,1603343596529541197),(1110,9150620958300805251159),(1111,1878060425019949116),(1112,1126024165750956215),(1113,1724931989905834064),(1114,4169459612148075888700),(1115,28412966863738020437475350),(1116,9445602263833748193425),(1117,32040297616812779986280454),(1118,208915732856892),(1119,57430728741723228793978967),(1120,9445818439364641046685),(1121,117661570228358),(1122,1153027619290603581),(1123,15237506057473788264470),(1124,572004986129932341),(1125,9408970004258610659534),(1126,1148555905367113890),(1127,28412966809694825110355993),(1128,9408911458013143376062),(1129,3514697),(1131,77380144857964065150337196),(1132,103366375415972),(1133,16712007895),(1134,1040437078246555702),(1135,72846303991414398502846614),(1136,9482747975549525532736),(1137,1144046262788145343),(1139,1477242806694625348),(1140,8486475169637499846793),(1141,869298644079460514),(1142,851279847053607069),(1143,1391626030229389320),(1144,140204444491929),(1145,99517749108884),(1146,338961285274413213082889956876782614585441),(1147,9445602264933125603473),(1148,118761349423125),(1149,103372529486863891299876886),(1150,137454121574547),(1151,7674534665130284777605),(1152,16712007833),(1153,136904768675993),(1154,72543814246061062355009672),(1155,1026939474309972100),(1156,963854442091814998),(1157,1585329197751713884),(1158,1711434936194211932),(1159,122060220588185),(1160,9445881489759759777937),(1161,1711434936193818669),(1163,7084410011351044554900),(1164,4501491996077509443613),(1165,4685981960860659859504),(1167,140754200363233),(1169,136904768757913),(1170,17181909207),(1171,1477242804882251784),(1172,14093884496544566927454),(1173,123705326993544),(1174,17181909217),(1175,16711950529),(1176,136905372795105),(1178,1121523316177813670),(1179,117657945956485),(1180,8117414164280441471121),(1181,188022595969049),(1182,136904298913985),(1184,1117010917370028164),(1185,869298643609600157),(1186,77078245444448234050519202),(1187,26297162157935633918795784),(1189,118758464233607),(1190,210015244443703),(1191,9445602261084499361949),(1193,9445818456959444779215),(1194,9445818456959042117839),(1195,1711434936194211900),(1197,136904701681880),(1199,1121528813870391512),(1200,16644178017),(1201,1130533264211607716),(1202,1044962122310926407),(1203,1396185707164639257),(1204,1148524020133937318),(1205,123709958054038),(1206,1080981565830127687),(1207,972892981387763865),(1208,4685981960859921547312),(1210,124807187701924),(1211,1896077570093490184),(1212,124806717800596),(1213,1022615853111144877463259627542),(1214,572007736049893431),(1215,210015244443710),(1216,70124191552762044587573382),(1217,100617461989529),(1218,572007736049934396),(1219,1035947775090065607),(1220,131403921899695),(1221,1612349146651205670),(1222,117659959222405),(1223,100617260679231),(1224,1153027619761283222),(1225,990910679371653277),(1226,9408663735841026490518),(1230,136904298922177),(1231,8892344050210917433480),(1233,103915929854108),(1234,2576128491667288936085707345477676),(1235,1544778657351016455),(1237,9408924967160811716770),(1238,1035913683047817277),(1239,93701196901639459355156502),(1240,990910679371653253),(1241,13208440776058035019846),(1243,13577312588992816218159),(1244,1603343596663906372),(1245,1711437684973281340),(1246,115465993148859566883962927),(1247,1612345298225864751),(1248,1603340847884836932),(1249,108312969494662),(1250,8412706204991989383300),(1251,124809335308436),(1252,8892375605650314944687),(1254,74961592143371466979074180),(1255,1477236207812550661),(1257,34155881087819509095997493),(1258,170982581739575),(1259,1026939476390346884),(1260,16644276321),(1261,1026940575633998021),(1262,56826646987983072070380302455355416580),(1263,8412697201091672653972),(1265,136903963369620),(1266,1657386792057962544),(1270,869294244891959444),(1271,136903760986136),(1272,77380661420845722727334094),(1274,8117490733720443977873),(1275,815249400767201437),(1276,819738705199775877),(1277,1144046262788169902),(1278,116010624778388),(1280,1711434935858372661),(1281,557138307421240675575851663511),(1282,119859250946199),(1283,140754200223897),(1284,4685981960860659843152),(1285,14647106643980540108804),(1286,140204444491992),(1289,7969880741338363887762),(1290,140204444418241),(1291,1540298698834763798),(1292,8191327264458147291289),(1293,1035946124077375622),(1294,8486475169637499846790),(1295,9408884439712303276198),(1296,972895727280783495),(1298,118757524668551),(1299,8892375604550803300525),(1300,140754200436967),(1302,118761685827734),(1303,9187519006128649724039),(1304,140754199838806),(1305,1540287703718486038),(1306,1121527164602982497),(1307,140754200355045),(1308,76775202125622708045914244),(1309,33249260510085932839911446),(1311,136905372786841),(1313,1860118046267359326),(1315,1477242804748099601),(1316,572019280922140680),(1317,9408884439714182652111),(1318,4685981957011295182908),(1319,1603340847884836900),(1321,1126026915805282482),(1322,1387141674270367764),(1323,120960776290437),(1325,887312492832915590),(1327,100616455241875),(1328,9187518980837935972488),(1329,484580037223544979833145699940831188074540),(1330,269902968640626434001976442908),(1331,1121528263174127640),(1333,9445881514501254799550),(1334,30830043577577798159613956),(1335,972895731106570390),(1336,1144037465621504206),(1338,140204444549313),(1339,2150098842696874529921138170052612),(1341,3800484194429417340950),(1342,999919528296767623),(1343,1153058409308528856),(1344,8781695141205171814550),(1345,1950128461331210265),(1347,17181909145),(1348,140204444549345),(1349,999917878962176135),(1350,136904097587335),(1351,972895731106242695),(1353,1044962122311188519),(1355,14093884482798926438455),(1356,1720444884228038750),(1357,1121517267924000921),(1358,1071983720276615337),(1360,1040457421158785193),(1361,1153061706366836926),(1362,977389433182896292),(1363,11437553318590417354774),(1364,11437553318590417379350),(1365,93696436884977388666396697),(1366,131957301805245),(1369,136904701575337),(1370,10939998260),(1371,657604719426961473),(1372,188574767890526),(1373,1040432131183288470),(1374,99517749035161),(1377,136905372795073),(1378,16712007905),(1379,11474446838077608960055),(1380,972870438513459345),(1381,140204444623017),(1383,140204444491991),(1385,9445602257236074447005),(1386,1044931881915957381),(1387,76775645023141754001875113),(1388,968389931113570457),(1389,38387896287281850948001886),(1390,11437373172956055117849),(1391,1540300897388216345),(1393,968374537145335961),(1394,118757524570245),(1395,1720444884228038718),(1396,140754200338601),(1397,1121522765952377038),(1398,279808000370424893023302664236),(1399,9408965514403885097150),(1400,123705326895237),(1401,1477237308465479748),(1402,15237433991081509568537),(1404,1062977070778040357),(1405,1008890439170834528),(1406,118207768846472),(1407,972895729294188680),(1408,14093884496544365289527),(1409,1153045214564843677),(1410,13577312604387119996945),(1411,1441187619047645232),(1412,15237582618667923464254),(1415,8302016732800721682577),(1417,1540282755446333462),(1419,208914457567291),(1421,1144014922813980820),(1423,12752183459),(1424,9445881521098123124919),(1428,1035947774888738918),(1429,9408708777335999340706),(1430,119860593524904),(1431,1031427681043259561),(1432,1711427238203236405),(1434,71946493676246669305866396131615981574),(1436,1153061707239112815),(1437,972870438513442961),(1438,8117414155483945795731),(1440,869299743725289634),(1441,628948804112603823305607364758),(1442,1387144423049437204),(1443,14093884496544566591535),(1444,11437661439067005837365),(1445,8892344059559316570269),(1446,13208440776058035019863),(1447,75264155684703895750516887),(1450,76775645027646455489609894),(1451,136354475008087),(1453,16644571161),(1454,140754200354985),(1455,8892375605650314879142),(1456,1117016417277452433),(1457,1116984526607818884),(1458,9408961000907847622825),(1459,572019281996030039),(1460,4169419078103302979652),(1461,846776247426293908),(1462,16644243521),(1463,9482747976646218530880),(1464,616564265785070718620582330505),(1465,1121528813467279513),(1466,1148554259522642124),(1467,596757225156504618829234905250),(1468,1121528813870391449),(1469,136349106053145),(1470,9408915964910768808070),(1471,574474000446768720772995268740),(1472,69826572509271),(1473,77682892794679635771465878),(1474,1603372184301789285),(1475,7342628397935618048132),(1476,188574767702081),(1478,8523427186985137373320),(1480,16644177945),(1481,127555161366691),(1482,574473093641755076055350427813),(1483,1481746407194722384),(1484,1080995317645164711),(1486,1008892084880941081),(1488,990895282651799685),(1489,72544035543912610829885504),(1490,1022608294668062850242652594198),(1491,1540282755714834454),(1492,1540300897656692758),(1493,1121523315842416736),(1494,1540347077950365718),(1496,6641530511650326749316),(1497,1878091761571389541),(1498,11275534433),(1499,1044961022799651021),(1500,5192893615154119108661173332279458),(1501,9445602264932655841437),(1503,1121528813467656361),(1504,7121258459653295325332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722759,get4 s2722759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3143aa86c50f25 0xed42b289d6818b 0x1941ec884e8acb 0x12a40b5879c80cb) (w 0x18c01381748d8b 0x6b45c6822503b2 0x124439816b0d8a 0x9e0c8884f0952)) (q (w 0x5d60e388cd1161 0x15c20ecc0cf07ad 0xd76207845106ba 0x169415b821f03fd) (w 0x67601e819c83ff 0xade42d82d1168d 0x1d720dec34f0379 0x11044a940c5818a))) (q (q (w 0x12a621d88328883 0xd82362c8eb0189 0x1294513436186be 0xf9c0ad44a588d6) (w 0x1cce2b4859482b7 0x1d3e32988010609 0xf064ba83c104d5 0x9fc55d802715ad)) (q (w 0x20c424640278322 0x1d5607388308ea7 0x2da39dc73b0189 0x1afc3a440b781fa) (w 0x2ee428547578e86 0x121c2cf8b1f040a 0x159c359420585be 0x119c0a387490102)))) (q (q (q (w 0x81414280c71476 0x108c16f87570652 0x1fc2102c38f09ce 0xb5c2e2450b867a) (w 0x2b42464567885a 0x158444545c5817e 0x1d664ea89668eaf 0x1fca3adc41d08b9)) (q (w 0x12323aec9670c0a 0x16e2075c0ed01d6 0xec142422b8456 0x4cc3b445b9807a) (w 0x256c1fb83f30d8e 0x16a42cf850c8ebf 0x11fc18d84e28a1b 0x5e4253846b0c96))) (q (q (w 0x1d9621685b482f3 0x14945c984dd0549 0x11ac25389c915d2 0x65c1838a2e854b) (w 0x7465a781d0832f 0x15a40cc82910025 0x6ec23588fd02ae 0x2460488179037e)) (q (w 0x213c0e880650f49 0x129c23581910bc6 0x55e15285e280cb 0x129c23583750e6e) (w 0x5e63af80810272 0x1d7c0bc80650e6d 0x2441a641998272 0x13941a38a2f1096))))) (q (q (q (q (w 0x25c253846b0a1a 0x230a048ca370b3e 0x141c1048935032e 0x256c1f48091032a) (w 0x129c1c580268123 0x5e40cc8091012e 0x1d7c253846b06ea 0x24629d8a00804f)) (q (w 0x256c0bcc3f30e7d 0x65e21d8732832b 0x2802013c0270329 0x55c03241958bf2) (w 0x9e3af8027153a 0x153438283d903a1 0x2e0c2c5827f00cb 0x12bc2ab855b0322))) (q (q (w 0x9fc032828482af 0x196257855b0322 0x16c20ccc4af1589 0x64404b82f307e6) (w 0x12bc0ab855b0aae 0x7760ee808483a3 0x71c0be828b16d5 0x18c5bf808f03ba)) (q (w 0x2b540d681b30076 0x27ec0c8809703a2 0x153455d88e30722 0x19410484e50e0a) (w 0x746257802702ae 0x2dfc392802911fd 0x3f4072814f0366 0x2aec0e8879d10ba)))) (q (q (q (w 0x27ec1c887050a9a 0x55c10488e309ca 0x12bc2ad8191012e 0x20c392415780ca) (w 0x2e1c0a781b30052 0x25c3ce885d01fa 0x6642d840298322 0x12bc2ab809705e6)) (q (w 0x4544e240fd8322 0x5f41328021010a 0x2604186808f03ba 0xa407e8ad5035a) (w 0x152c0328191012e 0x230c1c68381068e 0x124257855b07b2 0x6b411280628043))) (q (q (w 0x1fd40c884af14c2 0xc8442e83c90842 0x230c1a38097061a 0x24dc0b4879c8053) (w 0xc34047802881fb 0x2a241718a0501fa 0x230c1a78021128a 0x1241ec85450a96)) (q (w 0x127454085b307b6 0x156c032815710de 0x12bc04b80270322 0xa60c68a1e8043) (w 0x12bc48081330d8d 0x2d72010c0210ed2 0xfcc010408f8b3e 0xe9423140219566)))))) (q (q (q (q (q (w 0x275c054856c81fb 0x2e42e3414f876a 0x9c418814f005a 0x1cd2016c3b507ee) (w 0x2ec04a414f8042 0x25c2ad86c3012b 0x16ac39b41578042 0x228c08341d1925a)) (q (w 0xc40a641dd8e1a 0x1aa40ee809d0eee 0x17fc339878d0422 0x1d344dd86930d1e) (w 0xa9c3a286c311e2 0x53c0ab80c503a2 0x1d0426783030042 0x1b0a0a6c021004e))) (q (q (w 0x536010814d07f2 0x150429c819504b1 0x24412c4157854e 0x8409881d08123) (w 0x5360108749029a 0xb20cac0eb0ea5 0xb60a7809701d2 0x3ac0ca824d0929)) (q (w 0x776010874883a3 0x1cda104c1430dc9 0x10243b242118292 0x7441cd856114ae) (w 0xfa41da88db0e9a 0x1d0426782111126 0x74401686c283a3 0x7740a78021004e)))) (q (q (q (w 0x38402d804e805b 0xfdc3868107144a 0x284c1e541d1816a 0x1b9405a83bd0423) (w 0x15842da84090822 0xfdc50a85f70e9a 0x7440a586a884b3 0x96439b81430dca)) (q (w 0x53c5da839b099e 0x9c3a081dd005a 0x202c452402d8042 0x45a0a7c4cf0ca6) (w 0xb439f410f821e 0x1b42010c021029a 0x12ac480802d8262 0x203c3bd41178042))) (q (q (w 0x24c4010873f022e 0x1b1a08bc0210956 0x53601084ab1202 0x1cd401085a916b9) (w 0x6ec27f88f483bb 0x53212cc0c10b76 0x7743b081170292 0x7765148020829b)) (q (w 0x2b5410089f71471 0xf5c1188323035a 0x4fc31b86ab0dd2 0x10a43f8869b028e) (w 0x1de4163827b018e 0x9c46d80651686 0x45c384859b0956 0x7742d4873711ba))))) (q (q (q (q (w 0x1b22013c14d0042 0x7742d48027147e 0x4e408b40278042 0x28fc0104027804e) (w 0x45e43c802080cb 0x8c401d893700c5 0xfa40d68a6111be 0x45c25584990002)) (q (w 0x9c3a6819100ca 0x53401081dd0b36 0x9e2d5855c8043 0x2d7a032c4ab1585) (w 0x2acc3a64117831a 0x7760f184c4829b 0x1b7c3e181490f11 0x9ee3a684af1202))) (q (q (w 0x532148c425174d 0x14f20a6c27b07e6 0x16ac3e184af1202 0x6b20a6c14d16ba) (w 0x1d3213dc18d0432 0xfa41e1414d829a 0x3044f642a5876a 0x17fc38842e3818a)) (q (w 0x16ec4bc8b6485e7 0x2ab41e043078182 0x11ac23f864b0636 0x19bc3a7866c861b) (w 0xe2e58989dc86eb 0x98600482610639 0x2d92186c16f0619 0x3042dd82650a9a)))) (q (q (q (w 0x1afc48086da863b 0xcac1eb438d895e 0x158c2e540df81be 0x23c30b43918816) (w 0x11342d8855687b3 0x1a821edc4af0a22 0x139c0af857d02a6 0x1b4c2358a3508fe)) (q (w 0x8ec2b084cd099e 0x1d5a0a9c4290042 0x840a9849585ae 0x13bc28a41538852) (w 0x9e224cc39b029a 0x13c428c81eb01ba 0x182c339849910b6 0xb5c3f886a10d3a))) (q (q (w 0x1d8c2da840b081e 0x10a436b802104da 0x12661cd814d0ac2 0x114451a8a430c89) (w 0x1264267856f0da6 0x8ec0a982ad0542 0x5342b084290042 0x192434f41538736)) (q (w 0x1b4c51a84e70afa 0x158421484cf0ade 0x13160b783c08933 0x19f42a686330f15) (w 0x1fbc13281c3031a 0x104435e80c10b76 0x54c06288610b6a 0xa6c24c839b07b6))))))) (q (q (q (q (q (q (w 0x5342b08429095e 0x10a426784948933 0x23c2d4814d0db6 0x12bc46d86cf16ba) (w 0x2acc1f986d10042 0x1b441ec83da892b 0x12541edcab307e6 0x50c12c86bc89bb)) (q (w 0x125436484dd0db6 0xfcc36886c108de 0x147c55641439566 0x5bc262831b08fe) (w 0x1b4c2358a351542 0x1b445ae84af0286 0x54a0a1cab307e6 0x12bc46d86cf07b2))) (q (q (w 0x54e55983f30da2 0x2cd417781eb00a1 0x1a8401980d90c26 0xb2c54b83e307a2) (w 0xe342d4814d0d92 0x31411d81530db6 0x1b3c1f986d10286 0x121c46d8b5d1566)) (q (w 0x12bc010826d0ec6 0xa9c48080338dae 0x15345af4051895e 0x3042dd8265031a) (w 0xa6c15586db0d7a 0x314480803307b6 0x14617584af00a2 0x16a436884990db5)))) (q (q (q (w 0x1b2436785ab0b3e 0x240446d8b5d0066 0x27e2019c4af00a2 0x39c2464051800a) (w 0x50e019873e81b3 0x54e3df8a671339 0x1cfc01985870d85 0xcc36141eb8066)) (q (w 0xbbe2818a6a84b3 0xcc01082c90e6d 0x73c531438d83d6 0x50c5bc8748839f) (w 0xf7a1e8c03304b2 0x25449140d981b2 0x50c1fc81eb046e 0x2d24080409584b2))) (q (q (w 0x15844ab86930c16 0x1d041538187013a 0xfe44ad8095018a 0xe340a1802107a2) (w 0x53204ac03304b2 0x9640a1809511e2 0x25601981eb0e6e 0x295c05487550615)) (q (w 0x50e1da89e3054a 0x36606c80e307bd 0x50a0c3c0330e6d 0xfc438e80970812) (w 0x50c39087488287 0xfc438e8033085a 0xcc3a080950042 0x5320a1c3f112b6))))) (q (q (q (q (w 0x23da0a1c1431126 0x61a0f5c9111656 0x1b6401042598d02 0x1cf412c814d071b) (w 0x50e0c381430066 0x304132854f0991 0x50c3614187857a 0xedc33d40338066)) (q (w 0x22bc238814e8287 0xca12cc80b099e 0xd5a019c0950272 0x2e743bd40958012) (w 0xf4609c873686af 0x27f21eccab30c51 0xae4d880c30056 0x1cda1ecc71b07b2))) (q (q (w 0xf6e39f82098412 0x128c19085891045 0xed43d78a8f054a 0xe6c48c43df8006) (w 0x10a447087490dca 0x28540a685610e7a 0x12ac559820905d6 0x153c0bd4209894e)) (q (w 0x82439f43e393ae 0xf8c06082099566 0xc559855907be 0xf6a1efc4a707b2) (w 0x8243d788230b3e 0xc844eb80c11566 0xc1ef854b0786 0x156c2ac84a707b2)))) (q (q (q (w 0x2acc1df817a87b7 0xf644ad854f0006 0x826104855882f7 0x3041ec83db0666) (w 0x5ee2ad817b0796 0xf6c19982090ab5 0x5ec1e280c107b2 0x1cdc09e86e482f7)) (q (w 0x1de415586ec8413 0xf8c06082088667 0x256c2ac85ab0056 0x314559803302f6) (w 0x2acc10480328057 0x3c381417b883a 0x5ee4ce817a877f 0x61c19a8ab30e7e))) (q (q (w 0x61e55980330ab6 0x1cfa1abc3570065 0x5ec0c38ab307a2 0x61e099873e82f7) (w 0xae062817b0055 0x150a0bdc013077d 0x1de21dfc4730cae 0xaa1ecc77b07da)) (q (w 0xa3455243db82f2 0x1314550816f16ee 0xd5a146c46b094a 0xfcc38b80c511da) (w 0x3045ce43578056 0x45c1ab8b6b07bf 0xfcc25580330ef6 0x14ba08bc0c50056)))))) (q (q (q (q (q (w 0x163c1a3838103ba 0xd5c100821d09fe 0x45c2a683df04ca 0x1c5c06283db051a) (w 0x12ac01983e90ef6 0x45e01583f30f7e 0xa6c155831d0ddd 0xc04347895683bb)) (q (w 0x53c23a86350cae 0x1edc2328323099e 0x57c0b78b650052 0x1ea406a83070b76) (w 0x774010803307d2 0x144425785570b62 0xac1f9877b022e 0x1dec0198b9d018a))) (q (q (w 0x3141ef802b07e6 0xcc01583f30ef6 0xa601583f30e7e 0x16ec1eb818d12c9) (w 0x253434d873f0c6e 0x35453a814d086e 0x9942a680210066 0x31401480c1057a)) (q (w 0x53e257873e822f 0xc340154117822e 0x12320eec0c500ca 0x2d5406180af0326) (w 0x25d4100c0971782 0xa3604b827b11d6 0xac4209840d056d 0xdec34789570c9e)))) (q (q (q (w 0x11d43288657103a 0x8040e384650512 0x158404b826d0ec6 0xa8c3274201899e) (w 0x2dc2144c56112ae 0x1a3432a847508ca 0x3dc0268a490512 0x70c0f4818d0432)) (q (w 0xa340af81670402 0x1cfc0ee87b7099e 0x1bbc0a78a75029a 0x841368763022e) (w 0xa403287bf0f76 0x1ea2014c3cd018a 0xa6015802907d2 0xa601483f30055))) (q (q (w 0xa4015c1330065 0x19636c814c8053 0x109420585630b69 0xc94402839481ef) (w 0x5240194117884e 0x30606080c4829f 0x1cf204ac00f0129 0x10dc3ae41dd811e)) (q (w 0x2aa2100c7a903d3 0xca144c561158e 0x20fc4ed428d8262 0x225450184170836) (w 0x257c04b816312d6 0x9ea151c3b50662 0x6ec0c68219172a 0xac61f48baa84f7))))) (q (q (q (q (w 0x108c21f875d0299 0x8415883ed0546 0xa8e01580290066 0xa8c1f98ab30e79) (w 0xac40a787a88563 0x7740a6414f8546 0x1ea401080290eb2 0x53c3bc80330562)) (q (w 0x17e452a414f8546 0x158c1bc41dd8ae6 0x23c100814c8547 0x23bc38842018ef6) (w 0x144c44c42b18142 0xa9c25c8aab0512 0x53a144c56101aa 0x2a240a642b7871a))) (q (q (w 0x1d040cc87b68603 0x1b6418041998056 0x53c010877b0603 0x5e453f4307894e) (w 0xadc0a6859f011e 0x5e4098830682f3 0x5e6019802b0332 0x29540ee82a30be9)) (q (w 0x55e136876302ae 0x2d544dd817f1019 0x1dec047827b029a 0xa411d8251051a) (w 0x84019814f01aa 0x6660bc846f0a22 0xa40cc82a70401 0xcc0a78021079a)))) (q (q (q (w 0x53c010802b0602 0x66456281868333 0x2b1439f41998066 0xcac44842018056) (w 0x193c16a88bb10b6 0x2b7413a872301a6 0x17fc1bd88d30d1e 0x196432b83b10c16)) (q (w 0x11cc1df865b0ca2 0x35411d826d0ec6 0x77213dc561099e 0x1ba404e82a3855e) (w 0x9ec1898405078e 0x5342b082890f02 0x121c1f98027106a 0x53c01480330042))) (q (q (w 0x11942a58179099e 0x532013c2010332 0xa4010808f03d2 0xa61008033029e) (w 0x9c01481310ef5 0x5ea013c0330056 0x3f422e82710876 0x4bc354841d0053)) (q (w 0xfcc2d580330a22 0x9c257828d0e6e 0x23c09386e4811f 0x23e01384af0066) (w 0x19207ec0a10545 0x61c0a78021011e 0x860198027095e 0x8425584af0e91)))))))) (q (q (q (q (q (q (q (w 0xce15b814c804f 0x2a243df40658d7e 0x84013802b00ca 0x207c4dd40218066) (w 0x119c4e940279532 0xce20e83bc8057 0xb5c30586a115cd 0x2e243fe406592ce)) (q (w 0x159454680ee811f 0x9b437e83e908d2 0x2492077c4b101ea 0x16a417e414d8b52) (w 0x9cc0e48a76829f 0x53c16382db0192 0x18e43058623139e 0xcbc0c083d70c7a))) (q (q (w 0x53439e8a7b0652 0x12c43a087450e72 0x1bf429180210e86 0x152457740c98846) (w 0xfa439e88bf040a 0x24bc2ac82df0e7e 0x1d0c21180c90e6a 0x1d0428885a90042)) (q (w 0x152445f40c98962 0xb7c2cb8aef0846 0x31417986e4829b 0x8e412289430cce) (w 0x139c0cd85010916 0x8ac3a18467029a 0x1bf42d4802105be 0x1d042d48a31029b)))) (q (q (q (w 0xaf4062414f8962 0x1cd406680c882f3 0x281c3618ac3029e 0x1ec46540c98b52) (w 0x26ac280820d15de 0x5fc41282bf1286 0x8ec56e8275058e 0x1ee11980d50b52)) (q (w 0x1ec0c3c1eb0189 0x18f430581470d52 0xca42d486fd0ff6 0x1cfc39e80210e86) (w 0x24b203dc73f066a 0x1ee03d81998b52 0x1cd4040814d0e81 0x1b0a03dc73d00f6))) (q (q (w 0x1ee2d4807b150e 0x1b0c0a780ef0e69 0x1ec50380c91586 0x1b8c354407b8b52) (w 0xd43f882c70282 0x1d1439c873d0bee 0x1d0c03d874d0b52 0x2043a040358042)) (q (w 0x1cfc2d48925006a 0x230439a40358dca 0x1bf4492873d0db2 0xd403d874d0b52) (w 0x20fc1e140358332 0x6f2040c47700f7 0x2202064c0210876 0x22cc54c40ef858e))))) (q (q (q (q (w 0x133c269801a8283 0x147427682168037 0xfdc5da414d8a2a 0x98a0a7c92f0e7e) (w 0x28520b9c1730576 0xe6c0a04199829e 0x843a18409085a 0x24bc39f80350e92)) (q (w 0x84201ac1990e9a 0xef409986c3016a 0x24bc39f814f006a 0xd6497873f1026) (w 0x8cc43241418e96 0x6660f689b6829f 0x14e02980a301f5 0xc6c22d8143161d))) (q (q (w 0x95c20e80b5105a 0x4c435486e50d86 0x66e39f81350256 0x1cdc20e812b0dc9) (w 0x1d2c01a88a1037b 0x7261da80f5079a 0x1b9409581410e6d 0x3120a0c1c9016a)) (q (w 0xd41e8415d82ba 0x7a629980c48393 0x312059c0b30189 0x110c19b41eb8fda) (w 0x92406241ed869e 0x21fc2d284fc8403 0x83616080c4840b 0x3120b3c1670189)))) (q (q (q (w 0x99c062421184c6 0x8ce13280c48457 0x312124c2b50189 0x9ac06240bb8176) (w 0x9963f780c484c7 0x312053c0a70189 0x30c06240af815e 0x5b60b680c48187)) (q (w 0xb12122c2450189 0x91c062426784a2 0x9ae15c80c4848f 0x5f20b7c16f0189) (w 0x2364062417d84a2 0x9ee47680c484eb 0x31204cc2510131 0xa5c062428992de))) (q (q (w 0xa5e47980c4851b 0x312151c9170189 0x25d406242b5932a 0xae64bc80c4856f) (w 0x31215dc2511345 0x27dc06242bd8dfe 0xb1652d80c48583 0x31204dc09b0189)) (q (w 0x16fc06242f3957a 0xc1e42080c48603 0x3120cfc19f0189 0x1e6c062430d8ea2) (w 0xcc658d80c4863b 0x31219ac6150189 0x2cbc06240ab8156 0xd5e44680c4866f)))))) (q (q (q (q (q (w 0x3121bcc37d0189 0x12f4062437d90be 0xe3630880c48703 0x2ec21cac4d50189) (w 0x132406243bd84a2 0x2f605e80c4877f 0x3121e8c8610189 0x80c062417782ee)) (q (w 0x2e128800a8407 0x312052c0a50189 0x1e7c062425193fa 0xf7e4c180c487b7) (w 0x3121e0c3c10189 0x264c06240b7816e 0x3160b980c487c7 0x2eea0b9c3ef03d9))) (q (q (w 0x28407744059322 0x436203810c81df 0x1ee1f383b500f5 0x1caa203c2b90901) (w 0x202c048442587ea 0x12841eb409190da 0x109e40e88010cf2 0x110e2b484430b21)) (q (w 0x116e06e842b14f5 0x1fa2234c5a7140d 0x43c08f44719702 0x21fc1b38832821f) (w 0x21143574367887e 0xfe457244739676 0x2b2435744779212 0x274048866f0f1a)))) (q (q (q (w 0x124c15384cf08e6 0x2dcc3d8847707f2 0x22c47887b48123 0x843d68b730f62) (w 0x1eac39e80910ece 0x1cac19940918f66 0xbac1fc87130176 0xccc05d84728667)) (q (w 0x1eac1fc8b730f62 0x2463d980910e7a 0x244199c92f0ef1 0x178c39e40918f66) (w 0x2463d983f90122 0x11ce05a889713ad 0x1de404881390f51 0x124e07a89ee88ef))) (q (q (w 0xd3c1a583ab03f9 0xc05880670232 0x124c3d94005800a 0xe6c2088a088163) (w 0x2443d480b50dda 0x1eb4267859f0f6a 0x11dc2d487b10042 0x178c3d58a870f66)) (q (w 0x1ecc07a89ef0f66 0x3d44f785e28233 0x2a1c3d941fd8f66 0x282433a87f88757) (w 0x167c3da84e90736 0x1f843d884cf0756 0x7f43d584670162 0x1ea401087ad0232))))) (q (q (q (q (w 0x1cf423b87b30122 0x2c605981068123 0x2561dc83b70129 0x1eca08cc0af0455) (w 0xb6c2c941fd8856 0x2dd42d284608757 0x255430f8b2c88ef 0x107c4fa449387ce)) (q (w 0x225420e8208892b 0xd40e4873f0dfa 0x50436142098e96 0x1d2c0e4873f0412) (w 0x12ec2d384928283 0x50421e84390102 0x72439f83e9076a 0xfa42ad874b0042))) (q (q (w 0x2d343a040818e96 0x205c34d86610336 0x16742d3874d0e92 0x1cdc010874308ba) (w 0x1134040873d006a 0x6f20a0c74b07e6 0xd60a0874b006a 0x1d2c01a81c90e7d)) (q (w 0x724496873e806b 0xdfc3a441418e96 0x5042ce85a70e9a 0xd421181c90e7e) (w 0x843a180810e7a 0x1c9c4c340358e96 0x2062a383dd08b2 0x17220a0c0210ffd)))) (q (q (q (w 0x86401a419b83ea 0x7261a087b2837b 0x2ca20faca330f65 0xd2104c6a70042) (w 0x5544d94219977e 0xb3e167881a82ab 0xd402e80570f45 0x9141bc827e87bb)) (q (w 0x5ae0b580348927 0x1b3c368833d12fd 0x84492892f0daa 0xb7c36f82c70dba) (w 0x2d9c36d44998da6 0x16ac2d486d50da2 0x10b456d44a18042 0x16a436a86d10db6))) (q (q (w 0x1b742b080210b56 0xb7c36f86d30932 0x178c25089ee8933 0xd436f86dd15d2) (w 0xd224cc2df0932 0xcdc01a44a18966 0x6460c88034866f 0x128e24e8b7d093d)) (q (w 0x1fa2252c0610069 0x15fa253c7b3115a 0xe7458244ab90a6 0x12be2568034873b) (w 0x26a0cfc19f0069 0xc2c0bc8249021a 0xa341838ab5058a 0x2ec512409b8176))))))) (q (q (q (q (q (q (w 0x24ac0cf410d87d6 0xed4086809b10ae 0x26e04880bb07d6 0xd2086c16d0069) (w 0x59c01a416d836a 0x16602c8034836b 0xd2162c4b50069 0x5bc01a41938326)) (q (w 0x16b411082fe82df 0xb9e173871e8443 0x12ce05382010455 0x1e8a25ac3f10bc5) (w 0xa6225cc0e301ce 0x6ac01a4299848e 0x6360c680348357 0xd225dc5490465))) (q (q (w 0x178c01a44bd9596 0xe061228380898b 0x26c1e6830d01e5 0xfd401a8a250202) (w 0xcd401a409b833e 0x123405b892a81e7 0x2ad41ab80e101ca 0x9a04dc19f0136)) (q (w 0x26c080430d886e 0x1d204dc19f07ea 0x2dcc01a407590ea 0xcd63f08034833f) (w 0xd204dc0bb0135 0xcd43f34357896a 0x2241c3807c8993 0x16c0dd822902ca)))) (q (q (q (w 0x1f415d82f482cb 0x167c3e1407d913a 0x38c37d42298b56 0x1bc215dc3f10042) (w 0x1a64405888508e6 0x12d41da842d1532 0xfdc04d8b670122 0x24bc3db4387899e)) (q (w 0x23e412e4473899e 0x178c239425d8aea 0x1eda1c3c3f7070e 0x178c2d585150736) (w 0xf2c18989b9150e 0x16ac17f447387ee 0x145c1cd820f0dde 0x102423980b50a2a))) (q (q (w 0x15cc2b8829b055e 0x26c34386510cda 0x24f4487876888e7 0x10b421b82d70122) (w 0x20745738a990846 0x13a42b0838708e6 0x3a44748afe870f 0x10b61da83f70042)) (q (w 0x1ad21c3c3870069 0x24bc3dc81d1026e 0x192434844738042 0x11cc37988850822) (w 0x1ee404d842d0122 0x10b61c38021125e 0x10b43b685670135 0x2022239c3870042))))) (q (q (q (q (w 0x31c25ac2d70e16 0xfdc23986f306a2 0x10b43b6809b0476 0x822239c3870042) (w 0x1c3c04842098552 0x1db423987b9127a 0x8404d8387085a 0x16c09b86b68553)) (q (w 0x12d21c3c0e1091a 0x28941c3876f0476 0xd4405a80c7020e 0x26c41b812d0dea) (w 0x10921c3c2a907ee 0x3d40a94425816a 0x54e1548837070e 0xaa61fb8a150992))) (q (q (w 0x15da1c3c3f70989 0x23ea216c2af0822 0x10b437c8351018e 0x26c1948a870452) (w 0x1a3c1e680210fae 0xe1c3e684cf0c72 0xaa41fb8a1502a6 0xcfc05a8886885b)) (q (w 0x2a1c114839b10fa 0xaa401087d70652 0xfdc50a842d0c46 0x215c43b42a982a6) (w 0x21f2216c3b511d2 0x281c114887706a2 0x2441fb8a1502a6 0x10b457244738552)))) (q (q (q (w 0x28540a982a90122 0x54e239802107ee 0x1fa20d8c1b10069 0x15141dd42a98ace) (w 0x8121ddc4451496 0x66c573420587de 0x21d440e80d31226 0x102c337866d1016)) (q (w 0x119c5048515081e 0x13a41cd8561099e 0x10b62c088188337 0x9ea222c0210f59) (w 0x91458f827f0312 0x1ac313810e88e7 0xa62087c1bf041a 0x12ec0e3867d0126))) (q (q (w 0x11cc0c4810f04ca 0x2ac1bc849303d6 0x59c1e740938d7a 0x15c13f8871044a) (w 0x1a8c01a8093031e 0x8dc122812b026a 0x59c179409385d6 0x10c4cf410f848a)) (q (w 0x123433f834d0462 0x9fc070831d00c2 0x9140878871056a 0x2f409c82eb046e) (w 0x29c10140438126 0xbac18e8ab701c2 0xd40498043017a 0x5435682568087)))))) (q (q (q (q (q (w 0x10a030c0e101ca 0x4c435e40438262 0x4e401640938256 0x19ac5ce86d0814f) (w 0x5402d86a4817b 0x41c070812b026a 0xfd405d8101144a 0x2cc1fa8100802b)) (q (w 0x2dc030405b802a 0xbac07a823700b6 0x2cc49580150222 0x4e433f4015802a) (w 0x18609c826880b7 0x16c09c831d0e7d 0x16e00a80e501c2 0x1bbc05984a501fd))) (q (q (w 0x16c095813900c2 0x5243584015802a 0x52c368405b8d46 0x540534061828a) (w 0x845c086d48167 0x3ac05583da816f 0x1b6c05b86cf01da 0x4c436f80350e2a)) (q (w 0x44400a804316da 0x63c01a40b38166 0xcc414180ab016f 0x44400a8043048a) (w 0x1b72021c1310166 0x24a055c6f7027a 0x1f5a00ac0150086 0x10e3f387cd1372)))) (q (q (q (w 0x105c1fa84a905d1 0xd425b852a8127 0x123401085a70a1e 0xd1c3d1830b0382) (w 0x2ce2bc836f06ca 0xd439684b7123d 0xc2c05987310b42 0x6bc01a40b3891a)) (q (w 0x2ce059832081d7 0xfcc059862d0919 0xd2059c30b0e5a 0x12b424d410f896e) (w 0x51601a82e7046e 0x1a120b3c30b091a 0xc842908231028e 0x123425b81670382))) (q (q (w 0xc2c3968021006a 0x2ce059867f0af2 0x1cb40598acb0e61 0x2ce185848d006a) (w 0x56457485270e31 0x2cc258847f0616 0xd44e18311091a 0x3d40a240b38f46)) (q (w 0x5660108b6e828b 0x16a064c59d0191 0x84575405b80c2 0x2fe05f826080c3) (w 0x53a0b3c3470dcd 0xfbc1b3414f874e 0x6be01089f0831f 0x13e206cc09701b1))))) (q (q (q (q (w 0xc0b241bf8982 0x706153838c82cb 0xaca0f5c4f50bc1 0xb6c39942038042) (w 0x88e1118034841b 0xd2112c2270069 0x8b401a416982d2 0x8b61178034844f)) (q (w 0xd210ec21d0069 0x69c01a421b8436 0x6860d08034834f 0xd202fc05f0069) (w 0x15c01a405d80ba 0x68e0d1803480af 0xd20c4c1890069 0x5c401a418b8316))) (q (q (w 0x6a60d4803482e3 0xd20d6c1ad0069 0x5bc24040358366 0x8be11680348367) (w 0x155a118c191093d 0xa2c1334237821e 0x12340cf81de84c3 0xd4c1a4830f0166)) (q (w 0x3d43d1802105ce 0x67e15585368167 0x15520efc10f11b5 0x1e8c132c5a7021e) (w 0xfcc3d14269891a 0x16a411b426984d2 0x123431787a30533 0x2cc0a4867c8557)))) (q (q (q (w 0x9a6134867f0556 0x29b2155c3f304c9 0xde01b832900a6 0x28c07d801904b5) (w 0xace05b82688033 0x8436a81530efd 0x89410e81c6856b 0x68c52f826885cf)) (q (w 0x7620d1c05f00b2 0x25a2179c7b30652 0xed4224430b8322 0x15411380888623) (w 0x17f42eb80fb009a 0xc7611d80d504b6 0x2d0446180490d15 0x2d6c36e43218462))) (q (q (w 0x16b425085348693 0x139c1d54353845a 0x1cb4129848b0fd2 0x97c14d82fe86cf) (w 0xd9c33385ff013a 0x97e23285450f66 0xde63ea85a508e1 0xe3635c8055124d)) (q (w 0x97c332822711a6 0x271c0b5837906ce 0xa1c242854508ca 0xfd436e834b068e) (w 0xc443d987d50652 0xd4c3f2841b0636 0xe9e1f9837106d6 0xd9c35c80550c49))))))))) (q (q (q (q (q (q (q (q (w 0x15141948223044e 0x4ec35c43ab88ca 0x1c403783cf8dee 0x271c1d5825f00df) (w 0xc443d983f50dba 0xd4c3f2841b0636 0x1c61f9837106d6 0x117c17e82db0895)) (q (w 0x1c424181a702d6 0x1f54396834b068e 0xdac20d831b0622 0x1c61d383f306e2) (w 0xdac1a98b810fc9 0xc443d987d506e2 0x16943f4841b0636 0x1b72038c3f300e2))) (q (q (w 0x108c179406f80de 0xd9c332863b08be 0x258c232806f06f2 0x1f94038815f0906) (w 0x1b741b8836b06a6 0xc443d987d507ea 0x1be1f9841b0636 0xee41e480ad00f9)) (q (w 0x21402e805704d2 0xd1c11383a50112 0x2342038c41b0636 0x1fa421184e705b6) (w 0x33c3fe81d9118e 0x1f640083290e5a 0x94c3f4425f8faa 0x115c22a846513e2)))) (q (q (q (w 0x5ac1b9848312c6 0x187443a825f09be 0xca41a38511071a 0x136c1a9416b8faa) (w 0x15c043425f8746 0x6f4039826900ee 0x2943628179015e 0x153415b82b9018a)) (q (w 0xdcc037816f0906 0xfcc396831b0836 0x2d841b5816a80df 0xfd436e834b00de) (w 0x106c18d83110f66 0x1be1f9825f0fca 0xca41c6807d0c39 0x2bc1e440738faa))) (q (q (w 0x17402b82690772 0x1cc11380710112 0x1bc1b481e509be 0xc443d9825f0fca) (w 0xfd436e841b0636 0xfd41a4406f87e6 0x1e0a037c06f07e6 0x9441e4407189d6)) (q (w 0x1a1c400893a80e7 0x1f605b827e80ef 0xe604480390109 0x186c1918319128d) (w 0xc40c985bd093e 0xf241d783b9061e 0x27407c80a3013e 0x2cc41bb85cc8063))))) (q (q (q (q (w 0x19cc34982130ac6 0x4f4153815703ba 0x96c3c385fb0bfe 0x1f7411d8031063a) (w 0x1f943d087b30e5a 0x1e1c0418b7a8063 0xc84461803f008a 0x5c401887710462)) (q (w 0x13340f284df02be 0xa1c5db81b30902 0x11bc1ac8347024a 0xd2c0b3872d0636) (w 0x113436e806f08d6 0xfd420d831b0622 0x134c3e8403187e6 0x19042f88415042e))) (q (q (w 0x1dc2022c5ef0b82 0x16ac2d287b30682 0x49457c825c80df 0x15cc3e584cd08d6) (w 0x11fa041c5611376 0x12fa062c46b024a 0x17c0834157881a 0x5ae054810082cf)) (q (w 0x9a20eec05f15e1 0x796265810501ca 0x9a20b5c0e102d5 0x5ac0ee81e500b2) (w 0xb1c2a6858282d7 0x2e9406382850506 0x84e40e88010322 0xa1456c8a8f1439)))) (q (q (q (w 0x5a40d5425d81d2 0x97e02c8a2082d3 0x9a215bc0a904d1 0x156218cc0e501c2) (w 0xf8402582850b1a 0x12e01080e91432 0xc7605388930ef5 0x1f021a0c2c511b5)) (q (w 0x153c1df431d863a 0xf2a0e0c29b0382 0xe721a3c41f0636 0xd2612c86b10cde) (w 0x4121a5c10d07bd 0x2dc45341a38346 0x5c4431435381ca 0xb9a0b8c12508d6))) (q (q (w 0xb9e57180350496 0x8aa146c31f0519 0x2b940f2436782de 0xdce1da8a1c86e3) (w 0xfe01d803f1459 0xaf615e820106cd 0xd220d1c1a31201 0x125c0e884cf054e)) (q (w 0x38457d82690696 0x43c3df81a301ca 0x1dec26287b71202 0x180c37540e182a6) (w 0x275a072c2a704b2 0x9644c68635175a 0xf3448080e50382 0x3843b481530ef6)))))) (q (q (q (q (q (w 0x31c01087b908de 0x38405a849681c3 0x2402070c1530ef6 0x38607087bf021e) (w 0x404082805915f5 0x38426287b681cb 0x7e40d840e181ca 0xfdc07040e582da)) (q (w 0x68e112816c81c3 0xd2070c0e10f81 0x7460c881c1895e 0x5a2034c06902c9) (w 0x5d4134822300be 0x6442a6854f049a 0x8fa0b2c30b06a6 0x70c2a4854d0712))) (q (q (w 0xc2c1a981910376 0x9a20b2c2df02ca 0x16402f81a90966 0x13640b0847482d3) (w 0x71c0da816c82c3 0x8320bac18b007a 0x3640bd83ad00d2 0x8141f7887f031e)) (q (w 0x71a0d4c43f012e 0xbec2b585050446 0x58a0e1c5950b2e 0x58e21f83e704aa) (w 0xde397803707ad 0x7e6177819702f5 0x92c0e3822305f9 0xb7c04b830b0e0e)))) (q (q (q (w 0x4c0078268812f 0x8140b980098012 0x1104004400f831e 0x187c14582670126) (w 0x5143de82ff05fa 0x4e11683f50136 0x22049c1750359 0x8b411a852d073e)) (q (w 0x51627d8643095e 0x220b9c3f508c1 0xfd40b541758c3e 0x25540ad817482d7) (w 0x17c134415b87ce 0x15c0d5417580b2 0x3843d4418f816e 0x1b403c817a81c3))) (q (q (w 0x5ea03cc039010e 0x21e03c83a50742 0x6aa0bdc1b50345 0xbd20d1c27d03f6) (w 0x6f45dd4205844e 0x384368420d85fa 0x8d61d18008844b 0x8c6185854d0461)) (q (w 0xa1411880490945 0xc2c2a6819105be 0x110c1dd80088463 0x6a211fc4fb0b46) (w 0xd20d4c5a5028a 0x92e257821d031a 0x13ec257852d047d 0x59211fc22d0b46))))) (q (q (q (q (w 0x59616f819103a6 0xb4c06f85b714d9 0x1d8404d86c683a7 0x96604d86d284ab) (w 0x1df2133c2a10c19 0x174246425984b2 0x1284075427d80ae 0x3413440eb82de)) (q (w 0x58a003c011000e 0x424046400d8b4a 0x10401d89048023 0x2362d2875a8083) (w 0x41c059c0b90165 0xfac0d284a515fa 0x42642381948173 0xed41f580bb06d9))) (q (q (w 0x4e409686e882c7 0xb9c4238174834b 0xa2e00384af0322 0x1b74173c0b51141) (w 0xd261da86f7079a 0xd221a9ca571399 0xd2620484110292 0x278c05a844d014d)) (q (w 0xd9c17581a486cf 0x155a1a4c3490812 0x197436f4367858a 0xdde09886d286db) (w 0x1b6a0a0c1410469 0x4c436a42358262 0xa9c1bb8235004e 0x4c41b643778846)))) (q (q (q (w 0x10e421f883f06ee 0xa944f1802d087a 0x1c0888021112a 0x13f404081ae805b) (w 0x1674064843f08b2 0x2a6c0ef802c8103 0x22016c3490812 0x202064c3a1074a)) (q (w 0xdca040c3ed0042 0x278c52b800b077a 0x2e01083b507d2 0x20422c86310281) (w 0x2061f6859d087e 0xb601684090015 0x2a413481751441 0xfc41da89e314ae))) (q (q (w 0xb6204802d0283 0x19c13441af96da 0x21e13e802f010e 0x21c044806d0011) (w 0xb9a036c27d16c2 0x6bc07a83cd076a 0x4ac37b40878812 0xb60168087035f)) (q (w 0x1b4a043c4e90955 0x1314268419b8336 0x225415283e914ae 0x1c2bc8409076a) (w 0x6164df818485cf 0xa142a48b990b25 0xe6c44442818502 0x2a3c0d584cf0ca6))))))) (q (q (q (q (q (q (w 0x43e68043007e 0xcd426285c50fce 0x278c00588930626 0x841da82a507d2) (w 0xb420481330d92 0x224c3e1400b85ce 0xb4173800b0ef6 0x6443ef87d48017)) (q (w 0x139c101403f82fe 0xb9e09986dc8087 0x2e00583358f82 0x2240c48529045d) (w 0x2e84033805d1286 0x176003822d043e 0x152033c2bf0239 0x1ea044c04d029e))) (q (q (w 0x1b7203dc439087a 0x171208ec6f7024e 0xf9c1da83c51516 0xf9c1da8352829f) (w 0x8be204814e843f 0x5543ea81910211 0x1dc44a083e10646 0x1ec05f87cb0eba)) (q (w 0x8bc211843d0872 0x158420483b507ce 0x1fa436e811d0fca 0x1c0ff41098016) (w 0x16941f3845c83ff 0x1e1c2048109087e 0x2d2a084c00b005a 0x16b40ad422f800e)))) (q (q (q (w 0xb43c3800b02b7 0x49c37b41098212 0x253c1118b408693 0x24f40844353800e) (w 0x102444a436d8016 0x34c0c24377800e 0x133c0aa898b1236 0x198448984c50efa)) (q (w 0x1a6434d80651016 0x15841bb84231532 0x1b243bf878509d2 0xb41b687890f02) (w 0x42404083ed0042 0xfb413284090016 0x5d2005c00b0212 0x2c083810101c6))) (q (q (w 0x1bdc11e80b5005b 0x3d41e687c10822 0x77415b40818016 0xfbc01683ef04be) (w 0x502016c00b0102 0x2e005802d0812 0x2952016c13f0ded 0x106400440819106)) (q (w 0xab42f54101883e 0x5243c341098542 0x1ee03d814e830b 0x1f2c3278a830d25) (w 0xcd420e86dd00f6 0x1f520a7c00b0fca 0x2a6405f8847032a 0x108c21e8439007e))))) (q (q (q (q (w 0xf9c1da87e5043e 0x1dc201fc81d083a 0x193c343803f029e 0x1f94005807b0f96) (w 0xfe08e8335083a 0xfc3f4843f0119 0x1e1c08e833507ce 0x1ee00382da807f)) (q (w 0x9ea046c007038d 0x1c36240bf800e 0x53e0038942823b 0x22e20cac00710e1) (w 0x1c18741c7800e 0x996003834c843f 0x2b4a13dc0070581 0x1c5a042b7800e))) (q (q (w 0x5de00381768583 0x7ea14ac0070529 0x1c44a41fb800e 0x61e003818685b7) (w 0x1012187c0070849 0x1c190434d800e 0x836003820c8643 0x1ef20e1c0070385)) (q (w 0x1c0d1436d800e 0x24e00380928347 0x592079c00701e5 0x56c19a4007800e) (w 0x14c201fc787007e 0x78c01c80850416 0x71c17e82c103c2 0xfa01cc5ad0752)))) (q (q (q (w 0x54425c403f96da 0x8f41da837303da 0x2e2042c3cd01ea 0x3d41e6823d04be) (w 0x8f205cc7c1007e 0x54601f80f5079a 0x286c011805903c9 0xb5c3b8402381d2)) (q (w 0x207457382c704ba 0x1fa42b085750d0e 0xfbc00587d5001e 0x77406c400f807e) (w 0x20741f787f30846 0x1fa42b085750d0e 0xfc157800b0352 0x3640b5877081b3))) (q (q (w 0x1e1c15787e5001e 0x1bdc05c812b007e 0x207416685de801f 0x1bda05cc5610d0e) (w 0x3663b887c10ace 0x3d411e825f0109 0x3643f4803f079a 0x1bdc11f82a8810b)) (q (w 0x2143e08787001e 0x8f401140858ee2 0xa2c01f80f5079a 0x8e007803f010a) (w 0xbf417f82e904c1 0x8a042c5ad045a 0x6bc007878702b6 0x12e40ba8ae4801f)))))) (q (q (q (q (q (w 0x544011c35101c6 0xdb2007c03f001e 0x52c35c403f8b46 0xfa400740d9894a) (w 0x52e2cf836681c7 0x1b5436d819b0dbd 0x131409983030dae 0x546071800f0042)) (q (w 0x59600780e30989 0x63c2e2812b0d79 0x57c10786a30d8e 0x293c4f2878d168a) (w 0x17fc32a8673013a 0x1a4c346868f078e 0x1b240158b310626 0x1b4c26783b51126))) (q (q (w 0x1b5436d839b02ca 0x8400581510266 0x28220a8c0e3001e 0x13a4267864f0922) (w 0x1ee43e187b702cb 0x1e240b2877e8337 0x24f40cd41a98efa 0x4c40d4419b8042)) (q (w 0x66e01084c50336 0x1b2415380b91179 0x1b5436886df127a 0x1e1205cc0210336) (w 0x1b6c3df893d0262 0x2b3c18e40b98172 0x2c07181510172 0x54c43340b9801e)))) (q (q (q (w 0x412071c00f0172 0x2b94027410587e2 0xaec0ba810501ce 0x1b2c025404f87e2) (w 0x12e1da83f101d2 0x54c02781390f09 0x2745a28768809f 0x1a4c2e3804b0bfe)) (q (w 0x133c0158b310626 0x1ee43df877b0f6e 0x8400580e3009e 0x2e4007835702a6) (w 0x18414a81068017 0x24b40a08453151a 0xae15d817507e2 0x2e05c800f0016))) (q (q (w 0x12e13280e714dd 0x2e00781df0015 0x3e0d6819d02d9 0x275c4ef80510d95) (w 0x841f481ed076a 0x14600581c8809f 0x1d619484e900e9 0x12740dd85070641)) (q (w 0x11ac092819116aa 0x2e45c087d48173 0x1f943f4800b0f66 0x34c4de81ce81c7) (w 0x1944336869d12ae 0xff421986630d0e 0xdfc5a6846700ea 0x80a03ac4cf0ac2))))) (q (q (q (q (w 0x153412680f10092 0xb1c273827f050a 0x18ec34f87f1107a 0x17443288053060a) (w 0x1f7406784370426 0x1fa436e800b0f66 0x1f540c887cb0fca 0x1dc407187cb00ea)) (q (w 0x1f943ee87a100a2 0x2c3c387b30fd2 0xd6c5cb889080a3 0xd6c3fc40d386c6) (w 0x10cc0aa40e386be 0x210a073c561065a 0x38a078cadd0c0a 0xc435340e386c6))) (q (q (w 0x2db402841058412 0x50605c877080a3 0x14a0a8c57b15ba 0x176421b89dd019e) (w 0x1f743d088010d26 0x1442ba868706f6 0x1ecc36e87e90ac2 0x14520aac7e50016)) (q (w 0xe64269878702a2 0x2c3d987e90fca 0x1dc406a842682a3 0x1fa43d981250172) (w 0x182c3c381510337 0x1a3c33986870d26 0x2c3f485610aea 0x22ac56f41518f96)))) (q (q (q (w 0x1b743ea815502a2 0x1a3432a86871002 0x1443f485610aea 0x54600587b30fca) (w 0x269416884f101e1 0x3c615682a10866 0x13bc0848ab90aa1 0x174416882d500a6)) (q (w 0x354078819b085a 0x1f743d080b90ee2 0x1fa42b087e50f66 0xab400587d50f0e) (w 0x2e60a886dd0f96 0x20741bd86730539 0x133c48686870d1e 0x1ecc3ee87a10172))) (q (q (w 0x1fa42b087e500a2 0x54415682a10016 0x1ecc21b819a8173 0x1a1c3ea87e90016) (w 0x1fa42b084d30ae2 0x55602886dd0fca 0x25c44de8a470371 0x19cc0aa87cb062a)) (q (w 0x1a34347881d113e 0x134c1cc85710d0e 0x1f9402887dd0172 0x1b743c387e90ac2) (w 0x2e60a882ad0542 0x1de00580770f65 0xb5431a83090211 0x8ec06a842d1752)))))))) (q (q (q (q (q (q (w 0x5041d8842f0ac2 0x1dc32785750f96 0x1f9402886dd0fba 0x1fa43ea87870ac2) (w 0x1de00587b30172 0x1dc0058b810f65 0x261203bc7e50fd2 0x1fa40288077054e)) (q (w 0x53a028c00b0f66 0x16940e185970a0a 0x133c07e86f700ef 0x26bc2a381050f96) (w 0x169417781970b2a 0x2b74163844f0f82 0x1dc406a87d50fca 0x2e6211800b0f66))) (q (q (w 0x1f743d084350b99 0x180c4368711089e 0x1ecc3b8823b0172 0x1ac5c840b98016) (w 0xafc04e811f01fb 0x416163807b1072 0x104c3e086f700ee 0x1f5421180b9081e)) (q (w 0x2c3d987710812 0x175c0cc80368173 0x201c4008af50ce6 0x20e42fa85fb0bfa) (w 0x239a01bc0d514aa 0x37e19580df1006 0xcec1a280f9022d 0x2741e5831301be)))) (q (q (q (w 0xfec1cd80d5006e 0x1f943ee87a1089a 0x1ecc36e87710812 0x269c19d40df8016) (w 0xe5c32083d7006e 0x49c2e68415064a 0x1dc406a87dd0f42 0x37c01bc00b0f66)) (q (w 0x285a06fc6dd0fca 0x1a1c30485730c76 0x7e4163888f15ba 0xd8c20787c10b4a) (w 0x14405c80df06b2 0x1dc406a87d50f0e 0x2e600587b30dba 0x145428e81ef0089))) (q (q (w 0x181c3398045825e 0x1f740e182c715ba 0xe4c00587b30fca 0x1e1c3e085a51606) (w 0x1ecc21584230dee 0x1dc43ea86dd00a2 0xab4150829b0016 0x37e05c82af0ade)) (q (w 0x175c31d80190715 0x3e6301860910da 0x18fc56e82d30b81 0x35411d841501f2) (w 0x223c336804481f3 0xd641ad81f9058e 0x4cc3e085a501f2 0xa84156856f01be))))) (q (q (q (q (w 0x1e843b880b9055e 0x1443f287b30fba 0x1f5436e800b0f0e 0x37e00581fc8173) (w 0xc4c45a80490085 0xf141e187cb0b8a 0x15342a78125050a 0x1f940c8830b0462)) (q (w 0x10441fd86f705be 0x1f94005844d0736 0x25a021c0510812 0x10c024c7c10b4a) (w 0x1ae2021c78700a2 0x14416f8205028e 0x1f0204bc29b0dba 0xabc37b809703fe))) (q (q (w 0x1f543c380b90086 0xc41a3404380a2 0x29544ab809d0f96 0x6fc1078516812f) (w 0xa6c150856f05f6 0xb1c0f881f9012e 0x202c3398add1226 0x18d431c860b0bfe)) (q (w 0x35445b83d30c7a 0x2c3d987710476 0x16943ea85790fca 0xffc3e086f703fe) (w 0x102c206856307fa 0x1b743c380430686 0x65c064404380a2 0x20e402a82c708be)))) (q (q (q (w 0x35411d80a10562 0x1eca02ac00b0f66 0x1dc04bc00b020a 0x11ea02ac0550dee) (w 0x3bc37b40a18062 0x1ecc23e841d05de 0x18d450b40b98016 0x20606a85c30102)) (q (w 0x1a3440086550609 0x133c2bb80ef8d0e 0x27405180a10f96 0x1542118b750102) (w 0x1f7419a85a50172 0x1f543c380510fca 0x1b743b880d50086 0x1eca02ac00b0f66))) (q (q (w 0x1382040c00b16ae 0xedc04c81e714a6 0x1ac033815f0ad2 0x1ae412d80c9074a) (w 0x88c301812f10da 0x1dc163807b15ba 0x2c3d987710476 0x1ea033c41d0dc2)) (q (w 0x47c1b581f901fa 0x19e3708067013a 0x108c04085a5083a 0xa6c36e878700a2) (w 0x74a03bc2af0dee 0x20044478af500a6 0x35432686450bb2 0x2b4113806c8103)))))) (q (q (q (q (q (w 0x10ec5ba8b91092a 0x107403380510dba 0x20448587c10b4a 0x1443f287a100ee) (w 0x1dc402187d50f0e 0xa6c00587b30dba 0x10e02a82af0dee 0x1f5402882e70091)) (q (w 0x130a021c7870086 0x2ce406940498c76 0x49c37b85cd012e 0x1f042d287dd0f42) (w 0x188402240558812 0x15bc2e6835b1122 0x15415782a1055a 0x1f743d083fd086a))) (q (q (w 0x2c3d983290f0e 0x10c3b880df0846 0x11636e87e500a2 0x1a1c13384bf0aed) (w 0x25c2cb84e7118e 0x10d409386f7083a 0x60406a87a10862 0x2c3d98329091e)) (q (w 0x37c3e085a50846 0x1b743f280430ee2 0x156022878700a2 0x2a8c17d82270759) (w 0x1824343804880cf 0x19c1638add0e52 0x10d42f384bf06b2 0x1bdc2f68b030862)))) (q (q (q (w 0xa6c15782a1055a 0x1f042d2804500aa 0x1f743d0842301be 0x60406a878700a2) (w 0x2c3d98329091e 0x1dc402187e50dba 0x22442008036808b 0x27c00e85770ae6)) (q (w 0x169417d829b14aa 0xb1c11381330f82 0x202c3118add071a 0x18d431c860b0bfe) (w 0x1e8402281f50c7a 0x8ec194878700a2 0x2c3d9832f01aa 0x1f9402186dd0ee2))) (q (q (w 0x1b740ff8348803b 0x743c38051066a 0xde1138034803b 0x1ae200ecb6d0039) (w 0x1f94107821500da 0x1ca44628a548087 0x3ec2e985d110da 0x58416780d0808b)) (q (w 0x182c32980a3013e 0x18d40c0804508ce 0x233c04487cb0c7a 0x108c5ba803105e6) (w 0x1e8420e8b0307aa 0x1fa411d85ad0fba 0x49c37b83291192 0x1e1c00587b3019e))))) (q (q (q (q (w 0x1b7409786b90752 0xc600e82e70f82 0x1dc41178039079d 0x1f0436e87d50062) (w 0x743c3822d05ce 0x6dc0fb810a8063 0x35c2ed866909ee 0x14c49d872f0b0a)) (q (w 0x17442ee863b0d42 0xc9444786090c16 0x232409382d712ce 0x11621b8561019e) (w 0x94031803b0f2d 0x6440e88039035a 0x12bc3f480450ee2 0x8b40188487028a))) (q (q (w 0x144436e800b0f66 0xb9c3e0801d0b5a 0x15ca00ecb6d0f0e 0x962b088bd14ca) (w 0x26ea018c6cd01fd 0x5c0b887cb01de 0x1a2444240178fba 0x49401b40398822)) (q (w 0x9e43e586b902fe 0x1d5c30584cf026e 0x1f543f982d70d42 0x1ecc11d842916ce) (w 0x12944b040378016 0xde00e8037008b 0x1dc436683530699 0x5c01c86f7006e)))) (q (q (q (w 0x10a45b385af0faa 0x2c3d9801d0af2 0x186200bc7e5089a 0x147428d801b09d6) (w 0x16642848040806f 0x7541e483b9043e 0x2541c180788073 0xf241db83b9043e)) (q (w 0xbd40a78039088e 0x7405a80ff0016 0xbc449c807a8073 0x10400280388083) (w 0x83c03f836d0d72 0x104437b80b5006e 0xc4c0268409081e 0x1914579833f08a2))) (q (q (w 0x18e440086230ce6 0x1e843ea832903ea 0x5c3f4801d0fba 0x1f941cd844d0722) (w 0x15d2002c00b0f66 0x19144058801142e 0x5f201bc90b0c8e 0x6340d58035024a)) (w 0x89c102814f057e 0xdc20886f712c2 0xe600587b30fca 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17047003262),(2,5030631862444826755625344259498006),(3,1148544911525994649),(4,14631420108),(5,1761333),(6,1148544363917926593),(7,8560325178182897877156),(8,130869577650027682011971603),(9,77380661380305077260435609),(10,12281454644),(11,614090802155740717035351875606),(12,93097618525725993520513029),(13,12102523340762456391750),(14,16644243509),(15,15385039450175134900229),(16,2040039),(17,1117011469273374873),(18,7707630118197689647706457076367388),(19,4685981958111746572348),(20,77380661375801479445282961),(21,136904298913945),(22,136349911621657),(23,932341889620869256),(24,9150409303414319153284),(25,123709554925715),(26,127555161342088),(27,34155733495852522185130006),(28,2765619114075414724276627784609520167174971414),(31,1148550409084076189),(33,614090803336742198309974188081),(34,136349710622817),(37,65289927305011402011459716),(39,77078208505920241999741076),(43,9731907719),(44,10268778631),(45,123155504037953),(46,72845898068469183912484997),(47,10268778629),(48,136904097587406),(50,4685981958108659228697),(52,869289846107152517),(55,1157548813655220406),(56,1657386792527913039),(57,990899681168097332),(58,30408666549406103568018351484819750965),(61,140200686117036),(62,104465887019143),(65,517280378028273759018942774414242744803378),(66,76775681889588511843254325),(67,38387896287284599861149758),(69,4685981958109330333749),(70,12483674284),(71,572013783363887129),(72,14362550358),(73,8560127016499953066036),(77,12953264180),(82,125906027847732),(83,15033630785),(85,136349912072257),(87,10000425012),(88,972863841443577908),(89,84122639941766),(91,12282290311),(93,10268876852),(94,123155772538945),(95,103915527053364),(96,10537312308),(97,10000310324),(98,129757876101284),(101,2150158273491163044391430960373764),(104,3456759802610970293228846808983953707041439748),(108,1116976829422116929),(109,13208377720165559361615),(111,136345952182325),(112,123159664861280),(113,4169459612149284053069),(114,8560325178182092259462),(115,4685981958111746515023),(117,8892362064610836152372),(120,1416251145350740829590989792448886636894658585),(121,106115557154868),(123,486442092177580112),(128,14832746653),(134,11074052148),(135,16712081641),(140,97867541930036),(142,106115557081140),(146,15638257893),(161,120411020042388),(165,140204444524737),(166,7464679435843839591967668968980496),(167,106115557081245),(169,16711688345),(171,279807395538526155540900724765),(172,1157562001888428096),(173,132506252402881),(174,123709487816756),(176,1603336999258202157),(177,118211258556468),(178,572019281996062812),(179,118757524668549),(180,128103373414452),(181,15100993689),(182,127555161325704),(183,15369281588),(184,15504023685),(185,1153045214564843673),(186,10268852361),(187,1031430430359216180),(188,106115556941876),(189,1085495065156059188),(194,136352327540761),(195,1153061705292587060),(196,12282355879),(197,11745419399),(199,824255499839086727),(200,15503646887),(201,15503515783),(202,140200551833772),(207,38386973855493774786355229),(208,15637815463),(209,7047507517102942773384),(210,12886179937),(211,15637815461),(212,76775276074729134728380480),(213,96768164659336),(214,127555161342116),(215,16644276289),(216,127554490237064),(217,1044961022799544372),(218,11611185204),(222,12953460911),(224,1085494515601817736),(226,17114800353),(229,1657386790648389669),(230,1711563578248929325),(232,1085494516071661704),(236,1540282755446259737),(239,16712081623),(244,53802659718060205822148660),(245,4686022490508392587311),(249,38387195238940657437827097),(250,12618689956779578343446),(253,12819341489),(256,12013690932),(258,106115624304785),(262,140750441922717),(264,103366039732276),(265,15238051037011849756759),(268,136905372737751),(269,11879702673),(270,16174686383),(272,1085491218207965359),(273,12953460909),(274,123159664394264),(275,12953460881),(276,1157562006384918624),(277,97867541938228),(278,16174817457),(281,103366039601204),(282,131951596798017),(283,17181909233),(289,15827698258648691277843),(290,12282388532),(291,12550823988),(292,106115557187636),(293,132506654728328),(295,864776896872185881),(296,116009483796532),(297,13208440776058034995287),(298,819690320177823768),(299,123708212748441),(300,1026875694917255192),(305,103365100077108),(308,9798992004),(309,103916399468596),(311,124825649622825273462874167),(312,1153045214430691535),(314,103366375276596),(317,97868213100596),(318,131951194415241),(320,633902377990588229915568955542),(323,8707908163813708087502),(324,972892981387534388),(326,1031442522436575284),(328,1540284404982276118),(331,97868145918004),(332,16712081601),(335,2576128491667288936085707815362606),(337,7084410009700300652596),(338,136903963369668),(341,16712081633),(345,100616522317956),(346,136896043286552),(347,1153027619291512989),(348,124805576818740),(350,118757189115956),(352,106115691372716),(354,16712016101),(359,1396163717200535605),(364,1143996227424518168),(365,136904097628375),(366,4685936919365754150934),(369,106113879220276),(371,16644243553),(374,13245334264205454123073),(384,84672462872628),(385,548888),(387,120960708714548),(390,4685981958111746515004),(391,15100780697),(392,123709823836356),(396,100615582834820),(403,1612350795918622799),(407,463918594066161671),(408,1144014920733589556),(409,1121520016635379776),(411,125906699345972),(413,15089733919008555704326),(414,115759333165021759170863128),(416,16711983319),(418,15053020595190753755202),(420,16644276249),(421,100615582687284),(425,1153027620298219677),(426,572017632728588375),(430,14021110830164813267021),(432,208915397189701),(435,17181909221),(440,118759537975432),(442,913633905058179415021413646340),(446,103364630306868),(447,572019281996005463),(448,103366375186484),(451,16711983257),(458,127558717841460),(462,1657386792527601681),(480,8560320693825529217076),(487,136349912006681),(488,12617670708),(492,9187455935386055524416),(494,136349240926345),(497,990910679371456564),(498,67964530076134675750636250732641624093),(515,8560320682279046381620),(528,123160135065756),(546,136903559790678),(557,3800484196078684921894),(564,1121528813467656345),(566,15436906723),(571,77078171598921847199596737),(572,1603343596529418276),(574,136354543149262),(583,3800421130838347137049),(588,869299743725125656),(592,16175145189),(594,10268844169),(595,9372063008610239520862),(596,9408852908469007352001),(599,16175145191),(601,90170222338100),(606,17114800369),(607,34156176199688194714189870),(610,16711983320),(611,4685981958111746310204),(616,9371972933319761895556),(619,195719848542285),(625,131957301805228),(645,314467903545020870261696086040),(732,104465886683271),(734,1842008532686258180),(738,131951932645510),(742,262472305979671133941301526556),(743,14499618272979467206722),(746,1481698022776799240),(748,3547417),(754,12987079847173117673559),(756,1878068121400131634),(767,3547445),(768,2924887),(773,3547447),(780,11990861078954968186946),(785,3481929),(789,14610298737421724516418),(790,1121528813736173784),(793,1044962122310688903),(795,3449175),(797,3514711),(807,1711437684973281372),(809,3416421),(816,3449191),(817,3481959),(824,508962289807368240),(827,304567405914248757810381144108),(833,262469585527588075255755751428),(842,3137893),(843,6752192951792697843736),(870,1116993323170717828),(876,8523538487),(885,1396163717603188789),(896,38387896273771049448300582),(916,15237402456538739040278),(925,9408969986661927780404),(931,4685896380920317272089),(945,1491011),(972,1878063173933506628),(977,136349240836228),(995,4685981958111746375745),(1005,4685981958111746515009),(1009,103367843486942513972305945),(1016,210015244501054),(1019,1144036915261628622),(1024,3383639),(1027,3383607),(1028,210015244525623),(1029,3416445),(1032,1153061708313116883),(1034,1540300898462031959),(1035,210015244443713),(1038,3383679),(1040,572007736049909820),(1044,1612349146651205702),(1045,4685981957011630907447),(1047,34155954870293305429254226),(1049,9408852909568586088641),(1053,128105990357056),(1060,12886081561),(1064,227057674674231),(1066,3023207),(1075,9372067517708096954560),(1076,3121509),(1082,3383655),(1101,1540287703248683030),(1109,1603343596529541197),(1119,57430728741723228793978967),(1131,77380144857964065150337196),(1150,137454121574547),(1152,16712007833),(1153,136904768675993),(1154,72543814246061062355009672),(1155,1026939474309972100),(1157,1585329197751713884),(1158,1711434936194211932),(1170,17181909207),(1172,14093884496544566927454),(1173,123705326993544),(1174,17181909217),(1175,16711950529),(1176,136905372795105),(1181,188022595969049),(1182,136904298913985),(1189,118758464233607),(1190,210015244443703),(1195,1711434936194211900),(1200,16644178017),(1204,1148524020133937318),(1206,1080981565830127687),(1211,1896077570093490184),(1213,1022615853111144877463259627542),(1214,572007736049893431),(1215,210015244443710),(1220,131403921899695),(1221,1612349146651205670),(1222,117659959222405),(1223,100617260679231),(1238,1035913683047817277),(1244,1603343596663906372),(1245,1711437684973281340),(1248,1603340847884836932),(1255,1477236207812550661),(1259,1026939476390346884),(1260,16644276321),(1266,1657386792057962544),(1282,119859250946199),(1285,14647106643980540108804),(1286,140204444491992),(1290,140204444418241),(1309,33249260510085932839911446),(1318,4685981957011295182908),(1319,1603340847884836900),(1323,120960776290437),(1336,1144037465621504206),(1341,3800484194429417340950),(1342,999919528296767623),(1347,17181909145),(1353,1044962122311188519),(1355,14093884482798926438455),(1356,1720444884228038750),(1361,1153061706366836926),(1363,11437553318590417354774),(1366,131957301805245),(1391,1540300897388216345),(1395,1720444884228038718),(1398,279808000370424893023302664236),(1399,9408965514403885097150),(1401,1477237308465479748),(1408,14093884496544365289527),(1411,1441187619047645232),(1412,15237582618667923464254),(1419,208914457567291),(1424,9445881521098123124919),(1438,8117414155483945795731),(1446,13208440776058035019863),(1456,1117016417277452433),(1457,1116984526607818884),(1459,572019281996030039),(1460,4169419078103302979652),(1462,16644243521),(1466,1148554259522642124),(1469,136349106053145),(1472,69826572509271),(1474,1603372184301789285),(1489,72544035543912610829885504),(1497,1878091761571389541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x53c08f806b12c1 0x263401c82e100f6 0x1bdc05a840901fe 0x1f9400380370822) (w 0x11400e800b0f66 0x5c3f4801d000a 0x1b32002c78701be 0x202435c877100ba)) (q (w 0x1e31d869f026e 0x53c0c98b3d0f45 0x7441258035131a 0x1c0fa87d5095e) (w 0x2d407f842b045a 0x45401740078f66 0x4dc16386b905ea 0x1c20481011042))) (q (q (w 0xfa003c7b3045a 0x12940034017845a 0x5c3f481370d72 0x74005812d0dee) (w 0x3fa002c787000a 0x4b437b80b5008a 0x16002801d018e 0x2814103834f1209)) (q (w 0x1ac07f8293011a 0x25842528227040a 0x1e05a811f0236 0x7420481130dee) (w 0x1134002829b0f0e 0x17944288644805f 0x2c3d987e5005e 0x12940e0402f8fd2)))) (q (q (q (w 0x7d435c817f0faa 0x18dc06e813704f2 0x1fc4350869b0c16 0xbc11682f5058e) (w 0xa6c3c3801d0476 0x1ecc3f48429000a 0xd4c17c402f8016 0x179408986f70b5e)) (q (w 0x2d9c3ea82130c8a 0x10a4226829b0fca 0xc201bc7b30fd2 0x2d435c84a500d2) (w 0x1bdc17a82c1026e 0x1dc401b822d055e 0xa6c3c3801d005e 0x1a017c00b000a))) (q (q (w 0x9e2003c44d0812 0xb4c092846b1526 0x15c448684bf0f96 0x1f5429c8323064a) (w 0x7d414883d307ae 0x1914305880b1002 0x1c485864d0c8e 0x1e843b8823b01ba)) (q (w 0x1bdc150829b0f0e 0x10ac00e8005055e 0x1e00587b30fca 0x1c16f820512c1) (w 0x14017829b0f0e 0xbc15786f7002e 0x2ca002c0050f0e 0x4e400240078152))))) (q (q (q (q (w 0x9c43fb8082800b 0x10242ff880b08ba 0x25f425386a10d32 0x1ecc3f48437129a) (w 0x1f041fa823b0016 0x6aa00bc01d000a 0x2a400381751296 0x15d42af8590800f)) (q (w 0xbc4bb868c805f 0x24ac1e3804d0626 0x88c17f81db000e 0x2a8c40886b900f6) (w 0x105c23e838516c2 0x108c41981730812 0x2c037801707ea 0x143e082af003a))) (q (q (w 0xa1a017c7710f0e 0xf0c2a58483034e 0x1c0ed807a8063 0x1e1fa82fd05fe) (w 0x1474337801f06e9 0x83c01887cb099e 0xda435c83cb000e 0xe4c5ba8b6106ca)) (q (w 0x118c22e84a904e2 0x1f9400587b30fba 0x143e083f50f0e 0x4a435c4007803a) (w 0x105c20d847716c2 0x1bc00b802f000e 0xfd43c382af0fca 0x7400280dd0f82)))) (q (q (q (w 0x1bdc00587b30ee2 0x5e18787c0800f 0x1a00fc22300f5 0x1e00e8005002e) (w 0x1e1c00287c1010a 0x7400385ad0026 0x5c3c380050f82 0x6bc003c005003a)) (q (w 0x118c1b28b748027 0x50c021402f88ba 0x201c3078b070066 0xfd405a86eb0592) (w 0x2c00387710f66 0x7400287c10026 0xc609580068027 0x205c3f485a1005d))) (q (q (w 0x95c375860b0d42 0xfd401886f7083a 0x1f0400e800b0f66 0x4c0038771000a) (w 0x7400287c102d6 0x11fc11184e2800b 0x2d9c37c400782da 0x1e22009c6f50de6)) (q (w 0x31c140401d9746 0x2bbc273838f1476 0xbe45f85491642 0x1af40a981390dd1) (w 0xc6002812d0266 0xca40108467005d 0x1bba017c2df0b3e 0x2c0188225024e)))))) (q (q (q (q (q (w 0x1e240a986de8063 0x1b4c0a9877c8067 0x16ac4968004806f 0x2e043b94039800a) (w 0x1db41f98a15007f 0x1e22020c7610042 0x283441d81a900ea 0x1dd41f9855b098a)) (q (w 0x14010877f0f02 0x11649787848087 0x2b9a024c0910d9d 0x146274881d04de) (w 0x14e3c281530db5 0x14480830d1075 0x2c0248a0d0066 0xabc1fc8053056a))) (q (q (w 0x49c49780050d92 0x1560958031000a 0x1acc02ec4a506e1 0x18e3e386d3026a) (w 0x255c58b86771051 0x194c405887502c2 0xe74338866f0cda 0x133c02e86bb042a)) (q (w 0x18c36f87cd08ce 0xc0c1f984c5141a 0x1f1c37c405d8652 0x1bcc2628a0d0de2) (w 0x1bb419483f30042 0x1ba401086f30016 0x1bd401880050072 0x68417b403180aa)))) (q (q (q (w 0x15244c48969029e 0xe616f8b210b2e 0x15600581330f51 0x18e01081330f71) (w 0xd8430c4067800a 0x158457985150036 0x10cc217832909d2 0x19b430e868706fe)) (q (w 0x3c42e685748037 0x144343801b0732 0x10cc21783290ac2 0x2e04033401b86fe) (w 0x90c304405180aa 0x48419d85bd04e6 0xc5c18a83450246 0x8ec21a8431019e))) (q (q (w 0x1944091872880cf 0x1da419780671382 0x1eec3c784230072 0xe619480cf099e) (w 0x2bb41d9809f0021 0x6426b816101a2 0x17642ff8653059e 0x18f431a823b0c16)) (q (w 0x76451d87690302 0xca401c802f14f6 0x155c3db8467019e 0x1dec3e182290296) (w 0x18c099878f0f76 0x14018805500a2 0x36c42a80708023 0x4407a80a68033))))) (q (q (q (q (w 0x4409987be8023 0x12421582248023 0x73201cc0110016 0x279410b86531016) (w 0x6042f981370c6a 0x116c2e783d706ea 0x1b1c18b831501ba 0xbc5b4801901ee)) (q (w 0x52c01b8467099e 0xca436b83030d92 0x1b545b386df0736 0xe409c802f8042) (w 0xfdc00582250092 0x20ba028c011000a 0xf2c1e38409075e 0xdc2338b690626))) (q (q (w 0xca401780b5098a 0xc40028139056a 0x2c00882250092 0x14a017c0510072) (w 0x89401780050272 0x1ed2008c00b0022 0x1eb43bc8a1500ca 0x441f980210016)) (q (w 0x24bc3bf402f800a 0xa442440378042 0x1e0400d87890b3a 0x11340888037125e) (w 0x4420e800507e6 0xbc13687630062 0x2c3bc80430ec2 0x6e0028011125e)))) (q (q (q (w 0x24bc00d830f0d91 0x6e00280310022 0x4d4351402f8262 0x22c36f859d0052) (w 0x8436a841d07e6 0xa402e86c68053 0xbc024830f0daa 0x84005801b054e)) (q (w 0x6e0088031000a 0x6c022830f0469 0x4600280310022 0x4200dc5d5067d) (w 0x1dea014c005046e 0x1401485a90266 0x4408789310022 0x1b22014c131000a))) (q (q (w 0xa42ab85a91202 0x4e40028011021e 0x8941558010805f 0xbc002800b0052) (w 0x2e0c4827e800b 0x12a008c4891601 0xed41f580bb057a 0xcc2014c005051a)) (q (w 0x18cc134402f81d2 0xdbc556800707a2 0x49406281710366 0x1e002816f08d6) (w 0x8740c5805701d5 0x1340d84031800a 0x4fc009403982fe 0x100c53e40138af2))))))) (q (q (q (q (q (q (w 0xa34259800904d2 0x5bc01483eb060e 0x260028163000a 0x1640d580470205) (w 0xb0c18f81d704d2 0xc3c2598289048e 0xfd413182510456 0xa6002816f0176)) (q (w 0x384021c1390f0d 0x1404d80090052 0x80408c40098dba 0x11600282e28053) (w 0x22023c5a5030d 0x2762025c7c10292 0x1f040258787008a 0x2aa025c00502de))) (q (q (w 0x56c3c3800901ea 0x1ecc3f2804b02ba 0x5740d7404d800a 0x14600287b30096) (w 0xa6c2ba81570ae5 0x14fc1208211064e 0x202c33082730472 0x1a6434d81810c16)) (q (w 0xb5c57387010d42 0x1fa42b084e9019a 0x1e1c00387d5001a 0x1bdc026851100a2) (w 0x1d8c3d9804b02ba 0x140b7800904da 0xa60028028801b 0xe540b68b630359)))) (q (q (q (w 0x5bc01484a1045a 0x3d45b6404b800a 0x6aa028c009009b 0x1ae40bf822707ba) (w 0x1f54194813b091e 0x12c01486f7000e 0x340288787008a 0x1e002800902de)) (q (w 0xba006c005008d 0x9a2017c0050176 0x5b40d68395007a 0x6c40fd85b8807b) (w 0xf2023c0b7035a 0x5bc01484a1045a 0x6f40d5403d800a 0x5bc0bb811d0b72))) (q (q (w 0x12e00280b7066e 0x2dec03e81fb031d 0x2943d1804b0f0e 0x9140b783370052) (w 0x1400480070ee2 0x1c1a08048800f 0x12e1a080068013 0x11fa028c4c5000d)) (q (w 0x101c15c831b155a 0x5243d44055800a 0x12c003805107e6 0x6f404940098012) (w 0xf04025c249023a 0x1de41ca82690ab6 0x5bc1a082c50052 0x260048005000e))))) (q (q (q (q (w 0x30405f803100a9 0x9a41c380bd00b6 0xb141ca816f0052 0x24a018c005000e) (w 0x1405f826b043a 0xf041f9803080af 0x1c162805102de 0x10741f14031800a)) (q (w 0xf43644059800a 0x16e0188007070e 0x1b240a58b670065 0x14c00382b5070e) (w 0xc4003800900b6 0xf0402b824e80b7 0xa41ca805104d2 0x16c018816f007a))) (q (q (w 0x15e00280070962 0x1763c2814b0fcd 0xe6c24780390035 0x84194801300ba) (w 0x2402d80d50062 0xf0402a80c1013a 0x5bc162805100ae 0x56200dc005000e)) (q (w 0x3041b3801b0026 0xb1402883c100aa 0xc4003802102de 0x1402b800900b6) (w 0x9a4025877a8027 0xa41e0839507e6 0x1c0b782c500a2 0x4e0188013000a)))) (q (q (q (w 0xc4009803d0ec1 0x2d9c0a587728037 0x1db4004801b0ede 0xc400987610042) (w 0xfc3b7401b800e 0x1da41f9862d141a 0x24009876d0036 0x9a2004c0070042)) (q (w 0x5bc19b8029008e 0xb140028245014a 0x5fc4c74007800e 0x1e00380088027) (w 0x14367809b0ef1 0x6e002822a8013 0x98a014c0050465 0x140604031800a))) (q (q (w 0xf600280ae8073 0x80201fc0050185 0x141224047800a 0x14600282468097) (w 0xa5a02ac00504e9 0x141514057800a 0x176002873a80b7 0xc02031c00504f5)) (q (w 0x141984065800a 0x1a6002837c80cf 0x572035c00505b1 0x140f4406d800a) (w 0x1c6002825080df 0x5e203ac0050175 0x140c34077800a 0x1ee002809a80f3)))))) (q (q (q (q (q (w 0x5203ec0050219 0x140da4015800a 0x206002816880ff 0x2c2041c0050701) (w 0x140bd4085800a 0x1ce00280728113 0xd2a045c00501e5 0x1412c4093800a)) (q (w 0x160028254812b 0x23204bc0770051 0x24f4364409980a2 0x24f43ea409b8dba) (w 0x11143d9409d8efe 0x8e1f78022813f 0x1dc106801f05fd 0x152050c5a5003f))) (q (q (w 0x275a051c29b02be 0xfac03a83b502ce 0x12436e80a5800e 0x9a2053c7c1030a) (w 0x6a01ec03d007e 0xc200dc03f00fa 0x3a01fc26900fa 0x171401f400f80fe)) (q (w 0x25e01c8096807f 0x29c3e0807b05cd 0x1b3a054c1df014f 0x2463bc80910292) (w 0x2dc01e40a98152 0x249404840ab8506 0x29c2bc80a90b62 0x29c0ef87a88123)))) (q (q (q (w 0x15e404887a910ce 0x10840304091814e 0xe44eb406185b6 0xc00383b507d2) (w 0xa6403b8069007e 0xa92001c0a70122 0xed42bc8a5709a2 0xfe003806107d2)) (q (w 0x15e401f842114e1 0xe00180a700c2 0x29c04882990f61 0x2e14022403f8006) (w 0x104433786ed0ca6 0x133c1cd81650a2a 0x1eac3d4803f09d2 0x1c0488003013e))) (q (q (w 0xfe00387ca8007 0x18637b8411033d 0x1e1c001833d152d 0x7cc3c3403f807e) (w 0x18a01fc003007e 0x12bc12580890132 0x1e1c3ea806101b2 0xfc36e87e50006)) (q (w 0xb1c285403f830a 0x10a40c4828500c3 0xa1403282b280d3 0x234031805b051e) (w 0x20c02b831900d2 0x1b7402580750126 0x15e00387710f96 0x1b3403e805f0361))))) (q (q (q (q (w 0x1f540c884af0506 0x1b743b8804b00ae 0x61401f80030fca 0x15e36c8002807f) (w 0x1b1c0258061117d 0x8421486d30daa 0x16e0878901000e 0x2054065405f8292)) (q (w 0x18dc1ae89cf07ae 0x1a6c343861d0c8a 0xb1c27987f11612 0x12c19488bf06aa) (w 0x1dd43c087610efe 0x10a402d805f0efa 0x1c2b080210006 0x1e1400a876e80b7))) (q (q (w 0xfe02b803f00b6 0x241a02dc07b0db9 0x11401c809700fa 0x16c1fd802d000e) (w 0xfc016c07b079a 0x6ec007405f8006 0x139c116810f11ae 0xad4010826d06aa)) (q (w 0x3e00385a905d6 0x140258499117d 0xad40298095001e 0x1c03d82eb0852) (w 0x135c4e78682800b 0x8e432986230bd2 0x60c04b86350c72 0x29ec37a87e305ba)))) (q (q (q (w 0x1f4c09f896d08ce 0x10a41e687d90f92 0x1584136876301aa 0x140108299000e) (w 0x16001803f00be 0x22fc02a807f0581 0x1dbc3e9804b0116 0x8421482990f92)) (q (w 0xfc02f8005000e 0x2a1c36a40058006 0x72007c02116ce 0x8428885790292) (w 0xc2bc85b1001e 0x3e02180050a22 0x3a00ec21b0069 0xad2016c003005a))) (q (q (w 0xb4175813316ce 0x1600780050006 0x2074394801104ed 0x1411280d5100e) (w 0x3e1658003079a 0x9426b81eb053d 0x119c3dd878f027a 0x1d1c21784330f6e)) (q (w 0x1a1c00183cd044a 0x843dc800f0ca2 0x1c2b080050ef6 0x12c05580668007) (w 0xc00a8768801f 0xe002877b0f82 0xc14c80050f81 0x2b9a001c0050f7e)))))))) (q (q (q (q (q (q (w 0x21d440e898b0026 0x1edc01087b909d2 0x15c3b4804b0006 0x4600380050f82) (w 0x19444dd80a3149d 0x15c3b480110d0e 0x133c3e080210f72 0x1c00287b70006)) (q (w 0x162bc802e8007 0x6ba008c2ab0005 0x1bd2009c0030046 0x20404280158256) (w 0xfbc00982191206 0x86436e40238006 0xc02480230db6 0x1e1423487868047))) (q (q (w 0x8c004809b00f6 0x88415b40098006 0x8e11685ad00ee 0x22012c06d0005) (w 0x8c1a4402d809a 0xb4011c7870006 0xb600182190012 0xc01682ab0f65)) (q (w 0xb401287b0805b 0x9409386f4804b 0x41a004c009005a 0xc3c0d7402580ea) (w 0x1ec3c38003005b 0x8c098802f8dba 0x1ec3744023805e 0x44011402f8d7a)))) (q (q (q (w 0x8e02d87868023 0x44001830f0029 0xd600887e4802b 0x843e9808f0011) (w 0xd400880150db6 0x1e1449780028013 0x2601a80110012 0x4636e80130091)) (q (w 0x122009c0810049 0x5600180110056 0x21c34c83390f31 0x158426787c715ce) (w 0x1b4c36386d50596 0x440108009002a 0x1a5c2634015800e 0x9fc14182c701da))) (q (q (w 0x13a4176898b02fe 0x12c00286d30daa 0x440108049002a 0x26e2002c0070012) (w 0x4c400240118d2a 0x156c00986c8800b 0x1134011893d07b2 0x1df2009c0050006)) (q (w 0x5600387cb127a 0x108c18980111531 0x2400182db0622 0x8404e81650812) (w 0xc00280150f0e 0x1b41a440118012 0x4c008893d0006 0xccc3d940118006))))) (q (q (q (q (w 0x160088003000a 0x1400481131055 0xc3c09586f08023 0x94a009c0070006) (w 0x1b4c06a8aa70a7e 0x1a6c30586610026 0xb2c3e28ae70d42 0x243e5876b0042)) (q (w 0x22009c007000a 0x4c00ac0050fb6 0xae4d68a4c804b 0x2401086d5061e) (w 0x1b7201ac003000a 0xd2016c003005a 0x96009802d004a 0xb63b886d90009))) (q (q (w 0xa6c23c88691375 0x1c4189802902be 0xe402c83cb0a9e 0xc1f98009083a) (w 0x5409e86f28053 0x9401680210052 0x4401340138026 0xbc0028009086e)) (q (w 0x1c04a82b50052 0x145c080088023 0xa409386f2804b 0x4c00880250f8a) (w 0x104003802d0042 0x4c00280090006 0x2ecc02a4011805a 0x9c494829b0d32)))) (q (q (q (w 0x2426785610022 0x26ea009c0070f96 0x1a741a285cd07ca 0x38c217880b0cda) (w 0x4c32f88750cc6 0x39c2338b4d02ca 0x14001844d09d2 0x133c2b087a10fba)) (q (w 0x4e00380090f96 0x44c19288ab0b99 0x193c0ec8adf1276 0x194c40586371376) (w 0x25fc21b86990d36 0x9fc18c82c70dba 0x4c3ea8191001e 0xc22685790036))) (q (q (w 0x1e843ee804b000a 0x1c00880090f96 0x245c087c4801f 0x1c0078021000a) (w 0xa400a802a8023 0x8400280090022 0x2e0401b4011801e 0x3c00280090006)) (q (w 0x4e400b40038022 0x1609881af0dba 0x26134805d11f9 0x2e02582e50015) (w 0x152004c03d0011 0xec0ca807f0346 0x2405b828304fe 0x2c025801b00c6)))))) (q (q (q (q (w 0x2e1fb81068013 0xc36f800500d6 0x460408900801f 0xc00286df001e) (w 0x1403a800a801f 0x1b42005c0050022 0x140e2800b0272 0x62c00e4005801e)) (q (w 0x1fc03e808d04d2 0x232005c051008e 0x6c40b6818b03ae 0x144005803101ca) (w 0x13a005c02100de 0x4c4002400f800e 0x4600187e8800b 0x4e00281330045))) (q (q (w 0x1f0400680a1079d 0x1400980230f0e 0x294007400d8022 0x41a007c039001a) (w 0x341fb89010102 0x180452740118072 0x1cc1d7815f1136 0x843bf877d0792)) (q (w 0x4e0038005001a 0x19b452781cb0299 0x2c2a9897b0ca2 0xf1c0a386ab04fa) (w 0x1bc2a4854f008e 0x4436480130812 0x173c31585f31416 0x2da41898315062e)))) (q (q (q (w 0x1de4194801901ee 0x1e043ba8039001e 0xe6c010877f08ce 0x1dec3b0877d099e) (w 0x343c484bd0f0a 0x2e0038003000a 0x2c00281a50ef5 0x1e24010846d0012)) (q (w 0x1c0018005001a 0x340028789038a 0x4fc37c40078006 0xcc0038001008a) (w 0x1f0c001800d000a 0x167c00f40018006 0xba001c00d000e 0x4cc0028003025a))) (q (w 0x1e435840058002 0x34000859f0276 0x1bbc003807b0da2 0x24bc0008003000a) (w 0xd000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  intro h15 h16 h20 h28 h36 h44 h52 h58 h59 h60 h62 h64 h79 h92 h106 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2722759 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1166 85),(R u37 Z2284 37),Z3572⟩,⟨(R Z400 u80 80),(R (R Z1390 u92 92) u123 123),(R Z2591 u122 122),Z3861⟩,⟨(R (R Z614 u80 80) u92 92),Z1659,Z2841,Z3984⟩,⟨Z954,(R u101 Z1985 101),(R (R Z3234 u59 59) u64 64),Z4073⟩⟩,⟨⟨(R u65 Z62 65),Z1217,(R Z2379 u126 126),Z3654⟩,⟨Z471,(R u62 Z1507 62),(R Z2645 u123 123),Z3886⟩,⟨(R u16 (R u15 Z728 15) 16),(R Z1761 u100 100),Z2889,Z4006⟩,⟨Z1022,Z2046,Z3298,(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1248 57),Z2416,Z3749⟩,⟨(R u106 Z504 106),Z1543,(R u37 (R u21 Z2716 21) 37),Z3921⟩,⟨(R u16 Z792 16),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z2928 57),(R Z4026 u20 20)⟩,⟨(R u85 Z1065 85),(R u106 Z2158 106),Z3330,(R Z4138 u60 60)⟩⟩,⟨⟨Z184,Z1322,(R Z2486 u80 80),Z3787⟩,⟨Z541,Z1588,(R Z2800 u126 126),Z3941⟩,⟨Z901,(R u37 Z1911 37),(R u62 (R u57 Z3106 57) 62),Z4050⟩,⟨(R u85 Z1110 85),(R Z2220 u123 123),Z3500,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1170 85),Z2329,Z3578⟩,⟨(R Z405 u80 80),Z1447,Z2613,Z3874⟩,⟨(R u15 Z631 15),(R u37 (R u1 Z1678 1) 37),Z2852,Z3988⟩,⟨Z967,(R u101 Z1995 101),Z3245,Z4078⟩⟩,⟨⟨(R u65 Z67 65),Z1222,Z2388,Z3663⟩,⟨(R u106 Z489 106),(R u62 Z1515 62),Z2677,(R Z3900 u20 20)⟩,⟨(R u16 (R u15 Z779 15) 16),(R u36 Z1773 36),Z2902,Z4010⟩,⟨Z1031,Z2057,Z3308,Z4124⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),(R Z2432 u79 79),Z3762⟩,⟨Z515,(R u15 Z1559 15),(R u101 (R u85 Z2745 85) 101),Z3925⟩,⟨(R u16 Z796 16),(R u101 Z1890 101),(R u121 Z2941 121),(R Z4030 u20 20)⟩,⟨Z1076,(R (R u106 Z2168 106) u122 122),Z3339,Z4144⟩⟩,⟨⟨Z285,(R Z1339 u122 122),Z2511,Z3821⟩,⟨Z548,(R Z1605 u79 79),Z2811,Z3946⟩,⟨Z921,(R u101 Z1934 101),(R u121 Z3143 121),Z4056⟩,⟨Z1129,(R u106 Z2252 106),Z3519,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1191,(R u62 Z2345 62),Z3615⟩,⟨(R u65 Z441 65),(R u85 Z1482 85),(R (R Z2619 u52 52) u59 59),Z3878⟩,⟨Z671,(R u101 (R u65 Z1704 65) 101),Z2859,Z3997⟩,⟨Z971,(R u101 Z2000 101),(R Z3258 u123 123),Z4086⟩⟩,⟨⟨Z88,Z1227,(R u15 Z2395 15),Z3680⟩,⟨Z496,(R u62 Z1520 62),Z2684,Z3909⟩,⟨(R u16 (R u15 Z783 15) 16),Z1808,Z2909,Z4016⟩,⟨(R Z1039 u92 92),(R u57 Z2076 57),(R Z3314 u126 126),Z4129⟩⟩,⟨⟨(R u36 Z154 36),Z1288,(R (R Z2456 u44 44) u64 64),Z3775⟩,⟨Z520,Z1566,Z2765,Z3931⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4037⟩,⟨(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),Z3432,Z4149⟩⟩,⟨⟨Z293,(R (R Z1363 u28 28) u59 59),Z2560,Z3828⟩,⟨(R Z560 u79 79),Z1636,Z2815,Z3953⟩,⟨Z925,(R u101 Z1941 101),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z4062 u60 60)⟩,⟨(R u21 Z1140 21),Z2259,Z3545,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1213,(R u106 Z2362 106),Z3635⟩,⟨(R u65 Z449 65),Z1496,Z2639,Z3882⟩,⟨(R Z719 u80 80),(R Z1737 u42 42),(R Z2883 u64 64),Z4001⟩,⟨Z983,(R u36 Z2023 36),(R Z3263 u123 123),Z4090⟩⟩,⟨⟨(R u65 Z115 65),Z1235,Z2409,Z3721⟩,⟨(R u106 Z500 106),Z1532,(R Z2694 u100 100),(R Z3915 u60 60)⟩,⟨(R u16 (R u15 Z787 15) 16),(R u36 Z1819 36),(R u57 Z2924 57),(R Z4020 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 (R u106 Z2100 106) 121),Z3322,Z4134⟩⟩,⟨⟨Z175,(R (R Z1311 u28 28) u58 58),Z2482,Z3782⟩,⟨Z528,Z1580,(R u62 Z2771 62),Z3935⟩,⟨(R u85 (R u65 Z868 65) 85),Z1905,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4043⟩,⟨(R u85 Z1106 85),Z2205,Z3439,Z4154⟩⟩,⟨⟨Z333,(R Z1367 u59 59),(R (R Z2567 u52 52) u58 58),Z3833⟩,⟨(R u16 Z576 16),(R (R Z1655 u80 80) u92 92),Z2832,Z3960⟩,⟨Z930,(R u37 Z1969 37),Z3211,Z4069⟩,⟨(R u85 Z1156 85),Z2268,Z3566,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1167 85),(R u101 Z2304 101),Z3574⟩,⟨(R Z401 u80 80),(R (R Z1391 u92 92) u123 123),(R Z2592 u122 122),Z3866⟩,⟨(R Z615 u92 92),(R u37 (R u1 Z1666 1) 37),Z2849,Z3985⟩,⟨Z956,(R u101 Z1986 101),(R (R Z3236 u59 59) u64 64),Z4074⟩⟩,⟨⟨(R u65 Z63 65),Z1219,Z2382,Z3656⟩,⟨Z473,(R u62 Z1510 62),(R Z2646 u123 123),Z3895⟩,⟨(R u16 (R u15 Z734 15) 16),Z1765,Z2892,Z4007⟩,⟨Z1025,Z2051,Z3299,(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1251 57),Z2420,Z3756⟩,⟨(R u106 Z505 106),(R Z1550 u126 126),(R u37 (R u21 Z2719 21) 37),(R Z3922 u20 20)⟩,⟨(R u16 Z793 16),(R u37 Z1879 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4027 u20 20)⟩,⟨(R u85 Z1066 85),(R (R u106 Z2164 106) u122 122),Z3331,Z4140⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z1336 u92 92) u122 122),(R Z2487 u80 80),Z3789⟩,⟨Z542,Z1592,(R Z2803 u126 126),Z3942⟩,⟨Z903,(R u37 Z1913 37),(R u62 (R u57 Z3111 57) 62),Z4051⟩,⟨(R u85 Z1111 85),(R Z2221 u123 123),Z3501,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1171 85),(R u62 Z2332 62),Z3579⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),(R (R Z2615 u52 52) u59 59),Z3875⟩,⟨(R Z643 u5 5),(R u101 (R u65 Z1692 65) 101),Z2855,Z3990⟩,⟨Z968,(R u101 Z1996 101),Z3246,Z4083⟩⟩,⟨⟨(R u65 Z69 65),Z1223,(R u15 Z2389 15),Z3665⟩,⟨Z491,(R u62 Z1516 62),Z2678,Z3903⟩,⟨(R u16 (R u15 Z780 15) 16),(R u36 Z1774 36),Z2906,(R Z4011 u60 60)⟩,⟨(R Z1036 u92 92),(R Z2058 u100 100),Z3309,Z4125⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1274 121),(R Z2434 u79 79),Z3763⟩,⟨Z516,Z1560,(R u101 (R u85 Z2746 85) 101),Z3926⟩,⟨(R u16 Z797 16),(R u101 Z1891 101),(R u121 Z2942 121),(R (R Z4031 u20 20) u60 60)⟩,⟨(R u21 Z1077 21),(R (R u106 Z2169 106) u122 122),Z3341,(R Z4145 u60 60)⟩⟩,⟨⟨Z287,(R (R Z1340 u92 92) u122 122),(R u121 Z2516 121),Z3825⟩,⟨Z554,Z1606,Z2812,Z3948⟩,⟨Z922,(R u101 Z1935 101),(R u121 Z3144 121),Z4057⟩,⟨(R u21 Z1130 21),(R u106 Z2253 106),Z3521,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1197,(R u62 Z2349 62),Z3619⟩,⟨(R u65 Z443 65),(R u85 Z1487 85),Z2626,Z3879⟩,⟨(R u16 Z687 16),Z1712,Z2863,Z3998⟩,⟨Z972,Z2011,(R Z3259 u123 123),Z4087⟩⟩,⟨⟨(R u1 Z102 1),Z1228,Z2399,Z3716⟩,⟨Z497,Z1521,Z2686,Z3910⟩,⟨(R u16 (R u15 Z784 15) 16),Z1811,Z2910,(R Z4017 u20 20)⟩,⟨(R Z1040 u92 92),(R u57 Z2080 57),Z3317,(R Z4130 u60 60)⟩⟩,⟨⟨(R u36 Z156 36),Z1293,Z2464,Z3776⟩,⟨Z521,(R u15 Z1570 15),(R u62 Z2767 62),Z3932⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),Z3095,Z4040⟩,⟨(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3433,Z4150⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z1364 u28 28) u59 59),(R (R Z2562 u52 52) u58 58),Z3829⟩,⟨(R Z564 u79 79),Z1641,Z2823,Z3954⟩,⟨Z927,Z1957,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4064⟩,⟨(R u21 Z1142 21),(R u106 Z2261 106),Z3546,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1214,(R u106 Z2366 106),Z3641⟩,⟨Z455,Z1500,(R Z2641 u123 123),Z3883⟩,⟨(R Z720 u80 80),(R u106 Z1755 106),(R (R Z2884 u52 52) u64 64),Z4002⟩,⟨Z985,(R u36 Z2028 36),Z3295,Z4093⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1239 57),Z2411,Z3722⟩,⟨(R u106 Z501 106),Z1537,(R Z2696 u100 100),Z3917⟩,⟨(R u16 Z788 16),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2925 57),(R Z4021 u20 20)⟩,⟨(R u85 Z1060 85),(R u121 Z2102 121),Z3325,Z4135⟩⟩,⟨⟨Z178,(R (R Z1312 u28 28) u58 58),(R Z2483 u80 80),Z3783⟩,⟨(R u15 Z530 15),Z1583,Z2791,Z3936⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1907 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4046⟩,⟨(R u85 Z1107 85),Z2214,Z3445,Z4155⟩⟩,⟨⟨Z336,Z1379,Z2583,Z3835⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1656 u80 80),Z2837,(R Z3981 u20 20)⟩,⟨Z932,(R u37 Z1971 37),Z3231,Z4070⟩,⟨(R u85 Z1157 85),(R Z2274 u100 100),Z3568,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1168 85),(R u101 Z2310 101),Z3575⟩,⟨(R Z403 u80 80),(R (R Z1392 u92 92) u123 123),(R Z2593 u122 122),Z3868⟩,⟨(R (R Z616 u80 80) u92 92),(R u37 (R u1 Z1672 1) 37),Z2850,Z3986⟩,⟨(R Z957 u20 20),(R u101 Z1987 101),(R Z3237 u59 59),Z4075⟩⟩,⟨⟨(R u65 Z64 65),Z1220,Z2383,Z3658⟩,⟨Z476,Z1511,Z2674,Z3896⟩,⟨(R u15 Z750 15),(R u36 Z1770 36),Z2894,Z4008⟩,⟨Z1027,Z2052,Z3300,Z4101⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1265 121),Z2425,Z3758⟩,⟨Z506,(R Z1551 u126 126),(R u101 (R u85 Z2736 85) 101),Z3923⟩,⟨(R u16 Z794 16),(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),(R Z4028 u20 20)⟩,⟨(R u85 Z1069 85),(R (R u106 Z2166 106) u122 122),Z3333,Z4141⟩⟩,⟨⟨Z258,(R (R Z1337 u92 92) u122 122),Z2488,Z3791⟩,⟨Z546,Z1597,(R Z2804 u126 126),(R Z3943 u20 20)⟩,⟨(R Z906 u20 20),(R u101 Z1932 101),(R u62 (R u57 Z3112 57) 62),Z4052⟩,⟨(R u85 Z1112 85),(R Z2222 u123 123),Z3505,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1180,(R u62 Z2339 62),Z3598⟩,⟨Z429,(R u85 Z1478 85),(R (R Z2616 u52 52) u59 59),Z3876⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 (R u65 Z1698 65) 101),Z2856,Z3991⟩,⟨Z969,(R u101 Z1997 101),Z3247,Z4084⟩⟩,⟨⟨(R u65 Z70 65),Z1225,(R u15 Z2392 15),Z3668⟩,⟨(R u106 Z492 106),(R u62 Z1518 62),Z2680,Z3905⟩,⟨(R u16 (R u15 Z781 15) 16),Z1782,Z2907,(R Z4012 u60 60)⟩,⟨(R Z1037 u92 92),(R Z2060 u100 100),Z3310,Z4126⟩⟩,⟨⟨Z141,(R u121 Z1277 121),Z2435,Z3764⟩,⟨(R u15 Z518 15),(R u15 Z1563 15),Z2753,Z3927⟩,⟨Z830,(R u101 Z1894 101),(R u121 Z2943 121),(R Z4033 u20 20)⟩,⟨(R u21 Z1078 21),Z2170,Z3408,Z4147⟩⟩,⟨⟨Z288,Z1341,Z2537,Z3826⟩,⟨Z558,Z1608,Z2813,Z3951⟩,⟨Z923,(R u101 Z1936 101),(R Z3155 u126 126),Z4058⟩,⟨(R u21 Z1131 21),Z2255,Z3524,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1202,(R Z2351 u42 42),Z3620⟩,⟨(R u65 Z446 65),(R u85 Z1488 85),Z2630,Z3880⟩,⟨Z717,(R u36 Z1724 36),(R (R Z2880 u52 52) u64 64),Z3999⟩,⟨Z980,(R u36 Z2016 36),(R Z3260 u123 123),Z4088⟩⟩,⟨⟨(R u1 Z103 1),Z1231,(R u15 Z2400 15),Z3718⟩,⟨(R u106 Z498 106),Z1527,Z2688,Z3911⟩,⟨(R u16 (R u15 Z785 15) 16),(R Z1813 u100 100),Z2911,(R Z4018 u20 20)⟩,⟨(R Z1041 u92 92),(R u121 (R u106 Z2093 106) 121),Z3318,Z4132⟩⟩,⟨⟨(R u36 Z159 36),(R Z1309 u28 28),Z2466,Z3778⟩,⟨Z522,Z1571,(R u62 Z2768 62),Z3933⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1901 101),(R (R Z3099 u122 122) u123 123),Z4041⟩,⟨(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),Z3436,(R Z4151 u60 60)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1365 u28 28) u59 59),(R (R Z2563 u52 52) u58 58),Z3830⟩,⟨Z565,(R (R Z1653 u80 80) u92 92),Z2824,Z3957⟩,⟨Z928,Z1958,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z4065⟩,⟨(R u21 Z1144 21),(R u106 Z2262 106),Z3563,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1215,(R u106 Z2368 106),Z3652⟩,⟨Z459,Z1501,(R Z2642 u123 123),Z3884⟩,⟨(R Z721 u80 80),(R u106 Z1756 106),(R (R Z2885 u52 52) u64 64),Z4003⟩,⟨Z988,(R u36 Z2030 36),Z3296,Z4095⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),Z2413,Z3724⟩,⟨Z502,Z1538,(R Z2699 u100 100),Z3918⟩,⟨(R u16 Z789 16),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z2926 57),(R Z4024 u20 20)⟩,⟨(R u85 Z1061 85),(R u121 Z2106 121),Z3327,Z4136⟩⟩,⟨⟨Z179,(R Z1313 u58 58),(R Z2484 u80 80),Z3784⟩,⟨(R u15 Z531 15),Z1584,Z2792,(R Z3937 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1908 37),(R (R Z3104 u92 92) u122 122),(R Z4047 u60 60)⟩,⟨(R u85 Z1108 85),(R Z2217 u123 123),Z3465,(R Z4156 u60 60)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1384,(R Z2588 u122 122),Z3839⟩,⟨Z600,(R (R Z1657 u80 80) u92 92),Z2838,(R Z3982 u20 20)⟩,⟨Z934,(R u37 Z1974 37),(R (R Z3232 u59 59) u64 64),Z4071⟩,⟨(R u85 Z1158 85),(R u37 Z2278 37),Z3569,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1169 85),(R u101 Z2311 101),Z3577⟩,⟨(R Z404 u80 80),(R Z1393 u123 123),Z2594,Z3873⟩,⟨(R (R Z617 u80 80) u92 92),(R u37 (R u1 Z1677 1) 37),Z2851,Z3987⟩,⟨(R Z959 u20 20),(R u101 Z1988 101),Z3241,(R Z4076 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),Z1221,Z2387,Z3661⟩,⟨Z488,(R u62 Z1513 62),Z2675,Z3899⟩,⟨(R u16 (R u15 Z778 15) 16),(R u36 Z1771 36),Z2900,Z4009⟩,⟨Z1028,Z2053,Z3307,Z4102⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),(R Z2430 u79 79),Z3759⟩,⟨Z512,Z1553,(R u101 (R u85 Z2742 85) 101),Z3924⟩,⟨(R u16 Z795 16),(R u101 Z1889 101),(R u121 Z2940 121),(R Z4029 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R u106 Z2167 106) u122 122),Z3337,Z4143⟩⟩,⟨⟨Z284,(R (R Z1338 u92 92) u122 122),(R u57 Z2490 57),Z3792⟩,⟨Z547,(R Z1603 u79 79),Z2806,Z3944⟩,⟨Z920,(R u101 Z1933 101),(R u57 Z3118 57),Z4055⟩,⟨Z1128,(R u106 Z2250 106),Z3517,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,(R u62 Z2343 62),Z3614⟩,⟨(R u65 Z434 65),(R u85 Z1481 85),(R (R Z2618 u52 52) u59 59),Z3877⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 (R u65 Z1703 65) 101),Z2858,Z3992⟩,⟨Z970,(R u101 Z1998 101),Z3252,Z4085⟩⟩,⟨⟨(R u65 Z71 65),Z1226,Z2394,Z3670⟩,⟨(R u106 Z495 106),(R u62 Z1519 62),Z2682,Z3908⟩,⟨(R u16 (R u15 Z782 15) 16),Z1785,Z2908,Z4015⟩,⟨Z1038,Z2064,(R Z3311 u126 126),Z4128⟩⟩,⟨⟨(R u36 Z150 36),Z1282,(R u16 Z2439 16),Z3769⟩,⟨(R u15 Z519 15),(R u15 Z1565 15),(R u62 Z2764 62),Z3930⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R u121 Z2944 121),Z4035⟩,⟨(R u21 Z1081 21),Z2183,Z3410,Z4148⟩⟩,⟨⟨Z289,Z1358,Z2541,Z3827⟩,⟨(R Z559 u79 79),(R (R Z1628 u28 28) u64 64),Z2814,Z3952⟩,⟨Z924,(R u101 Z1937 101),(R u62 Z3178 62),Z4061⟩,⟨(R u21 Z1133 21),Z2256,Z3525,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨Z35,(R Z1203 u20 20),(R u106 Z2356 106),Z3632⟩,⟨(R u65 Z447 65),(R u85 Z1490 85),Z2636,Z3881⟩,⟨(R Z718 u80 80),(R u36 Z1728 36),(R (R Z2881 u52 52) u64 64),Z4000⟩,⟨Z982,(R u36 Z2017 36),(R Z3262 u123 123),Z4089⟩⟩,⟨⟨(R u1 Z104 1),Z1232,(R u15 Z2401 15),Z3719⟩,⟨Z499,Z1529,Z2691,Z3914⟩,⟨(R u16 (R u15 Z786 15) 16),(R Z1814 u100 100),(R u57 Z2923 57),(R Z4019 u20 20)⟩,⟨(R u21 Z1050 21),(R u121 (R u106 Z2096 106) 121),Z3321,Z4133⟩⟩,⟨⟨Z173,(R (R Z1310 u28 28) u58 58),Z2478,Z3780⟩,⟨(R u15 Z525 15),(R u15 Z1572 15),(R u62 Z2770 62),Z3934⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4042⟩,⟨(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3437,Z4153⟩⟩,⟨⟨Z332,(R (R Z1366 u28 28) u59 59),(R (R Z2565 u52 52) u58 58),Z3832⟩,⟨(R u16 Z570 16),(R Z1654 u92 92),Z2829,(R Z3958 u60 60)⟩,⟨Z929,(R u37 Z1961 37),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4066⟩,⟨(R u21 Z1145 21),(R u106 Z2265 106),Z3564,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨Z61,Z1216,(R u106 Z2373 106),Z3653⟩,⟨Z462,(R u62 Z1504 62),(R Z2644 u123 123),Z3885⟩,⟨(R Z723 u80 80),(R u106 Z1758 106),Z2887,Z4004⟩,⟨Z1018,Z2045,Z3297,Z4096⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1245 57),Z2414,Z3742⟩,⟨(R u106 Z503 106),Z1540,(R u37 (R u21 Z2710 21) 37),Z3920⟩,⟨(R u16 Z790 16),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2927 57),(R Z4025 u20 20)⟩,⟨(R u85 Z1062 85),(R u106 Z2152 106),Z3328,Z4137⟩⟩,⟨⟨Z181,(R (R Z1314 u28 28) u58 58),(R Z2485 u80 80),Z3786⟩,⟨Z532,Z1586,Z2798,Z3939⟩,⟨Z883,(R u37 Z1910 37),Z3105,Z4049⟩,⟨(R u85 Z1109 85),(R Z2219 u123 123),Z3488,(R Z4157 u60 60)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z1389 u92 92) u123 123),(R Z2589 u122 122),Z3854⟩,⟨(R (R Z612 u80 80) u92 92),(R (R Z1658 u80 80) u92 92),Z2839,Z3983⟩,⟨Z936,Z1983,(R (R Z3233 u59 59) u64 64),Z4072⟩,⟨(R u85 Z1159 85),(R u37 Z2281 37),Z3570,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
