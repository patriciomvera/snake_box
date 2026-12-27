import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11745419407) (lf 140202699579551) (lf 125354526933016)) (node (lf 87420906365063) (lf 8254873627) (lf 1067481769849749676) (lf 17046986878)) (node (lf 1253401) (lf 15369609413) (lf 141304358887647) (lf 136352864600136)) (node (lf 6641602578041397330052) (lf 123709085524113) (lf 3375433) (lf 6641602578041397330052))) (node (node (lf 13221568645) (lf 3691421747) (lf 7315693605) (lf 117658213859356)) (node (lf 1204243) (lf 8389107741) (lf 1007699) (lf 12080144436)) (node (lf 6241361947) (lf 8486430125394151096454) (lf 3187075) (lf 138553498501216)) (node (lf 6715398561535624495238) (lf 1540282755446358086) (lf 3359091) (lf 6715398561535624495238))) (node (node (lf 11208417415) (lf 12416622771) (lf 8121016421) (lf 125354929586206)) (node (lf 1482905) (lf 4228309023) (lf 2039992) (lf 123157516910646)) (node (lf 253977) (lf 1679555) (lf 3195163) (lf 16913358972)) (node (lf 10994736881380318609442) (lf 14698569883) (lf 3359103) (lf 10994736881380318609442))) (node (node (lf 84122371432581) (lf 855784546461073558) (lf 8120770601) (lf 14362001443)) (node (lf 100615985504407) (lf 175926021685296) (lf 1711436586065690684) (lf 15435874371)) (node (lf 1368227) (lf 16040730831) (lf 3473717) (lf 1368227)) (node (lf 15906250925) (lf 69825364418639) (lf 126453501706256) (lf 15906250925)))) (node (node (node (lf 1597573) (lf 8781505959783715618958) (lf 53332690051153) (lf 136349643374616)) (node (lf 113810124955783) (lf 12819325083) (lf 8523735119) (lf 13087604776)) (node (lf 101165338640520) (lf 1630279) (lf 1153061709118554302) (lf 125358687682646)) (node (lf 30239321546759) (lf 1728595) (lf 3359063) (lf 30239321546759))) (node (node (lf 1613957) (lf 12282405043) (lf 129757741858980) (lf 136349911810076)) (node (lf 1466515) (lf 103916399665309) (lf 2056419) (lf 123157382692916)) (node (lf 12684861595) (lf 12101424440460528091144) (lf 3350935) (lf 15772450916)) (node (lf 22542605918217) (lf 12617996332616565440534) (lf 3375481) (lf 22542605918217))) (node (node (lf 1122313) (lf 1396149973036711974) (lf 843817) (lf 138549069316126)) (node (lf 810733705035399300) (lf 8523341855) (lf 8389615707) (lf 15772074038)) (node (lf 6509797401) (lf 1679437) (lf 3227941) (lf 139654620758136)) (node (lf 1925293) (lf 68725718605853) (lf 3506559) (lf 1925293))) (node (node (lf 110512261111941) (lf 101717107875993) (lf 1007723) (lf 15301640227)) (node (lf 118209782161559) (lf 680003) (lf 141304224653501) (lf 16643981379)) (node (lf 29140078370853) (lf 13893165199) (lf 3408183) (lf 29140078370853)) (node (lf 12684992653) (lf 140202833862875) (lf 85772107743256) (lf 12684992653)))) (node (node (node (lf 1335443) (lf 401453) (lf 17181712606) (lf 10469269532)) (node (lf 114910844559503) (lf 1548349) (lf 131407143362735) (lf 125355600674856)) (node (lf 87421711769747) (lf 127007486189767) (lf 141304359002337) (lf 136353804124246)) (node (lf 96218610196615) (lf 1794259) (lf 3178845) (lf 96218610196615))) (node (node (lf 4764803079) (lf 12282388627) (lf 131407143526599) (lf 92369580261406)) (node (lf 10537345171) (lf 139100905971885) (lf 1859763) (lf 15772057652)) (node (lf 122608365592719) (lf 936859236700815496) (lf 3547567) (lf 15435915366)) (node (lf 101716168335497) (lf 118211594469526) (lf 3539321) (lf 101716168335497))) (node (node (lf 40133852274697) (lf 105015777091763) (lf 991333) (lf 12080021539)) (node (lf 47832447000599) (lf 140200551866551) (lf 17114833147) (lf 13422362691)) (node (lf 6509764625) (lf 15906480325) (lf 3195179) (lf 6509764625)) (node (lf 1053944579064430754) (lf 12839366271999406604316) (lf 86871082516496) (lf 1053944579064430754))) (node (node (lf 110512261243017) (lf 136901614280873) (lf 2056427) (lf 1925155)) (node (lf 100615985488007) (lf 1728707) (lf 140754468831420) (lf 17046683715)) (node (lf 55528894275589) (lf 6510223433) (lf 3440955) (lf 55528894275589)) (node (lf 3288719399) (lf 123710025162911) (lf 92369177608216) (lf 3288719399)))) (node (node (node (lf 872488965) (lf 97318390276241) (lf 1859683) (lf 100066027552796)) (node (lf 7674638247921714299016) (lf 4094074925) (lf 7449976881) (lf 136350717116456)) (node (lf 120407194820755) (lf 127007083520135) (lf 141304291885280) (lf 126458870415456)) (node (lf 127004935774343) (lf 14698569875) (lf 3457381) (lf 127004935774343))) (node (node (lf 13355786375) (lf 1387141674136125476) (lf 130857387704486) (lf 13087522846)) (node (lf 1482899) (lf 4228341815) (lf 3080313) (lf 12214362166)) (node (lf 999903581552459918) (lf 114362699776136) (lf 3375385) (lf 139653412798566)) (node (lf 792726454291169416) (lf 6241869907) (lf 3391869) (lf 792726454291169416))) (node (node (lf 110510650499207) (lf 101717107859607) (lf 8120999977) (lf 1335363)) (node (lf 87421443301523) (lf 140200551833759) (lf 17114816699) (lf 15033172035)) (node (lf 319523) (lf 1695823) (lf 3457325) (lf 319523)) (node (lf 90673421238059478307602444) (lf 69825498701911) (lf 109960827043856) (lf 90673421238059478307602444))) (node (node (lf 95118293082253) (lf 1116994424628740264) (lf 8389500973) (lf 16644333688)) (node (lf 6715326495144419672198) (lf 125907840344261) (lf 1720444884831944766) (lf 125357748158536)) (node (lf 125906229469349) (lf 123709085573265) (lf 3522881) (lf 125906229469349)) (node (lf 12819243183) (lf 122610245099679) (lf 13087473688) (lf 12819243183))))) (node (node (node (node (lf 1106053) (lf 16040452263) (lf 140202699514015) (lf 126454038577176)) (node (lf 96217938927759) (lf 94905178124558541550665754) (lf 1135037413930401964) (lf 98967321215016)) (node (lf 153933305790472) (lf 125907840311429) (lf 141304358887615) (lf 138551887888456)) (node (lf 8412526037914533249156) (lf 1008921229322191048) (lf 3490121) (lf 8412526037914533249156))) (node (node (lf 11074117765) (lf 3959857203) (lf 13134568224772871192612) (lf 123155772080156)) (node (lf 10109185075051814371347) (lf 33538661785629) (lf 1007667) (lf 13087703092)) (node (lf 6241361933) (lf 8486466157489704943750) (lf 3227907) (lf 139653010145376)) (node (lf 8486285992611741450374) (lf 1540282755446358038) (lf 3391859) (lf 8486285992611741450374))) (node (node (lf 13355901063) (lf 12416622757) (lf 6913040425) (lf 126454441230366)) (node (lf 1286277) (lf 8523341879) (lf 17181909176) (lf 125356540198966)) (node (lf 6509813785) (lf 1794253) (lf 3293467) (lf 17046683755)) (node (lf 1433773) (lf 16846119067) (lf 3383707) (lf 1433773))) (node (node (lf 92918464454789) (lf 101717107974313) (lf 893035) (lf 14362632278)) (node (lf 118208171548823) (lf 1597507) (lf 1711436586065559612) (lf 15436636262)) (node (lf 1466531) (lf 14027448463) (lf 3506485) (lf 1466531)) (node (lf 12684992677) (lf 52232641437727) (lf 136349106503696) (lf 12684992677)))) (node (node (node (lf 1204359) (lf 1450033) (lf 6510338141) (lf 138548666662936)) (node (lf 927837190414786694) (lf 12550824091) (lf 8523735087) (lf 109962437656616)) (node (lf 1269787) (lf 47834058006599) (lf 1153061709118423230) (lf 126458199326806)) (node (lf 56628540153895) (lf 6107619411) (lf 3424599) (lf 56628540153895))) (node (node (lf 13221798021) (lf 12550840499) (lf 125909249589412) (lf 138548935098396)) (node (lf 10403111059) (lf 139100906021045) (lf 2056403) (lf 125356405981236)) (node (lf 103364630364300) (lf 114912455614661) (lf 3416479) (lf 136354743648356)) (node (lf 10920688686960707141640) (lf 122609976631495) (lf 3408249) (lf 10920688686960707141640))) (node (node (lf 40133852209159) (lf 1396149973036711958) (lf 8121016393) (lf 139648580960286)) (node (lf 1237015) (lf 69823216672799) (lf 8389615675) (lf 136351656640566)) (node (lf 237585) (lf 7315628109) (lf 3211559) (lf 139654889193596)) (node (lf 1433763) (lf 68725987057741) (lf 3539327) (lf 1433763))) (node (node (lf 92919001391241) (lf 136901614297257) (lf 1941739) (lf 15302156388)) (node (lf 100615985488019) (lf 811075) (lf 140754468946156) (lf 16644595832)) (node (lf 29139809902597) (lf 16040845519) (lf 3424567) (lf 29139809902597)) (node (lf 15906349229) (lf 123710025195679) (lf 86871619387416) (lf 15906349229)))) (node (node (node (lf 1597587) (lf 401449) (lf 140752589668560) (lf 10940022812)) (node (lf 114910844559501) (lf 4094124085) (lf 1144045712696983758) (lf 126455112319016)) (node (lf 102815008792731) (lf 113812943986823) (lf 141304358969569) (lf 138552827412566)) (node (lf 127005338443943) (lf 1728659) (lf 3293533) (lf 127005338443943))) (node (node (lf 2617434119) (lf 6863008549520194945170) (lf 127008828350631) (lf 98966650126366)) (node (lf 12147957907) (lf 139100905906333) (lf 1728691) (lf 136351522422836)) (node (lf 855771350710796430) (lf 936859236700815496) (lf 3383707) (lf 15772467302)) (node (lf 101716705222821) (lf 122060220711062) (lf 3187075) (lf 101716705222821))) (node (node (lf 40134926082057) (lf 101717107957927) (lf 827465) (lf 12080930868)) (node (lf 47832446984211) (lf 140200551866527) (lf 16980599003) (lf 13423370312)) (node (lf 794649) (lf 13758931085) (lf 3244331) (lf 794649)) (node (lf 1417261) (lf 1826911) (lf 92368640737296) (lf 1417261))) (node (node (lf 24740957888517) (lf 136901614280857) (lf 1941613) (lf 1335403)) (node (lf 118208171532423) (lf 1859779) (lf 2089087) (lf 17047249022)) (node (lf 88255274378863047984037892) (lf 6510223377) (lf 3277119) (lf 88255274378863047984037892)) (node (lf 4228243495) (lf 123710025097375) (lf 98966247473176) (lf 4228243495)))) (node (node (node (lf 2483101701) (lf 97318457409704) (lf 15504023779) (lf 10469531676)) (node (lf 936845489248256140) (lf 4094074909) (lf 909361) (lf 138549740404776)) (node (lf 120409073901723) (lf 127008023109831) (lf 141304291852512) (lf 15033262176)) (node (lf 127005875364007) (lf 1728709) (lf 3285391) (lf 127005875364007))) (node (node (lf 10134610055) (lf 169328817643570) (lf 127008761233574) (lf 109961766567966)) (node (lf 10537345157) (lf 4228341791) (lf 2097401) (lf 13087719478)) (node (lf 999903581552427150) (lf 745551) (lf 3408153) (lf 16643981419)) (node (lf 828755251310133384) (lf 8255135771) (lf 3416479) (lf 828755251310133384))) (node (node (lf 92919001325703) (lf 855785096552530070) (lf 991305) (lf 1597603)) (node (lf 100615582834835) (lf 140200551768223) (lf 16846119099) (lf 15033983072)) (node (lf 417827) (lf 6375989319) (lf 3375413) (lf 417827)) (node (lf 11879686309) (lf 69825498701855) (lf 117657408552976) (lf 11879686309))) (node (node (lf 112710479126669) (lf 1116994424628740248) (lf 139104127590605) (lf 16912449571)) (node (lf 7895918115861830975622) (lf 15369576645) (lf 1720444884026638398) (lf 126457259802696)) (node (lf 125905424130181) (lf 123709085556937) (lf 3547567) (lf 125905424130181)) (node (lf 11879702671) (lf 140202699612319) (lf 109961363914776) (lf 11879702671))))) (node (node (node (node (lf 1204357) (lf 16040583343) (lf 9371954918371161194702) (lf 10201423896)) (node (lf 113810124972175) (lf 12819341499) (lf 1957999) (lf 100066832859176)) (node (lf 12416393367) (lf 15369543813) (lf 140204578824383) (lf 139651399532616)) (node (lf 8412526040113556504708) (lf 941365585509941392) (lf 3162443) (lf 8412526040113556504708))) (node (node (lf 13221601413) (lf 3557187603) (lf 130307497435301) (lf 125354795368476)) (node (lf 1237139) (lf 68723570810925) (lf 679987) (lf 109963242962996)) (node (lf 10478164998020038606860) (lf 1646665) (lf 3293443) (lf 126459138850916)) (node (lf 8486322024707295297670) (lf 1540278906820018198) (lf 3506547) (lf 8486322024707295297670))) (node (node (lf 13356032135) (lf 846777897163571364) (lf 991335) (lf 10604077086)) (node (lf 1482909) (lf 4228243487) (lf 2056315) (lf 126456051843126)) (node (lf 794655) (lf 1794255) (lf 3490077) (lf 17047576702)) (node (lf 1417379) (lf 1126021967331868826) (lf 3408255) (lf 1417379))) (node (node (lf 92919001325701) (lf 101717107974297) (lf 909419) (lf 15033172003)) (node (lf 100615582834823) (lf 565315) (lf 1711436585126035516) (lf 1925187)) (node (lf 1859747) (lf 14966972615) (lf 3522869) (lf 1859747)) (node (lf 11611185293) (lf 69825364418591) (lf 138548129792016) (lf 11611185293)))) (node (node (node (lf 1335431) (lf 3288719377) (lf 141302345490641) (lf 139648178307096)) (node (lf 114908697059469) (lf 16845856923) (lf 140203773452495) (lf 117659019165736)) (node (lf 10404369013426501156891) (lf 98531217785703672605851654) (lf 1148555359906676926) (lf 14362173526)) (node (lf 88859811084653856798556166) (lf 5839151123) (lf 3490135) (lf 88859811084653856798556166))) (node (node (lf 1105927) (lf 12148170899) (lf 129757741613220) (lf 139648446742556)) (node (lf 12013756563) (lf 139100906021021) (lf 2056371) (lf 126455917625396)) (node (lf 4228112407) (lf 110514274869385) (lf 3449251) (lf 138553766936676)) (node (lf 101716168335525) (lf 122060220809414) (lf 3424633) (lf 101716168335525))) (node (node (lf 40133852209157) (lf 1396146124410372118) (lf 8121016361) (lf 11274616867)) (node (lf 30238650343447) (lf 96114251522628260181950494) (lf 8523833435) (lf 138550679928886)) (node (lf 794653) (lf 14027432133) (lf 3309863) (lf 794653)) (node (lf 1532079) (lf 68725987057693) (lf 83572547584016) (lf 1532079))) (node (node (lf 110511187435657) (lf 136901614297241) (lf 1958123) (lf 15435874339)) (node (lf 118208171532435) (lf 1614019) (lf 140754468946108) (lf 16912449603)) (node (lf 55528894308389) (lf 16040714383) (lf 3506487) (lf 55528894308389)) (node (lf 15906218125) (lf 123710025162959) (lf 10200834072) (lf 15906218125)))) (node (node (node (lf 873787397950718084) (lf 401425) (lf 140752589668560) (lf 92369446043676)) (node (lf 792713258540826760) (lf 8389107771) (lf 1076488969238724782) (lf 11275165736)) (node (lf 120407194837147) (lf 127008023060679) (lf 141304224751841) (lf 139652339056726)) (node (lf 100616656707719) (lf 14698602707) (lf 3318163) (lf 100616656707719))) (node (node (lf 10134560903) (lf 1482805) (lf 131407143297191) (lf 100066161770526)) (node (lf 1253523) (lf 851282596235411612) (lf 137454121795762) (lf 138550545711156)) (node (lf 999886538786652302) (lf 110514207752328) (lf 3358995) (lf 136354877866086)) (node (lf 101716168319113) (lf 999917328870719638) (lf 3219847) (lf 101716168319113))) (node (node (lf 84122371432583) (lf 105015777091751) (lf 827433) (lf 12214255651)) (node (lf 47832447049751) (lf 105015642808479) (lf 16980598971) (lf 14362001475)) (node (lf 794641) (lf 15906480269) (lf 3260715) (lf 794641)) (node (lf 3288703013) (lf 53332690034775) (lf 98965710602256) (lf 3288703013))) (node (node (lf 86321394720901) (lf 136901614182553) (lf 8389501029) (lf 1925283)) (node (lf 118209782210711) (lf 1613893) (lf 1720444884832075870) (lf 117661166649416)) (node (lf 95119098552453) (lf 123709085573321) (lf 3375425) (lf 95119098552453)) (node (lf 7449468967) (lf 140202833862815) (lf 100065759117336) (lf 7449468967)))) (node (node (node (lf 1122437) (lf 97318457409680) (lf 8634112179769926238370) (lf 13087506460)) (node (lf 936845489248256136) (lf 8389107765) (lf 892977) (lf 139649252048936)) (node (lf 981886983818403986) (lf 127008023044231) (lf 141304157634784) (lf 15772418144)) (node (lf 127005338427527) (lf 1720516) (lf 3482023) (lf 127005338427527))) (node (node (lf 11208351879) (lf 169328347856932) (lf 130857387475110) (lf 117658348077086)) (node (lf 1286297) (lf 8523341883) (lf 17181909176) (lf 109963377180726)) (node (lf 8191210140077751713934) (lf 12175328519692063703106) (lf 3490073) (lf 16644923512)) (node (lf 828759099802173576) (lf 16846151899) (lf 3441021) (lf 828759099802173576))) (node (node (lf 110511187370119) (lf 828762948696850582) (lf 991273) (lf 13422362659)) (node (lf 118207768879251) (lf 1144019321196298414) (lf 9372081034554964132026) (lf 15301640259)) (node (lf 811043) (lf 14027448519) (lf 3391797) (lf 811043)) (node (lf 12685025453) (lf 69825364451415) (lf 123154966773776) (lf 12685025453))) (node (node (lf 112711552868493) (lf 1116994424494424216) (lf 139104127590573) (lf 16912769148)) (node (lf 7896026205551489900690) (lf 13490495621) (lf 141304358985967) (lf 13422649416)) (node (lf 125906229502117) (lf 114912724066449) (lf 3293511) (lf 125906229502117)) (node (lf 16040468655) (lf 140202699579599) (lf 117657945423896) (lf 16040468655))))) (node (node (node (node (lf 1335429) (lf 16040452239) (lf 1843297) (lf 15771828248)) (node (lf 96217938911367) (lf 12685107355) (lf 8523735143) (lf 11274838056)) (node (lf 12416393353) (lf 8412634141899923931268) (lf 1153061709118554334) (lf 123159664394326)) (node (lf 1368103) (lf 1008921229322190992) (lf 3293515) (lf 1368103))) (node (node (lf 1351813) (lf 3691405331) (lf 129757741859012) (lf 126454307012636)) (node (lf 1269907) (lf 68723570810909) (lf 1666398938913718322) (lf 117659824472116)) (node (lf 10537361549) (lf 4899528713) (lf 3326211) (lf 15301697636)) (node (lf 1384489) (lf 1540282755446259734) (lf 3252619) (lf 1384489))) (node (node (lf 7305658333200028598407) (lf 1499191) (lf 843849) (lf 136350046027806)) (node (lf 1482885) (lf 8523341871) (lf 8523849851) (lf 12214689846)) (node (lf 237593) (lf 1053962173398220994) (lf 3178789) (lf 138555109113976)) (node (lf 1532077) (lf 68725987057755) (lf 3441023) (lf 1532077))) (node (node (lf 110511187370117) (lf 136901614297269) (lf 876643) (lf 15033720928)) (node (lf 118207768879239) (lf 581699) (lf 141304224768237) (lf 1597547)) (node (lf 1351717) (lf 16040714439) (lf 3359031) (lf 1351717)) (node (lf 15906218149) (lf 123710025195735) (lf 139647641436176) (lf 15906218149)))) (node (node (node (lf 1597575) (lf 401455) (lf 15101313232) (lf 86871887822876)) (node (lf 114908697059465) (lf 9224227824150620029082) (lf 140203773452463) (lf 123156577386536)) (node (lf 10404369013426501148690) (lf 118211393167559) (lf 141304359002361) (lf 15772336214)) (node (lf 100617059377319) (lf 1761491) (lf 3539287) (lf 100617059377319))) (node (node (lf 2617319431) (lf 12550856883) (lf 1892455) (lf 10940039198)) (node (lf 14161240211) (lf 103915996946589) (lf 1859795) (lf 12080472116)) (node (lf 87421577519247) (lf 114362699792580) (lf 3514795) (lf 139653278580836)) (node (lf 101716705222823) (lf 122060220809366) (lf 3449251) (lf 101716705222823))) (node (node (lf 22541666230281) (lf 1396149973036613654) (lf 6912811049) (lf 11275624488)) (node (lf 47830433718279) (lf 105015911309471) (lf 8523833403) (lf 139650191573046)) (node (lf 204817) (lf 15906513101) (lf 3457321) (lf 204817)) (node (lf 1925295) (lf 68725718491165) (lf 85771570872336) (lf 1925295))) (node (node (lf 110512261177481) (lf 101716973658265) (lf 1925347) (lf 15436374118)) (node (lf 118209782145171) (lf 1630403) (lf 139105000063164) (lf 16913031292)) (node (lf 55528894341157) (lf 1712209) (lf 3522871) (lf 55528894341157)) (node (lf 1433647) (lf 140202833862871) (lf 10939990040) (lf 1433647)))) (node (node (node (lf 1089541) (lf 97318524493969) (lf 17181712592) (lf 98966515908636)) (node (lf 936828446616682632) (lf 68723570860085) (lf 1144045712696787118) (lf 15771959336)) (node (lf 120407060603027) (lf 118210990497927) (lf 141304291885304) (lf 125359358771296)) (node (lf 127005875314855) (lf 14430134419) (lf 3514795) (lf 127005875314855))) (node (node (lf 11208302727) (lf 33538661834789) (lf 130857387704518) (lf 10603749406)) (node (lf 1286291) (lf 1564735) (lf 2039929) (lf 139650057355316)) (node (lf 999903581552459926) (lf 114362699792520) (lf 3490067) (lf 138553901154406)) (node (lf 828759099802173604) (lf 6376104027) (lf 3375485) (lf 828759099802173604))) (node (node (lf 92918464454791) (lf 105015777091735) (lf 8121000009) (lf 12215148598)) (node (lf 47832446984199) (lf 140200551833775) (lf 17114816731) (lf 14362894422)) (node (lf 303139) (lf 1062963875027648652) (lf 3309867) (lf 303139)) (node (lf 4094009381) (lf 53332690001999) (lf 100065222246416) (lf 4094009381))) (node (node (lf 112709673787525) (lf 833265998702641304) (lf 8389501005) (lf 16643981347)) (node (lf 118209782145159) (lf 13758963909) (lf 1720444884832075838) (lf 123158724870216)) (node (lf 125905692598437) (lf 114912858284177) (lf 3408193) (lf 125905692598437)) (node (lf 11879702695) (lf 140202699612375) (lf 10201096216) (lf 11879702695)))) (node (node (node (lf 11074084997) (lf 1466419) (lf 1876069) (lf 109961632350236)) (node (lf 936845489248239752) (lf 8389107757) (lf 1657385143260282928) (lf 100067638165556)) (node (lf 1286173) (lf 7896134315035445444742) (lf 3162371) (lf 136354475212896)) (node (lf 127005875298439) (lf 1761367) (lf 3539313) (lf 127005875298439))) (node (node (lf 13355835527) (lf 169328817643556) (lf 843877) (lf 123155906297886)) (node (lf 1253509) (lf 4228309039) (lf 17181909176) (lf 117659958689846)) (node (lf 253981) (lf 1695949) (lf 3522841) (lf 16912449643)) (node (lf 828759099802157192) (lf 14967070875) (lf 3539325) (lf 828759099802157192))) (node (node (lf 110512261111943) (lf 855785096552431766) (lf 598057) (lf 13423108168)) (node (lf 87421443301511) (lf 516157) (lf 2072701) (lf 15302418532)) (node (lf 1351843) (lf 14966989007) (lf 3424565) (lf 1351843)) (node (lf 11879686285) (lf 52232909938719) (lf 125353990062096) (lf 11879686285))) (node (node (lf 918828892453707908) (lf 4228358203) (lf 130307497500845) (lf 17046683683)) (node (lf 7896026205551489900678) (lf 125907571875973) (lf 141304358985951) (lf 15772221512)) (node (lf 125906229436549) (lf 123709085556881) (lf 3342663) (lf 125906229436549)) (node (lf 12819226791) (lf 122609976598687) (lf 123155503644696) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e23a6c22904b5 0x1d46165874f898e 0xeb23a9c4a109f1 0x170c2c4475587fa) (w 0x159a2c0c5810eaf 0x16ec2dc47598b86 0x22e103808a8b73 0x13da3adc4b10871)) (q (w 0x128c125475d890e 0x171c2b6875f89f2 0x162c2c6852d0a5e 0xfcc1f583468ec3) (w 0x1d9625283a28ec7 0xe7401480b70029 0x1da6110824a8ecf 0x1344275476b81aa))) (q (q (w 0x1dbe07183ae8edb 0x16dc3b8c5c30b81 0xf9427184f90ee7 0xc3c1d94775898e) (w 0xa6c11d477787da 0x8c4117811c8ef3 0x17042e185a88ef7 0x16ec2bb477d8972)) (q (w 0x1e0626884ec8eff 0x168629985a1094d 0x1e0e13782730d31 0x157a3c2c50f0975) (w 0x1d642ad47878b5e 0x1e2e16c825a8f13 0x10ea3c6c5330ab5 0x1e4618a878f832e)))) (q (q (q (w 0x15723c9c3150875 0xa04087477f8efe 0x157411e410f8776 0xc541d842818a56) (w 0x14ae17b839c8777 0x1e0c34182750d65 0x1e5618b83b28f07 0x130a3cbc2c309f1)) (q (w 0x170c2ba479984e2 0x1e7628887808f37 0x15023cfc4410e2d 0x9d430a45418b6a) (w 0x30430b47a18c52 0x1e96110823c8f47 0x1ada2a2c52f0a89 0xbec35547a78182))) (q (q (w 0x155c2ca85868f53 0x523d5c1c1067a 0xc5c00a47ad8172 0x15742dd85aa8f5f) (w 0x1e943d9c4b90f63 0x1ede3a983a08f6b 0x1e8a3b7c4010edd 0xd3419b47a3817a)) (q (w 0x76c0e847b9866a 0x1ef62dd855c8f77 0x1bae33c86eb0029 0x523dfc4510c01) (w 0xb440e847c18462 0x1e6e3cd85c085a3 0x1eba3e1c50f0979 0x5840dd47af85de))))) (q (q (q (q (w 0x155c0e047c582be 0x1a3c13a871e8aaf 0x1f260cc81bc8f8f 0x9723e5c1150269) (w 0x1f060cb83190f82 0x45e1cc81170789 0x523e6c7530745 0x195a31cc62f0c72)) (q (w 0x1f3e0b0816304ba 0x1b3c07280db0029 0xa41ce47d18de6 0x1f563c385bc8fa7) (w 0x138a3ebc5af0b79 0x31c3d647d98faa 0xe4c06180148f5b 0x2d400a47db8ece))) (q (q (w 0xeba3eec2ef017e 0x13fc26e47df871e 0x13fe0e781cd077a 0x14323f0c7590b6d) (w 0x1f8e200876f0956 0x1f962f982670be9 0x1f9413682730d3d 0x1f9e16182488fcb)) (q (w 0x10123f4c14d0bd1 0x4ec0998365077e 0x1140b087dc880b 0x1fae17d842a8fbb) (w 0x16fa3f4c0c30fd1 0x115430047ed8a62 0x1fc60b087ac8fdf 0x1fa400a83930739)))) (q (q (q (w 0x1140b082ef05ee 0xe84252823a8fd3 0x14b42c4855f0fe7 0x138c2db85bd0a66) (w 0x183415383cd07b2 0x131426984d70c16 0x5417e839c8abf 0xe442af84b50152)) (q (w 0x1fc42f987e9068e 0xc442fe87db0bd2 0x58418482ef062a 0x157e3038433008a) (w 0x1d9a2dec1450bd5 0x1140b082ef0956 0x1d9a3f4c14d0bd2 0x584177831f071e))) (q (q (w 0x117c2fd4767808a 0x1eda3fac55f0fe3 0x14b429785c70b1a 0xf64124856b0ada) (w 0x2742e6452d8586 0x14cc2ba82e1042a 0xadc14e82490ace 0x1834287850d0c16)) (q (w 0x6bc2fa82210a5a 0x1fd42f881b1032e 0xd7418d83650bfa 0x17a43f4876706d2) (w 0x61c18485f3029a 0x12ec260855f086a 0x9c43f885f08a5b 0x16bc2c5452f8982)))))) (q (q (q (q (q (w 0x157c297852c8b17 0x15bc3f684e08a5b 0x157e26885068a5f 0x15ae2e385af0ad5) (w 0x42a985a70a45 0x10ac0f384828a47 0xac40e845af884e 0x88411c42ab8556)) (q (w 0x1ede22986008563 0xf123f4c3d90741 0x11ec21347ed822a 0x1fde11082488feb) (w 0xab615682b303a1 0x4ec09a828905b9 0x149e29485268ff3 0x1632294c22f0969))) (q (q (w 0x1fee2b6858d8b2e 0x1fda3fec22f03a1 0x134c25a47ff8586 0x200e26384e29003) (w 0x6be0fb81af0341 0x932402c4d903a1 0x117c38247fb8ff6 0x202622f8682900f)) (q (w 0x160a405c47909c1 0x126427045838b2e 0x14fe298853e901b 0x4da407c45f0d21) (w 0xac0c048118226 0x66c3fe825a9027 0x8a4122481582c2 0x15be298856e902f)))) (q (q (q (w 0x159240cc19303a1 0x148c0e045318a62 0x154e2a981c08a47 0x159634581970d79) (w 0xaa615782a903a1 0xabe396850f0e5d 0x206e26b83fb0fd9 0x207634584550df1)) (q (w 0x1a12056c0ad0465 0x99c3a6481f88be 0x208623e84288e9b 0x2411c4a309f1) (w 0x156a28fc5210a3e 0x16742a745218eae 0x8843fd83a48a9f 0x32c1d347fb81a2))) (q (q (w 0x20162388804874f 0x1422412c115068d 0x5840d7482789a2 0x1a3422f86f4835f) (w 0x203e229880e9053 0x1eb2296c1530a59 0x20ae1778161008a 0x1302416c2670981)) (q (w 0x1294126482f84e2 0x117c31d4831874a 0x20d6182842a9067 0x20c241bc5190975) (w 0x18522c4c5670b12 0xbbc3ed483188be 0x1af23edc04502c2 0x159c3fb483988a6))))) (q (q (q (q (w 0x1a72299c5750a66 0x203c40e456788be 0xe4c11884b4901f 0x14b63ee852c903b) (w 0xd1a3eec26d0981 0x9d4260483b872a 0x20fe22f86bc907b 0x4d2420c5670e09)) (q (w 0xb043fb4843814e 0xa3414584b4908b 0x11e415284e0851b 0xeac27f84b4854b) (w 0x38c099813b015a 0x32c1d243ab839a 0x212613984c0908f 0x11cc23a84290e2d))) (q (q (w 0x16242e185b709c2 0x1c1c35480d1053a 0x8ea425c5ff0d82 0xda441247898f12) (w 0xbbc3b1813b026e 0x21361f8840e904b 0x10ac00f847f0301 0xdec17c8339084e)) (q (w 0x213c17d85ae909f 0x1a7422a872f1082 0x8d43a2843302c2 0x12ec29687230a2a) (w 0x3443c4824c90a3 0xa740c383150e2a 0x14b439185150e96 0x65c36782210976)))) (q (q (q (w 0xa7411d485390a2 0x1c8c28a874b10ab 0x1b3c11084bb0a5a 0xeba42bc851032e) (w 0x1c543b1831b1076 0x211406580d10c96 0x15742dd8569049a 0x1d14177818710ae)) (q (w 0x1b3c110852d0e46 0x1f7a3b1c851032e 0x2114065864b07e2 0xc7c2dd8569049a) (w 0x1d8c42b833f0aba 0x65c367822110a6 0x114177818710a2 0x192a3b1c52d0e46))) (q (q (w 0x1b3c17082c10756 0x20ee1a884288757 0x8e40b388458856 0xeac2bb85bb0aba) (w 0xbbc19f884f063e 0x14543a5829d046a 0x84c13686cf0442 0xeae26082750d3a)) (q (w 0x120c2d788130851 0x115439783ab0abb 0x1a740e1820103fe 0x130413682750342) (w 0x14543a2804502c2 0x10cc3b1860d046a 0xeae25d852d0e46 0xeae1d5882b0d6d))))))) (q (q (q (q (q (q (w 0xd3c3b1c0670671 0xbe421584270302 0xb0429982e09027 0x204c18f87e30c7e) (w 0x115438b855d067e 0x5840c386a9053a 0x1c8438e804505de 0x7fc4248213034e)) (q (w 0x1f7436081a10386 0x10d4219804502c2 0x144c29681a70a1e 0x1bda21ac4bb0756) (w 0x1f6c311453388be 0x144c21a85ff028e 0x10d629684bb0756 0x13022aec4550e2d))) (q (q (w 0x1f1c26047db84ee 0x144c21a84b70f8f 0x1f8e29684bb0756 0x8e425081671095) (w 0x1aa414e82210ff6 0x3442c485c30ab6 0x20bc36087070bfe 0x10cc18481870fc6)) (q (w 0x1a3c0cb850f0e42 0x12ec1d58513086a 0x51c31144338a5a 0xc6c28987670b13) (w 0x12ec1d58433062a 0x1f1c2ff44338a5a 0x144c29684b70866 0xeae21a84bb0756)))) (q (q (q (w 0x10ce1f282c909f1 0x13d221ac0830139 0x106c21d4767890e 0x1400180fa8f8f) (w 0x1f8e1f683ac800b 0x1fee1ca83e70759 0x3bc409c3970761 0x212e1c783b09057)) (q (w 0x972427c3910239 0x125a428c043008a 0xbbc3d6485386ce 0x215e20d84388f5b) (w 0x4220d1c1ff0345 0x21440d14859806e 0x3a41d8825d04b6 0x1d461f287508347))) (q (q (w 0x1702428c37b082d 0x3a43e745c18f1a 0xf9c20841a38346 0x1f3e23a84e08f1b) (w 0x16b22ccc59d0b31 0x1f5e27185ad8fae 0xe8c42dc7570b51 0x217e089828e90bb)) (q (w 0x1eea42cc04110b1 0xe421d41f983f2 0x218625882448f77 0x2431c35500fd) (w 0xf9c1d945278a4e 0x219e0cf825c90cb 0x1dd2434c0830275 0xb5c16847758592))))) (q (q (q (q (w 0xb5e18c833685a3 0x2522bcc57b0af1 0x3f201ec037007a 0x1cd207ec0ff0016) (w 0x106c21b40ff8892 0x22e1b6808a8af7 0x1372119c1630465 0x11b4249447188e2)) (q (w 0xc8e17783228927 0xc8224ac46d0929 0xbcc20e432185de 0xc7e177831e883b) (w 0x682183c2ed060d 0x5840d241a182c2 0x125e2368496834b 0x120a240c46b0901))) (q (q (w 0x57c0c0448388d6 0x60e0af81828303 0x2b20c2c15f0309 0x57c0fc40ad8516) (w 0xa2e236885283f3 0xc320c6c1590319 0x55c0b9430d85ce 0x137602f87c882e7)) (q (w 0x13023e4c6810fa1 0xbbc3e047d184d6 0x68e12381a28f83 0x28a000c5250001) (w 0x14dc05145258a6a 0x14d62a881c08147 0x7620e0c5550381 0x15c414141d98ab2)))) (q (q (q (w 0x14de2c2833c8507 0x129a19ec5870679 0x169425345518b46 0x14962e18524894f) (w 0x7622a8c5bb0aa1 0x165c29e41d98b3a 0x28e2cb80a28a7b 0x14d229bc5b30a6d)) (q (w 0x169c2a445358b6a 0x7062cd81c08a93 0x15f22a1c5950a85 0x16542c945558b2a) (w 0x62ca80008ab3 0x5219ec5950679 0xbb400a42f185e2 0x15c6373801485db))) (q (q (w 0x52171c2e30029 0xbcc00a42ef85de 0xd061a0801485e7 0x522bec6890029) (w 0x1b4c00a45858dbe 0x164e37780148b0f 0x522cac6f30029 0x1aec00a45978dae)) (q (w 0x167637180148b37 0x522d1c5f90029 0x1a8c00a45a58db6 0x5630e80148b4f) (w 0xd1a009c013068d 0x241a345b38cb6 0x3e00783468013 0x10721a3c6750b65)))))) (q (q (q (q (q (w 0x58c056441d82ca 0x15c63398570815b 0xbca171c65905c5 0x193c2be42f382ca) (w 0x161633585848afb 0x164a2c3c65f0b0d 0x1a042ca45938cfa 0x165e33185968b2b)) (q (w 0x16722cdc6570b35 0x17bc2d1459d8cde 0x169633385a48b47 0x522d3c6530b4d) (w 0x205412f40158c26 0xa6c14e862a8b67 0x89411185228b6b 0x148e11f823b02d6))) (q (q (w 0x1baa2ddc2fb0671 0x1cf4004800f0026 0x39406d82ec8b87 0x39406d86ea8bf3) (w 0xb0406a824a8c27 0x172c2b7824a8c3b 0x88416587510cb7 0x7ac276467381aa)) (q (w 0xb4412d46758902 0xf8c1ef833c8d13 0xb2416086ce87bf 0x17e4177833487c7) (w 0x1aaa351c0db01ca 0x114439746bb88a2 0x1b5e22886c28da7 0x1b6e228845b0df1)))) (q (q (q (w 0x185a36fc4510e59 0x13aa371c29d0542 0xe741a886758cea 0x1daa373c76d09a2) (w 0x1bbe16082210f12 0x1bce07280db0b4d 0x9123a8c1970871 0x13442854815804e)) (q (w 0x21ae25583b090a7 0x92a436c22b10bd 0x1154395486f844e 0x1294125487188ba) (w 0x21d604082ec90e7 0x13ea43bc4010759 0xb8a43cc2cb07b6 0xcc243dc0b9018e))) (q (q (w 0xc3c3aa43138626 0x6260c4824c8eab 0x1d14004800f0b29 0x20403c809490fb) (w 0x1de03b809e90ff 0x1e52440c0cd0495 0x1dc43af479581e6 0x220e26387ce8ebf)) (q (w 0xeb2265c4cb09c5 0xb644294885862a 0xa5614a84ca910f 0x132e234846509e9) (w 0xbb2444c315086d 0x66c130488b8056 0x4c0078584911b 0xe3c1dd488f8012))))) (q (q (q (q (w 0x6a60d4824c9123 0xbba445c15f1115 0x3c2cb48938026 0x1c3e38780130012) (w 0xb3227cc77109f1 0x3dc1d842cd8ae6 0x13542774573862e 0x1d7e3ac875e912b)) (q (w 0xcda442c38f1109 0x3c4454897862a 0x1d14009887c9133 0x1c14200863a90fb) (w 0x22761b3850c9137 0x227e1da84af0875 0x228606280c70029 0x224e18783171125))) (q (q (w 0x228e2ba87590495 0xeb2452c4550e49 0xcda453c30f07fe 0x2e445048a980b2) (w 0x1d7e161875e9143 0x10ec21b82030341 0xcdc3dc83869157 0x1076237841c870f)) (q (w 0x8619b8021065d 0xcc2456c2050929 0xe5c1784331806a 0x22c626384f4915f) (w 0x125a459c0830135 0xb0412548b586c2 0xfdc1d648b7819a 0xeae1d584389173)))) (q (q (q (w 0x138245dc4f3086e 0xdd420a48bd853a 0x145425f48bf87e6 0x23061e983a0897f) (w 0xe8a3ddc0370f75 0x114434848c38942 0x231e01c857c918b 0xc82464c05d05e1)) (q (w 0xc861d883af06ca 0x232e02a80df0211 0x422466c48709f5 0xd42be48cf81ce) (w 0x10dc296843891a3 0x234e20d84288a5b 0x15f246ac41b084d 0x1f1a46bc0eb01e2))) (q (q (w 0xdac24a48d9833e 0x237620d852c91b7 0x25246fc38f0739 0xbec1ce40238046) (w 0x238e06883a491c3 0x238c42dc85b0971 0x1b72472c2e905ce 0x1d642d448e788a2)) (q (w 0x884474c24b0972 0x23b620d84b491d7 0x23be1f287610751 0x1f4c478c0a705c5) (w 0xb0c3b048f38782 0x203427b48f587b2 0x15dc2e285b705c2 0x88414e85510b42)))))))) (q (q (q (q (q (q (q (w 0xb0c26382eb05d2 0x2036103813a8aa3 0x12e2478c0bf11e1 0xbec36848f78b52) (w 0xa6c30d48f98dba 0x30c47dc2210476 0x29c43d82e30d42 0x115e22b86dc91fb)) (q (w 0x12e42d8853111f9 0x23fe22d86d091fb 0xb9c065885b0749 0xc4421b485b85d2) (w 0x88442a4901891a 0x240e1c7876e90ab 0x35417482e711dd 0x2416230868691df))) (q (q (w 0x241e009800905c5 0x1a1a484c3630275 0x79c0c0490b88b2 0x243e18a8334921b) (w 0x12e2488c28709d9 0x15240b949138b56 0x245e22286e0922b 0x246605380c305c5)) (q (w 0x5e448dc41b0fd5 0x10b617d842c923b 0x1ae248fc5310475 0x244408e48fd91fa) (w 0x244648c84d10a1e 0x3443f483d90ec1 0x1f4a490c2e905ce 0x248436a8923871e)))) (q (q (q (w 0x244437882c305c6 0xa1c48c811c9223 0x14543e984ab09da 0x2fc2fb492185c6) (w 0xb8c49086d91222 0x205613988149223 0x1ba447989110d71 0xde420a48f391fa)) (q (w 0x244622f86d0882b 0x24861d783650761 0x23ca440c2211101 0x52436c48f3814e) (w 0x23c42fb49258c36 0x1e5a478c919124a 0x11543434919898e 0x249e13a86dd124b))) (q (q (w 0xba417380d10751 0x220616588808753 0xbac1748221094d 0x154435042eb898e) (w 0x23cc37686b910f6 0x23ce28984ba894f 0x1ba447884a70de2 0xe3c1d644a791fa)) (q (w 0xeb402183ae91e3 0x1a82494c38f11fb 0x1124343492b905e 0xbec02f8334925b) (w 0x10fc36886dd062e 0x4042608277088e 0x1304138892c925f 0x24b2497c92f1263))))) (q (q (q (q (w 0x24bc2fb84c104ea 0xdac24b492f894e 0x24ce21d8437033a 0xcdc3dc835f001d) (w 0x114c34386d100be 0x24cc20d86dd08aa 0xefe18e86e5077e 0x12ea499c4af11f9)) (q (w 0x10f449983bf0a02 0x22d21dfc31d0876 0x10dc25d83b30a02 0x1b74368841b066e) (w 0x664343845508be 0xefc020819d006e 0xe5400743bf863a 0x1ee41d883b306be))) (q (q (w 0x24ce01b8041066e 0x1b8249ac0f30769 0xefe253892f077e 0x2492497c0410761) (w 0x54c2fb492584ea 0x249636e8925126f 0x10ac49cc47f0301 0xf040078301084e)) (q (w 0x9d442480ad096a 0x123427e81530bee 0x1304492841b11ba 0x1b6425380030dca) (w 0x1a1a1e0c4bb11e6 0xbac350492588be 0x17dc46e892685d7 0x1d8427d80d1090a)))) (q (q (q (w 0x13042c685c90586 0xba417387e907b2 0x249e22a86dc8b93 0x67449dc8b5066d) (w 0x106c3e387bb086e 0x13041388687124e 0x9c4492493d8632 0x1a8449e86d10982)) (q (w 0x1b6428a86ed0aa2 0xf0425d86f10b92 0xefc36a84a70d72 0xf0622986dc877f) (w 0x129e28388ad0a15 0x1bb42a889310d41 0x12ec28985150de2 0x1ae41df86e10db2))) (q (q (w 0x172617d84268a0f 0x24da456c3d91231 0x88411d4925907a 0x141c492892c9263) (w 0x1de21dfc3bf0dc2 0x23ec35045078442 0x23942fb80c1017a 0x1ba425c85b10a62)) (q (w 0x14aa492c6b9077e 0xe3c470492d871e 0x24fe37488e7126f 0x23fa4a0c2f7065d) (w 0x23a249fc6e9127e 0x24fc36a48e98946 0x4721dfc3bf124a 0x1b521e1c4d50786)))))) (q (q (q (q (q (w 0x239617d88e511be 0x1042492c9290da9 0xfc43ca493f8a2e 0x250e06086a08f2b) (w 0x241e372800f120d 0x10aa4a2c1ed0905 0x23942fb49478836 0x103a472c6b90182)) (q (w 0x2394473494987e6 0xfb448348e591fe 0xb0c17048e787ce 0x249405b82e291ff) (w 0x18dc1c783f10fa6 0x17dc47188b70daa 0x88417482e7017a 0x16a43ab85b10ade))) (q (q (w 0x239435086b90972 0xfa426b83c4916f 0x14c445b88fa924b 0x239435084b90b62) (w 0x1c419b48b78d72 0xe7425584ea91cb 0x1a8247dc34d069e 0x1bc437685511092)) (q (w 0x1bb24a5c5130a2a 0x144c28a86f10aa2 0x212435084170aa3 0xfc40a08636929b) (w 0x171c2c583a90daa 0x145437886ed1232 0x17dc1e984170a26 0x1ec09543a9929a)))) (q (q (q (w 0xa7e14f880a8257 0x22dc37483a9081d 0xb0c12543a98d72 0x3444a6c2211017) (w 0x22dc25d86e8929f 0x21ec17586f092a3 0xca42c18391124a 0xefc35c82e505ce)) (q (w 0xbae1d4836f00a6 0xca22c1c39511f9 0x160c36a88e30b02 0xba4173805305d6) (w 0xea41b786b905ca 0x1a842a8841085cb 0x22dc37486b90182 0xb9636882e50bee))) (q (q (w 0x22aa174c94b0975 0x1b842d7893d0656 0x144c13b8449124e 0xb9417484bb0982) (w 0x22dc37486b90dca 0xb9626f81a70752 0xba648383751221 0xf12172c3a905ca)) (q (w 0xefc17284a9095e 0x12ea172c3a905d2 0xb9437682e98a2a 0x23ba172c8b70dd2) (w 0xfac37886370596 0xd7c36a890707d2 0xea435c82e511ce 0x25442a8892a85cb))))) (q (q (q (q (w 0x1a1c45b86e90d72 0x23541e042e585ca 0xd3c36884470dc2 0xea4172837b069a) (w 0xbae14e823885cb 0xca617281530db1 0x10ea195c3970775 0xea618a88ab1266)) (q (w 0x114437443bf8836 0x154618883368783 0x160602d806505c5 0x17da2c1c1990375) (w 0x186a194c329017a 0xb9436c8329029a 0x1c408381a285cb 0x245a0d1c0e90776))) (q (q (w 0x1f743748335062a 0xe5c0d1432985ca 0xca402e82e30462 0xe541d741a385ca) (w 0x68e05f81a285c7 0x7e2194c0e90fbd 0x6f412e825f045e 0x1a1c0cb82690376)) (q (w 0x1b9422584610dc2 0x12bc213463785ca 0x1ba407486368d73 0x68c36882e50fba) (w 0xb9413489048dcb 0x1604118825c8ddb 0x11843708687032e 0x3a437686f18896)))) (q (q (q (w 0x1bc417240e985ca 0x1b4407486e48ddb 0xb943ee86e90346 0x10ac486842681d3) (w 0x1b82372c4af0347 0x59c215841b089a 0xa6c2d88531047e 0x2f430d84b90de3)) (q (w 0x9b437482690d0e 0x99617282650d42 0x422350c0bf0dc9 0x3a436a826510b6) (w 0x186c378868681d3 0x3a405a80bd0b02 0x6ea074c4b91286 0x13043744581832e))) (q (q (w 0x3a613280e90c37 0xf02132c6ed0c6d 0xf0607486dd0982 0x9b4134890b0dd1) (w 0x1b7417283c10c6f 0x65c34340e981d2 0xb9422084590dc2 0x1b5603883388783)) (q (w 0x972376c5110ed9 0xf4c20746f1832e 0x12c43e0843a8edb 0x116412e86e10d0e) (w 0xbf436e83c10882 0x1ba413286d105f6 0x3a417286590982 0x116423088f884cb))))))) (q (q (q (q (q (q (w 0x9b413486e90d0e 0x99607482e504ca 0x17e418286370db9 0x3a432c82e504ca) (w 0x1b4418284568783 0xb9413285f905fa 0xf0430d80e90cb2 0x99616c826081d3)) (q (w 0x22ba1e0c2d310d9 0x115e1d983af063a 0x9122fcc1fd092d 0x602115c1790456) (w 0x106c3c7402b8056 0x186e0a985bc848b 0x18de0e882ad1129 0x2400780130b45))) (q (q (w 0x29442146598c0e 0x476144811c8d0f 0xa261ba837b001d 0x742368c2d1104d) (w 0x13b427581eb050a 0x2a41208232850b 0x1b761ca88b88483 0x6e2370c11d0269)) (q (w 0x1f0603181750432 0x5ca421c4af0a55 0x42a480d70312 0x12522a4c5570aa6) (w 0x1f3224ac20706da 0x193242dc2c307b2 0xbaa436c27108aa 0xe8a175c15702b6)))) (q (q (q (w 0x66c42b487b87a6 0x225618a87c690af 0x19a2457c3d31109 0x114432e866d123a) (w 0x1174326845b088a 0x34412648b78cee 0x239e25787ea9173 0xed2477c4b90ced)) (q (w 0x2222218c4b50862 0x20bc32648f98836 0x241e22f865c920b 0x242e161856b09ed) (w 0x243620d82430fd5 0x193433484490cda 0x21b6260827110da 0x1972482c45f1209))) (q (q (w 0x21b645b890510da 0x1ef443682eb0ca1 0x24161b3831e916f 0x245e3c789118872) (w 0x10ea48ec4550cd1 0x1992493c1990632 0x24ae0a984bb0a26 0x241c1ce82fb1239)) (q (w 0x19fc26385a10712 0x156c0ae815b1256 0x16ac25c867705d6 0x19344368651116e) (w 0x16ac25c867704d6 0x22e432a415d916e 0x15a40ad815902ba 0x534308415d916e))))) (q (q (q (q (w 0x12ec28980bd0cca 0x19443ff867f11de 0x5742f685ab10da 0x56445b85690caa) (w 0xbac13688ee85d7 0x22dc2d5815d0bda 0xbae184884682bb 0xce2308c8b71225)) (q (w 0xd3c2134847869e 0x19dc0ae84c09173 0x1ec411e415d8c22 0x19440ab815b0972) (w 0xba433d461190da 0x54c33248ef82ba 0x15a2477c8ef0ccb 0x56c0ac87e70502))) (q (q (w 0x55e436865102ae 0x17b40ab87dd0ca9 0x12ec287867f11de 0x8e20abc15d0cf6) (w 0x85c21a415b8f66 0xa06308867682bb 0xd7c20b415782ae 0x1846078813a886b)) (q (w 0xc541df82590f8d 0x19a432e866d1122 0x115422f84490982 0x55c3308671034e) (w 0x19ec28a866484b3 0x19fc3ff8569116e 0x12ec3e886551256 0x1934436865102b2)))) (q (q (q (w 0xefc336415984b2 0x117c22486690cba 0x9d4136864d08aa 0x19c40ac85ed0982) (w 0x1e420abc1570cc2 0x37419541598836 0x55e0ab828084b3 0x2512074c0e90bed)) (q (w 0x1444373428186aa 0x17b628787808657 0x17de34c806f0bc5 0x193634c805f0dd5) (w 0x2262328c0a51025 0x5c411e46558026 0x157e288855e82e3 0x105a25ec26b0979))) (q (q (w 0x344081465d8702 0x19960fe88b48cc3 0x932334c729111d 0x1c0a336c0d3044e) (w 0x123c21e467188b6 0x19ee27e84b48cef 0x1f3233fc48f0a19 0x1b9e06a83e50596)) (q (w 0x10423c8c0db0b49 0x1f5c25c4435886a 0x88445182e08faf 0xc543fd48138586) (w 0x13341ee84f48ff7 0x21b647484f6899b 0x222bfc57f0619 0x221a447c37f06f2)))))) (q (q (q (q (q (w 0x55c29148878a22 0x147e0ab851e8a47 0x2293c1570a4d 0x55c2ab400182ae) (w 0x154e0ab85528aaf 0x70229ac1570a69 0x55c3d541c182ae 0x55e0ab85488f57)) (q (w 0xcd22a4c0b70af9 0x15340c6489985fa 0x246c385454d8002 0x1d42451c6f50e12) (w 0x3c2d248b78836 0x23be38e80130012 0x241e1cb80ef075d 0x2062489c16d0479))) (q (q (w 0x2bc427481982c2 0x14dc2c883d0815f 0x164618e843a8a6f 0x63c3fe484f8332) (w 0x1ff6135825f04b6 0x247611080d10495 0x24ae237846b0b91 0x10f2499c039063d)) (q (w 0x11421b493d8612 0x11bc23689438872 0x24d618e8934928b 0x1d724a5c0a50211) (w 0x24ac37f475d898e 0x24ae22386ff8e52 0xe9a293c5270afd 0x238a1d3c2610612)))) (q (q (q (w 0x109a2bfc24d094a 0x724015c4290056 0xe8a0e4c46f08d6 0x29c177495181a6) (w 0x11b43a840298052 0x208c124475188de 0x16c42d4856f0ee2 0x34443988e28493)) (q (w 0x16a43ab85b10ade 0x21ce070825e9047 0x1ca23bfc77f05c1 0x24ba4a9c1c90886) (w 0x11ac214492f808a 0x1124399446b88de 0x10e44a281a092ab 0x73e23781cf08da))) (q (q (w 0x13824a2c69712aa 0x254c34b4955898e 0x1ccc260827504e6 0x12ec28a871d0a5a) (w 0x1c724a9c46f08da 0x254c303851502a6 0x14c442a46078976 0x1d744a9c5cb0e3b)) (q (w 0x61c3ff49578586 0x11b43a884390d92 0x10fc399475188de 0x11bc23688bb12b3) (w 0x11b445d87331256 0x73c4ac492b88de 0x73e260826704e2 0x1d44399c9570e65))))) (q (q (q (q (w 0x16fc135856f0d92 0xa7422a87cf0d2e 0x131c26081cf0d62 0x181c3a0892b0e8a) (w 0x99c1388944839f 0x10e439946978982 0x72413581ad0d92 0x1ca423586970d62)) (q (w 0x13044958745039e 0x11bc23686070e82 0x73e15b88728393 0x24643b087650cb5) (w 0x8e2235c2c301a2 0x1e6c170446d82da 0xadc48e446f8eba 0x196e01381808c0f))) (q (q (w 0x8e234bc2910475 0xe0420746b18446 0x1ca626387668d93 0x1bfe228845b0dfd) (w 0x344018802f0afd 0x63429a854a805f 0xb1c15e85568aff 0x72437f873c857b)) (q (w 0x1bfe0c3824e8393 0x221a399c1850371 0x67c21d473d87ea 0x11a423385a08e83) (w 0x1686040804688cf 0x154a14bc2970d61 0x8fa15dc2bb058a 0x28a151c1690546)))) (q (q (q (w 0x123c2af40a381a6 0x157e069886e8aa7 0x742358c47d0301 0x7242d941d18392) (w 0xab60e482ac8b67 0x16ba154c1c90551 0x72441245af8392 0x7e60e481f88e8b)) (q (w 0xaaa168c1c905a1 0x72434442ab8392 0x260e480088d13 0x4a007c1c9001d) (w 0x72444940138392 0xa160e482848ea3 0x1b421d4c1c90751 0x7241df46d18392))) (q (q (w 0xa260e48288877f 0x223a31bc1c90c6d 0x72432a475d8392 0x1d860e487fc8cab) (w 0x169a0e4c1c91031 0x3c412f47fd8012 0x209615f85569033 0x21be00480130b35)) (q (w 0x21f2439c0130b25 0x1672443c37b06ea 0x223e0048013001e 0x1ff6009800f0ff9) (w 0x224e00480130af9 0x4ea495c2db03a1 0x22606f80890dc2 0x21ca370c29d09c9))))))))) (q (q (q (q (q (q (q (q (w 0x155a439c009001e 0x19fa4a2c2930532 0x2ec2d2467f85b6 0xb3c0e840b18162) (w 0x21c023495985aa 0x3c00a40878322 0x13b20c8c0090026 0x5bc11c495b8556)) (q (w 0x3c449416f8532 0x21be007886e9127 0x257637884b10f1d 0x20624afc0a50b4d) (w 0x3c42d24819832a 0x122c27b496181d6 0x91414588b692c7 0xfac1f987fc92cb))) (q (q (w 0x13dc24c82e092cf 0x138415282bd12d3 0x7424b5c4c7053a 0x2032408c9591022) (w 0x1e3c21c828b05aa 0x25b602d8586901b 0x25be07880eb0dd5 0x10e2488c9110875)) (q (w 0x81414549718516 0x2574378875b04be 0x5dc410495d832e 0x36406f86ea92e7) (w 0x8040ff813a92eb 0xde41bf85c283ff 0x74440283c08403 0x25de1f985c28783)))) (q (q (q (w 0x74243fc05710fd 0x20840e8497988fa 0x7dc155822b10c2 0x166a115c1bb037e) (w 0x16c2ca42ab81b2 0x10a41a884829043 0x10e24bdc42b10c3 0x25fe27b897d890a)) (q (w 0x8ae0bc87c50455 0x26060c98217036d 0x19d243fc21910fd 0x121421e498386f6) (w 0x261e246831e930b 0x125609d84950a19 0x1d82286c37b0b85 0x37c155476192b2))) (q (q (w 0x37c06c85948557 0x6ec0fb81a49313 0x245415d41a5837e 0xaee16a826083ef) (w 0x230248ac19712ca 0xfd420848c18612 0x2636145878e9317 0x5ca4c7c3091309)) (q (w 0x264611d823d0532 0x209a412c2b91049 0x1e72413c48f05b6 0xb244664993855a) (w 0x265e01f831e932b 0x12441b5836d0ff1 0x81c20287c686db 0xdb424b8203040a))))) (q (q (q (q (w 0x1fe648288aa880b 0x148a482c2030f8d 0x1ac421542a38546 0x114c3954523884e) (w 0x2666020843a8d63 0x1a2a462c45d1189 0x117430a499b88ba 0x267e22e869c933b)) (q (w 0x1f124d0c4510e2d 0x123c21c47c580e2 0x269622e85f09347 0x1a4a4d3c45d0d05) (w 0x5ec4a349a988ba 0x7f442b49ab85fe 0x26b64b8843a83fb 0x4ec09983eb0ef5))) (q (q (w 0x26be22287248ef7 0x268e0e881c91345 0x10a23fac2f90fe9 0x6020f1c02b03c6) (w 0x76c21449b18006 0x134c27741db8056 0x26d60c3898e9367 0xab2169c2d31255)) (q (w 0x86a368c6d1091e 0x7ee04f809703f6 0x25122d9c9590b65 0x13544bc492b8002) (w 0xb760e382dc928b 0x121424388dd0c05 0x23362b588cc92f3 0xab24dbc40511b9)))) (q (q (q (w 0x13c2413c4ed104e 0x13c615684ed128a 0xc7a15dc19b0575 0x125c21c8437033e) (w 0x26e62478856928b 0xbe41be807b06ad 0x223431b435788f6 0x1dfc11d488d92b2)) (q (w 0xaaa3bfc2210586 0xb9c29342ab81c2 0x28e11380a285cf 0x222113c2a90781) (w 0x12341b640898016 0x28e1c680a28553 0xa12044c3450111 0x1982142c8530aa6))) (q (q (w 0x9ac2fa405380a6 0x23cc306436d84ea 0x149e1f289948783 0x32c0c384050871) (w 0x106c279894d0ffe 0x1dac2b58526880b 0x65c40645278586 0x20361f589768aa7)) (q (w 0xcdc21e8363092d 0xc640cc8047010e 0x25644348810810f 0x5340a985e89023) (w 0xc640ce87c690d3 0x106c24688ba833b 0x2656406841292ef 0x1ce24ddc45d0d1d)))))) (q (q (q (q (q (w 0x266a4dec69d089a 0x26d427d499b88b6 0x1d5c1ec87e90492 0x1a52124c5a90ee2) (w 0x117434249b588ba 0x27061f58410937f 0xbba4a4c3751291 0x1e7c38c49c38632)) (q (w 0x98415b84fa8f3f 0x10ec21e84b1090a 0x1fa41d183090196 0x27161ec87570ee2) (w 0xbca4e3c0f10b29 0x272600780130012 0x13b24d7c451135d 0x114431249cb8952))) (q (q (w 0x260e4c18338939b 0x25924e7c4510cd5 0x111435649d1840a 0x2756149823a93a7) (w 0x18644d181cd1325 0x111437d49938cae 0x276625d870093af 0x1c5a4edc4530d15)) (q (w 0x277e39589dd85d2 0x276637b851513b1 0x1a3a4efc45513bd 0x277c4f0c69905d2) (w 0x143c41349df82a6 0x1fbc2f8482789a2 0x148a4efc9df13c7 0x279617d87eb004e)))) (q (q (q (w 0x117c4ec49e78836 0x27664ef815313ce 0x103a4f4c45f0e01 0x279c4f449eb86f2) (w 0x27824ecc9df13b2 0x1fc24ecc9d902a6 0x106c4ec85f113ca 0x1642d049d993be)) (q (w 0x67c18c80f113bf 0x27b6013883493c3 0x277a4f7c45d13b1 0x258a4efc19f0632) (w 0x1eec04a42c7858e 0x12b425884ef03c2 0x27c60cf808104ba 0x15f24f9c4550c49))) (q (q (w 0xacc03c80c313e2 0x16ce32785b3016e 0x18542d980c311ad 0x53c0a386310ba6) (w 0x12dc13e89ef0282 0x16ce4ec89bf13b2 0x235e1f980850275 0x26fe05b80c30b49)) (q (w 0xd6c018832705cd 0x12941128765074a 0x2692018c2910476 0x230a173c9d90b66) (w 0xb32193c43307ca 0x17e40dc41c18382 0x79c0f081b8859b 0x54c3e8871e86b7))))) (q (q (q (q (w 0x54c36043a585ce 0x12f21d2c3a50867 0x14ac2e144bd8a2a 0xad22d9c4ab09a6) (w 0x8bc3c7852b0e8a 0x256413084b10966 0x16cc27684eb03d6 0x12f433c8197117e)) (q (w 0x1e3c15d828a9187 0x13b44e584ad0872 0xdfc33a49a5832e 0x154c20984a90836) (w 0x85c45946758e7a 0x51c31482ad00f6 0x178c33a880d06fe 0x19d633c89a5029e))) (q (q (w 0xbf44d580691305 0x230c45f896f0b66 0x1cf433a45b3897a 0x65c48b4675897a) (w 0x22cc20d86b09167 0x16cc380867501e2 0x50432384bd073e 0x193404345b3897a)) (q (w 0x69c05b80c30dd6 0x51c314464d897a 0x193625e864d0ceb 0xce41c883110a19) (w 0xbf403487d3066a 0x143625e864d12de 0x2512326c1c30e65 0x235c20684b102ba)))) (q (q (q (w 0x15c4ac881104c2 0x2dc06186eb10fe 0x19d42888679032e 0x12f40a785e3073e) (w 0x22cc25787d28ceb 0x143433a80f112de 0x143625e8511073e 0x191a33ac8b50871)) (q (w 0x16cc28688118282 0xba436544bd897a 0xe9617383a5097a 0x54c16f84f70e45) (w 0x272c2628439090a 0x16a43b8819709da 0x269225ec4b90f02 0x272c268878f05d6))) (q (q (w 0x12940a9863f09da 0x1d5c29884bd0476 0x12e42d881410b52 0x6e4031896085d7) (w 0x177415682170576 0x53c33386230c7e 0x87c0b3814702a6 0xbac148823b047e)) (q (w 0x12e42d885310282 0x54c35442eb832e 0x13ba175c2eb097b 0x268c0b381b903c2) (w 0x58c258822f047a 0x14362688197043e 0x18bc168835b09dd 0x65c286826504c2))))))) (q (q (q (q (q (q (w 0x12c43dd435b89a2 0x65c132835b137e 0x2582132c6230c7e 0x188c31f82650186) (w 0x19dc25288c084cb 0xa44156823b0cfe 0x199c31f862304ca 0x1d5c0a0814702a6)) (q (w 0x12e42d885a90a62 0x20d2132c4d1032e 0x12f21adc41b02f6 0xbac25b851b04ca) (w 0xe9a132c2e7074a 0xadc242843d0eb6 0x2714250875309ea 0xbae3b8875707b2))) (q (q (w 0x1e3c0b383670599 0x87c258875b047a 0x263421c42cd832e 0x13d6332843c874f) (w 0x19d2286c4510bbd 0x794277809f0952 0x8640cb81b903ce 0x16cc03786da8b67)) (q (w 0x19944e789588ccb 0x98448a82bb0a1a 0x1a41774665832e 0xb343c787bb1166) (w 0x58e0b184b10462 0xb36316849b09ed 0x128c16689cf0559 0xadc148823b05c2)))) (q (q (q (w 0x98415d89150cca 0x15e40a385a90ee2 0x16c42988163032e 0x1e3a166c39f0972) (w 0x25a179c2f305de 0x4bc240875d06aa 0x135414784ef0236 0x20c01181b88237)) (q (w 0x1f0408d81d1042e 0xbcc1ad80c30b9e 0x8e07580f1032e 0x65c0b281cb074d) (w 0x25640ba85808237 0x3c407582f304ae 0xbcc00b80310046 0x3c407581030092))) (q (q (w 0x1d5c21782cd0196 0x58c29f81470b52 0xe7c25c85b10a62 0x274445b40238236) (w 0xc422886408063 0xec04b40318282 0x2ac093834f01f6 0x18dc26a828f0902)) (q (w 0x98408d85b303a2 0x85c399403b832e 0x1401d81c30157 0x27201dc19704c2) (w 0xc7c10381fd0702 0x22dc4b283670086 0x2ac15640fb848a 0x12407d803b0566))))) (q (q (q (q (w 0x98406580050206 0x8c30785d10062 0xe7c0a781630236 0x14c429f81470282) (w 0x160cb84b90b62 0x183c31781eb0da1 0x1344288873d09d6 0x5040a380050f3a)) (q (w 0x81c0948132800b 0x256415d80238eb6 0xc60cb82b3055a 0x269401881470c2d) (w 0x185a018c73d0ca6 0x3ac0a385a70186 0x245435d403b81e2 0xd441ce40ab8e7a))) (q (q (w 0x12cc277855312ce 0x1cf405584ad0962 0x2564011888c81f7 0x3ec27482b3055a) (w 0x1dea011c653032e 0x1e3c14582d5040e 0x1cf40cb84b10eb6 0xec01880230156)) (q (w 0x5043194023800a 0xb9c1d280050046 0xd34183400584ca 0xfac17b886e8047) (w 0xe0420789490672 0x8944b1892a8063 0x8fc11e82df0946 0x160c05b82ec8077)))) (q (q (q (w 0x1b3c01d81670856 0x106c4b9835b1326 0x1af4026804b0dae 0x186402485d70062) (w 0xb940a38103029e 0x1dc429886c70cae 0x14fc0a086350b52 0xa12018c4b90b62)) (q (w 0x2ae268851107ea 0xb8427382b710bd 0x84427881d1055a 0x10a44c0821f046e) (w 0x151c0b3899102e6 0x107c0d3851f0076 0x21a01dc41b12e6 0x23841c9859b0f76))) (q (q (w 0x106c065845b0d7a 0x18d405586d706b6 0x1a7c01886570282 0x1425b827b0866) (w 0x1af2002c2e7074a 0x1504086403188b6 0x23841c982f281f7 0x1efc122831906b6)) (q (w 0x17d42f7845b0bf6 0xf12086c2e7000a 0x116c2fd411b87d6 0x4343e886088253) (w 0x1617380050bea 0x12e4242893d1045 0x1bfc068877110da 0x18ca086c0d10eb2)))))) (q (q (q (q (q (w 0x54c0a086a90156 0x58e35b812f8ca6 0xbec0b9c3810671 0x43608688f682eb) (w 0x1240dd41eb8586 0x14fc1268661030e 0x59c25c85b10ade 0x58c06882210f6a)) (q (w 0x12dc123827b03d6 0x119c29a4163800a 0x6342a6854b071a 0x6c01781d704fe) (w 0x934330893103e6 0x14fc2988757123a 0x12e42d885a90ade 0x91c17282210f6a))) (q (q (w 0x2dc2d3401b81a2 0x1ed40d4801a805f 0x1d7a0d4c0d10442 0x1aa435b83810eda) (w 0x17540688153025e 0x1a0c029804f0d4a 0x15bc29f86610352 0x58c25c85b10b52)) (q (w 0x1202027c005085e 0x74431b81130256 0xea089c219042e 0x66408986eb0142) (w 0x59c06181bb037e 0x1cec11d823d0522 0x18a432382e90cf2 0x172c174827b0bc6)))) (q (q (q (w 0x1d642b787bd0aea 0x25340a081470ad2 0x884027824705ca 0x1406881030092) (w 0x40c025804d00a2 0x253201dc00501a2 0xec095c5390eb2 0x1f1a01dc00501a2)) (q (w 0x85c089841b12e2 0x16940cc81138372 0xa440b380c3016e 0x1ef4333823b047a) (w 0x15a431f85dd0c46 0x25340a98141028e 0x40c02484f30442 0x40c028812f81a2))) (q (q (w 0x34401d812b01a2 0x2ac3a4403b800a 0xba4028c6790c8e 0x209c39140ab8282) (w 0x188c38f86670c7e 0x4ae0a0814702a6 0x4aa0b1c1530e3d 0x13c01d812b8156)) (q (w 0x1c8c34b85ec8077 0xbdc40641a982a6 0x178c1c0840f0672 0x4bc17486470e02) (w 0x1240a0803b009e 0x14068814f0206 0x58a01dc04f0256 0x14e43ac894d0156))))) (q (q (q (q (w 0x1402780d10076 0x1d644a680ab0352 0xec29d85390f7a 0x14110804f01a2) (w 0x1acc17484bc8077 0x1caa01dc04f0076 0x14c38089e71226 0x15a42b687bd0a7a)) (q (w 0x142029c6990442 0x14c110894d0c3a 0x9dc260816301a2 0x13c01d8005048e) (w 0x9dc25f84bc80a3 0x14402786b3048e 0x1efa01dc0050076 0x182422d85fb1236))) (q (q (w 0x13e30487b502ce 0x14614c82110efd 0xec2f9804f0009 0x1dc43a98248809f) (w 0x1fa2029c3d90b52 0x153418481710a42 0x35c0c381f5087a 0x10bc4a687ff0abe)) (q (w 0xb0c110824705ca 0x34c00040ab890a 0x16340b8885b01ae 0x2ac2b4856d0f7a) (w 0x25e402885570c02 0x1d4c27d84cf0916 0x181412382e50f2e 0x69c16183d90442)))) (q (q (q (w 0x17fc4db87b680a3 0x59c08985e88157 0x8ec11e82910536 0x17ec03784f30bde) (w 0x17ac06581870156 0x14c430e894d0ffe 0x173402885cb0ade 0x884123839f02aa)) (q (w 0x1fba028c5ff09e6 0x2ae16184fb12f2 0x244c06589b70c01 0x172c2b78531129a) (w 0x17c40a285eb0156 0x884123839f00a2 0x17fc1ec84f30be6 0xec002804f05d2))) (q (q (w 0x143c2860c800b 0x25fa002c03b009e 0x98201dc4a9098a 0x4c176404f8966) (w 0xc141808347001e 0x2ae22d861e80a3 0x1a62069c6b10e01 0x118437b411393d2)) (q (w 0x4be22d86a48257 0x134c0b8c3910fd9 0x7ae068885a8353 0x23d40f9c56b0f99) (w 0x8961ec82c3129a 0xad208bc1170025 0xe2c1d14237850e 0xe344a8424587ba)))))))) (q (q (q (q (q (q (q (w 0x99602886008493 0x18e213dc45b0c51 0x39407087c9064e 0x8ec10f86f10196) (w 0x16a429887570ee2 0x9a412384b90b62 0xa1602d810884ff 0x9a413f86130dd6)) (q (w 0xe7420d8306850f 0xf0c1288391096a 0x4d409d837f0402 0x9463758081081e) (w 0x1f41ce8959009d 0x20341bf809706a6 0x232c040805504a2 0x4fc0a586470bc6))) (q (q (w 0x67c3098679017a 0x116c05f80b50dd6 0x13e05e827b064a 0x8ec15184a3058d) (w 0x9fc29887710d1e 0xa6c01685b10b52 0x1c6c39185a50972 0x404074871f0c46)) (q (w 0x9ee134895c84a3 0x5431480e5133a 0x279c2c2427f800a 0x5b62be858702da) (w 0x1a2c2e989df0c61 0xb8409f8213042a 0x3940cf8261056e 0x8fc11d821f02da)))) (q (q (q (w 0x12e42d885790a62 0x277c2f1416d8536 0x1c0409f814b0c8e 0xa1c0b686130dd6) (w 0x944027827f0536 0x1405a80bf017a 0x2d405f85a4809f 0x1acc13d89a682db)) (q (w 0x2172128c04f000a 0x18cc25c838907ca 0x32c37980e10fa6 0x13c35b86b304a2) (w 0x141c00a404f800a 0x20404b40158b36 0x183c283863484a3 0x1b9c09f861884f7))) (q (q (w 0x187c28386bc84ff 0x9fc22d827b010e 0x14c42d487710eae 0x1b3a143c4b90b62) (w 0x54143862d0a0e 0xa1e25c85b10a62 0x1b2a147c221123d 0xe4408d42a39262)) (q (w 0xa0c100810b09a6 0x14d4040809d099e 0x854108854b0bc6 0xb840f8818d0416) (w 0x1e1c3ac85770ffe 0x10bc151855b0f7a 0x884016873b034e 0x191c3a486cb0586))))) (q (q (q (q (w 0xa3c2c785cb0dce 0x1bac36587a10536 0x2f408382870e92 0x69c00280b5017e) (w 0x1b3a016c04f04f2 0x46e1f1827f0ed6 0x42402d805d1335 0x12e42d88531002a)) (q (w 0x1a64109877e80bb 0x1bac314829b050a 0x2f402e87490d96 0x13c01680b5017e) (w 0x21c097402d800a 0x3543af88f680bb 0x17413c408787ca 0x2d405f85a7020e))) (q (q (w 0x1acc34f80870c66 0x52c2ea405d8d6e 0x169c3d1805d1196 0x18cc00280b5017e) (w 0x1adc359869f010e 0x52016c04f005a 0x5637584b90f62 0x1d5c3b8811b04f5)) (q (w 0x16c42d4856f0a62 0x4fc323405d8972 0x5406f805d0c52 0x5605a80bf017a) (w 0x3a02ec361086d 0x52083c34d06c2 0x560168005009e 0x36406f80bf0b4d)))) (q (q (q (w 0x1acc34f80870c66 0x1401680150d6e 0xec2764015809e 0x146c0c3828f0522) (w 0x1c8c2b787ff0586 0x21e06b8188805b 0x16c42d487710059 0x1aa438f86c10972)) (q (w 0xe7200ac04f002a 0xd1c016c2f105da 0x3c027c0090026 0xa6c05e862281af) (w 0x11b420287168237 0x15dc31f87590f7a 0x204c17080d50aea 0x1f7436082210586))) (q (q (w 0x1a3c109839f0236 0xba43548723107a 0x11b200ac005002a 0xe441ce40d58442) (w 0x7c61c884b48313 0x11ec00980090191 0x9ee178839c84f3 0x249406080bd046d)) (q (w 0x275a11bc79d0722 0x294064427f88b6 0xa163c4891c8507 0x1bea143c34705e1) (w 0x1a4a148c45f0892 0xa8e148868b088e 0x180a159c87b0a15 0x189215ac6270292)))))) (q (q (q (q (q (w 0xb1e30082bb817a 0x1852166c153029a 0x117416ac5f1017a 0x184216fc153029a) (w 0x132c3a142e78102 0x30405f852285e7 0x1b941ce432785f6 0x106c2e4870486a7)) (q (w 0x1b521aac9bd08c2 0xddc2a8438985f6 0xe9625787f48747 0x271a1d3c0810b29) (w 0x270c19a40eb81d6 0xd6c03880b505f6 0xf8e22d87048787 0xce418c80b505d9))) (q (q (w 0x273c03880bf066e 0xd3421343e58db6 0xe0e1c1834d869e 0xf0e48d815f0785) (w 0x180a029c0530971 0x25b41154405888a 0x116c2fd826f0166 0x3c1d2852a8457)) (q (w 0x62419a835d0646 0x101417d80710712 0xb32191c9af04fe 0x2f4055438988a2) (w 0xc8c0a683890786 0xe261cf82df02a6 0x5e41ad891b0455 0xc8c1c480050f7e)))) (q (q (q (w 0x8ae16f839f02a6 0x1faa16fc00905e1 0x12191c15f02ca 0xe2648d83c302f2) (w 0xcba1d2c3911035 0x1832219c3390072 0x3c413044678f4e 0x122e22289a888db)) (q (w 0x9ea258c0b51041 0x2fc0078051068e 0x144421a8237016a 0x8de376847d08f6) (w 0x1ac08480bf0f91 0x238213dc6cf04d2 0x88c4ea44b391ce 0x17c14483388447))) (q (q (w 0x6241c9817b0b3a 0x9fc17d88e10966 0x122c2228719135e 0x11418f44cf8456) (w 0x268226ac4370872 0x12bc49344eb8456 0x13c627c85a889db 0x6e2236c19f08d9)) (q (w 0xcac2fc84dd0486 0x13b419b843d06ea 0x168c18c819900be 0xcae06080b9018e) (w 0xe044e6814b0a19 0x1446280bd07ca 0xf9627586db099e 0xcac06281471399))))) (q (q (q (q (w 0x13ac1f286db118a 0x13a40f1432b899e 0xf9622d86f683c7 0x8dc00a44dd8456) (w 0xcac267822b000a 0x51c30f423789ba 0x116c2fd80c509bb 0x1211bc2370182)) (q (w 0x133c1c4841b064e 0x26ea193c2370656 0x133c11b83890456 0xc64197422b8656) (w 0x62405c82f10512 0xc9c0bf822b11c2 0x8dc48d82fb02be 0x1cd2115c4cf0656))) (q (q (w 0xc9e3808237888e 0x1a12195c0d10449 0x1c9a1c4c69d0586 0x116c22886fd02b2) (w 0xfbc3ef4159936a 0x23cc0a9871a899f 0x1d0c36387dd0c0a 0x9ac22f869489d3)) (q (w 0x1cea275c6fd0982 0x1c3439884e902b2 0xfbc19441598d8e 0x13e6222815889d3) (w 0x13e627c84c10e75 0x1a52283c1530c09 0x99c131873b089a 0x133e267871a8a1b)))) (q (q (q (w 0x16ac35785b91179 0x23cc39d84b90a1a 0x1436363846908c6 0x143439f851110a5) (w 0x1c6c1f784cf04ae 0x1c3436384f90a0e 0x22f20acc1590e86 0x51432242578b5a)) (q (w 0x13a438d83290802 0x1c34363874302b2 0xca61e9832882b3 0xbca267c8bd0d5d) (w 0x1b1c27983290efa 0xca636387dd0e76 0x24a4274c7d30ae1 0x1b1c3868907071e))) (q (q (w 0x19140a0860489f3 0x56419484f907e2 0xf4c3ef43298e1a 0xbcc1ed864501ea) (w 0x13cc25c85a90ee2 0x1c340ac83290e36 0x13ac39d41598d8e 0x9ac224869485e7)) (q (w 0xca618a87310982 0xca4415857309d1 0x56439d82f3071e 0x7fa0acc6c70e1a) (w 0x11412781a10196 0x106c21b8439030e 0x1f3c1e984850d56 0x1dc42dc891909ee))))))) (q (q (q (q (q (q (w 0x1ab42ba85770eb2 0xb0c109846f05c2 0x1aa428986b7098e 0xa8409f8633029a) (w 0x185c35a86830fca 0x9cc13682750202 0x15dc3de89308343 0x6842da821305c2)) (q (w 0x188c289862c83ff 0x13dc24c88bc849f 0x156c29887710b7e 0x131c110823b0efe) (w 0x1a3c289869d05e7 0x16d413a81ff0d36 0x23cc34741ff8342 0xd4447743298712))) (q (q (w 0x12bc1b484290856 0x1dbc17183b30276 0x55c383840101c6 0x404074816702d2) (w 0x55e38b871b0442 0xe0c477806100ed 0xea42d281c70436 0x20c01f8369092a)) (q (w 0x12ac2578397015e 0xb8c1d981370276 0x23cc20080e30ede 0x76409184e480c3) (w 0x55c000882508f2 0xafc15b810101d2 0xb0431f871b0572 0x156c3ac856108aa)))) (q (q (q (w 0x88411d85310b7e 0x1cc0ec40018426 0x1441a9407388f2 0x37c040813b07f6) (w 0xf243d5835902da 0x1c6c08080e9079e 0x1bdc17d88d480ef 0x6ac0c5845f0e32)) (q (w 0x43c23981250032 0x150c03b84e309ca 0x5c0b58073104a 0xae415f82b70002) (w 0x1c5c160863f0e36 0x15142b0854f08aa 0x177429885bf0ac6 0x84c110823b0296))) (q (q (w 0x37c09b400191e6 0x22ec21485011116 0x1c64239841b11aa 0x42c090818b09ca) (w 0x405080a30cda 0x17740308707010e 0x14c43ac85bf0296 0x1c5c11d855b0ac6)) (q (w 0x23cc390863f08aa 0x68411085b504e6 0xb0c12782c1056e 0x9d413681ff0652) (w 0x661f5840e8003 0x41405a83a70275 0x1441f5840f070a 0x18617d8301060a))))) (q (q (q (q (w 0x27aa039c6a10739 0x1cc030807787e6 0x1154397814b0bce 0xca400087230c96) (w 0xadc16182c1049e 0x9cc136827503fe 0xfcc484840e8003 0xe14053887480c3)) (q (w 0xfac20781370276 0xc0417d806100a2 0x70c16e4061860a 0x106c45e84730056) (w 0x11bc2bb86c50b72 0x1b3c26382b705c2 0x1a1422a86c30426 0x1860308072810f))) (q (q (w 0x1cc03083050555 0x1a1422a86c30cae 0x18409f863480c3 0x1b343608513010e) (w 0x9b413a80010c32 0x60d085b504e6 0x1860a681450c1d 0x2039c14d0c29)) (q (w 0x534312406180c2 0x53c0a085d0810f 0x28e18783ac8143 0x2be21481e50055) (w 0x237a051c3ed0145 0xc6c21b40e385da 0x3bc17640e9891a 0x1441ce410b81ee)))) (q (q (q (w 0xbbc17883ac821f 0x48e11082848243 0x10ea092c29d02b5 0xc540abc16102ca) (w 0x8ac353415b8cc6 0xea4224859c82d3 0x59413a826d0afa 0x130400680070022)) (q (w 0x694035821c82d7 0x57c00681c5036e 0x15f20b6c1cb02c2 0x25ec335418b88be) (w 0x57c0e284df08aa 0x9d40c541ab82ca 0x1304008800d000e 0x1c008816b0b0e))) (q (q (w 0x9d40b6416b801a 0x62e14e82e082db 0x91c224816d0c9d 0x5b633c85ef085e) (w 0x19e40b687dd0b35 0x17bc0088007001a 0x244413a87c482db 0x6de0b28161001a)) (q (w 0x58425d850f1359 0x6ac33e81cb02ca 0x5b433781b70afa 0x442f7867902d6) (w 0x103a0b5c00d000e 0x116c2c3416d86fe 0x6ae008800d000e 0x5940b0800d1221)))))) (q (q (q (q (q (w 0x7661a58536836f 0x19bc0af891b139d 0x57c21441ab8356 0x11140d541e582ca) (w 0x57c422416b82d6 0x714214848302ca 0x194a0afc16502be 0x54c0b541ab9142)) (q (w 0x7fe479828a838b 0x10ea10dc7c70872 0x5940b0843903fe 0x72e0e286670396) (w 0x440e5843f0b39 0x6aa0e5c00d000e 0x6ae006829d0542 0xba40e5815f0cd5))) (q (q (w 0x273a0e2c1c50cce 0x1e4c32f415f82be 0x584222845b0cde 0x1c0e286eb02ca) (w 0x57a0b0c00d0022 0x1c0e286eb0456 0x165a0afc00d0022 0x1c006815f02c2)) (q (w 0x38e07180078022 0x125a016c0070059 0x57e21d84370406 0x23f2044c3f30111) (w 0xf9c47e416187da 0x72e26b81f0838b 0x262a0f8c8b90b5d 0x2401641ff8a26)))) (q (q (q (w 0xdec144804e843b 0x93e02c8250809f 0xa161bc837f10f9 0x1d82155c43f0e71) (w 0x1ada075c68101d6 0x13043a442c18486 0x1b9447042c18582 0x60e013818305f6)) (q (w 0x16ba16ec4550d39 0x60c420432985f6 0xfe41714353846a 0xda6109818a86b3) (w 0x2fc4c484b10211 0xd4c41e87488713 0x11be21f872e874f 0x125643f80b70b29))) (q (q (w 0x1d12255c4470e09 0x24440ae804306fe 0x1ce420d87c70436 0xe7c3918325088e) (w 0x27420787150262 0x1c8c0ba8705109a 0x4e430387148263 0x2dc2ca8081038a)) (q (w 0x10341428391022a 0x6b40da81b30262 0xac42ad87590982 0xa7407581850d9e) (w 0x1454013874b092a 0x53c391862d0bce 0x8d40b38153028e 0x4c62df86e081d7))))) (q (q (q (q (w 0x12ea0bac7d10d9d 0x18341a9874901d6 0x1832075c2c1074e 0x24dc23741858282) (w 0x6121a9c4ab050b 0xb04075864b074e 0x61614e823e81d7 0xb0621b836b0759)) (q (w 0xe9e1b3836b0765 0xece075893707c5 0x1f8a1f1c9991155 0x1b4c07544958636) (w 0x88409243b38766 0x8ac23a874a8957 0x12c607583b30e2a 0x11cc07581a706a9))) (q (q (w 0x1ada1aac4b10e5e 0xd5434e8179030a 0x14c40b384b10e5e 0x8ac3a584b90b62) (w 0x61607583b30e2a 0x1adc1aac0c50c59 0x61427088bd0542 0x12e42d585b90946)) (q (w 0xecc38a822b0e96 0x51c1aa418581d6 0x59c0c281250d6e 0xecc38a822b0e96) (w 0x12ac35b418581d6 0x267c075426f84de 0x9ec137838886ab 0x52c09f85e70c96)))) (q (q (q (w 0x8ac3a581670c5a 0x1c540758355017a 0x3ae0c2860d0766 0x1420c2c3e705c5) (w 0xeac2bd426f87f2 0x10fc396427b8836 0xe26224873686ab 0x221d5c1530be5)) (q (w 0x1aaa187c751061e 0x20f43c1845513ce 0xece35980050982 0x1aac352891b0d59) (w 0x12c622a845f0892 0x17cc037814f0ba9 0x193445a44e9907a 0x38c020843d0bf2))) (q (q (w 0xd7c3fe86dd014a 0x224418a84e9066e 0xbdc355843f0d5a 0x482071c8df05f6) (w 0x13a649487df014a 0x79c46a44eb8ca6 0x1aac356818105f6 0x1a0c22a84490962)) (w 0x71c4eb01c6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,77682782190751096599945312),(2,1139537711398584407),(3,163),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,9372085527155850346583),(12,123709756670111),(13,36573769570976976991485977),(16,114362699792517),(17,1026935627428962436),(20,896324638614970502),(21,8707894651362471149736),(22,9798992004),(23,810734253583138868),(24,109963377582134),(29,14094443002825301549118),(30,792725353370058887),(39,1013429776953229513),(40,125908712800453),(41,69820152100728444130148407),(46,1040455772763971782),(48,77682782190751096734187673),(57,92369446510632),(59,123708950962321),(67,125354795368545),(68,8301967165713808564359),(69,131401304367238),(80,10604380185),(81,1013428127752904905),(85,109961632751644),(86,100067639189659),(87,8707894651362471116941),(88,1008892638462525536),(105,136354744303736),(106,11363649245956488470569),(107,14631420108),(113,9187446933140240629812),(116,1148544913740849359),(117,17047003262),(125,14499546197790021615643),(126,963870386419859607),(127,136354877866025),(131,1076480171736342663),(133,7932987261437885997188),(134,69820152100722944894230553),(135,125908712833230),(137,136352864993400),(139,9224371949235441213587),(141,1008890435613466677),(142,981889732597473426),(144,8191322731717166416004),(145,3210012724991399206937),(146,563016477431971876),(148,109961364316184),(149,1008916275814727721),(151,109963243364404),(152,1945623765749301301),(171,15503769763),(172,7181353014),(173,127007083225174),(174,7674633757517367353480),(175,1144041314113405126),(176,1013428127752904839),(177,136354475212825),(180,1139528365549494324),(181,1335320),(182,123709957972113),(183,1387164214124494893),(184,1126021967331451037),(185,1013420430231478408),(186,1144051205892194358),(192,810742502202318980),(193,110512999563429),(194,123709756727446),(196,1794244),(197,1441220604396478512),(198,10847144907794660253702),(200,981897982155915292),(206,1040457421494280327),(208,77682782190751096599945268),(209,8449626707038980866180),(210,69520023849408354581545094),(212,1139532766213562525),(213,10939768893),(215,833265998501306502),(219,127007955943587),(224,311992928758686608703401328670),(226,1013430327111729287),(228,1040433780048076967),(229,140202900938930),(231,6789226069127060463679),(232,102266259734690),(236,269902968640626434001976442908),(237,8707894651362471190696),(241,77682818994189793674821800),(242,15839568035),(245,115465033918153988346667033),(248,1135033015347060932),(249,103374632023873477340020758),(251,262473513798478917671705632772),(252,105015844151461),(253,7674620246167789863048),(254,1040457420286337199),(255,140204444491935),(256,9150598490336890331256),(269,75264155698221294521008294),(270,981897982155833478),(273,20670013493),(274,4685909891718528278550),(275,77075699505508196780597405),(277,16979533911),(281,837769598330101906),(283,136354877866057),(288,102266998014131),(290,1540300897656692758),(292,1540282755446136851),(295,7674750845609181282439),(296,7674561686727914750087),(299,1697925787183579189),(300,1040449724912705683),(306,8043708265972699529240),(311,8449613206687204286623),(316,626469297182805269617078141080),(317,1121527164602982526),(319,15436677241),(320,16913375373),(321,810733705035440260),(322,1144032516342005863),(323,65894242622850078675615876),(324,1013429776953188487),(325,139654017376430),(326,124258908332187),(327,238048294395957),(328,15436677161),(330,208915598639163),(331,1387177408666705956),(335,208915598884909),(337,15436677288),(338,1711436586065240109),(340,8818584112558756847766),(341,139653412798565),(342,1139514621251829917),(343,9482747975546707083364),(344,1387141674270367780),(345,846828367532620926256339894294),(346,1035913686403563617),(349,125354594041884),(350,1819524075560099884),(352,8523413693781193121990),(355,125351036682264),(358,15301640289),(360,1148522920622260386),(361,1148522919883980959),(362,92361661317144),(363,1040445876621869191),(366,139649252048997),(367,65894242622850079749456006),(369,122060489285782),(370,1491011),(371,8191210153272226750599),(372,16980582625),(373,124830114095222515898785879),(374,887298196832829572),(375,896305396087570564),(376,950348591616016516),(377,4686035978764534865973),(387,1026932878649892996),(390,12027736546106405347334),(391,8043748802220925706402),(393,7674777890300112208007),(399,963883583378350214),(400,8486470663288422318214),(401,15369576611),(403,136354878521464),(404,1135033015347019977),(405,4685909891718528278553),(408,7674750867053080666247),(414,14942340130748496445506),(416,923326993851793540),(419,119860593524899),(422,125909249695949),(425,139652406165607),(426,138553766936679),(427,9335083938325132976273),(428,120410952949910),(429,127008962322565),(436,1441220604396478505),(438,1121498023382663192),(449,8449626722434090123464),(451,8265069197059324772488),(452,138553901154345),(465,1040445326866129032),(466,140202430685341),(467,131406069620886),(468,8523413693780588937384),(469,98966247841844),(473,76473081391709838314758196),(477,1040449725517078678),(479,8523427204579471048872),(480,1121520012474957848),(481,1040457421494231193),(495,122407650373614628820762655),(497,8523413684433464918167),(498,123158725075040),(514,126454038732824),(522,1153045214564835473),(526,15436906723),(534,129757741654180),(536,619042261483807790925434208406),(537,114362699776135),(538,17181712591),(555,8523395679379461947524),(563,139646432870424),(565,4686035996358532849689),(566,8523251546600273862791),(567,139653278580839),(568,1144052860663316666),(576,130307430383788),(577,138554371571884),(581,15436415097),(585,139654017630414),(586,1040455223410835663),(587,139654017433774),(595,9445881521098660233422),(597,563016477566214180),(600,98967052779561),(601,15369576612),(606,123157382332441),(607,139104932864184),(613,210015244607582),(614,1720444884026613847),(615,14020336212679850819691),(618,8781690634858846077128),(622,109961632350233),(628,122060220416132),(630,1040447525889581191),(632,1697926886695092286),(634,9371986435870628913318),(639,1157563659545469103),(658,15237379927543069720595),(659,4685936913316292501535),(660,1126024165750956215),(661,14094541001),(662,1121527164602957921),(663,1400688211777126460),(664,3547445),(665,123158724870185),(667,262472305979671133941301526556),(670,3514649),(671,3547417),(676,756691058054692904),(678,252559716987521837668862312452),(682,3318087),(683,1819512527466643500),(684,3318109),(686,125359358738473),(690,8523296573793340145704),(691,139649252048969),(693,3137847),(695,3547447),(697,968389382095954055),(700,3547457),(702,756685010740740136),(703,262474118076930293647676858374),(706,1026900988382969956),(708,123155772080153),(709,3449175),(710,3514711),(712,1040455773166289031),(713,1134987379439861884),(714,1143994578694602878),(716,3481957),(717,819735405523927094),(720,59847953106111429574983815),(721,684627416702812184),(722,1008886589873487968),(723,810728206269186100),(727,1135033015347019972),(732,3416445),(733,125908041670792),(734,86871619936280),(736,3137845),(737,1117012568181407864),(763,9150490359409638965264),(764,139654017433777),(781,10604445793),(808,14430027923),(810,981897982156251301),(812,981897982155882520),(813,98967590600869),(814,140752589496465),(820,1026940575633997924),(824,138551887888505),(825,4686035992508094652447),(829,9482775003198496850098),(835,122056462196878),(836,77075810226508334890238102),(849,60755274673633356132974724),(856,136354743648329),(860,129757741736132),(861,125356406153268),(868,123709957939345),(873,139653278580857),(875,125356540370998),(877,15302459513),(878,140202431144134),(879,138553766936697),(880,1711436585126035509),(881,98966516506685),(882,8449559153044570308740),(885,1116972980930379896),(887,391846156621488159),(903,981902380337037398),(910,238052656472117),(916,1720444885033345118),(928,1040455772025577607),(934,1121500773102297238),(935,1720444885033271358),(938,1148536116574019785),(939,3383639),(940,3383607),(945,936859236566245509),(946,1540282755446104086),(947,1720444884832018526),(948,1396149973036736534),(952,3383679),(953,3137917),(954,4686035995259021262879),(955,1013428127551529110),(956,169328347856925),(959,571990141716308016),(961,833250051756556328),(962,17114833145),(965,9408668240540568117398),(966,140752589643991),(968,67706598095883976588689504),(970,1013428127148531847),(971,1720444884831944759),(972,140754199945385),(973,3137857),(975,1035953273654157408),(978,169328482099236),(980,905331839077220404),(981,262470492037476332793191841836),(982,109413554995334),(983,7933005284632488460420),(985,2531449),(986,66524144902180),(987,125354526711832),(988,112713432350856),(989,127008760733831),(990,3416373),(991,125354527105048),(993,140204713124024),(995,127008962560166),(997,8191340744467146784910),(999,1711436586065633340),(1000,16711606441),(1001,1720453),(1002,3121461),(1003,563017031751532604),(1004,1391681012522254396),(1005,1121496374854353048),(1006,16711606425),(1007,14899929238),(1008,3121463),(1011,1396185707164614694),(1013,125909249630372),(1014,9224371956382669463709),(1015,125354526449688),(1016,109961363660824),(1017,103374521194786397947920437),(1018,1139536614974398665),(1019,1396149973036736550),(1020,591805162583386717836973244550),(1021,1040455223679312073),(1022,981897982156111924),(1023,1396185707164639270),(1024,1139534965237235890),(1025,1711437685778513980),(1026,1148555905367113890),(1027,139651399532585),(1028,98967321387060),(1029,1396185707164614678),(1030,9150598493085333971064),(1031,15302459560),(1032,136350046027801),(1033,4685743240939995267094),(1034,9187325324955051303045),(1035,846777897297813668),(1036,7010591510957722427527),(1038,137454121574547),(1039,100066833014838),(1044,117661167321174),(1045,118210789040275),(1046,16711606453),(1047,16711590057),(1048,92369446314012),(1049,109961766314014),(1050,125909249327237),(1051,139654890201312),(1052,109963377418294),(1053,1031448573240713380),(1054,16711491737),(1055,109963377033257),(1057,15235391689),(1059,1067465825119142024),(1060,16711590041),(1061,14430027926),(1062,123709488234655),(1063,1040455773166313607),(1064,140752589529289),(1066,169333179736117),(1067,1071983720276615343),(1068,101166278189191),(1072,9298190461722317652132),(1073,1067447680156934276),(1074,1013430327111630998),(1075,8523224525002509566087),(1076,10470228065),(1077,138003139313814),(1079,981897982156128310),(1080,16644866089),(1081,1135026966690889852),(1083,1148536116573946015),(1084,14093884489946423025695),(1087,6383334645262242160775),(1088,11437553313092724842521),(1089,1711437685778587708),(1090,127008492937417),(1091,9371959419221405409406),(1092,1071983720075550921),(1093,108312969494662),(1095,1035947774888738918),(1096,127008023060630),(1097,981897982156013608),(1098,1040457422434017446),(1099,1040449725382860936),(1100,110514207260805),(1101,8228216240753963761694),(1102,9408965499558397796542),(1103,8523395679381877997718),(1104,12147802140),(1105,7895945109968381460552),(1106,126459138850857),(1107,968389382498754719),(1108,936859236700397703),(1109,8523413684433464918150),(1110,14093884498192760496183),(1111,127008023060575),(1112,1720444885033402462),(1114,139654017458350),(1117,1148554810150936802),(1118,1711436586065690677),(1119,1153045213558153375),(1122,15302197369),(1123,7342560826347343609896),(1124,63778253305456582278062212),(1125,828749752879423623),(1126,1400689310013571134),(1127,968375085223182471),(1128,6198786132583686111272),(1129,129757876101284),(1130,129757876101316),(1131,8301967182756440096913),(1132,1040457421293019271),(1133,131407076384942),(1134,1121527164602982497),(1135,1761476),(1136,15369650377),(1137,12617964804669589348377),(1138,936859236700594329),(1139,125908242997412),(1140,554009278781251606),(1141,544969643463712790),(1142,1126026915805282482),(1143,1008926177124515936),(1144,14899929286),(1145,17114800353),(1148,1071983720276877513),(1149,140754468610253),(1150,122060220809351),(1151,1441221703773904944),(1152,1148544913740783817),(1153,140202162249881),(1154,1076487319904108719),(1157,1400689311288770615),(1158,1040457421494362293),(1159,1040449724913057928),(1164,1720444885033271351),(1165,127008962584740),(1168,118211594543254),(1169,1761413),(1174,14430085321),(1175,118211594215559),(1176,169328817659957),(1177,963883583378350217),(1178,8523395679382683246727),(1179,15369691337),(1180,71637304344289428509073540),(1181,9372022460269601341576),(1183,1144052860462047454),(1184,114362968252614),(1185,130857387704455),(1187,127008962543780),(1188,123708951306399),(1189,101165338615944),(1190,1396185707164639254),(1191,11437553330685045284889),(1193,210564865777717),(1194,1711437685778645052),(1195,572025879065452597),(1196,860288145685758111),(1197,9445872513896116764834),(1199,810730955048255540),(1204,115464222261428490498195516),(1205,1000371018179327176932072439861),(1209,1139536614974136489),(1210,9150301217023463555192),(1211,1148554809681158351),(1214,127008760971375),(1218,127006881923183),(1219,77077839584549018143350918),(1221,140754602959007),(1223,127004733988935),(1226,77380403053821106177958008),(1227,963883583378350223),(1229,13423149177),(1232,125359358943328),(1233,77077544414110445611589794),(1235,98967321780276),(1238,1144041314113142950),(1239,15436906617),(1240,810742502202318983),(1241,139104060399804),(1244,1148544913941913775),(1248,140752589643935),(1252,124809201172684),(1254,125354795540508),(1257,126455917781044),(1261,109962437894184),(1262,1139547610224033888),(1264,8523301086194899755143),(1265,125355601100824),(1266,9335083949870005256360),(1270,15369781381),(1273,125354794885148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ae1bf83790ff9 0x13e635684490d05 0x145426080bd0341 0x123421e41a18976) (w 0xfe418783b08a0f 0x3d41c7892d0fbe 0x194c27c80050d4e 0x143635a86a504ee)) (q (w 0x1ab228dc1410be5 0x146c319451f8892 0xecc352450d8a1a 0x22421d9c6b5096e) (w 0x13e41d986a7020a 0x41626086a50a1a 0x1aa41d9c83d0755 0x202408286b505d2))) (q (q (w 0x3cc0768120820b 0xecc08240ed88ae 0xece00180c8820b 0x1ad408282e90d51) (w 0x14ac05187fc820b 0x13e635287fb071e 0x6ba286c1150271 0x11621b8439008a)) (q (w 0x2a41d783bd0969 0xef61c781af814a 0x24dc097451b8836 0x1f4c4af45218d76) (w 0x12540878185038a 0x106c2d74495871e 0x13da291c6bb05f6 0x117c3c145358586)))) (q (q (q (w 0x1a9447086aa8a73 0x14ee1c88447087e 0x13c22a0c5210d65 0xb2c06684b911d2) (w 0x1acc2908168819b 0x24120b4c4df020a 0xb2e2498497062a 0x332033c0671191)) (q (w 0x15412840cd87b6 0xf6e0f4807e80ab 0x274c22d83c30d49 0x124e18e83b08787) (w 0x1254355845309f1 0x13cc26f84bb0a32 0x38c3524495820a 0x125435684471246))) (q (q (w 0xbe061802e81c7 0xf121d9c00b0765 0x1502014c39d0052 0x135c25340e381c6) (w 0xe3c3e984e8892b 0x13c61028496894f 0x42e17e810b1121 0x13e634d82750c15)) (q (w 0x6d421d832d128d 0xcf2196c41b0362 0x138c1f082bd0696 0x133445884f709c2) (w 0x156c29887710b7e 0xdf412742bd898e 0xc7c1b2889c849f 0xd9618c8740867b))))) (q (q (q (q (w 0x66c42b820504c1 0x6de19181b68337 0x816215883505d9 0x10dc0cf82ef02fe) (w 0x6dc05c841b0872 0x8140bf802c899b 0x5f41cd842a82ff 0xa2c28282d1096a)) (q (w 0x10ec021819b04c2 0x8a420d817f033e 0x5f626681b70172 0x1c20d80b902fd) (w 0x66e18e874082ff 0x5f620d817d02fe 0x4d20bfc3951001 0x125a0dbc11507d6))) (q (q (w 0x183a102c471068a 0x72c007439b8282 0xde404c41cb891a 0x1442134085810a) (w 0x44e4cd81128133 0x251a266c47f0131 0x106c02880991272 0xa2c0e684708a43)) (q (w 0x13dc24d82e08a83 0x156c3de87710aee 0x25a224dc29d098e 0x16a43b885b10af2) (w 0x16e414e84c7117a 0x8bc0fc44f78b56 0x151605a802c8a87 0x18922a3c7630301)))) (q (q (q (w 0x2fc016454f88b2 0xbb419a4551816a 0x13644d1455385de 0x31401744d98952) (w 0x7161ca81c4805f 0x86a160c31b0581 0xf04304421b8836 0xf0617c8338872b)) (q (w 0x133a2afc4450e6d 0x11cc4aa446388c6 0x3c01f87ca899f 0x44410e4569863e) (w 0xedc2714111822a 0x22d419741158992 0x87629683110922 0x108a264c83d0c05))) (q (q (w 0x39c2d2442388ea 0x113c37b44e381ba 0x93e03d824e889f 0x1cd22b8c43f0d85) (w 0x15ee385822b05d2 0xfb444788fb082d 0x14543c6866f094e 0x24dc13f45818af6)) (q (w 0x1cd42bd8583935e 0xab4277457b8b02 0x13be1f884a6855b 0x220438983f10c91) (w 0xf4c0f94581929e 0x344161856d0b1a 0x7ce30586b50b02 0x16061f881410c91)))))) (q (q (q (q (q (w 0x13e42c0867d094d 0x72401d45818982 0x164c223887f0e6e 0xe440b887d309b6) (w 0xe041bc870310e6 0x172c20780b706fe 0x18ac0a086490ade 0x253c0a785e5028e)) (q (w 0x9d413881f30d6a 0x1b3416185810e26 0x1a6c26084f904d6 0xec479874a8077) (w 0x106c4f685208077 0x7ce22f803a8393 0x2f400044db8e06 0x12ec2c0c4c10003))) (q (q (w 0x11543964587880e 0x91c13b82431236 0x1c0c2c3803b034e 0x130401d838903e6) (w 0x165e22a803a83e7 0x1b922cec1470c55 0xbec2ce839d0186 0x161c305803b034e)) (q (w 0x165c39684db046a 0xec41681048077 0x238201dc1f30d9a 0xc7c45541f38722) (w 0x161e3d6865a89b7 0x1ada2cbc22904b9 0x60c25840e381c6 0x12c635987d10d06)))) (q (q (q (w 0xb22cec3191151 0x42405d894b0086 0x1ab43e383068177 0x14ec0c480430082) (w 0xe041bf84eb036e 0xbc0408003081e 0xbc1e9846a805f 0x18cc30b81ff0d6e)) (q (w 0x53c0a081470baa 0x41434f81530d52 0x117c25886a4805f 0xbc25b87d10d06) (w 0x38a017c1a10be6 0xbc35384bb0a26 0x38e2008836805f 0x60e1ce818311cd))) (q (q (w 0x14e2017c02f0979 0x68601785f3096e 0x17cc3c184550f51 0x151a258c4b7005e) (w 0x23542d781e7069e 0x106c25884bd928e 0x1aac13a810509be 0xbc2f9878308aa)) (q (w 0x684352851f096e 0x12dc01785f30f06 0xcf4455402f8982 0xbc4d386b2820b) (w 0x74440285288343 0xbc4e986b2867b 0x11441e186aa8963 0xeac01786b30342))))) (q (q (q (q (w 0x7b443141a18d52 0xeae1fa840e83db 0x1ad21e1c3450929 0xdec4a0416982d2) (w 0x1acc09785230342 0x12c40b484df005e 0x43c1c985a682d3 0xc4418c835b03e6)) (q (w 0x1acc4d3812f0d76 0x1acc4e98169005e 0xd1c187402f805e 0xd3c1ae870e821f) (w 0x5a62288708825f 0x5860e28161001d 0x68605b80f10b09 0x7161d284030cd1))) (q (q (w 0xd1e1f583f30cd1 0x100e1ff83f90cd1 0x1c5c38482250d85 0x100c06581a10e5e) (w 0x4e409981c5068e 0x314017812700f6 0x1d405b85850102 0xd1c0a987168267)) (q (w 0x54c20787168273 0x180403d80930272 0xc1c0c44093817a 0x1c5c1bc83810cd2) (w 0x15bc2c685cb03d6 0x1da4384809d0ada 0x4d406580f3006a 0x2f4300812700f6)))) (q (q (q (w 0x161404080c5005e 0x1cbc15b8075016e 0x4cc4ac86c305a6 0x1d604980790cd6) (w 0x100c38b832b0e11 0x1b0c3978075068e 0xbc099895905a6 0x19ac05e80c50c02)) (q (w 0x1eaa03ac07b00f2 0x42c19a407b841e 0x124c0164093862a 0x49e49185448217) (w 0xb2099c0e70925 0xfdc1e1413981b2 0x71605b802c8343 0x9c0d141eb8186))) (q (q (w 0x1e92013c2fb0fd6 0xfac3f641a382ce 0xc1e061802c841f 0xb2195c0c7005d) (w 0x3bc01643478462 0x61418743c381ee 0x1f5a077c0ef1056 0x11343134495898e)) (q (w 0x13ae115870a8963 0xc7a28fc22b0e0d 0x57c2068381094e 0x53c2eb8085013e) (w 0x86c31a81990362 0x12ec32b85190282 0x78414081c306da 0x106c4b981770852))))))) (q (q (q (q (q (q (w 0x90447640858982 0x22ec27e886f0722 0x10a41a8808512ee 0x106c0e38177128e) (w 0x251a042c4c10976 0x175a10dc41b10c2 0xc7c0a7803f013a 0x120c1a78339094e)) (q (w 0xf1201fc657084a 0xfc04c8391051a 0x6b40da81b30f8e 0x268c45d85010436) (w 0x106c3c2897709b2 0x13041b684bb0cae 0xaf435f403f810a 0x13fc2df84a7053e))) (q (q (w 0x90411f88ed0a62 0x1b1c32b82e50722 0xa2c0e6848502ce 0x6b43e3841b0872) (w 0x9c4017829d0976 0x1b3c36684c70982 0x1f5411f41b3807e 0x6cc04c8473117a)) (q (w 0xbc366829d098e 0x59c01f86cf04e2 0x6b421c87c706ce 0x26201fc41b0982) (w 0xb428d80b704f2 0xfc00286bf109e 0x6b43e3843906ce 0x130413882750836)))) (q (q (q (w 0x2a425a403f86b6 0x1afc427838f005a 0x10a410d84e7000a 0x12ec20d835b007e) (w 0x214260827104ea 0x2160c0821a807f 0x120c19f83430391 0x133443740a98056)) (q (w 0x8cc0058104835b 0xe442d7867b05f6 0x106c0e381ad0686 0x25dc054850309fa) (w 0x14b401f84bb0a32 0x9da054c6c10836 0x12ec05484070002 0x1302000c03f0982))) (q (q (w 0xfc40f40a9921a 0x600080a90d7a 0x41618e83e30925 0x146c43780b90a41) (w 0xe3c08282c10b36 0x106c4f6841b007e 0x62443740018002 0x106c17d87f5043a)) (q (w 0x428a86c10f0a 0xfc342883f0976 0xfe021813a8003 0xb40d6c41b13d9) (w 0x13f40d9c41b103a 0x12ec28c841b0a5a 0xd943f841c9880e 0x1f740a985f10392))))) (q (q (q (q (w 0xaa0e4c41b0fa2 0x26e419e421b8906 0x9063e88828843b 0xb213cc7d113c9) (w 0xac273881d13da 0xe3c16084970386 0x5f43e884bb0336 0x14120428d8836)) (q (w 0xa32120c17d0392 0x1f7413c82410f0a 0x72420d852d02fa 0xe5c47641c98002) (w 0x106c0cd888b0462 0x6cc27e85188483 0x9e620d83650976 0x23544a381e70cb5))) (q (q (w 0xc141e1428d82fa 0x61428c4305851a 0xc0c004433d82fe 0x94c19e80508607) (w 0xc1414684bb0982 0x10dc18d88bb0872 0x13f414542538836 0xac12081c310d6)) (q (w 0x12ec0be841b0852 0xcf60a0863e8483 0xd662ff88ef06b2 0x86c0af81c30515) (w 0xd441ac851511e6 0x94c25d83a70482 0x106c3ee828d060a 0x90600081c902fa)))) (q (q (q (w 0xa2c10288d90365 0x86c102c1c3038e 0x12ec0be841b0a2a 0x1c1c002851884a7) (w 0x94e1a88252860b 0x145412982050055 0x1f7425d841b060a 0x128c45e402b82fa)) (q (w 0x1a3c13c8532840b 0x12ec01587850a26 0x1428a87068057 0x71c23881b284a7) (w 0xc7c19f83450436 0xa3417d817d0836 0x10e421b88bb033e 0x12ec129828d0056))) (q (q (w 0xae0be841b0fba 0xaa0d9c03b0e41 0x1f4400081c90482 0x20f42fa40018002) (w 0x20f40a985f48057 0xbba0e4c7d10d82 0xce404f80250726 0x13b40378381066e)) (q (w 0x90641c86c2804b 0x57419b828b0089 0x9040378381004a 0x50431a814f0bae) (w 0x12bc26088f306da 0x7243e88001000e 0x14ac00c886e804b 0x1bc1c083370622)))))) (q (q (q (q (q (w 0x50431a814f0bae 0xac3e881c9004a 0x1f4436188390fa2 0x115434240258002) (w 0xae00086c3004a 0x124a022c37f082d 0x1f742f8415d81e6 0x726012802b08aa)) (q (w 0x72430087dd0055 0x81411d41c98002 0x906479869c840b 0x167213cc45513b5) (w 0x174c13c81eb0702 0x3a13cc455029e 0x504320820f1292 0xd9425484af1086))) (q (q (w 0x117c37c428b83d6 0x413c86910516 0x9e60e4802b004a 0x1852145c0c5005d) (w 0x51c4f9428d828e 0x7240128001051a 0xba401d41c984f2 0x1f4c1e1810a84f3)) (q (w 0x54c2f8410b816e 0xac1368025060b 0xd640a987ee86b3 0xae015826d0002) (w 0x1302085c38f0215 0x1574347402b8056 0xac0e48001004a 0x96417802e8003)))) (q (q (q (w 0xae38180050de9 0x24ea0e4c79b0e9d 0x1f1c4558203006e 0x80e20d8001048e) (w 0x6640dc85f90879 0xbf41af86510aa6 0x3ac340890f066e 0x1652136c315110a)) (q (w 0x9b402f80690ca2 0x53c2f3426d862a 0xd96306806f06b3 0x221c28c4397907a) (w 0x154c17e81890672 0x1425d86810632 0x20f4417826d0e2a 0x13d40dc426d872e))) (q (q (w 0xcd417e85530332 0x3ac340826d066e 0x51c316426d872e 0x20f4306826d016e) (w 0x3ac48d872f05ba 0x183216ec80704db 0xb7434e883d02a6 0x20bc2b343978e46)) (q (w 0x3ea1d3c26d0e0a 0x924292854b022a 0x12c2a6818d071a 0x51c15f82b9009a) (w 0x3440918103049a 0x50432584ef0e2a 0x1d643ab853d0b7e 0x8ec2ad85630a62))))) (q (q (q (q (w 0xba4306874b053a 0x10bc16e869d107a 0x1c14340824705ca 0xbc110839704da) (w 0x1ea025c001074e 0x844272829508ee 0xa7412382e50816 0x2026c3d507ae)) (q (w 0x10241d0407b8e3a 0x11d43e784e50942 0xcdc17d83090c02 0x17ec2e6806f0672) (w 0x3ee1b7837106e6 0x23b408ac0ad0789 0x140427e81790722 0x9ec4bb84290132))) (q (q (w 0x11cc23a86010836 0x54c0258001048e 0x41c19b41238976 0x664083c335087a) (w 0x6360f5831900be 0x846246845304c9 0x84610888dd0f6d 0x127c184804d0741)) (q (w 0x14b40cc84850876 0xe7406184af0b46 0x12840c685fb0422 0x16fc07d8123117a) (w 0xa7403d858f0b3e 0x441780b7005e 0x12c1e685e90c0a 0xe942de404d82a6)))) (q (q (q (w 0x1b841e6804d0bd2 0xbc03d85bf0246 0xba026c4f3105e 0x14643cc88ad12a6) (w 0x12c26f84070002 0x7ac434404d809a 0xe3c0a285eb02ba 0x3b203dc0050bfa)) (q (w 0x1f4c2de80ed8802 0x17f425d8519071e 0x9d403d840702d6 0x1ec27c804d04e2) (w 0x13613a8271034e 0xa7403dc2c305e5 0x6cc091c04b01f7 0x17fc25d85150a26))) (q (q (w 0x9d4138802f009a 0x2532026c4c10002 0xf4c06584fb0ad6 0x63616183ad0762) (w 0x418a843d090a 0x32c0c3889e8423 0xb2124c94d0ffe 0x1344f1424d81ce)) (q (w 0x9dc05487f084cb 0x412382650982 0xba054c04d0be2 0xb0c02542659092) (w 0x143c2c0426d8002 0x2a4136827b8976 0x9ee13d80a884db 0xa5613d84df106d)))))))) (q (q (q (q (q (q (q (w 0x46e424811b005d 0x92c017821f1029 0xae606584e3129a 0xc0c477847b11a9) (w 0xae418d82e308ae 0x12ec01781e30492 0x78e20d80011092 0x9260c3897d09f5)) (q (w 0x1ffa15cc8490029 0x78c01783d30492 0x106c15c87071092 0x15d43b887590096) (w 0x1a3c08d821305c2 0x35413241e38002 0x15dc3de81e30e2e 0x84c000811b05c2))) (q (q (w 0x9ec14a81b30d1e 0x9b4054816b009a 0x46e479804a81ab 0xbca0f1c24d08ad) (w 0x9cc0178213853a 0xba40d980010982 0x46c054826d01aa 0x4cc17640d581aa)) (q (w 0xe3c46f87d3016a 0x106c42484bc8237 0x8ca126c2fb0493 0x11fc4d8426d838e) (w 0x251c2d784db1092 0x91c20d897711aa 0x37422b427b8002 0x14040d680dd83c6)))) (q (q (q (w 0x1440d782ec83c7 0x237c4f681050582 0x1340008247071e 0x7840ed41058836) (w 0x212404f81fb035f 0x106c46e87f900da 0x3540268001048e 0x3540a682ba80db)) (q (w 0x2a402a806d03b7 0x212414080ae80ab 0x2be026806d8836 0x1540578075010d) (w 0x15605480d509be 0x21403ac26d0395 0x91c42484bb0a32 0x106c203804d0002))) (q (q (w 0x21e00580d511ba 0x21a057c8490301 0x134057408789be 0xd0c19f841b099a) (w 0x2bc41d8946815f 0x412387f9010e 0x237420d80a9009a 0x1eec16b40af81aa)) (q (w 0xfec281813c8397 0x22b432a804b0232 0x156c46a877105f2 0x60406c823903ce) (w 0x246c18882ef02ce 0xa740e588ab0116 0x12ec424802f0442 0x1340008247015e))))) (q (q (q (q (w 0x237420d80a902d6 0xbfc3b1408b81aa 0x237404580030ff2 0x13400082470836) (w 0x22ea045c0a901aa 0x2be00082470ff2 0x22c2ef815501a9 0x76c054405580aa)) (q (w 0xd8412683828117 0x154045841b11ba 0x137c06a8407009a 0xf41c340558152) (w 0x106c3dd83190f8e 0xf408b802c807b 0xbe417f821b035e 0x25dc28084fd0492))) (q (q (w 0x1b4424851900c2 0x101c02684bb0982 0x237420d80a909be 0x134290403d81aa) (w 0x21c424833f0686 0x91c01e87f90006 0x106c054804d0002 0x190201ec0d511ba)) (q (w 0x35402a803d028a 0x9340268829007b 0x1c2402680a909be 0x304017403d807a) (w 0x14c41e6813080ab 0xa7405e823b0c2a 0x354026847508aa 0xbc0008221007a)))) (q (q (q (w 0xf605484c104e6 0x12ec25788770a31 0x412383a9062a 0x137c06a8407009a) (w 0x240c01e4061807a 0x35426f8407106e 0x19041df883280db 0xf4000824708aa)) (q (w 0xf6036804d0c62 0x17c42f580610fe1 0x3540a2804d007a 0xf43c2872c807b) (w 0x23740f184ba80c3 0x1860b580d500c2 0x214180800b00e9 0x9340d6827b015e))) (q (q (w 0x412388490f0a 0x35446e841b009a 0x1b415784ba80db 0x186279803d00c2) (w 0x1f0c247895b04ed 0x182c46e84d10a1e 0x412380610c02 0xf40b580d5009a)) (q (w 0xd0c23d809880c3 0xf4305841b067e 0x17c417d87f080db 0x6742c34075809a) (w 0x125c0af845f0bf6 0x17c420d816b068a 0x251c06a88dd009a 0x182c03a88d508fa)))))) (q (q (q (q (q (w 0xccc3f84085807a 0xd844d688ab006e 0x21432c849106ce 0x106c46e806d00ea) (w 0x35412385f10c02 0x1b60008061009a 0x1d620d83e30551 0x51422f86f90c76)) (q (w 0x354000804d048e 0x91c03a408586ce 0x13434883670002 0x1d40a2863080eb) (w 0x1d606a804d010a 0x13403a88dd101d 0x134407407581aa 0x2140b58104810b))) (q (q (w 0x3c4248520810f 0x91c04384db0006 0x1d4036804d0002 0x21ca03ac0850836) (w 0x1fd428c408593ca 0x12ec1018367010a 0x101c026841b11ba 0x21240ed803d01aa)) (q (w 0xf6030807500da 0x9a03ac16b0235 0x106c036804d1092 0x8cc47640278116) (w 0x134c24b8391039a 0x14641a28001048e 0x18420384bb1092 0x2c06a88dd00da)))) (q (q (q (w 0x22c20d802709b6 0x91c026803d068a 0x9e03680750002 0xf605a81330059) (w 0x9a030c37d0671 0x2f4054402788aa 0x13406a802700e6 0x3c00c80a0804f)) (q (w 0x103405c802d0b3a 0x173a026c0c70a56 0xe04036c14f028e 0x12ec02680c5081e) (w 0xb2026c027005e 0xdac20740758172 0xcdc03a8037087a 0x31c02683750622))) (q (q (w 0x31c178404d805e 0x1d61c984af0396 0xdec1ba828905bd 0xe441c98075010b) (w 0x1360178007009a 0xbba03ac009050d 0x1040834087800e 0x3143114041806a)) (q (w 0x9a045c027028e 0x13404580a982a6 0x1eec128404d805e 0x2be418861e8117) (w 0x3140578147004d 0x136017804d105e 0x1fa02ec35d00b9 0x1fe04e809703be))))) (q (q (q (q (w 0x1294250890b0495 0x3c03a40978586 0x24bc18e898480eb 0x1f4c1e982ed09f6) (w 0x1c1c784a711be 0x15bc44040af8096 0x2bc31f80c18b96 0x188c0f580b702ba)) (q (w 0x12c1c782c3028e 0x12ec28a850f04a6 0x9c08080010152 0x26b2057c04d046a) (w 0x10bc0c3857f03de 0x106c0578328818b 0xbe442388d4818f 0x91c13b832d018e))) (q (q (w 0x8d401381010002 0x9a063c4c1009a 0x140408a40d5867a 0x146445d84fd0cf6) (w 0x40268235048e 0x4c25d8399015e 0x241c887d281b3 0x2606c8319010e)) (q (w 0x6640d888990aa5 0x9dc00481570876 0x404000824701b2 0x13040268235004e) (w 0x2448085188013 0x3e2004c0af0976 0xd1445380410ca2 0x9c0008101048e)))) (q (q (q (w 0x842043c3150776 0x1f4c05282ed125e 0x272436e804b11be 0x13418a83bb010e) (w 0x1462043c4af02ca 0x10f206cc4f3015e 0x12c28082770332 0x404000824701b2)) (q (w 0x12ec0268235004e 0x1c5a082c3190982 0x15842cc81530846 0x2440dc8167047a) (w 0x17c19b8047070e 0x88412382770332 0x31c26084190002 0x4040c482f50632))) (q (q (w 0x13411a89c9004e 0x5c406440478012 0xc082804701fa 0x8d408082470016) (w 0x12a40138001009a 0x11e00489c9010e 0x1f4c1e280a705d9 0x21e02583fb073a)) (q (w 0x21c053c15301a9 0x272402380d9004e 0x12a40b284af0976 0x66428340478012) (w 0x91c0f582770a32 0x8d401381010002 0x130425d80af009a 0x29a043c0470622))))))) (q (q (q (q (q (q (w 0xcdc1af83630d0e 0x1464246843d0362 0x1304000824704ee 0x40406483110976) (w 0x2bc04387d3004e 0x8d400484af008e 0x54c0d94009809a 0x2605780270012)) (q (w 0x2532023c0a90365 0x182043c4c71216 0x53c2ee406180de 0x2a400482f700c2) (w 0x40412387db004e 0x9c000804d046a 0xec47981228013 0x402680af0012))) (q (q (w 0x18600384a68013 0x237a053c13f0c7d 0xfbc09140c780a2 0x6cc000804d00c2) (w 0x170449840d5815e 0x248c27483d30f2e 0x131c026829d0002 0x2bc0d986670096)) (q (w 0x248c076833c81b3 0x9c06a866701b2 0x1ec02540d58152 0x13414e800111e6) (w 0x354057871301b3 0x3b4054870681db 0x1f5449840d581aa 0x54c37b40ed89c2)))) (q (q (q (w 0x1f6a07ec0270012 0x9c0808001048e 0x14ba082c04d046a 0x204c4a780870932) (w 0x21e26380d1053a 0x41e05480d90e2d 0xa0405b808b0b49 0x17741ad83a50132)) (q (w 0x23cc31f83830c46 0x21c0258977020a 0x106c0a08147029e 0x13400080a9020e) (w 0x9c06a8009015e 0x10d41f480d68003 0x2004c0450822 0x36407e400188a6))) (q (q (w 0x605780470002 0x9e00089570df5 0x1af401288f30e0a 0x9c401740458fa2) (w 0xbec35c88e0808f 0x17142dc88bd08e6 0x1b1436784c70ece 0x441787d1005e)) (q (w 0x1b0c15088828097 0x1ce2026c1750fa2 0x1b12043c00108de 0x1dc404387290fa2) (w 0x114025804d0b6e 0x447983d30076 0x21e3b98882809b 0x20b4371808b8e52))))) (q (q (q (q (w 0x186431386250c5a 0x23cc000804b009a 0x12e01d804507a6 0x255c31381470991) (w 0x13601d802f0002 0x13204cc43f0c01 0xd92025c04b105e 0x4155404d80e2)) (q (w 0x16ec0f988868153 0x12c054872f009a 0x11601d804511e6 0x12e32083f10e11) (w 0xe0403783c110dd 0x175c36183f307d6 0x5040a788830c6a 0x1b3c39485c50b72))) (q (q (w 0x4260826b0d8a 0x13601d88f307a6 0x2392054c7d10d79 0x17d2057c0710176) (w 0x130c20680af0fa2 0x114054804d06da 0x11414e8024808b 0x21c48c40458076)) (q (w 0x13614e80010556 0x13439780eb0965 0xf4c01d8045004a 0x9414e807b11e6) (w 0x92026c0450076 0x437d804512ae 0xec479804d0e0a 0xb0c466894e804b)))) (q (q (q (w 0x961748024808b 0x1af41388027005d 0x9e479870504d6 0x6cc026c5150821) (w 0x94203802700f7 0xbc4ab80a8804f 0xec00086fb105e 0x23cc3828027097e)) (q (w 0x13044ab836c804f 0x4264882f005e 0x96012840700f6 0x3ac0dd88590349) (w 0x1c413a80010fba 0x9c47980250c1a 0x9e2b886c4804b 0x238419c83930109))) (q (q (w 0x189203dc2fb03e6 0x9043474087887e 0xa626980288153 0x1a2a057c0c110f1) (w 0x7cc44940bb888e 0x44c462837b06ea 0x2e40c040c18d32 0x16bc00f847f0afa)) (q (w 0x246c20d8339084e 0x231424580c105f6 0x30c2a4401f8d32 0xce44f688c681ab) (w 0xe741c984af065e 0x2f42f840d985f6 0x4fc0a082d481d7 0x7e00f811281fb)))))) (q (q (q (q (q (w 0x41618280bd00e5 0xba07ec0fd0c61 0x415141078e9a 0x456116802e8227) (w 0x45e000843f0d25 0x4ec0b680810221 0x2342088c8d7026e 0xfac04781b70d0e)) (q (w 0x23e1bc837f1126 0x8ca08cc0e71121 0x99c017411b846a 0x32611a80c88247) (w 0xba059c0b3005d 0x90c01740b98172 0x4de131802e8263 0xba09ec229005d))) (q (q (w 0x8d413e415782f2 0x5d611a827682cb 0xba0bcc2350301 0x8d40564181902e) (w 0x676450802e815b 0xba0d2c7ad005d 0x8d400241ad844e 0x5611a8014800b)) (q (w 0xba0d7c2350505 0x8d4231417d82fa 0x6de11a83b28363 0x60a017c597005d) (w 0x8d40154183846a 0x76e224868c8057 0x177a0efc43f0e11 0xdd402741e38296)))) (q (q (q (w 0xce401c81a4809f 0x12bc48041ef865e 0x1d520fdc315075a 0x16e41024203871e) (w 0x7417742058f7a 0xe4c042832f036e 0x7cc47082fb00f6 0x30c05b8340803b)) (q (w 0x4449680ee810b 0x15cc491802c8023 0x212a008c011071e 0x43c1d840ef8662) (w 0x28c0b080f9030a 0x1ddc432800e8147 0x10bc4d7400f862e 0x441c780a281f3))) (q (q (w 0x6140094011925a 0x4e49680a50eee 0x28e3ca832b0059 0x4405187d30191) (w 0x3a008c38f0026 0x5ac1ce82ed01ce 0xe3c08080bf016a 0x584016400f925a)) (q (w 0x3c00880c3016e 0xe72007c92d071e 0x130409887eb095e 0x4bc213401185f6) (w 0x6d42578339066a 0x12cc0c18189073a 0x4600882fb0982 0x1c4400081db0e15))))) (q (q (q (q (w 0x1c2a009c711107a 0x16ea051c001087e 0x29605a832300ce 0xcd41a7835d00e9) (w 0xe4425782fb084e 0x29405a832300ce 0xddc189406791c2 0xe4c1c88074814b)) (q (w 0x39e18c833280eb 0xeac06b83570a2d 0x7cc027865d00ee 0x1c7c31485e30c8e) (w 0x54c0a3814f0282 0x292087c0670c12 0x2e4016405980b2 0x13c0f740a58656))) (q (q (w 0x4be17d832303e6 0x1a3a098c37701ad 0x1ce203811f00e6 0x10ca0b0c00f1335) (w 0x266c46280c105f6 0x1a3411584b7003e 0x54c347401f82c2 0x1cc30a80eb003e)) (q (w 0x1a4200fc01f0d1e 0x4349843f126e 0x1a62039c01f0d32 0x1ce039801f0226) (w 0x14c415e85bf0549 0x9542d040c1898e 0x1dc088808f0ad2 0x53c2e986c902da)))) (q (q (q (w 0x1cc06a80c301e2 0x1a64146840f0982 0x5d41454073803e 0x1a64260828d00e6) (w 0x152039c5f1003e 0x1a4c3ee868512ae 0x1cc00f86990002 0x7c34c84070152)) (q (w 0x1cc026803a80e7 0xee07e801f0d32 0xee01d81050d1d 0x13600f84bb0d31) (w 0x1a3c026840d01b1 0x1a6201dc03b020a 0x2ea026c01f022e 0x1a4c02686910076))) (q (q (w 0x7e00f86990002 0x1da201dc1d50561 0x180a019c7f70066 0xfcc20a404d8892) (w 0x1de019857e80e7 0x8041ed81ed1365 0x23e04e809506fe 0x1efa00ac015046d)) (q (w 0x12e204ec40502fa 0xb2c44440a989ee 0xb0c27b40bb8582 0x10e44c3843a81ab) (w 0x1c2c00881de81b3 0x1c2c22386f50002 0xe442540118002 0x3f60df801e81d7))))))))) (q (q (q (q (q (q (q (q (w 0x154a082c157003d 0x19c38b411182b6 0x45e22e871e8227 0x7a0abc10f0e55) (w 0x111c37b405b80b6 0x586223861e82b7 0x960128455003d 0x5ae15383cd09c9)) (q (w 0x7a0b6c4470e71 0x96408841758376 0x1ee44774111873e 0xffc1fc88ee8307) (w 0x24b4014830e830b 0x1cd2014c317071e 0x17aa0dac44708b6 0x17a20ddc147027e))) (q (q (w 0x17fa0ddc1bb0736 0x6fe30d863f0282 0x75643485890bfd 0x76e32381410c11) (w 0x77e31481470c11 0x1f404d81f90301 0x47409a83f30322 0x344ac80f10016)) (q (w 0x972005c081059e 0x2c1a1807f006e 0x2040788003027a 0x2e1c080aa8007) (w 0xc0ee81e90135 0x51c03680810016 0x6ec006895903aa 0x15404e80550516)))) (q (q (q (w 0x2e26081de8007 0xe02a828b0006 0x7c04e81470961 0xc083881903be) (w 0x6ec09e80f110ce 0x153a001c0550516 0x8ac310400d82fa 0xc0a3819c806f)) (q (w 0xa2c0058055013a 0x34313400380aa 0x77c0a38137003e 0x113402a80030246) (w 0x48c0ef8137003e 0x77c04e80550006 0xa2c001812300aa 0x2e3e8801e8007))) (q (q (w 0xe3c47e89230241 0x1b611586be801b 0x1f61fb83fd01ad 0x16ac0f285b9099d) (w 0x8ac2c984b90356 0xfc40c2407f85da 0x27623481b08137 0x372055c3fd03f5)) (q (w 0xc8c03d40dd800e 0x41e14e820480f7 0x7a08ec275003d 0x9ac00f41218432) (w 0x4d610b801e8247 0x7a035c06b003d 0x1c400f406f80de 0x196032801e80e3))))) (q (q (q (q (w 0x7a031c063003d 0x17c00f405780ae 0x4f6134801e80bf 0x7a09bc137003d) (w 0x64c00f417d831e 0x6160cc801e8303 0x7a0c7c197003d 0x5ec00f417782ee)) (q (w 0x1a6034801e82f7 0x7a0c8c195003d 0x6f400f4047808e 0x7e0dc801e8327) (w 0x5920bcc1a702f1 0x4142154165834e 0x109c0f38178832b 0x47426041798856))) (q (q (w 0x6660388334832f 0x49425c84a304ad 0x2540408306833b 0x63c18c87c6812b) (w 0x19c42af86df08ba 0xe4c10e8540834f 0x16bc0168343103a 0x246c17d817b02ee)) (q (w 0x11743e3841b0872 0x1b7c338867d0abe 0x64a0d3c18f034e 0xf7c2ab41ab831e) (w 0x39401641b18382 0x182a084c94b0212 0xb2427b41b98456 0x72c010802c8377)))) (q (q (q (w 0x23e420d82cb06c2 0x37c09c4021862a 0x2ac36e818281bf 0x11140388719062a) (w 0x17c016413988ba 0x111c38c418380d2 0x40e5c6f7037b 0x10fc38c41dd8e3e)) (q (w 0x19c37b41e58002 0x20d20f3c79f0896 0x23ba0f4c41b02f6 0x80c1c786dd0a56) (w 0x7b418b81a483db 0x1de431141a58cce 0x2fc08440b18162 0x5e625781788213))) (q (q (w 0x3aa0f6c38f0641 0x150c0c94035806a 0x742075c25f04ba 0xb44117825f02fa) (w 0x110c089417d8d12 0x113c0cb80010e32 0x44e0008719032e 0x10bc08981e70e3d)) (q (w 0x13dc0e7863e83a3 0x63c09e84b90376 0x1c840e880550e32 0x44c38f839f0a3e) (w 0x6ec033812a8377 0x116438b81130e3e 0x4ae089871f0376 0x4ac36080d50971)))))) (q (q (q (q (q (w 0x1c7c1cf851f0e42 0x250c03f40d58226 0x106c0f481950166 0x35429a848508c2) (w 0x1c6426380670dee 0x12e42d4877103a2 0x147c390812b0d82 0x2684089871f073e)) (q (w 0x5f203fc1130e3e 0x5dc0bd81910f22 0x110438b80fd0326 0x177403581ab0e32) (w 0x4f4333820b041a 0x64410f80b08167 0x18fc070825f0f16 0x2cc17082b7058a))) (q (q (w 0x14c42bc829d027a 0x45a058c4b90b62 0x1b0405880b38226 0x12e414e85b1051e) (w 0xe7c28f872100aa 0x1fc39181130e3e 0x70409687648163 0x1d5c2bc818b0362)) (q (w 0xa5c09284ab0b52 0x11dc25c85b10a62 0x1f1a06ac19d08f2 0x127406a4117831e) (w 0x1fc38d86d9033a 0xe7c28f87210162 0x3f2058c1130e3e 0x1ac10586c1027a)))) (q (q (q (w 0x14c442a82150bba 0x147c39084b90b62 0x59c089871f073e 0x16c2035c0b30162) (w 0x1c8406ac4b90e3a 0xe7c089871f0a3e 0x128406582b281fb 0x74c14f817d098a)) (q (w 0x18fc00b81f6824b 0x39406d80e10b4a 0x236c28440178e36 0x70c256818f0a16) (w 0x5c0be825b04be 0x3f4360813d024a 0x2c4035818b056e 0x15e42dc87570166))) (q (q (w 0x12e42d885ab0b52 0x1c8403f87230cce 0xe7c38f851f0a3a 0x1c7c22880550226) (w 0x3ac0ba40178226 0xbec0bc839c80d7 0x2c6222871880ff 0x2ce4e083f301ad)) (q (w 0x16e02d80650059 0x3dc01740658462 0x1c1a017c1370322 0xde406b40db802e) (w 0x61c00f40e586fe 0x3de06d85fe81d7 0x1c40cc82ff0221 0x3f644a8185062a))))) (q (q (q (q (w 0x1b7405587b901ad 0x27a055c31500e2 0x168203cc0790242 0xc740c2805701e6) (w 0xe4021806a813f 0x63c20d87c701b2 0x20c09a82088073 0x10e247818105b6)) (q (w 0x15e02b80630059 0x24b403e80290759 0x35a031c007071e 0x18c28e81a1125a) (w 0x18e25b827f0406 0x20e02881a30855 0x135c1e280ad11d9 0xc420d838f0106))) (q (q (w 0x221436d841b01d2 0xd1a041c7b30b06 0xf0c1da8261063a 0x8c421840ad831e) (w 0x66c21c802d0a0a 0x7a420d83c3015a 0xe3c041818f0db6 0x1642041c583110a)) (q (w 0x23b408a802d030a 0x3a4215805109ae 0x1b6c0f481050836 0xe3c2c188850106) (w 0x30c05b87ae8107 0x117404140ad800e 0xe7418086da8107 0x3a649685fa81b3)))) (q (q (q (w 0xfdc06b838f01b1 0x3a4055808307fa 0x20c1fe83f701ae 0x20c1f7806308b6) (w 0x2140d7406388ba 0x224419a804100d2 0x10600382f7062a 0x2b4042837d01dd)) (q (w 0x226c30785d105ee 0x13cc0a481510286 0xff41fb80d70802 0x20c22d8063000e) (w 0x2c409c804080c7 0x1bdc1fe83f701ae 0x20c1f7845b00c6 0x18c37b81a508ba))) (q (q (w 0x18e04183ef08b6 0x11a4232853502b1 0x20e0cb85f480d3 0x2f4042c1530c11) (w 0x3661a987388157 0x180c074c4470bf5 0x3ce05e815301df 0x71c0e684810559)) (q (w 0x35c269817f0236 0xc5c20e833706be 0xd4079892d126e 0x13040f580b70246) (w 0x1c0558001094e 0x10fc0ab8700806b 0xf2079c735036a 0x534314403d871e))))))) (q (q (q (q (q (q (w 0x10741de4113806a 0x24b449b811581ae 0x6dc06481ed1242 0x1f4c0cb838f035e) (w 0xd40898001071e 0xf340558628806b 0x18ea055c0350e8e 0x40a28643088e)) (q (w 0x1c253840701c6 0xbdc03e851881c7 0x237c071807d8976 0xd40038407094e) (w 0x13e426040358156 0x189c05e86028157 0x44e1ff826e81c7 0xe3c3e9803d01fd))) (q (q (w 0x3fe0a98609006a 0x3fc00082910069 0x449b88a48237 0x3fe07f80350236) (w 0xd607f84490069 0x6fa07fc57b0e31 0x277208dc11305d2 0x129c46f811b087e)) (q (w 0x2f4003800101fe 0x504300411b806a 0x1f40ee404b8096 0x180c0a08642824b) (w 0xf4c14e804b0116 0xfbc1f8805101b2 0x237c09283ed07ce 0x6cc000839f094e)))) (q (q (q (w 0xd408d80bd000e 0x17d40a086348097 0xbdc08a408b8246 0x3240f68921126e) (w 0x237c3e981b7035e 0x3260258001071e 0x110c38b8113014d 0x65c31180010e32)) (q (w 0x29e00384a711be 0xfb41f380510e49 0x112425388df08aa 0x14600380a70002) (w 0x2d4016805b119d 0x14408e838f0fa6 0x12e01a804b0192 0x2dc016815d03b5))) (q (q (w 0x6d4025838f1246 0xd438f800f0e02 0x204201ac0bd0096 0x77a028c60907e2) (w 0x3ca01ac04b006a 0x29e1c781270266 0x229201ac04b006a 0x112438c404b8892)) (q (w 0x24d40f4802c8193 0xfb4063402d871e 0x23f40f540c787ce 0x1f6449840d9871e) (w 0x46e0b18608822b 0xe3c05b8573060d 0x49610084168247 0x1a8a06cc0c701b1))))) (q (q (q (q (w 0x1c4ac4127800e 0x4b600381ac8257 0x72099c00705a5 0x1c0f7401d800e) (w 0xa60038028826b 0x24a006c0070019 0x1441d74007800e 0x46c1c78923035e)) (q (w 0x14406c811a80a3 0x8c42681da80a3 0x14408d892311be 0xf2011c11b001e) (w 0x16a01ec38f0fa6 0x19c3954051816a 0x8e053802280b7 0x40a984470c05))) (q (q (w 0x414840938046 0x24c0a985fa814f 0x417481bc8127 0x18205ac0930046) (w 0x131c08a406187e2 0x366000816d053a 0x146406c80610115 0x1860d984c10976)) (q (w 0x2d403088f303b9 0xd601180350126 0x255c030c00b0d79 0x437d82e90e06) (w 0xd437b88f30e0a 0x414880930046 0x10fc38b40358046 0xd40cb80228117)))) (q (q (q (w 0x180a01ac023014e 0x24e011800102a6 0xa405784030c81 0x14ac49b818d0c02) (w 0xd4243838f087e 0x24c14280348053 0x2772014c0930052 0xa438c843f126e)) (q (w 0x20dc01180350002 0x24dc2b840298046 0x8c000800b0d8a 0x5ca014c029006a) (w 0x3c014409380de 0x1f41ce4029806a 0x1e1447980ad11e2 0xa447981d5071e))) (q (q (w 0xe22014c023006a 0x4026407d8002 0x2b6000804a809b 0x12a057c4490e49) (w 0xd40148001126e 0xd403380298046 0x1c9422a8196806b 0xd40cb84490002)) (q (w 0xc7a011c0230052 0x13c424b8207007e 0xa602e84d502be 0x105c208834d1019) (w 0x1d1c00280f2806b 0x14da01fc0230e22 0x12a4014405d828e 0x80403a820f0053)))))) (q (q (q (q (q (w 0x26540a785e300e6 0x1741a483cf0c52 0xf4c1db83d90e3e 0x137c28b873b0dd2) (w 0x1c443a481410c8e 0x54c02e40738046 0x244046809480bb 0xadc10080570a1a)) (q (w 0x53c3a7845f0bc6 0x203405b89950ee2 0x22f438f86290b6e 0xd241a583cb079e) (w 0x1c040a08647098e 0xd620d803480af 0x1dc41d0898f1161 0x1cac44185b70eae))) (q (q (w 0x137c28b818f006a 0x504323846b0d96 0x7241b440358e92 0x67c078825f056e) (w 0x18a401a816503d6 0xf1c1e483b90e3e 0x11ac365805700ba 0x191c39d86e900e6)) (q (w 0x8c388829d0282 0x137c28b83270c12 0x1c7a01ac749007e 0x15e0c782eb0cba) (w 0x253c2f186cb01e6 0x16fc2db856f029e 0x43c39584551106 0x8c3888749053a)))) (q (q (q (w 0x182426f8517006a 0xc2c3f94035807e 0x43c01187110e02 0x16e42c587cf0e56) (w 0x30445885c50b8e 0x131c01a848907c2 0x1cec374803f053a 0xd601187110e92)) (q (w 0x104c072802902e1 0x137c28b81470c52 0x53c2f181530e3e 0x1c4414e87750c8e) (w 0x492014c7490046 0x137c28b802907d6 0x53c2f181530e3e 0x1c4414e87750c8e))) (q (q (w 0x15a014c7490046 0x1c44087872b08aa 0xa40da40578046 0x182401f80350e02) (w 0xa402b80f28053 0x53c4a785e30d96 0x145c2df85b70ade 0xfc26f829d1006)) (q (w 0x8c3888749006a 0x11b40f540298c12 0xfe4f081ea806b 0x53c2f180e5081d) (w 0x191c1d2871f07ea 0x13c1d540578282 0xa402b81de80bb 0x7aa014c609010a))))) (q (q (q (q (w 0x15e1fa82d905ce 0x1ce20d818f0871 0x131c40181d909c1 0x53405e862880eb) (w 0x194035408d8052 0x19609e818f04ba 0xe12048c8cb0aa1 0x105c21a88fb0402)) (q (w 0x2541098746812b 0x18a409f86471382 0x256046871f0586 0x1c0404a80150a2d) (w 0x1d2404680230e22 0x22fc42885c2802b 0x20404740959382 0x1dfc10582150bc6))) (q (q (w 0x25428b80bf0aa2 0x18a409f86470536 0x1d24046871f0052 0x1b2c014801500e2) (w 0x4fc4c58646802b 0x3aa047c08d0e3e 0x4cc3fb812102ee 0x178c040813b056e)) (q (w 0x21542ad87590296 0x14443a386cb0aa2 0x1c7c05f897507ea 0xa40288029011a) (w 0x4fc323808f01a6 0x178a040c0150c52 0x23438f86c90296 0x4fc323808107ea)))) (q (q (q (w 0x23400a871f0c52 0x202a00ac029017a 0x422040c8830fc2 0xa4028c13d00a2) (w 0x1c0422f8015802a 0xa422a805a811b 0x189a00ac08d002a 0x3a415a402982c2)) (q (w 0x5400080290292 0x16e00a80010396 0x54000814d0051 0x8c02d8013002e) (w 0x16e08e80908053 0x437d8449032d 0x23e3c280aa811b 0x24630180670e49))) (q (q (w 0x21a04ac4550892 0x431385e900ce 0x5340148153002a 0xa406d81d48053) (w 0x4c2fe40298046 0x16c0a585e08027 0x4301813f0c86 0x540008291088e)) (q (w 0x29c0cb405b828e 0x51c00a805b0bf6 0xa413c801480b7 0x29e080801c810f) (w 0x2ae36189570e5d 0x255c1ca40b5887e 0x24405580670bea 0x44798147004a)))))))) (q (q (q (q (q (q (w 0x16c00a8029064a 0x30600a800b010e 0x404880a70e49 0x5402d844908aa) (w 0x18b202dc0c10052 0x2c479861912ae 0x21c00a80010c4e 0x189c224805b0052)) (q (w 0xa600a800100b6 0x1660c4805901ad 0x1e1406882250e71 0x16e000800b0d8a) (w 0x16c043c1970c05 0x16e00087190e6e 0x4402d815302b5 0x4c2053c023002a))) (q (q (w 0xc242ee83370f72 0x6a42c688e3029e 0x18fc1e980970ada 0x149c02280d1129e) (w 0x54c39186c1090e 0x443c281eb00be 0x11600a800b0046 0x25e1ce84af03e1)) (q (w 0xd54060c2fb0672 0x29c02281eb00be 0xa4011801100b6 0x65c2fd4045802a) (w 0x34e0228015014f 0x93c02c82fb0131 0x149c2f581550b9a 0x7ac04181970c1a)))) (q (q (q (w 0x111c069808f0016 0x54014801100b6 0x46011804501ee 0x322022c0c300fd) (w 0x16600a800102a6 0x4071405b8022 0xa408f801500ff 0x9e402d80110892)) (q (w 0x60c0604011802a 0x54c0de405b816e 0x54c37b80150002 0x20c02d808a8107) (w 0xa400081530e32 0x16400a801109be 0x1fe08f807e80b3 0x21a041c11f058d))) (q (q (w 0x5405384470002 0x10fc041408780b2 0x21c03f84df00b6 0x4400a802900b2) (w 0x54000829100ff 0x21c04a807e810f 0x16602c80150002 0x144c0ff80090141)) (q (w 0x8c38589570e2a 0x4402c80150002 0x253c3f080748013 0x1ce423583dd07c2) (w 0x4398864303fe 0xb9414e8407023e 0x5042238023848e 0x18ec0ff870480eb))))) (q (q (q (q (w 0x504011895700ea 0x5401480590012 0x2c36240238022 0x5401184470002) (w 0x8e00a802300c2 0x401180bd01dd 0x41488029002a 0x20439c4023802a)) (q (w 0x2406880b50e4a 0x23cc14e80010442 0x8c00584df00b6 0x4400a802900b2) (w 0x4005805b004e 0x5400884df0052 0x11402540098046 0x5401180010012))) (q (q (w 0x23cc05540098052 0x137c014800b00b6 0xc9402c80250122 0x400480230022) (w 0x114041400b802a 0xc9400480250016 0xa402c80150046 0x1cda005c45b0013)) (q (w 0xdc315401189d6 0x8e0a38626802b 0x8c46981470c49 0x59c3e784e108e6) (w 0xa7411d823f0946 0x87c16c80348047 0xa740a0823b0c82 0x1ce4031870a804b)))) (q (q (q (w 0x18f4031864a804f 0x1c1c03187228053 0xde03686cc806b 0xee14c803b11fd) (w 0x1ffa022c0ff0e6d 0x225a025c2c300ee 0x1af202cc7fb009e 0x1c2202dc61f0216)) (q (w 0x712030c72f00c6 0x24b404d406d83d2 0x1d6007863f110a 0x26bc00589370df5) (w 0x10406b40778012 0x10644283ff07f2 0x1ffc01982230189 0x16c298856f0586))) (q (q (w 0x16c403186db0836 0xce00481470972 0x16c42b7888100e9 0x8202dc0090972) (w 0x3c36089a11056 0x2402d831500c6 0x2c03b81530066 0x1bf445784ca8067)) (q (w 0x16a43b880330e62 0xce004800b0972 0x1c1402081430051 0x9c005800900c6) (w 0xd62014c0330012 0x1fec027889700de 0x9c38280290e46 0x2c00480630066)))))) (q (q (q (q (q (w 0x60c03d8168804f 0x1bd40a38621016e 0x54c38380090016 0x6c0044027804e) (w 0xce0d380368053 0x17201bc39f0012 0xa401b405b874a 0x9c1cf822b0022)) (q (w 0x75c49840278012 0x112014c0090f6a 0x14c401d403782a6 0x1c1425c85b10af2) (w 0x116005800900c6 0x4ac1308231060d 0x176431d809f01ea 0x51c0a781410c3e))) (q (q (w 0x1142b286bd03a6 0x1160058027006e 0x12e42d885310051 0x18d2014c0270012) (w 0x12400386c10286 0x12e42d8853f0206 0x2244065800f0012 0xa401b80450082)) (q (w 0xac40b388a2800f 0x16c4298829902de 0x1400580270972 0x2411080070022) (w 0x176c01f863c804f 0x51c0a781410c42 0xac01380050d7e 0x2400380110016)))) (q (q (q (w 0x2400d8712800b 0x1c00880050066 0x117400440058012 0x4c2002c005000f) (w 0x1114004401b86fa 0x157a002c005004f 0x21440594029885e 0x18c382402b8822)) (q (w 0x18c31040338dea 0x114400440378c5a 0x10628b802a807f 0x1b3c31a805b0c31) (w 0x12617b80d6808b 0x9141d080cf0619 0xf4419d83dd0716 0x51c23b85550ab2))) (q (q (w 0xa7424a895512d6 0x1dc43ab85b10af2 0x16ac2dc809d0b52 0x1cba02ec0090972) (w 0x59c2168725004a 0x8fc011847308ea 0x16e42988045020e 0xa7425c85b10b56)) (q (w 0x15c2ec40258012 0x1c1431d861f0d7a 0x960a0814f004a 0x14c4012811f0045) (w 0x12e42d585b90b62 0x7ac31140238012 0x1b042ee814713c2 0x8c38c86f70c7e))))) (q (q (q (q (w 0x11140a0814f00ba 0x16c429888550012 0x54c00580090972 0xfc449f4023800a) (w 0x18f2012c6f50c76 0x137c25b800f0082 0x12dc0a0802509e6 0x8c27984df0012)) (q (w 0x1b02012c0050016 0x188c29888550246 0x1c1c25c81470b62 0x2400580250dee) (w 0x16011800502a6 0xd401f801d00c1 0x2c002803302a6 0x9608f80230012))) (q (q (w 0x1c5402d81410c79 0xd40128037001e 0x54c01180050066 0x2ea002c0090016) (w 0x9c30086030836 0xe3c00585fb007e 0x142fe800900c6 0x10cc036801c8047)) (q (w 0x17ec17d81f3009e 0x243df800b000a 0x242ff8405000a 0x17c073401d800a) (w 0x11cc0b585e900da 0x106c17d842703e2 0x7425c85ab0b72 0x142fd84df0012)))) (q (q (w 0x2400287bf0016 0x6e40048005080a 0x117400480050046 0x1b6c00440058012) (w 0x7a406380dc803b 0x1c2403880588047 0x114400286db1342 0x19c37a40258012)) (w 0x94002800908b6 0x3f401186f6804f 0x2422d8025004e 0x23800a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,1499188),(2,1245237),(3,434217),(4,983093),(5,598069),(6,14899929234),(7,15101255881),(8,1035945570361876582),(9,117655797940248),(10,963856090486743068),(11,123155570753623),(12,123709756670111),(13,119860794826897),(14,15302459445),(15,792724804889280552),(16,9371986446866886238354),(17,1040384296252514344),(20,138546787590247),(21,140752589496479),(22,69823915691447919261663272),(23,968374534258720808),(24,109963377582134),(25,900789202827526216),(28,631419243951199351076136869928),(29,11807303385682022932525),(30,15503909017),(33,9408879905323732836392),(35,136901613223976),(36,119860593500357),(37,51510160965159271914137195879304888360),(38,136899398541336),(39,123709689569481),(40,12282175528),(41,69820152100728444130148407),(42,1253428),(45,1148541613527785629),(47,110510113611816),(49,17114521721),(50,1040432129505411112),(51,15369576601),(52,210015244607574),(53,6789226069126456344616),(55,110510650499112),(56,110511187370024),(57,1071983720276615208),(60,7674624743720103247912),(62,138555176222761),(66,136349643374689),(68,8301967165713808564359),(70,136902620684360),(73,1013420430231478312),(75,138553834741956),(81,136903559782486),(82,1097780),(84,572025880273469493),(86,16711974953),(87,126459138834473),(88,126458870571104),(92,1204276),(99,125909182701783),(100,126458870366249),(102,4686017983607143129113),(106,68727597359157),(111,87421443301508),(118,4612235516959581986869),(124,15301812327),(125,69827377422389),(130,125905154768936),(134,69820152100722944894230553),(135,136354811420792),(136,69823399088004176815374468),(137,1031446924644360351),(139,1040457421293019176),(140,1040449724912705671),(147,7416415360485822627972),(148,109961364316184),(150,9408623198495705374772),(151,125909182521396),(154,114362699776052),(158,101717107744808),(180,125358687854678),(194,127004801294376),(196,1794244),(199,127005875298344),(201,828759099600601128),(202,1031448572635545640),(204,905332389907210280),(218,16644882505),(239,136349912072312),(241,125353990062109),(242,136904230871136),(244,127008962027560),(254,1040457420286337199),(277,16979533911),(306,16711360564),(319,15436677241),(325,1286196),(328,15436677161),(344,1387141674270367780),(358,15301640289),(372,16980582625),(414,123155906297881),(465,1040445326866129032),(466,140202430685341),(498,123158725075040),(514,126454038732824),(563,139646432870424),(577,138554371571884),(589,1391682112234962997),(622,109961632350233),(664,3547445),(680,1253510),(687,138553901154425),(695,3547447),(700,3547457),(720,59847953106111429574983815),(763,9150490359409638965264),(824,138551887888505),(825,4686035992508094652447),(856,136354743648329),(873,139653278580857),(875,125356540370998),(877,15302459513),(879,138553766936697),(885,1116972980930379896),(887,391846156621488159),(952,3383679),(989,127008760733831),(991,125354527105048),(1007,14899929238),(1011,1396185707164614694),(1021,1040455223679312073),(1066,169333179736117),(1080,16644866089),(1105,7895945109968381460552),(1129,129757876101284),(1141,544969643463712790),(1165,127008962584740),(1177,963883583378350217),(1185,130857387704455),(1227,963883583378350223),(1232,125359358943328),(1238,1144041314113142950),(1239,15436906617),(1254,125354795540508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1c94002806704fd 0x8e011800908a2 0x3b2012c13d0071 0x9e14e86410842) (w 0x12dc28b802b0db5 0x1b5a015c00909e6 0xd6004800500a2 0xac24d80270561)) (q (w 0x5c2638673053a 0x24011822b000a 0x8ac01a86df0586 0x22013c0230012) (w 0x16840f1402b8dae 0x37c2a881850632 0x114402d89cd017e 0x1400486db00e2))) (q (q (w 0x4fc05e89cc806b 0x114436980350c82 0x5c0138009000a 0x64a013c0050046) (w 0x26b41b3893303fa 0x4f40c78073022e 0x19c01840358836 0x19c201bc009000a)) (q (w 0xe7c01a803701f6 0x9c03380090456 0xde27980050046 0x22012c0250069) (w 0x19c01280358062 0x14011839f004e 0x265c281813a8073 0x6144a1843b0822)))) (q (q (q (w 0xfd405e85510112 0x18ea01fc0df0e0a 0xa74005803f0dde 0x7a4033841b073e) (w 0x1400b8027006e 0x8ac33880390046 0x8c01380670012 0x1440024017800a)) (q (w 0x9c42a86c4804f 0x4425c85b10a62 0x8c1cf8009002e 0x8e0b48008802f) (w 0x4640cc82fd0221 0x192013c071062a 0x1afc0a2863d01c2 0x5c002803d000a))) (q (q (w 0x940024037885e 0x7401b839f006a 0x74033802a803b 0x2fc0934025800a) (w 0x9409e818f00d6 0x7600e800500e2 0x19c4012c0d50011 0xae004822b003a)) (q (w 0x24015800b0065 0x2405e80148017 0x13ec1e987df000a 0x8ec149804b03ea) (w 0x53401d87e700d2 0x15e42b785310ee2 0x23ac2d885a90196 0x88421780170972))))) (q (q (q (q (w 0x2c00e82c30012 0x2c16180090152 0x2c1618053003a 0x74004842f002e) (w 0x9c03380228017 0x5a005c0050016 0x18aa00ac42f029a 0x8ac0128015017a)) (q (w 0x1400e80090016 0x56004827f0017 0x54033800b135d 0x160038009000a) (w 0x14132400780aa 0x2e4010855e8013 0x19c4002871300c6 0x4448d86708017))) (q (q (w 0x2c1cf81050052 0x7a005c45d000a 0xcd2008c1850f76 0xbec052831700be) (w 0x17f40948015800a 0x5e003800b0456 0x10ac08980b90059 0x33431d827f0836)) (q (w 0x8ac01981050dee 0x3200ec005002a 0x1400e80b9018e 0x3622d80170016) (w 0xc4002802f0149 0x228a006c015001a 0x34082841f088a 0x2e002800b0456)))) (q (q (q (w 0x2a006c0050515 0x1302005c45d08b6 0x5e0028015808e 0x1c00ec00d03bd) (w 0x1c042400b8016 0x1400a800a803f 0x5403e800a802b 0x1c02680168043)) (q (w 0x5442f040238016 0xbec09a81890036 0x1400084490df6 0x117c17480010192) (w 0x840058023002a 0x56002812e8017 0x4142fd891b0809 0x1c304845b000a))) (q (q (w 0x86003860908ba 0x246c058402382a6 0x8c1f28005020a 0x5414584dc8047) (w 0x84011845b000a 0x78400886ea802b 0x6541a884830172 0x6d420d88d303d2)) (q (w 0x1c04082800b09be 0x460028015021e 0xa2c313401588ba 0x117c0084021800a) (w 0x4600a810f0e02 0x25c09a4015802e 0x1400584df05f6 0x5400880010522)))))) (q (q (q (q (w 0x46002812c8017 0x11a00ac00508cd 0x140014023800a 0x17ec04687008007) (w 0x1c00587be800b 0x9e0038608804b 0x1b6a014c1690e21 0x1c300402b8016)) (q (w 0x2c166402d8016 0xbc228801e805f 0x2c0048600803f 0xc600b801e805f) (w 0xc400f8455005d 0x10fc301401f82a6 0xc600580ae805f 0xce005801f1341))) (q (q (w 0x1c5c01981e50e3d 0x3c00fc00b003e 0x1c2422880128067 0x3e005801f001e) (w 0x2c01586b10009 0x260048005801e 0x4004802f0c01 0x1b6a002c00b000a)) (q (w 0x17da004c00b0066 0x1fec0278337029e 0x114c39a8701062a 0x1cac002801f087e) (w 0x2c438800b0012 0xc2004c017000b 0x14000800908aa 0x28c0058029000b)))) (q (q (q (w 0x1600580050e12 0x1144392810d0059 0x2c1618445000a 0xe001800b0dae) (w 0xc3958001015d 0xc39580170016 0x1c30140058016 0xc01340018002)) (q (w 0x1c21f8000800f 0x8c00e4001800a 0x1e00081010006 0x408080030039) (w 0x1422a80070982 0x2c07c872a8003 0x400a4003887e 0x4006862c800b))) (q (q (w 0x42000c005028e 0x1bc00d804300f2 0x188c0a783a50bba 0x640244005867a) (w 0x1bc1c083a30126 0x34307814f0b9e 0x5040108153000a 0x940008003028e)) (w 0x9c000c00b0db6 0xc080801c8007 0x21c2000c0170002 0x58001015a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h56 h58 h59 h64 h74 h96 h106 h108 h110 h120 h122 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1167 85),Z2427,Z3932⟩,⟨Z331,(R u21 Z1467 21),(R Z2802 u120 120),Z4016⟩,⟨Z565,(R u106 Z1755 106),Z3245,Z4111⟩,⟨Z930,Z2055,Z3652,Z930⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1239 57),(R u52 Z2554 52),Z3951⟩,⟨Z406,(R u32 Z1516 32),(R u57 Z2924 57),Z4036⟩,⟨(R u16 Z675 16),Z1814,Z3318,Z4139⟩,⟨Z983,(R (R Z2191 u44 44) u59 59),Z3833,Z983⟩⟩,⟨⟨(R u65 Z128 65),(R u74 Z1317 74),(R u52 Z2649 52),Z3973⟩,⟨(R u106 (R u74 Z501 74) 106),(R u32 Z1559 32),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4056⟩,⟨(R u32 (R u16 Z783 16) 32),(R u101 Z1890 101),Z3443,Z4159⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2320 101),Z3880,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z178,(R Z1393 u123 123),(R u52 Z2667 52),Z3997⟩,⟨Z544,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z3180 u58 58) u64 64),Z4089⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1987 101),Z3568,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1106 85),Z2399,Z3911,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1180,Z2437,Z3937⟩,⟨Z344,(R u85 Z1487 85),(R u56 Z2814 56),Z4021⟩,⟨(R (R Z616 u80 80) u108 108),Z1765,(R Z3259 u123 123),Z4125⟩,⟨Z944,Z2064,Z3716,Z944⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u121 Z1265 121),(R (R Z2589 u116 116) u122 122),Z3958⟩,⟨(R u74 (R u65 Z440 65) 74),Z1532,(R u121 Z2939 121),Z4041⟩,⟨(R u74 Z703 74),(R Z1840 u44 44),Z3328,Z4143⟩,⟨Z992,(R Z2196 u59 59),Z3858,Z992⟩⟩,⟨⟨Z141,(R (R Z1363 u28 28) u59 59),(R u56 (R u52 Z2654 52) 56),Z3979⟩,⟨(R u74 Z506 74),(R u32 Z1563 32),(R u57 Z3111 57),Z4060⟩,⟨(R u16 Z790 16),Z1905,Z3491,Z4166⟩,⟨(R u85 Z1064 85),Z2339,Z3885,(R u85 Z1064 85)⟩⟩,⟨⟨Z183,Z1428,(R u37 (R u21 Z2720 21) 37),Z4001⟩,⟨Z548,(R u37 (R u1 Z1677 1) 37),Z3199,Z4097⟩,⟨Z894,(R u101 Z1997 101),Z3574,Z894⟩,⟨(R u85 Z1110 85),Z2411,Z3918,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 (R u32 Z1197 32) 56),(R (R (R Z2484 u80 80) u108 108) u110 110),Z3941⟩,⟨Z389,Z1500,Z2851,Z4026⟩,⟨Z645,Z1797,Z3293,Z4130⟩,⟨Z968,(R u121 (R u106 Z2096 106) 121),Z3742,Z968⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1277 121),Z2632,Z3963⟩,⟨(R u74 Z486 74),Z1544,(R u121 Z2943 121),Z4045⟩,⟨Z770,(R Z1866 u108 108),Z3339,Z4148⟩,⟨Z1023,(R (R Z2220 u108 108) u123 123),Z3864,Z1023⟩⟩,⟨⟨Z159,Z1368,(R u56 (R u52 Z2658 52) 56),Z3983⟩,⟨Z522,Z1592,(R u121 Z3132 121),Z4079⟩,⟨(R u16 Z795 16),(R u101 Z1937 101),Z3519,(R u16 Z795 16)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2351 u42 42),Z3897,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z187,Z1435,(R u101 (R u85 Z2746 85) 101),Z4006⟩,⟨Z555,(R u101 (R u65 Z1703 65) 101),(R (R Z3210 u110 110) u122 122),Z4101⟩,⟨Z903,(R u56 Z2028 56),Z3593,Z903⟩,⟨(R u21 Z1130 21),Z2415,Z3922,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1220,Z2488,Z3945⟩,⟨Z402,(R u32 Z1511 32),(R u56 Z2863 56),Z4031⟩,⟨Z657,Z1801,(R (R Z3314 u96 96) u120 120),Z4134⟩,⟨Z972,(R u121 Z2109 121),Z3780,Z972⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1310 u28 28) u58 58),(R (R Z2642 u116 116) u123 123),Z3968⟩,⟨(R u106 (R u74 Z495 74) 106),(R u32 Z1554 32),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4051⟩,⟨(R Z774 u80 80),(R (R Z1870 u108 108) u116 116),Z3432,Z4153⟩,⟨(R Z1038 u116 116),(R u37 Z2281 37),Z3874,(R Z1038 u116 116)⟩⟩,⟨⟨Z174,Z1375,(R u52 Z2662 52),Z3991⟩,⟨Z539,Z1598,(R u121 Z3144 121),Z4085⟩,⟨(R u21 (R u1 Z842 1) 21),Z1958,Z3531,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1102,Z2388,Z3906,Z1102⟩⟩,⟨⟨Z287,(R Z1442 u96 96),(R u56 Z2768 56),Z4012⟩,⟨Z559,Z1750,(R (R Z3234 u59 59) u64 64),Z4106⟩,⟨Z924,Z2046,Z3619,Z924⟩,⟨(R u85 Z1157 85),Z2421,Z3927,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1168 85),Z2428,Z3933⟩,⟨Z334,Z1470,(R Z2803 u120 120),Z4017⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1757,Z3246,Z4112⟩,⟨Z933,(R Z2058 u120 120),Z3658,Z933⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1242 57),(R Z2566 u58 58),Z3952⟩,⟨(R Z429 u10 10),Z1517,(R u57 Z2925 57),Z4037⟩,⟨(R u16 Z686 16),Z1817,Z3321,Z4140⟩,⟨Z985,(R (R Z2193 u44 44) u59 59),Z3835,Z985⟩⟩,⟨⟨(R u65 Z129 65),(R u74 Z1328 74),(R u52 Z2651 52),Z3974⟩,⟨(R u106 (R u74 Z503 74) 106),(R u32 Z1560 32),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4057⟩,⟨(R u16 Z784 16),(R u101 Z1891 101),Z3447,Z4160⟩,⟨(R u85 Z1060 85),(R u101 Z2322 101),Z3881,(R u85 Z1060 85)⟩⟩,⟨⟨Z179,Z1422,(R u37 (R u21 Z2710 21) 37),Z3998⟩,⟨Z545,Z1659,(R (R Z3181 u58 58) u64 64),Z4090⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1988 101),Z3569,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1107 85),Z2400,Z3915,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,(R u16 Z2439 16),Z3938⟩,⟨(R Z349 u69 69),(R u85 Z1490 85),(R u56 Z2815 56),Z4022⟩,⟨Z618,Z1770,(R Z3260 u123 123),Z4126⟩,⟨Z945,(R u57 Z2076 57),Z3719,Z945⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),(R (R Z2591 u116 116) u122 122),Z3959⟩,⟨(R u65 Z443 65),Z1533,(R u121 Z2940 121),Z4042⟩,⟨(R (R Z721 u80 80) u110 110),Z1845,Z3331,Z4145⟩,⟨(R Z1010 u28 28),Z2207,Z3859,(R Z1010 u28 28)⟩⟩,⟨⟨Z150,(R (R Z1364 u28 28) u59 59),(R u52 Z2655 52),Z3980⟩,⟨Z512,Z1572,(R u57 Z3112 57),Z4062⟩,⟨(R u32 (R u16 Z791 16) 32),(R u37 Z1913 37),Z3500,Z4167⟩,⟨(R u85 Z1065 85),Z2343,Z3886,(R u85 Z1065 85)⟩⟩,⟨⟨Z184,Z1429,(R u101 (R u85 Z2736 85) 101),Z4002⟩,⟨Z550,(R u37 (R u1 Z1678 1) 37),(R (R Z3205 u110 110) u122 122),Z4098⟩,⟨Z897,(R u101 Z1998 101),Z3575,Z897⟩,⟨(R u85 Z1111 85),Z2412,Z3919,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 (R u32 Z1200 32) 56),(R (R Z2485 u80 80) u110 110),Z3942⟩,⟨Z395,(R u32 Z1501 32),(R Z2853 u120 120),Z4027⟩,⟨Z647,Z1798,Z3296,Z4131⟩,⟨Z969,(R u121 (R u106 Z2100 106) 121),Z3747,Z969⟩⟩,⟨⟨(R u1 Z102 1),Z1282,Z2636,Z3964⟩,⟨(R u74 Z488 74),Z1546,(R u121 Z2944 121),Z4047⟩,⟨(R Z771 u80 80),(R Z1867 u116 116),Z3341,Z4149⟩,⟨Z1026,(R (R Z2221 u108 108) u123 123),Z3866,Z1026⟩⟩,⟨⟨Z161,Z1369,(R u56 (R u52 Z2659 52) 56),Z3984⟩,⟨Z528,Z1595,(R u121 Z3137 121),Z4080⟩,⟨(R u32 (R u16 Z796 16) 32),(R u101 Z1938 101),Z3521,(R u32 (R u16 Z796 16) 32)⟩,⟨Z1076,Z2382,Z3900,Z1076⟩⟩,⟨⟨Z264,Z1436,Z2753,Z4007⟩,⟨Z556,(R u101 (R u65 Z1704 65) 101),Z3211,Z4102⟩,⟨Z906,(R u56 Z2031 56),Z3610,Z906⟩,⟨(R u21 Z1140 21),Z2417,Z3923,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1230 u96 96) u120 120),(R u121 Z2516 121),Z3947⟩,⟨(R Z403 u80 80),(R u32 Z1512 32),(R u56 (R u52 Z2866 52) 56),Z4032⟩,⟨Z660,Z1808,(R (R Z3315 u96 96) u120 120),Z4135⟩,⟨Z980,(R u106 (R u74 Z2152 74) 106),Z3823,Z980⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R Z2644 u116 116) u123 123),Z3969⟩,⟨(R u74 Z496 74),(R u32 Z1556 32),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4052⟩,⟨(R Z775 u80 80),(R u37 Z1879 37),Z3433,Z4156⟩,⟨(R Z1039 u116 116),(R u37 Z2296 37),Z3875,(R Z1039 u116 116)⟩⟩,⟨⟨Z175,(R Z1390 u123 123),(R u56 (R u52 Z2664 52) 56),Z3992⟩,⟨Z541,Z1599,(R u121 Z3150 121),Z4086⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1969 37),Z3563,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1103 85),Z2392,Z3908,(R u85 Z1103 85)⟩⟩,⟨⟨Z288,(R Z1443 u96 96),Z2796,Z4013⟩,⟨Z560,(R u106 Z1752 106),(R (R Z3236 u59 59) u64 64),Z4107⟩,⟨Z925,Z2048,Z3620,Z925⟩,⟨(R u85 Z1158 85),Z2424,Z3928,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1170 85),Z2429,Z3934⟩,⟨Z335,(R u85 Z1475 85),Z2806,Z4018⟩,⟨(R u74 Z594 74),(R u106 Z1758 106),Z3252,Z4113⟩,⟨Z934,(R Z2060 u120 120),Z3661,Z934⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1245 57),Z2586,Z3953⟩,⟨(R u74 (R u65 Z434 65) 74),Z1518,(R u57 Z2928 57),Z4038⟩,⟨(R Z696 u10 10),Z1818,Z3325,Z4141⟩,⟨Z988,(R (R Z2194 u44 44) u59 59),Z3840,Z988⟩⟩,⟨⟨(R u65 Z130 65),(R Z1336 u122 122),(R u56 (R u52 Z2652 52) 56),Z3975⟩,⟨(R u106 (R u74 Z504 74) 106),(R u32 Z1561 32),Z3105,Z4058⟩,⟨(R u32 (R u16 Z787 16) 32),(R u101 Z1895 101),Z3456,Z4161⟩,⟨(R u85 Z1061 85),(R Z2325 u110 110),Z3882,(R u85 Z1061 85)⟩⟩,⟨⟨Z181,Z1423,(R u37 (R u21 Z2716 21) 37),Z3999⟩,⟨Z546,(R u37 (R u1 Z1666 1) 37),(R (R Z3184 u58 58) u64 64),Z4092⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1995 101),Z3570,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1108 85),Z2401,Z3916,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1190 32),Z2469,Z3939⟩,⟨Z383,(R u85 Z1493 85),Z2849,Z4024⟩,⟨(R Z642 u5 5),Z1788,(R Z3263 u123 123),Z4127⟩,⟨Z959,(R u57 Z2080 57),Z3722,Z959⟩⟩,⟨⟨Z88,(R u121 Z1271 121),(R (R Z2593 u116 116) u122 122),Z3960⟩,⟨(R u65 Z449 65),Z1536,(R u121 Z2941 121),Z4043⟩,⟨(R u16 Z730 16),Z1848,Z3333,Z4146⟩,⟨Z1017,(R (R Z2217 u108 108) u123 123),Z3860,Z1017⟩⟩,⟨⟨Z156,(R (R Z1365 u28 28) u59 59),(R u52 Z2656 52),Z3981⟩,⟨Z518,Z1579,(R u57 Z3117 57),Z4063⟩,⟨(R u32 (R u16 Z793 16) 32),(R u101 Z1932 101),Z3505,(R u32 (R u16 Z793 16) 32)⟩,⟨(R u85 Z1066 85),Z2345,Z3895,(R u85 Z1066 85)⟩⟩,⟨⟨Z185,Z1430,(R u101 (R u85 Z2742 85) 101),Z4003⟩,⟨Z551,(R u101 (R u65 Z1692 65) 101),(R (R Z3207 u110 110) u122 122),Z4099⟩,⟨Z898,(R u101 Z2000 101),Z3578,Z898⟩,⟨(R u85 Z1112 85),Z2413,Z3920,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 (R u32 Z1202 32) 56),(R (R Z2486 u80 80) u108 108),Z3943⟩,⟨(R Z400 u80 80),(R u32 Z1504 32),(R Z2855 u120 120),Z4028⟩,⟨Z648,Z1799,Z3302,Z4132⟩,⟨Z970,(R u121 Z2102 121),Z3756,Z970⟩⟩,⟨⟨(R u65 Z116 65),Z1288,Z2639,Z3965⟩,⟨(R u106 (R u74 Z489 74) 106),(R Z1547 u96 96),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4048⟩,⟨(R Z772 u80 80),(R (R Z1868 u108 108) u116 116),Z3401,Z4151⟩,⟨Z1029,(R Z2222 u123 123),Z3868,Z1029⟩⟩,⟨⟨Z172,Z1372,(R u56 (R u52 Z2660 52) 56),Z3985⟩,⟨Z531,Z1596,(R u121 Z3138 121),Z4083⟩,⟨(R u32 (R u16 Z797 16) 32),(R u101 Z1941 101),Z3522,(R u32 (R u16 Z797 16) 32)⟩,⟨(R u21 Z1077 21),Z2383,Z3901,(R u21 Z1077 21)⟩⟩,⟨⟨Z284,Z1440,(R u56 Z2764 56),Z4008⟩,⟨Z557,Z1712,(R (R Z3232 u59 59) u64 64),Z4104⟩,⟨Z921,Z2042,Z3614,Z921⟩,⟨(R u21 Z1142 21),Z2418,Z3924,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z1232 u96 96) u120 120),Z2537,Z3948⟩,⟨(R Z404 u80 80),(R u32 Z1513 32),(R u56 (R u52 Z2872 52) 56),Z4033⟩,⟨(R Z669 u69 69),Z1811,(R (R Z3316 u96 96) u120 120),Z4136⟩,⟨Z981,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3830,Z981⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z2645 u116 116) u123 123),Z3971⟩,⟨(R u106 (R u74 Z498 74) 106),(R u32 Z1557 32),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4053⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),Z3437,Z4157⟩,⟨(R Z1040 u116 116),(R u101 Z2316 101),Z3876,(R Z1040 u116 116)⟩⟩,⟨⟨Z176,(R Z1391 u123 123),(R u56 (R u52 Z2665 52) 56),Z3993⟩,⟨Z542,(R Z1601 u96 96),Z3155,Z4087⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1985 101),Z3564,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1104 85),Z2394,Z3909,(R u85 Z1104 85)⟩⟩,⟨⟨Z289,(R Z1446 u96 96),Z2797,Z4014⟩,⟨Z561,(R u106 Z1753 106),Z3239,Z4108⟩,⟨Z927,Z2050,Z3649,Z927⟩,⟨(R u85 Z1159 85),Z2425,Z3930,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1171 85),Z2435,Z3935⟩,⟨Z343,(R u85 Z1481 85),(R u56 Z2811 56),Z4020⟩,⟨(R u74 Z605 74),Z1761,(R Z3258 u123 123),Z4124⟩,⟨Z936,(R Z2061 u120 120),Z3668,Z936⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u57 Z1251 57),(R (R Z2588 u116 116) u122 122),Z3954⟩,⟨(R u74 (R u65 Z437 65) 74),Z1519,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4040⟩,⟨(R u74 Z702 74),(R u52 Z1828 52),Z3327,Z4142⟩,⟨Z989,(R (R Z2195 u44 44) u59 59),Z3854,Z989⟩⟩,⟨⟨Z139,Z1341,(R u56 (R u52 Z2653 52) 56),Z3978⟩,⟨(R u106 (R u74 Z505 74) 106),(R u32 Z1562 32),(R u57 Z3106 57),Z4059⟩,⟨(R u32 (R u16 Z789 16) 32),(R u101 (R Z1904 u69 69) 101),Z3488,Z4165⟩,⟨(R u85 Z1062 85),Z2332,Z3883,(R u85 Z1062 85)⟩⟩,⟨⟨Z182,Z1424,(R u37 (R u21 Z2719 21) 37),Z4000⟩,⟨Z547,(R u37 (R u1 Z1672 1) 37),Z3186,Z4093⟩,⟨Z883,(R u101 Z1996 101),Z3572,Z883⟩,⟨(R u85 Z1109 85),Z2409,Z3917,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 (R u32 Z1191 32) 56),(R (R (R Z2483 u80 80) u108 108) u110 110),Z3940⟩,⟨Z386,Z1496,Z2850,Z4025⟩,⟨(R Z644 u5 5),Z1796,Z3291,Z4128⟩,⟨Z967,(R u121 (R u106 Z2093 106) 121),Z3724,Z967⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1274 121),Z2594,Z3962⟩,⟨(R u65 Z450 65),Z1543,(R u121 Z2942 121),Z4044⟩,⟨Z761,(R (R Z1865 u108 108) u116 116),Z3337,Z4147⟩,⟨Z1020,(R (R Z2219 u108 108) u123 123),Z3861,Z1020⟩⟩,⟨⟨Z158,(R (R Z1366 u28 28) u59 59),(R u52 Z2657 52),Z3982⟩,⟨Z521,Z1591,(R u57 Z3118 57),Z4064⟩,⟨(R u32 (R u16 Z794 16) 32),(R u101 Z1934 101),Z3512,(R u32 (R u16 Z794 16) 32)⟩,⟨(R u85 Z1068 85),Z2349,Z3896,(R u85 Z1068 85)⟩⟩,⟨⟨Z186,Z1434,(R u101 (R u85 Z2745 85) 101),Z4004⟩,⟨Z554,(R u101 (R u65 Z1698 65) 101),(R (R Z3209 u110 110) u122 122),Z4100⟩,⟨Z901,Z2011,Z3579,Z901⟩,⟨Z1129,Z2414,Z3921,Z1129⟩⟩⟩,⟨⟨⟨Z35,Z1214,(R (R (R Z2487 u80 80) u108 108) u110 110),Z3944⟩,⟨(R Z401 u80 80),Z1507,(R Z2856 u120 120),Z4029⟩,⟨Z651,Z1800,(R (R Z3312 u96 96) u120 120),Z4133⟩,⟨Z971,(R u121 Z2106 121),Z3763,Z971⟩⟩,⟨⟨(R u65 Z117 65),Z1293,(R (R Z2641 u116 116) u123 123),Z3967⟩,⟨(R u106 (R u74 Z492 74) 106),Z1553,Z3052,Z4049⟩,⟨(R Z773 u80 80),(R (R Z1869 u108 108) u116 116),Z3408,Z4152⟩,⟨(R Z1037 u116 116),(R u37 Z2278 37),Z3873,(R Z1037 u116 116)⟩⟩,⟨⟨Z173,Z1373,(R u52 Z2661 52),Z3986⟩,⟨Z532,Z1597,(R u121 Z3143 121),Z4084⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1957 u110 110),Z3524,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1081 21),Z2387,Z3902,(R u21 Z1081 21)⟩⟩,⟨⟨Z286,(R Z1441 u96 96),(R u56 Z2767 56),Z4011⟩,⟨Z558,(R u106 Z1749 106),(R (R Z3233 u59 59) u64 64),Z4105⟩,⟨Z922,Z2044,Z3615,Z922⟩,⟨(R u85 Z1156 85),Z2420,Z3926,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1235,Z2541,Z3949⟩,⟨(R Z405 u80 80),(R u32 Z1515 32),(R (R u56 Z2883 56) u64 64),Z4034⟩,⟨Z671,Z1813,Z3317,Z4138⟩,⟨Z982,Z2170,Z3832,Z982⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1314 u10 10) u28 28) u58 58),(R u56 (R u52 Z2648 52) 56),Z3972⟩,⟨(R u106 (R u74 Z500 74) 106),(R u32 Z1558 32),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4055⟩,⟨(R u32 (R u16 Z780 16) 32),(R u101 Z1889 101),Z3439,Z4158⟩,⟨(R Z1041 u116 116),(R u101 Z2317 101),Z3879,(R Z1041 u116 116)⟩⟩,⟨⟨Z177,(R Z1392 u123 123),(R u56 (R u52 Z2666 52) 56),Z3994⟩,⟨Z543,(R u32 (R u16 Z1609 16) 32),Z3158,Z4088⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1986 101),Z3566,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1105 85),Z2395,Z3910,(R u85 Z1105 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1449 21),Z2798,Z4015⟩,⟨Z563,Z1754,Z3240,Z4109⟩,⟨Z929,Z2052,Z3651,Z929⟩,⟨(R u85 Z1166 85),Z2426,Z3931,(R u85 Z1166 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
