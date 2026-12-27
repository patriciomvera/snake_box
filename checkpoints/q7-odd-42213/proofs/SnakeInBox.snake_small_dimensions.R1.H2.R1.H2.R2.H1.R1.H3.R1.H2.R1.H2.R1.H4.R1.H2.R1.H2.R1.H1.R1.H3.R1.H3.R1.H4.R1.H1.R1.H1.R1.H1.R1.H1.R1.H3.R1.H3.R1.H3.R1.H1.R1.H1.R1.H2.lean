import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362001443) (lf 155653) (lf 155653)) (lf 101716168335525) (lf 5436416071) (lf 1666398938913718322)) (node (node (lf 92919001391241) (lf 126456722931776) (lf 92919001391241) (lf 92919001391241)) (lf 11215841098488869093392) (lf 53331750395921) (lf 141304224555201)) (node (node (lf 118207768879251) (lf 16913465468) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297241) (lf 14832738461) (lf 3326271)) (node (lf 12953329809) (lf 17114341567) (lf 127008828350631) (lf 3441023))) (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 1695949) (lf 17114833147)) (node (node (lf 918820095555379332) (lf 1597547) (lf 918820095555379332) (lf 918820095555379332)) (lf 12953460881) (lf 15101206673) (lf 3457285)) (node (lf 153933305790472) (lf 11585104751532957909018) (lf 15101321435) (lf 3260747)) (node (lf 1368227) (lf 141300197728441) (lf 1958123) (lf 139647641436176))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 7315496973) (lf 1153060609606910140)) (node (node (lf 6493974569610265067656) (lf 123159664394326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 20669964338) (lf 122060220711062) (lf 3293467)) (node (lf 120409073885339) (lf 106115557138589) (lf 53332690051153) (lf 3408225)) (node (lf 125906229436549) (lf 1613893) (lf 1957999) (lf 15771828248))) (node (node (node (lf 22541666230281) (lf 109963377180726) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 7449731087) (lf 1153061708313116862)) (node (node (lf 1482905) (lf 15301697636) (lf 1482905) (lf 1482905)) (lf 105015777091751) (lf 68725987057741) (lf 3211569)) (node (lf 12819112079) (lf 69823350956091) (lf 1859683) (lf 3391859)) (node (lf 127004935774343) (lf 56630687948871) (lf 16040960177) (lf 10469859356)))) (node (node (node (node (lf 1204357) (lf 15301640227) (lf 1204357) (lf 1204357)) (lf 97318121808009) (lf 110514274869385) (lf 16779067570)) (node (node (lf 6198790635083801870468) (lf 138551351017536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106114751783057) (lf 114912858284177) (lf 17248821441)) (node (lf 100615582834823) (lf 136901614280857) (lf 1826911) (lf 3440961)) (node (lf 123705863938193) (lf 12819292335) (lf 127008761233574) (lf 85771570872336))) (node (node (node (lf 1122437) (lf 13087604776) (lf 1122437) (lf 1122437)) (lf 1532079) (lf 1695939) (lf 17114816699)) (node (node (lf 96216999387271) (lf 16913031292) (lf 96216999387271) (lf 96216999387271)) (lf 3959857203) (lf 1810629) (lf 3178761)) (node (lf 18790686728) (lf 12819325083) (lf 140202833862863) (lf 3359063)) (node (lf 29140078370853) (lf 9445602264933595545760) (lf 68726792429645) (lf 92369177608216))) (node (node (node (lf 13355835527) (lf 117659824472116) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 14832738501) (lf 2089087)) (node (node (lf 7674638256168252850312) (lf 15772336214) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101716973740197) (lf 8255135771) (lf 3522845)) (node (lf 981886983818403986) (lf 139101174472861) (lf 193520556818512) (lf 3539297)) (node (lf 8412526040113556504708) (lf 112713432342661) (lf 17114718439) (lf 10469269532))) (node (node (node (lf 84122371432583) (lf 126456051843126) (lf 84122371432583) (lf 84122371432583)) (lf 11745419407) (lf 14027448463) (lf 141304359002337)) (node (node (lf 810733705035399300) (lf 139653278580836) (lf 810733705035399300) (lf 810733705035399300)) (lf 855785096552530070) (lf 12839492372788972978204) (lf 3506485)) (node (lf 999887088542466190) (lf 69823216705591) (lf 1876069) (lf 3449251)) (node (lf 127005875298439) (lf 127007486189767) (lf 17248919729) (lf 11275624488)))) (node (node (node (node (lf 1335431) (lf 1335403) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 936859236700815496) (lf 2039992)) (node (node (lf 9887797121270329483268) (lf 14362001475) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318390276241) (lf 123709085556937) (lf 3227907)) (node (lf 14429642899) (lf 136901614182553) (lf 69825498701911) (lf 3547567)) (node (lf 123708011454617) (lf 9371810785588751548590) (lf 6913040425) (lf 105562780467216))) (node (node (node (lf 11074117765) (lf 125355600674856) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 1711436586065690716)) (node (node (lf 13892706439) (lf 123158724870216) (lf 13892706439) (lf 13892706439)) (lf 12282405043) (lf 1540282755446358038) (lf 3457297)) (node (lf 12416393353) (lf 9224227824150620029082) (lf 14967070935) (lf 3539287)) (node (lf 55528894275589) (lf 1597507) (lf 15906676941) (lf 10201096216))) (node (node (node (lf 7305658333200028598407) (lf 12080472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 14832738445) (lf 1720444884026638398)) (node (node (lf 1269907) (lf 125359358771296) (lf 1269907) (lf 1269907)) (lf 12685058213) (lf 14832853147) (lf 3309863)) (node (lf 1279072873654468620) (lf 139100905906333) (lf 141302345474257) (lf 3424615)) (node (lf 56628540153895) (lf 15369609413) (lf 17114718383) (lf 100066027552796))) (node (node (node (lf 110511187370119) (lf 138550679928886) (lf 110511187370119) (lf 110511187370119)) (lf 16040452239) (lf 16040845519) (lf 17249067233)) (node (node (lf 30238247673863) (lf 138553901154406) (lf 30238247673863) (lf 30238247673863)) (lf 106115288719541) (lf 14832853149) (lf 3424567)) (node (lf 999903581216882830) (lf 106115691405495) (lf 125909249589412) (lf 3391869)) (node (lf 8486322024707295297670) (lf 127007083520135) (lf 140753462198448) (lf 12215148598)))) (node (node (node (node (lf 873787397950718084) (lf 16912449571) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 114362699776136) (lf 8389615707)) (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 11879686289) (lf 14027432081) (lf 3326211)) (node (lf 14429905047) (lf 9150449853405433495704) (lf 12913153249393756520526) (lf 3424585)) (node (lf 303139) (lf 175926223028272) (lf 909419) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 16644374568) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 7315529805) (lf 208915598770268)) (node (node (lf 10035389090457605750796) (lf 15772221512) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12550824083) (lf 14899929286) (lf 3424537)) (node (lf 1270064576834265106) (lf 103916399665309) (lf 17114587351) (lf 3293533)) (node (lf 125905692598437) (lf 811075) (lf 15906480301) (lf 123155503644696))) (node (node (node (lf 40133852209159) (lf 139650057355316) (lf 40133852209159) (lf 40133852209159)) (lf 7449485359) (lf 6376005711) (lf 140204578824415)) (node (node (lf 1286291) (lf 16644833376) (lf 1286291) (lf 1286291)) (lf 1396149973036711958) (lf 1810525) (lf 3260715)) (node (lf 12684894365) (lf 9298010295745849426076) (lf 1153045214564941984) (lf 3285391)) (node (lf 96218610196615) (lf 1630279) (lf 131407143362735) (lf 109961632350236))) (node (node (node (lf 110510650499205) (lf 109964048269376) (lf 110510650499205) (lf 110510650499205)) (lf 35737416622097) (lf 1712209) (lf 141304224751841)) (node (node (lf 47832446984199) (lf 16912449643) (lf 47832446984199) (lf 47832446984199)) (lf 106115288719513) (lf 15101304989) (lf 3522875)) (node (lf 15100813469) (lf 12953575607) (lf 6912794663) (lf 3539325)) (node (lf 26940786647049) (lf 7896134315035445444742) (lf 140753327751344) (lf 1335363))))) (node (node (node (node (node (lf 155655) (lf 14362632278) (lf 155655) (lf 155655)) (lf 92919941079177) (lf 4899528713) (lf 2056419)) (node (node (lf 110511187435657) (lf 12885778496) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783081) (lf 53331750363153) (lf 17249018081)) (node (node (lf 10268893319) (lf 17047683198) (lf 10268893319) (lf 10268893319)) (lf 106115288703145) (lf 16980353181) (lf 3350935)) (node (lf 15100813457) (lf 12819325111) (lf 131407143297191) (lf 3506559))) (node (node (node (lf 2483134469) (lf 100066832859176) (lf 2483134469) (lf 2483134469)) (lf 1417379) (lf 1679555) (lf 16980599003)) (node (node (lf 918828892453707908) (lf 2031683) (lf 918828892453707908) (lf 918828892453707908)) (lf 7084346957107568115856) (lf 8265082710607389065360) (lf 3514795)) (node (lf 18790686742) (lf 12819341499) (lf 123710025162959) (lf 3293515)) (node (lf 1466531) (lf 106115557105825) (lf 1925347) (lf 85772107743256))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 14027432133) (lf 1153060609606779068)) (node (node (lf 7674566190327676371080) (lf 125358687682646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 169328347856932) (lf 1794139) (lf 3391773)) (node (lf 12550627475) (lf 139101174472885) (lf 1585320401457348688) (lf 3440993)) (node (lf 6641602578041397330052) (lf 11953832472922519257092) (lf 69826438291535) (lf 16644243480))) (node (node (node (lf 40133852274697) (lf 117659958689846) (lf 40133852274697) (lf 40133852274697)) (lf 11879702695) (lf 14027448519) (lf 1148555359906676926)) (node (node (lf 1286277) (lf 15772450916) (lf 1286277) (lf 1286277)) (lf 101717107859607) (lf 53332555702301) (lf 3375413)) (node (lf 14966841505) (lf 35738356211759) (lf 6913040483) (lf 3506547)) (node (lf 100617059360903) (lf 56630687883271) (lf 17248936145) (lf 16644276252)))) (node (node (node (node (lf 1335429) (lf 15302156388) (lf 1335429) (lf 1335429)) (lf 101716168319113) (lf 114912455614601) (lf 2097401)) (node (node (lf 7379382255801213173892) (lf 139650862661696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12953460911) (lf 15101206735) (lf 9482770506747171569856)) (node (lf 118207768879239) (lf 106115288604825) (lf 53332690034775) (lf 3473729)) (node (lf 123708011454621) (lf 140200551833775) (lf 130857387475110) (lf 92368640737296))) (node (node (node (lf 11074084997) (lf 109962437656616) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 1794255) (lf 16846119099)) (node (node (lf 11745239183) (lf 17046683715) (lf 11745239183) (lf 11745239183)) (lf 3557187603) (lf 1802436) (lf 3178765)) (node (lf 12416393367) (lf 16845889723) (lf 15101321423) (lf 3408215)) (node (lf 29139809902597) (lf 9445602264933595480224) (lf 68726792429613) (lf 98966247473176))) (node (node (node (lf 11208417415) (lf 123157382692916) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 15906480325) (lf 1720444884832075870)) (node (node (lf 7674638256168252833928) (lf 16644751446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12416622771) (lf 104576584825608357357961242) (lf 3178789)) (node (lf 1286173) (lf 103915996946589) (lf 193520556802128) (lf 3391845)) (node (lf 1368103) (lf 15369576645) (lf 16040911055) (lf 10940022812))) (node (node (node (lf 92918464454791) (lf 12214689846) (lf 92918464454791) (lf 92918464454791)) (lf 16040452263) (lf 14966972615) (lf 141304359002305)) (node (node (lf 1237015) (lf 15435915366) (lf 1237015) (lf 1237015)) (lf 828762948696850582) (lf 15101305051) (lf 3522869)) (node (lf 999903581619568790) (lf 69823216672815) (lf 13134568224772871192612) (lf 3187075)) (node (lf 6715398561535624495238) (lf 113812943986823) (lf 15906513073) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 1925283) (lf 1597575) (lf 1597575)) (lf 828755251310133384) (lf 936859236700815496) (lf 17181909176)) (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (lf 11879686313) (lf 14027432137) (lf 3252619)) (node (lf 118209782145171) (lf 7084382990303170461848) (lf 69825498701903) (lf 3227973)) (node (lf 123708011454609) (lf 1581121) (lf 6912811049) (lf 109960827043856))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 1679437) (lf 208915598884972)) (node (node (lf 13892968591) (lf 125357748158536) (lf 13892968591) (lf 13892968591)) (lf 12550840499) (lf 1540278906820018198) (lf 3277079)) (node (lf 101715631349897) (lf 106115557187765) (lf 17114587355) (lf 3490139)) (node (lf 88255274378863047984037892) (lf 565315) (lf 15906676909) (lf 13087473688))) (node (node (node (lf 1122313) (lf 15772057652) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 141304358985951)) (node (node (lf 1466515) (lf 126458870415456) (lf 1466515) (lf 1466515)) (lf 846777897163571364) (lf 16846151899) (lf 3162411)) (node (lf 156136825397260) (lf 7084401006900703232156) (lf 141302345474209) (lf 3178861)) (node (lf 56628540137479) (lf 13758931077) (lf 16040714415) (lf 105563585773596))) (node (node (node (lf 110512261111943) (lf 139650191573046) (lf 110512261111943) (lf 110512261111943)) (lf 8781505959783715618958) (lf 14966972559) (lf 17249067201)) (node (node (lf 47830433718279) (lf 139653412798566) (lf 47830433718279) (lf 47830433718279)) (lf 101717107974313) (lf 139103053766813) (lf 3506487)) (node (lf 10805813401) (lf 12953575611) (lf 1062975421309026468) (lf 3416479)) (node (lf 1384489) (lf 127008023109831) (lf 130857723101360) (lf 12885426211)))) (node (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (lf 483373) (lf 647245) (lf 8389615675)) (node (node (lf 112710479126669) (lf 15302418532) (lf 112710479126669) (lf 112710479126669)) (lf 106114751733905) (lf 15101206729) (lf 3350935)) (node (lf 118209782145159) (lf 9150449853405299277976) (lf 12913288357382577635406) (lf 3162443)) (node (lf 319523) (lf 175926223028272) (lf 876643) (lf 9664552976))) (node (node (node (lf 1105927) (lf 138549740404776) (lf 1105927) (lf 1105927)) (lf 3020201997) (lf 5436448781) (lf 141304224768221)) (node (node (lf 10035389090457605750792) (lf 16644636744) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 6863008549520194945170) (lf 14899929238) (lf 3490073)) (node (lf 10537361555) (lf 139100906021045) (lf 17114587343) (lf 3211615)) (node (lf 125906229469349) (lf 1614019) (lf 139104127590573) (lf 125354526933016))) (node (node (node (lf 13745036271621) (lf 105565330604086) (lf 13745036271621) (lf 13745036271621)) (lf 4228243495) (lf 7449747535) (lf 1153061709118554334)) (node (node (lf 1482899) (lf 138553498501216) (lf 1482899) (lf 1482899)) (lf 1396146124410372118) (lf 68725987057755) (lf 3309867)) (node (lf 8117414157133615939724) (lf 9298023808193998979228) (lf 9445746397716005126304) (lf 3342703)) (node (lf 127005338443943) (lf 47834058006599) (lf 9372022478413690945710) (lf 117658213859356))) (node (node (node (lf 92919001325701) (lf 117660629778496) (lf 92919001325701) (lf 92919001325701)) (lf 35737416605737) (lf 53331750412361) (lf 141304224751809)) (node (node (lf 10256777044238822162438) (lf 16913358972) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 136902151184567) (lf 139103322218701) (lf 3162431)) (node (lf 10805780625) (lf 140200686117047) (lf 61029808365607) (lf 3359103)) (node (lf 3288670245) (lf 8486430125394151096454) (lf 1007699) (lf 1597603))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033172003) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222823) (lf 5436416009) (lf 2056371)) (node (node (lf 110512261177481) (lf 15772155968) (lf 110512261177481) (lf 110512261177481)) (lf 97318524493969) (lf 12396576851988690042896) (lf 17249018049)) (node (node (lf 12282175639) (lf 139654889193596) (lf 12282175639) (lf 12282175639)) (lf 136902151184565) (lf 139103053652125) (lf 3375425)) (node (lf 15101075617) (lf 140200551866551) (lf 130857387704518) (lf 3539327))) (node (node (node (lf 9592613182895642705925) (lf 105564391079976) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 1532077) (lf 1794253) (lf 16980598971)) (node (node (lf 1216014783430647814) (lf 2031811) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1466419) (lf 6107619411) (lf 3547567)) (node (lf 153933305790472) (lf 16845873339) (lf 140202833862871) (lf 3342667)) (node (lf 1859747) (lf 7121298999747529801888) (lf 2056427) (lf 10200834072))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 14832771277) (lf 1139548160517701820)) (node (node (lf 7674638247921714299016) (lf 126458199326806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 169328347856932) (lf 6376104027) (lf 3440925)) (node (lf 14698111123) (lf 106115557073053) (lf 193520556818524) (lf 3490145)) (node (lf 8412490009117514285188) (lf 13758963909) (lf 69826438291503) (lf 138548666662936))) (node (node (node (lf 40134926082057) (lf 123157516910646) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 14966989007) (lf 141304359002361)) (node (node (lf 1482909) (lf 16644866148) (lf 1482909) (lf 1482909)) (lf 105015642742935) (lf 68725987057693) (lf 3391797)) (node (lf 10403111055) (lf 69823350956087) (lf 15504023779) (lf 3539315)) (node (lf 127005875364007) (lf 98531217785703672605851654) (lf 17248936113) (lf 139648446742556)))) (node (node (node (node (lf 1597573) (lf 15435874339) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 114912455598217) (lf 17181909176)) (node (node (lf 1155085) (lf 13422362691) (lf 1155085) (lf 1155085)) (lf 11879702673) (lf 123709085573265) (lf 3162371)) (node (lf 118209782161559) (lf 136902151184553) (lf 69825498701915) (lf 3506497)) (node (lf 106113677861009) (lf 17114325175) (lf 1071983720075411622) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 117659019165736) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 1925327) (lf 9372081034554964132026)) (node (node (lf 13892722831) (lf 17047249022) (lf 13892722831) (lf 13892722831)) (lf 3959873587) (lf 1761367) (lf 3293453)) (node (lf 101715094462601) (lf 12550824091) (lf 17114603743) (lf 3424599)) (node (lf 55528894308389) (lf 9445602264933327044768) (lf 13429720636300764741676) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 125356405981236) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 13758931085) (lf 1720444884832075838)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 103915996995749) (lf 14967087323) (lf 3227941)) (node (lf 156132597514252) (lf 139100905971885) (lf 123710025212065) (lf 3424613)) (node (lf 30239724216359) (lf 13490495621) (lf 16040911023) (lf 92369446043676))) (node (node (node (lf 110510650499207) (lf 15772074038) (lf 110510650499207) (lf 110510650499207)) (lf 12819226767) (lf 16040714439) (lf 17249067257)) (node (node (lf 30238247673875) (lf 15772467302) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552431766) (lf 139103322218715) (lf 3359031)) (node (lf 999903581619568782) (lf 11732417495893935570990) (lf 129757741859012) (lf 3219847)) (node (lf 8486322024707362447522) (lf 127008023060679) (lf 17248690353) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 2031651) (lf 1335443) (lf 1335443)) (lf 828759099802173576) (lf 110514207752328) (lf 2056315)) (node (node (lf 95117487743109) (lf 15033172035) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766673) (lf 114912724066449) (lf 3260675)) (node (lf 12282159239) (lf 9150449853405433594024) (lf 69825364451415) (lf 3227975)) (node (lf 8265006124671490523280) (lf 175926223028272) (lf 6778593321) (lf 117657408552976))) (node (node (node (lf 1351813) (lf 11275165736) (lf 1351813) (lf 1351813)) (lf 3288703013) (lf 5436448837) (lf 208915598884956)) (node (node (lf 927837190414786694) (lf 126457259802696) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550856883) (lf 1540282755446259734) (lf 3375385)) (node (lf 828750302635278472) (lf 106115557187741) (lf 140202699579599) (lf 3178845)) (node (lf 99517413531813) (lf 581699) (lf 16980484301) (lf 109961363914776))) (node (node (node (lf 13745036271623) (lf 16644472884) (lf 13745036271623) (lf 13745036271623)) (lf 3288719399) (lf 1695823) (lf 141304358985919)) (node (node (lf 12013756563) (lf 15033262176) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 14967070875) (lf 3195179)) (node (lf 10805813403) (lf 9298023808194401697948) (lf 1153045214564942032) (lf 3309933)) (node (lf 88859811084653856798556166) (lf 15369543813) (lf 140203773452495) (lf 10469531676))) (node (node (node (lf 84122371432581) (lf 12885450816) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 16040714383) (lf 141304358772929)) (node (node (lf 47832447000599) (lf 2031723) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297269) (lf 15101305037) (lf 3522871)) (node (lf 10805813393) (lf 140200686117051) (lf 129757741613220) (lf 3441021)) (node (lf 26940786663461) (lf 127008023044231) (lf 1153052362329948336) (lf 12886237248)))) (node (node (node (node (lf 872488965) (lf 17046683683) (lf 872488965) (lf 872488965)) (lf 876591) (lf 745549) (lf 8523833435)) (node (node (lf 112711552868493) (lf 15435874371) (lf 112711552868493) (lf 112711552868493)) (lf 12953460905) (lf 123709085524113) (lf 3416479)) (node (lf 1253401) (lf 4228341787) (lf 123710025195735) (lf 3195211)) (node (lf 417827) (lf 21475369008) (lf 1007723) (lf 16644177936))) (node (node (node (lf 1543577607) (lf 139649252048936) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 6241755205) (lf 141304224653533)) (node (node (lf 10035389090457605734408) (lf 138551887888456) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1482805) (lf 14430027926) (lf 3522841)) (node (lf 12550643867) (lf 139100906021021) (lf 9371954918371161194702) (lf 3318163)) (node (lf 125905424130181) (lf 1630403) (lf 130307497500845) (lf 126454038577176))) (node (node (node (lf 22541666164741) (lf 12214362166) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 7449731143) (lf 1153061709118554302)) (node (node (lf 1286297) (lf 139653010145376) (lf 1286297) (lf 1286297)) (lf 1396149973036613654) (lf 53332555816989) (lf 3326251)) (node (lf 10805764239) (lf 1564735) (lf 1153045214564843680) (lf 3482023)) (node (lf 100616656707719) (lf 56630687899719) (lf 17248936173) (lf 125354795368476))) (node (node (node (lf 110511187370117) (lf 123158187999296) (lf 110511187370117) (lf 110511187370117)) (lf 35737416605713) (lf 53331750412305) (lf 17249050849)) (node (node (lf 10268893331) (lf 17046683755) (lf 10268893331) (lf 10268893331)) (lf 101717107875993) (lf 123709890863261) (lf 3211583)) (node (lf 12953329817) (lf 12953575599) (lf 61029808136231) (lf 3383707)) (node (lf 2751766537) (lf 8486466157489704943750) (lf 1007667) (lf 13422362659))))) (node (node (node (node (node (lf 1106053) (lf 15033720928) (lf 1106053) (lf 1106053)) (lf 101716168335497) (lf 12101424440460528091144) (lf 1859763)) (node (node (lf 110512261243017) (lf 16644571200) (lf 110512261243017) (lf 110512261243017)) (lf 11879702697) (lf 14027448521) (lf 141303956119745)) (node (lf 14429659287) (lf 136901614280873) (lf 9298167940976811278492) (lf 3408193)) (node (lf 106113677893777) (lf 17114325179) (lf 130857387704486) (lf 83572547584016))) (node (node (node (lf 9463472261) (lf 11274838056) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 1925325) (lf 17114816731)) (node (node (lf 9731956871) (lf 16912449603) (lf 9731956871) (lf 9731956871)) (lf 3691421747) (lf 5839151123) (lf 3383707)) (node (lf 153933305790472) (lf 12819325107) (lf 15101321431) (lf 3178833)) (node (lf 1351717) (lf 9445602264933595545776) (lf 1941613) (lf 10939990040))) (node (node (node (lf 11208351879) (lf 109963242962996) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 15906513101) (lf 1153060608667254972)) (node (node (lf 7674638256168252850316) (lf 14362173526) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 20669964324) (lf 6376087579) (lf 3490077)) (node (lf 14698373275) (lf 139101174472877) (lf 1585320401457348688) (lf 3514795)) (node (lf 8412526037914533249156) (lf 125907840344261) (lf 13503516619794991923246) (lf 139648178307096))) (node (node (node (lf 79791760605864921497911300) (lf 125356540198966) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226791) (lf 16040730831) (lf 17249067261)) (node (node (lf 1482885) (lf 138553766936676) (lf 1482885) (lf 1482885)) (lf 855785096552530086) (lf 68725718491165) (lf 3424565)) (node (lf 855771900466610318) (lf 69823350956079) (lf 8634112179769926238370) (lf 3252619)) (node (lf 127005338427527) (lf 118211393167559) (lf 17248919761) (lf 11274616867)))) (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 828759099802173604) (lf 114362699792580) (lf 17181909176)) (node (node (lf 42333143965709) (lf 13423370312) (lf 42333143965709) (lf 42333143965709)) (lf 106114751766697) (lf 14027448465) (lf 3187075)) (node (lf 12282159251) (lf 136902151184537) (lf 53332690001999) (lf 3522881)) (node (lf 123705863905425) (lf 17114325167) (lf 6913040457) (lf 100065222246416))) (node (node (node (lf 1155205) (lf 123156577386536) (lf 1155205) (lf 1155205)) (lf 1925307) (lf 1794243) (lf 2072701)) (node (node (lf 11745222791) (lf 117661166649416) (lf 11745222791) (lf 11745222791)) (lf 3691405331) (lf 1540282755446358086) (lf 3326223)) (node (lf 12416458905) (lf 16845856923) (lf 140202699612375) (lf 3490135)) (node (lf 55528894341157) (lf 9445602263833815416992) (lf 16980484325) (lf 105563317338136))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 15906611405) (lf 1720444884831944766)) (node (node (lf 1237139) (lf 139652339056726) (lf 1237139) (lf 1237139)) (lf 12416622757) (lf 16846135515) (lf 3211559)) (node (lf 156136825397274) (lf 139100905971869) (lf 141302345490593) (lf 3359079)) (node (lf 30239321546759) (lf 125907571875973) (lf 17114718415) (lf 98966515908636))) (node (node (node (lf 92919001325703) (lf 16644489270) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 13893165199) (lf 141304358969537)) (node (node (lf 47830433718291) (lf 16644882534) (lf 47830433718291) (lf 47830433718291)) (lf 855784546461073558) (lf 16980353243) (lf 3408183)) (node (lf 999903581619536014) (lf 11732696719070832541742) (lf 129757741858980) (lf 3375485)) (node (lf 8486285992611741450374) (lf 118210990497927) (lf 140753462198480) (lf 12214255651)))) (node (node (node (node (lf 1597587) (lf 2031779) (lf 1597587) (lf 1597587)) (lf 828759099802157192) (lf 114362699792520) (lf 8523849851)) (node (node (lf 112709673787525) (lf 15033983072) (lf 112709673787525) (lf 112709673787525)) (lf 12953460909) (lf 15101206733) (lf 3293443)) (node (lf 14429642887) (lf 9150418326558640242840) (lf 69825364418639) (lf 3293511)) (node (lf 1335331) (lf 21475369022) (lf 893035) (lf 123154966773776))) (node (node (node (lf 1613957) (lf 15771959336) (lf 1613957) (lf 1613957)) (lf 3288702989) (lf 6241787981) (lf 1711436586065690716)) (node (node (lf 44533509398537) (lf 13422649416) (lf 44533509398537) (lf 44533509398537)) (lf 12282388627) (lf 12617996332616565440534) (lf 3408153)) (node (lf 1269787) (lf 139101174472891) (lf 14967038159) (lf 3277149)) (node (lf 95119098552453) (lf 680003) (lf 16980484269) (lf 117657945423896))) (node (node (node (lf 22541666164743) (lf 138550545711156) (lf 22541666164743) (lf 22541666164743)) (lf 4228259887) (lf 5436465223) (lf 141304358887615)) (node (node (lf 1253523) (lf 15772418144) (lf 1253523) (lf 1253523)) (lf 1396149973036711974) (lf 1126021967399051418) (lf 3244331)) (node (lf 121506840682651) (lf 9298023808194401632412) (lf 1013431976714698912) (lf 3211631)) (node (lf 100617059377319) (lf 8412634141899923931268) (lf 140203773452463) (lf 13087506460))) (node (node (node (lf 92918464454789) (lf 13087801408) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622121) (lf 8781650092566125265038) (lf 17249050873)) (node (node (lf 47832446984211) (lf 2031851) (lf 47832446984211) (lf 47832446984211)) (lf 106115288719529) (lf 16980386013) (lf 3359035)) (node (lf 12953329821) (lf 106115691372719) (lf 1892455) (lf 3506557)) (node (lf 3288670247) (lf 8486466157489772093634) (lf 140753461969072) (lf 1597475)))) (node (node (node (node (lf 2483101701) (lf 17046986878) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 8523833403)) (node (node (lf 112711552966797) (lf 15436636262) (lf 112711552966797) (lf 112711552966797)) (lf 11879653521) (lf 14027399313) (lf 3449251)) (node (lf 153933305790472) (lf 8254873627) (lf 140202833862875) (lf 3244363)) (node (lf 1351843) (lf 106115557171377) (lf 1941739) (lf 138548129792016))) (node (node (node (lf 4764803079) (lf 100067638165556) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 7315628109) (lf 1153060609606910172)) (node (node (lf 97317584773257) (lf 139651399532616) (lf 97317584773257) (lf 97317584773257)) (lf 169328347856932) (lf 122060220711062) (lf 3277083)) (node (lf 14698127515) (lf 106115557138605) (lf 1843297) (lf 3375457)) (node (lf 125906229502117) (lf 1859779) (lf 9298226494919463764140) (lf 10201423896))) (node (node (node (lf 40133852209157) (lf 13087719478) (lf 40133852209157) (lf 40133852209157)) (lf 4228243471) (lf 7449862223) (lf 1153061709118423230)) (node (node (lf 1253509) (lf 126459138850916) (lf 1253509) (lf 1253509)) (lf 101717107957927) (lf 68725718605853) (lf 3178801)) (node (lf 14966595735) (lf 35738356244535) (lf 1153045214430625952) (lf 3359091)) (node (lf 127005875314855) (lf 47833655336967) (lf 16040960209) (lf 126454307012636))) (node (node (node (lf 110512261111941) (lf 125357211287616) (lf 110512261111941) (lf 110512261111941)) (lf 35737416572945) (lf 53331750395977) (lf 17249050817)) (node (node (lf 100615582834835) (lf 17047576702) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297257) (lf 16980353229) (lf 3277119)) (node (lf 15100813465) (lf 140200686117039) (lf 13208364209366475784230) (lf 3408255)) (node (lf 3288670217) (lf 1646665) (lf 679987) (lf 13423108168))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ba483c3dd095d 0x1d0a484c3e10a1e 0x1514485c6b90ed2 0x243e15882e8921b) (w 0x8c2488c6170c9d 0x193a1bac37506fe 0x1dcc3a549138bf6 0x1a9c39484b48e97)) (q (w 0x245e09389158d6a 0x1ca248cc5350971 0x1df4376491b8efa 0xb6448fc6b5123b) (w 0x1dc2490c2a70246 0x24963a089238ee6 0x24a62a289278c62 0x12495c5a909c2))) (q (q (w 0xb5a496c05700ba 0x6cc10f836b039a 0x1a3c34986cb0dae 0x1b2e002868d0d22) (w 0x161a497c2710169 0xdc1eb49318c0e 0x188c31f84ab0b5e 0x12c448d86b49267)) (q (w 0x193c2fe82d8926b 0x1a8c3c086f3126f 0x24e6396872f0d3e 0x24ee29585210861) (w 0x6249ec5ff0961 0x12ac01b893f81b2 0x250e310863e9283 0x1dea4a2c1070975)))) (q (q (q (w 0x25263b789478efa 0x252e29183e7097d 0x5224a6c5ff0581 0x20924a7c2b7056a) (w 0x8c24a8c8870622 0x4d21b9c37306fa 0x2556185895382fa 0x1d044abc7730d85)) (q (w 0x23640c2888692b3 0x1b9c3b486c492b7 0x25763b987068d8b 0xc3c4a846c38d86) (w 0x2586186861292bf 0x20e24b1c76d0e39 0x25464a8895f0616 0x190a4afc49b0aa9))) (q (q (w 0x1df439f49658c42 0x15244b4c77b12cf 0x1a9c3af860092d7 0x25b61c782308ebf) (w 0x1b9a4b7c6650c15 0x14e425d49718ed2 0x20bc4aa887c92e7 0x197a4aac13502fe)) (q (w 0x1b8a4bac5390702 0xe341764977923a 0x25ee1c682e892f3 0x25f61e585af0ad9) (w 0x12bc4b3c9670e51 0x260635386e292ff 0x1c344c1c7470e89 0x261e4ae86e4930b))))) (q (q (q (q (w 0xc7e264831f0271 0x1326445897b10b5 0x1f0a4c4c3ed0979 0x25443d487af061a) (w 0x263629384ba9317 0x1e0a4c7c5fb0c95 0x1dcc3a049918d46 0x26561e284aa9327)) (q (w 0x25ea4cbc6210c81 0xfbc25f49998562 0x193a4cec5391337 0x1df4382499f86ca) (w 0x268e48e87049343 0x8c24d2c0e10f9d 0x1bb416b49a7851e 0x26ae24d855e9353))) (q (q (w 0x17f4154864b06dd 0x26be0708820935b 0x19024d8c5af0c8d 0x1a8c36349b38c0a) (w 0x1b6c39e8722936b 0x624dbc21f083e 0x36c00c49b981a6 0x26f61f780189377)) (q (w 0xeb24dfc35d05d1 0x1b724e0c17d0702 0x12ba36ec21f0d36 0x189411849c39226) (w 0x271e29c8944938b 0x10c24d2c0dd1349 0x105a4e4c4f10a02 0x8c24e5c4150886)))) (q (q (q (w 0x1dcc37249cd8482 0x205c4528018939f 0x14142da8646914b 0x27463a386e88a0b) (w 0x8c24e9c3ef0979 0x26843bd49d5870a 0x26f61de89bc9343 0x275e0cf81a10425)) (q (w 0x193a3a7c77d0e9d 0x16bc2f749d98c3a 0x2776068816693b7 0x87a4efc4fb0aa9) (w 0x14b42ae46db8db6 0x11b42ed49e182fe 0x16dc14985f893c7 0x279e48984b093cb))) (q (q (w 0x1fc24f4c4e502a5 0x27ae0d081a305d6 0x22ba4f6c29d0429 0xaea4f7c3f307d2) (w 0xc3418281eb0452 0x268c1cb49f18342 0x1a9c37682da93e7 0x211c15382c10dc6)) (q (w 0x2184067801901ce 0x68425d80eb05c6 0x1dd24fac6110396 0x27de160897192e2) (w 0x25024fcc4e50c6a 0x14e445f49c99392 0xa9c4fc861713f7 0x27fe4b8863493fb)))))) (q (q (q (q (q (w 0x6b430a8a01858e 0xbfc16f882b0c12 0x26ea4fec9fd10c2 0x27f442389bb81ce) (w 0x112445e856d1166 0x133421884ff089e 0x27243ec861109b2 0x27f2224c1a11172)) (q (w 0x19dc45e49fd89ca 0x10c41e888b313fa 0x34c423860909a6 0x12ac01b801901b6) (w 0x27d44e487d90892 0x22e41fc86110c16 0x160402781a1077a 0xd9433688ce8893))) (q (q (w 0x1a7438388b9872e 0x21ec15382c10dca 0x27d60ef830d10c6 0x27f630b84e50c69) (w 0x19b433b88cf119a 0xb1c373869f0eea 0x27d64fa882d035a 0x80412680350385)) (q (w 0x230c1e5856d0ae2 0x18440d0884913ea 0x35c00c49f58c16 0x28161de8a0381be) (w 0x8a426986530c59 0x25243194a078456 0x281c16586089293 0x282e48e876e9413)))) (q (q (q (w 0x12ec08880e70031 0xb541c983131412 0x18d450582d69413 0x1f1a505c61706ca) (w 0xbd43d64a0d8cda 0xc2441f4a0f8f56 0x280a507ca0f0602 0x16c43dd4a038342)) (q (w 0x9d423c81ad0be6 0x1b9c1ce8547058e 0x1a7434f87070e82 0x18d421887710eea) (w 0x139428484d30c2a 0xb7c3d184bb0c12 0x1f143d689c905c6 0x283c0d08a030f82))) (q (q (w 0x284638283969407 0x284e1b289f305ad 0x1eb43d582a7141a 0x72c3d481df060e) (w 0x1dc250ac6111316 0x285e1cb895d92ba 0x11ac50cc4d50a79 0x281250dc16f02ce)) (q (w 0x15c2502c04f0342 0x6b43dd8a1d8796 0x18ac3044a1f834e 0x18d435287789443) (w 0xb1c4ff87c49447 0x289625584d909fe 0xf14513c4930831 0x13944ff82be9453))))) (q (q (q (q (w 0x19bc30b87c69457 0x7cc50f83131456 0x28b63d582a705aa 0x28b43d482071451) (w 0x1ebc50987c6945b 0x1f14517c67b0cca 0x1eac0e582a7145a 0x28ac30b8a0c945b)) (q (w 0x28c633b87c5143e 0x26ea519c6630f8d 0x17f45124a358342 0x1ea450f83c51462) (w 0x182c51687ad05fe 0x12ba50fc7ab0c22 0x1ca43738a25929a 0x1dbc3ba86a70d3e))) (q (q (w 0x28b627285110c6a 0x188c31387c50f8e 0x284c5194a318c2a 0x1ebc19384ab099a) (w 0x644f882bb079a 0xa9416f87ad01a6 0x287c2188a310c12 0x27243d18a350f56)) (q (w 0xfb41f487b70c22 0x72c0d083d9077a 0x1f042c08583009e 0x12ac01b89b8864f) (w 0xb7c3d68a2f0a0e 0x68429f8609054a 0x13c1de814b0396 0x182a4dcc60b0c22)))) (q (q (q (w 0xb840b84a1f8cee 0x1b9c16082a70f5a 0x6434f80cf01a2 0x12ac31a80370eea) (w 0x287c3e2850709ca 0x11bc23589b90c2a 0xef425683f90856 0x184402781a10a7e)) (q (w 0x33c00c49b98296 0x134c25584bb006e 0x34c4f84a31899e 0x18244f8c2df0626) (w 0x285421881f31462 0xef44dc87b707e6 0x1f042c0804f0342 0x1eac3058611064e))) (q (q (w 0xa9c5178a069373 0x72c0d087ad03d6 0x1ebc33b8a029467 0x184451982d505f6) (w 0x280e0f984210c16 0x19be33782290c59 0xc4c0f582a7145e 0x280c25d82e30f5a)) (q (w 0x28540f989f10c12 0x26e4210842507f2 0x13c0e581a1077a 0xc9c3e085810b06) (w 0xc9e3d586110c16 0x684189866f03d5 0x262c5058a0c8cdf 0x1eb4153866f03e6))))))) (q (q (q (q (q (q (w 0x1eac3e287c10396 0x18b419781709373 0x26e417182e10cda 0x11bc23584d90a06) (w 0xef44e489410856 0x18443e0804f0342 0x26e619387a30c16 0x171c20f89630ead)) (q (w 0x1822505c3671407 0x28561c9831305be 0x13c0d083bd1391 0x28ce3428312945f) (w 0x28de0f9860b0c22 0x28dc17d8a150f5d 0x26e4308858103e6 0x1e0439789c29373))) (q (q (w 0x1bc4379869f0d46 0x1a8e1b2851105ae 0x77c3d682a7141a 0x1edc4dc898b0f52) (w 0xc9c3d18a2f07e6 0x1f040e583d90f56 0x182a193c60b0c22 0x1da439649b98cda)) (q (w 0x267c25787810e5b 0x144435185fd0bfe 0x1edc33b8a088d47 0x7ac4dc87c70d46) (w 0xc1c17a8a0f0f5e 0x182c19382bd060a 0x6841ec83bd0c22 0xc9e2c0804f0396)))) (q (q (q (w 0x196a38cc7690e31 0x1da437849c38c42 0x193c16b86f18f02 0x28363b386909413) (w 0x8c250ac0050dae 0x1c7a51bc33b069a 0xd9c2e34a0d941a 0x28e630b89110c96)) (q (w 0x150a51dc32f0c59 0x1dc431a4a3d924e 0x249431a4a3f8d3a 0xafa521c54b1483) (w 0x283420f4a45854e 0x291e28884ae941b 0x292609f84f309ad 0x8c216bc2a705ad))) (q (q (w 0x193a19ec33d06a2 0xca41c84a4b92d2 0x1a621c8c16f02d2 0xad430446998d36) (w 0x29363a085448d37 0x1bcc397c7470e5d 0x293e15a82308de7 0x1822528c36505ad)) (q (w 0x185c31a4a538c46 0x264e4c986e494ab 0x18d252bc9250a95 0x26141cb4a598ede) (w 0x151252ec54514b7 0x285c31a497f92fe 0x29864c3839694bf 0x16e42184a638582))))) (q (q (q (q (w 0xef42fb85f108c6 0x2906520854494cb 0x299e2fb82470bdd 0x16fa534c9670a89) (w 0x7aa535c5ef14ce 0x8c2536c263040a 0x25743194a6f8c52 0x284a539c39d14e3)) (q (w 0x1bcc16d4a75854e 0x3d415384b514ef 0x28ec3044a798a22 0x18e449186b69477) (w 0x1a9435e4a7b8252 0xdca53ec1290d7b 0x5dc1d783ad068a 0x2a06348800494ff))) (q (q (w 0x1a9c4d446938d26 0x2a0e35b81289353 0x17ba486c90d0251 0x111c2df4a8588f2) (w 0x5aa543c5f10bee 0x1840934a89827a 0x2a3636e875a9517 0x11e4547c5a70be5)) (q (w 0x2a4e23c85f29523 0x6840f28a4f05d1 0x2a5e15882d2952b 0x8c237ac6a50de9) (w 0x4f40ad4a9983b6 0x1a9635286ea9537 0x87a50aca15043d 0x1c7c20f46d78dae)))) (q (q (q (w 0x2a7e1998230953b 0xce61a583390461 0x23fa1a5c95d0c71 0x19dc4824aa18cda) (w 0x4fc26b4aa38cda 0x2a9e3138533154b 0x1ada554c0530251 0xaea555c6e50ee6)) (q (w 0x17f44cf40d581aa 0x5bc0ba878a955b 0x2ac617a8a96955f 0x4a4559c90b0a95) (w 0x2ade17a890e956b 0x193a55cc5bb0add 0x247c0934abb8bfa 0x1a3c3468004923f))) (q (q (w 0x6b42b888e68d1b 0x29dc259468f834e 0x12d253bc0f5054e 0x16945374abd81d6) (w 0x189c299866294df 0x1a742848a4c957f 0x2b063b486b8949b 0xad41984ac38e12)) (q (w 0x14445348a46958b 0x2b26310865c958f 0x192a536c1a114d9 0xbec4314acb8bfa) (w 0xd845464acd90f6 0x192c32782610b8e 0x2b3e02f8128951b 0x21ea568c2a705b5)))))) (q (q (q (q (q (w 0x2b4e42d884114f2 0x28d602783bd1469 0x184256ac2f50c21 0x1cfc2a24ad7860e) (w 0x12cc2ff82da95b3 0x2b761ea857095b7 0x12ca4ddc3bd1375 0x1ca456d4adf8bfe)) (q (w 0x2b0c0934adb8dda 0x1940934ae1873a 0x288e511870e95c7 0x2b9630b836514bd) (w 0x2a42573c38d0cc5 0xe742a4863304ea 0x2a46382873f0ede 0x1f4a574c9f305ad))) (q (q (w 0x1a14575c8851392 0x2bb602781a1077a 0x27e4577c6851111 0x19ba576c2a715da) (w 0xc344f886091462 0x2bb4436885b0cdf 0x2bb602781a1077a 0x151407585090975)) (q (w 0x2bce3a0812315e3 0x18d43b8869d0d6e 0x21b44e487d109ca 0xef45768a7510e2) (w 0x272602781cb0342 0x27c41868a131111 0x185430b860910e2 0xfcc30889c90bfa)))) (q (q (q (w 0xc9c2c0804f0396 0x21c24e4ca35143e 0x21ea4f8c8cd14f2 0x272453c8a750d0a) (w 0x29e61ec81cb064e 0x4f431680d50c11 0x10ac237846b02e2 0xd744fc87d1145e)) (q (w 0x12d448885ff01d6 0x1a9c394877b148e 0x14443428ad31522 0x185c53c886d10c6) (w 0xf6432489c913e2 0x16042c181cb0342 0x35651a8a1f064e 0x18d24e4c099018d))) (q (q (w 0x29e616089f18bfa 0x2b4e34e86e50ee2 0xd745314aed8e82 0x189c3048663054a) (w 0xd74383839695eb 0x185437286630d3a 0x1b9257bc9f90582 0x13941608af7149a)) (q (w 0x3543368872949b 0x2a865508a2e95ef 0x18cc57cc275151d 0x1a9c382876f073a) (w 0x29dc07a85fb15b6 0x118c1f9866d119e 0x160c0e583d91542 0x2a861938af701aa))))) (q (q (q (q (w 0x2a8406a866d0fc9 0x1d0457882da9543 0x1a9c34e88cf0dda 0x17ec37186e514ee) (w 0x139452689f90582 0x160c0e583d91542 0xc9c57b82a701aa 0x1aec4e882c08ddb)) (q (w 0x3543768aa293a3 0x1bb4336888a8ddb 0x152206ac68501aa 0x1ada376c4b512ce) (w 0x28b2526c14f12ae 0xbec3084a2d8c2e 0x31a550c0d514ef 0x259c5234af18532))) (q (q (w 0x55c4a04af78a92 0xb8c1708a1b02e2 0x28bc308846f08d6 0xf641de8a2d0fa6) (w 0x221402781a10a7e 0x2a8443d888b01aa 0x185451f41578cda 0x139409486090d6e)) (q (w 0x1844575806505be 0x55c1f683f310f2 0x6841de8aa1104a 0x77c1938581009e) (w 0x29dc444415781aa 0x55e06a8a1f02ae 0xb8416f8a3b02e1 0x144448b80eb0c22)))) (q (q (q (w 0x22f4032866d1546 0x10ac23783e908d6 0x23ec193858107b2 0x233406a81df1076) (w 0x25345234941943e 0x1a7439486e51477 0x2a8635a86b70d4e 0x1c1c575c1ff0739)) (q (w 0x6b416386e50d3a 0x127c20c83cb11ce 0x4a402980610f3e 0x25041fc8aa31542) (w 0x13c1ec83bd119a 0x77c41d832702ae 0x239a4a0ca1f01aa 0xb1c2ca868f07a2))) (q (q (w 0x1adc218869d0dca 0xb7c30481291462 0xfcc45e861100ca 0x23ec41d894107da) (w 0x160402781a1077a 0xc9c06a81df143e 0xf442ca87dc8d1f 0x136427284ab0f9a)) (q (w 0x28c451784311482 0x182428485a50c2a 0x184417182df0976 0xef41f683f30892) (w 0x77c2c0804f0342 0x14f247dc68f01aa 0x194e235865309a6 0x1dc4029869d1505)))))))) (q (q (q (q (q (q (q (w 0x136422286350832 0x250630a83c50956 0x116c34e87410a91 0xb1c546864b0dca) (w 0x1f7435381ad0ef6 0x144411983cb1522 0x133c3f282310956 0x250421886270c56)) (q (w 0x1f6c3e487e10f9a 0x6841de8a2f07f2 0x1a9e30a85a5009e 0xdc00c80d102e1) (w 0x250602781a1077a 0xb1c05b81f9155d 0x1b9c094839d0a96 0x1a7c35b87070e82))) (q (q (w 0x18d43b887750d3a 0x7e629f84d90a0e 0xb840fc89410955 0x194c30a861105c6) (w 0x11bc21584210a7e 0x55c34788fb0d4e 0x287c06a81df03ca 0x7e62bb8583064e)) (q (w 0x69c0d6857111d1 0x17f430b82bf107a 0x9d42f985a70c66 0x1b8c382876f073a) (w 0x5bc0ba87a08ca7 0xe5c1ce835d04fe 0x1da435c81288d3b 0x194353c7090d3f)))) (q (q (q (w 0x32401380188d73 0x1a740ba810f018e 0xe7413f87a104ea 0x1f942728a7a8d3b) (w 0x9d42f985a70d3a 0x22fc03286b9073a 0x22ba34ec1a1107a 0x1ae6516812900ca)) (q (w 0x5d409380eb02dd 0x22bc3ca87db00ca 0x1c443758a3a8dcf 0x1ae437346eb8ef2) (w 0x11bc23583d904fe 0x1adc19383e907e6 0x169c31987710ee6 0x160c23182750be6))) (q (q (w 0x1bac416868f0c2e 0x9d42f985a70c66 0x1ca41cb839d06ba 0x1a7430b86530efa) (w 0x11bc1f983e901aa 0x160c193846b08c6 0xf641de804f0b02 0x16ac54646b98d1e)) (q (w 0x1f9c41688310a22 0x230a373c5970c2e 0x291c45786eb8b2a 0x169c2b686e7129a) (w 0x1dcc37287710c66 0x1a7430b86b90e0e 0x194c3be87290ef6 0x13c1de83d90aee))))) (q (q (q (q (w 0x11ac22a85830b02 0xfa41f9846f08c6 0x19b434780d5064e 0x20b4288883c8ca7) (w 0x27bc28888be8d3b 0x19409446b987d2 0x19b434e86b90dcf 0xfcc35b87410a8a)) (q (w 0x16544744729864e 0x28c641e8941917e 0xafc0d3866d0ade 0x18e42fe86170b4e) (w 0x1dcc37287710c6a 0x1a3c1f485810e52 0x1ca615b86088dcb 0x1d9c07780f31501))) (q (q (w 0x107c288871f122e 0x202444c88e11186 0x1dc6032859511d2 0x1df43ab877b1471) (w 0x185c38e8a910eda 0x22fc35c8809883e 0x11542bb888d116e 0x1a7440446b987d2)) (q (w 0x1dc44138835107a 0x641ea801b0d72 0x136c0fc866d0e52 0x194c37284e509c2) (w 0x15dc0d080d50d1e 0x160402783bd07b2 0xc9c1f984550b06 0x136c2528ac68ca7)))) (q (q (q (w 0x144430b8a408d73 0x1400d893e8dcb 0x107c38f87670d22 0x1b9427284e10f9e) (w 0x245c07780f30d72 0x19433688590a22 0x210c42888471042 0x194c42488570fd6)) (q (w 0x13c1de83d90342 0x115451a8a1f064e 0x2102329c3e907e6 0x28d432981570d0a) (w 0x1a461c386628ca7 0x1a8c35cc66d10b1 0x212441f86851082 0x72c32981df01aa))) (q (q (w 0x182c1f98a3507b2 0x1a8e53e87488ca7 0x12ec03285091219 0xfe417f82e31042) (w 0x1ae238fc04f077a 0x1dc642b84e515ca 0x20fc3b8866f1081 0x28bc3e784e50e3e)) (q (w 0x112447d885710a6 0xef40d083f90c22 0x28d450f83270b02 0x112602786530c16) (w 0x1514337c5110d71 0x1f3c3be84e50e7e 0x214c07a8a2f15b6 0x35441f884910ae)))))) (q (q (q (q (q (w 0x287c19383d90396 0xfb4329860b146a 0x185c31b40d58892 0x19b42f988590b4e) (w 0x9d413f878d093e 0x1d1c3868777073a 0x139433785450e8a 0x20844208a2f0f9e)) (q (w 0x28d42c1884910a6 0xbfc1f686530c16 0x112430880d505f6 0x1ddc3748a788c6f) (w 0x22ac506892c8cdf 0x2bd434e88fd103a 0x143c20c83c50862 0x131c21d84790a12))) (q (q (w 0x152c2a2805301de 0x4a4091814f02a6 0x1d1c35d86c70e8a 0x13944fa8a2d0cde) (w 0x160c2c083bd07b2 0x35417f83ed146a 0x194c3058157064e 0x55e31b84490c22)) (q (w 0x16040ab81f90c11 0x184430580d505be 0x169430441578c6e 0x35416f858102ae) (w 0x1a3c42b40d58c22 0x287c51a860b01aa 0x26142a540d5940a 0x7e6180861082af)))) (q (q (q (w 0x1842193c3110c21 0x298415f4449861e 0x18de26c86308b03 0xcb6197832d0c11) (w 0x1cea329c47f0a85 0x146c347c41f12c6 0x1a4631486908a37 0xe7235cc2690169)) (q (w 0xc2430846c784fe 0x1cee19f8a9e8e3f 0xd561aa822506b5 0xb721adc9770581) (w 0x18323a2c39b1346 0x149c2ab477185ea 0x2026225856e8f1b 0x182c06a868311b9))) (q (q (w 0x24b603e841891f7 0x23ee305866d11f5 0xe0c087814302e1 0x17dc22385f0927f) (w 0x25de05580c892c7 0x264635d89911221 0x12f24d1c5650b11 0x44c45249f58226)) (q (w 0x28360758120940b 0xcd619a83450461 0x1322516c52d0cbd 0x71416944c981d6) (w 0xbaa0e2c2250566 0x26da517c04d009e 0x161a51ac5c30b8a 0xa2c1d64a398aca))))) (q (q (q (q (w 0x1246248855e9477 0x1dea3a6c7690e99 0x214c49d477b9302 0xa5c1b9493b908a) (w 0x15724c0c3a9075e 0x148c2ae4a618a4e 0xf642c64a798916 0xa409a4a7b8b82)) (q (w 0x2a06341861294fb 0xdc41bb82970461 0xb9a541c3a9075e 0x4f41984a9183ca) (w 0x2a8627b8646953f 0x99c172804b03d5 0x2b1e2d78640955f 0x16224e6c2651399))) (q (q (w 0x180c32e4adb808a 0x2bee24d85f695eb 0x12fa34cc6990009 0xc40654afd8a3a) (w 0x2c06055816e95ff 0x2752581c0a70191 0x2684328438b8716 0x2c161f8841693ab)) (q (w 0x32a387c7110e1d 0xdec4874b078942 0x2c260568476921f 0xeb2585ca6f0cb9) (w 0xb9a586c18506e6 0x1da43a84b0f8096 0xd1c19b82308ea3 0x88411483588ed3)))) (q (q (q (w 0x2c462b2858486b3 0x29ba589c6170c99 0x2c56330865f0ba2 0x25b62e4869112da) (w 0x2c5e19f8297075d 0x15ce31f86030ae5 0x29bc11883870cbd 0x24be23a892e9633)) (q (w 0x2aba023c0470d71 0x6840f646b98342 0xaee0d182ba83db 0x176a316c5a50c59) (w 0xef41fe45db8b42 0xfde1de83f687fb 0x159a1fdc3bd07f5 0xef41fc4567877e))) (q (q (w 0xf5e1dd83d687f3 0x7c20f5c1a103d5 0x6840f741f18342 0x16fe2cf85be83df) (w 0x71a0e1c19f0385 0x67c0e441c7833e 0x278e2d089e28393 0x2732487c2f1121d)) (q (w 0x165c2d649cd833e 0x7560cd81d48b5b 0xf0a1f2c3b507c9 0x16642e343b38766) (w 0x6ce0cc81b28787 0x18422e3c1171339 0x89c532499d85fe 0x132607a84c894cb))))))) (q (q (q (q (q (q (w 0x24ca0e2c22d0389 0x166451a4933885e 0x26b615389ac946b 0x12365c1990d95) (w 0x1a5400246978d2e 0x963508024800b 0x87a34ac6d3043d 0x1b6410f46a18daa)) (q (w 0x1b4e37b8320843f 0x107a190c6f90641 0x1c7420f46d58e36 0x1bde390841e8db3) (w 0x107a37cc723083d 0x1ccc265441f8e4a 0x1c6e3b086008997 0x180238ec7650c01))) (q (q (w 0x1df436946018ec6 0x1c6e3b9871a8da7 0x92358c75d0d61 0x1d1c35d40258eba) (w 0x132e3a384ca8d77 0xc82364c7110d91 0x1dac37d43218e22 0x1a563b586948df7)) (q (w 0x1a8236ac76b0da9 0x1db436c46a18eda 0x1b363b386cc8db3 0x1c52388c7670e25) (w 0x1d6400247138ece 0x87e3ac821e800b 0x1ab237bc7590ded 0x1cf436046ad8e7a)))) (q (q (q (w 0x1c5639e87168d83 0x1a5a38bc73d0e71 0x1cf437c46978e7a 0x1c0638187008df3) (w 0x62357c7030d5d 0xeec00c44298852 0x1c0e3fb80188777 0x62390c8a10031)) (q (w 0xef400c43b18762 0xefe1df8018877b 0x62211c4230031 0x20a400c442f885e) (w 0x1c9644d80188e47 0x62399c88f0031 0x22a400c473990ee 0x1d1e45680188e7b))) (q (q (w 0x623acc8930031 0x227c00c475d90be 0x1d8e3d980188ec3 0x623b2c8970031) (w 0x1f5c00c4767908a 0x5e00b84308033 0x10c23b5c7fb0861 0x4c218400d801a)) (q (w 0x10c6409876a8027 0x1c0a2b3c1a50acd 0x20443904197832e 0xec63fc83b08e07) (w 0x1c8a1dfc1a5077d 0x202c39247218fd2 0x1c963ff87328e47 0x1cf2399c7f50e71))))) (q (q (q (q (w 0x207c3a347399036 0x1d1e40187588e7b 0x1d823acc7f10eb9 0x1e9c3b1475d901e) (w 0x1d8e40387648ec3 0x623b2c7ed0ecd 0x2a5417640198f96 0x1dae21289328ecf)) (q (w 0x1db615582a91429 0x1dce24d83cb0831 0x3400980171149 0x3fc452477d91ee) (w 0x1bd416c47b38212 0xa4c1a947cb8f0a 0x191c31f85f90c4a 0x125c2f747d78b5e))) (q (q (w 0xe2c17447f78b62 0x35c06f87208ff3 0x129c1ef86928ff7 0x1552409c4b1096a) (w 0x211629488298916 0x217e2e481df0b0d 0xb4a43bc3770759 0x714159888f806a)) (q (w 0x190c12389c4838b 0x188432f48938c8e 0xa541448230912f 0x226e0768692852b) (w 0x2a7a44fc50d13b1 0x14c452448a18566 0x1435948a98c46 0xabc16c40fb81f6)))) (q (q (q (w 0xba2359c0ed055f 0xbc4456c11906f2 0x1512499c86f0562 0xe0443949c58a1a) (w 0x14bc3be49d986f2 0x2b2444b8471142b 0x2a562ff82d89493 0x2712557c6250c85)) (q (w 0x5d43e949c589ba 0x3b40914b1b8f22 0x36c07383b0963b 0x142407589368763) (w 0x190a49bc4b9097a 0x265c5248b1f889e 0xf9c48c4a498c42 0x113c277877c9643))) (q (q (w 0x2c8e31089970c86 0x1df2592c4ff1329 0x12ec593c5370a62 0x1cca594cb250232) (w 0x2cae0068013002e 0x1cf2596c1cf05b5 0x2cbe47f800d0026 0x2cc604980790195)) (q (w 0x226a581c06d1605 0x45c4cd489b81e2 0x2cce06d88a51337 0x23e259ac4ab079a) (w 0x2cde2cb859d0c66 0x274a59cc59d0c61 0x14dc25f49d3822e 0x2cf630d86349677)))))) (q (q (q (q (q (w 0x2cfe5988b031149 0x2d0608881171149 0x1932502c11b1409 0x12f25a1c25704b2) (w 0x1b543934b458232 0xfb425c4485890a 0x2d1e33389c28e4f 0x12ea44bc38d112d)) (q (w 0xcfc58a4b498232 0x19cc178837b074e 0x2ce62cb8b38867f 0x2a725a5c5c90bed) (w 0x16dc1b94b4d88f6 0x16742cc864a969f 0xd8430f864e96a3 0x2d562e4866096a7))) (q (q (w 0x144c2a4845b0c95 0x2d661b0839696af 0x1c8a5adc0390775 0x2d7600680170026) (w 0x198a5afc2390c71 0x17242c54b618b92 0x2d6e0cf8b5a96c7 0x2caa5b2c11905dd)) (q (w 0x187c3264b2b910a 0x2da62db899696cf 0x7141184b6b869a 0x172c1f9847696db) (w 0x2dbe29b80ad091e 0xef24b2c66712c9 0xa5c1d54b71802e 0x19cc1c08177162a)))) (q (q (q (w 0x1be43aa85ac96e7 0x2dde3ad83c296eb 0x3ac2a2890b024d 0x2de625c84bd0a12) (w 0x2d3c2fc4b7b83fe 0x17242c34b4f8756 0x2dfe2e88a3696fb 0x2e0613b827b0db5)) (q (w 0x2e0e2e681e50b0d 0x2c525c2c66716d5 0x19cc1bd833f052e 0x340098746867f) (w 0xe9a464c8c9002e 0x2d625c3c2f106f2 0x251c3274b898e1e 0x5d459f4b8b8e0a))) (q (q (w 0xdbe37f836e967f 0x17ca37fc3ed0981 0x198c297877d0932 0x115430485670b92) (w 0xd742d385a9136e 0xe5c31c86150c32 0xac445188f71482 0x1d24387890310de)) (q (w 0x9dc13f879d04ea 0x15143a08923167a 0x9ec40a88f511ca 0x2e3e2d4841e971b) (w 0x2e4627280e50fc5 0x1ae45c9c6030cc5 0x17245b186ff0b0a 0x46426046b987da))))) (q (q (q (q (w 0x2e561f685090dff 0x1c3c1ce8b911719 0x29545c885450e92 0x2e542a287411246) (w 0x1644477888710de 0x23942ca88bb1722 0x2e5629c86b8971b 0x165445d83ed16f5)) (q (w 0x2a125bdc59111de 0x18c42a585c10b4e 0x251c49189830c9a 0x185c38287070e1a) (w 0x2a145bd839a950b 0x2e54481868b06ca 0x23bc45d8b91171a 0x7cc29f85910b2a))) (q (q (w 0x221c472862f1196 0x2dee50284ba950b 0x2cce07385091665 0xfbc5c6c11b0979) (w 0x2e5406d88a4972b 0x272c3be4b9781ce 0x12e425e852f0082 0xe5a590c3ef1642)) (q (w 0x2dfc5244b998e1e 0x199c5b5838b1592 0x292648088f7102e 0x26da5bfcb8b072d) (w 0x28dc5b64b5396a6 0x17d4222863e96db 0x14d4132877d0b6a 0x17444e1865d0a5e)))) (q (q (q (w 0x18843338b6b16da 0x2db648088f7102e 0x2e2e5608709072d 0x23945cdc5951175) (w 0x292418c8b6c973b 0x27564ea839a8633 0x21ba524c6250c89 0x2db65ce88cb172e)) (q (w 0x2cd25cbc6971701 0x24da59ac4d9164e 0x1d2439f86f5128e 0x22941f78b350a8a) (w 0xd9406d80e7164a 0x24045ce8b6d1666 0x232c54283191206 0xc66443811d03e6))) (q (q (w 0x24de5a08b27097d 0x24744a38aad05b1 0x19cc1ba8b14950b 0xa2c1ba8b0a955b) (w 0x1df2585c673052e 0x247c16e4b3389fe 0x2cd62c888ee923f 0x232c0f989030d72)) (q (w 0x1a645c746b98a12 0x1af44918b1d0c62 0x1df258ec7490e82 0x2743208b6d8c46) (w 0x19fc1d583730b6e 0xa8447b88171202 0x1d342b54b8f8302 0xfb42c487750ac2))))))))) (q (q (q (q (q (q (q (q (w 0x10e447784350c62 0x152c2c881fd090a 0x2e3c30b8b91163a 0x2ac05681eb0e76) (w 0x60406580c9014e 0x1843ce82a1093e 0x7cc029805d00ae 0x23dc47a8815102e)) (q (w 0xb541ff88e51146 0xf9c243847683fb 0x8c43be85d30166 0x16d42db86250c46) (w 0x23dc40b86470c86 0xa840c083aa963b 0xd0c33f8b1c971f 0x2c7626c8b911202))) (q (q (w 0x164447783ed16f1 0x6045a74b1d963a 0x2d3e33f82a1093e 0x144c28681fd1639) (w 0x239428489330d72 0x7f65ce83191196 0x172458585c912c5 0x170432543198ce6)) (q (w 0x32c0ae80c48d73 0x164439388ee82bb 0x232c5ce88e51267 0x2de65c88544963b) (w 0x105a5c8c5cb0ef9 0x16444778b9f87da 0x14c030879d093e 0x2e864658b9d11ca)))) (q (q (q (w 0x2e8e24384930ef9 0x2c9448086a316f1 0x7f458e8ba1164e 0x29520fec8cb173a) (w 0x189432046a3942e 0x2c7650f88bc942f 0x13406d80e70e49 0x2de603284bb0972)) (q (w 0x2d641cd86b3172d 0x24443c2870f0dea 0x22dc4468b1d06ca 0x19402e80570ffa) (w 0x2de42848539117e 0x21e40fe8ad510c2 0x2b544304b1d80ca 0x2e5e2e6858a96f3))) (q (q (w 0x19025d0c6a70735 0x2e961188a370b6e 0x2b545d3c59510cd 0x24325bcc1fd16f2) (w 0x4c5ad4ba989b2 0x2eb62ca88be9757 0xd9416e81f70735 0x1ad448e8bad175f)) (q (w 0x3ac0938ac10e12 0x2ebc4744bb18976 0x1c2435a891d1762 0x12ec07581271582) (w 0x180c2c34baf9372 0x2ec633685c90cb6 0x196c5d9c6030b09 0x2ec42e480d5176b))))) (q (q (q (q (w 0xe3c58a4bb18cda 0x297e2728a5e976f 0x1be2538ca71072d 0x2a725dcc5130a1a) (w 0x7f25ddc5130a1a 0x165443c4baf975e 0x2c745d78bbd90fe 0x27bc2c54baf96f2)) (q (w 0x5c59749ef8b96 0x16544fd4b2f91fe 0x26e45d649fb86ca 0xd9429c88e8975b) (w 0x26e447449fb93f6 0x185c52f4bad975a 0x39445e87d9177f 0x7f42ca860b0cee))) (q (q (w 0x2f060fe89fb175a 0x19dc094899111cd 0x14245d68bc10c16 0x2c745de81fd13f6) (w 0x15124c8cbaf16f2 0x14dc59549fb930a 0x11b43314b1d8a62 0x2eb6240854a96f3)) (q (w 0x8c25d7c4e50a89 0xb4a5dec2970516 0xdd25e0c1a3033e 0xc143084b6b96d6) (w 0x4a448585489787 0x7f45e18990978b 0x39407380189323 0x28f630b8a3c8033)))) (q (q (q (w 0x2dc61f383ef16e1 0x2f1e30b836514bd 0x2f26382891d05b1 0x297c5e5c3970bfa) (w 0xf261e48418979b 0xe725e7c34b0739 0x14dc25c495d92ba 0x1d625e9c3e717a3)) (q (w 0x2f5607380db13a6 0x625ebc06d082d 0x2a14508401981b6 0x444399873d06ca) (w 0x12e425e850901d6 0x1cf45e3873897b3 0x6407380db0e66 0x294c218401993a6))) (q (q (w 0x36c1df83bd0346 0x274c5ec8019164a 0x2a1200cc0e717a6 0x9ac0f54a5386ca) (w 0x105a542c5890b0a 0x22025ecc06d093e 0x159a5edc87f0b22 0xb420745678b46)) (q (w 0x19b400c402d882e 0x7f44c882f517aa 0x7f430581fd0c22 0x15144b4864a8033) (w 0x7f45e1801892d3 0x264630b864a8033 0x1972535c5cf14d5 0x13fc4a14bd58ba2)))))) (q (q (q (q (q (w 0x2b5443149438b6a 0x3025eec01903fa 0x26e40fe4bdf814e 0x2f8e2c888c497c3) (w 0x185c52f80e50fb5 0x6443d8bdd06ca 0x644668be1119e 0x6450f81fc8033)) (q (w 0x2f76182860c8033 0x6434281fd0032 0x784108401983fa 0x226c0e982da83fb) (w 0x2f8636d86d70d2e 0x2f960648027018d 0x12e25f3c27d0739 0x23ec2c34be98a5e))) (q (q (w 0x2fb6324858517d7 0x18b25f7c46d07f5 0x184a32ac6550656 0x120c2a44bf18d0a) (w 0x32401380a297e7 0x9b405a4027818e 0x1dfa136c16b02d2 0x11ac1fe4bf58e36)) (q (w 0x2fe62d7863e97ef 0xcdc3b48bbd10ed 0x172458548779506 0x2636083898c9507) (w 0x151a56dc04315b5 0x139441d4925924a 0x2fee2fd84b09617 0x259e2a289670961)))) (q (q (q (w 0x28fe30b8a3f0efd 0x2b225fec4e51222 0x19fc43b466b8cd6 0x2ffe33d860e90ef) (w 0x12f2600c6770c1d 0x19b43094c03821a 0x12ec23583fa980b 0x40c09a4c07897a)) (q (w 0x302e034817b1813 0x303658b83750751 0x259a607c10b0269 0x2702608ca410bf6) (w 0x295c31c49c18ce6 0x304e04c80ca94af 0x30562d981bf0add 0x305e2c280d50b0d))) (q (q (w 0x15b260cc5650add 0x36c3904c1b8aca 0x2ada60fc0e7183b 0x12d2587c2b1161e) (w 0x292c2a24c2187ba 0x30962b28c169847 0x204c07780f30d31 0x103a613ca9d083e)) (q (w 0xf2c2554c2987da 0x30b625289669857 0xe72617c4db0a16 0x126c2ae4b5f96be) (w 0x30ce07a84b29863 0x12aa61ac5650c11 0xd9449c4c37806e 0x17046124c398a22))))) (q (q (q (q (w 0x30f62e886609877 0x19f461fc4a10ab5 0x310e3af8a109883 0x1612622c6ab0121) (w 0x31262ea8c4787d2 0x2962625c5c90cb5 0xee41db82a70ebe 0x173c29486608ebf)) (q (w 0x278633889e094b3 0x1052626c24d0385 0x14ec3304c4f87da 0x140c3224c518b9e) (w 0x31561a3864098a7 0x15d262bc5651439 0x1a941604c598796 0x291c288893898b7))) (q (q (w 0x31761db83b501ea 0x12f262fc30f0c25 0x53a630c4bb08d6 0x22aa362c2c10d8a) (w 0x2f241cb4c639372 0x319e149896298cb 0x197a634c27f0735 0x267a197c32f0652)) (q (w 0x185c5fa8c6b8c2e 0x31b6341860a97eb 0xee41db82a70c01 0x13425d46018c2e) (w 0xc144214c6f8972 0x31ce342860a98e3 0x12f263aca1f114d 0x45c2604c778096)))) (q (q (q (w 0x31ee2d7856e98f3 0x210a63ec5bd0385 0x19ec18288a70c02 0x31ac33b88a698ff) (w 0x1cbc3c18c7f10ea 0xed452385110c22 0x1a0c44a4c7f876e 0x26e430588ab18fe)) (q (w 0x16d41eb4c7f90ba 0x18c0934c818b5e 0x180463888749907 0x30cc62e872f06ca) (w 0x30ca300c3b7076a 0x31aa62ec3b7076a 0xa9c1604c718a22 0x321e1e2840e990b))) (q (q (w 0x266a644c3f10829 0x14b42ad4c8b8a4e 0x323e2928554991b 0x17ba50bc5af142d) (w 0x9942fa4c918b92 0x32562b285709927 0x12aa3afc6170ebd 0x6442ae4c978886)) (q (w 0x326e63688a29933 0x3276153836505b1 0x1d7c4554c9f81ea 0x328633c860a8ebf) (w 0x183a64bc445192d 0x246c257460f8612 0x32964b586509947 0x1d7a1d8c9d30761))))))) (q (q (q (q (q (q (w 0x316c38e475f8cda 0x19dc45588a70c2e 0x210c153860b1372 0x21741dc83b70762) (w 0xedc2888bf48763 0xa9c64d88950772 0xec44488c6310ba 0x317438f87b08e3b)) (q (w 0x144463587810e5a 0x1c7442189b91156 0xec44488c9b112a 0x184a38ecc7510ba) (w 0x326c44a885d0c02 0x21d434283b11122 0x31d44dc88ab0e3a 0xec462f87b08763))) (q (q (w 0xec638e88750d0a 0x1d7c27280dd0fa9 0x225442e871f1086 0x182c33b88a71936) (w 0x1c7604d80ca8c03 0xc4c308475f8932 0x224634286010fab 0x164c3268c3b1139)) (q (w 0xd941d8888d0f0a 0x229c30b868510ea 0x6433688ab0cee 0x22540f9860b1122) (w 0x18043d88c7f1936 0x22ac1b28b9910ba 0x182c342866d10ea 0xa9c62143b190ba)))) (q (q (q (w 0x22ac42183650c2e 0x19b41838875114e 0x182c30886850cee 0x209c42e83b9076e) (w 0x121c2fb43b18762 0x17e423385f08773 0xec61d888a28c03 0x121c42ec3cb081d)) (q (w 0x174c2f8487587ce 0x229e1fd84b89123 0x15b2455c10d0975 0x10625fac571189a) (w 0x19f44d84c3b8936 0x16bc333863e9887 0x7e41d84c4d8c42 0x13dc2554c5d9146))) (q (q (w 0x318e0ef82ea98bf 0xb02601c0451805 0x92c0e14c75854a 0x326e1c682ee98ff) (w 0x29aa4bec56512f9 0x29ae33884210916 0x2282653c93d05b5 0x29bc19c88a1870e)) (q (w 0x32a614c828d0462 0xff24d3c283134d 0x103c20c846d008a 0x10fc262841e9957) (w 0x32be01c81c2995b 0x15bc658c56d0492 0x16bc4d8863f0c06 0xbfc3094cb38cee))))) (q (q (q (q (w 0x2c262448b08996b 0x2926118833d1491 0x3400980170ec1 0xe2c56447c18f82) (w 0x3d449e82d8996f 0x8c265cc91b123a 0x190c31f82510646 0x34c16582ba9977)) (q (w 0xbe408282ec8597 0x1db41604cbd808e 0x32fe27a89948edb 0x1b3407c8b2d0365) (w 0x6ce36d86d70d2e 0x273c15f823d0c71 0x115c1f246cd9246 0x6640ce82be965b))) (q (q (w 0x330e2728a409983 0x2e82662cb8b0245 0x10625d0c06104fe 0x79451c4cc7893e) (w 0x332656a88149473 0x332e250818f0191 0x4a24c7c98f0961 0x16bc60c4ccd80c2)) (q (w 0x334633c8612999f 0x2b22669c0f505b5 0x284c40e4ac98b92 0x1fbc0ce819b1372) (w 0xc143f98cc919ab 0xd94378864c9993 0x3326664861099af 0x336630b85110c95)))) (q (q (q (w 0x152a66dc4e50a95 0x76c5cb4cdd8906 0x337e07584c0972f 0x338633985c9150d) (w 0x2c5c39d83751475 0x332440a4a3b981a 0x332623683f8981b 0xc3c40a4ce38b0e)) (q (w 0x303466087ea99cb 0x33a617d881499cf 0x339a5f8c30d17e1 0x173c1dc4ce7939e) (w 0xe740ff81288773 0x1f9c67386b70e0e 0x33a43f9881505fe 0x7fc66987ee83ff))) (q (q (w 0x339c377819d0336 0x20744dc881483ff 0x30343f587f314a2 0x66c67386ef0fde) (w 0x29460ff87a519ca 0x1e9452883011029 0x184440a41ff83fe 0x17245f641ff83fe)) (q (w 0x29462e887688f4b 0x157a142c28512ed 0x17ec5234cd388ca 0x2a7a672cb5708ae) (w 0x29ec4c74a9f856a 0x164c4064a7b896a 0x2e345ca83f50ffa 0x136461b80d9032e)))))) (q (q (q (q (q (w 0x1fbc3bc87c914aa 0x185c50986a51456 0x2064402881d1982 0x66c33b86830cda) (w 0x7fc4008199033a 0x65e3058c0d0fd6 0x65c3f3899d19a9 0x65c63987f2832f)) (q (w 0x6662db8646832f 0x66e2da84970bf1 0x20520cec5c11525 0x31743d84197832e) (w 0x1ec617a8b0e83ff 0x21123e4c6671591 0x165c65647e78ce2 0x1dae277876a8fd7))) (q (q (w 0x29aa3f7c00f180d 0x19cc51d442d885a 0x1ff63398b6a8fe7 0x1e7218cc4270631) (w 0x2292213c839010a 0x12f2400c83900e6 0x5c5d54805819e 0x20560d882c2901b)) (q (w 0x182240cc671187d 0x246c653481d8ace 0x3d40924845923a 0x29ae4718b5c9477) (w 0x2b262db834d0c8d 0x12ca587c0ef0961 0xfdc0284b5d87ba 0x198a1fbc2710ba6)))) (q (q (q (w 0x334c2ac45d78bae 0x125c27e855a96d7 0xde417b82ec89fb 0xa9c5e483949757) (w 0x11425f4bc986ca 0x14543254c0d8082 0x145c4db4c3f8c3a 0x225a62ec1970a2a)) (q (w 0x10dc2a246698cd2 0x65c54644378a92 0x28d60cb8a34951b 0x12346c1970d19) (w 0x65c34c4005832e 0x1a4e0cb86928d33 0x1b6a34bc1970d2d 0x65c36e46db832e))) (q (q (w 0x1b5e0cb86d68dbb 0x1a8234ac1970d29 0x65c10f46a1832e 0x204e0cb8812843f) (w 0x2d4a07dc19701f5 0x65c4db4b53832e 0x2e060cb8b80936f 0x2f8244dc1971135)) (q (w 0x65c6134be1832e 0x1db60cb876c984f 0x17e20cbc1970365 0x11ec4db41b388f2) (w 0x32b633b8cb4994f 0x752660c3cd0829 0x1cda368c6970da2 0x9f44db46f78dee))))) (q (q (q (q (w 0x24c41754737890a 0xfb4171858a99a7 0x6b44164cd59312 0x33543084ce79186) (w 0x2e665cc878499ab 0x33a612682410be5 0x19e033868d0d51 0x1d8a346c5110ca1)) (q (w 0x235c00b800d0026 0x33ae34c841e8d53 0x12ea676c5910f79 0x6b41614cef8226) (w 0x19ae528866a99e3 0x294610a802b041d 0x2a62679c6050c7d 0x8a41a94a998342))) (q (q (w 0xbcc54b4cf58442 0x7841fa858899ef 0x143c2858a9c99f3 0xba40eb8a4e99f7) (w 0x1042527c2ff05da 0x181c1984cfd8052 0x3d416c4cff8c06 0x1141fc4d01854e)) (q (w 0x161c02785849a07 0xf92682c5a30b42 0x31e21f2ca9d0e26 0x434175471387ea) (w 0x341e067813498f3 0x15b42b78bdd195d 0x168c2cf82270d0a 0x229a5eec8e311ee)))) (q (q (q (w 0x164441b4d0998de 0x2f7614e8bdd1a17 0x343630982fb14d9 0x3432687c1930abd) (w 0x341460b88d70d0e 0x23b42d185a10b0e 0x3d425a4bdd97ba 0xbbc1ec8abc9a0b)) (q (w 0x2f765ee88f6957b 0x343616d85ff1865 0x34462b78caf0ad9 0x344e2d1859f044e) (w 0x17ba38dc4a70e35 0x305c46b86830942 0x34562d1859f0b42 0x4d268bc4f90aad))) (q (q (w 0x345447b4d19821a 0x2f7411582270546 0xdc06883bc844f 0x144461c84b4806f) (w 0x235c60b88f68457 0x30ca5eec5a30b42 0x8145404a95952a 0x168c2d088f70b0e)) (q (w 0x30da102cbdd044e 0x244c483422789ee 0x56a5eec91b128e 0x261c1ca402f805e) (w 0x182406982ba9867 0x34562d1822f0b4a 0x345246bc68311ad 0x345647b899d15ae)))))))) (q (q (q (q (q (q (q (w 0x346e1b2899d10d9 0x814476859111c5 0xb243044205906e 0x15bc68986110593) (w 0x168c2cf85a5040a 0xbba102c8f71a2a 0x28b241bc35d01d6 0x4341764d15871a)) (q (w 0x7b40278b8c9a3b 0x13c63b41ed83de 0x347e02783fa98ef 0x15ba690c3010c19) (w 0x17c2691c5a30b3e 0x8162d0859f040a 0x8122cfc9f31a01 0x1f2c3284d258d0a))) (q (q (w 0x3d41b28c39127a 0x246c5ae4d278a22 0x24f42be8a089a53 0x349c2888c390456) (w 0x8122bec0f506ca 0xbfc6854a098cda 0x8be11782ca9a17 0x8ba165c4db1469)) (q (w 0x18442d286091a16 0x16842d18c1711da 0x18442d282c8845f 0x8bc4718d230b46) (w 0x346c15385808593 0x214c68982ff10da 0x238c69181a70592 0x18446928885045e)))) (q (q (q (w 0x81446b8a0911fe 0x8be0d382c6840b 0x141a164c5110a85 0xe722d0c4ab01ba) (w 0x1a9c1ce45a393f6 0x24e449e87ca8b4b 0xd9407a8c6b0f97 0x21b602483fa90a7)) (q (w 0x3412442c05f1135 0xaa415f48d78a22 0x144c2e1864a91c7 0x1e3627c878c91db) (w 0xf742528515095d 0x1d4e34a875291ff 0x2d9a49cc6971701 0x73c34949fb86c2))) (q (q (w 0x3cc34c4a098dae 0x186c3194b6781de 0x342e35086ce9a0b 0x752689c35d072d) (w 0xd8436d4d0b9a16 0x8d415f4d1b86ce 0x2eb62708bac9a47 0xafa692c0f90d25)) (q (w 0x1a941ca82d703ea 0x5a20fac70f0dea 0x81447b4d2b8092 0x19a62968668840b) (w 0x145c257845d1321 0x2066296881891ef 0x14b41c686710cc1 0x16ac3194d2d8b92))))) (q (q (q (q (w 0x34c60d682c69a5f 0x2dce5b983451629 0x103a699c1af058d 0x181c1774d358936) (w 0xbe41bd82e89a6f 0x34ee0f485889a73 0x107a69ec1a9058d 0xde41d44d3f8c3a)) (q (w 0xa9c0d486ca9a83 0x29c02846cb835a 0x350e2e48b1080a3 0x2926a2c5af0ae9) (w 0x19d464640a584be 0x16bc117857284bf 0xc60188c7e845f 0x2df233ac5c90cb9))) (q (q (w 0x180c2b64c7f8aca 0xabe07b82ae991b 0xdd26a3c5bb0385 0x8141184375840a) (w 0xdce10283728463 0x29fa3b3c2050ecd 0x8145434a7f840a 0xcf6102833c950f)) (q (w 0x1cea19cc2050671 0x81419a473b840a 0x26061028980866b 0x27324b6c20512d9) (w 0x8141c549cd840a 0x2c361028b0c8717 0x28da3b4c2050ed1 0x81458c4a37840a)))) (q (q (q (w 0x1fe610287f89633 0x224a006c2050019 0x81414a4893840a 0x4e1028012852b) (w 0x2d3a00bc205002d 0x8145d24b4f840a 0x2ab61028aac974b 0x1fca5dec2051779)) (q (w 0x8143fe47f3840a 0x2a0e1028a828ffb 0x2dc243bc20510ed 0x81465d4b71840a) (w 0x32de1028cb69977 0x32a24d3c205134d 0x8145244ca9840a 0x2036102880c9493))) (q (q (w 0x293a670c20519c1 0x81454c4a4f840a 0x816102866a9533 0xbb2335c00d0ec9) (w 0xd8c36d4d49822a 0x3400b87589a97 0x353e00b87389a9b 0x3400b80130eb9)) (q (w 0x6040bb87889aa3 0x17042fb47899636 0x5c009866a9637 0x6e42d9856e8cd7) (w 0x3400b87209aa7 0x355e1c78c3c9aab 0xe3c1184d59946e 0xfe01f84b29ab7)))))) (q (q (q (q (q (w 0x353a6aec5fd057d 0x18d26a7c00d0026 0xf7c2594d5d9aba 0x175e1c785d69abf) (w 0x35663338d5912c9 0x8c26b0c055024d 0x33da6b1c2870526 0xe0c1184cf78376)) (q (w 0x6bc15f4d658712 0x13244ec82e8835f 0xa4c2f844c981d6 0x4c6aa49d98b92) (w 0x35360098d4c9aab 0x7526b3c3710461 0x181c17341d584b6 0xa746558afa9ad3))) (q (q (w 0x359e1bb8d6695f7 0x156a6b5c23d057d 0x35be33e8d6d8916 0x35c66b28a890461) (w 0x32325a1cb430729 0xeaa646cbf90b5e 0x43c4524d73977a 0x338c2c44d75822a)) (q (w 0x35de11989b699c7 0x229255cc1b91571 0x161a6bcc0fd0206 0x29bc4504d7b8b9a) (w 0x3d409148a18462 0x35fe295877c9afb 0x17d26b7c52b1add 0x14cc3be4d818ba6)))) (q (q (q (w 0x361602188a49b07 0x12da6c3c67d17f1 0x3f43ac44b79236 0x362e1f086ec9b13) (w 0x34aa6c6c5ab18b9 0x9743264d2b809a 0x36462c588ee9b1f 0x15d258ccbb71631)) (q (w 0x360a5dbc5b1078e 0x2a646bd4d838a76 0xd9c5a14a998462 0x106423183fc9687) (w 0x17042c54d93882a 0x6f41e785749b2b 0x293e6b28a4e9b2f 0x1cf26c4c1031b11))) (q (q (w 0xe726ccc10301fa 0x48a6cdc54b130a 0x28bc1de4d9d9556 0x1d4e3a985ac945f) (w 0x1df2544c3871511 0xe241774d9f8916 0x368e24b855e9b43 0xe5a6d2c4930bf1)) (q (w 0x6841074da78d4e 0xf846754da9833e 0xf646ca43e387c6 0x365605680c899d7) (w 0x1adc395803f0249 0x119c3be403f81e6 0x16361fc858c9b57 0x31ea6a5c35f1a95))))) (q (q (q (q (w 0x8c26d6cd870c06 0xbbc30382b51af6 0x125c4064daf9aca 0x1f5c64686230916) (w 0x240a3ebcd871b5a 0x36c62848511112e 0x305a6d9c19f18f5 0x6ac36546b98d72)) (q (w 0x224e13288928d97 0xe426dac04907f1 0x11d62ec847108ea 0x2c6a2ecccc91509) (w 0x162a58dc2a1093e 0x1b2c1614cc98b96 0x36e62db83749b6f 0x17da6ddcaab0249))) (q (q (w 0x1df45d18bbd0b96 0x36f640b86230c4a 0x31526dfc0af0461 0x15bc1e38caf1b7a) (w 0x31562b285af0ada 0x32be2b68d470ae1 0x17243e48db90be1 0x16544724d479506)) (q (w 0xf3c0e085709b73 0x370602585889b7b 0x275e3ff808713ad 0x1c926b9c3731ae5) (w 0x370e00b800d0026 0x2ef26e2caab058d 0xfa46644a17942e 0x27662db89d89993)))) (q (q (q (w 0x2cba6e3c5c112d1 0x8c26e4c5c90b96 0x2e0c3238dcb8b6e 0x373632186030c4a) (w 0x17c26e7c3870461 0x25da6e8c5b70486 0x4541fc4977851a 0x7946b7858b1b5e)) (q (w 0x311a6b7c33d02f2 0x174465b4c478b96 0x2aea65bc33d06a2 0x360c44b4dd39342) (w 0x3444120856e9bab 0x33ae0e58cea9baf 0x35ba6adc3871ab5 0xd4619e83510b9a))) (q (q (w 0x245a6b7c59111e5 0x35940b74dd987b2 0x180c30a86b89bb7 0x37766b287668d73) (w 0xc046efc1050269 0x378e37c8d1a9bc3 0x379631f86031a21 0x2f1202bc057024d)) (q (w 0xaa44db4de780ca 0x36860f28da09bd3 0xafa2d2c0650b49 0x374c5314deb8352) (w 0x2bc138858c9ba7 0x4146c440b38166 0x66e33e819a84e3 0x1e322c6c1831031))))))) (q (q (q (q (q (q (w 0x6946d9478d82f2 0xce619c88a09033 0xf92450c667196d 0x175423a43e5876a) (w 0xf8e1da83e288eb 0xfda059c2690165 0xe045b943f78b9a 0x132616a84c896e7)) (q (w 0xfda546cb511519 0x19cc5b9426b84d6 0x132632484c887ef 0x372a51dc0651475) (w 0x2dce32186470c4a 0x18c0944cb7867a 0x36ce30282ee9b13 0x32da6bfc5211afd))) (q (q (w 0x1c420b4dcb9aae 0x1b9e37388389bdb 0x2c066b28b011ae1 0x265a6acc52d1ab1) (w 0x17545844997963e 0xec4524b098a76 0x37be09f816a963f 0xe5a43bc2f910ed)) (q (w 0x99c63f4dd39ba6 0x17545f642678f92 0x12342ad4df18aca 0x5e46bf855a891b) (w 0x16dc6e886409be7 0x199c3e485c90716 0x181c1744dd18c42 0x15946588c189beb)))) (q (q (q (w 0x1f244ec838a9963 0x69442f49d98cce 0x115c1f2485f93b2 0xbbc1ae865087cb) (w 0x16242c586070b82 0x291c25883d901d6 0x2766288891b128e 0x8c26fbc1150e79)) (q (w 0x207a557ca37155e 0x2df60d081a516fa 0x4c00b800d077d 0x37ee30186429bf3) (w 0x240c6fecaa30c15 0x380650f88d89bff 0x260c38a8b2d0a91 0xb1c11986e91a36))) (q (q (w 0x23940d68ddd1ba6 0x23d418d88551072 0x20e238ac3930aee 0x4a450f8aeb95d6) (w 0x2cb6398870f0d7a 0x3ac0798a1f0e29 0x144459684b1148e 0x10dc24285488e2b)) (q (w 0x1aec4c18b57199a 0xb0c37186e9128e 0x20e447281ad165b 0x129450f88f510aa) (w 0x1c542ff85fb076e 0x20dc09147158a22 0xffc38a4837872e 0x1c563178dd11bfe))))) (q (q (q (q (w 0x1aec3838aeb0251 0x6b416386e9139e 0x328442a883911ca 0x205a38ac7151c02) (w 0x287c3e14aeb943e 0x1c5657587151bff 0x79416389d90dc5 0xf92700c503196e)) (q (w 0x291c21b8549138a 0x273c48d8983007e 0x1f6416386e30dd2 0x22dc28885771c02) (w 0x17ec2528b2c807f 0x22dc0d6803f0bfe 0x211c446882b1166 0x1654426403f8a22))) (q (q (w 0x101457b43e59042 0x1522201c5110806 0x246c3a48a470802 0x100c09486b50d7a) (w 0x1a944a644018a22 0x192c5ab8a0a8807 0x1e1421b8b511226 0x129420184058e92)) (q (w 0xf9420085fb076e 0x10121f2c5110aee 0xfa200c3b70bf6 0xfe6e88a3107ca) (w 0x19dc1f2cb9d1071 0x182c45d403f807e 0x10162ca88d08807 0x6b4505c9cf058d)))) (q (q (q (w 0x20e447286b71463 0x2152373c60b0dce 0x100c3738af78c16 0x19dc33e88d88807) (w 0xfe38a803f0806 0x1fa440585950ffd 0x1ed201fc715007e 0xfc3d487bb0b2a)) (q (w 0xc4c600403f8e2a 0xfe1c9803f10de 0xb0a201c9350245 0x1b9e15580ef1b3a) (w 0x100a38acb571519 0x48a201c4a701de 0x6c43b64915922a 0xe5a3b6cd33058e))) (q (q (w 0xd465749359a36 0x378a596c3cb143a 0x194421b8b9d88f6 0x251c2888c3f1bce) (w 0x4a435e87490d6a 0x6746f3465180ca 0x375c48185110ca2 0x23d42b285af1ba2)) (q (w 0x273c69e88171146 0x22ec03281290d6e 0x310a0cec86f12fa 0x13dc328c5af1962) (w 0xfc50f819d11b2 0xfc50f8838807f 0xfc50f8854807f 0x2b2c161403f9bfe)))))) (q (q (q (q (q (w 0x1d2439f86a5128e 0x25f63118728833b 0xfc408a806d00a1 0x165443f4acb83d2) (w 0x67458d879c9887 0x6b45e2854900c2 0x2c6e2e685f6833b 0x1e745a782a10ed2)) (q (w 0x67423c8dc5199a 0x205c45d8d471206 0x6762ca81ad1b62 0x17c43b583d11721) (w 0x31542d7856d1bae 0x6744724b918aca 0x20e43e188551722 0x2e4601a8adc833b))) (q (q (w 0xfc443867f0339 0x2c6a0ceca1f10de 0x26ac6e687690746 0x2e6c34084f70936) (w 0x20e440b865111ca 0x67444388d909ee 0xfe01f8a1f10de 0x198a0cec0ab0ed1)) (q (w 0xe5c44543a38baa 0xbaa328c35d071a 0x152258dc1a30342 0xedc5234c5599ca) (w 0x2c6c6ee4caf876a 0x3396056816e9963 0x253c0b34d478a56 0x5bc23280c8929f)))) (q (q (q (w 0x224c1d74dd1815a 0x32d46d843af8752 0x240c32883a29127 0x205c2db8d648747) (w 0x3ac6d98c6305fe 0x29ea328c60503be 0x48c35a891b128e 0x18843288cb51206)) (q (w 0x37ec32386431126 0x31d4177465183be 0x240c2888dd294f7 0x3ac53d835d071a) (w 0x100253dc88703be 0x14442588401894a 0xdba631c8871206 0x217c631421f843e))) (q (q (w 0x48c35a86bd1236 0xfc2bb8cad14f6 0x29ee2778b3286df 0xa12132c2650461) (w 0x944118835302ea 0x1e7417782b519e6 0xe741cb80b706ba 0x3ac26c84790ca2)) (q (w 0x48c2a2854900a6 0x32d440b88870252 0xe8a142c1df1126 0x29ec2a285090a22) (w 0x27621a9c4d90c76 0x77c2bb89030802 0x8421d1c85f110e 0x91e0ef824d048e))))) (q (q (q (q (w 0x191412182490421 0x175c15a8231048e 0x144448186211936 0x3ac1a983a30a12) (w 0x205c094812300a6 0x260c3838285133a 0x1ba44e786a50d76 0xfc0ef836f0dc6)) (q (w 0x91c4ce88d8848f 0x267442a4247807e 0x21ba123c03f048e 0x32d2123c247143e) (w 0x2c943be42858cf2 0x122c5b643538c46 0xa4c4f2863f0336 0x77c6e68daf04a2))) (q (q (w 0x13dc1b7c285102e 0x57c4af43a381d6 0x25346af44019356 0x23944e7891b0eda) (w 0x1f5c35b86b506ce 0x22ec1a88123198a 0x12b46e6836f0802 0x13dc40b88a311ea)) (q (w 0x240c1d18855110e 0x1a9a142c2850cd2 0x19f4142435180a6 0xa14650886e850b) (w 0x32d2123c03f048e 0x269c52842858cf6 0x2eac1738d75056a 0x205c0ef82f706f2)))) (q (q (q (w 0xc345ff4285850a 0xfc123828510de 0xa1663a8836848f 0xdbe2b281bd15b9) (w 0x17042c589311579 0x17ec489864b06ba 0x251c48d851113b2 0xf5e22183d68747)) (q (w 0xb02200c3c51a99 0x26743e1463b8552 0xfe01f82470f5a 0x2114123cceb131d) (w 0x3643b2465191ae 0x19ee06c88a48cf3 0x1a9e16382350739 0x1f5e35b89cf1909))) (q (q (w 0x217e01f88379afa 0x3d448d89470ca1 0x25bc42c46518a22 0x212c09186b50ca2) (w 0x3d442f88551942 0xcdc5de403f807e 0x12c42538db690bf 0xb541d8851106d2)) (q (w 0x73e15382db039e 0x182c01fc03f0f85 0x1eea01fc03f0cee 0x60c62048938b2a) (w 0x4c00b83ba91af 0x244e1ea83d10862 0x12ba4b7c1e905d9 0x245a1dbc3b5076e)))))))))) (q (q (q (q (q (q (w 0x15a1efc05907be 0x3cc1ef405781e6 0x140c3118aa487bf 0x269e6cf8df2895f) (w 0x65e0d681a9032d 0x279a4ecc51115b1 0xd9464e8c390de2 0xd845c046f18a22)) (q (w 0x65a4f2c39d072e 0x65e16a83b1054e 0x12c2282c8a10a09 0x2a9628a8a51894a) (w 0x69c0d68c570f75 0x15244e28b4c957b 0x29c0614ad9886e 0x2d3623385849667))) (q (q (w 0x2db622184670025 0x5c21883bb18bd 0x1dac24b8013001a 0x13dc4d5855f16d6) (w 0x2ffe0bf8bab8cfa 0x1b745bb4c41807e 0x1d9e6b3876696ef 0x35ca43bc17d10ed)) (q (w 0x190c32386250b6e 0x287c62088d898c7 0x31d615b82ee9883 0x33c2619cc3319e1) (w 0x79c2c54cad854e 0x1f1c187888a83cf 0xc3c184884099e7 0x35ce27784aa9abf)))) (q (q (q (w 0x12d23ebc7d70245 0x36c648d88450af2 0xb024e8c9d10245 0x1ad44e7891b127a) (w 0x164c45d4db38d6e 0x37362c888e49b6f 0x318a6d9cdb30245 0x5ba631c50302ee)) (q (w 0x2ac6e881671432 0x374607a8a8a9433 0x37763ce80631175 0x8161a383750409) (w 0x378e2db82430be9 0x291a6fdc6e319e1 0x73c65c4dff8bfe 0x1ad44e7891d1236))) (q (q (w 0x371409441cf8d6e 0x323431189129b8b 0x73c51d4c8d97f2 0x203a0e7c0f50a22) (w 0x3602700c1a50f4a 0xcde19b8769177a 0x355a6c0c51f1895 0x1da45b94e038a76)) (q (w 0x38161c08c5096e7 0x2ae46b188910461 0x22462d786030c4a 0x323255cc5df0ab5) (w 0x33c07448919122 0xd6e1ad8d00991b 0x2a52680c1ad1b89 0x162c48e891b07b2))))) (q (q (q (q (w 0x247c09381cb0d6a 0x2b245574a9581ea 0x31447018dce955f 0x318e1a48c629b9f) (w 0x380e23f84e30a95 0x9a1cdc2770735 0x3943d14e07815a 0xe6e1b3839a9c13)) (q (w 0x26c41a383431bc9 0x93c0134de58b5e 0xd745254027818e 0xb442b9424f8a8a) (w 0x5c1df856c8ae7 0x16bc4898013001a 0xa3614682309497 0x1fb2705c0830831))) (q (q (w 0x2c0c3904bc19782 0x13a2581c1751662 0x2b6c06546f78dee 0x383e02e8b669c1b) (w 0x3152708c05d0251 0x23f262ac9471236 0x1cb45234e1396a2 0x15245ab84570f02)) (q (w 0x9ec1ce4a478a22 0x192c13083c296af 0x12542448d549c2b 0x125607b8d248913) (w 0x372a692c58f11d5 0x29c39e4dcb8cce 0x37de0878df69c2f 0x110e22384430ad9)))) (q (q (q (w 0x2872223cd230739 0x103a691c19f034a 0xbba70cc419008a 0x6144d54e1b822a) (w 0x121c249800c9357 0x2c3e2538b0e9c3b 0x206427b88911b0d 0x82c20c48198cfa)) (q (w 0xdc61b88ac49123 0x386a562cacf0d2d 0x19fc4434acf83d2 0x164443f4e1b8cee) (w 0x23cc2c888e89c3f 0x388e2c988609c43 0x1b7a712c0f50de1 0x237a36fc2810d2a))) (q (q (w 0x38a62c98e278b2a 0x8aa715c58f11c9 0x30e45fd422b81ea 0x15f628880f50afa) (w 0xf925fdc361136d 0x261c67843e5943e 0x16544174987873a 0x208a716c8d11162)) (q (w 0x193a717c83d06ca 0x1b42718c61f06d2 0xabc16c80f9102a 0xa9c37a86a505ae) (w 0x16145328230855f 0x180c31386291706 0x19cc2e48a830cba 0x149425d46d186f6)))))) (q (q (q (w 0x23d44dc88fc9c67 0x38de68f82ec9c6b 0x2e3a71cc9a10c99 0x6761bc816f033a) (w 0x23d271dc5cb1621 0x46c3814e3d98da 0x2b5447a4e3f8226 0x390e2848b489c83)) (q (w 0x267465984d912d1 0x2d424b4c5990b3a 0x165c4b488f91292 0xfd469249498b3a) (w 0x30dc25580d90776 0x24a427284d90fc2 0x1f862ce88110b2e 0x23843f08a1f11f1))) (q (w 0x2d1445b8e431292 0x1e466347e191ea 0x23e4539827f0f36 0x23841e7860b0cee) (w 0xbec41a88830b22 0x16742cb861105fe 0x3cdc3ed11d6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,8412530502476195242009),(18,15680038727219794739205),(19,515044718533180521813973803150),(22,114362699792517),(23,8117414157133615939717),(24,98967322140813),(27,896324638614970502),(31,1139537711398584407),(35,113260906021007),(40,7305658333200229924999),(43,1261055727171215367),(51,178283314408939000453610389508),(82,1216014784571498502),(89,8523413693230765957263),(106,1121523314164293729),(125,25994340335139282386731012),(171,176478126571600),(174,7674638251220450508936),(203,421967749017621098016838501415330152333316),(204,1153060607593250989),(205,139103322087600),(206,5192923323297210287021769358491793),(215,1387164214124494893),(217,140753327489105),(225,810742502202318980),(226,8412562077158187901096),(227,1026919682362613892),(228,1026919682631049348),(231,2576128492271751832376175401181209),(234,10847144917140509089798),(243,1071983718196174983),(245,819750800968704134),(246,1035946123473518759),(247,1035923583082487942),(248,1035927981531652230),(250,130868618329266607427567657),(252,16711606425),(254,8523188488507969568903),(255,548888),(258,1148557006153949346),(271,38085074311363111413989420),(275,16980385925),(277,38386973832966430800666649),(279,93096733982828800314474549),(280,102266259734690),(291,7748727289401961281181636551303190),(295,7047228260386444394588),(303,9408852908468268966048),(306,860289795288826018),(307,1148557008704413871),(309,72241213829253783685759111),(310,67102983767830900373586054),(312,84122774044726),(322,792374722761754633654877200409),(326,837766849014022289),(330,869296994543485073),(343,71946534327728328598774704618162470952),(349,837769598330101906),(356,12987079838376689066064),(357,21104030009139818081447655068085469228),(363,1396149973036736550),(396,1148544912331382946),(399,155039394127890),(400,15975429841075831193626),(403,16711491737),(406,15168135323),(407,1153061707239088283),(410,869298643609600157),(411,633901773380005391369460228258),(412,9408654724793481052317),(414,1139514621251829917),(415,9408839382824302059682),(421,176480005750876),(424,21543067673),(425,1139548711078707401),(426,1135012671898681500),(428,1135011022027219100),(429,3210012722242485895193),(439,127008962322565),(440,9224241334949502181530),(441,106115691282594),(442,1148524020670759074),(453,1148522920622260386),(456,628940642424331266672850813070),(461,1441221704109383721),(465,124830114095222515898785879),(471,633901772789642016570379354272),(472,1491011),(473,1459208065542299652),(475,188022797295683),(476,1153061706232570032),(477,887298196832829572),(478,896305396087570564),(479,124804368744580),(481,1648378493358686254),(484,936861435924906117),(491,1026935627428962436),(495,423386198627786759),(497,262474421489161483201370275844),(498,139103523373224),(507,1148539963723497629),(508,963883583378350214),(509,1035941177416278150),(510,1035945575865442438),(512,8043708268174743355446),(513,51682885181459),(514,1026943866785833001),(527,15053020595190753755202),(529,923326993851793540),(531,1117003217700716560),(532,932334193106534532),(534,1148556458747240655),(535,986377388634980484),(536,119860593524899),(539,193520556818509),(545,125909249695949),(547,11807303351597028229165),(548,16711688345),(570,72241841050086835198623894),(578,262470492148165809933201719312),(580,8043721778971679006760),(582,77379554490089513927573649),(584,9445746396615486808224),(586,14647106643980540108804),(599,139103120875677),(603,15237433991083321770006),(612,631405037375556232685008658455),(613,129661795582611912733114394),(638,9445746397714998100125),(642,77380661434337277001351325),(653,311992929939422362203222278210),(691,15436906723),(697,633901773380099974108661915829),(702,38387195238940657437827097),(704,292768064196722724),(710,140202833838225),(719,3210026236889792946201),(720,9298167939326604247193),(721,436900847075991600),(722,328798510147510297),(726,1639370194458083372),(735,1135037413527748780),(739,140202162593927),(747,1148555359436914863),(748,591805162583386717836973244550),(749,1144045712428351662),(768,140753327743152),(775,140754199945369),(790,1144052860663316666),(795,1711489362825265260),(797,20670013493),(808,124830113842983000930181145),(809,12986944728738600427593),(810,1157563659545428159),(820,140204712927415),(821,981897982156111924),(823,235303877705781),(826,1153061709118496958),(828,810734253583138868),(829,136349979033732),(838,14093884489946423287870),(839,12950091770787864870978),(840,140203706269883),(841,1787965337157812228),(842,1751958533056086060),(843,1823994134176776196),(844,1842008532686258180),(845,137454121607351),(846,9371909852130196578344),(847,28253036552),(848,1769972931565568044),(849,572025878327337022),(850,3547445),(851,1441321209911746605),(852,1008926177124515936),(854,3318029),(855,3350799),(856,3481873),(857,1396149973036507155),(860,115461677160245397711233118),(861,3514649),(862,3547417),(864,3318043),(865,2629917),(866,414360306131902490),(867,175926222856209),(868,3547421),(869,421971238626495623837783361260723659489286),(870,15385147558008279416877),(872,1148544911525994658),(873,15237560078127449128986),(874,14352044320389790793794),(875,1783483730447679532),(876,14499618272979467206722),(877,1819512527466643500),(878,1842030525603495980),(879,32038674262801896899411984),(882,572025878663102551),(883,391842307055493139),(885,1026938368556605481),(886,3579091736498750930966),(888,38386973832963681350492182),(889,2810167),(890,3547447),(891,307041169708493860410606764060),(892,14942340130748496445506),(893,3187007),(895,122060220711095),(896,3350847),(897,80273342496875),(903,3547457),(904,3252549),(905,127008492937351),(906,7748752016770491247400335016730668),(907,3318109),(908,3449161),(909,15385134050510213890067),(910,62871706577752443885592712),(911,16711590041),(912,756685010740740136),(913,1026900988382969956),(914,900800198816596040),(915,127008492937417),(916,137454121574547),(918,3449175),(919,3514711),(921,864771401797632064),(923,144294679032498808326202026140991415001134),(924,1134987379439861884),(925,869298644079460514),(926,1143994578694602878),(930,2398355982998929981462),(931,963850593599782998),(933,3416421),(934,3449189),(935,3383655),(936,3449191),(937,32947139744644019507281964),(940,819735405523927094),(942,1035908187637710950),(943,7563957791726800871560),(944,684627416702812184),(945,1008886589873487968),(946,810728206269186100),(947,69822587354720235020370070),(948,1139516821281816738),(949,140754468692168),(950,93091199274969922682601478),(952,140754199961781),(953,125909182521480),(957,3137845),(958,136354073264332),(964,88514981232656),(966,123709488234653),(973,75263565276295300023099499),(978,140204444541154),(984,1121500773102297223),(985,1116993323170717828),(992,981897982155882520),(996,140204712976574),(997,115759333124481663594061846),(1002,9187343339903450939544),(1003,30240126738454),(1008,64987142326173498340106337),(1011,140202833838287),(1013,15053034108739421585474),(1015,1035946125218201747),(1017,9408708773487171616928),(1019,1153052361860325581),(1020,77075810226508334890238102),(1021,92369245487144),(1022,9408978994413287415970),(1024,9150490364358582894632),(1026,14430027923),(1028,1031448573240713380),(1030,981897982156251301),(1033,983027757818548728225922727940),(1034,1387164214124494853),(1036,139103590686889),(1038,137454390378674),(1044,1153045214564942031),(1051,47832447229977),(1058,15237433991081509568534),(1065,38388006882169101775986713),(1070,125908041670854),(1071,1139516821281841314),(1078,1035941177416278159),(1082,125908511482057),(1083,1139516820879065241),(1090,119988581118654520838250505),(1095,846777897163571333),(1096,7674750865952830988453),(1097,1026904282823467032),(1099,1153061709319749815),(1101,14647012062339038109700),(1103,1720444883154198590),(1104,9408978992213727133853),(1106,136349240836228),(1107,8486502191234996043910),(1108,139102919516317),(1109,122060220588185),(1110,968380035106267314),(1116,96723548317138181417345079),(1124,981902380337037398),(1131,1139534415682830481),(1137,169328750534692),(1142,14093884496543895789647),(1147,115465033918169381509677135),(1149,1121523314164293758),(1151,12618144960200965808201),(1155,12618036868861838114889),(1156,12618036870511105556559),(1157,2892057),(1158,436900847075663880),(1159,1148524020133961878),(1160,1720444885033271358),(1161,125908712800453),(1162,423386198426460182),(1163,3468379737509561810952),(1164,140202162643142),(1165,3383639),(1166,3383607),(1167,2287643984011888607240),(1168,279253417023709206),(1169,3416445),(1170,1715924790651093072),(1171,1589839396126687324),(1173,4612235513113774637133),(1174,936859236566245509),(1175,131401304367238),(1176,130857387319462),(1177,9150584977888203546665),(1178,14906410433264178700332),(1179,1117010918779699332),(1180,2150098845719447346883892655210500),(1181,1013432525396541492),(1182,1540282755446104086),(1183,999901933895573646),(1184,1144039663100477481),(1185,140754603188429),(1186,14899929241),(1187,3383679),(1189,1013428127551529110),(1190,20670210101),(1191,539799287857172058024212349070),(1192,101715093749800),(1193,869295893421146248),(1194,55616233081574214498517032),(1195,3416349),(1196,2892061),(1197,136350247157824),(1198,25569009712),(1199,1153045214564942025),(1200,140754200043689),(1201,140753461944496),(1202,140204712886460),(1203,3579091739247999860758),(1205,210562987049040),(1206,9445881510652762488994),(1207,8523251547150365147271),(1208,3121461),(1209,17114521750),(1210,1153061709118365889),(1211,936844940499099784),(1212,1148519072331514006),(1213,1148519072331612310),(1214,1139534965237014675),(1215,3579091739247999860806),(1216,9445602263833815302304),(1217,3514721),(1218,2892097),(1219,3726535066005522481193),(1220,127008023060630),(1221,101709120864280),(1222,15101255833),(1223,115465033918161135642271766),(1224,1720444885033402462),(1225,2892085),(1226,14765629641),(1227,9445881522749269713084),(1228,1148519072331636886),(1229,122060220735623),(1230,16711606441),(1231,14093884496543291547703),(1232,3137857),(1233,127008962560166),(1234,10268082204),(1235,77380403053827704187617437),(1236,1860020734655873062),(1237,1153045214430568641),(1238,945882303675396962261567692846),(1239,92369244815400),(1240,1153060608197492924),(1241,1153060608666992819),(1242,3514653),(1243,262470492037476332793191841836),(1244,2089209),(1245,109413554995334),(1246,7933005284632488460420),(1247,828762948696719423),(1248,1148524020201029785),(1249,1153061709319880926),(1250,1585336894333083677),(1251,17114521753),(1252,62870636653085369849487502),(1253,112713432350856),(1254,105015844151461),(1255,3416373),(1256,29140413784086),(1257,14430052487),(1258,4685968442362645954608),(1259,828755251108716616),(1260,1855552871975321687),(1261,1153060608801546448),(1262,855771900198150286),(1263,9445872500154973159629),(1264,140202833739929),(1265,1144045712428294318),(1266,14906410433264178700329),(1267,115465033918152339079282710),(1268,1279091020159754252),(1269,101166009729078),(1270,869295894495019144),(1271,1040445324516835400),(1272,208915598639155),(1273,20871389246),(1274,118210789040275),(1275,25568911410),(1276,4612235510911798231069),(1277,1720444884026400827),(1278,1711437685778554909),(1279,169882936098908),(1280,563017029805056036),(1281,274854729019115366590001463342),(1282,1117010917370028164),(1283,1157563659545469103),(1284,17613609726801645310645872814238875652),(1285,27984830500),(1286,153941761531912),(1287,1121498015665127448),(1288,27649384510),(1289,571992890495352870),(1290,9408956492909435797708),(1291,77380587539267994372153506),(1292,42207532655818064223487422742362464392),(1293,628941247698974383220416757902),(1294,125909249630372),(1295,2072825),(1296,124259512311986),(1297,176480005865564),(1298,12618960106785448968245),(1299,112713432334472),(1300,13758963848),(1301,37783433305389451108974621),(1302,1153061709118447806),(1303,60150848751903525773131908),(1304,229254952820777),(1305,77682671222054630534217880),(1306,314470321470415540720478142508),(1307,1139514621721690274),(1308,1071983720276615343),(1309,10330568534580795875353),(1310,38388006945224996063772752),(1311,210565000568924),(1312,563017030140936284),(1313,563017030140919888),(1314,169328482099236),(1315,106390158148574576292544591),(1316,76473265944715673285705885),(1317,1139536614437535948),(1318,154487557955610),(1319,9187302802008508219542),(1320,1540282755714834454),(1321,15237582613718174720022),(1322,208915733127260),(1323,563009333559525456),(1324,1153061707440578750),(1325,23689961534),(1326,436900847075991614),(1327,4612235510912603635741),(1328,1153045214095081632),(1329,35738289086514),(1330,9445804942310728138925),(1331,140753461969069),(1332,188572754493532),(1333,1026940575633997924),(1334,833265998501306502),(1335,1148555905367113890),(1336,563017030878896190),(1337,563017030878896176),(1338,571992890495377446),(1339,16711688375),(1340,1153045214095073440),(1341,139104865722574),(1342,828750302635278469),(1343,9445602261634255175837),(1344,16711950520),(1345,1148544911525945506),(1346,8523413684433464918150),(1347,9445868003702573760684),(1348,9408839379524223475862),(1349,1261030437330010129),(1350,945824577910268267328631742508),(1351,130855843790957),(1352,8523251547150365376687),(1353,130857722839121),(1354,71939609054679745840750600),(1355,846777897297813668),(1356,8523413677835724071074),(1357,8117414171977224265868),(1358,14610298737421724516418),(1359,9224227824150620070045),(1360,1153060608667295932),(1361,141303955308668),(1362,1540300897656692758),(1363,140202498285725),(1364,18791604249),(1365,2531609),(1366,1148539963723579554),(1367,9445872497403442348194),(1368,1121499673590669476),(1369,154487894016080),(1370,436899746758729736),(1371,1121500773102297238),(1372,77380071066480321991770272),(1373,1720444882952634419),(1374,69822882358438749249249304),(1375,140203706245310),(1376,3449113),(1377,2629913),(1378,122414069741461539647537158),(1379,1153060609606852796),(1380,1153060607593193645),(1381,1040442027123286151),(1382,9187442420738211446838),(1383,1040435979809603719),(1384,1396146124611698710),(1385,229256563753013),(1386,16711606453),(1387,16711590057),(1388,8032705751221024315005589015511069),(1389,127008760733831),(1390,125909249327237),(1391,1540278906014556182),(1392,292760365736050696),(1393,1261048030589820950),(1394,572025878327337015),(1395,1148555359906676919),(1396,292768064330965030),(1397,2072739),(1398,194072191664181),(1399,1157563659410440256),(1400,7674624745369370738828),(1401,15348952195426020982809),(1402,1153061708313157822),(1403,17181343796),(1404,130855843242033),(1405,5192866378962872400102625258250409),(1406,1013430327111630998),(1407,62870636617056572025143429),(1408,549700692145365843807141281937),(1409,515043811359164434478686937128),(1410,1040445876621869191),(1411,8301827554674377588872),(1412,9408879922918737887377),(1413,9297915671219567656989),(1414,77379554359465331444252834),(1415,1540282755445891091),(1416,130857387729094),(1417,1720444885033402430),(1418,9445881505702812680354),(1419,9445602261634590810272),(1420,1153061707238965410),(1421,101167352012950),(1422,1004420928095387712),(1423,136349240819719),(1424,1148554258851373191),(1425,9445881522749135503548),(1426,16980222153),(1427,136354408882380),(1428,1139547059596632247),(1429,981897982156210240),(1430,9335083949870005256360),(1431,1144034165945630846),(1432,62871559003799854209179781),(1433,7674566190327542120583),(1434,136354877710377),(1435,25503432811),(1436,208915598762076),(1437,118211393142934),(1438,208915598639163),(1439,74961075566961964667256977),(1440,136353871487108),(1441,14094753694022032171055),(1442,14430027959),(1443,140204713033950),(1444,14899929271),(1445,1153061707843240112),(1446,1040455772763971782),(1447,9334957830937624461457),(1448,210015244607582),(1449,519972560299795235629690440237428496515116),(1450,1153061707843354814),(1451,175926222889001),(1452,175930383802427),(1453,108312969494662),(1454,12618036865013211799574),(1455,14020966716625669070893),(1456,1148555359436914878),(1457,140203236311206),(1458,968378385771675814),(1459,15089828501747556081668),(1460,1153061709319471277),(1461,1153045214430617760),(1462,1076480171736342663),(1463,127008023109777),(1464,65894390187793823386845316),(1465,9445872497404247654562),(1466,269902968788186869195566759980),(1467,33551602663459632861003820),(1468,9408965499558397796542),(1469,1117014767808471172),(1470,15503483006),(1471,572024229194113086),(1472,14905446628855839596585),(1473,127008761110703),(1474,140204712566957),(1475,9445602263833748349104),(1476,238052790771771),(1477,18858123326),(1478,118210789040263),(1479,1153027620231151761),(1480,15369781381),(1481,1148548762098712766),(1482,118210990366855),(1483,127006881996969),(1484,25703227454),(1485,136352864444457),(1486,172881056634397474819545756685757867089964),(1487,1040449725382860936),(1488,292768063391211537),(1489,136354073288905),(1490,77380587633839737786450082),(1491,1026920775497990185),(1492,995348850271264776),(1493,16980385952),(1494,1585335794821341201),(1495,1585335794821480477),(1496,1148554809681100897),(1497,138004683088070),(1498,9445881514501657575622),(1499,125907840344228),(1500,122408425186410819356295234),(1501,119688342092277903713206338),(1502,106115355779234),(1503,4686035998006323953693),(1504,103366442377268),(1505,16711688373),(1506,436900846270357512),(1507,4686035998006323896349),(1508,4685765758938132119574),(1509,553978492455673878),(1510,37782510824075525693349910),(1511,563009333223759920),(1512,14430101702),(1513,14430101705),(1514,1153061709118161071),(1515,936859236700397703),(1516,110514207334535),(1517,1035953271506206761),(1518,124826276812127629019258942),(1519,6493974569610130817159),(1520,3456759802610970293228846808983953707041439748),(1521,1035945568818085929),(1522,7674638256168252850309),(1523,175926222888977),(1524,140202431144134),(1525,9187550532427432124542),(1526,1148554810150936802),(1527,1076486768202145926),(1528,16711688361),(1529,1585320401457192977),(1530,8449626707038980866180),(1531,1035950524204638342),(1532,1153060609606852828),(1533,21103644591356310488466182758950354988),(1534,4686035998008270110749),(1535,16980385945),(1536,16980582584),(1537,968374535467376775),(1538,17114800312),(1539,1035946125218201734),(1540,828750302635163783),(1541,101165338599559),(1542,122060220211335),(1543,7932928701997742358663),(1544,4612122919274464075798),(1545,62870636653085369849487496),(1546,125909249466541),(1547,1121527164602957921),(1548,129757876101284),(1549,129757876101316),(1550,815243900524462120),(1551,99517077700648),(1552,12618036868861838041110),(1553,4686022487209388245054),(1554,1121527164602982497),(1555,465523892125557326400555437718122614956036),(1556,1040449725382860996),(1557,15369732297),(1558,3579091739248268337174),(1559,563003285842878486),(1560,1153045214564786336),(1561,30527775301251286213984297),(1562,137454457495730),(1563,1802373),(1564,103670074941846170930438166),(1565,123708548612232),(1566,1153061707239112879),(1567,1720444884026613847),(1568,1139537711398125655),(1569,1026926273056210985),(1570,14315015698960621871108),(1571,127008761307337),(1572,1148544913740783817),(1573,1153061709118496990),(1574,140204712960220),(1575,1040449724913057928),(1576,140754602811582),(1577,1139548160517439645),(1578,124834577955048839111696463),(1579,127008962584740),(1580,129757741654180),(1581,29058572338),(1582,2576128491667288936085707345477676),(1583,16980385988),(1584,14430101654),(1585,1153060605781098653),(1586,292768064330940438),(1587,1153052360249286825),(1588,1441187619047546897),(1589,14093884498192558989367),(1590,2040033),(1591,14899929223),(1592,115457101809195093984813111),(1593,2040001),(1594,855784545655636115),(1595,14429773959),(1596,7932928714643804045465),(1597,139103590695076),(1598,71637304344289428509073540),(1599,140203236565158),(1600,1139541011276013700),(1601,1261048029516054545),(1602,20669980725),(1603,114362968252614),(1604,1040442027995627655),(1605,123709488177287),(1606,810733705035440260),(1607,9445881507354093740240),(1608,1153061708178972880),(1609,9445804952206936891567),(1610,127008962543780),(1611,1712333),(1612,9445746397715199697049),(1613,1148518522240155798),(1614,11437553318590417379350),(1615,93696436884977388666396697),(1616,16980582625),(1617,1860038328989663302),(1618,4685968444013859700798),(1619,17614238560735380151456110419145769004),(1620,9408654726442077364369),(1621,8818579612809165349060),(1622,1387164214258737193),(1623,1540300898059345987),(1624,1040432681274671254),(1626,140754199961769),(1627,9445872497402972487837),(1628,15237433991081979469849),(1629,77380587633858430155210914),(1630,62266801009150399167463567),(1631,15101173961),(1632,110514207260805),(1633,563017030140936221),(1634,35738288857110),(1635,110514073116808),(1636,127007486189734),(1637,8301827550826086908040),(1638,153934379556881),(1639,139103724937380),(1640,139104932864184),(1641,8781690611767021191318),(1642,9187550532426693943479),(1643,11474446838077608960055),(1644,14093884498193632993367),(1645,1585335794821365789),(1646,1585320401322975249),(1647,122060220710935),(1648,77078319199902630703136940),(1649,8523413693230765883526),(1650,8191286718314249896081),(1651,8412679160296561352741),(1652,130855843766437),(1653,127001042673703),(1654,1035911483957256216),(1655,122060220588179),(1656,1387164214124494889),(1657,9372067487464949284888),(1658,864795044384989340),(1659,1031427681043259561),(1660,1040455773166313607),(1661,119687567288493311217205314),(1662,936859236700815493),(1663,1022421581635739802),(1664,454892702174224392),(1665,963883583378350217),(1666,208915598770235),(1667,828750302635253896),(1668,1035949974515990728),(1669,262474118076930293647676858374),(1670,846844681832268992830538719254),(1671,9445746396615688069265),(1672,8707894651362471149736),(1673,21476401217),(1674,1153061709118447799),(1675,1013431975908999325),(1676,7932928714642595979400),(1677,14905541226988472623148),(1678,7932955736791659626649),(1679,1035941177416278183),(1680,140754199961753),(1681,15369576611),(1683,38387453493357689371549721),(1684,15237474523479968129046),(1685,999908529421893767),(1686,140203236532407),(1687,1711436586065633325),(1688,169331569106985),(1689,169331569106989),(1690,123708548628676),(1691,1022421581300023446),(1692,9408708772937214402710),(1693,1040455772025577607),(1694,169328347815977),(1695,123315119627687931564097602),(1696,9445602263833815474336),(1697,140203236565190),(1698,139103590449316),(1699,8301967182756507205777),(1700,855785096552431751),(1701,14905446628856175190060),(1702,981897982156128310),(1703,1135026966690889852),(1704,1035947774888738918),(1705,125909249401001),(1706,981897982156013608),(1707,140754602934447),(1708,9408979012007419617442),(1709,140200551743650),(1710,14020912673430140526628),(1711,1121498022309003316),(1712,1261021641035620359),(1713,102266461036706),(1714,105015642783906),(1715,869299743725289634),(1716,1022421581367271590),(1717,1387168612171005997),(1718,9445746397716005118112),(1719,1144040757645844521),(1720,549700692219197857197966205078),(1721,16980336836),(1722,136351724003460),(1723,428359293447726618612752400430),(1724,136349710737540),(1725,127008761045158),(1726,153937466810393),(1727,136354543165644),(1728,9445881521098727366875),(1729,140204377366732),(1730,1116984526607818884),(1731,1139548160047980764),(1732,153936527040529),(1733,31133418946813199999688726),(1734,172884213794315999365151217887529065201710),(1735,14093884496541143916583),(1736,1117023562760503398),(1737,8486466154740724072582),(1738,7674777876553801015432),(1739,1062975419631083653),(1740,1143998428126150782),(1741,436899746759057456),(1742,20736843798),(1743,1117016417277452492),(1744,1040432131183337622),(1745,1153045214430601376),(1746,1153051260737888432),(1747,35738288857096),(1748,101166882300067),(1749,1117024113858846924),(1750,1139536614907412644),(1751,8523220015354763034774),(1752,15237474527328594223126),(1753,423386197285609494),(1754,963883583378350223),(1755,136352864460841),(1756,136354743263273),(1757,169876224393224),(1758,1031448572972146821),(1759,837764099563708551),(1760,1040455772025315463),(1761,981897982156275784),(1762,29139474259976),(1763,8818115691462561349724),(1764,1076487319165960318),(1765,9408979010358152020125),(1766,136354743509033),(1767,1153061706232332450),(1768,10330568524684251570193),(1769,572008834085142581),(1770,9445881522749135487159),(1771,8707894651362471190696),(1772,7342227527531808079880),(1773,67102135271651103980306574),(1774,1117002668414541833),(1775,828762947488784520),(1776,1121496923267866760),(1777,9445872507300859060397),(1778,9445872502353862074536),(1779,3579091732649990234137),(1780,2150158270771006118239079124811820),(1781,1387137825644060713),(1782,936859236700463239),(1783,8191340761509778399382),(1784,1148554809681158351),(1785,77380403053827703516528797),(1786,1022421581367271574),(1787,1144014920800567422),(1788,124809201172684),(1789,1855538575371026473),(1790,16711139452),(1791,12618144956902162350131),(1792,140204443983974),(1793,1585320400316342301),(1794,140754602811585),(1795,515045625780947561594479673489),(1796,99516003090456),(1797,936859236566245521),(1798,571996610133292169720019124359),(1799,123615875086324775648419849),(1800,153934379556869),(1801,210023767433310),(1802,945896811412547758550583722047),(1803,9371603594714238976126),(1804,114362699776135),(1805,17249050688),(1806,119860794826885),(1807,1026926275069476905),(1808,1144040764491153449),(1809,900819987944882217),(1810,38386973832963681350492185),(1811,1035953265466482729),(1812,126459138613289),(1813,136354743509065),(1814,1026943873765933152),(1815,9371765736939972976680),(1816,1720444882952609847),(1817,140202833797270),(1818,1032299),(1819,569514685130579030131716055190),(1820,1445725307562475582),(1821,127008962633926),(1822,1843307),(1823,968374535333118059),(1824,12282404971)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d444181f713a9 0xbbc17f82fb06ba 0x1d442bf81cb05d6 0x33bc2848b510f02) (w 0x1e6c71f8703056e 0xf641f683ef11d6 0x30da0fbc59b0b32 0x2d443bf89230c6e)) (q (w 0x2e5425c87030a12 0x7dc4fa859d0b2e 0x342328cfc8b37 0x1c0c59283cd1ae6) (w 0x166c47c8b950972 0x23d43f081f713ea 0x38d471e88d51c82 0xff20fbc86b118e))) (q (q (w 0x10ac266842f19de 0x106428380450052 0x6942f384ab081e 0x315c50e8bb70aea) (w 0x176c674459b8796 0x18de11084210926 0x33a424f819504d9 0x141c21584cd0bb6)) (q (w 0x8842d98c1b0c6e 0x3c06780d10956 0x166c01a80e90386 0xf2c33686110626) (w 0xd42d981c284db 0x30d41fe459b8ada 0x10ac26684cf0976 0x33c06984ab0a0e)))) (q (q (q (w 0x106403f8045077a 0xf2c2f385b1081e 0x12ea381cd230d06 0x5c1fe8751899a) (w 0x105420c84630926 0x3a4105800f019e 0x6ec30883270956 0x1c0c6cb8c1b0aea)) (q (w 0x13341c847038796 0xefc20a85070092 0x4c409582210c6e 0x70c18080d7025e) (w 0x184425582cf04da 0x306c2b68575006a 0x1a0c1e586850cda 0x734504412b8e06))) (q (q (w 0xe4634188da84db 0x1bd43528197057d 0x13ac2ab4703854e 0x1104048479b8a42) (w 0xca414c82308123 0x351c05681691996 0xca60c7848b12ee 0x110625e853707f5)) (q (w 0x260458683331779 0x126c3b54333962e 0xbba2aac4ed0aaa 0xd1c3234811809e) (w 0x14742aa48c78b6e 0x24a62c788ba8aab 0x34424a4c46d0be9 0x34d24b4c56f0496))))) (q (q (q (q (w 0x5c00683bb16e2 0x13c455349d58026 0x17541f985849413 0x46c08983ba954f) (w 0x2c5e07a8cc4961b 0x31fa1a3c34706e5 0x107a63fcd43009e 0x9e42424cb389b6)) (q (w 0x33161de84b884f3 0x17042e4864d0e79 0x33f628489909997 0x2d721adc2a706b5) (w 0x1ad44e7891b129a 0x20b25aec1230d6e 0x6942c44d258032 0x200c1f68d358342))) (q (q (w 0xa9c0d685809b2f 0xa746d44e3586ca 0x38f62c887229b53 0x332c71fcc5b0f09) (w 0x2c00a8365054e 0x332e40786170022 0x1d6418082711635 0x9c6008800b002a)) (q (w 0x544eb8e350e41 0x1c824ebc0110016 0x163c4eb83110b22 0x9c4008800b002a) (w 0x3843b28733103e 0x26e400a800b0022 0x2bac665881a93af 0x205c2c38e01103e)))) (q (q (q (w 0x9c440781a1034a 0x3843b2873313ae 0x540058011102e 0x161c2ee860a84e3) (w 0x6940cf856f0342 0xa9c0e88a12901f 0x1d64390881f13af 0x540fc83271372)) (q (w 0x203c3ae80110016 0x1d9439982711016 0x2c008881701c2 0x338a138c7a7002a) (w 0x203e0d281a10022 0x15ba28cc68f0a31 0x22aa347c1a5033e 0x2b1a220c10d0882))) (q (q (w 0x26da563c6210cce 0x25c44fe4b1b88fe 0x1e9c22488169997 0x118c1fd47a784e2) (w 0x124627a849099c7 0x38d63f683431781 0x4a2720cbb91a35 0xd5a442c123110a)) (q (w 0x1d625e0cbc101ca 0x68c00a836516ca 0xd740d080110016 0x1a1e343860a8347) (w 0x1562721c18514c1 0x88c5e04e45888a 0x1562111c7ed045a 0x149c5a44bc189d6)))))) (q (q (q (q (q (w 0x391e08c8b009693 0x1822724c2a718c9 0xdfc1ab4e4b8c4e 0x343a1abc3230442) (w 0x33c2687c6890942 0x27c64e7892313e2 0x35764e789231ab9 0x26da726c593117d)) (q (w 0x37dc5274e4f89ce 0x13842a54a4f903e 0xfcc71d4e5188fe 0x39563178dfc9ca7) (w 0x240c30882cf10b1 0x396663688dc9caf 0x396e01a8c2b038d 0x24272ecc731115))) (q (q (w 0x4ac35581c70036 0x169c13b831d0d2a 0xe745ab83970c5e 0x182c55186390d8e) (w 0x1c1c41e82bd11fa 0x53c3528779139e 0xb1c37489b502a6 0x2b4234ac7e5034e)) (q (w 0x2cc46fb46ab83a2 0x14240ba80ad02de 0x127c30883130a8a 0xe741ae87a104ea) (w 0x1c1c3a083970d8e 0x14044828b2f1aba 0xe4c34a850309e2 0x20f415e81a71cba)))) (q (q (q (w 0x1a5626c8c6d11ba 0x69c568c0651b89 0x1a5445f883d1663 0x22fa34ac9030f8e) (w 0x69c34a8e5b15a2 0x1a563e3883d057a 0x3026fbc59311e5 0x11a60c380cb08d2)) (q (w 0x291272dcd5d0e81 0x291272fc0f51b76 0x35c70b4e61939e 0x393270bc17b0182) (w 0x1b1c3d08e170106 0x20f452289cf0e0e 0x14c425d4e639116 0x2a144898d031ccb))) (q (q (w 0x15940998adb08ea 0x185451541338796 0x1b1c730870688eb 0x20f40998e170f42) (w 0x309418088731116 0x398c4798c1b1b32 0x70c120824d0496 0x112415e81a7038e)) (q (w 0x4ce308830110e6 0x55e24181570d8d 0x4ca120ce1d0831 0x21ca099ce5901be) (w 0x4cc34a4d0383f2 0x9f46a541339206 0x4cc19389028d2b 0x143c23d86ec9b33))))) (q (q (q (q (w 0x385e72e89028ddb 0x35f470ec99d10e5 0x45c39e4e5d919e 0x2fcc45f4e618222) (w 0x398425d89890a12 0x8cc35086e10502 0x1522731c8fd0392 0x12f428489e31526)) (q (w 0x398c110824d0976 0xd7c01a81c91cc2 0xaf472e899d10e6 0xe7412b827503e6) (w 0x1aec4c18707072e 0x39643e386e9139e 0x395c0998d991c2e 0x291470e49e39206))) (q (q (w 0x395c09989e3034e 0x367452249e39206 0x35f2549c7c701d6 0x1f1c52286e90d76) (w 0x106460d87ee9b3b 0x1404222844f01d2 0x14c459789130956 0x184425d820b0a6e)) (q (w 0x69c5498d9d119e 0x293c4398d99057a 0x4cc4f181bd0372 0x12e2099c9031cae) (w 0x1f923f7c58508e2 0x370454249e389e2 0x1404278800c949f 0x366627a8da29527)))) (q (q (q (w 0x1b840798d610501 0x95c36d86a10d2e 0x87a140c39d072e 0x1b861ce839704ae) (w 0x244a6b0c51d0975 0x8d41634d9d8a62 0x15945f58b109b47 0xd406983bc97d7)) (q (w 0xd941538a629b83 0x38763388b4a9c2f 0x395e210842b0a0d 0x2dc65b883e70019) (w 0x133423284450cd5 0x397627289a49cb3 0x156424584eb0cd5 0x5fc6cc893b0aba))) (q (q (w 0x28fc635493b8d06 0x4746af8a0f147f 0x2f2e5e58a70941f 0x1d9608581010ec9) (w 0x362242bca1f10ad 0x3312731c4831566 0x331625d81170222 0x19aa733c00701d1)) (q (w 0x2e32734c48b092e 0x2bd460b4b8d87ea 0x39ae19a83aa95eb 0x2152736c53907ed) (w 0x1a1457b4e6f9372 0x17345434af790aa 0x2442543c335068a 0x4fc0b647cb8f96))))))) (q (q (q (q (q (q (w 0x260414583349ce3 0x39d653f81771ce7 0x39de28880f50f95 0xa2e1458769142d) (w 0x34c25d84d30c11 0x39e62b28a17819e 0x244c73dc5b11835 0xfb472c840e9cfb)) (q (w 0x31bc1fd4e598e4e 0x1643494be997d2 0x31fc1fc4e7f80be 0x13ac7344e819a86) (w 0x3a0e3398c4a9cd3 0x2462734ce691095 0xd94326491988c6 0x464572883e9d0b))) (q (q (w 0x3a2626c8a549d0f 0x26da745c5b31835 0x3a2442c4e8d9212 0x152c3a089231372) (w 0x215c734847909b2 0x26744104e6990aa 0x14c429b866a9d13 0xa2e33f828a8cd7)) (q (w 0xa240c080ab004d 0x173c29a8b469d1f 0x193e70a864e968f 0x250a70ac0691665) (w 0x5d472349438cce 0x144c23d85429c8f 0x3a4e1fa84bc9d23 0x44e15b811305d5)))) (q (q (q (w 0x211a5b9c67f16e5 0x37c3b24e9593a6 0x63415080ca8ecb 0x3a5e4dc8858831b) (w 0x283c3084e9990aa 0x14244258e5d1d32 0x215442b84bb1276 0x38c33c47658eca)) (q (w 0xd9452f87cf0cf3 0x208474a899d107e 0x185c42685910b1e 0x182c341884b10ae) (w 0x24ee4278af71082 0xa42838c8d0ea1 0x39a40958419089e 0x30ac1e58e950cf2))) (q (q (w 0x215c317876507fe 0x3a2441f412b8d06 0x251c094899f00ca 0x15143a4873f0d7a) (w 0x2bdc42088570c2e 0x342433c8e568ea3 0x1eac3a8850918de 0x212c42b862f0eca)) (q (w 0x24ec09588470d06 0x19aa095c4d90c16 0x30dc2558cc507a2 0x4ae3f6893b0256) (w 0x211a335c1171d25 0x323427289890ea2 0x30dc33586790f9e 0x212c42b87650f56))))) (q (q (q (q (w 0x1424095860b0d06 0x1d4472c88468cf3 0x142433c84d90952 0x1a0c42587650f56) (w 0x3a1a095c12b0c16 0x12ec6628c3709b2 0x210442b87ed0256 0x1a246cc412b95ee)) (q (w 0x1d460078e668cf3 0xde255803709ad 0x2b62095c12b10a9 0x29c06347659776) (w 0xa5419a8a9a818f 0x19cc5aa42898512 0x32ec13789c2852b 0x3312137c6210cbe))) (q (q (w 0x199c13747cf986e 0x4ae0958e9684df 0x330a3f6c36518d1 0x2c344c4493b8c2e) (w 0xc443e249c3879a 0x10fc37c4a0f9076 0x18cc31a85171a36 0x1de461f89910c9a)) (q (w 0x185c37186a5128e 0x196c3148d629537 0x41c4a94b558bee 0x31562888c54987f) (w 0x90e191824304c9 0x4f4177804702cd 0x841d94047856a 0xfe42358b788043)))) (q (q (q (w 0xf4c04b845284cb 0xece1f88d3a8647 0x18221e9cd23101d 0xfe402682ef0656) (w 0x305411882b10b06 0x172c1e985651706 0x7a40e088a48657 0x15c456e83ba8b07)) (q (w 0x17743b8858296f3 0xcac2c481e916f2 0x15b41e9856501b6 0x16240f48b7916b6) (w 0xf4c06d85650656 0xef40e08b788657 0x15942c3858503d2 0x103a2c1c3d301b6))) (q (q (w 0xf2c1de856d0bbe 0x160c19583b31b7a 0xcae06d856507a6 0x16142ee87711149) (w 0x7045ad83bd0ada 0x7062b280db16f2 0x161c2ee8771102d 0x15940e081a10d1e)) (q (w 0xf4e1fa8d3a8383 0x7062b2832b0382 0x4a195c277043d 0x15b22c1c5d51c96) (w 0x16f62de8b799226 0x31a625584f10ea1 0x244c5bc8c7d1929 0xad44e64c7d8aca)))))) (q (q (q (q (q (w 0x32ee0148088939b 0x34ee2078415093e 0x70a6dec3cb1d15 0x315c1e58dbd125a) (w 0xef41dd84149c97 0x95c21c89b69cb3 0x2cf41ce83970c72 0x109429e4e5d96be)) (q (w 0x15c3494e678842 0x136c6534e879c22 0x329e21b85450a92 0x75616c81d505b5) (w 0x98648882611321 0x3a2627584f50ef9 0x3812745c26903d5 0x8fc0484e058ce6))) (q (q (w 0x37060cf8dc08123 0x351a74ac5311289 0x199c5b44d478306 0x318e33f8c6296d3) (w 0x2dda3f7c3f30fdd 0x5d45804b778b32 0xcde33f83369603 0xcca6f2c67f1bc9)) (q (w 0x10c44ea43338d12 0x1bb61ed86ec8863 0x204a144c1870511 0x15cc32343b7876e) (w 0xca629583288ae7 0x87639b821d04f1 0xdc213ccb391cb9 0x50631583350282)))) (q (q (q (w 0xdc634481911861 0x360239bc3c71cf5 0x2c52409c6710c4e 0x167431949d58716) (w 0x16765b3841f0b2e 0x180c53782630b0d 0x2ce6245847684c7 0x1d6c20f85150c9d)) (q (w 0x1644469475b9a7e 0x131431a4d3f91a2 0x16e42294d818c32 0x3d44b3409f813e) (w 0x259e2c988b088a7 0x31ba0adc09902b5 0x19f45504e5d8a4a 0xd945cc8e849543))) (q (q (w 0x149c7228a609cf7 0x20a6291882894c3 0x37ba722c33d18a5 0x14845e0417382e6) (w 0x37be10384169783 0x14fc74dc3910c15 0x3a7e2c988bc9d3b 0x25ea750c59111cd)) (q (w 0x30aa68acd150c0a 0x1d2462a4ea389d6 0x2a12752c6b50d7a 0x172457a43f987f2) (w 0x14cc32f4af58cda 0x19cc5a54ea78c4e 0xad43158c349697 0x2e0c62382311a9e))))) (q (q (q (q (w 0x1cdc6de85651036 0x36f630889009037 0x2402754c3091201 0x36f274ec8db1d3a) (w 0xac41754dbd9d52 0x2436032890c9d53 0x383e0918e0f0251 0x3aae13d85ab179d)) (q (w 0x982756c49b13c1 0x19c44af4eaf8a22 0x2f5e1f88bd69d63 0x3192759c51110a5) (w 0x2b7c16c42ad855a 0xa3256fc91d1236 0x1c3c3f6428d8532 0x39a42554eb58f0a))) (q (q (w 0x1be2734c0530832 0x3acc74b4eb789c2 0x212c57b8841107e 0x215c095884918da) (w 0x23dc5a94e97933a 0x246c4a3839b1a5e 0x1d0439f870f1246 0x1e1247bc6170e92)) (q (w 0x2e265a989b71712 0x257613d895d1a5d 0x2e2448889a10735 0x23dc52386f91a36) (w 0x210c42886e509b6 0x185c4ae85111256 0x2bdc4208c6d1096 0x268475748f790ae)))) (q (q (q (w 0x260c62a4a478736 0x1a4a75cc7050e1a 0x3ae45ac86d71c22 0x291c5c48ea500ae) (w 0x257447b84a5094e 0x214430b85111256 0x3a5c41088491086 0x212c0958af71082)) (q (w 0x129e74c885718da 0x211c1e58ba90955 0x1704612884f0b26 0x251c42485111322) (w 0x129c42689b910b2 0x215c0958e971042 0x4a2095cc6d1096 0x39a2095c12b0d6a))) (q (q (w 0x4ac03288470796 0x3a5c41084a7109a 0xd9452f89a48257 0x39bc41f88590c2e) (w 0x2104636884b03f2 0x215c09587ab15ee 0x129e2728d9a8257 0xe5a3d5ceb518e1)) (q (w 0x37c4740482186ca 0x21062dc85f2907f 0x210e28584a512fd 0x2bc2423c6891355) (w 0x11ec2a448498132 0x139413c854a9097 0x2cf45af86e0909b 0x1c1e68d928dc3)))))))) (q (q (q (q (q (q (q (w 0x150c21c8630909f 0x4ac42a443989c2 0x150e26d8a028257 0x2a62428c04303e1) (w 0x21562b2862b1aa6 0x215e29681791a2d 0x21661ce827517c9 0x2ef2436c46f10d9)) (q (w 0xa741a1828b038a 0x23de33e89da838b 0x187630e850d1519 0x23224d2c6171455) (w 0x14a46b649ab88c6 0x1cee39d812a93b7 0x4aa578c49b15f5 0x159460a43438686))) (q (q (w 0x277e33e89de95ef 0x30e4288893d18c9 0x193422f8b7495f7 0x14d450a4b899222) (w 0x2ea62b28d52942b 0x3a4a61cce7d1655 0x39cc53f4d538216 0x183e307812a94ff)) (q (w 0x4aa604c0711811 0x166c50e4bc39786 0xe7c543459b8796 0x17862f08dd6950f) (w 0x35b61608aab0251 0x22ca6cdc9ff1bd5 0x28d45bb4dd78b22 0x37c66428862946b)))) (q (q (q (w 0x12ea665cccb058d 0xfac2074e698a5e 0x39ce0aa83309cdf 0x11ce0b5847302cd) (w 0x1c6a178c2f10255 0x1a24721471b8556 0x1041764e438936 0x8842df4e978086)) (q (w 0xcfe19f812a8b7f 0x4aa74cc0e50255 0x2a41394ba5974a 0x8f416340a983c6) (w 0x3ad66de87c483c7 0xb2a75dc0290851 0x336443142cb89c2 0x1d6437183f5128e))) (q (q (w 0x182415282b9057e 0x69c10088551346 0x172c2b78b7906de 0x219460b85c10bba) (w 0x1a0c54c887310e2 0x4ac5d4866d0cee 0x182c3f88565060e 0x47451942b98c22)) (q (w 0xdbe15c860b0c22 0x69c42aca9b058d 0x21cc688856f0466 0xc3c42d866d0bba) (w 0x305c2e0836f0f5a 0x21ac1d8856510ca 0x218c15c86110c16 0x182c34188710256))))) (q (q (q (q (w 0x1774167856e861f 0x1a0c4328c1706df 0x182c3088565061e 0xfd45278e92861f) (w 0x353406d8c7c9467 0x28cc3f787591cf2 0x15945c885650572 0xae63058677061e)) (q (w 0x1a943968dff057d 0xc3e66c87850f02 0x15bc40d8b311179 0x159460b860b0bba) (w 0x267441d81c10256 0x3312396c1f90f8a 0x1dfc66c87b719fa 0x21543db47819aba))) (q (q (w 0x1e8c06c8b5b07a6 0x1efc3e3878109ca 0x67c0e0812b03fe 0x15942b78039034e) (w 0x152422b8b748f03 0x248c4c18b370c66 0x1e0c1da84db09c2 0x144418786e50efe)) (q (w 0x22ba1dac61719b2 0x69c41683cb15a2 0x134c31644578ade 0x2d6c15b8c350976) (w 0xed422b83d3161a 0x89411987810266 0x34440cf81a70072 0x182c2ee856d0ade)))) (q (q (q (w 0x1e94396899d03f2 0x17040e0812b0ad2 0x1f121dac565182e 0x396c2a2445783f2) (w 0xae450f83b48e5b 0x1e2470683ba876b 0x1f4c5f980d90f22 0x14443c18cc31306)) (q (w 0x1e0630b87f519b2 0xf4c40dce7916b5 0x25a41ea8781159a 0x17742f1856d0ade) (w 0x30e4444860b0c22 0x172c2e08879143e 0x7042f087a51116 0xed42b28c17133a))) (q (q (w 0x12f21dac2b914ee 0x166c1da43d385c6 0x159415c81c1133a 0x17862fe8632876b) (w 0x1a6a3c0c9710c65 0x2e443b1469b8c56 0x1aa4235846f127e 0xad42c28acf0d36)) (q (w 0x8c46b285b10bba 0x201c2b28b831a22 0x2b44458469b8382 0x15b42b781a70796) (w 0x20bc305869b0b66 0x4ac0fc85650f72 0xed415c8c6d0382 0x12d215cc2b9133a)))))) (q (q (q (q (q (w 0xc9c3d643b594d2 0x1aa65878e868d37 0xbee18082fb0f5d 0x2a422f0c5e10581) (w 0x35425e437786ee 0x24fe00c812a90ab 0x30a2202c2b90809 0x22c44e18cd50bc6)) (q (w 0x2194403860b080a 0xe745058706880b 0x22c424f879704fe 0x18cc2e08af8949f) (w 0x1de454d8a69873a 0x273c352895d0e0e 0xe4446e86171a62 0x293c3058a1f1372))) (q (q (w 0x23440d688d5112a 0x165420288c10572 0x21f21c8c2b911a2 0xe46432839114ee) (w 0xe44417899d10c9 0x101656a812a8723 0xe4663688650722 0x225638f80190f59)) (q (w 0x208a527c2b9174d 0x208a34dca4f0d36 0x329a548ca4f17e2 0xd9c1b0876d1326) (w 0x264e28883df1ba6 0x31542a2892b0a85 0x185c2888cd91d5e 0x1ddc4c1876f128e)))) (q (q (q (w 0x32422a1c9931a5e 0x169c4c1854908f2 0xd741cb8a710e1a 0x2ec43368af50a12) (w 0xec42bb854310e6 0x1a6c15c886710d6 0x1844183812b0722 0x2a4442d8a4f1046)) (q (w 0x260c4258c269327 0x1c3427081b11236 0xe5c52e85810e0a 0x2ec457a850906ba) (w 0x17f430b861910e6 0x219c43583b11326 0x4ac1c8869b0572 0x293c4118611060e))) (q (q (w 0x1f4234dca9110b6 0x2a4606c89939986 0x1fc466287590a12 0x1dc1084a998cd6) (w 0x12e43c780d5053e 0x290452185090906 0x2a6461b803509b2 0x218c4dc88730c2e)) (q (w 0xe4452788230d36 0x121c2498d4c8d37 0x208c44a8312949f 0x4b46a68cc9040e) (w 0x293c6148b9f078a 0x184463983910572 0x14c443188611312 0x1a6c43088630e4e))))) (q (q (q (q (w 0x105c1f48400825b 0x10c74544018832 0x172c6648477040e 0x103c30883c51a9a) (w 0x1a6c4308a4f0802 0xa454883bc88ef 0x1fc42008477008a 0x2ec443985110c2e)) (q (w 0x21845278391025a 0x178c2c544778d36 0xc4c03981e1082e 0x39406e889587e2) (w 0x1fc407180d9085e 0x2184305861118e6 0x144423b8a919326 0x1a6c5d888730c2e))) (q (q (w 0xe4223bc12d0722 0x185c23b85091522 0x1a6c305866d10e6 0x7ac2df85f29523) (w 0x1004021820714da 0x14f452785cb1992 0x182c3368e671522 0xe4429f82b90c22)) (q (w 0x12b434d88610c5e 0x2f12096c477025a 0x287c438406380c6 0xf4a096c12d03d7) (w 0xf4e096839101aa 0x1ea2200c6eb1059 0x1dfc38a44778b2a 0x185c4ae8a0b0e82)))) (q (q (q (w 0x14f609581ad0a22 0x280c4f289a119b1 0x379a2dfca470df2 0x138426d85bf08f6) (w 0x14f4520889911c2 0x310a2dfc5110c2e 0x1a6e15c860b0d0a 0x162a375ca93186d)) (q (w 0x1cca38ac5cb07e6 0x2092505c6eb01b2 0x182c342869b133a 0xf4c2c5469b825a) (w 0x1ccc01685e30c22 0x4b41f689f5172a 0x33324fac60b0d0a 0x2b2c1d187910d6a))) (q (q (w 0x209406c873303d2 0x330c3e980e3133a 0x27d443d8511025a 0x19dc44486170722) (w 0x182c342869b10f2 0x1a6c17d86108d37 0x7e409642fb825a 0x1c942f183228d37)) (q (w 0xadc498879309b2 0x1de417786c714aa 0x273c352835d0e0e 0x14242dc82c71ba6) (w 0x36bc73284bb1b86 0x20ac4f781ad0232 0xbfc1e98b8d0256 0x22bc3ff861105ea))))))) (q (q (q (q (q (q (w 0x182c09682b91166 0x136c5ce432385f6 0x10cc5208de71ba6 0x36bc53585090466) (w 0xf4c7328c610976 0x226440586110232 0xae400c812b0b2a 0xbec30b81f7025a)) (q (w 0x38c1de43d38722 0x142466187cd01b2 0x2e3408c84bb097a 0x4b41c883d30fd2) (w 0x11dc3dd43d38c2e 0xf4e19182b907a6 0x100223bc5951059 0xc8e19182b907a6))) (q (q (w 0xc8a1e9c99d0259 0xc8e09683d303f2 0x640328d010255 0x1a6c3e282b911ce) (w 0xe443058677117a 0x10044ce883a8803 0x182c33b812d0646 0xf4c2ca883a8647)) (q (w 0x19dc15c88e7117a 0x150c41844018c16 0xf4c4138617106a 0xbec15c85770b7e) (w 0xe4419182bd0802 0x4b40fc87a88a87 0xae40fc88928b7f 0x150c1e985bf025a)))) (q (q (q (w 0xf4c29e882a8a87 0x15dc15e85431166 0xc8c17d83910572 0x2b5409643238802) (w 0xc8e191812b07a7 0x10061cb89a11221 0x270c69d453d8a22 0x12b41f68b8d1b2e)) (q (w 0x4b430882ff03f2 0x170471c86c68a87 0xfc45ec858b0f2a 0xecc3038acf06ba) (w 0x364071874703d2 0x339c30b8ccb0fb6 0xe4415c88cd105a 0x4ac17d860b0cee))) (q (q (w 0x4b430882ff07a6 0x105a1d9c3230a86 0x1ad42f185439552 0x7a41f883a30b16) (w 0xecc191860b025a 0xa1409541e98722 0xe8c38286b50dc6 0xecc17d812d07a6)) (q (w 0x11e42a145bf8722 0xe4435a873f0a92 0xcc412982308a87 0x36406883550142) (w 0x28624f85ed0bce 0x10dc30e83610439 0x1d241198397073a 0x1af475282310e1a))))) (q (q (q (q (w 0x2f141aa83310d76 0x14c06c80d10252 0x384c35c80a1082e 0x150c48d8947195e) (w 0xf341e281c70776 0x35417082df1a76 0x7a42df81a103ca 0x1a1433b82b90aee)) (q (w 0xffc17d860b0cda 0x184417f81f907a6 0xe44288812d0646 0x38c1df40a18766) (w 0x1e8c60b8acb01b2 0x1b1c4fe85c10f0e 0x251c38387791322 0x144437189cf0d4a))) (q (q (w 0x184417f87a90766 0x182c33b87c50646 0x4b40fc839105f6 0x1ea455e82c70142) (w 0x18440fc82ff0142 0xc8c09683d30256 0x3ac06a8c748143 0x48c20b873d06ba)) (q (w 0x1adc24f8bd7072e 0x18451887a10e0e 0x22fc0d68dc500a6 0x20f4342888b0b2a) (w 0x184417a812b133a 0xae44748391025a 0x7a6050860b0cda 0x1a9438387790dc1)))) (q (q (q (w 0x6b427282c713e2 0xb7c07187e485bf 0xe440f4899d107a 0x4ac47e82b911d2) (w 0x222c551812d15aa 0x182c342866d0142 0x7a40fc87c683d3 0x182c33680a1025a)) (q (w 0x4b62f184168143 0xb544d18a850086 0x18420f4c5650142 0x17745f542b999e6) (w 0x313c1e68e6085bf 0x201439e42e19312 0xfb4170807300fe 0x13ac0ca816c85c3))) (q (q (w 0x59a17dc4f1099a 0x135c6468521032a 0xbee0a282fb01b2 0x344597847102e1) (w 0x12ac06c83c5191a 0xf14222840e8647 0xbec1918dc90663 0x16242c58603125e)) (q (w 0x1fc039873d040e 0x1f1c042859f06ba 0x4ac19382e1119e 0x1844186888b15ae) (w 0x1aec33740858142 0x12ac26c811f0647 0x3d402980850812 0xfc48280a10f8e)))))) (q (q (q (q (q (w 0x4ac19382e1119e 0x273c160408595ae 0x9d4153839d0e0e 0x4cc05088fb0422) (w 0x1844186888b0256 0xbea08fc08515ae 0x2d45978bb306ba 0x121c24f85e30b3e)) (q (w 0x47c4e58417172e 0x182c0508009001e 0xc9c17088cf0f8e 0x4ac308830d1116) (w 0x7f208fc08515ae 0x10541e68e590bda 0x17b420c41fd882e 0x23ec72c8211079a))) (q (q (w 0x207c08f81fd07e2 0x216042860b0266 0x35c08fcc730625 0x2b820fec2d501b6) (w 0x7f2170c06104fe 0x7f60508611010a 0xbee03c806d0e79 0x331a1c8c3f117b1)) (q (w 0x207c1c88e59079a 0x39c189439183fa 0x129c46e43b381be 0xecc72c43d388f2) (w 0x102640f841507e2 0x121c59783d313c5 0x129e2a8888b120a 0x129e253862f1545)))) (q (q (q (w 0x1f9406e80e50625 0x9fc72a890507a6 0x105c445883d0f42 0x10241e68e5907e2) (w 0x18440428c730722 0x207c0fe80a105aa 0x1114253439198da 0x9fc305840d0956)) (q (w 0x7f41c882fb0f42 0x31cc4458085107a 0x1f1c07a82e087a7 0x233c1f8873d00fa) (w 0x20f40508c29081e 0x1e84639888b010a 0xf4c0fe839105f6 0x214170883c87a7))) (q (q (w 0x31cc44582fb0f42 0x1044c488cf01ea 0xf3439e80710f8e 0x2841c881fd07a6) (w 0x7f618e89b6810b 0xb8630585dd0add 0x9d446788550421 0xe7402980eb01ea)) (q (w 0x1aec38381290246 0x4cc64286e9139e 0x1f1c56b812b0142 0x33ec5d742fb864e) (w 0x142c52843919c06 0x159416f856e87a7 0x222c17d883d1282 0x31b43058c7311ba))))) (q (q (q (q (w 0x1d22042c0850266 0xc8c6be42df98b6 0x21217dc7d309ca 0x1c345af43239372) (w 0x102635b86bb1246 0x258a156c35f0559 0x14ec1c387c11ac6 0x2ec457a83110a66)) (q (w 0x380433685c9180a 0x2db420b43878aee 0x129e20a858b081b 0x9561ca8255055d) (w 0xe1c0428e3f18e1 0xc1c09580a1054e 0x1d82157c1f31316 0x19ac38a86eb01b2))) (q (q (w 0x29d452f81cb0f46 0x26e4042861706ca 0x262c05082af0f6e 0xabe183812b03e6) (w 0x7cc1578a1f141d 0x31b43dc42af8622 0x184418882af070f 0xe564a38e84855f)) (q (w 0x1ee22a1c18102dd 0x4aa2a8c6870892 0x31b443e45bf8e3e 0x26e4050808506ca) (w 0xa9c0fa45ed8aa2 0x9dc61985ac83eb 0x1be450187550432 0x1934262843f08be)))) (q (q (q (w 0x295410cc63318d6 0xa9c0fa87790f0a 0xec42bb871f0256 0x23542f6838705aa) (w 0x185c05082af105e 0x26e4042855110fa 0xe1c50f8e9a870f 0x295459b8218870f)) (q (w 0x185c0fa87790f0a 0x86615382d50762 0x2ddc50184c70da5 0x31b41c344c588be) (w 0x131e06e87d2870f 0xa9c2a8c1ad134a 0x357c43f8889010a 0x184461c8a1f1372))) (q (q (w 0xe1c21284210142 0x131a2d6c2af104a 0x144450f888917fa 0xe1c43d89b9010a) (w 0x89415d8c34898f 0x2cac0078d1109a6 0x30942e585d90bba 0xabc05082d50aca)) (q (w 0xabc4128c43070e 0x16b443c871f0c16 0x21e42b28c4289a7 0x248c4fe87d28bdb) (w 0x2cac081877f02e6 0x17042e585d919b2 0xd7426985ed182e 0x26e44448085098e))))))))) (q (q (q (q (q (q (q (q (w 0xe1c05082d5143e 0x21ec2d682af104a 0x21fc3528cf08207 0x178c66c8e4b0f0a) (w 0x20941c38c170b82 0x21450f888910f6 0x1c7c09582a71372 0x182c05082af0206)) (q (w 0x15942a8887e8207 0x287c44488250206 0xa9c4dc8085070e 0x284157871f0256) (w 0x5ce58e84b88207 0x5cc1f983f51415 0x21fc0d689a50fa6 0xa9c2d688250aca))) (q (q (w 0x284157871f0256 0x2141c38a1f1112 0x2caa0b9c1031372 0x5cc60b85cb1d2a) (w 0x40e1c385ad0206 0x28f20b9c1071675 0x112408144c78a22 0x40c63987ae8207)) (q (w 0x134e1f98bd08207 0x1fbc4898a170775 0xb542558b911466 0x15462b282af0142) (w 0x31c22d6c3e91611 0x40c2f6c3651732 0x1edc19180a1070e 0x1a1e73e87c08c3b)))) (q (q (q (w 0x32a34dc17b1c29 0x182c04186b98bca 0xb542b28c250bb2 0x1b4e1c382af0142) (w 0x4ac370c3650431 0x26e43aac71f010a 0xabc05085771062 0x1b4c3c3c62f0206)) (q (w 0x1b4e30e817b0d36 0x182c38f85dd12d1 0xe1c1578c250aca 0x1b4e30e86d30f0e) (w 0xb823c3c0db0255 0xb861c38c250aca 0x214371894718e1 0x4ac2c182a7057e))) (q (q (w 0xb5411281bf0576 0x30942b281030142 0x3e0d3800f070e 0x3c15dc71f0385) (w 0xaea007c2af05c2 0x10842b285bd055e 0x202464a42bb884a 0xb542ec800f0576)) (q (w 0x159430e82af0142 0x2c12007c387184a 0x195c0b842bb95b6 0x203404281450a66) (w 0x306c4a383c718e2 0x3f415f824d0dc6 0xfa41de81a70386 0xaec542892f18ae))))) (q (q (q (q (w 0x182c38f812b054e 0xabc05082d5001e 0x1874081839304e2 0x3e1c38c250aca) (w 0x1c2ec83cf1259 0xb542b28c25001e 0x18741c382af0142 0x3f63d58322801f)) (q (w 0x28408182af1062 0x3f43cc42bb870e 0x284369800f1062 0x3e0818387055e) (w 0x1d5407ec5331761 0x1e64247849914d6 0x2842bb88310576 0x18bc0818387055e))) (q (q (w 0x182a15dc00f0c3a 0xaec1c38c250bc6 0x1c7c30e400f801e 0x1e9437080848577) (w 0x4ac31780a10aee 0x20b446185650576 0x3e08182af001e 0x258c2fb84651191)) (q (w 0x19b45d880fd0b92 0x864619808504ea 0x3c1c3862f0aee 0x28415382af105a) (w 0x2bd404242bb8206 0xe1c050835d06ca 0xaec2df43cf8206 0x4aa15dc61d079e)))) (q (q (q (w 0x1c3c12a40e181c2 0x31c453a82190f0a 0xc8c31782d50762 0x40c1c380a10aee) (w 0x16fc1e782bb001e 0x18bc370400f8c3a 0x185c52f8e0884ab 0xe1c38f89b9010a)) (q (w 0xe5a15dc3cf0206 0x13122c1c103079e 0x19340d7843304ba 0x251c4e78d551222) (w 0x1c1438387151d2a 0x160c0e588350f52 0x21430b8a750432 0xaec09582a71372))) (q (q (w 0xabc16a83b10aee 0x3c081862f0142 0x17745bc41af879e 0x1594612860b1d2a) (w 0x8640e588310e2a 0x15dc38f812b14ea 0xe1c31780a1055e 0x6bc1e7800f0206)) (q (w 0xacc510868684bb 0x4ac60a85cd0462 0x8642b28c251ca6 0x15dc12e87a90f76) (w 0x284157839304e2 0x3c08183870c5e 0x3e19181af079e 0x13bc61a82cd0c89)))))) (q (q (q (q (q (w 0x287c3e241af8c46 0x239a12ec00f0433 0x172c61282bb943e 0x239a166c387001e) (w 0x131600782af07ca 0x2de431e844f0b41 0xe1c29f85511226 0x1594081839304e2)) (q (w 0x1314166825d0c16 0x4c38f8c7c84e3 0xb5413883f9000e 0xb3412e82af0142) (w 0x353a138c4c50aca 0x7a42368737165a 0xabc2b28c250c16 0x1c7c15d800f070e))) (q (q (w 0x9c612e800f04e2 0x166a15dc00f0575 0x159412e82af0e3e 0x1a6c3cf42cd8576) (w 0xc43c2870f0fda 0x20ec170868d0bc6 0x182c38f8a1f119a 0x26e40428365001e)) (q (w 0x30942e0825d0206 0x159416683f9070e 0xabc138842b0576 0x306a018c0a105aa) (w 0x28cc2ee856f1036 0x159461280310c16 0x28416a82710576 0x1602018c387055e)))) (q (q (q (w 0x2841538103079e 0x1f146de812b035a 0xabc50f883b0062 0xe3c0b6400f801e) (w 0x7a458840318156 0x3a6c572887c8207 0x1d1c1158b7c82db 0x26ec0f4c7330ec6)) (q (w 0xef2115c3d901b6 0xc8a0f4c3d903d2 0xfc4115425d95ca 0xc1400780a107da) (w 0x3a6a115c0e70c22 0x136405084ef04ba 0xabe32889d884e3 0x136400780a10646))) (q (q (w 0x162c2068c4e8577 0x1c9c63b8041099a 0x6441687211312 0x182c56b800f0206) (w 0x36c11582bb01ce 0x4a081c12b18da 0x4a15dc445090e 0x105c1e280431992)) (q (w 0x1d8c13882bb081e 0x8ac06d810310fa 0x4ac308830501ce 0xd945d0410398da) (w 0x2843cb866d010a 0xfc44178bd9001e 0x182c25580e70776 0xc1443e880701b6))))) (q (q (q (q (w 0x129a115cad70c22 0xc8a025c0410096 0x48c138c6b50ca2 0x6400780a101ea) (w 0x199458542bb801e 0x19443a480850a96 0x2846be86b50d7a 0x274c41642cd801e)) (q (w 0x315c15d87cd059a 0x2b5c23c82cf01ca 0xc8a15dc6110c16 0x28441682cd9a4e) (w 0xb3400c42e1801e 0x2b5c00780a105c2 0x9c46e842cd8b82 0xb34412879110f6))) (q (q (w 0x10402189890b16 0xaec42e8bd7082e 0xc1456b800f0142 0x2a12115c22b0c22) (w 0x36c1158271877e 0x2b5c30883050766 0x7a2115c0a105aa 0xecc11583ed07e2)) (q (w 0xc14636810301b6 0x3c05082d50c22 0x62081c12b15ae 0x161c25685dd0d1e) (w 0xef406a860b101e 0x3c3b18721077e 0x6606d80e715ae 0xb5400c80e704e1)))) (q (q (q (w 0x6606d8ad70142 0x22f206acad71c59 0x1ad457188791d66 0xf9419180f50ca2) (w 0xc1456b80a11a4a 0x212115c00f0c22 0x209441d8eb30cda 0x1844182860b0456)) (q (w 0x2840078d2507ca 0x6433580d515ae 0x18441b7860a81ab 0x354588822b8aca) (w 0x1594115858684e3 0x64138804f01aa 0x118c5a6401998da 0x4ac081801881ab))) (q (q (w 0x30c12280a28033 0x5b405040a38192 0x5b666f891e8207 0x8ae28584dd1859) (w 0x23343ed8bc710f5 0x9c63878d12848b 0x17c0948aab1029 0x40c15782448577)) (q (w 0x3d42888914859b 0x385c43e42e1848a 0xfb406c82e1060b 0x3c050801907b2) (w 0x26e40428c73143e 0x1624103812c86df 0x31cc189836f0b0a 0x3c08e80a105aa))))))) (q (q (q (q (q (q (w 0x18443058019057a 0x305c0818084825b 0x12ac26c85e317da 0x7a403f83cd0832) (w 0x182c50f83ed07e2 0xb546398313025a 0x184400c82bd0142 0x39620f4c00f023a)) (q (w 0x16240f082071982 0x31cc18981e91a6a 0x47405082d5025a 0x184400c82bd001e) (w 0x105c103811e825b 0xb5423884650b16 0x28400c82bd023a 0xfb425c8611001e))) (q (q (w 0x47c2988df8823f 0x225208fc3ed0972 0x184405082d518e6 0xaf4007811d0c16) (w 0x3441dd41e98032 0x81e2558c3709ae 0x28426c84f10599 0x21ea166ca1f001e)) (q (w 0x28451f810305f6 0x40e00c8a1f001e 0x13941228eb30fa5 0x142406c8103060a) (w 0x12ac61b82070776 0x3c0508019059a 0x7a46398323143e 0x47c0d286031bf2)))) (q (q (q (w 0x121c6f74103825a 0x31cc18983e91992 0x3c08e80a105aa 0x40c3088019057a) (w 0x222437883228207 0x3a6c46680f518e6 0x284096811f0206 0x40e50f8019001e)) (q (w 0xf641f682e10645 0x47e25583310a02 0x287c74d800f0142 0x4b66398103078a) (w 0x3c05083c5023d 0x47e6398103143e 0x69630b8cd71939 0xf1425584d904b9))) (q (q (w 0x28408f8bf110fa 0x1f52081c12d0206 0x3c08e80a105aa 0x31cc0818019057a) (w 0x31cc43c410398da 0x1afc18f89f8823f 0x3b4078801d000a 0x4a409189e9029e)) (q (w 0x139437486bb136a 0xa9c16a83b10582 0x1600780190142 0x26e40428c730609) (w 0x4b600c80a118da 0x31cc0428e171111 0x6409680051372 0x1baa002ca1f0142))))) (q (q (q (q (w 0x1a1453f412d89a6 0x19ac39941e982ee 0x4b63e9812d01b2 0x298c05083650645) (w 0x1405082a7025a 0x3212096cc730032 0x39ea103c99f0ef6 0x20fc04242458c2e)) (q (w 0x233461285c1048a 0x230408180a1143e 0x21ea122c12d18da 0x916096824518e6) (w 0x356c1898c671bf1 0x19b407e83810a76 0x30142e48bb115ea 0x47405082d50f4a))) (q (q (w 0x200c00c82bd001e 0x3f60968c6d1182 0x21ec0f4830d08ed 0x6407e80851c2e) (w 0x143ed88030142 0x9144618103115e 0x25c46424005825a 0x342a096c63301fb)) (q (w 0x1ad448e82db04b6 0xa9c00189210246 0x7a66dd82c08007 0x1a144b081cf1075) (w 0x26e404286f11112 0x6474d88bd11f2 0x1407a8103143e 0x21e20e7c0a1001e)))) (q (q (q (w 0x40c35a8c731476 0x194400780050142 0x3c0e780051d66 0x1bcc0ea42458142) (w 0x3d402f8059076e 0x96e6b5863283ab 0x3d42bb81d50249 0x1b3c36b86b50a22)) (q (w 0x1dbc371825b0d42 0xdac15386170ca2 0x220c43c8e7706d2 0x641228c731d66) (w 0x14081800f0142 0x31b446a4103839e 0x18cc21f8a5483ab 0x145c12c89231406))) (q (q (w 0x214c0d286ef0a2a 0xec443e8bc9193e 0x31cc30b80f505aa 0x140e781d518da) (w 0x15dc050800f0032 0x22c2002c0850206 0x26e4002400f98da 0x66183812a800b)) (q (w 0x29ca042c99d0f59 0x44425d40a18c2e 0x4461b28e488207 0x124c1e38891176d) (w 0x188c2778036834b 0x73e1a0812a806f 0x12aa0eac3250c59 0x244c255424587ae)))))) (q (q (q (q (q (w 0xb3669583fc84bb 0xb864d78d7d0f51 0xbee0c382a10e39 0x3392182c88f0255) (w 0xf9c0b943078a76 0xeb442f83a882e7 0x3040228ce2863f 0xc8e43680991392)) (q (w 0x9e2192c5c1151d 0x125c4ef43319b02 0x1744649865c8683 0xe1e29c8b1886df) (w 0x12ac69783d11061 0x295432584d90596 0x20cc41387790f0a 0x374c1b08617000a))) (q (q (w 0x208c08c84bb0a12 0xe3e63988251c2e 0x8a45db862d1039 0xa9417781ed1a3e) (w 0x1a9416382c1034e 0x14246e9835d071e 0x208c08c84bd0976 0x109421080051c2e)) (q (w 0x209441d89b9107a 0x2adc71741ed98e6 0x45c2728c2306ba 0x14240728c1f0f9a) (w 0x185c00284211a12 0x209409589b9107a 0x274c60e438f98e6 0x7b4095838f01ce)))) (q (q (q (w 0x7403341ed9076 0x48c09480cd007a 0x1af436489e9029e 0x1a7417a899880cf) (w 0x48c5d7882301d6 0x1c3456089831afa 0x2eba1c7c82d0e12 0x10244db87490a1e)) (q (w 0xd7c170822b0d7a 0x95c3d8882301ea 0xe3c1cb839d06ba 0x307c3d487cd09ca) (w 0x20d441389af01ca 0x4ac4168c73104a 0x7b4219883b0457 0xea626d884285c3))) (q (q (w 0x1a4a1d9c50f1095 0x3cc0778cfb003a 0x48c0948baf13d2 0x19bc35b8741136a) (w 0x2c0a00ec4e515a6 0x20ac02d878b0912 0xede4138e7f0d26 0x1e2c04d81751665)) (q (w 0x33ec2a48479016e 0x20d44138275076e 0x3bc01d84250866 0x24242ce43cf80a6) (w 0xb1c26d85ff003e 0x273c4918ad30582 0xf5e38287071236 0xb046d182a90dad))))) (q (q (q (q (w 0xf3c1db87490d4a 0xe5c1ce827504ae 0x1094002883307ae 0x31cc412801d0f9a) (w 0xec41388350866 0x95c74643b781de 0xe5c1ce85ff0552 0x1c3416086a709b6)) (q (w 0x1aec4e78ad31236 0x4a21e7c6b70d6a 0x1c841e78123076e 0x743e680e301b2) (w 0x144198835104e 0xede63988250866 0x142c287823703f9 0x2ebc4f4814f04ae))) (q (q (w 0x1d044da8397073a 0x1394569866f0e0e 0x7f406e87cc83fb 0x20942198835104e) (w 0x20b41db87a918e6 0x7b60f6883b05c2 0x26d42a5843b02a5 0x7f4569866f0e82)) (q (w 0x26bc06e87cd09ca 0x209441d8835104e 0x14c46aa41fd98e6 0x31bc085823798c2) (w 0x7b40fe882d0ff6 0x8de11b84ba83fb 0x307c41181110255 0x8dc07581170232)))) (q (q (q (w 0x20f211bcc73104a 0x8de0f682371372 0xe5c1ae866d1d4d 0x31cc412812b071e) (w 0x1de2170ca090f9a 0x21347018bad00ce 0x106c033c7070e82 0x1394170801d15a6)) (q (w 0x209c2618a090f9a 0x31cc4168825106a 0x2b4c20e806685c3 0x5ba00ec4e5003a) (w 0x208a033c17102aa 0x19c1ae838d0b3e 0x38c06c87210162 0x20d4413801d0f9a))) (q (q (w 0xcba0aac53b08aa 0xd740b881490cda 0x1f34058838f072e 0x4ac0728c1f01b6) (w 0xb846aa853b02aa 0x2c6639882d104a 0x54c2a5843b0455 0x20d441384e5003a)) (q (w 0x255c639882d104a 0x7635e87490d6e 0x1adc1e784e115a5 0x106c00e87cc81b7) (w 0x36c095822b01ca 0x144198835104e 0x76639882d104a 0x8ac55b84e1049d)))))))) (q (q (q (q (q (q (w 0x1a9a072c6170256 0xc3a0aac2390f02 0xb2c34b83e1003e 0xe740aa8d1b136e) (w 0xd9c26d84e107ae 0x39429e86e506c2 0x208c41e869d0c2e 0x3d407980ef0162)) (q (w 0x74091812901d6 0x20cc41a8827105a 0x8dc6398825000a 0x7b441d81fd0f52) (w 0x10ac2978be8803b 0x3961e781288163 0x95c3538de90581 0x29020aac397073a))) (q (q (w 0x28420f6c61909b6 0x120452b41fd97ba 0x19b4628422b8b52 0x297c2fe8a62846f) (w 0x1adc4e7876c849f 0xb861c68ea68597 0x852197c67f118d 0x4aa1c7c211059e)) (q (w 0xc2409541b5836a 0xb4e169812a8613 0x3a217ac2f50255 0x39c09540e9857a) (w 0xb3e167812a81cf 0x4aa181c3030255 0xac409542f385e6 0xace159812a8563)))) (q (q (q (w 0x4aa19dc33b0255 0x6fc09541bb8376 0xc6e15e831a837f 0xc4a18bc2bd062d) (w 0xaf418a4313857a 0x70e15e81c2862b 0x7220e3c2bd038d 0xaf41aa41c9857a)) (q (w 0xb46168812a86ab 0x4aa1a7c34f0255 0x2a5c095434d869a 0xf3e558812a876f) (w 0x4aa1ebc7710255 0x28dc09543f9921e 0xd6615e8358881b 0x4aa20dcb850255))) (q (q (w 0x1fcc095441d970e 0x113e3fe812a884b 0x4aa238cca90255 0x26ec09544779592) (w 0x122615e8cf48903 0x4aa19cc3390255 0x356409544a799ee 0xfe15e803e898b)) (q (w 0x4aa269c2bd1881 0x2abc095453d8ae6 0xcce199812a8aa3 0x1f822b9c2bd17e9) (w 0xaf46464583857a 0x7060e0812a8b37 0x1d422cec2bd18d1 0x3aa409542bd857a))))) (q (q (q (q (w 0x16f675a812a8b3f 0x4aa0e2c1c50255 0x6bc09545d995ee 0x4ae1c7812a835f) (w 0x14621c7c4990195 0x43c3a3451988be 0x185c4fc410f822a 0x1876383839c822b)) (q (w 0x27f2326ce8f0e75 0x19ea328c4e5124a 0x2b04354465781c6 0x199638287091236) (w 0x144437c8a9d13ca 0x1a4a26ec4e309ba 0xd8436b80570806 0xe5c5ab839b1c22))) (q (q (w 0x144426e8eb91d4a 0x271421b8b5280af 0x1af475289470e92 0x13761cd8b570d6a) (w 0xd742c887c911dd 0x136462688e5072e 0x240c5d789010a8a 0x3a1c35e84dd0e92)) (q (w 0x100c45188f50cca 0x138e2fd8cc289bb 0x17864e789230bc1 0xe5c1ae86711459) (w 0x240c30a85e10e0e 0x18e427288d90c2e 0x17f416086a50ef2 0x38c06c84228bf7)))) (q (q (q (w 0x19ae63688a48ccb 0x12ec33dcc370b35 0x252c57e80128d0f 0x358400b468d87de) (w 0x33e65f80cf1296 0x1a1c64580e70cd5 0x1a3234ec0cf0a4e 0x1e9c25583bb0216)) (q (w 0x32fc08e80df01ae 0x1a7424d878c8d1b 0x303475d468d8d1a 0x205c1f384a90822) (w 0x31b424d80cf0d1a 0x13ac27a84310a46 0x5e427e40cf8d1a 0x211412384b487cf))) (q (q (w 0x196a123c9471236 0x317a218c6270a5e 0x33c55082271902 0x13f6067887c844f) (w 0x33a2346c9b9119d 0x1b1c3ca849f1956 0x70c16389cf0e0e 0xb1a34ec82d034e)) (q (w 0x1de41ce86a503f6 0x233456986390e0e 0xf2c2ba85a70c7a 0xd434e41fb89b2) (w 0x182c416800503f6 0x22e234ec3cb0956 0x136431e88cd0696 0x15d430585a70956)))))) (q (q (q (q (q (w 0x184417a82cf10c6 0x7ec25546a98796 0x37c20fdc3cb0c16 0x1de441686a5133a) (w 0x31cc43d863903f6 0x12ac26c863d119a 0xf2c2ba860b0b4e 0x167422289aa83f7)) (q (w 0x82c6c98419082a 0x1a743088005064e 0x7ec1e58c7310f6 0x21ec35483cb0956) (w 0x145f141fb98e6 0x2ee4653459d905a 0x164c34e88ae8c7b 0x14462859d1186))) (q (q (w 0x16764168c7310f6 0x1a7646280051195 0x2602354c1bb0ae9 0xc7e33f831f068e) (w 0x183a193c3271195 0x167446543478cee 0x2d5c5fd4327864e 0x232a2cec3970736)) (q (w 0xcca193c3270b7e 0x11142834333830a 0x1b3e2728ad28d7f 0x106420780710779) (w 0x105404385728da7 0x35c69183bd077e 0x15ce06f83cb01c2 0x1844370c12f0599)))) (q (q (q (w 0x4c26884cd1912 0x37c3698487088a 0xfbc6158d2301ae 0x1bae1e58071082a) (w 0x5c4443835d049d 0x1f8c46c86e112a6 0x13402486eb1202 0x133426884ef07de)) (q (w 0x1c40098c89082a 0x111406e80e10ae6 0x1b4c243849b1856 0x348c1e580d701be) (w 0x5c6525850680e3 0x1f8c2b9c5111275 0x182c48189010da7 0x1b862ef85e70cb6))) (q (q (w 0xbac3e18e5f10dd 0x69c10582030c22 0x14c03886e118b2 0x7ee0fd88ca8407) (w 0x2374370cae510c9 0x31cc4dc899d10fa 0x7ec10188d911b6 0x166c06984bf0936)) (q (w 0x133c01480e90112 0x121c0b884cd09de 0x103c222849b093e 0x136403883cb082a) (w 0x2c946b981708407 0x5a2375c8750796 0x1a2457845538aa6 0x15740c98cba8de3))))) (q (q (q (w 0x1c41e58bf70de2 0x1bc634487730936 0x2fe2ae80bf0bed 0x21ba379c2090385) (w 0x240c30b812d0232 0x179c30584311202 0x15d425d85a70bbe 0xa401a82410832)) (q (w 0x166c25d471d8796 0x332a38ec0710e3a 0x4ca38fcbb7034e 0x141c5db871f0a72) (w 0x1c7e06786eb099a 0x184431b81a50385 0x23620d2cbb71372 0x69448087e30e3e))) (q (q (w 0x1afc5db84190056 0x1bac38e84cd0a0e 0x80c1e580cf07da 0x108439b83fc8057) (w 0x1de42d38638834b 0xb1c10486a50be6 0xa42368ce90386 0xf2c6c983fd0816)) (w 0x69c015820309b2 0x2099202 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17614339893547377029035551396523589651),(2,2040039),(6,119860593524869),(7,136902620217416),(9,119860593524871),(11,119860593524883),(12,136901614182452),(14,1135044006570106920),(16,1459208065542299657),(18,15680038727219794739205),(19,515044718533180521813973803150),(21,69219157602202531147071541),(22,114362699792517),(23,8117414157133615939717),(24,9408839372927153684625),(27,9335052420824188600454),(31,1139537709519003701),(35,510088727061914898414886371472),(37,8523377657286786998407),(40,7305658333200229924999),(43,21103644608692004916113431087076843545),(49,3579091732649990103057),(51,999903581418209422),(56,15369576601),(66,1121489226148790296),(72,1207024624592855044),(79,8117504253867792375965),(80,572025879401078832),(81,515044717463179285298995593348),(82,1216014784571498502),(84,71938096854073946101915783),(88,1148544363515273416),(89,8523413693230765957263),(95,77380034118947328836640905),(99,7674638256168252833927),(103,15101255881),(106,127008761323727),(109,5699666615676275420161756730236981),(112,1253428),(114,170158797820741757707687475590031625887752),(115,1089588),(116,702645114552483893),(125,25994340335139282386731012),(126,25568927797),(129,14899929235),(135,963870935705747542),(136,571992890495377430),(137,968375087236694163),(138,4686035998005518549021),(143,136902620020800),(149,792726454290939956),(150,563017030878814261),(153,17047003262),(160,66195809909387146512580765),(170,6491133676272589314955955927523381),(171,3579082721601907925009),(173,66497856833787026402918545),(174,7674638251220450508936),(182,549710364510703034978351128584),(184,69219268309697920373457052),(185,118211393167513),(198,7674714813513627435144),(203,421967749017621098016838501415330152333316),(204,1153060607593250989),(205,139103322087600),(206,5192923323297210287021769358491793),(209,968363538605678655),(210,8449572668792664285318),(215,76473265994285508910686260),(217,140753327489105),(218,95119098552372),(221,125905424130100),(223,125905692565556),(224,127008962437172),(225,774711505958502453),(226,9334921797192064974900),(227,1026913085091250229),(228,1026915284114505781),(231,106115556941876),(234,1144052860663316669),(241,169332105977901),(243,1071983718196174983),(244,238718269719232520),(245,136901412487222),(246,68725987065947),(247,1035923583082487942),(248,1035927981531652230),(250,15975173135896802664489),(251,7181353014),(252,16711606425),(253,125908444323926),(254,38387195225429859092668478),(255,548888),(257,69219157539150487096442933),(258,1148557006153949346),(259,4686022485558174343221),(260,41875712474328192839549120115901513781),(268,136899399221272),(270,17614096561584327188257083269163991089),(271,38085074311363111413989420),(273,1135012671562997812),(275,139103322169532),(277,4612140935322240917521),(279,93096733982828800314474549),(280,102266259734690),(283,140204444344510),(288,981895232839811205),(289,105016045478050),(290,1026941675346919556),(291,124830113842981351662739478),(295,4612122903329531928605),(298,38388006918185803495940137),(301,114859316620756203868667949),(302,125908847116494),(303,9408852908468268966048),(304,1720444885033271343),(305,77078282337941328869294242),(306,77078245336349749439611014),(307,1148557008704413871),(309,72241213829253783685759111),(310,2150098843603716459575852614696964),(311,1148557008100360354),(312,29059702849),(316,7708107968795103873711117114556481),(320,3568500365629886830938179284745815317526233092),(322,792374722761754633654877200409),(324,66498041319243261519470732),(325,1139536612759576738),(326,102266460979345),(330,1148544913472233662),(342,35738087776278),(343,69820151992639304294129689),(344,12282388532),(345,12550823988),(348,1144051203006005272),(349,3726571094802541256709),(350,85772108619829),(356,12987079838376689066064),(357,84930949992571175753334790),(358,69521425946093487897444506),(359,12416491572),(360,12684927028),(361,846777896962129972),(363,1396149973036736550),(367,23689863218),(368,140754602909879),(376,106115288719412),(377,101717107875892),(378,136901614297140),(381,7674768878700193783944),(385,106115288604724),(386,846777896961876020),(387,9408771827179080302737),(388,136901614051380),(391,314474552969070140199497277476),(393,7084382990302365024309),(394,9150449853405433495605),(395,9150418326557834805301),(396,1148544912331382946),(397,9150449853404493840437),(399,1139516820946174112),(400,15975429841075831193626),(401,569512871704852527901645709457),(402,114361021358189),(403,14362550358),(404,68009715035036669172654216),(405,2555846072995808093765112258986025),(406,15168135323),(407,139102986444973),(408,7708107968795214563182758626607169),(409,1013416031379800116),(410,869298643609600157),(411,76473265890690621108625570),(412,9408623198495906701364),(413,139100906020916),(414,1139514621251829917),(415,9408839382824301903924),(416,139103322226893),(417,139101174472756),(419,139104932274228),(421,176480005750876),(422,139100905906228),(423,139100905775156),(424,21543067673),(425,1139548711078707401),(426,1135012671898484789),(427,9408974489714014150812),(428,1135011021691519029),(429,391847256133115929),(439,9445881521099062771887),(440,1013431975439507609),(441,106115691282594),(442,1148524020670759074),(443,8523265057949247488175),(451,1153061706769203362),(453,1148522920622260386),(455,7563957791725995524232),(456,8032705750616561405194426137460765),(458,15237582629114357489719),(461,1441221704109383721),(465,124830114095222515898785879),(468,563003285842878534),(471,633901772789642016570379354272),(472,1491011),(473,1585320400987480137),(474,3579091739247999762454),(475,846777897297674292),(476,1153061706232570032),(477,887298196832829572),(478,896305396087570564),(479,124804368744580),(481,1648378493358686254),(484,936861435924906117),(487,1121499673590530100),(489,1540284404982276118),(491,140754199961652),(495,423386198627786759),(497,262474421489161483201370275844),(498,139103523373224),(499,1153045214564819101),(507,1148539963723497629),(508,1148524020133707828),(509,1035941177416278150),(510,1035945575865442438),(512,572025878461554750),(513,51682885181459),(514,16711606324),(516,1265580220942393389),(518,1139514621251829812),(525,140204712501300),(526,9445602263833748308020),(527,15053020595190753755202),(529,923326993851793540),(530,9408708773485896532020),(531,1117003217700716560),(532,932334193106534532),(534,1148556458747240655),(535,986377388634980484),(536,1153061708313092311),(539,193520556818509),(540,114860939934234693262360653),(544,8486470657789723353222),(545,125909249695949),(547,11807303351597028229165),(548,16711688345),(551,9408978994413287260212),(553,29319919527919614859599897),(555,1135044007576961048),(564,62569032400989367489888392),(568,9408636703796895031348),(569,932349587209011350),(570,75864707303714712369528861),(571,1153060607593127988),(576,109412279697460),(578,262470492148165809933201719312),(580,864795044049289269),(582,77379554490089513927573649),(584,1153045213423935648),(586,14647106643980540108804),(595,1031427681043161140),(599,139103120875677),(603,15237433991083321770006),(610,9408979012007419461684),(611,38388006945224995929514064),(612,631405037375556232685008658455),(613,129661795582611912733114394),(617,1139537705760907317),(622,8052730660229118212312928069328921),(625,563003286044172317),(638,968384433688936512),(642,77380661434337277001351325),(652,274854728797776962301364633666),(653,311992929939422362203222278210),(670,77380587570812985120686132),(673,8191223667918795579534),(680,9445872497402972487732),(681,77681785944993717420212366),(682,1153060607929049303),(691,15436906723),(697,572025878663061533),(702,38387195238940657437827097),(704,292768064196722724),(705,64987142326144359939711029),(710,140202833838225),(717,702645114888028213),(718,6490685541978368007296442444554281),(719,828762947891413044),(720,9298167939326604247193),(721,436900847075991600),(722,328798510147510297),(726,1148544912465666193),(734,138546787024920),(735,16711360564),(739,140202162593927),(747,1148555359436914863),(748,127008962355252),(749,1144045712428351662),(752,229256563884085),(758,4686035998007800373303),(765,74958013056127568376668189),(768,140753327743152),(775,140754199715892),(782,27917819952),(790,1144052860663316666),(795,9371981930072179581093),(797,20670013493),(798,4516380041379105864276142906669658923491246124),(806,515044718680813022298317660212),(807,115465919361883271307444302),(808,4686035998008270258205),(809,12986944728738600427593),(810,1157563659545428159),(811,16644284550),(818,112710814769286),(820,140204712927415),(821,123704857116804),(823,235303877705781),(826,1153061709118496958),(828,123708817023136),(829,990877690130260021),(835,8191345278853032640565),(838,136903559987286),(839,15839568035),(840,140203706269883),(841,1787965337157812228),(842,122105418783589787157012497),(843,1823994134176776196),(844,1842008532686258180),(845,936832844864520327),(846,14362132566),(847,28253036552),(848,1769972931565568044),(849,572025878327337022),(850,3547445),(851,1441321209911746605),(852,1062975419295539252),(853,11437445226701668032534),(854,3318029),(855,3350799),(856,3481873),(857,1396149973036507155),(860,77682302390743850795761800),(861,3514649),(862,3547417),(864,3318043),(865,2629917),(866,414360306131902490),(867,175926222856209),(868,3547421),(869,421971238626495623837783361260723659489286),(870,15385147558008279416877),(871,1878069770600226845),(872,1148544911525994658),(873,9150287691929185165399),(874,14352044320389790793794),(875,1783483730447679532),(876,14499618272979467206722),(877,1819512527466643500),(878,1842030525603495980),(879,32038674262801896899411984),(880,67706561085287942656327745),(882,572025878663102551),(883,391842307055493139),(886,436896997912944662),(888,569521637376446577977679421574),(889,6530922111947993284661),(890,3547447),(891,307041169708493860410606764060),(892,14942340130748496445506),(893,3187007),(895,122060220711095),(896,3350847),(897,71946615422695656987404639681611186180),(903,3547457),(904,3252549),(905,127008492937351),(906,127008023109798),(907,3318109),(908,3449161),(909,15385134050510213914643),(913,1026900988382969956),(914,900800198816596040),(915,127008492937417),(916,137454121574547),(918,4612122919274463797284),(919,3514711),(921,864771401797632064),(924,1134987379439861884),(925,869298643609600052),(926,1143994578694602878),(930,2398355982998929981462),(931,963850593599782998),(933,3416421),(934,3449189),(935,3383655),(937,32947139744644019507281964),(940,819735405523927094),(941,8276168942867201505423600160178242),(942,1035908187637710950),(943,7563957791726800871560),(944,684627416702812184),(945,1008886589873487968),(946,8032705751221024314995693410861085),(947,69822587354720235020370070),(948,1139516821281816738),(949,140754468692168),(950,93091199274969922682601478),(958,136354073264332),(963,1204276),(964,88514981232656),(973,123709756670112),(979,1335320),(985,1116993323170717828),(997,38388006882169101574660118),(999,122060556394658),(1003,30240126738454),(1011,140202833838287),(1013,15053034108739421585474),(1019,1153052361860325581),(1020,77075810226508334890238102),(1024,9150490364358582894632),(1032,7342659925882862485639),(1033,140203236532443),(1034,1387164214124494853),(1036,139103590686889),(1040,175930383802423),(1044,1153045214430683343),(1051,47832447229977),(1056,1071971074282225837),(1059,123709823721665),(1060,7674624745370176069774),(1063,1035945575529382021),(1064,1035927981531652233),(1067,140202833739933),(1068,96721740135360661652807745),(1078,126457260597391),(1083,1139516820879065241),(1090,14647975842557651771417),(1099,1153061709319749815),(1101,14647012062339038109700),(1103,1720444883154198590),(1104,9408978992213727133853),(1106,136349240836228),(1107,8486502191234996043910),(1108,139102919516317),(1109,122060220588185),(1110,968380035106267314),(1131,1139534415682830481),(1137,169328750534692),(1142,14093884496543895789647),(1147,1139541562978214096),(1151,12618144960200965808201),(1155,12618036868861838114889),(1157,2892057),(1158,3579091739247060000793),(1160,1720444885033271358),(1161,125908712800453),(1162,423386198426460182),(1163,3468379737509561810952),(1164,140202162659535),(1165,3383639),(1166,3383607),(1168,279253417023709206),(1169,3416445),(1171,1589839396126687324),(1172,136352864460901),(1173,4612235513113774637133),(1176,130857387319462),(1177,9150584977888203546665),(1178,14906410433264178700332),(1179,1117010918779699332),(1180,2150098845719447346883892655210500),(1181,572025878663118877),(1182,1540282755446104086),(1183,8412152194057900466201),(1185,17114833101),(1186,14899929241),(1187,3383679),(1188,9445795929614452318384),(1190,20670210101),(1191,539799287857172058024212349070),(1192,101715093749800),(1193,869295893421146248),(1194,55616233081574214498517032),(1195,3416349),(1196,2892061),(1197,136350247157824),(1198,4612235513111626752041),(1199,1153045214564942025),(1201,140753461944496),(1202,140204712886460),(1203,1008916274606768169),(1205,210562987049040),(1206,9445881510652762488994),(1207,8523251547150365147271),(1209,17114521750),(1210,1153061709118365889),(1211,936844940499099784),(1212,1148519072331514006),(1213,1148519072331612310),(1214,1139534965237014675),(1215,3579091739247999860806),(1217,3514721),(1218,2892097),(1219,3726535066005522481193),(1220,127008023060630),(1221,101709120864280),(1222,15101255833),(1223,115465033918161135642271766),(1224,1720444885033402462),(1225,55011880739633654970171446),(1226,14765629641),(1227,9445881522749269713084),(1229,122060220735623),(1230,16711606441),(1235,77380403053827704187617437),(1236,1860020734655873062),(1238,945882303675396962261567692846),(1240,1153060608197492924),(1241,1153060608666992819),(1242,3514653),(1243,262470492037476332793191841836),(1244,2089209),(1246,7933005284632488460420),(1247,828762948696719423),(1248,1148524020201029785),(1249,8523364146487838040226),(1250,1585336894333083677),(1251,17114521753),(1253,112713432350856),(1254,860288146155643045),(1255,3416373),(1256,29140413784086),(1257,14430052487),(1258,9445881505702342918306),(1259,4685936901221664596009),(1261,9445881507354093674656),(1262,855771900198150286),(1264,140202833739929),(1266,14906410433264178700329),(1267,115465033918152339079282710),(1268,1279091020159754252),(1269,101166009729078),(1270,869295894495019144),(1273,20871389246),(1275,25568911410),(1277,1720444884026400827),(1278,1711437685778554909),(1279,169882936098908),(1280,563017029805056036),(1281,274854729019115366590001463342),(1282,1117010917370028164),(1283,1157563659545469103),(1284,17114554525),(1286,153941761531912),(1287,9298280511169976664088),(1288,27649384510),(1289,571992890495352870),(1290,1148554259388358860),(1291,124259512541331),(1292,42207532655818064223487422742362464392),(1293,628941247698974383220416757902),(1294,125909249630372),(1295,2072825),(1296,124259512311986),(1297,176480005865564),(1298,12618960106785448968245),(1299,112713432334472),(1300,13758963848),(1301,37783433305389451108974621),(1303,60150848751903525773131908),(1306,2576140869556192473976843096408108),(1308,1071983720276615343),(1311,4686035996358868475959),(1312,563017030140936284),(1313,563017030140919888),(1314,169328482099236),(1316,76473265944715673285705885),(1318,154487557955610),(1321,15237582613718174720022),(1322,208915733127260),(1323,563009333559525456),(1324,1153061707440578750),(1325,23689961534),(1326,436900847075991614),(1327,4612235510912603635741),(1328,1153045214095057056),(1330,9445804942310728138925),(1331,140753461969069),(1332,114859759716414395868110913),(1335,1148555905367113890),(1336,563017030878896190),(1339,16711688375),(1340,1153045214095073440),(1341,139104865722574),(1342,828750302635278469),(1344,16711950520),(1345,1148544911525945506),(1347,5192920850138506127530136230445213),(1348,9408839379524223475862),(1349,1261030437330010129),(1350,945824577910268267328631742508),(1353,121509860581509),(1354,71939609054679745840750600),(1358,14610298737421724516418),(1359,9224227824150620070045),(1361,141303955308668),(1362,1540300897656692758),(1363,1148544913740849359),(1365,2531609),(1366,1148539963723579554),(1369,154487894016080),(1370,436899746758729736),(1372,77380071066480321991770272),(1373,1720444882952634419),(1375,140203706245310),(1376,3449113),(1377,2629913),(1378,122414069741461539647537158),(1379,140204712960188),(1383,1040435979809603719),(1385,229256563753013),(1388,8032705751221024315005589015511069),(1390,125909249327237),(1391,15237402456538739040278),(1392,292760365736050696),(1393,1261048030589820950),(1394,572025878327337015),(1395,1148555359906676919),(1396,292768064330965030),(1397,2072739),(1398,194072191664181),(1399,1157563659410440256),(1401,15348952195426020982809),(1405,38386973832963681820270614),(1407,62870636617056572025143429),(1408,67102135271651103778979985),(1411,8301827554674377588872),(1414,7932987261437885997188),(1417,1720444885033402430),(1418,9445881505702812680354),(1419,391848905870336025),(1421,17614238560735380225243086713983975468),(1422,1004420928095387712),(1423,136349240819719),(1424,1148554258851373191),(1425,9445881522749135503548),(1426,16980222153),(1427,136354408882380),(1428,1139547059596632247),(1433,7674566190327542120583),(1434,136354877710377),(1435,25503432811),(1436,8781663611061588770958),(1438,208915598639163),(1439,74961075566961964667256977),(1440,136353871487108),(1441,14094753694022032171055),(1442,14430027959),(1443,140204712845519),(1444,15101255863),(1445,1148544912532709552),(1447,9334957830937624461457),(1448,210015244607582),(1450,77380661366792630117408930),(1451,175926222889001),(1452,175930383802427),(1453,108312969494662),(1454,3800421132487480254486),(1456,1148555359436914878),(1457,140203236311206),(1458,968378385771675814),(1459,15089828501747556081668),(1460,140204712624301),(1461,1153045214430617760),(1463,127008023109777),(1464,8043748802220925706402),(1465,1139531664957227170),(1466,269902968788186869195566759980),(1467,4095636594410358423596),(1468,1062975421309206734),(1469,1117014767808471172),(1471,572024229194113086),(1472,14905446628855839596585),(1476,4259615217133407014786686390476987362814967852),(1477,18858123326),(1479,1153027620231151761),(1480,15369781381),(1481,1148548762098712766),(1482,118210990366855),(1484,25703227454),(1485,136352864444457),(1489,136354073288905),(1490,77380587633839737316589620),(1493,16980385952),(1494,1585335794821341201),(1495,1585335794821480477),(1498,9445881514501657575622),(1499,125907840344228),(1501,119688342092277903713206338),(1502,106115355779234),(1503,4686035998006323953693),(1504,140752589643936),(1505,16711688244),(1506,436900846270357512),(1507,4686035998006323896349),(1509,4612172442925433020438),(1510,37782510824075525693349910),(1511,563009333223759920),(1513,14430101705),(1514,1153061709118161071),(1516,110514207334535),(1517,1035953271506206761),(1518,124826276812127629019258942),(1519,6493974569610130817159),(1520,3456759802610970293228846808983953707041439748),(1522,7674638256168252850309),(1523,175926222888977),(1527,1076486768202145926),(1529,1585320401457192977),(1531,1035950524204638342),(1532,1153060609606852828),(1534,4686035998008270110749),(1535,16980385945),(1536,16980582584),(1537,968374535467376775),(1539,1035946125218201734),(1540,905324690909896839),(1541,101165338599559),(1543,7932928701997742358663),(1544,4612122919274464075798),(1545,62870636653085369849487496),(1548,129757876101284),(1549,129757876101316),(1552,12618036868861838041110),(1557,15369732297),(1559,563003285842878486),(1560,1153045214564786336),(1562,137454457495730),(1563,1802373),(1565,123708548612232),(1566,1153061707239112879),(1567,968380035106021512),(1570,14315015698960621871108),(1571,127008761307337),(1572,1148544913740783817),(1573,1153061709118496990),(1576,140754602811582),(1577,1139548160517439645),(1578,15238595941778422685775),(1579,127008962584740),(1582,2576128491667288936085707345477676),(1584,14430101654),(1585,139101174251677),(1586,292768064330940438),(1590,2040033),(1591,14899929223),(1593,2040001),(1595,14429773959),(1596,7932928714643804045465),(1597,139103590695076),(1599,140203236565127),(1601,1261048029516054545),(1602,20669980725),(1603,114362968252614),(1607,9445881507354093740240),(1611,1712333),(1612,9445746397715199697049),(1613,1148518522240155798),(1616,16980582625),(1617,1860038328989663302),(1618,4685968444013859700798),(1619,58488567378209363114513462012817031212),(1621,8818579612809165349060),(1622,1387164214258737193),(1624,1040432681274671254),(1625,1010196854899879905402200621122),(1626,140754199961769),(1627,9445872497402972487837),(1628,15237433991081979469849),(1630,62266801009150399167463567),(1633,563017030140936221),(1636,127007486189734),(1637,4686035998005518434333),(1638,153934379556881),(1639,139103724937380),(1640,139104932864184),(1641,8781690611767021191318),(1645,1585335794821365789),(1646,1585320401322975249),(1647,122060220710935),(1648,77078319199902630703136940),(1650,8191286718314249896081),(1652,130855843766437),(1653,127001042673703),(1654,1035911483957256216),(1655,122060220588179),(1656,1387164214124494889),(1660,1040455773166313607),(1661,119687567288493311217205314),(1663,1022421581635739802),(1664,454892702174224392),(1665,1144051204818452534),(1666,208915598770235),(1667,828750302635253896),(1670,846844681832268992830538719254),(1671,123709823656081),(1674,9445881507351677558934),(1675,1013431975908999325),(1676,7932928714642595979400),(1677,14905541226988472623148),(1678,7932955736791659626649),(1680,140754199961753),(1681,15369576611),(1684,15237474523479968129046),(1686,140203236532407),(1687,1711436586065633325),(1688,169331569106985),(1689,169331569106989),(1691,1022421581300023446),(1692,9408708772937214402710),(1694,169328347815977),(1695,1035953273653952553),(1696,9445602263833815474336),(1697,140203236565190),(1698,139103590449316),(1699,1013423728363749521),(1700,855785096552431751),(1701,14905446628856175190060),(1704,1035947774888738918),(1705,127008022667399),(1707,140754602934447),(1709,140200551743650),(1710,1878069770264682532),(1714,105015642783906),(1715,869299743725289634),(1716,1022421581367271590),(1718,29140413784072),(1719,1144040757645844521),(1720,549700692219197857197966205078),(1721,16980336836),(1722,136351724003460),(1723,428359293447726618612752400430),(1724,136349710737540),(1725,127008761045158),(1726,153937466810393),(1727,136354543165644),(1728,208915598663771),(1729,140204377366732),(1730,1116984526607818884),(1731,1139548160047980764),(1732,153936527040529),(1733,31133418946813199999688726),(1734,172884213794315999365151217887529065201710),(1735,14093884496541143916583),(1736,1117023562760503398),(1737,8486466154740724072582),(1738,7674777876553801015432),(1740,140752589529248),(1741,37783433282871452972195881),(1742,1031446924644434117),(1743,1117016417277452492),(1744,1040432131183337622),(1746,1153051260737888432),(1747,35738288857096),(1748,106115221495971),(1749,1117024113858846924),(1750,1139536614907412644),(1751,8523220015354763034774),(1752,15237474527328594223126),(1753,423386197285609494),(1754,963883583378350223),(1755,136352864460841),(1756,136354743263273),(1757,169876224393224),(1759,837764099563708551),(1760,109413420802182),(1762,29139474259976),(1763,8818115691462561349724),(1765,9408979010358152020125),(1766,136354743509033),(1767,1153061706232332450),(1768,10330568524684251570193),(1769,572008834085142581),(1770,9445881522749135487159),(1771,1026930673116053545),(1772,7342227527531808079880),(1773,67102135271651103980306574),(1774,1117002668414541833),(1775,828762947488784520),(1776,1121496923267866760),(1777,9445872507300859060397),(1778,1139536614571647144),(1779,3579091732649990234137),(1781,1387137825644060713),(1782,936859236700463239),(1785,77380403053827703516528797),(1786,1022421581367271574),(1787,1144040757645615145),(1789,1855538575371026473),(1790,16711139452),(1793,1585320400316342301),(1794,17114456257),(1795,515045625780947561594479673489),(1797,936859236566245521),(1799,15090697708023262289945),(1800,153934379556869),(1803,69823350890549),(1804,114362699776135),(1805,17249050688),(1806,1148544913673683120),(1807,1026926275069476905),(1808,1144040764491153449),(1809,900819987944882217),(1810,38386973832963681350492185),(1811,1035953265466482729),(1812,126459138613289),(1813,136354743509065),(1816,1720444882952609847),(1817,140202833797270),(1818,1139516820946182196),(1819,569514685130579030131716055190),(1821,127008962633926),(1822,8412372896833289904169),(1824,2576128492272046993798201755557932),(1825,123709488177345),(1826,9335178530957926088861),(1827,67103315912816914985099409),(1828,292768064330965014),(1830,1144024264971444265),(1831,20771337599841348607198328976205774877),(1832,1585335794821341257),(1833,127008962699471),(1835,1135030266232430748),(1838,140202833797255),(1840,1144032512986611838),(1841,436899746288967697),(1842,14698602646),(1843,1144037465621446861),(1844,140202431144086),(1845,633883637795466583818462560413),(1846,1148536115432800413),(1847,936862535437025415),(1848,8191340761509778399374),(1849,75564874335441879278297245),(1850,1153027619828285597),(1852,1040457422702567571),(1853,572024230267854903),(1854,1040457422635385037),(1855,14647043593583743614985),(1856,9408879935014238273736),(1857,1148555359436914881),(1859,119996218165282677155110930),(1860,136354543149262),(1864,12987079838376689000521),(1866,14698602649),(1867,855785096552194183),(1868,1286196),(1869,138555176222816),(1870,16912449632),(1871,1135017065582485545),(1872,1135032458745274409),(1873,125909182669001),(1875,140754602909886),(1877,4612140932571649646633),(1878,140202833682585),(1879,14093884498192760496175),(1880,1148541614937571529),(1881,38388006895679900658098201),(1883,1002769214664167623753611198530),(1884,1445725305884565583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c42678dc11869 0x69410483e91d12 0x17ca0d2c02b0406 0x11b46c98ce90de6) (w 0x29ec01f8ba3006a 0xf2c0d28d730b5e 0xac46580710406 0x2845aa8902806b)) (q (w 0x2242d382750bd2 0x221c2a985f7017e 0xef4378859b01a2 0xa42378e5708da) (w 0x2fdc1fe89010816 0x315c6a285751b26 0x1c41e58d23006a 0x17ba01ac02b0406))) (q (q (w 0x31b472b85af0cee 0x364c1fe840b08da 0x80c0158035000a 0x12ac03882bd0796) (w 0x121c737402b8796 0x184c45240358026 0x127c2f380890416 0x10542078a1d0ada)) (q (w 0x348c06c83bd077e 0x1404278803500e2 0x3461e5802b1856 0x13c406880290481) (w 0xae1e5802b1856 0x126c0b840d19d32 0x108c214840f0956 0xac3c38d23077a)))) (q (q (q (w 0x38620b8c0d10796 0xf2c0b880350926 0xb3201ac02b01ce 0xdcc67f4171832a) (w 0x1c42f88171177a 0x1344751842b01a2 0x6fc2b28e19093e 0x10bc637857505a2)) (q (w 0x13343c38d2301ce 0xd41e5802b0956 0x1ad43a7857e81a3 0x20e44378d7d03a2) (w 0x1c40fd87c311de 0xb3c51780d10b82 0x15942b086070aea 0x348c073842f18de))) (q (q (w 0xac25584cd0f0e 0x3461ec80350796 0x240446c84c71205 0x169c2ef865b03f6) (w 0x13646b98ea301a2 0x31bc70c8479099e 0x1e1c69180e7085e 0xf2c01584ab099a)) (q (w 0x242c6be40d1806a 0x1f0c46c886f0a96 0xb3c517807103f6 0x3a8c06885e70aea) (w 0x181c70c847909b2 0x348c073842f18de 0xac25584cd0f0e 0x15d2068c0350796))))) (q (q (q (q (w 0x182c30885e7059e 0x1aa42f5812a82e3 0x5c4022804f01a2 0x348c073842f1c32) (w 0xf2c01580350f0e 0x4ae5598ccc81a3 0x20043e188d90f3a 0x1c40b880d1082a)) (q (w 0x11e425584d91d46 0xd42178e19093e 0xac3c38d2301ce 0x4ac3e140d18796) (w 0x184c46c879d1072 0x15b40dd82cf0bce 0x11e424f80d1143a 0x10bc25584d91c32))) (q (q (w 0x1e1c07380351d46 0x1c41e58d230056 0xd602688108057 0x1362d981bf0ae9) (w 0x2f52068c53b1725 0x7446c8412b8ce6 0x8741ce41718396 0x6965608e0e832b)) (q (w 0x273c0a68023058d 0x14444c7402392ae 0x345a0a6c9471236 0x60c2ab41bf8936) (w 0x80e3388a5883f7 0x1c0425880f506d9 0x826501875b094a 0x7210ecc6d1071)))) (q (q (q (w 0x8744178839143e 0x1d4c22f89fa803b 0x1164198421d96ea 0x2de05b839c8483) (w 0x2daa166c4f7108d 0xb4634084f7030a 0x232a198c52b0919 0x721e5c8bb1842)) (q (w 0x31cc45d430b8616 0x146a843e9859a 0xc34668440b8efa 0x13ec276840a8857) (w 0x206400e8de50b26 0x10ac3b5877c8817 0xb44340829d0336 0xfa420583e5059a))) (q (q (w 0x1df20cdc2d1059a 0x6466842cd8a3a 0x205c262890285a3 0xe5c1b284f705a2) (w 0x102e16887c287d3 0xfa43848ac11af9 0xb4444343e98816 0x232a1f4c19b07d2)) (q (w 0xb4607083e905a2 0x2ffc3e180f516b9 0x328429f84d311de 0xfa465088ca87d3) (w 0xffc1f242d185a2 0x16d42fa42d185a2 0x20404183e487d3 0x165467c801c87cb)))))) (q (q (q (q (q (w 0x251c6c782d68817 0x279216bc36b123a 0xc82215ce110d2e 0x21400e42a98552) (w 0xc86253801c810b 0x1d9222cc05d1b89 0x48c701805f1136 0x11b635d89830252)) (q (w 0x72246c17b19c9 0x6ec00e4217842e 0x40408588a48377 0x129e05388a48203) (w 0x1d12022c0450979 0x123c3be44b1839a 0x11c46098338898b 0x1c4468447192ee))) (q (q (w 0x13360be8c08898f 0x2182037c06f0039 0x18e2267c86700e2 0x386c3b544d189ca) (w 0x84e109801c89db 0x13ee27f84ef0025 0x17da283c9ed0039 0x17247408a8308c6)) (q (w 0x3a0a29dc6731a86 0x154e29a8aa70c06 0x161c1ec81cb1a19 0x34722b0c0f50b0a) (w 0xdc5b8457f85f2 0x1b7201bc3ef164a 0xe5c1ce836104f6 0xdd41d545e78736)))) (q (q (q (w 0xd4c32145eb8ce6 0x1394521435394f6 0x190e5c985868bdf 0x3a5c6bf809b1665) (w 0x29c4248d651602 0x72340c4a1102e 0x18844cb46a9933a 0x1bae3388c8e8d7f)) (q (w 0x7b212fc18504bd 0x385c3fa46f19b02 0x26e434280190e7a 0x26743ac860b0c22) (w 0x1d742c8801d0776 0x1c8c1dd8817000a 0x207c4dc88168de7 0x1c761868da88e03))) (q (q (w 0x1c7e30b836514e1 0x32d417f85e9041d 0x1c743fa871f0fe2 0x143ae8593003a) (w 0x1a3c39285a7102e 0x1ce41dd81a11a46 0xefc5ad86f318f6 0x1ce20d0c3bb0e02)) (q (w 0x31b43b143bb95d6 0x1bce63988a48d1f 0x108c39c8a1f0ef9 0xeee1dd8429085e) (w 0x502087c119021d 0x19c44ed4141845a 0x71671a81c4845b 0xbea214c4211cf9))))) (q (q (q (q (w 0x60c19842fb8932 0x4ae1bf812a8663 0x280a1bfc5970ea5 0x165c5ba45998b32) (w 0x1c761b28afa8e03 0x11a326c1cf0c99 0x185c5a140478706 0x2fe25080be8e3f)) (q (w 0x2a1a0cbc1ab032d 0xc4400e47218742 0x72391c6130623 0xa4400e428f851e) (w 0xa4e149801c8523 0x720dbc1b70039 0xa0c00e41b5836a 0xa6e14d801c8507))) (q (q (w 0x7214ec29d0039 0xc3400e42ff85fe 0xbde17b801c861b 0x72181c3030039) (w 0xa1c00e429f853e 0x206040801c850f 0x72043c0870039 0x1dc00e407b80f6)) (q (w 0x1ae035801c80ef 0x72039c0730039 0xbcc00e42fd85fa 0x75e0eb801c85e7) (w 0x720ecc1d90039 0x78400e41db83b6 0x77e0ef801c83c3 0x720dcc1b90039)))) (q (q (q (w 0x1fc00e41bd837a 0x806100801c80ff 0x72105c20b0039 0x6400e41dd83ba) (w 0x83e107801c8033 0x72106c20d0039 0x84400e4215842a 0x7be0f981ee803b)) (q (w 0x71a0e1c1f30385 0x7cc15141c783e6 0x2260f980888423 0xc5a151c1f30635) (w 0x7cc189431783e6 0x7ce0f983148627 0x2e22001c0ed0005 0x6ec2b843158b2e))) (q (q (w 0x359417f82e88637 0x29141528759021e 0x18cc3bc86a5057e 0xeec336873d0c2e) (w 0x169c256831b0c16 0x15c40d3856d049a 0x43e0d083bf114a 0x43c0e182cf0c21)) (q (w 0x22942b68571049a 0x70a087c1a1077e 0x9362b68571049a 0x21e215fc1df0b11) (w 0x1682038c87f00e2 0x80430842cf9502 0xc445404201914a 0xeec31781a10b42))))))) (q (q (q (q (q (q (w 0x22943d3842f0846 0x93471e4589823a 0xefc0d08309049b 0x162445280050eba) (w 0xeec31781a1059e 0x22943d3842f0846 0xef45a242cf823a 0x1a8c57281a30eb2)) (q (w 0x1cf434287330776 0x12ac26c89b90c16 0xef645281a38342 0x108e0ef82f705d9) (w 0x43e2b8819f021d 0xbb41d281d70669 0xbdc08c837913d6 0xbdc1d6419f85aa))) (q (q (w 0x24d22c4c29d0ae3 0xc34306459797ce 0x1bcc39945a18d0a 0x3acc4dc873c8de7) (w 0x1d8417f87590e6f 0x19ac3b186f3059e 0x18441de87470776 0x143ae824d077b)) (q (w 0x1db2126c3bf0342 0x2292335c39704ae 0x2fdc05f424d849a 0x1064655840f0112) (w 0x684540849b0032 0x1a0c002824d059e 0x31cc39b87328113 0x2fe16787610776)))) (q (q (q (w 0x1c942c980190c25 0x2fc3b186830112 0x12b4002875d049a 0x1d6412683d68113) (w 0x7bc10040bf8112 0x7541738229079e 0x10bc30486550c5a 0x2fc342866d0446)) (q (w 0x2243ac82b105ea 0x141dd862f077e 0x1842044c24d114a 0xef445240bf8032) (w 0xefc0d0810e83ab 0x1a3a087c0890e8e 0x1d8408781d5127e 0x9344528089059e))) (q (q (w 0xa7c0c48b068113 0xac750410f8126 0x49400f82c28313 0x6862d98c18803f) (w 0x31e20eac2f70a0d 0x1dc065420185fa 0x135a111c0950522 0x77404442c38c56)) (q (w 0xbd614f838e859f 0x22221c7c7d70f85 0x2cd21ddcc73143e 0xc0c1d343bd9312) (w 0x1ef42248880877f 0xa1c11843cf800a 0x386c4d843d78526 0x10660ef8214881f))))) (q (q (q (q (w 0xb3220bc087082d 0x2e5432b42cd8a46 0x135e3338504885f 0x14162d883d10ae9) (w 0x16c414e86890bf1 0x29c0f74507892e 0x31e14480c68c13 0x222144c0e31ae9)) (q (w 0x42668381350212 0x4260848e970111 0xbb209ac06f187d 0x38da315c1dd0236) (w 0x222316c4bd18c2 0xdec2b8468f81ae 0x1bce18886108ae3 0x72316c10d0c59))) (q (q (w 0x6f456e472584ea 0xaf41fd41bd8aca 0xc2c4aa43fb8842 0x300c61f473380de) (w 0xc2c09a473785f2 0x18de31b81c2826b 0x80410a82b507ad 0xf1c513420185fa)) (q (w 0x1ce633b8722878f 0x74062824b0391 0x2f6414f8049009e 0x301a027c007093e) (w 0x112062c005008a 0xd746e940458082 0xbac4e682148393 0x75c118424b85da)))) (q (q (q (w 0xe2c15a82ed0e7b 0xa4c10b47458ff2 0x25e415b82ce8e8f 0x36fc04442cf92f6) (w 0x5ac0b7813b027a 0x234c2c884c68277 0x1bcc4b386f3000a 0x131e46c800511a6)) (q (w 0x22221fc43f06fd 0x1ac5ef474f8f0e 0x92e12582128ea3 0x19023a9c1dd00e6) (w 0x177e2ef85cd0ed2 0x159472981af16f1 0x25220d7c5af199e 0x11141b7464188c6))) (q (q (w 0x16d435f863f081a 0x7740ea436f8c42 0x6d410b444580e6 0x10e0ec80430462) (w 0x7ba310c3810529 0x1814095865d0b92 0xdec2bf810d1a72 0x173c48c85f68257)) (q (w 0x17de0438c3e8aff 0x2e940ec80450419 0x39c30282b30112 0xd0c181878705a6) (w 0x1194260463f853a 0x1afe07589d088cb 0x17d20edc1db1af5 0x8462ed8de30422)))))) (q (q (q (q (q (w 0x70a0ccc19913a9 0xa4c2fc40398072 0x6ec2ba47558b66 0x149472e88a68aeb) (w 0x387453382628eb3 0x62c73542638b92 0x1d760ec808a8eb7 0x2223b0c043041d)) (q (w 0x3600b8013001a 0xa745a589630916 0x93200bc5c91026 0x3a23b1c00b0022) (w 0x543b14765856e 0x17d41ac85da8ec7 0x13ac00643598756 0x32646cc85590916))) (q (q (w 0x29e400645598322 0x18222faca611782 0x14ac00646098156 0x6e40d047719782) (w 0x2bc071824c8343 0x1d6c2e681e504e6 0x1d6e1bc876301b2 0x30c4294851f0019)) (q (w 0x1dc42ae451f8922 0x6e42b7455d8cf2 0x1ec126456f8b76 0x93615b806f80de) (w 0x167a2ddc1b5076d 0x46e17981dd0236 0xd36179834d0b75 0x19846378bef0971)))) (q (q (q (w 0x356c2ee86628973 0x15d40268603070e 0x3462026c5390636 0x3a9c006457585fa) (w 0x322cfc6710406 0x39a400645bb815a 0x6622eec173020e 0x2284006852f09e6)) (q (w 0x6663338b4709ae 0x83226bc1b50e8d 0x72172c2e50486 0x14cc00644f38396) (w 0xd5c2e88c3d12c6 0xd0c33983b90e76 0x131c3dc41cf839e 0x1bc1eb841886af))) (q (q (w 0x334c17380ff070a 0x17240ef893105fa 0x2a9c24b800c81ff 0x1494625860304c6) (w 0x321c2c8130ce2 0x172433984310aa6 0xdbc218800c8773 0x32a1b7cb470cce)) (q (w 0xa460ba80990522 0x10c60ed86030bad 0x19cc2e489630771 0x45c02844c7853a) (w 0x1461fa81e100d6 0x25b45da83d714c9 0x204c2e4852d0d22 0xacc510406b8ce2))))) (q (q (q (q (w 0x42653e8108822f 0x80c32f86270019 0x1032159c5250ce2 0x154e563836f0ba2) (w 0x19c440987f70019 0xbf431645d78b92 0x1cee277800c8cc3 0x1d8e4a18b4704de)) (q (w 0x34044809b0ea1 0x6ec00e477381c6 0x1dce0ba87728ef7 0x5400580110111) (w 0x1e2404d82f48017 0x29ba008c7d30f22 0x17245b08b9303b6 0x1c0468240158016))) (q (q (w 0x19cc2b8421b8436 0x18a41eb857e8ae3 0x33c3ac85cf0cb6 0xe122bfc00b0ce2) (w 0x15fe2bf83858016 0x19cc1bd82950971 0x19840ef82ec8973 0x28a2314c2fd021a)) (q (w 0x19942cd465b810e 0x262420a804b00fe 0x12e00583c507da 0x1ba1f6c3790c55) (w 0x44e0ef82010226 0x5d43af85bb0191 0xc7a2ddc29f0403 0xc2e005830b02fa)))) (q (q (q (w 0x1d7c100848f0019 0x130c36c4201853e 0x19860eb87688c57 0x2b442485371bb5) (w 0x2c0ba8119091e 0x143423f859c8ccb 0x37ac678837e8eb3 0x8cc15a873c8ebf)) (q (w 0x1a9a39ec2e905da 0x8023c0c70f0d4a 0x1e2e029878982ea 0x1e366c481290f1e) (w 0x1aec4e7870d02a9 0x1e2c3ce47918d6e 0x44a3c5cd890252 0x170c65241138016))) (q (q (w 0x15ba3c9c51308f6 0x16bc3228a490c06 0x1e56005833d11ca 0x2e8c21385bb0f39) (w 0x174c221800c884f 0x110e2fc85f10c06 0x2c13789431429 0x11ec52d85488b77)) (q (w 0x1e5e1b286f70a26 0xd943cccb99113d 0x4641198dae8f3f 0x2c47a83971a36) (w 0x19943b947a183be 0x2dda332c0d9053e 0x385c437425984b2 0x240c3d1c42f0ee7)))))))) (q (q (q (q (q (q (q (w 0x111a3d3c5bb0f4b 0x170c1b38d1b135a 0x1d24352870f0f26 0x144c2a4873f128e) (w 0x1e84477444788f6 0x1bec3a4870f088e 0x11ec39a87170a92 0x1bdc274886f0a26)) (q (w 0x111e45188f50f2e 0x15e43848719080d 0x37741b28a13072e 0xa1c2e985f3091e) (w 0x163c47287950b5e 0x240c06e87c311de 0xa9c3d388bb0b76 0x5b2203c8a90efa))) (q (q (w 0xfcc38a8ddd0396 0x2c9c3be840716de 0x1e9c48183651152 0x5b606e87c30b76) (w 0x13042e984630be5 0x22a408c8b270efa 0x23943ca85af050e 0x22a43be43f38b1e)) (q (w 0xfcc47781df0e2a 0x10f423f816d10de 0x13643d388bb0866 0x2de421083f282db) (w 0x1e641ae8b650c0e 0x23943ca85af03ae 0x1e9c45d89030b1e 0x39121f9c4c30b76)))) (q (q (q (w 0x224110840b0c06 0x281447280d91b5e 0x1df42da80e30852 0xfcc47781df0e2a) (w 0x111c261879f10de 0x240c3d388bb02da 0x52c31784d90b76 0x1c320b6ca1f0016)) (q (w 0x2d921f9c82108da 0x15d20e4c1df0392 0x385c437862902c6 0x101c5bd8772880f) (w 0x24da203c0d700de 0x30dc205cb27006e 0x1a94142443d964a 0x266a142c70f0d7a))) (q (q (w 0x101c0448b25164e 0x14240e4444781ae 0xfcc4378cef180e 0x72645188f51176) (w 0x34c0e48b250815 0x111c3e180e9057a 0x16ec4818c371682 0x222069c00b0fc6)) (q (w 0x34a0e4c0d71aa6 0x285a069c16d09b2 0x30ac205c00d0ace 0x3a46038c61164a) (w 0x1bcc223c59b057a 0x5b40698005186e 0x3743e140d389b2 0x1e2a231c7e302db))))) (q (q (q (q (w 0x21bc5048c851556 0x118c45d87e309d3 0x15d6069890109ca 0x46437f886d00cd) (w 0x15d44818539071a 0x240427289030fc6 0x2c8432b457581a6 0x4644988c9a8af3)) (q (w 0x15d42e484e903be 0x240c23185791176 0x34c48084e50fc6 0x13a62418bc488c7) (w 0x14c4332879d1bba 0x15d60b688bb0a12 0x29c4119858f0e01 0x185c1ae8d650f26))) (q (q (w 0x130443680670016 0x385c43781190aea 0x19e45d88a311de 0x11e424c8ddd1789) (w 0x142459385b90bf2 0x17ce07180888aeb 0x36bc14985750e26 0x21bc0ef80d90232)) (q (w 0x2c033816d1c2e 0x15d606c808880cf 0x19a314c86f172a 0x118c324868b0f46) (w 0x136c270853f0726 0x34c48084e50fc6 0x31dc392839c80cf 0x273c0d18707008a)))) (q (q (q (w 0x4cc4398c8501b2 0x18444dc82ff0fca 0x139403384d9186e 0xec165886688c7) (w 0x14c40d189130f1a 0x1f4443080d90a6e 0x374c70b836703ee 0xbfc1d88509095a)) (q (w 0x81c3d641f78c22 0x142417f831103ee 0x1f3c2558c370c22 0x346a0fbc00b0c2e) (w 0xb2e005835d0e7a 0x19c26c81f708c5 0x274c0d141f789ca 0x142410387d101b2))) (q (q (w 0x185c3e78c370d52 0x13940fb84630016 0x21c20fbc06709b2 0x184417f84639c2e) (w 0x8c415a82e88caf 0x37f2174c00b1aca 0x19c0fb86578cae 0x10a43be406781a6)) (q (w 0x164c47740d39ca6 0x165447280d303ef 0x19434f468b9412 0xe6c13d863c8d3f) (w 0x1d0c5ac839d13ca 0x1a2c481869f0e12 0x5b445d88a311ea 0x23945a083bc82db)))))) (q (q (q (q (q (w 0x5b41dec02b01c6 0x22640aa416d8fc6 0x6b44e7870d11c2 0x371423d86b70d76) (w 0x5560328de70252 0x55431ecdd71169 0x142429b85311226 0x2c00287cf0956)) (q (w 0x139427084db02da 0x320aac4d900ce 0xf145e9868b8a62 0x55400587cf0956) (w 0x3743de415589b2 0x3743ee469f8fbe 0x14dc6ce46fb8f76 0x1a7c2c886fb0dff))) (q (q (w 0x2c00287cf0956 0x1394270816d02aa 0x23920aac06709b2 0x22a40b6c59501a6) (w 0x23bc3f186fb9176 0x1c5603381551202 0x3ac1538a531bf5 0x10bc4c488e510de)) (q (w 0x16ec48187150056 0x240403384d90a12 0x1c5647787e302aa 0x23bc38a87270df5) (w 0x1f8c0aa890100ce 0x1bec6db80668df7 0x1c5e0158dcc8e2b 0x1bee03386fb0e2a)))) (q (q (q (w 0x34040d38ccf11c9 0x1c5645d80651b8a 0x1c5433dc67b1311 0x36da38ac14b023a) (w 0x1c5438cc8ef0e2e 0x240403384d90df6 0x72438c46fb82aa 0x1f0c03384d9186e)) (q (w 0x287c47846fb8df6 0x1c5637d800502aa 0x180c63d80390ad9 0x1644033403997f2) (w 0xac74f456d8e2a 0x1c5450f88e70e4b 0x15b403381550df6 0x1461b844680cf))) (q (q (w 0x19dc2d7803882ab 0x31b437f88d08073 0x1bee63688d28adb 0x1f3c255856d0b22) (w 0x81a2b6c00b000a 0x237443282078c2e 0x26e42848c6d05fe 0x15b400587cf0c22)) (q (w 0x136450f856d9d36 0x2b0c363471580ce 0xe5a39ecccd0e6b 0xf14205435186a2) (w 0x3a46038c611856 0x12ac61b82bd0b36 0x75c17442bd800a 0x102e6fa82ed0ade))))) (q (q (q (q (w 0x2242a7806f181d 0x1f3c61b860d01ae 0x17d2188c00b0622 0x566113867d02b2) (w 0x1f3a113cb4910dd 0x19c46c84d90a4e 0x15fa033c00b0e2a 0x32292c9030a4a)) (q (w 0x5e4116867107ce 0x89e70b8226845b 0xd042aa88290019 0x204c05843418cfa) (w 0x1f9c24d8497001a 0x52c15e40b18dd6 0x4424180628a9f 0x2c7443f88790b22))) (q (q (w 0x1ebc44086ff13a6 0x114284800510fa 0xaf406c81a318e6 0x19c26c84ab186e) (w 0x110a008c4d90a9e 0x1f3a022cbf90b5e 0x4600584d90022 0x13644438349081d)) (q (w 0x19c21788bb1b72 0x1904232833680c7 0x188c1ea8913161a 0x16bc1458bf9045e) (w 0x2c03384d9081e 0x19409486b7139e 0x19c443802b1176 0x30dc4e18446866f)))) (q (q (q (w 0xcdc4728b9b0956 0x443e184d900c6 0x5dc1d740638016 0xcde00584d90692) (w 0x1bfc5a086410981 0x8bc31183d51226 0x2c2d7828b17f2 0x19409486b7139e)) (q (w 0x23ba117c02b1176 0x23945cd85910cf6 0x18c18b8337045e 0x1f0c033888709b2) (w 0x18e0338e1b0022 0x112117c00b18c5 0x2dcc14e8bf90c46 0xfb2022c00b1c36))) (q (q (w 0x2c21e433785ee 0x11b437482c08693 0x22ec15388a311ea 0x5bc24c8b26875f) (w 0x14c0c080ab12ee 0x1aec6c481290f3a 0xb044e886e901d6 0xcbc1a483731176)) (q (w 0x1364153800b16e6 0x1afa1eac067110e 0x75c17382ed054a 0xf5443782f71ace) (w 0x2dcc19787c300c6 0x19c008888709b2 0x1aec44240638016 0x22ec1eacc850dd2))))))) (q (q (q (q (q (q (w 0x1f5a1f6c8a30056 0x103e15382bb1136 0x38c217c99b0111 0xfb4472840f1176) (w 0x5dc0cf80d910de 0x19c44385091776 0x1f8c27088a311ea 0x25ac47643ed89ca)) (q (w 0xf5454e443d88f6 0x4ea1eac617087a 0x6f41b985311682 0x2c0bb81a101a6) (w 0x4ec1ea88ee8277 0x228c47a802b1176 0x3644de84be8277 0x28a20d0c00b01c6))) (q (q (w 0x68459380d91002 0x2a720d0c0e31682 0x226c09341bd881e 0x38c400186d71cfe) (w 0x248c4a382d704b6 0x1d0439f86bd0d4a 0x6f423d85490e92 0xa9c30b82bb07aa)) (q (w 0x4ec47281a11176 0x67a001c8a311ea 0x61c0ad413b82ee 0x4ec437415b868a) (w 0xa7448088d90006 0x19c443829d07da 0x13943f184db09c2 0x1c4a001c8d91202)))) (q (q (q (w 0x31a0c3c0d30a62 0x2c0bb84990136 0x22ec0c381f68137 0x31e07185750056) (w 0x38c04487131669 0x13943f180c711ca 0x16544ca88ba830f 0x31c4728187164e)) (q (w 0x240427287e30006 0x136446c87c300c6 0x13943f180d90022 0x4446c80631202) (w 0x119c04c84a28007 0x1d542f882530a0a 0xa741a285b30372 0x8c473985ea8133))) (q (q (w 0x174432c8607066a 0x14d42d8896316f2 0x2ab41ba8a150a5e 0xa7433985790132) (w 0xbec6ee40998016 0x26471540c780a6 0x13943f185791176 0x23bc46c80631202)) (q (w 0x221c0018903098e 0x258a04cc01100ce 0x23bc2e483b91506 0x15e433988bb0b26) (w 0x1f8c00189030132 0x221c031890109ca 0x2c033801111b2 0x1474291825c8007))))) (q (q (q (q (w 0x18e26c86868023 0x18c04cc18b0be9 0x19c44380030d12 0x17e422584aa80c7) (w 0x221c14e868909b2 0x18c166849700ce 0x446e640638006 0x5b20c3c8ef0d0e)) (q (w 0x13640c386870a3a 0xc06788bb00c6 0x19c44386890132 0x4470f40638006) (w 0x2c00288810f9e 0xc63680628133 0x30dc09a868e8007 0x404630406389b2))) (q (q (w 0x188c61b84ab1226 0x40670d84d917f2 0x136461b81c91669 0x18c08088e50006) (w 0x19c44380031202 0x40606e87e280c7 0x2364031816d89ca 0x37c34740638006)) (q (w 0x221c0018135030f 0x7240fb413580ce 0x33c45d813501be 0x17d2031c0630006) (w 0x1bcc03141358d12 0x13b4489418b8006 0x31841f7859110fe 0x35c0d1810b097a)))) (q (q (q (w 0x139444484ab186e 0x4741e784d90fa6 0x18c224806710fa 0xc06e818b0006) (w 0x62e26c83108217 0x62c22484d90131 0x19c00180630216 0x18e03f82168007)) (q (w 0x2d04049807708d1 0xa6c0bb80ad02de 0xa3c14182e880cf 0x1de17b813b0232) (w 0x1c9c59385310095 0x24e07185748097 0x29ea04cc3af0fc5 0xa7402285af0c02))) (q (q (w 0x24da022c3931c36 0x13bc01b8ba3005a 0xb65928349164e 0x2c8a01bc00b0132) (w 0xdc4818205168e 0xde00583931c36 0x16e40c08da51bb9 0x3a9c09b877d02d6)) (q (w 0x14e41c08e05070e 0x1aec4da8129029e 0x240c37480eb0ce6 0x240408a82c113a2) (w 0x1f8c14e8003006e 0xb201bc00b054e 0x19841d3402d8016 0x4641bc809985da)))))) (q (q (q (q (q (w 0x262085c00b05ee 0x42a04cc00b05ee 0x42e14e83931c36 0x120c36a8c4502a5) (w 0x143428986c908fe 0x185c49d87791486 0x14e425c413b93fa 0xc45d813b1206)) (q (w 0x8cc03188a311ea 0x224118801b036e 0xbb415b82b503ae 0x46419b8379115a) (w 0x240400582f7053a 0x236401b886f0216 0x321200dc7c30fc6 0x13c4006403793fe))) (q (q (w 0x120c55a40638a02 0x42e45d879d1bba 0x3473880a70125 0x19e0bb8b2700ce) (w 0x4ee280809b0125 0xdcc490832319bd 0x4ec593806706ba 0x5dc14e80030216)) (q (w 0x1f0c46c801b0016 0x24a033c01b0342 0x1f0c001810b00a2 0x12c03388d90036) (w 0x1dc437404b80ce 0x352a00dc01b0096 0x17ec562839d0472 0x3c407687070d6e)))) (q (q (q (w 0xe3c12786cf006e 0x240c29c87631202 0x228c47a800307e6 0x2c3e187e3110e) (w 0x2d1c53d85ba8097 0x15147018e4080a3 0x1c343a486a7072e 0x1adc35d86bd139e)) (q (w 0xaac06686c480cf 0x4a401e805f01f6 0x1d8a03bc0670246 0x1d2448085450a12) (w 0xc35b86bd0d9e 0x26d433740ed8016 0x3343b1814f1202 0xc25680fb0a72))) (q (q (w 0xf402f800b1146 0x240c07681230252 0x23d400184ad00ee 0x1f8c02588871146) (w 0x22ec46c87c30036 0x12e1b28b8a807b 0x2eec4c1847f0a95 0xe5c52e889b0e1a)) (q (w 0x1e2a03bc36518ca 0x12c57289011152 0x140c2dd40cd8006 0x1adc504878a81e3) (w 0x9042a540fb95a6 0x248c38687490a8a 0x4ee35b86bb0d7a 0x240c07880fb1201))))) (q (q (q (q (w 0x22ec4438003019a 0x3ee4548664819b 0x1e0428685131635 0x2904521836706c2) (w 0x295430b86a30ef2 0xc08580fb1202 0x221c45d88a311ea 0x3ee066886f11b2)) (q (w 0x142423c82911c8d 0x1d0402985450a96 0x4ec0858ad30252 0x240400580031146) (w 0x221c07d89030332 0x2c066886f11b2 0xf63e1801b007a 0x385c07589731205))) (q (q (w 0x24ea066c8870fae 0x2ca425d89010a12 0x28a450a40fb8232 0x4a407580530976) (w 0x3ec48180ed0246 0x2402066c0cd10de 0x221c0018ae5005a 0x15e448180e30c52)) (q (w 0x1f0c01e80cd0fc6 0x67200dc01b11b2 0x60418f83170232 0x24040338e1b110e) (w 0x1adc07686cf1206 0x19448681290a12 0x23d400188bb0216 0x1f0c46c801b1146)))) (q (q (q (w 0x2c9c499402d8016 0x6c592802b11ca 0x151a01ec7e3005a 0x19cc4ba406788fa) (w 0x409c40cd910e 0x2e0435686c10122 0x186406686c7073a 0x2cf426886350c2a)) (q (w 0x26d43bc814f02a6 0x19bc38389030d4a 0x24043678ccb058e 0xac47281ad007a) (w 0x23d400187e3005a 0x1c02000c01b11b2 0x34f43188e510b2a 0x1af44e789230e92))) (q (q (w 0x4a428685130d6e 0x240c30b8065121a 0x8bc48088a31cda 0x236400d80011176) (w 0xb600580030f86 0xf606c8b950be5 0x6c44383bd0059 0x1d64481402d8002)) (q (w 0x24042a580f108f6 0x1af409d870d0e92 0x19448681290d76 0x228c47a80031176) (w 0x2442bc87a48123 0x6c46c87c3005a 0x1c3c3ac40018002 0x290c520877908f6))))))))) (q (q (q (q (q (q (q (q (w 0x3200dc61714aa 0x36ec642402d9cca 0x33600583748123 0xdca076c00b0461) (w 0x2c53740f18016 0x53e005833c8217 0xe2a0c5c00b0669 0x2c3b441998016)) (q (w 0x67e005840c833b 0x2d3a0d0c00b1629 0x2c18c41a38016 0x6f6005833e8373) (w 0x10920e4c00b1779 0x2c22742058016 0x8c60058a82845f 0xfda120c00b0901))) (q (q (w 0x2c6b2425d8016 0xa3e00583388507 0x36ba14dc00b1ae1 0x2c65b42ab8016) (w 0xba60058b008577 0x2dca17dc00b1141 0x2c43b43118016 0xc660058766862f)) (q (w 0x1b42191c00b0aa1 0x2c19443358016 0xcde0058d5a8653 0xa2a137c00b04dd) (w 0x2c121428b8016 0xce600589d48487 0x39d2146c00b0519 0x2c390433d8016)))) (q (q (q (w 0xcce0058332867f 0x193218fc00b063d 0x2c4de43458016 0xdce005853a8693) (w 0x11c21bac00b1b95 0x2c6e743878016 0x3fe00580fe8717 0x73a1c7c00b0bbd)) (q (w 0x2c17241cf8016 0xebe00583d685cb 0x1321dcc00b0ec1 0x2c131404d8016) (w 0xef6005863e84c7 0x10a1eac00b0e89 0x2c1b740438016 0x1ae005806a86df))) (q (q (w 0x17d2005c00b0aa5 0x221c344853f12b6 0xde41d643d78002 0xd021d6c6890326) (w 0x2008c4f70022 0x1494113c3d7044e 0x149c1a043d78002 0xe34437434189ee)) (q (w 0x3ac27a80910566 0x89c4818e330162 0x22ec1eb80650002 0x600080cf0f86) (w 0x1ba058ce790111 0x41c4a9806f81ae 0x22ec0228e2a844f 0x25140004045910e))))) (q (q (q (q (w 0x12ac1e888e48567 0xaca1e8c4ff0b22 0x23bc02283d1164e 0x89e4a88226808b) (w 0x11448080fd13f9 0x11643788d90fc6 0x11448189c70001 0x221c1138000808b)) (q (w 0x34c06f80b0844f 0xace6dc80b19aa6 0x22ec02282270002 0x439b8440808b) (w 0xcbe53d832e844f 0xb1415289bf1575 0x1de43b786a5128e 0xbe446c890313fa))) (q (q (w 0x44558509021a 0xb14339812a858b 0x23940d6832f1202 0x1f8c39b80b118c2) (w 0xbe411383190226 0x221c0228001021a 0x1140c88134808b 0x240a022c001110e)) (q (w 0x271c48140b19c2e 0x4d60008e170257 0x3f452a4227808a 0x101c37f8dcc81fb) (w 0x14427d89030956 0x1160038001008a 0x1e745b2817b129d 0x2ff42418e6506ba)))) (q (q (q (w 0x31dc3f188bb0ca2 0x240428484bd0092 0x22ac0868c61008a 0x89c43780010882) (w 0x2364000812b11de 0x21bc17e8112808b 0x4360228001044e 0x43402282b31175)) (q (w 0x263400040458002 0x42fb8045808a 0x221c000811d1316 0x23bc38b8044821b) (w 0xac472410d821a 0x1f8c07d80448227 0x2edc03e863681f7 0x3ec437412b878e))) (q (q (w 0x229207dc903026a 0x177408184930792 0x11404385390b8e 0x236408680fb0002) (w 0x24040d6872c8207 0x22ac02888e50a12 0x11400080030056 0x3ec081813510de)) (q (w 0x2622028c8d9021a 0x40228051020e 0x2022c045019e 0x24da000c04501ba) (w 0x22ea022c3491396 0x2b0c3ac405183ee 0x3ee5698af2819f 0x34255850107f5)))))) (q (q (q (q (q (w 0x43627a800c8207 0xd940fa877914a9 0x7d6354885a826b 0x89e50f85a11111) (w 0xc18680fd1115 0x411386110002 0x89c2d081f4844f 0x214410b41f58002)) (q (w 0x26e40fa4227841e 0x31cc00041f58002 0xb162c988808567 0xacc43c81f5000a) (w 0x1aec50641f58002 0x21e2159c6e90976 0x2b9447842c5858a 0x1da186c8f310d2))) (q (q (w 0x23e4025812900be 0x3ea025c2a7120a 0x12e02580778276 0xec4025807710e1) (w 0x22f457288608097 0x1b8474d4077917e 0x1dc025834991ba 0x31b43088a1f05fe)) (q (w 0x1de4fb8a548097 0xbfc50780fd0f59 0x12c3e38611143e 0x23cc00d88f08097) (w 0x33c094401b913a 0x33e23d8065121a 0x2ad207ec5930035 0x40a067c065019e)))) (q (q (q (w 0x12f47328c610dfe 0x184418981190976 0x40e0258393000a 0x14186858f11cd) (w 0x2b942c78866878f 0xc36002830d078e 0x287c63682ff0691 0x287c00043498c22)) (q (w 0xc342c180fc878f 0x18f400080050006 0x12c0818005078e 0x3f60fa80030002) (w 0x3f4186ce4d11e5 0xc000804b000a 0x13dc0aa40fd83ea 0x2d24434415582b2))) (q (q (w 0x3a6c09a859311a6 0x40028003078e 0x2a045a4831282b3 0x12c1c981591162) (w 0x3f40fa80030002 0x427c856c82b3 0x153415982c68793 0x5540d683c9057a)) (q (w 0x23a403286830bea 0x40c0ac88bf11ba 0x7d400180010096 0x185c50040fd81fa) (w 0x6b43e383c70f8a 0x40c07e87bb0096 0x26e4000800303ea 0x24c3e9404b8002))))) (q (q (q (q (w 0xa9c08a89d30127 0x222c1dd86a910b6 0x24a07ec00118e6 0xc4c0d68b951996) (w 0x31cc015861110fe 0x31cc44580fd0776 0x31cc27e804b0002 0x195a049c0010096)) (q (w 0x1adc07d40fd943e 0x3ee1a480fd15a6 0x195450381ef05dd 0xa407487650e52) (w 0x12ec732800d1452 0x287c08c8bd3007a 0x1401585670c16 0x31cc3088313172a))) (q (q (w 0xc04980fb0053 0x1eb201ec0010096 0x1a9401486a9190a 0x1f1430b86350ef2) (w 0xc01e87c7143e 0x44dc80010096 0x37840b1862c8053 0x164c379403d8602)) (q (w 0x1124002888110f2 0x122406182108097 0x4bc2558647089a 0x300427d85b5192e) (w 0x37422480050cee 0x30e23189048127 0x54c24c808d0d35 0xc32074c7d10f1e)))) (q (q (q (w 0x26d436380e9147e 0x30c569866f0e0e 0x4c06e8093007a 0x314630850910da) (w 0x1425d84bd180e 0x3a5408386f30096 0xf612a88f08027 0x4a025c59311a5)) (q (w 0x4ac70f40139372 0x1bcc0b98e95001a 0x4c22480051102 0x23c44eb89048127) (w 0x340958e208187 0x30c09a81731d2a 0x24c0098a1f000a 0x34c443340938de6))) (q (q (w 0x3a54352800d0256 0x185c31a877902e6 0x7e4049887310e2 0x4c50f80050de6) (w 0xc00080291372 0xe6ee81208003 0x4e171860902dd 0x6fa014c13d01d9)) (q (w 0x24e28888d902f2 0x35fc0fd40c38a12 0x3a606d8122818b 0x34a207dc49b10ad) (w 0x232a07ec6b50bfe 0x1df2081c001122a 0x14444818e051286 0x66c46c84ed0206))))))) (q (q (q (q (q (q (w 0x221c3e180011196 0x15ec38d8be08207 0xb6c718825b003e 0x26444918617054e) (w 0x80431586fc803f 0x18ec029806506da 0x2a40144107824a 0x2f946ba88a508e6)) (q (w 0xa624780ad1092 0x23b43ce801f020d 0x10e45f98eaf1222 0x248c39f878302ee) (w 0x1f8c37a86bd0d4a 0x1cc4395891b0e5e 0x228c28883cb1986 0x185c3e1888711ea))) (q (q (w 0x23bc1ee81031202 0x7e45d80011196 0x1364250833106b1 0xdc2d38ddd06ba) (w 0x185c09681e906b6 0xa9c34489011206 0x22ec3e18593053a 0xde00088cb11de)) (q (w 0x2a6210848b1be5 0x1a246f985071c55 0x242083c8bb0b26 0x41a048c7c31bba) (w 0xdc27c80910942 0x3f40f4403791de 0x22ec4658ddd0006 0x3f409240038002)))) (q (q (q (w 0xeb417b806503d2 0x22ec46580030542 0xdc43787c30002 0x221c00f88d912b6) (w 0x232c47783dd0206 0xe48188bb0002 0x1f0c00088371195 0xde2848916803f)) (q (w 0xa5c2dc81b30bdd 0x142432f83390c2a 0xf742728673076a 0xe0445d80011196) (w 0x381433982e10efa 0x3a2424b825e8123 0x31c01b40fd9c0a 0x236404887e304ba))) (q (q (w 0x21bc170877d01fa 0xc3398e05003e 0x23bc1ee81031202 0x445d88871196) (w 0x242c5f940038f86 0x20dc437401f9906 0x446587c3006f 0x77c6b482be8123)) (q (w 0x3abc10440c785ee 0x1d2431d843913ce 0x248c48d8947029a 0x1adc35a86bd139e) (w 0xf6c0638065024a 0x144430b857707b2 0x19417b8418818f 0x1cc435e812500a6))))) (q (q (q (q (w 0x1e7415080c7096a 0x221c47a88a3003e 0xfc48087c31176 0x446589030a22) (w 0x221c001809106f2 0xc4438091066a 0x169c25085f8818f 0xa9c0f4812d1bba)) (q (w 0x185c43786890f86 0x232c01f8901053a 0x1940f440fd8002 0x1f0c43782a71176) (w 0x5c07e89028207 0x2ae200bc6890206 0x38ec60c85851d12 0x142447283d90aca))) (q (q (w 0x24f40d381ad0966 0x232c16082c70bfe 0x246c35b89cf0002 0xa2402340fd8d6a) (w 0x13e415081c90152 0x492054c6890eb6 0xde42c4806501fa 0x23644ad8689002e)) (q (w 0x22ec4438003018e 0x386c04c40038f86 0x62c1d24017853a 0x37746b6409982ee) (w 0x15c42648181054a 0x1f8c27286e51206 0x75c00b89010132 0x3ac14e82f705da)))) (q (q (q (w 0xc07a886f06f2 0x446588870f86 0x1df404d88a4818f 0x3b204dc06301c6) (w 0x56c0b380ab0282 0x26e031809b027e 0x22ec4778593018d 0x240c1b988e4818f)) (q (w 0x13946e286e5035a 0x4465803f1202 0x3f63e188bb00ca 0x368413986070165) (w 0xeac0c585cd03ca 0x11a059c17706f2 0xa840e4813d08e6 0xa2023c17706f2))) (q (q (w 0x5dc1bc809b0b96 0x13a2014c04701b2 0x446589030a22 0x1e7433987c300ca) (w 0x1f8c02380b30052 0x22ec063842301fa 0x3d4437837901d6 0x446587c30006)) (q (w 0x29346c44029910e 0x156c3ce813709b2 0x122c2958d4708e6 0x14146bf409b8f86) (w 0x368447280b502de 0xa940d381ad159e 0x343c3e18d6d1b8a 0x2a43f1809b1d12)))))) (q (q (q (q (q (w 0x1a242c4806500a2 0x22ec01488d912b6 0x3d4437837901d6 0x446587c30006) (w 0x126c2ae4003910e 0xa646c895b0d12 0x752028c49f167d 0x35d404dc1d700fe)) (q (w 0x221c1bc8017033a 0x2e8c643877c802f 0x240c7028ea707fa 0x5c48084e50dca) (w 0xde400088cb074e 0x221c22282f7053a 0x15cc48040178fc6 0x5c339867f1206))) (q (q (w 0x24400188870fc6 0x22200bc0011196 0x5c06c80990136 0x111417b829d06f2) (w 0x5e0488003110e 0xa028c0510f39 0x5e00b88ef0e2e 0x108c20c807f1ae9)) (q (w 0x26e1bc829d05ee 0x35d46238a93005d 0x724023813d19fe 0xde419e833f0756) (w 0x3402017c02b02ee 0x24c41bb40a980c2 0xe840c585cd03ca 0x2394054809a8167)))) (q (q (q (w 0x5c00187c30056 0x36402888870122 0x185c2888cc30fc6 0x24400183351206) (w 0x5c01f8901110e 0x3762028c0011196 0x33fc2c280eb00c2 0x1794023879d027a)) (q (w 0x2cc02882a10392 0x330c3f18379005e 0xcd448186170a22 0x232c3e1803f1202) (w 0x24400b809b0002 0xc01488870006 0x1c5c4774003910e 0x17e464b8daa802f))) (q (q (w 0x241a014c76b0be2 0x1ad44e7891b129a 0x346c5ee402f8d6e 0x2b643a4873f0f02) (w 0xbc0948ac51cfe 0x2d7407780f30a22 0x199c4a18dd4805f 0xbc028c903008f)) (q (w 0x3d443788f51146 0x1f0c45d800316ba 0xe42017c0011196 0x1b3c09487411cfe) (w 0x3bc017890101b6 0x232c47a88a316ba 0x1f0c00180011176 0x82c69b8c7a805f))))) (q (q (q (q (w 0x2bc13982ed04d6 0x35d4044838903ae 0x3642b480e30f2a 0x21bc45d8e2b0a06) (w 0x18941c18a9e8123 0x24414383af029e 0x246465857d10de 0x240c4a18d8306e9)) (q (w 0x24648085030122 0x2d9c02f80db0251 0x10f4270841f1b66 0x26e30b85110dca) (w 0x2a602987891bb9 0x23d445180db0f15 0x1f0c00088bb1196 0x2824001802f0fc6))) (q (q (w 0x2441d4809b1206 0x23d4451802f0fc6 0xf743e1800311b2 0x22ec00088cb11de) (w 0x142c3bc8278805f 0x2ebc1d98cdb050a 0x21bc383874103be 0x228c41b84e50d9e)) (q (w 0xfc48087c31176 0x24600180011196 0x1cfc1558233194d 0x77c6d983a301d6) (w 0x10041b3836110de 0x23d44518eb30a22 0xfc48087c31176 0x2be00180011196)))) (q (q (q (w 0x49c37c84e10275 0x21bc07a8e491a96 0x446588f51146 0x190a059c0030f86) (w 0x8cc05981df071a 0x143c218869101da 0xfc48085090a16 0x2d62e480011196)) (q (w 0x31e43780f51b65 0x36e3e180011196 0x24c401a860304c9 0x77c1c68b630b0e) (w 0x282405480b501b6 0x405789030b92 0xbc04887e30f86 0xfc0fb402f91b2))) (q (q (w 0x445d88cb1202 0x7dc0174091805e 0x4ec09440a99176 0x9ec57040af89ca) (w 0x1f0c43780b301ea 0x232c287850b0006 0x33a456e40b38002 0x28e406c80ed114a)) (q (w 0x3a0434880d50166 0x144448185c918fe 0x239405485650a12 0x2bc3f188cb0b2a) (w 0x22ec01780650122 0x1f0c001800111b2 0x25bc04440b39146 0x10041ae80e31aea)))))))) (q (q (q (q (q (q (w 0x229205ac00301b2 0x2d44818c7f01c6 0xa8c05980db01b2 0x2a42ca88e50726) (w 0x19404880af0fc6 0xc46c88bb005e 0x8a017c8a30f86 0xd8436086970272)) (q (w 0x1a9c4818d1b0a2a 0x21bc4e7870d0cd2 0x3cc07786b70d76 0x2d746c48da701ea) (w 0x23bc45d88f51146 0x1e746ee88cb007e 0x427b850911ae 0x8e00187c3005e))) (q (q (w 0x1f8c25783e7134d 0xbc33e84f70046 0x2892011c9010a12 0x1adc35a89cf1236) (w 0x176c1f48d7e8123 0xcc414f88d712ee 0x1e7402981830942 0x19a40488d890252)) (q (w 0x1f0c5ae80f510de 0xf74017867d09ee 0x232c480803f11de 0x2a601188bb0002) (w 0x446580910251 0x2a403280918f86 0xfc47783dd0046 0x445d88cb1202)))) (q (q (q (w 0x1a9c72740238f86 0x145428b8a550e3e 0x1c3435a89471246 0x1adc4e7863b0d76) (w 0x125c3aa8e2a807f 0xce41c688ef0b3e 0xfc481806b0ce2 0xbc45d88f51146)) (q (w 0x1f8c41b886f0a12 0x8c3e180011196 0x26d40a940a98006 0x145c54e84e70cde) (w 0x2742cf40b38a2a 0x240c3388339071a 0x39fc065808d0166 0x14c0c184a1053e))) (q (q (w 0x48c094879d01de 0x23d445180a91b12 0x21bc284802f1176 0x446587e3106e) (w 0x8b2054c0230f86 0x44448184f91412 0x4465886f01ea 0x2d6001802f0f86)) (q (w 0xe743f582390db9 0x36e09487c281ab 0x18cc5ac871f01a9 0x248c4a3870d14aa) (w 0x36c35b86b50d76 0x23d445186170a2e 0xc01180011196 0xe341f3859e81ab))))) (q (q (q (q (w 0x35d414d40db8ce2 0x43c250829112ee 0x240c06a80531bba 0x14243e180b501b6) (w 0x2a601780a902f2 0x1f0c45d806501a9 0x34b40fb40b58152 0x4465883710de)) (q (w 0x240c3e188bb0152 0x2a32054c02f016a 0xf6c15589030466 0x23bc04881df1a5a) (w 0x253416089070bfa 0x1ad44e7891b128e 0x4a443780eb0d6e 0x22ec46588371b66))) (q (q (w 0xc01787c30002 0x1db421f40918152 0x2b4c2f0870d0d4e 0x4a435b86bb139e) (w 0x6ac1b08938816b 0x100c1ef8b7f0b4a 0x22ec47a88a31b8a 0x232c04880a90f86)) (q (w 0x8c00186170002 0x21bc0758d1481ab 0x446588371b66 0x24415180a90f86) (w 0x240c33880030726 0x2642048c02f01aa 0x1de43c28633064a 0x2dfc34b8d1b0f02)))) (q (q (q (w 0x2a447a88a30806 0xbc250805f00b2 0x2440328ddd053e 0x446587c31176) (w 0x8e01180030c2e 0x3a2202cc52105d1 0x60c2c6838d060e 0x20dc6d9886f01d6)) (q (w 0x377405480011196 0x8c48187c30122 0x19f44af4023805e 0x23c059402f89ee) (w 0x16c5b38693083e 0xfc09485170a2a 0x3a2202fc0ef01e6 0x60c06280a3015a))) (q (q (w 0x28a41e6805f0f3a 0x14c24d81231876 0xbc480803f0252 0x8c284851111b2) (w 0xc3f188a311ea 0xfe00088cb0f86 0x232c3338897006d 0x240c28487c30002)) (q (w 0x10ec2424037807e 0x1c1c4f48cdb016e 0x19bc56989b51306 0x142c28784e5015e) (w 0x3ac42168e8880bf 0x2364047c0230056 0x240c01b890100be 0x23d445187e3007e)))))) (q (q (q (q (q (w 0x1f0c00180011196 0xde284802307fe 0x140c06183751205 0xfe28488cb1202) (w 0xdc28480931195 0x1e4202fc0010046 0x2eb2048c13b09c2 0x1a4c67d84e115da)) (q (w 0x2a24146409380b6 0x24c3ce8175167e 0x48c07580f301de 0x228c06c80910252) (w 0x143c285850911ea 0xfc0018a091746 0xdc02f89030f86 0xfe01180011196))) (q (q (w 0xfc46c84f91d61 0x142401b805f1206 0x27140ca40378046 0x1c1c2a4843718aa) (w 0x1b8c37489cf1306 0x374c1b383610eda 0xac4728051007f 0x8c1ff88f51146)) (q (w 0x36cc41b886f01e6 0x232c00187e3006e 0x2eba028c7c30002 0x14448084e515da) (w 0x35fa028c7e3006e 0x8c017c02f164a 0x264202fc05111b2 0x251c383877914d2)))) (q (q (q (w 0x1db437189cf0d4a 0x374c1b3802b11ca 0x23d445189030c2e 0x8c02888d90936) (w 0x36cc079805f1202 0x44658003006e 0x14b404740938f86 0x17c02888d90126)) (q (w 0x1bdc261842680a3 0x151462a842b016e 0x1c1c0948549086e 0x1ba44e786bb1306) (w 0x3cc1b3876d0dc6 0x23d44518db31ba6 0xac47280510296 0x1f0c00184030046))) (q (q (w 0x17e01b80011196 0x240c4b282fb018d 0x232c01b87c300be 0x14400089010a06) (w 0x19f45928df280bf 0x140c02f88d90936 0x17e02880231202 0x264462a8d2f1469)) (q (w 0x1a944a389830ef2 0x24ac3b686e30dd2 0x100430b836706c2 0x7b447a88a31206) (w 0x232c01b8db301e6 0xc01588e50002 0x23e01187c300be 0x2f14094847d0121))))) (q (w 0x19ac1ce409183da 0x1adc35d89cf0e1a 0x1c141f18ca28127 0x17f42ff82811256) (w 0x3bc0f682c10c76 0x24e6d980f30126 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,136349642915893),(2,2040039),(5,1148557008570081332),(6,14631420108),(7,136902620217416),(8,139103590686935),(9,4665503911648129457602633107906601),(10,9408879931164336685096),(11,136354878529577),(12,136901613223976),(13,42208100602875657554710113780989698089),(14,792724804889280552),(15,3579091728798478155793),(16,1459208065542299657),(17,136352864862261),(18,15680038727219794739205),(19,515044718533180521813973803150),(20,9445872512800296337584),(21,1876169),(22,118211326083222),(23,139104865755337),(24,9408839372927153684625),(26,896320791733747847),(27,136349643169845),(28,76473745600619275146928169),(30,623991297720391897348741439529),(31,1416241616613740120671167867444938837617516550),(33,56221839806624734437081128),(34,9150553444990539858052),(35,140204713115831),(37,1035951066040573993),(38,9408870920117192917032),(39,68916187962248216017543208),(40,136349912072245),(43,21103644608692004916113431087076843545),(44,68010157851480476206940305),(47,136349643407413),(49,14832746653),(51,12986944728738600443921),(53,140203236532264),(55,84121833873448),(56,864775247806136384),(57,110510113611816),(59,572025878327238706),(61,84121834528808),(63,110510113595432),(64,84122371432488),(66,1121479873723170840),(67,110511187370024),(68,9798992004),(71,1144050654995292213),(72,20771337609746077404574621685728288776),(73,1888128052135161224469399765739631466497276141901199908868),(76,7121298997547969659037),(77,1416267478904515311246132898013367328699752473),(79,8117504253867792375965),(80,572025879401078832),(81,515044717463179285298995593348),(82,1216014784571498502),(88,1144050649156476981),(90,20771337532985029961486886357293924358),(91,1441196415341699081),(95,16710533160),(98,9150598491436335333521),(102,140200686117036),(103,2576128492271936299822960615956505),(104,1148548762098589886),(105,1117019716550607063),(112,1253428),(114,170158797820741757707687475590031625887752),(115,1089588),(116,20771337624602265345131657250776227862),(118,12483674284),(120,12953575596),(125,140202833682589),(127,9408879909721375940648),(128,16644251676),(132,57430765657760713921446034),(133,140204578291884),(134,123709890969806),(136,571992890495377430),(137,16644644964),(139,124259512311860),(141,968374534258720808),(143,136902620020800),(153,17047003262),(166,15237582622516415488022),(171,3579082721601907925009),(174,7674638251220450508936),(182,1116976828616810589),(184,9150657026126594252839),(195,1253510),(196,1135017615338299433),(198,7674714813513627435144),(203,51509734987502575441508606129801043986),(204,140200551833772),(206,139101174472878),(207,139100905914420),(208,1153061707239112876),(209,1139521219596877969),(210,15534000530144222322713),(215,1139537714687434804),(218,95118829191208),(219,95118829854760),(220,140203236368577),(221,125905154768936),(222,1148539963723669556),(224,127008962437172),(225,774709854475821097),(226,1139516820946296884),(227,1026911433608568873),(231,9408744807232529891380),(235,100617059360808),(236,96218475716648),(237,127008761045032),(238,100616522227752),(239,127005875298344),(240,127004801294376),(241,169332105977901),(243,1071983718196174983),(245,136901412487222),(246,68725987065947),(247,1035923583015108649),(248,1035927981531652230),(249,9150449853405432553513),(251,136354877481001),(252,16711606425),(254,38387195225429859092668478),(255,548888),(257,140202833731774),(258,1148524020200898612),(259,4686035996357056454709),(262,6789194543930004275240),(263,828759099600830504),(265,828753601908244520),(266,828759099600601128),(267,828759099466383400),(268,136899399221272),(269,940872212478506147679471943739),(270,4259615214474626482376950595803867541219426348),(271,38085074311363111413989420),(273,7674624745369370665000),(275,69520023849412203543560232),(277,4612140935322240917521),(279,1148557006153965620),(280,140203236270257),(283,140204444344510),(288,13355761716),(289,12819341489),(290,1026941675346919556),(291,124830113842981351662739478),(293,6789226069126456344616),(294,6752314559432829083688),(295,4612122903329531928605),(300,4095636594410358448172),(304,1720444885033271343),(305,9445881521648483180752),(307,1148557008704413871),(310,2150098843603716459575852614696964),(311,140204712902876),(312,29059702849),(321,12819292332),(323,11879702568),(325,139103590424753),(326,12483698833),(327,1148513574035103796),(328,7674624743720103247912),(329,11879686184),(330,1148544913472233662),(334,12953460776),(335,11879456808),(337,9150449853403419287593),(340,15975429841075831218202),(342,35738087776278),(343,69820151992639304294129689),(344,12282388532),(348,1144051203006005272),(349,1153060607593136285),(353,999920078253678746),(354,1035937878343417897),(356,12987079838376689066064),(357,8194549097123622713822681160474664),(358,1117016417613045964),(359,9408668240538688847912),(360,9335079445721493610551),(361,846777896962129972),(363,15237582629110666403887),(367,23689863218),(368,140754602909879),(370,472950223541218124266982146088),(376,106115288719412),(377,101717106917416),(378,7563885725885284810792),(382,101717107744808),(383,136901614297128),(385,106115287646248),(386,846777896961876020),(387,9408771827179080302737),(388,136901614051380),(389,139101174177832),(390,1144040762612105257),(391,314474552969070140199497277476),(392,139102986444974),(393,7084382990301290471465),(394,519972560685230348484481522552444830597164),(395,139101174423705),(396,8523265057949247438998),(397,1031448572635545640),(399,139101174431904),(400,1031427681042202664),(401,1153060607593136180),(403,14362550358),(404,8301967162414870962312),(405,2555846072995808093765112258986025),(406,15168135323),(407,1139547058992586925),(409,123708011642932),(411,17114325164),(412,1153061707239055532),(413,139100906020916),(414,140750441873565),(416,16980386007),(417,139101174472756),(418,7674764375102713897012),(419,139104932274228),(421,176480005750876),(422,1139511322648936488),(423,139100905775156),(424,75320909086745),(425,9445872512798283079868),(426,1135012671898484789),(427,15033171992),(439,1148557009174061108),(440,1013431975439507609),(441,9408879935014238224577),(447,4021840609816753848364),(450,140203236532439),(451,77076695566629534834950196),(453,140754602811564),(455,77380587633868878200316097),(458,15237582629114357489719),(461,1441221704109383721),(468,563003285842878534),(470,8301904129064732852369),(471,12483698728),(472,1491011),(473,1585320400987480137),(475,846777897297674292),(476,56221839806623085169639464),(478,77380587476217597977329704),(479,77378373754336014173110312),(481,1648378493358686254),(485,103372308125991632708026390),(487,136896043286552),(489,1540284404982276118),(490,9408668240540165390376),(495,423386198627786759),(497,262474421489161483201370275844),(498,1139536060319146121),(505,2576128492271235292022411834400793),(508,1148524020133707828),(512,572025878461554750),(513,51682885181459),(514,16711606324),(516,1265580220942393389),(517,76473007555196150827106344),(523,936859236700463144),(525,140204712501300),(526,9445602263833748308020),(527,15053020595190753755202),(531,9150566955790159380496),(532,127008962724045),(534,1148556458747240655),(535,999917328266313860),(536,1148544913472086056),(539,193520556818509),(540,114860939934234693262360653),(542,38387896242242555669504073),(553,29319919527919614859599897),(555,1135044007576961048),(556,238713322655129605),(561,9297978738109105840181),(566,8701468188776658315400228334968857),(570,75864707303714712369528861),(571,1153060607593127988),(578,262470492148165809933201719312),(582,8191286718313780134033),(584,1153045213423935648),(586,14647106643980540108804),(595,1116972981668667524),(600,19647332212727235012272150),(603,15237433991083321770006),(610,1117012568382734481),(613,129661795582611912733114394),(614,905329640322834567),(615,819739251532431414),(616,1711436585126076445),(617,1139537705760907317),(619,828757448319205416),(622,8052730660229118212312928069328921),(625,563003286044172317),(633,792723703497818151),(642,15369609380),(652,274854728797776962301364633666),(653,311992929939422362203222278210),(655,1153061707440529568),(670,77380587570812985120686132),(673,8191223667918795579534),(684,1153045214564720793),(688,846844687403910876642362712089),(702,38387195238940657437827097),(704,292768064196722724),(715,14906410433264178700305),(716,33551455035463848864268334),(718,6490685541978368007296442444554281),(719,140202833707198),(720,16711688232),(721,436900847075991600),(726,1148544912465666193),(734,138546787024920),(735,16711360564),(747,1148544913942257870),(748,127008962355252),(755,15090877874001274216489),(758,4686035998007800373303),(762,140752589611168),(775,140754199715892),(782,27917819952),(784,140203236507841),(807,115465919361883271307444302),(809,12986944728738600427593),(813,112713431982120),(826,1153061709118496958),(828,123708817023136),(832,5030594710340632617528804766785671),(837,122609976590540),(838,136903559987286),(840,140203706269883),(841,1787965337157812228),(842,122105418783589787157012497),(843,1823994134176776196),(844,1842008532686258180),(846,14362132566),(847,126450682527768),(848,1769972931565568044),(849,572025878327337022),(850,3547445),(852,16711606312),(853,11437445226701668032534),(855,3350799),(856,3481873),(857,1396149973036507155),(860,77682302390743850795761800),(861,3514649),(862,3547417),(865,2629917),(867,175926222856209),(869,421971238626495623837783361260723659489286),(870,15385147558008279416877),(873,9150287691929185165399),(875,1783483730447679532),(876,14499618272979467206722),(877,1819512527466643500),(878,1842030525603495980),(879,32038674262801896899411984),(882,572025878663102551),(883,391842307055493139),(886,436896997912944662),(888,208915598680155),(889,16711360552),(890,3547447),(892,14942340130748496445506),(893,136904633532512),(895,125909048418501),(896,32946918338680239438708780),(897,71946615422695656987404639681611186180),(903,3547457),(904,3252549),(905,127008492937351),(907,136352931569705),(908,16644882473),(910,4685909891719199383574),(911,14094753694022233497647),(913,140754199715880),(914,1135033008501088297),(918,4612122919274463797284),(919,3514711),(921,58336316175706580385792040),(922,154485746114577),(924,139104932274216),(925,139103053660364),(926,35736879570961),(931,828757450198941736),(933,3416421),(934,3449189),(935,8993669172),(936,6493974569610130808872),(937,7416419880578057297960),(942,495228912380657396922425835560),(943,762604010232545085105524555817),(952,1153045214631919776),(957,8449401510561984184360),(958,136354073264332),(963,1204276),(973,123709756670112),(985,1116993323170717828),(997,38388006882169101574660118),(1011,140202833838287),(1013,15053034108739421585474),(1024,9150490364358582894632),(1034,1387164214124494853),(1040,175930383802423),(1051,47832447229977),(1056,1071971074282225837),(1063,1035945575529382021),(1068,96721740135360661652807745),(1103,1720444883154198590),(1106,136349240836228),(1137,169328750534692),(1142,14093884496543895789647),(1147,1139541562978214096),(1151,12618144960200965808201),(1160,1720444885033271358),(1161,125908712800453),(1165,3383639),(1166,3383607),(1169,3416445),(1171,1589839396126687324),(1172,136352864460901),(1181,572025878663118877),(1183,8412152194057900466201),(1185,17114833101),(1187,3383679),(1192,101715093749800),(1193,869295893421146248),(1196,2892061),(1197,136350247157824),(1198,4612235513111626752041),(1211,936844940499099784),(1213,1148519072331612310),(1214,1139534965237014675),(1215,3579091739247999860806),(1217,3514721),(1218,2892097),(1219,3726535066005522481193),(1221,101709120864280),(1224,1720444885033402462),(1225,55011880739633654970171446),(1236,1860020734655873062),(1241,1153060608666992819),(1243,262470492037476332793191841836),(1244,2089209),(1248,1148524020201029785),(1250,1585336894333083677),(1255,3416373),(1259,4685936901221664596009),(1262,855771900198150286),(1264,140202833739929),(1266,14906410433264178700329),(1273,20871389246),(1275,25568911410),(1278,1711437685778554909),(1279,169882936098908),(1284,17114554525),(1288,27649384510),(1289,571992890495352870),(1292,42207532655818064223487422742362464392),(1293,628941247698974383220416757902),(1295,2072825),(1297,176480005865564),(1300,13758963848),(1301,37783433305389451108974621),(1313,563017030140919888),(1314,169328482099236),(1322,208915733127260),(1323,563009333559525456),(1326,436900847075991614),(1327,4612235510912603635741),(1331,140753461969069),(1336,563017030878896190),(1339,16711688375),(1341,139104865722574),(1344,16711950520),(1349,1261030437330010129),(1354,71939609054679745840750600),(1358,14610298737421724516418),(1361,141303955308668),(1362,1540300897656692758),(1375,140203706245310),(1376,3449113),(1378,122414069741461539647537158),(1379,140204712960188),(1388,8032705751221024315005589015511069),(1391,15237402456538739040278),(1392,292760365736050696),(1393,1261048030589820950),(1394,572025878327337015),(1395,1148555359906676919),(1396,292768064330965030),(1398,194072191664181),(1399,1157563659410440256),(1407,62870636617056572025143429),(1417,1720444885033402430),(1419,391848905870336025),(1421,17614238560735380225243086713983975468),(1423,136349240819719),(1424,1148554258851373191),(1426,16980222153),(1427,136354408882380),(1434,136354877710377),(1435,25503432811),(1436,8781663611061588770958),(1438,208915598639163),(1439,74961075566961964667256977),(1440,136353871487108),(1444,15101255863),(1448,210015244607582),(1451,175926222889001),(1456,1148555359436914878),(1459,15089828501747556081668),(1460,140204712624301),(1467,4095636594410358423596),(1471,572024229194113086),(1479,1153027620231151761),(1480,15369781381),(1485,136352864444457),(1489,136354073288905),(1493,16980385952),(1495,1585335794821480477),(1503,4686035998006323953693),(1504,140752589643936),(1505,16711688244),(1507,4686035998006323896349),(1509,4612172442925433020438),(1510,37782510824075525693349910),(1511,563009333223759920),(1517,1035953271506206761),(1518,124826276812127629019258942),(1522,7674638256168252850309),(1523,175926222888977),(1529,1585320401457192977),(1541,101165338599559),(1544,4612122919274464075798),(1548,129757876101284),(1549,129757876101316),(1559,563003285842878486),(1560,1153045214564786336),(1572,1148544913740783817),(1573,1153061709118496990),(1576,140754602811582),(1577,1139548160517439645),(1582,2576128491667288936085707345477676),(1584,14430101654),(1590,2040033),(1591,14899929223),(1593,2040001),(1597,139103590695076),(1599,140203236565127),(1601,1261048029516054545),(1602,20669980725),(1613,1148518522240155798),(1622,1387164214258737193),(1624,1040432681274671254),(1625,1010196854899879905402200621122),(1628,15237433991081979469849),(1630,62266801009150399167463567),(1633,563017030140936221),(1636,127007486189734),(1637,4686035998005518434333),(1639,139103724937380),(1646,1585320401322975249),(1648,77078319199902630703136940),(1653,127001042673703),(1654,1035911483957256216),(1661,119687567288493311217205314),(1665,1144051204818452534),(1671,123709823656081),(1677,14905541226988472623148),(1680,140754199961753),(1688,169331569106985),(1689,169331569106989),(1692,9408708772937214402710),(1695,1035953273653952553),(1696,9445602263833815474336),(1697,140203236565190),(1699,1013423728363749521),(1700,855785096552431751),(1701,14905446628856175190060),(1707,140754602934447),(1710,1878069770264682532),(1719,1144040757645844521),(1722,136351724003460),(1723,428359293447726618612752400430),(1724,136349710737540),(1726,153937466810393),(1727,136354543165644),(1729,140204377366732),(1730,1116984526607818884),(1731,1139548160047980764),(1733,31133418946813199999688726),(1734,172884213794315999365151217887529065201710),(1738,7674777876553801015432),(1740,140752589529248),(1741,37783433282871452972195881),(1743,1117016417277452492),(1744,1040432131183337622),(1750,1139536614907412644),(1752,15237474527328594223126),(1753,423386197285609494),(1754,963883583378350223),(1755,136352864460841),(1756,136354743263273),(1763,8818115691462561349724),(1768,10330568524684251570193),(1769,572008834085142581),(1771,1026930673116053545),(1774,1117002668414541833),(1775,828762947488784520),(1782,936859236700463239),(1787,1144040757645615145),(1793,1585320400316342301),(1794,17114456257),(1795,515045625780947561594479673489),(1797,936859236566245521),(1803,69823350890549),(1805,17249050688),(1809,900819987944882217),(1810,38386973832963681350492185),(1811,1035953265466482729),(1812,126459138613289),(1813,136354743509065),(1816,1720444882952609847),(1821,127008962633926),(1825,123709488177345),(1828,292768064330965014),(1832,1585335794821341257),(1833,127008962699471),(1838,140202833797255),(1840,1144032512986611838),(1841,436899746288967697),(1843,1144037465621446861),(1853,572024230267854903),(1856,9408879935014238273736),(1859,119996218165282677155110930),(1860,136354543149262),(1864,12987079838376689000521),(1867,855785096552194183),(1868,1286196),(1869,138555176222816),(1870,16912449632),(1875,140754602909886),(1877,4612140932571649646633),(1878,140202833682585),(1880,1148541614937571529),(1881,38388006895679900658098201),(1883,1002769214664167623753611198530),(1884,1445725305884565583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260c38380b70a91 0x23ba054c6e9139e 0x2a4699805b0126 0x109c45188f50122) (w 0x232c028808f1412 0xac47280370002 0xc01187c300be 0xa940ef8c9a8127)) (q (w 0x24405482c10126 0x8c47a88a3084e 0x2824075883710de 0xdc6d98051011e) (w 0x4465800300be 0xa3459f40918f86 0x1cf44bd879d056a 0x28245d180910546))) (q (q (w 0x21bc07580d9011e 0x446588371b66 0xdc01187c30726 0x78a047c00300a2) (w 0x9f438380a1139e 0x1a4c34b86d70b2e 0xa4402c405b80b6 0x1663ce849b084e)) (q (w 0x7bc36b82331961 0x17417686810d26 0x1e744bb80590546 0x3cc05a805300b6) (w 0x228c6d9840301d6 0x8c24d839311ea 0x1440bc80011196 0x385c437808f11b2)))) (q (q (q (w 0x374c1b0836706ba 0xc01b805f0f86 0x3ec01140039206 0xc04788d900a2) (w 0x286c2378db48007 0x254c06f8d788047 0x221c1858002806f 0x1662d7802880a3)) (q (w 0x22ec6dc805d8516 0x5c4024808880bf 0xe7c2e680d704e6 0xd4c18f831101be) (w 0x72c664817d14f6 0x247416c82db06ba 0x32b42c886e311de 0xac4728003054e))) (q (q (w 0x12418b886e8093 0x386c028800300be 0x1662024c8871202 0x2a94130845d0ca6) (w 0x5344c183cb096a 0x1dbc3bb891b128e 0x22ec45184e513fa 0x446589030a22)) (q (w 0x270402fc10100a3 0xda047c003053a 0xc4a8808f010e 0x402047c049110e) (w 0x232c48185111276 0x240a048c0030002 0x24e28485110c42 0x239432e81ad08e9))))) (q (q (q (q (w 0x19cc1b985c90702 0xa9c2c988ef00a2 0x22ec00182f910de 0x10e43af40518002) (w 0x1dbc371873f0c66 0x2ddc2708d9a8153 0xf4c25a845d0b32 0xda4054891b029a)) (q (w 0xa9c30b87cb06d6 0xc02881008153 0x1f8c2728c1080a3 0xa057c673067a) (w 0x8c4477405f80be 0xc02f89c11b6e 0x32b4089405180a2 0x21bc35586ef139e))) (q (q (w 0x23bc028800305f2 0x23bc38b805080bf 0x14600088cb0126 0xe040dc8d830529) (w 0x15dc05489030127 0x228c17c805f10de 0x14400180011196 0x17c057809080bf)) (q (w 0x14602880011196 0x133403e80d71149 0x1440474037806e 0x2402024c8870092) (w 0x14600188870616 0x240a02fc16d0005 0xa9c14e89c100ee 0xc4a8805100be)))) (q (q (q (w 0x1b4c4814077910e 0x75c14e89c10132 0x1dc437837905da 0x254402480eb110e) (w 0x14400088cb0006 0x32b402e88e480a3 0x17648087490d4a 0xa845c78a190339)) (q (w 0xcbc2478d9480ef 0x1de150807701e2 0xa8403b805907c9 0x144402e8bf30f3a) (w 0x5f417c886f1206 0x14fc46588bb0006 0xc4202cc0011202 0x38146c18a7b1aae))) (q (q (w 0x3ac70d80591286 0x2404024888700a2 0xc441c781e680b3 0x10545d184a90c46) (w 0x37c04483f11bda 0x386c59a813101ae 0x240402c802b11ca 0x166001888700a2)) (q (w 0x251c5228e310d95 0x1de43b786f50d4a 0x185c02f805d8c6a 0x23d445189030a22) (w 0xbe443780f901ee 0x1de00088cb0006 0x239430a89ff1959 0x19cc00083730cea)))))) (q (q (q (q (q (w 0x1dc1c0816d03ee 0x22ec00182f910de 0x164443804900a2 0x2914718819680ef) (w 0x1bd4352894705ae 0x17c31a87790ede 0x232c47a85110c2e 0xc17c886f0002)) (q (w 0x240c049801680bf 0xbe443780f700be 0x1dc00180011196 0x144024888700b2) (w 0xc7c0b68900802f 0x185c02e800302fa 0x23d445189030a22 0xc7c48080f901ee))) (q (q (w 0x4465800302fa 0x270411881f680b3 0x16645d800300b2 0x17644383171201) (w 0x221c02c886f02da 0xc0248051002e 0x8cc18e86a080bf 0xc6425284cb0eae)) (q (w 0x164c47785990786 0x9841648e9108fe 0x251c4c189111322 0x17c31a876f0eee) (w 0x240c288805d0c2e 0x3ac00188f51146 0x21bc00088cb1176 0x124028801700b2)))) (q (q (q (w 0x19d40fb405d910e 0x19cc69c837b0c0a 0x22ec02c886f00ba 0x12407588870006) (w 0xa024c01700a2 0x12400b8887006e 0x35c06f84a6802f 0x385c00b403782de)) (q (w 0x93412540499206 0x14617e81df05d6 0x32402cc0a7030d 0x11e40bd808100bb) (w 0x2fcc2a482750f3a 0x2f74382873f0732 0x17e45d89030a22 0xbf42c7840b11c9))) (q (q (w 0x23bc02f835d020a 0x24ec480810500a2 0x22ec4818511002e 0x12443780011196) (w 0x37400140518006 0x146028805f8fc6 0x399c26a84c50145 0x2294053816f02ce)) (q (w 0x1de0bd80d701be 0x1f645d859300a1 0x380c4e283b3083d 0x23e382873f0bce) (w 0x2465f989850d8d 0x193c4e785fd0581 0x1b642ce87570e0e 0x144470189c50766))))) (q (q (q (q (w 0x1da047c08f128e 0x1c3c1cb835d0296 0x23d403e808f0e92 0x12443781051146) (w 0x22ec02880910f3a 0x240c00b88cb0a22 0x1de000853f0006 0x38ec489897d0111)) (q (w 0x1a42d78c1b0aca 0x8c03b83e500ea 0x1d24387839706ba 0x2443ce817b011e) (w 0x2404082807d11de 0xc47a88a31276 0x12443789030a22 0x14fc00088cb1176))) (q (q (w 0x8e02f801700a2 0x35c06f8b1f007d 0x23d4451802b11ca 0x446589030a22) (w 0xc00b802307fe 0x1d22011c0030202 0x29ec66e8c5104e2 0xfe333826f09b2)) (q (w 0x22ec28480170046 0x13945768cdc8093 0x12645d80491202 0x2b4013c02716d1) (w 0x9bc53d838b091e 0x8c14f86671286 0x1e740bd85090296 0xbd2028c0030092)))) (q (q (q (w 0x169c52b4069812e 0x2540db847904a6 0x51c07640778446 0x5bc0b5877d0156) (w 0x381a03ec17b091a 0x25640a8408f891e 0x30423c808d0a96 0x24609b816517ca)) (q (w 0x198c2f18aff0039 0x24401881f10342 0x23c3be862716c2 0x1a403b833700fa) (w 0x2040bd814b000e 0x1e14f890109ca 0x4dc0a886c3072d 0x5bc0b4808d06ba))) (q (q (w 0xbd200ec0a70ea2 0x514076877d013a 0x5bc0b580ab0286 0xc6040817b091a) (w 0x160457481a709e5 0x74044803106ba 0x139414f80071af2 0x204028890106aa)) (q (w 0x1424024879d02f6 0x52c01183930006 0x1e00b886f054e 0x29ec52e835d18a1) (w 0x250c6c1826f09b2 0xb7c5d7401d8cce 0x8c003801d1202 0x1e00b886f054e))))))) (q (q (q (q (q (q (w 0x123c0568299004d 0x1e7453d817b0716 0x199c4a1803f04de 0x290c6cd8b1a804f) (w 0xd741b18b610c2a 0x164c72482ad11de 0x22ec01188f51146 0x24042728017054e)) (q (w 0x142402c816e8063 0xfe075800302f6 0x8cc30d81ab04d9 0xcdc52f858115d2) (w 0xc407b803f06ba 0x240427281570f3a 0x1424285850f004e 0x8c00188f51146))) (q (q (w 0x22ec43782a70296 0x5c00380011196 0xd8c0d587028063 0x1cb430d874901ee) (w 0x330c5d78c1114ba 0xc400e890109ca 0x8c47a886f000e 0x1e00b80011196)) (q (w 0x41417e874707a9 0xb3c1ea807b036e 0x2b9a018c10505fa 0x42c04b84990d72) (w 0x5bc055833900fa 0x1d41c6810502f6 0xb842f18abe807f 0x2540a480cb0093)))) (q (q (q (w 0x1d401f82250532 0x4140bd816b0012 0x71c1294009871a 0x4c04e85b91d02) (w 0x326c076828d0efa 0xadc0a1814512f6 0x2ac05380090112 0x5ec183816f02d6)) (q (w 0xd5427281570f3a 0x52c1c980271202 0x1c0188105071a 0x22ec00b80030046) (w 0x9ec10f40098002 0x29742d1861b04ae 0x7448084e51986 0xb5401880090a12))) (q (q (w 0x192400188f5000e 0x25fa003c0170046 0xe72004c4e509c6 0x17a009c3970d2a) (w 0x299c1c54007800e 0x9bc53d85cf090e 0x186c52f401d8cce 0x9e37c89b71a96)) (q (w 0x20546a584951c91 0x4c38389cf0d9a 0xa9c1158cfb0df2 0x4e287850b09ca) (w 0x4c3ce804f030d 0x21bc46588f51146 0x5c01588e50002 0x360c00e8901010e))))) (q (q (q (q (w 0x8c00380030cb6 0x16a44fb84d08027 0xc61b182a7004e 0xfe366827d0c39) (w 0xc627282a70062 0x57470580331af1 0x5ec14f849f006e 0x93c3f140338f3a)) (q (w 0x360c00e8901002e 0x8c00380030cb6 0xf6424a84b6806f 0x18d420b81b10ede) (w 0x18642528ba31456 0x446588a30986 0x2394001886f054e 0x14627280070056))) (q (q (w 0xc423e8aed0a8d 0x23d445186d700a2 0x1394003802b11ca 0x21bc1af83631202) (w 0x21bc153803f002e 0xcc48084e5002e 0x74009803706ba 0x8c043865b1b06)) (q (w 0x4e3f18003000e 0x1e7400ecc0b030d 0x4c0f9898704fe 0x21bc15380170726) (w 0x1c01588e50006 0x61a009c00301ba 0xbf442787b30ea6 0x4c000808701fe)))) (q (q (q (w 0xc600180070046 0x20c24f817b00b9 0x1b1c1ce879d04ea 0x1f8c2728d5d0e0e) (w 0xc40d680170006 0x2404003802b11ca 0x3740118013008e 0x1ccc0c340078006)) (q (w 0xc44380df1af2 0x2f046cf4013800e 0x5fc33889e11b32 0x4c43780b1002f) (w 0x4e001800711b2 0xbf40bf806f1bbd 0xc009800711b2 0x19e46bf85588027))) (q (q (w 0x1c46c81910d12 0x385c44340238006 0xc643780238046 0xc003801711b1) (w 0x4a00bc0311206 0xeb2018c8bb03ee 0x912019c2f90542 0xc6412482511832)) (q (w 0x35042af80df0f66 0x5c0c882f90d12 0xde00388d90006 0x3a242358e3b1b71) (w 0x1a2445d80130ab2 0xdc00388d90006 0xdfc1b38314806f 0x69c0e188e30466)))))) (q (q (q (q (q (w 0x137c27380df1832 0x248c2ca8a5511ca 0x1c1c2d38947139e 0x9fc36380a10e0a) (w 0x228c3ce8037110e 0x240430b80130006 0x232c00388bb09a6 0x36e201bc9030002)) (q (w 0x12843cd80c50852 0xdc0c788bb0026 0x1c46c87e30062 0xaa45bb403f8006) (w 0x2c4c11981370e3e 0xa0c0b4870f128e 0x2b43bc876f06ba 0x295422a852b1a8e))) (q (q (w 0x41401f84d91d12 0xdc0c78033110e 0x15dc26989010c2e 0x446589030062) (w 0x5c00388d90006 0x175c47240178fc6 0x22ec00987e70b2a 0x1c46c8031002e)) (q (w 0x122c1318c4a8067 0x236401886710a52 0xca00bc017000e 0x1c46c80171d12) (w 0x42200bc00301ba 0xbe41bc8cbd13ba 0x34c44724031820a 0x8e01189028067)))) (q (q (q (w 0x221c26c8a230d8d 0xde24d83710aae 0x1c1c4e7802b0065 0xc4443827f073a) (w 0x8c43780370a56 0x5fc5d589010c2e 0x236400180170026 0x8e3ce8903000e)) (q (w 0x343c0c684511afd 0xc6041849d06e2 0x4c01881f30039 0x1c46c8023002e) (w 0xca474440138006 0x5c0418013020a 0xc00388d90046 0x4c51480c48027))) (q (q (w 0x8c00b8083093a 0x3ab4001800711b2 0x1c46c8003002e 0x1e0fc88688007) (w 0xf3a009c1ab08b1 0xc00288f31c2e 0x20dc3728872802f 0x164c434401d89ca)) (q (w 0xc9c3db402390c2 0x1fc03980888063 0xde26787ac8067 0x21ea01fc0f50221) (w 0x14600180010b42 0x218a02cc5130879 0x1440018e170d52 0xc000868d0002))))) (q (q (q (q (w 0x164c01588ae80a3 0x1446288c300bb 0x1644000800300a2 0xc0288005118a) (w 0xbfc30640518002 0x1a633b8aee80bf 0x216a037c60b0005 0x1bc34286a9106e)) (q (w 0x68203ac0510006 0x1de284850f1aee 0x3a6a02dc40300b5 0x21a203dc8711c4a) (w 0x14403a8005007e 0xea404d407d8006 0x16c072407f87ba 0xd841b386e509c2))) (q (q (w 0x13c3c785110802 0x36401980890076 0x1f44430802b01c6 0x21ac432801d00fe) (w 0x1ec1d8866d007e 0x14403786770d06 0x7603e80750006 0x23cc47e80f501d1)) (q (w 0x74551887311ba 0x19b403a80050762 0x144001806f0d06 0x3a200ec0030d52) (w 0x7201fc88d116e 0xc4c308404f8b26 0x47400e800318e6 0x22fc01588e880b7)))) (q (q (q (w 0x16c53b888080df 0x33a02dc003000a 0xe4713407580ae 0x19dc28182bb0442) (w 0x23ac02d80750fbe 0x14028801d113a 0x3ae44f240398006 0x3bc03ac41f0d2e)) (q (w 0x136c0098db316ce 0xe4478801b09c2 0x192400e851107be 0xc00288eb113a) (w 0x1437d805b00a2 0xec044401b8006 0x36468d80e30d2e 0x4c5bf895d0fbe))) (q (q (w 0x234c2888ccb0dce 0x23c434181ad0c2e 0xac50f860b11be 0x6c63988b51102) (w 0x74002889d11d6 0x13c00dc0510006 0x21fc2c8801c8073 0x31cc43c801b0056)) (q (w 0xa01dc0030072 0x170c187405b943e 0x1b6c1f1841f0352 0xd842708b670d2e) (w 0x4c07780f306ce 0xfc20086e503da 0x1d201fc511117a 0x3bc07984e116ce)))))))) (q (q (q (q (q (q (q (w 0x3a437281ed0026 0x62401f40138a22 0x6c00e801300b6 0x4e01d80510072) (w 0x223401585911131 0x1dfc4918b368077 0xec0098b51143e 0x6c028801d0a22)) (q (w 0x3a009c0030072 0x31b4468400f8056 0xe40098591001e 0x4e001801d0036) (w 0x6e00289b911e5 0xe602780130006 0x7401dc59100dd 0xc00980390036))) (q (q (w 0x21a2009c0031372 0x23cc0fc801d9c2e 0x4c00283cf0f7a 0x184c00140398006) (w 0x1f4a01fc0131316 0x1a43d780dd1276 0xc428880030d0a 0xae401f80010026)) (q (w 0x321201fc0130006 0x14441b28bdd0dc6 0x1f1c02f87ad009f 0xfc01c80030e46) (w 0x14600080130062 0x4c551845708c5 0xc202fc0030cee 0x13e0008013009e)))) (q (q (q (w 0x1eb4034c0dd0fa1 0xf742888009009e 0x13e00080130062 0x13c03ac6f30f8d) (w 0xfc028805f0006 0x26da027c0130072 0x1c7c26d821b03c6 0x2954319843911da)) (q (w 0x1a94491873f0f06 0x1cac48d872f0e1e 0xc428881ff0e62 0x1ee30b80010026) (w 0x1b9402c8eb70595 0x23fc25a80eb03fa 0x16630b851107ba 0x1f1c02c858f00f5))) (q (q (w 0x13c0fc82ff0f7e 0xc0ff805100be 0x4c018803f0072 0x340c3e340398002) (w 0xc2c983ce809f 0x1ef2028c0390026 0xe400180050b26 0x348400e40598026)) (q (w 0x1402c80510cee 0x24ec34f401d8006 0x1444002801d11e2 0xc00080130062) (w 0xe46fb80390b26 0xc4dc8003000a 0xc2888074803b 0x600080130062))))) (q (q (q (q (w 0xc63da802b0f75 0xfc02d8e171209 0x7e439c88708073 0xc0098039010a) (w 0x4c10387c68073 0xe401f80030de6 0x330c034403f8002 0x13c042861703f2)) (q (w 0xc0008039007e 0x600189b90026 0xe600180130431 0xfe1e7859100e1) (w 0x13e009800318e6 0x1ba00bc013002d 0x744153801d1426 0x13c00b85910002))) (q (q (w 0x5e00e80010072 0x5c02d81f910e1 0x1f1a00bc0030072 0x143de87af13ae) (w 0xfa01cc0130006 0xc63980390026 0x1401e88f28073 0x275c01d403d8006)) (q (w 0xe63178039007a 0x143de85910061 0x1a018c0030026 0x7e401b4007800a) (w 0xe401880070b22 0x4c00e8003002e 0x600189b90002 0xc0098c6d06ad)))) (q (q (q (w 0xec423640018002 0x10a4006400385aa 0x4e19682c2800f 0x34200bc4ff0e75) (w 0x1dc200ecc490baa 0x1a2a018cc310922 0x282400640378a6e 0x13846594039803a)) (q (w 0x10b4275810c8077 0xf6296802b1d62 0x314a01fc00101c1 0x16fa027c001069e) (w 0x41a340518002 0x3b4000811680b3 0x394c0ed831b1226 0x16e00085650bb2))) (q (q (w 0x1d3a02fc67f0779 0x1a6000811b01ce 0x6ba037c0011d31 0x1bfc63740718002) (w 0x43c380e70112 0x17e000805e80eb 0x23c203dc001017d 0x240403d80050e4a)) (q (w 0xfc03d87c280fb 0x20650f88ba80ff 0x180c02783f30fc5 0x23d444385af18f6) (w 0x20403483b10376 0x2c48180010056 0x4034807b10de 0x17a005c07d00fe)))))) (q (q (q (q (q (w 0x1f400580010376 0x2c00888d88017 0x7da005c07d00f6 0xac45d807d00e2) (w 0x2e03e8a1f0016 0x1e1c14383b91149 0xc84073819f0676 0x6ec2be886f05e6)) (q (w 0x333c47740118002 0x4600081bb0022 0x13dc00081bb1b59 0xfc3e1801111b2) (w 0x46480800b1196 0x2b1c014833b075d 0x401585af0cce 0x221c00889031202))) (q (q (w 0x13e30f8b7e8023 0xe6c56286d71a36 0x1d2438786bd16ae 0xf7c26e840315b2) (w 0x17e45188f50a22 0x67c2c9826711dd 0x1f8c02f8903158e 0x401588bb00de)) (q (w 0x2c465803f0f86 0x2e00888871202 0x244c24585d311ed 0x361c19186230a7a) (w 0x236427b85af0cfa 0x2e00089010016 0x16bc70d828b0051 0x240400583930056)))) (q (q (q (w 0x1d72005c07d143e 0x83c11382170326 0xa7434485f501ce 0xfc01581bb00b6) (w 0x1f0a008c0010606 0x41994029807e 0x14ac290800680bf 0x1c600080e6800f)) (q (w 0x297c03ec06f0fc5 0x2364005861706ca 0x2c9c2a1808a80ff 0xdf402182691682) (w 0x83c07382170452 0x221c181829d044e 0xa408e82d500fe 0x16c0dd85050056))) (q (q (w 0x1d402640438002 0x1e1c452404d8002 0x377414f877a80eb 0x240a029c00100a6) (w 0x12ea021c043009a 0x8fc012404d81d6 0x1a6402983c1047a 0x72c0e984ab043a)) (q (w 0x136426f84e70fd6 0x1345728bcb05ba 0x1c2c48e89470d66 0x2dfc2e185c50e0a) (w 0x185c1b28e7b072e 0xac47a83b10ad2 0xa40dd8505059a 0x2c16a8011110e))))) (q (q (q (q (w 0x23bc0218e990fc6 0x4600088cb00b6 0x444818e5d00e9 0x4465804300e2) (w 0x18e472887008023 0x1af420489230e92 0x1f42728d7d0d6e 0x30bc16a83b10ad2)) (q (w 0x4407a800b0dda 0x236401588bb0052 0x10e0008786804b 0x39c10b8d85041d) (w 0x6ec1818043053a 0x94026c8870002 0x14e56f8a10804b 0xd741b2859f1205))) (q (q (w 0xf7407a805280b7 0xa401580111176 0x940dd850500b6 0x3d45e540538002) (w 0x14c4778c190b4e 0x6ec005850500b6 0x401280290022 0xac6db8011809a)) (q (w 0x1c4c12084c0804b 0x34c5c885311682 0x9447780010aca 0x17041ca40259196) (w 0x3d40938a950d6a 0xaba026c61706ca 0x4c3be405389ca 0x17342e580ed1d12)))) (q (q (q (w 0x1ad448e891b0ac2 0x236400385d90aca 0x23bc03787e300a6 0xac45d80110b26) (w 0x40058029004a 0x12841a28b8e800f 0x3d40038c830f3a 0x3c402988d90d12)) (q (w 0x1f8c02688870bb2 0x942c988ef00de 0x4401588bb00ca 0x19e4000800b0052) (w 0x194026888712b6 0x1bc3f1805311b2 0x22ec008859311de 0x2c01480250056))) (q (q (w 0x31fc1208d42800f 0x164c47780071206 0x401588bb0022 0x84c1218e96800f) (w 0x40ee82f3041e 0xc8402180e7114a 0x4003886f0376 0x417883328023)) (q (w 0x22ec2c980108027 0x21bc0e088ef0056 0x1f62003c001000e 0x46458806f178e) (w 0x164c0378a5f0fbd 0x4402583650c2e 0x1ec01580050046 0x1c636800b000e))))))) (q (q (q (q (q (q (w 0x3984630802c8023 0x1c44dc81330a0a 0x1a008c011000e 0x174462402380f6) (w 0x440118007000a 0x1463982c48023 0x4401180070056 0x1ef42c987b48023)) (q (w 0x17b41ab86830c1e 0xb72012c001000a 0xb607a81d113e6 0xab422f827b04b1) (w 0x19473d8ae10f96 0x9407a802d116a 0x185c01180050022 0x1c01583650016))) (q (q (w 0x26e42df87c6804b 0x12e0128001000e 0x10cc03b84e308a5 0x139411b8ea7001a) (w 0xb43ec835d06c6 0x22dc61782ad00de 0xec40058593001e 0xac186866d01ea)) (q (w 0x4401180250096 0x1c00d8007000a 0xac711400b804a 0x1400588690046) (w 0x2f0c440400b800e 0xac011811f0b26 0x40058007000a 0x2c20280068017)))) (q (q (q (w 0x17f44d440078002 0x2e52f83970e0a 0x3e0008175070d 0x4603680790111) (w 0xbc2011c00105a5 0x415840258002 0xb600083428057 0xfe2025c001076d)) (q (w 0x40cf404d8002 0x16e000841a80a7 0x6f202ec0010839 0x449f40658002) (w 0x1d6000820480db 0x8ba03bc0010609 0x423b40798002 0x206000828e80ff))) (q (q (w 0x1012041c0010645 0x42de40858002 0x22e00081c4810f 0x62046c0010611) (w 0x418140198002 0x24600082f2811f 0xefa04ac0010369 0x40e740978002)) (q (w 0x26e000834c8133 0xee204ec00109ad 0x41b740a18002 0x6600c8a808003) (w 0x2e8a02fc08f00bd 0x10ba024c38d0092 0x2c94021803700e2 0x1f8c5df8900806f))))) (q (q (q (q (w 0x1f201bc06f006e 0x22ec410870d0006 0x21bc47a8365006e 0x236444388cb0052) (w 0x10c03b80888007 0x10c0388088806f 0x1f0c036806880ef 0xe0038003007e)) (q (w 0x75c0ee8053006d 0xac04d828305da 0xc46540378122 0x154052400391b2) (w 0x25a02ac0bd0172 0x1a6016829d0cfe 0x2542db89b30045 0x23c33f806901e2))) (q (q (w 0x20040224023805a 0x3942022c04300e2 0x162a04dc5a9124e 0x1c4c0f085091b8e) (w 0x1dc2c788ef07ea 0x22ec27288e50c2e 0x1bc3f18045000e 0x2364036890111b2)) (q (w 0x1c01f87c31196 0x1f0c03680030046 0xe003803f11b2 0x33b43dd404580f6) (w 0x14046806d0147 0x184400380450006 0xc0028d3f0006 0x222001c007008a)))) (q (q (q (w 0x1c74443404587d6 0x226001802901ea 0x23604881dd1a91 0x191403985e90429) (w 0x1894029808300ee 0x10c019405381da 0xce0298287042a 0x21bc0388d75006d)) (q (w 0x14e0448901006f 0x14c30b8cc300f9 0x23c2029c0030a22 0x14a044c8890afa) (w 0x3a1c54e405380f6 0x15c2d140a5886e 0x1b5a02bc51104f6 0x292053c36706c2))) (q (q (w 0x251c5608983113e 0x1c14384870d1d72 0x100c02786d70736 0x15c05380570a22) (w 0x23d4451851109ba 0xa4443800300fa 0x1643dd404f80a6 0x1646764057800e)) (q (w 0x14c043800500ae 0x287c0444057809e 0x15c04281eb000a 0x28a02bc04f0006) (w 0x14c003800500a2 0x1bc4c94059809e 0x2142888eb30c2e 0x15c02780590006)))))) (q (q (q (q (q (w 0x13c002805317b6 0x8c480404f800e 0xb40d1879c8047 0x91c35a8dd11202) (w 0x1f0c28880f50e32 0x22c02e4053807e 0x94480802d0cfe 0x8c029805790de)) (q (w 0x32e2029c003009e 0x1e7435a8b8f06ba 0x19fc45d801f15c6 0x3d42888901005a) (w 0x8c02b803f0f86 0x7e001804f00a6 0xc00f806f0da5 0x2392001c04f18e6))) (q (q (w 0x164403d401f800e 0xc00288d311a2 0xe00188d9000e 0x2392011c4e71b19) (w 0xb6003800318da 0x3a7201fc05f0005 0x13e001853f0682 0x3a740278a1f1195)) (q (w 0x1462027c0030a7e 0x39ec5bf84e709be 0xc29f836515ca 0x1f8c45188f50c2e) (w 0x2e6c02f405390de 0x2d2402940579c86 0xc0378057110e 0xc636802d009e)))) (q (q (q (w 0x1a742c88018809f 0xb4001804f1196 0xb4401788ba8033 0x1c048886f009f) (w 0x29c40118b7e80a7 0x643f182ad15ca 0x185c1b288a311ea 0x33ac5894023805a)) (q (w 0x24744a38adf05ba 0x39ea02bc8ef1422 0x3d403780230b8a 0x3d402b86170032) (w 0x14c480805786ca 0x221c0018019095a 0xa4048886f011e 0x1dc0ec803280a7))) (q (q (w 0xce33e807f0106 0xcc45d82d1006d 0xc29f8e9d09ee 0x14c02b8007095a) (w 0x832019c0190052 0xa0c04a829306a2 0x1dc0ee808d06ba 0xa4029803310de)) (q (w 0xcc01f88868067 0xde003804e8067 0xd9401182770961 0xc01b890100de) (w 0x21bc07a8033095a 0x2e6a011c0190052 0xb434480330062 0xc0118887030a))))) (q (q (q (q (w 0x116c23080ba8047 0x139c20f8c5d0c96 0x248c358863509be 0x1c14383870b128e) (w 0x185c030827f0d8e 0xd403b40318dba 0x31400883c50822 0x216201ac02b0086)) (q (w 0x351c3bc8d750e1e 0x13647448a55015a 0xc43ce8183006a 0xc61ae836706c2) (w 0x145c38481a50fd5 0x2dfc53886a3072e 0x257401886170032 0xbc3f189010c2e))) (q (q (w 0x64016849b00de 0xa445188f50066 0x8c0018013110e 0x31b4019802d1736) (w 0x14cc13740038006 0x16c1c58017001a 0x240c009c9430cce 0x1da00bc9010006)) (q (w 0x240c46580199642 0xd7c1cb40238006 0x7c0118928805b 0x143c1f080088047) (w 0x143c23e8d8a805f 0x15411d856a8063 0x1d2c35880210a82 0x1c1c3858ae11b62)))) (q (q (q (w 0x2f9c13e87110e0a 0x26dc54e86af0b56 0xd8c2b184e10076 0x8607a8031162e) (w 0x26dc2d5834b17cd 0xd8c01880210456 0x295a010c0f5162e 0x139401384850b56)) (q (w 0x15ac11a86de804f 0x1dd4387874d073a 0x295c31c84350ef2 0xd8c27280270b52) (w 0x30bc1568021179a 0x8607a8563005e 0x1f8c010803d11b1 0x18bc00f83b100de))) (q (q (w 0xa448188f5002e 0xc1ff802310de 0x12a00bc01f1252 0x1040cc809505ca) (w 0x1dc0ee82eb05ce 0x5c48180910056 0x6448140178006 0x139473140198006)) (q (w 0xe741b186de803f 0x146a010c397005a 0x2ebc701854b08f6 0x1c3449189830de2) (w 0x8cc00f80210e0e 0x14e4218869101da 0x1f8c27280191176 0x21bc47a83b100de))))))))) (q (q (q (q (q (w 0x172400089010052 0x240c465838511b2 0x6001801711de 0x2e8c00683af1081) (w 0x2afc00e8691002a 0x2f34608835d0a12 0x3d403787e309ca 0xa42e480131202)) (q (w 0x21bc00b88ef0002 0x26da00cc0031206 0x5430a82330136 0xd741b1850916c2) (w 0x1f42728bcd1822 0x30bc00c88bb0dda 0xec40098901055a 0x5c47788e511ea))) (q (q (w 0xa443780f51206 0x600380030002 0x240c00b806b11dd 0x6001800111b2) (w 0x23bc0ef838d05cd 0x401580911206 0x603d8003002e 0x33200ac0031205)) (q (w 0x1dc04b8073013a 0x23c339829d0132 0x5400088871176 0x6603c8068802f) (w 0x1da00fc0071c55 0x338411280950142 0xa7400c801f11de 0x540008887011e)))) (q (q (q (w 0x603d8017000e 0xc3e380511205 0x5e2c88000802b 0x41b181cd0015) (w 0x26dc28780668017 0x16a459e86350c32 0x1c345e789231306 0x3aac363827f0e0e)) (q (w 0xa200cc00109ca 0x3a00ac0151372 0x35ba007c49f0022 0x44748903000a) (w 0x1b200fc0070006 0x35f2010c001000e 0x16a431c87790d7a 0x304400c850f004e))) (q (q (w 0x1bc3f184e50016 0xec40098901185e 0x3d44dc88e511ea 0x1c00a801f0042) (w 0x221c0498b348017 0x7c4dc88e50016 0x26e443780070002 0x26e446c400b803e)) (q (w 0x2e00f800b0027 0x18c1e28493013d 0x368400e80390102 0x240200cc38d0056) (w 0x2cd200ec9b9008e 0x239454580eb0032 0x26e406c800f0f3a 0x1e7439a80070002))))) (q (q (q (q (w 0x26e400a80d9001e 0x168a007c001003e 0x413f822b19f6 0x104c1ec80088033) (w 0x3421983c519f6 0x262e485ad157e 0x23bc00480430021 0x3a1c00c879d002e)) (q (w 0x139445188f501de 0x44dc806d11ca 0xe5a004c123000e 0x1c3459e839d0656) (w 0x2435b86bb1246 0x1394755838d0092 0x23d4472800f0fc6 0x7400a82d51372))) (q (q (w 0x1c0018001003e 0x57c03a40098016 0x221c012804d00ca 0x24009400d9372) (w 0x2600f800b001a 0x2e45d8dd70035 0x1c00180010012 0x10c03880448013)) (q (w 0x80c2e781611672 0x26e42968eb11d12 0x2400f86710a3e 0x1c00180010016) (w 0x1c71480008007 0x36e40004005800a 0x18005000e 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h16 h28 h30 h44 h52 h58 h59 h60 h64 h74 h79 h105 h106 h108 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3997,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1017,(R u52 Z1824 52),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z184,Z4072,Z184,Z184⟩,(R Z1205 u56 56),Z2026,Z3306⟩,⟨⟨Z542,(R Z4165 u60 60),Z542,Z542⟩,Z1430,(R u106 Z2373 106),Z3612⟩,⟨(R u79 Z811 79),(R u79 Z1589 79),Z2636,Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4017,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u101 Z1889 101),(R u121 Z3132 121)⟩,⟨⟨(R Z295 u69 69),Z4093,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u120 Z1228 120),(R u120 Z2057 120),Z3334⟩,⟨(R (R (R Z587 u10 10) u16 16) u44 44),(R Z1470 u30 30),(R u79 Z2412 79),Z3666⟩,⟨(R u85 (R u65 Z868 65) 85),Z1645,(R u101 (R u85 Z2742 85) 101),Z3917⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),(R u37 Z1915 37),(R Z3206 u122 122)⟩,⟨⟨Z400,Z4124,Z400,Z400⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R Z2222 u105 105) u123 123),Z3447⟩,⟨Z654,Z1538,Z2437,Z3759⟩,⟨Z929,Z1712,Z2806,Z3935⟩⟩,⟨⟨⟨Z158,Z4053,Z158,Z158⟩,(R u21 Z1144 21),(R u37 Z1974 37),(R Z3262 u123 123)⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4142,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,Z1372,Z2343,Z3546⟩,⟨(R u79 Z758 79),Z1557,Z2488,Z3835⟩,⟨Z972,Z1782,(R u120 Z2889 120),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4001,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1027,Z1848,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨Z188,Z4077,Z188,Z188⟩,Z1216,Z2044,(R u120 Z3310 120)⟩,⟨Z546,Z1436,Z2382,Z3616⟩,⟨Z818,(R u79 Z1596 79),(R (R Z2644 u116 116) u123 123),Z3896⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4021,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1066 85),(R u101 Z1894 101),(R u121 Z3144 121)⟩,⟨⟨Z332,Z4100,Z332,Z332⟩,(R u57 Z1242 57),(R u106 (R u74 Z2161 74) 106),Z3351⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R u85 Z1487 85),Z2416,Z3716⟩,⟨Z894,Z1655,Z2770,Z3922⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),(R u101 Z1936 101),Z3211⟩,⟨⟨Z404,Z4128,Z404,Z404⟩,Z1316,(R u37 Z2296 37),Z3458⟩,⟨(R Z669 u69 69),Z1542,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3764⟩,⟨Z934,Z1751,(R u120 Z2837 120),Z3941⟩⟩,⟨⟨⟨Z172,Z4058,Z172,Z172⟩,(R u85 Z1167 85),(R u101 Z1988 101),Z3293⟩,⟨⟨(R u74 Z506 74),Z4147,(R u74 Z506 74),(R u74 Z506 74)⟩,(R Z1390 u123 123),(R Z2354 u42 42),Z3569⟩,⟨(R u79 Z772 79),Z1566,Z2541,Z3861⟩,⟨Z982,Z1797,(R u120 Z2900 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1038 u116 116),(R Z1866 u108 108),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R Z270 u5 5),Z4083,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1220,Z2048,Z3321⟩,⟨(R u79 Z551 79),Z1440,Z2388,Z3620⟩,⟨Z822,Z1601,(R u52 Z2651 52),Z3903⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z344 79),Z4105,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1265 121),(R (R Z2193 u44 44) u59 59),Z3395⟩,⟨(R u74 Z605 74),Z1496,(R u79 Z2421 79),Z3724⟩,⟨Z903,Z1659,(R u120 Z2791 120),Z3926⟩⟩,⟨⟨⟨Z139,Z4044,Z139,Z139⟩,(R u85 Z1111 85),(R u101 Z1940 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4133,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u74 Z1331 74),(R u101 Z2311 101),Z3505⟩,⟨(R (R Z695 u16 16) u30 30),Z1546,Z2475,Z3787⟩,⟨Z945,(R u106 Z1755 106),(R u120 Z2841 120),Z3945⟩⟩,⟨⟨⟨Z176,Z4063,Z176,Z176⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R u120 Z3298 120)⟩,⟨⟨Z520,Z4152,Z520,Z520⟩,Z1421,(R u106 Z2362 106),Z3575⟩,⟨(R u79 Z776 79),Z1580,(R (R Z2591 u116 116) u122 122),Z3874⟩,⟨Z988,Z1801,(R u120 (R Z2907 u116 116) 120),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4013,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),(R (R Z1870 u108 108) u116 116),(R u57 Z3111 57)⟩,⟨⟨Z287,Z4087,Z287,Z287⟩,(R u120 Z1224 120),(R u120 Z2053 120),Z3327⟩,⟨(R u79 Z557 79),Z1445,(R Z2404 u15 15),Z3654⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1630 u16 16) u30 30) u64 64),(R u37 (R u21 Z2716 21) 37),Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4031 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u37 Z1908 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4109,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u121 Z1280 121),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3434⟩,⟨(R (R Z644 u5 5) u15 15),Z1532,(R u79 Z2427 79),Z3747⟩,⟨Z922,(R u37 (R u1 Z1678 1) 37),(R u120 Z2795 120),Z3931⟩⟩,⟨⟨⟨Z150,Z4049,Z150,Z150⟩,(R u21 Z1133 21),(R u37 Z1960 37),Z3251⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z4138 u60 60),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,(R (R Z1364 u28 28) u59 59),Z2329,Z3522⟩,⟨(R u74 Z709 74),Z1551,(R Z2484 u108 108),Z3823⟩,⟨Z968,Z1765,Z2851,Z3949⟩⟩,⟨⟨⟨Z180,Z4067,Z180,Z180⟩,Z1190,Z2011,Z3302⟩,⟨⟨Z532,Z4158,Z532,Z532⟩,Z1426,(R u106 Z2368 106),Z3596⟩,⟨(R u79 Z807 79),(R u79 Z1585 79),(R u52 Z2604 52),Z3879⟩,⟨Z1001,Z1813,(R u120 (R Z2911 u116 116) 120),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3998,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1018,(R u52 Z1828 52),(R u121 Z2939 121)⟩,⟨⟨Z185,Z4073,Z185,Z185⟩,Z1213,Z2029,(R u120 Z3307 120)⟩,⟨⟨(R u79 Z543 79),(R Z4166 u60 60),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1431,(R u106 Z2374 106),Z3613⟩,⟨(R u79 Z812 79),(R u79 Z1591 79),Z2639,Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4018,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1061 85),(R u101 Z1890 101),(R u121 Z3137 121)⟩,⟨⟨(R Z298 u69 69),(R Z4097 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1229,Z2059,Z3337⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R u85 Z1475 85),Z2413,Z3668⟩,⟨(R u85 (R u65 Z873 65) 85),Z1646,(R u101 (R u85 Z2745 85) 101),Z3918⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R Z3207 u122 122)⟩,⟨⟨Z401,Z4125,Z401,Z401⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2276,Z3452⟩,⟨(R u79 Z656 79),Z1539,(R (R Z2456 u44 44) u64 64),Z3760⟩,⟨Z930,(R Z1734 u42 42),Z2823,(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R Z3263 u123 123)⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4143,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,Z1375,Z2344,Z3563⟩,⟨(R u79 Z760 79),Z1558,(R u57 Z2490 57),Z3840⟩,⟨Z979,Z1785,(R u120 Z2893 120),(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1029,Z1851,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z189,Z4078,Z189,Z189⟩,(R u120 Z1217 120),(R u120 Z2045 120),Z3313⟩,⟨Z547,Z1437,Z2383,Z3617⟩,⟨Z819,Z1597,(R (R Z2645 u116 116) u123 123),Z3900⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4022,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u101 Z1895 101),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z334 79),Z4101,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1245 57),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3372⟩,⟨(R u74 Z594 74),(R u85 Z1488 85),(R u79 Z2417 79),Z3718⟩,⟨Z897,Z1656,Z2771,Z3923⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z405,(R Z4130 u60 60),Z405,Z405⟩,(R u74 Z1317 74),Z2299,Z3488⟩,⟨Z671,Z1543,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3776⟩,⟨Z936,(R u106 Z1752 106),(R u120 Z2838 120),Z3942⟩⟩,⟨⟨⟨Z173,Z4059,Z173,Z173⟩,(R u85 Z1168 85),(R u101 Z1995 101),Z3294⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R Z1391 u123 123),(R u106 Z2356 106),Z3570⟩,⟨(R u79 Z773 79),Z1571,(R Z2566 u58 58),Z3866⟩,⟨Z983,Z1798,(R u120 Z2901 120),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1039 u116 116),(R Z1867 u116 116),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z284,Z4084,Z284,Z284⟩,(R u120 Z1221 120),(R u120 Z2049 120),Z3322⟩,⟨Z554,Z1441,Z2390,Z3635⟩,⟨Z823,Z1606,(R u52 Z2657 52),Z3906⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4027,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,Z1905,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u79 Z346 79),Z4106,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1268 121),(R (R Z2194 u44 44) u59 59),Z3427⟩,⟨Z608,Z1527,(R u79 Z2424 79),Z3739⟩,⟨Z906,(R u37 (R u1 Z1666 1) 37),(R u120 Z2792 120),Z3927⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,Z1128,Z1957,Z3240⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4134,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R Z1336 u122 122),(R u101 Z2316 101),Z3517⟩,⟨(R (R (R Z697 u10 10) u16 16) u30 30),Z1547,Z2477,Z3810⟩,⟨Z956,(R u106 Z1756 106),(R u120 Z2842 120),Z3946⟩⟩,⟨⟨⟨Z177,Z4064,Z177,Z177⟩,Z1180,(R u101 Z1999 101),(R u120 Z3299 120)⟩,⟨⟨Z521,Z4153,Z521,Z521⟩,Z1422,Z2365,Z3578⟩,⟨(R u79 Z804 79),(R u79 Z1582 79),(R Z2592 u122 122),Z3875⟩,⟨Z989,Z1808,(R u120 (R Z2908 u116 116) 120),Z3987⟩⟩⟩,⟨⟨⟨⟨Z35,Z4014,Z35,Z35⟩,(R u21 Z1046 21),(R u37 Z1873 37),(R u57 Z3112 57)⟩,⟨⟨Z288,Z4088,Z288,Z288⟩,Z1225,(R u120 Z2054 120),Z3328⟩,⟨Z558,Z1446,(R Z2408 u15 15),Z3661⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3912⟩⟩,⟨⟨⟨Z88,Z4032,Z88,Z88⟩,(R u21 Z1082 21),(R u37 Z1909 37),Z3187⟩,⟨⟨(R Z378 u16 16),(R Z4111 u60 60),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1282,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3437⟩,⟨(R u79 Z645 79),Z1533,(R u79 Z2428 79),Z3752⟩,⟨Z924,(R u101 (R u65 Z1692 65) 101),Z2797,Z3932⟩⟩,⟨⟨⟨Z152,Z4050,Z152,Z152⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R Z3258 u123 123)⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4139,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,(R (R Z1365 u28 28) u59 59),Z2332,Z3524⟩,⟨Z721,Z1552,Z2485,Z3825⟩,⟨Z969,Z1770,Z2858,Z3951⟩⟩,⟨⟨⟨Z181,Z4069,Z181,Z181⟩,Z1193,Z2016,Z3303⟩,⟨⟨(R Z538 u15 15),Z4159,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1427,Z2369,Z3606⟩,⟨(R u79 Z808 79),Z1586,Z2607,Z3880⟩,⟨(R u52 Z1002 52),Z1814,(R u57 Z2924 57),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3999,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1020,(R u52 Z1837 52),(R u121 Z2941 121)⟩,⟨⟨Z186,Z4074,Z186,Z186⟩,Z1214,(R Z2034 u56 56),(R u120 Z3308 120)⟩,⟨⟨(R u79 Z544 79),Z4167,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1433,Z2375,Z3614⟩,⟨(R u79 Z813 79),Z1592,(R (R Z2641 u116 116) u123 123),Z3886⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4019,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u85 Z1062 85),(R u101 Z1891 101),(R u121 Z3138 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4098 u60 60),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1235,(R u57 Z2076 57),Z3339⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R u85 Z1482 85),Z2414,Z3670⟩,⟨(R u85 (R u65 Z875 65) 85),Z1653,(R u101 (R u85 Z2746 85) 101),Z3920⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),(R u101 Z1933 101),(R Z3209 u122 122)⟩,⟨⟨Z402,Z4126,Z402,Z402⟩,(R (R (R Z1313 u10 10) u30 30) u58 58),(R u37 Z2278 37),Z3454⟩,⟨(R u79 Z657 79),Z1540,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3762⟩,⟨Z932,(R u106 Z1749 106),Z2824,Z3938⟩⟩,⟨⟨⟨Z161,Z4056,Z161,Z161⟩,(R u85 Z1157 85),(R u101 Z1986 101),Z3291⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R Z4145 u60 60),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,Z1384,Z2345,Z3564⟩,⟨(R u79 Z761 79),Z1560,(R u121 Z2516 121),Z3841⟩,⟨Z980,Z1788,(R u120 Z2894 120),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1036,Z1857,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z247,Z4079,Z247,Z247⟩,(R u120 Z1218 120),Z2046,Z3317⟩,⟨Z548,Z1438,Z2385,Z3618⟩,⟨Z820,(R u79 Z1598 79),(R Z2646 u123 123),Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),(R u101 Z1896 101),Z3155⟩,⟨⟨(R u79 Z335 79),Z4102,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1248 57),Z2170,Z3378⟩,⟨Z599,(R u85 Z1490 85),(R u79 Z2418 79),Z3719⟩,⟨Z898,Z1657,(R Z2776 u56 56),Z3924⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4131,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1319,(R u101 Z2304 101),Z3491⟩,⟨(R (R (R Z692 u10 10) u16 16) u30 30),Z1544,Z2465,Z3778⟩,⟨Z941,(R u106 Z1753 106),(R u120 Z2839 120),Z3943⟩⟩,⟨⟨⟨Z174,Z4060,Z174,Z174⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R u120 Z3295 120)⟩,⟨⟨Z515,Z4149,Z515,Z515⟩,(R Z1392 u123 123),Z2358,Z3572⟩,⟨(R u79 Z774 79),(R Z1574 u15 15),(R (R Z2588 u116 116) u122 122),Z3868⟩,⟨Z984,Z1799,(R u120 Z2905 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4011 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1040 u116 116),(R (R Z1868 u108 108) u116 116),Z3105⟩,⟨⟨Z285,Z4085,Z285,Z285⟩,Z1222,Z2050,Z3323⟩,⟨(R u79 Z555 79),Z1442,Z2394,Z3645⟩,⟨Z829,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u52 Z2663 52),Z3908⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4028,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4107,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),Z3432⟩,⟨(R Z616 u108 108),Z1529,Z2425,Z3742⟩,⟨Z920,(R u37 (R u1 Z1672 1) 37),(R u120 Z2793 120),Z3928⟩⟩,⟨⟨⟨Z146,(R Z4047 u60 60),Z146,Z146⟩,(R u21 Z1130 21),Z1958,Z3241⟩,⟨⟨(R u65 Z449 65),Z4135,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,(R u101 Z2317 101),Z3519⟩,⟨(R u74 Z698 74),Z1549,(R Z2482 u108 108),Z3816⟩,⟨Z959,(R u106 Z1758 106),Z2849,Z3947⟩⟩,⟨⟨⟨Z178,Z4065,Z178,Z178⟩,Z1182,(R u101 Z2000 101),Z3300⟩,⟨⟨Z522,(R Z4156 u60 60),Z522,Z522⟩,Z1424,(R u106 Z2366 106),Z3579⟩,⟨(R u79 Z805 79),Z1583,(R (R Z2593 u116 116) u122 122),Z3876⟩,⟨Z990,Z1811,(R u120 Z2909 120),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4015,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1052 21),(R u37 Z1875 37),(R u57 Z3117 57)⟩,⟨⟨Z289,Z4089,Z289,Z289⟩,(R u120 Z1226 120),Z2055,Z3331⟩,⟨Z565,(R u21 Z1461 21),Z2409,Z3663⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u37 (R u21 Z2720 21) 37),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4033,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u37 Z1910 37),Z3198⟩,⟨⟨(R Z379 u16 16),Z4112,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1288,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3439⟩,⟨(R u79 Z647 79),Z1536,Z2429,Z3756⟩,⟨Z925,(R u101 (R u65 Z1698 65) 101),Z2798,Z3933⟩⟩,⟨⟨⟨Z155,Z4051,Z155,Z155⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R Z3259 u123 123)⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4140,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,(R (R Z1366 u28 28) u59 59),Z2333,Z3525⟩,⟨(R u79 Z755 79),Z1553,(R Z2486 u108 108),Z3830⟩,⟨Z970,Z1773,(R u120 Z2887 120),Z3953⟩⟩,⟨⟨⟨Z182,Z4070,Z182,Z182⟩,Z1196,Z2020,(R u120 Z3304 120)⟩,⟨⟨(R u79 Z539 79),Z4160,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1428,Z2370,Z3608⟩,⟨(R u79 Z809 79),(R u79 Z1587 79),Z2613,Z3881⟩,⟨(R u52 Z1005 52),Z1817,(R u57 Z2925 57),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1023,(R Z1840 u44 44),(R u121 Z2943 121)⟩,⟨⟨Z187,(R Z4076 u60 60),Z187,Z187⟩,(R u120 Z1215 120),(R u120 Z2043 120),Z3309⟩,⟨(R u79 Z545 79),Z1435,Z2379,Z3615⟩,⟨Z817,(R u79 Z1595 79),(R (R Z2642 u116 116) u123 123),Z3895⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u101 Z1892 101),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z331 79),Z4099,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1239 57),(R u57 Z2080 57),Z3341⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u85 Z1484 85),(R u79 Z2415 79),Z3689⟩,⟨Z883,Z1654,Z2753,Z3921⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R u101 Z1934 101),(R Z3210 u122 122)⟩,⟨⟨Z403,Z4127,Z403,Z403⟩,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R u37 Z2291 37),Z3456⟩,⟨(R u79 Z660 79),Z1541,(R (R Z2459 u16 16) u64 64),Z3763⟩,⟨Z933,Z1750,(R Z2829 u56 56),Z3939⟩⟩,⟨⟨⟨Z164,Z4057,Z164,Z164⟩,(R u85 Z1166 85),(R u101 Z1987 101),(R u120 Z3292 120)⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4146,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,(R Z1389 u123 123),Z2349,Z3566⟩,⟨(R u79 Z771 79),Z1562,Z2537,Z3854⟩,⟨Z981,Z1796,(R u120 Z2899 120),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1037 u116 116),(R (R Z1865 u108 108) u116 116),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z262,Z4080,Z262,Z262⟩,Z1219,(R u120 Z2047 120),Z3318⟩,⟨(R u79 Z550 79),Z1439,Z2387,Z3619⟩,⟨Z821,(R u79 Z1599 79),(R u52 Z2650 52),Z3902⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4025,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u85 Z1073 85),(R u101 Z1898 101),Z3158⟩,⟨⟨(R u79 Z343 79),Z4104,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1251 57),(R (R Z2191 u44 44) u59 59),Z3390⟩,⟨(R u74 Z603 74),(R u85 Z1493 85),Z2420,Z3722⟩,⟨Z901,Z1658,(R u120 Z2790 120),Z3925⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1110 85),(R u101 Z1939 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4132,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u74 Z1328 74),(R u101 Z2310 101),Z3500⟩,⟨(R (R (R Z694 u10 10) u16 16) u30 30),Z1545,Z2471,Z3784⟩,⟨Z944,Z1754,(R u120 Z2840 120),Z3944⟩⟩,⟨⟨⟨Z175,(R Z4062 u60 60),Z175,Z175⟩,(R u85 Z1170 85),(R u101 Z1997 101),Z3297⟩,⟨⟨Z516,(R Z4151 u60 60),Z516,Z516⟩,(R Z1393 u123 123),(R u106 Z2361 106),Z3574⟩,⟨(R u79 Z775 79),(R Z1579 u15 15),(R (R Z2589 u116 116) u122 122),Z3873⟩,⟨Z985,Z1800,(R u120 (R Z2906 u116 116) 120),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4012 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1041 u116 116),(R (R Z1869 u108 108) u116 116),(R u57 Z3106 57)⟩,⟨⟨Z286,Z4086,Z286,Z286⟩,(R u120 Z1223 120),(R u120 Z2051 120),Z3325⟩,⟨(R u79 Z556 79),Z1444,Z2399,Z3649⟩,⟨Z830,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u37 (R u21 Z2710 21) 37),Z3909⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4029,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u21 Z1079 21),(R u37 Z1907 37),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z372,Z4108,Z372,Z372⟩,(R u121 Z1277 121),(R Z2196 u59 59),Z3433⟩,⟨Z618,Z1530,(R u79 Z2426 79),Z3746⟩,⟨Z921,(R u37 (R u1 Z1677 1) 37),(R u120 Z2794 120),Z3930⟩⟩,⟨⟨⟨Z149,Z4048,Z149,Z149⟩,(R u21 Z1131 21),(R u37 Z1959 37),Z3246⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4136,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,(R (R Z1363 u28 28) u59 59),(R Z2325 u105 105),Z3521⟩,⟨Z701,Z1550,(R Z2483 u108 108),Z3820⟩,⟨Z967,Z1761,Z2850,Z3948⟩⟩,⟨⟨⟨Z179,Z4066,Z179,Z179⟩,Z1187,Z2009,(R u120 Z3301 120)⟩,⟨⟨Z528,(R Z4157 u60 60),Z528,Z528⟩,Z1425,(R u106 Z2367 106),Z3589⟩,⟨(R u79 Z806 79),Z1584,Z2594,Z3878⟩,⟨(R u52 Z996 52),Z1812,(R u120 (R Z2910 u116 116) 120),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4016,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z3118 57)⟩,⟨⟨Z293,Z4090,Z293,Z293⟩,(R u120 Z1227 120),(R u120 Z2056 120),Z3333⟩,⟨(R (R (R Z586 u10 10) u16 16) u28 28),(R u21 Z1467 21),Z2411,Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),Z1643,(R u101 (R u85 Z2736 85) 101),Z3916⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4034,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1086 21),(R u37 Z1913 37),(R Z3205 u122 122)⟩,⟨⟨Z396,Z4113,Z396,Z396⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2221 u108 108) u123 123),Z3446⟩,⟨(R u79 Z648 79),Z1537,Z2435,Z3758⟩,⟨Z927,(R u101 (R u65 Z1704 65) 101),Z2804,Z3934⟩⟩,⟨⟨⟨Z156,Z4052,Z156,Z156⟩,(R u21 Z1143 21),(R u37 Z1972 37),(R Z3260 u123 123)⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4141,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,Z1369,Z2339,Z3545⟩,⟨(R u79 Z757 79),Z1554,(R Z2487 u108 108),Z3833⟩,⟨Z971,Z1774,(R u120 Z2888 120),Z3954⟩⟩,⟨⟨⟨Z183,Z4071,Z183,Z183⟩,Z1199,Z2022,(R u120 Z3305 120)⟩,⟨⟨Z541,Z4161,Z541,Z541⟩,Z1429,(R u106 Z2372 106),Z3610⟩,⟨(R u79 Z810 79),Z1588,(R Z2620 u59 59),Z3882⟩,⟨(R u52 Z1008 52),Z1818,(R u57 Z2928 57),Z3994⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
