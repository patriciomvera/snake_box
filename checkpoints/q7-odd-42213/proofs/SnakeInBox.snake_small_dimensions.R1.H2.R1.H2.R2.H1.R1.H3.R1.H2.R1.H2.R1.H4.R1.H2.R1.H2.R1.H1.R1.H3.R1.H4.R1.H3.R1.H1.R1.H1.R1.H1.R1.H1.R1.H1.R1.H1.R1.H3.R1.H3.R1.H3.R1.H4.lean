import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2753176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087703092) (lf 57349) (lf 57349)) (lf 401455) (lf 14967070931) (lf 3416479)) (node (node (lf 918828892453707908) (lf 138553901154406) (lf 918828892453707908) (lf 918828892453707908)) (lf 103916399665309) (lf 193520556818524) (lf 3342661)) (node (lf 1286173) (lf 13356277897) (lf 8389500973) (lf 3375481)) (node (lf 10920688686960707141640) (lf 123709085573265) (lf 3080313) (lf 125354795368476))) (node (node (node (lf 1089541) (lf 15033983072) (lf 1089541) (lf 1089541)) (lf 11289668610479358230546) (lf 51132995575837) (lf 3473689)) (node (lf 945853788618670227) (lf 11732696719070832476190) (lf 1603340847750348836) (lf 3391829)) (node (lf 123156108116112) (lf 1794253) (lf 69826438291535) (lf 3539325)) (node (lf 483373) (lf 8043744303020015894674) (lf 9372081034554964132026) (lf 15301640222))) (node (node (node (lf 4764803079) (lf 123159530176596) (lf 4764803079) (lf 4764803079)) (lf 103366241173668) (lf 121510330736797) (lf 3326247)) (node (lf 5704687621) (lf 1630403) (lf 127008828350631) (lf 3440993)) (node (lf 55528894275589) (lf 14027432077) (lf 1007715) (lf 123154966773776)) (node (lf 7315234853) (lf 14967038151) (lf 69826438225983) (lf 14228414548))) (node (node (node (lf 22541666230281) (lf 125359358771296) (lf 22541666230281) (lf 22541666230281)) (lf 16711622837) (lf 69825364451359) (lf 3391797)) (node (lf 14429642899) (lf 8412670172895966150788) (lf 16712016041) (lf 3539303)) (node (lf 1368103) (lf 14966972615) (lf 1728691) (lf 126454038577176)) (node (lf 4228243495) (lf 1843413) (lf 141304359002361) (lf 17046683683)))) (node (node (node (node (lf 548883) (lf 125356405981236) (lf 548883) (lf 548883)) (lf 401453) (lf 53332555817045) (lf 3383707)) (node (node (lf 6493974569610265067656) (lf 16912449643) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 139100905971885) (lf 9445746397716005126304) (lf 3260743)) (node (lf 990895282651873420) (lf 15637995657) (lf 139104127590605) (lf 3473785)) (node (lf 1333091880732491784) (lf 1728595) (lf 2056315) (lf 136349911810076))) (node (node (node (lf 565253) (lf 15436636262) (lf 565253) (lf 565253)) (lf 1532083) (lf 105181121531399715726917660) (lf 3326235)) (node (lf 3557007379) (lf 21475344432) (lf 1062977070778040484) (lf 3408215)) (node (lf 417827) (lf 1794243) (lf 140203773452463) (lf 3441023)) (node (lf 10994736881380318609442) (lf 14295916741) (lf 208915598884972) (lf 16643981342))) (node (node (node (lf 4765048839) (lf 15772319828) (lf 4765048839) (lf 4765048839)) (lf 12416508055) (lf 1826911) (lf 3457321)) (node (lf 17044108140563) (lf 55531042086981) (lf 9076843046387410583718) (lf 3539297)) (node (lf 99517413531813) (lf 15906480269) (lf 811059) (lf 85772107743256)) (node (lf 15906250925) (lf 122609976533143) (lf 1720444884026638398) (lf 15033720928))) (node (node (node (lf 92919001325703) (lf 136354475212896) (lf 92919001325703) (lf 92919001325703)) (lf 101716973658265) (lf 69825364353055) (lf 3350935)) (node (lf 1677910025) (lf 12027664488512300269574) (lf 909419) (lf 3285391)) (node (lf 10847144907794593103878) (lf 14966972559) (lf 16712130775) (lf 138548666662936)) (node (lf 11879702695) (lf 1745049) (lf 141304291885280) (lf 13087604776)))) (node (node (node (node (lf 1335429) (lf 136351522422836) (lf 1335429) (lf 1335429)) (lf 401425) (lf 51133398294557) (lf 3178773)) (node (node (lf 7674638256168252833928) (lf 138555109113976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1564735) (lf 8634112179769926238370) (lf 3195211)) (node (lf 10551960965571011592206) (lf 1908945) (lf 1067481769849749676) (lf 3219847)) (node (lf 101716168335497) (lf 6107619411) (lf 8523833435) (lf 1335326))) (node (node (node (lf 11074117765) (lf 1925315) (lf 11074117765) (lf 11074117765)) (lf 3557187621) (lf 123709890977949) (lf 3227941)) (node (lf 3557007385) (lf 21475344432) (lf 1892455) (lf 3539287)) (node (lf 1466531) (lf 5436448837) (lf 7449976913) (lf 83572547584016)) (node (lf 1433763) (lf 47834326425623) (lf 141304224653533) (lf 11275624488))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 855785096216887446) (lf 53332690001999) (lf 3195179)) (node (lf 47830433718279) (lf 14295867589) (lf 15638257893) (lf 3457381)) (node (lf 125906229469349) (lf 6376005711) (lf 2023651) (lf 92369177608216)) (node (lf 12684992653) (lf 16711868629) (lf 141304358887615) (lf 15436374118))) (node (node (node (lf 92919001325701) (lf 15301697636) (lf 92919001325701) (lf 92919001325701)) (lf 4228341811) (lf 140202833862871) (lf 3473729)) (node (lf 50029859676187) (lf 13893165191) (lf 1958123) (lf 3441009)) (node (lf 15503532199) (lf 6510223439) (lf 2089207) (lf 10940022812)) (node (lf 11745419407) (lf 2039961) (lf 3187075) (lf 125355600674856)))) (node (node (node (node (lf 1597575) (lf 14228676692) (lf 1597575) (lf 1597575)) (lf 97318457409680) (lf 68725987057741) (lf 3277079)) (node (lf 10403111059) (lf 8523341871) (lf 59930162274341) (lf 3342667)) (node (lf 88521223381137) (lf 876623) (lf 7449927759) (lf 3416479)) (node (lf 8560081976655523119240) (lf 14295916691) (lf 16980599003) (lf 1597470))) (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (lf 103916265447589) (lf 139103322218709) (lf 3211559)) (node (lf 5704687641) (lf 581699) (lf 1612349146651181094) (lf 3211615)) (node (lf 55528357437477) (lf 7315497029) (lf 202317522370640) (lf 98965710602256)) (node (lf 1053944579064430754) (lf 1540278906820018198) (lf 1153060609606779068) (lf 1597475))) (node (node (node (lf 1122313) (lf 15772336214) (lf 1122313) (lf 1122313)) (lf 1107989974287171734) (lf 53332689936415) (lf 3326251)) (node (lf 10256777031044682629126) (lf 15369543813) (lf 15638257833) (lf 3408231)) (node (lf 125906229436549) (lf 5302181903) (lf 2056403) (lf 116558433779736)) (node (lf 1433647) (lf 15101255833) (lf 9445881521099733975230) (lf 16643981347))) (node (node (node (lf 86321394720901) (lf 139653278580836) (lf 86321394720901) (lf 86321394720901)) (lf 12819325083) (lf 1008928926708973774) (lf 3178821)) (node (lf 120409073885339) (lf 127008023109831) (lf 8389501029) (lf 3359091)) (node (lf 8486285992611741450374) (lf 6510223377) (lf 2039929) (lf 13087506460)) (node (lf 16040452239) (lf 6241869907) (lf 3260675) (lf 136350717116456))))) (node (node (node (node (node (lf 155653) (lf 116560312827956) (lf 155653) (lf 155653)) (lf 3288719377) (lf 14698569883) (lf 3449251)) (node (node (lf 113809185431687) (lf 139653412798566) (lf 113809185431687) (lf 113809185431687)) (lf 139100906021045) (lf 1585320401457348688) (lf 3162439)) (node (lf 6241361947) (lf 1712327) (lf 68726792429645) (lf 3408249)) (node (lf 1333091880732508196) (lf 14027432081) (lf 3080313) (lf 126454307012636))) (node (node (node (lf 73733) (lf 15301640259) (lf 73733) (lf 73733)) (lf 1482931) (lf 68725718556701) (lf 3490073)) (node (lf 1946361875) (lf 17114325179) (lf 130307497681061) (lf 3424597)) (node (lf 1335331) (lf 1695939) (lf 69826438291503) (lf 3359103)) (node (lf 876589) (lf 1744981) (lf 2072701) (lf 15435874334))) (node (node (node (lf 1543626759) (lf 125358553464916) (lf 1543626759) (lf 1543626759)) (lf 103366442524836) (lf 139103053717661) (lf 3375401)) (node (lf 10182836931263069306884) (lf 1728707) (lf 131407143297191) (lf 3473761)) (node (lf 88253503491431971867082756) (lf 14832738501) (lf 1007699) (lf 126453501706256)) (node (lf 11879686309) (lf 14967038103) (lf 1720444884832075870) (lf 14362001443))) (node (node (node (lf 9739988966106397196292) (lf 126458870415456) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12416524441) (lf 69825364418639) (lf 3522869)) (node (lf 14429642887) (lf 1630279) (lf 1117020816129425576) (lf 3309933)) (node (lf 56628003282983) (lf 16040714439) (lf 1126035161941164210) (lf 10201423896)) (node (lf 3154436111) (lf 16711950549) (lf 141304359002337) (lf 17046986878)))) (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288702993) (lf 68725987057755) (lf 3178761)) (node (node (lf 7674566190327676371080) (lf 16913358972) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 139100905971869) (lf 1859683) (lf 3293511)) (node (lf 990895282853224588) (lf 1712325) (lf 139104127590573) (lf 3506553)) (node (lf 101716168335525) (lf 5839167571) (lf 8523849851) (lf 138548935098396))) (node (node (node (lf 4630814725) (lf 876611) (lf 4630814725) (lf 4630814725)) (lf 1466515) (lf 105181121517887267174711324) (lf 3359007)) (node (lf 5704491027) (lf 21475344432) (lf 1044961022799544484) (lf 3424599)) (node (lf 811043) (lf 1925339) (lf 140203773255855) (lf 3473791)) (node (lf 1433773) (lf 120960574963908) (lf 208915598884956) (lf 16912449566))) (node (node (node (lf 10134560903) (lf 136353669906516) (lf 10134560903) (lf 10134560903)) (lf 12819259543) (lf 53332690034775) (lf 3506473)) (node (lf 47830433718291) (lf 55531042021381) (lf 9076870068535266164902) (lf 3375461)) (node (lf 95119098552453) (lf 8707854109071898083468) (lf 679987) (lf 10200793112)) (node (lf 12684992677) (lf 9076798001593970114710) (lf 141304358985967) (lf 15301640227))) (node (node (node (lf 11342520455) (lf 138553498501216) (lf 11342520455) (lf 11342520455)) (lf 136901614280873) (lf 105784551419033653416149022) (lf 3375425)) (node (lf 153933305790472) (lf 12027736546106338197510) (lf 876643) (lf 3342703)) (node (lf 11745435815) (lf 16040714383) (lf 2040055) (lf 139648178307096)) (node (lf 12819243183) (lf 2040033) (lf 141304291852512) (lf 116559507521576)))) (node (node (node (node (lf 1597573) (lf 138550545711156) (lf 1597573) (lf 1597573)) (lf 97318524493969) (lf 53332555767885) (lf 3277077)) (node (node (lf 1204243) (lf 139654620758136) (lf 1204243) (lf 1204243)) (lf 4228341791) (lf 1876069) (lf 3244363)) (node (lf 10551960982613777399830) (lf 1908873) (lf 1135037413930401964) (lf 3277179)) (node (lf 101716168319113) (lf 5839151123) (lf 8523833403) (lf 11274616862))) (node (node (node (lf 13221601413) (lf 16643981379) (lf 13221601413) (lf 13221601413)) (lf 169328347856932) (lf 139103053766869) (lf 3260709)) (node (lf 5704491033) (lf 2621488) (lf 56631493189671) (lf 3178845)) (node (lf 1859747) (lf 6241787981) (lf 7449976881) (lf 9663922192)) (node (lf 1532079) (lf 52232641372183) (lf 139104127525053) (lf 12080021539))) (node (node (node (lf 11208417415) (lf 125358687682646) (lf 11208417415) (lf 11208417415)) (lf 1107989974287270054) (lf 69825498701911) (lf 3244331)) (node (lf 47830836371475) (lf 15369609413) (lf 128108608659625) (lf 3506533)) (node (lf 125905424130181) (lf 7449747535) (lf 2023635) (lf 98966247473176)) (node (lf 15906349229) (lf 14430150809) (lf 140203773386943) (lf 1925155))) (node (node (node (lf 11342520453) (lf 15772450916) (lf 11342520453) (lf 11342520453)) (lf 8254906427) (lf 140202833862863) (lf 3506497)) (node (lf 10404369013426366930962) (lf 15503909063) (lf 1925347) (lf 3457393)) (node (lf 127004935774343) (lf 6510223437) (lf 16577781975) (lf 92369446043676)) (node (lf 16040452263) (lf 1117015867253227672) (lf 3195139) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 14362001475) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 53332555702301) (lf 3326231)) (node (lf 14161207443) (lf 8523341855) (lf 1603340847750594628) (lf 3178833)) (node (lf 123705863938201) (lf 12175328519692063703106) (lf 7449927727) (lf 3441021)) (node (lf 8560118005452542083208) (lf 14698602707) (lf 16980598971) (lf 14227767326))) (node (node (node (lf 1006706695) (lf 17046683715) (lf 1006706695) (lf 1006706695)) (lf 846777897163571364) (lf 139103322218701) (lf 3227943)) (node (lf 3557007365) (lf 680003) (lf 1612345298024710182) (lf 3318163)) (node (lf 55528894308389) (lf 7315628109) (lf 202317522370608) (lf 13087408144)) (node (lf 1417261) (lf 1540282755446259734) (lf 1139548160517701820) (lf 1335363))) (node (node (node (lf 13745036271623) (lf 136353804124246) (lf 13745036271623) (lf 13745036271623)) (lf 1107989973884518550) (lf 69825498701855) (lf 3227955)) (node (lf 10268893331) (lf 125908377247941) (lf 16712016101) (lf 3424615)) (node (lf 6641602578041397330052) (lf 7449862223) (lf 2056371) (lf 117657945423896)) (node (lf 3288719399) (lf 2040023) (lf 9445881521099197104318) (lf 16644333688))) (node (node (node (lf 95117487743109) (lf 15435915366) (lf 95117487743109) (lf 95117487743109)) (lf 12550824091) (lf 1843297) (lf 3195205)) (node (lf 119857237680274) (lf 127007486173319) (lf 7315693645) (lf 3391859)) (node (lf 1384489) (lf 12396644407632502292496) (lf 3080313) (lf 116558702215196)) (node (lf 1450033) (lf 8255152219) (lf 3293443) (lf 138549740404776))))) (node (node (node (node (node (lf 155655) (lf 117659824472116) (lf 155655) (lf 155655)) (lf 3288703017) (lf 9224371956933029675162) (lf 3514795)) (node (node (lf 113261375774854) (lf 16643981419) (lf 113261375774854) (lf 113261375774854)) (lf 139100906021021) (lf 193520556818512) (lf 3211591)) (node (lf 6241361933) (lf 1908935) (lf 68726792429613) (lf 3424633)) (node (lf 1333088032240467976) (lf 123709085556881) (lf 141303956299961) (lf 10469859356))) (node (node (node (lf 4630585349) (lf 15302418532) (lf 4630585349) (lf 4630585349)) (lf 12550840499) (lf 68725718491165) (lf 3522841)) (node (lf 3556974611) (lf 17114325167) (lf 130307497435301) (lf 3539285)) (node (lf 303139) (lf 1794255) (lf 110621361574202983892762670) (lf 3383707)) (node (lf 876591) (lf 6241820741) (lf 68727732019293) (lf 876574))) (node (node (node (lf 2617434119) (lf 126458065109076) (lf 2617434119) (lf 2617434119)) (lf 12416606375) (lf 139103053652125) (lf 3408169)) (node (lf 10182981059645553131524) (lf 1859779) (lf 9076870068535266394310) (lf 3490145)) (node (lf 88255274378863047984037892) (lf 15906480325) (lf 1007667) (lf 9664552976)) (node (lf 12685025453) (lf 16577650887) (lf 1720444884832075838) (lf 14362632278))) (node (node (node (lf 9740061023700435124228) (lf 15033262176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16711622825) (lf 52232641437727) (lf 3211583)) (node (lf 963853893275631750) (lf 56630687948871) (lf 1925227) (lf 3342701)) (node (lf 56627600613383) (lf 13893165199) (lf 17114800375) (lf 15771828248)) (node (lf 7449468967) (lf 15101239449) (lf 141304358969569) (lf 98967321215016)))) (node (node (node (node (lf 1106053) (lf 12080472116) (lf 1106053) (lf 1106053)) (lf 401449) (lf 53332555816989) (lf 3211529)) (node (node (lf 7674638247921714299016) (lf 17046683755) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 139100905906333) (lf 6913040483) (lf 3342663)) (node (lf 52231030431767) (lf 1908933) (lf 130307497500845) (lf 3539321)) (node (lf 128104447402149) (lf 6107603027) (lf 8389615707) (lf 139648446742556))) (node (node (node (lf 11074084997) (lf 1925187) (lf 11074084997) (lf 11074084997)) (lf 12550824083) (lf 123709890978005) (lf 3522847)) (node (lf 5704687635) (lf 2621502) (lf 1062975421309026468) (lf 3473751)) (node (lf 1351843) (lf 1053962173398220994) (lf 1076488969238724782) (lf 3506559)) (node (lf 1417379) (lf 1761367) (lf 208915598770268) (lf 17046683678))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 12013854871) (lf 69825498701915) (lf 3522857)) (node (lf 17044108140551) (lf 11953868503918561476612) (lf 9076870067985174806694) (lf 3391845)) (node (lf 125905692598437) (lf 1695823) (lf 1666398938913718322) (lf 10200834072)) (node (lf 11611185293) (lf 15101255893) (lf 141304358953199) (lf 15302156388))) (node (node (node (lf 92918464454789) (lf 139653010145376) (lf 92918464454789) (lf 92918464454789)) (lf 1116994424494424216) (lf 105785658228184424664121374) (lf 3408193)) (node (lf 828750302635278472) (lf 14430101703) (lf 1007723) (lf 3375473)) (node (lf 127005338443943) (lf 8781650092566125265038) (lf 17114783975) (lf 10469228572)) (node (lf 16040468655) (lf 1843353) (lf 141304157634784) (lf 117659019165736)))) (node (node (node (node (lf 1204359) (lf 139650057355316) (lf 1204359) (lf 1204359)) (lf 97318390276241) (lf 68725987057749) (lf 3211543)) (node (node (lf 188435) (lf 139654889193596) (lf 188435) (lf 188435)) (lf 8523341883) (lf 59930162520133) (lf 3260747)) (node (lf 10551960982613777399822) (lf 1044949476048404616) (lf 1957999) (lf 3375485)) (node (lf 6789194545579406164104) (lf 14430150867) (lf 114248139091603012690067514) (lf 12080021534))) (node (node (node (lf 13221798021) (lf 16644595832) (lf 13221798021) (lf 13221798021)) (lf 101716973740197) (lf 121510733455517) (lf 3309861)) (node (lf 3556974597) (lf 1597507) (lf 61029808136231) (lf 3277149)) (node (lf 1351717) (lf 7315529805) (lf 7449747505) (lf 10939924496)) (node (lf 1925295) (lf 1540282755446358086) (lf 1153060609606910172) (lf 12080930868))) (node (node (node (lf 13355901063) (lf 126458199326806) (lf 13355901063) (lf 13355901063)) (lf 1107989974287270038) (lf 53332690001951) (lf 3260715)) (node (lf 47830836371463) (lf 15369674949) (lf 16712016103) (lf 3539301)) (node (lf 125906229502117) (lf 6375989319) (lf 2023603) (lf 10201096216)) (node (lf 15906218125) (lf 1843415) (lf 9445881521099734106334) (lf 1335403))) (node (node (node (lf 11342585993) (lf 136354743648356) (lf 11342585993) (lf 11342585993)) (lf 12819341499) (lf 140202699612375) (lf 3522881)) (node (lf 102814874558611) (lf 14430036103) (lf 2056427) (lf 3482023)) (node (lf 15503581351) (lf 53331750395921) (lf 2023655) (lf 98966515908636)) (node (lf 12819226767) (lf 1794139) (lf 3227907) (lf 11275165736)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 68725987057693) (lf 3375385)) (node (lf 12013756563) (lf 69823216705567) (lf 1603340847750594596) (lf 3211601)) (node (lf 123705863938193) (lf 1695949) (lf 8523735119) (lf 3473789)) (node (lf 8560118009301034123400) (lf 14430134419) (lf 17114816731) (lf 14362001438))) (node (node (node (lf 1543577607) (lf 17047249022) (lf 1543577607) (lf 1543577607)) (lf 103366442524850) (lf 139103322218653) (lf 3260711)) (node (lf 5704491013) (lf 811075) (lf 1612349146650951718) (lf 3375457)) (node (lf 55528088969221) (lf 14832771277) (lf 202317522141232) (lf 116557896908816)) (node (lf 3288703013) (lf 14430134471) (lf 1153060608667254972) (lf 1597603))) (node (node (node (lf 22541666164743) (lf 138552827412566) (lf 22541666164743) (lf 22541666164743)) (lf 12416622761) (lf 69825364451415) (lf 3277107)) (node (lf 10268893319) (lf 125907840311429) (lf 136904835899561) (lf 3457383)) (node (lf 8412490009117514285188) (lf 14966989007) (lf 1859795) (lf 123155503644696)) (node (lf 4228259887) (lf 1761433) (lf 9445881518900173848766) (lf 16912449571))) (node (node (node (lf 95118293082253) (lf 15772467302) (lf 95118293082253) (lf 95118293082253)) (lf 16845856923) (lf 53332690051153) (lf 3227973)) (node (lf 119859250954395) (lf 127008023044231) (lf 7315693613) (lf 3506547)) (node (lf 26940786663461) (lf 15101206735) (lf 3080313) (lf 117658213859356)) (node (lf 3288719401) (lf 6241869851) (lf 3326211) (lf 139649252048936))))) (node (node (node (node (node (lf 548871) (lf 123157382692916) (lf 548871) (lf 548871)) (lf 3288703017) (lf 1810525) (lf 3547567)) (node (node (lf 10035389090457605734408) (lf 16644923512) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 103915996946589) (lf 193520556802128) (lf 3227975)) (node (lf 88521223397517) (lf 1630345) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 1333091880732508168) (lf 15101206673) (lf 1153058410315186360) (lf 15771861020))) (node (node (node (lf 303109) (lf 15435874371) (lf 303109) (lf 303109)) (lf 12148170899) (lf 105180088500219139439820828) (lf 3293467)) (node (lf 5704458259) (lf 139650796044462) (lf 1062977070778040516) (lf 3359063)) (node (lf 319523) (lf 1925327) (lf 140203773452495) (lf 3408255)) (node (lf 876603) (lf 1531274456545771588) (lf 1711436586065690716) (lf 1925150))) (node (node (node (lf 4764917767) (lf 14227955796) (lf 4764917767) (lf 4764917767)) (lf 12819308711) (lf 9298167940976811344076) (lf 3424553)) (node (lf 1237015) (lf 1613893) (lf 9076870068535266394278) (lf 3514795)) (node (lf 88255274414894044026257412) (lf 15906611405) (lf 811091) (lf 136349106503696)) (node (lf 11879686285) (lf 122609976631447) (lf 1720444884831944766) (lf 15033172003))) (node (node (node (lf 9731907719) (lf 15772418144) (lf 9731907719) (lf 9731907719)) (lf 16711622809) (lf 69825364418591) (lf 3277119)) (node (lf 1253401) (lf 56630687883271) (lf 893035) (lf 3211631)) (node (lf 10846892702916925472774) (lf 16040845519) (lf 16712130791) (lf 136349643374616)) (node (lf 7449600047) (lf 2040021) (lf 141304224751841) (lf 11274838056)))) (node (node (node (node (lf 1204357) (lf 15772057652) (lf 1204357) (lf 1204357)) (lf 3288670225) (lf 68725718605909) (lf 3457297)) (node (node (lf 7674638256168252850312) (lf 17047576702) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1135011022429847708) (lf 15504023779) (lf 3162443)) (node (lf 10551816850382935736334) (lf 1613961) (lf 139104127393965) (lf 3187075)) (node (lf 101716705222823) (lf 5704933395) (lf 8389615675) (lf 286750))) (node (node (node (lf 13221568645) (lf 1597547) (lf 13221568645) (lf 13221568645)) (lf 1482805) (lf 139103322218715) (lf 3195173)) (node (lf 1946361861) (lf 21475344432) (lf 1062977070777794724) (lf 3490135)) (node (lf 1368227) (lf 1679437) (lf 1144045712696787118) (lf 3539327)) (node (lf 1532077) (lf 52232641470535) (lf 141304224768189) (lf 11274616867))) (node (node (node (lf 10134610055) (lf 139652204838996) (lf 10134610055) (lf 10134610055)) (lf 12819161239) (lf 53332690034719) (lf 3162411)) (node (lf 47830836387863) (lf 11953940561512599404548) (lf 136904835916005) (lf 3424613)) (node (lf 99517145063557) (lf 5436465223) (lf 2056439) (lf 10939990040)) (node (lf 15906218149) (lf 1761493) (lf 141304358887647) (lf 15435874339))) (node (node (node (lf 9731907717) (lf 126459138850916) (lf 9731907717) (lf 9731907717)) (lf 1531963) (lf 140202833862875) (lf 3440961)) (node (lf 1269787) (lf 15503843527) (lf 1941739) (lf 3408241)) (node (lf 11342766215) (lf 1712209) (lf 17114783959) (lf 10469269532)) (node (lf 12819226791) (lf 16711950489) (lf 3162371) (lf 123156577386536)))) (node (node (node (node (lf 1335431) (lf 14227767363) (lf 1335431) (lf 1335431)) (lf 97318457409704) (lf 53332555767837) (lf 3227927)) (node (lf 417811) (lf 4228243487) (lf 59930162520101) (lf 3293515)) (node (lf 10551960982613777367054) (lf 745551) (lf 8523735143) (lf 3391869)) (node (lf 8560118009301034123428) (lf 14698586323) (lf 17114833147) (lf 548894))) (node (node (node (lf 882795696314450053) (lf 16912449603) (lf 882795696314450053) (lf 882795696314450053)) (lf 103915996995749) (lf 139103053766813) (lf 3326245)) (node (lf 5704458245) (lf 565315) (lf 1612349146651181126) (lf 3293533)) (node (lf 29140078370853) (lf 6241755205) (lf 7315529777) (lf 92368640737296)) (node (lf 1925307) (lf 1540282755446358038) (lf 1153060609606910140) (lf 548899))) (node (node (node (lf 13356032135) (lf 14362173526) (lf 13356032135) (lf 13356032135)) (lf 1107986675349635222) (lf 69825498701903) (lf 3309867)) (node (lf 10256524826167014998022) (lf 14295801989) (lf 136904835915945) (lf 3359079)) (node (lf 125905692565637) (lf 7449731143) (lf 2056419) (lf 13087473688)) (node (lf 8707709976289488437388) (lf 16711950551) (lf 9445881521099734106302) (lf 1925283))) (node (node (node (lf 11342651529) (lf 138553766936676) (lf 11342651529) (lf 11342651529)) (lf 16845873339) (lf 140202699579599) (lf 3547567)) (node (lf 120407060603027) (lf 15503777927) (lf 1941613) (lf 3539313)) (node (lf 15503515783) (lf 5436448785) (lf 2023639) (lf 10469531676)) (node (lf 16040583343) (lf 6376104027) (lf 3252619) (lf 15771959336)))) (node (node (node (node (lf 873787397950718084) (lf 15033172035) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557187603) (lf 68725718556749) (lf 3424537)) (node (lf 14161240211) (lf 69823216607263) (lf 1603336999258325028) (lf 3342673)) (node (lf 123156108116120) (lf 1679555) (lf 8523735087) (lf 3506557)) (node (lf 8560118009301034107016) (lf 14698569875) (lf 17114816699) (lf 15033171998))) (node (node (node (lf 2617319431) (lf 117661971955796) (lf 2617319431) (lf 2617319431)) (lf 101167217918116) (lf 139103053717709) (lf 3309863)) (node (lf 5704687645) (lf 1614019) (lf 128108608413863) (lf 3408225)) (node (lf 55528894341157) (lf 15906513101) (lf 202317387923504) (lf 117657408552976)) (node (lf 7315267629) (lf 14430134423) (lf 2089087) (lf 14227767331))) (node (node (node (lf 22541666164741) (lf 139652339056726) (lf 22541666164741) (lf 22541666164741)) (lf 12416622745) (lf 52232909938719) (lf 3309875)) (node (lf 14429659287) (lf 125908377182341) (lf 15638241449) (lf 3506535)) (node (lf 8412526040113556504708) (lf 16040730831) (lf 1859763) (lf 125354526933016)) (node (lf 7449485359) (lf 16711868569) (lf 9408965512754617893054) (lf 16912769148))) (node (node (node (lf 112710479126669) (lf 136354877866086) (lf 112710479126669) (lf 112710479126669)) (lf 9224227824150620029082) (lf 1585320401457348688) (lf 3293509)) (node (lf 119859250946194) (lf 1630405) (lf 8389501005) (lf 3252619)) (node (lf 26940786647049) (lf 14027448465) (lf 3080313) (lf 123155772080156)) (node (lf 3288719401) (lf 8255168603) (lf 3350935) (lf 12080144436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xed22cac4ed0b29 0x96244bc2e508a2 0x11e2128c2510aaa 0x1584200825b078e) (w 0x187c38386c084b3 0x1b061118254878f 0xeda44cc58b0b8d 0x150c1d3489b8716)) (q (w 0x150c2e3489d8b4e 0x228626c8314913f 0x1bbc451c7190d99 0x182435383ba914b) (w 0x1154453c0eb0c3a 0x22ae22a83ba9153 0x1c5a456c7250d4d 0x22c635f88af8e32))) (q (q (w 0x1064459c4810b4e 0x157c26348b58a06 0x145c2e248b78aaa 0x22ee2b885d49173) (w 0x16d245ec54b076d 0x1c9439148bf8b2e 0x8f2461c7151183 0x1bba0c9c2410326)) (q (w 0x231629c85a7115e 0x18f2455c0cf1155 0x178445f463d8dd2 0x232624684b6918f) (w 0x2044465c3e71005 0xfc41f4884a919b 0x1d9c1f38758919f 0xfb443448cf919e)))) (q (q (q (w 0x1d72469c3f111a3 0x2356469876707d6 0x1c0246bc3e91005 0x15fc46cc7230e4a) (w 0x237638c866c91b7 0x16e246fc7110d21 0x1c9435e48e18b2e 0x1214472c72311c7)) (q (w 0x182437c854c91cf 0x165c14485b88df3 0xfa442048e98bc6 0x1ab2476c3ed11d7) (w 0x1a82477c6dd0dea 0x1c142bf48f18e32 0x238c35346038c06 0x15cc0b884c891c7))) (q (q (w 0xbcc26448f385e6 0x23de36386c491eb 0x1c1c35148f98ce6 0x23ee2a185c28d47) (w 0x1e7a47ec3ed10d9 0x165c2db48ff87da 0x54443981b89203 0x19aa481c12d0292)) (q (w 0x178c47049058e4a 0x185630a80d6920f 0x2042484c1490371 0x13dc2dd490b87e2) (w 0x1bb2487c407121b 0x244e36b89118e4a 0x1b142bf86050e15 0x195c35d86968c0b))))) (q (q (q (q (w 0x95a48ac1a90636 0x89c11e491782de 0x246e0a482429233 0x19660d485ff0cb1) (w 0xed248ec57104a9 0x5bc128491f913e 0x248e2a4849e9243 0xac2492c28b0b71)) (q (w 0x1bfc30b49278522 0x24a647c82b08c2f 0x24ae12f82630fc9 0x198230dc5ff0c35) (w 0x20d400f492d8e32 0x98c3fa48358fb6 0xf741f8885a925f 0x24ce22984849263))) (q (q (w 0x132a49ac22b003d 0x24e60b889378aea 0x94249dc28b0479 0xa8c0dc493d82d6) (w 0x250627c875e927f 0xac4482c9050e45 0x15942f085869287 0x251e20a8768928b)) (q (w 0x1e7a4a4c26b0b0d 0x4bc0cd494b8236 0x1c1c382494d825a 0x15f44a8c66f129f) (w 0x1c0a4aac2b112a7 0x1c9436b495791e2 0x256e2c885c692b3 0x25762a9856104ad)))) (q (q (q (w 0x95a4afc5990809 0x10dc19649618ae2 0x195e32b81a892c7 0x672488c9110e45) (w 0x95a4b2c4d902e6 0x5c42ba82f7126a 0xe7c07b8404926b 0x255e4ab857a81ef)) (q (w 0x7a4b3c9051171 0x95a3ccc7910f32 0x4bc09889698aee 0x24ee111893a92d7) (w 0x20f406e80db003d 0x25be383871a92db 0xaca4b8c4f90b59 0x7ec1594973841a))) (q (q (w 0x25de46185a892eb 0x25e613382610ea5 0x191246ec8dd0e2d 0x8cc0c186610e32) (w 0xaca330c13b041a 0x1c1c337497b8422 0xb54255497d8c8e 0x260622a874a92ff)) (q (w 0x1aaa4c1c4530901 0x261639486ab8e0e 0x1d2c4c3c29b0561 0x262e2cb85d49313) (w 0x194c4c6c6ff0be9 0x129c4a0498f8016 0x12ac0e785129283 0xa240dc4991894e)))))) (q (q (q (q (q (w 0x191e38386469327 0xa0c4c949958de2 0x1a4a4cbc23d1327 0x263618d800b131a) (w 0x266630087170b55 0x2642484c909047d 0x1bfc349499b85be 0x267e2a0849c933b)) (q (w 0xed24d0c223047d 0x142425349a388a6 0xa1414681b8934b 0x258e2228962850b) (w 0x171a0f8c1f10109 0x17fc2fe49a791ca 0x17fe11380a08bfb 0x1b341d385470935))) (q (q (w 0x158a366c6010d42 0xb1c25349a98452 0x1afc24049ab874e 0x22b438a49ad8c02) (w 0x250627b8940935f 0x1202357c6c70d5d 0x26ce20a89b18d7a 0x26cc30486a70769)) (q (w 0x260417189b38716 0x1d64179875b0ed2 0x16242e349b587ce 0x18243358988936f) (w 0x17843b583b50d4e 0x60a4c4c20d0716 0x8a40dc49b98276 0x5c44c487509377)))) (q (q (q (w 0x26d42f0876b08a6 0xf9c3ac82f30eb6 0x18244d8498985c6 0x26f61da89b18d4e) (w 0x158a4dfc58b0b4d 0x143c0dc49c18b32 0x16e42cc859b065a 0x5d44b182850b7a)) (q (w 0x169a4b1c765025e 0x1da420a858b1282 0xb0417782ff12c6 0x1c544c484c1097e) (w 0x1a9c30480bf0e92 0xe2c1718453076a 0x161a4a0c3e70eb2 0x12fc2b3894112f2))) (q (q (w 0x22c424349419312 0x2504179875a92c7 0x23e415649418ed6 0x91c2eb49c38902) (w 0x25044da85970b0e 0x130c25f85671312 0x26264d687169283 0x26d620a89ad8b56)) (q (w 0x20fa4e2c9b11155 0x83415849c787ce 0x272e2cf81b89393 0xacc4e6c8dd0b51) (w 0x27461f387ea939f 0x22a24e9c5010b51 0xf9c42748a9819e 0x1896303862493ab))))) (q (q (q (q (w 0x275e10684f9139d 0x1dd24ecc3790909 0x17d400549db8166 0x2e44a045f58bee) (w 0x277627c85a68bef 0x268a4efc4f90935 0x26ca4f0c4531362 0x18407549b388a6)) (q (w 0x279619c85a693c7 0x19324f3c2230475 0x5b40dc464d8c0e 0x27a614885c482db) (w 0x6a2303c6070cc5 0x5544f34663931e 0x27ae13089a0931f 0x6a24f6c0b90fc9))) (q (q (w 0x150c2d346538ca6 0x27c62a0849a93df 0x6e2349c6930635 0x16b2140c2870502) (w 0x9dc48449f391ba 0x16aa484c4f50ab6 0x1a8438b83a70a86 0x1bd437946018c02)) (q (w 0x14fc379c6c30d43 0x11242ef4717890e 0x27de2ad824093eb 0x1e4a4fcc20d1371) (w 0x72c11e49fb88b6 0x276e05c89da93fb 0x279a4ffc0850119 0x19bc1584a0184c2)))) (q (q (q (w 0x281613086c09407 0x2a503c50b0951 0xaca2f7c5f10bde 0x4d44f545f18cda) (w 0x8f4140878a9413 0x8f2505c88b0166 0x88c1308a0d8502 0x284604d8562941f)) (q (w 0x5d413082231415 0x1922505c941025e 0x2e44094a138dea 0x282e4a08a0b142b) (w 0xeea50bc4170901 0x11543ca4a19818e 0x88c130823c9437 0x271622a89c4943b))) (q (q (w 0x281415187a70371 0x272e27a89ca943f 0x177c04d84010741 0x287c12789cb0ac6) (w 0x88c50e89eb0396 0x27d2200c3a3025e 0x10043ca49f58b12 0x130c2b382c102ea)) (q (w 0xb8c20a89c50982 0x287e059878c8803 0x223c40a8175141e 0xb8c4d9812f0802) (w 0xa4415644018172 0x4bc0ba8a0e9443 0x2cc511c77d141f 0x100442c85f7100a))))))) (q (q (q (q (q (q (w 0x100650582f31282 0x8342fbc66b0565 0x187e383861e9417 0x1e52512c29b0f39) (w 0x19ac10682b10536 0x1a9c0b886090fca 0x201440a838b1346 0x18242fb4a2785c6)) (q (w 0x8344d185f78d4e 0x98449d87730f1a 0x2e451382e302e2 0x250417984010bc2) (w 0x27843d64a298716 0xe2c5148417138a 0x250420085e105c6 0x288c0598940938b))) (q (q (w 0x2e451389c510b2 0x250417984010bc2 0x288e2cb85d6938b 0x289a514c38b1345) (w 0x9841238a230172 0x10044e285870986 0x250417984bf0ace 0x2716455879a8803)) (q (w 0x265e0978223132d 0x20fa513c2df0955 0x1a9c4e24a2b85e6 0x834159866b0c12) (w 0x100417181710fd6 0x10062008a2b1282 0x18261dd88e30909 0x1ff2200c3e70801)))) (q (q (q (w 0x158a4a0c7ed08a6 0x25ca4e2c3990456 0x1b143638a2b8ce6 0x10061f88400945b) (w 0xeea321c7250c85 0xa6c2e349b19362 0x9f413d8562945f 0x9f629b82b284f7)) (q (w 0x237e18d88df0d71 0x1b1c518c6730565 0x28ce24386c58d8a 0x19242d486f50e39) (w 0x13e433089f90a8a 0x28d60e5828e8cc3 0x14ea51bc09b0741 0x161a51cc5c31222))) (q (q (w 0x14342534a3b84ce 0x201c435866110c2 0xcb417f83eb0fde 0x13d42ce89cb06c2) (w 0x98451185d70bba 0x5840b88175048e 0x12fc1608567025e 0x161c20084c30982)) (q (w 0x161a1b0c4bf0ace 0xfac43644bf84c2 0xd8620083610983 0x198625583450951) (w 0x234a260c4010981 0x60a51ec4010af2 0x18840754a3f8c9a 0x18860c386490dea))))) (q (q (q (q (w 0x2102324c0cf0f3d 0x100405c8a4187ce 0x13042f28a3d0eba 0x2102521c40106c2) (w 0x283c3bf83e70166 0x1d744338a43100e 0xd8426085e5147a 0x1c9436543618802)) (q (w 0x1b2e2338a2e8983 0x13cc4188a370ac5 0x392507c4f50656 0x12da517c01b002e) (w 0x28f61dc8a378a8e 0x1c8a521c5170b85 0x1c1c39444c18982 0x6ac0d782a68e47))) (q (q (w 0x133c24784c8948b 0x340724a478ace 0x14a40dc4a49801e 0x29364b786ce9497) (w 0x20d2527c2230479 0x190c3534a5181c2 0x294e067879a8d4f 0x14ba33dc7110cf5)) (q (w 0x148c48a4a5586c6 0x123c26345238a42 0x14ec38386f094af 0x14ea378c4b90db6) (w 0x150425b48a5914a 0x1b3e38386ce94b3 0x1b72391c7230db5 0x37c4b546dd8dea)))) (q (q (q (w 0x190e32186d692d7 0x133236bc4f90b51 0x1b4252dc51505c6 0x9d451a46d18dea) (w 0x132251ac23f047a 0x5d41294a5d85c6 0x1c164b7870494bf 0x25be2c5857b0b56)) (q (w 0xedc530c8ad0e01 0x29961c58a638af6 0x127a533c8db1131 0x145c4224a69858e) (w 0x29b62af823a94d7 0x2a537c56d0991 0x5dc12b45fd8bfa 0x29ce13a82a694e3))) (q (q (w 0x16aa49fc2a5127d 0x56411f4a758846 0x29e60f9825294ef 0x15c42cb82a50bae) (w 0x1b040f7825694f7 0x24142e441ef8446 0x29fe28b8a7d855e 0x153c2cd81ef0371)) (q (w 0x2a0e24684b89503 0x1b0252fc57514bd 0x7bc5394a858aea 0x27f411f4a738d82) (w 0x2a1e1068a7e93fb 0x2a26233829b14fd 0x2a2e0b0829104a1 0x145c29d4a8d8b92)))))) (q (q (q (q (q (w 0x19d633b8674951f 0xa441294a91855e 0x2a5649f86c09527 0xeda54bc48d0975) (w 0x261623386cb130a 0x29cc11e4a998b16 0x15c454a4a738446 0x2a6e2c585aa952b)) (q (w 0x29ee1118a7b1325 0x172254ec05304a5 0x1c1c36d4a9f8e46 0x13e44f982ae8db7) (w 0x162c4a186ca8e0f 0x19dc3164aa18536 0x19de4bb88988c5b 0x25524bbc58b0d95))) (q (q (w 0x267433e4aa38536 0x177233ec2cf0636 0x5722edc5db0a9e 0x7c2018c031039a) (w 0x4b4018405180a2 0x7c627a85a08063 0x1242296c4f10a59 0xb0c1d04491858a)) (q (w 0xb8615f82e08743 0x14ba0bcc12f02f1 0x13bc288452f89e2 0x144e27785128a23) (w 0x56a0aec12d02b9 0x4b40af415b825a 0x16862b58a0482bf 0x295225fc56b097d)))) (q (q (q (w 0x139c28345dd89e2 0x59e09381668a0f 0x8820b4c12702d1 0xadc16742218252) (w 0xba615c82e8859f 0x50a175c2b905d5 0xadc1664143824a 0x14962748524859b)) (q (w 0x51a0a2c1250289 0x1ac4b24147824a 0x25b63f1896c92cb 0x24d212cc55304b1) (w 0x10744d649358582 0x148e2748522933b 0x2a2fdc5fb0015 0x17e400545f38be6))) (q (q (w 0x17e632781a88017 0x6a2327c6510351 0x196c11041a98caa 0x195632e82208ca3) (w 0xc6a110c65f0441 0x1a4418d465b8d1e 0x197e34a831a8cbb 0xc6a347c6970635)) (q (w 0x1bec2a6431b8d32 0x153637e854c8d23 0x18aa2cac7130b29 0x1c64348462b8e4a) (w 0x183e37a860e8d23 0x1a0a311c6c70c45 0x1c3c2fc46838e1e 0x196e387865a8bf3))))) (q (q (q (q (w 0x17ca317c7110c5d 0x1c4432745f38e22 0x1976388865c8c9f 0x18ea318c6ff0c61) (w 0x1bfc343463b8dfe 0x194637f86508d0f 0x1a22319c6e90c65 0x1ba400546898dd2)) (q (w 0x6a637481a88017 0x189a32fc6e90cbd 0x1aec33f46278d76 0x1a2e35d868a8cff) (w 0x17ea34ac6bb0d6d 0x1aec34745fb8d76 0x18de33486368d1f 0x1902314c6690c51))) (q (q (w 0x20c400f46418cd2 0xc8e191801e8cd3 0x7a161c2c3003d 0x1ee400f42bf857e) (w 0x1a66417801e8d2f 0x7a15ac2b5003d 0xb1400f42c18582 0xc7e18f801e858b)) (q (w 0x7a194c329003d 0x209400f46b78fd2 0x1b1e40c801e8d77 0x7a374c839003d) (w 0x207400f46f5907a 0x1bf6414801e8df7 0x7a37fc757003d 0x200400f470f9042)))) (q (q (q (w 0x1c4e39d801e8e23 0xcb200fc779003d 0x1ef4196401d803a 0x4e009832c8e33) (w 0x1c6200cc0190659 0x1f5c334432d8fae 0x124609984908cd3 0x1a6234bc1230d2d)) (q (w 0x1eec15a46998faa 0xb1609982c4856b 0x1aea35bc7b10d6d 0x1f0436346bb8f9a) (w 0x1ba63ef86e88d8f 0x1bea37ac7e30de9 0x1f4437e46fb8f8a 0x1bfe3a786fe8dfb))) (q (q (w 0x1c42387c7c90e1d 0x1cd438947118f6a 0x7e3b8801e8e27 0x1c662d684f70959) (w 0x8ca392c9530565 0x24b4451813b1246 0x6400e88348e6b 0x127239dc8870026)) (q (w 0xacc2a0866d1146 0x1d5e09d84f913ae 0x1de606e80db1069 0x5c43dcc5750991) (w 0x1f4651a82528f7b 0x1f5e28b8a8d1505 0x14443f4c1d30b71 0x66c0e1815e9003)))))))) (q (q (q (q (q (q (q (w 0x20660b984d912ca 0x167c4fe828f0479 0x24fc48e481d8ab6 0x15fc4a882ac9043) (w 0x2452414c29b104b 0x127c27381bf0672 0x117c347482f893a 0x145c405483188ca)) (q (w 0x20f610889549073 0x88c491c14f047d 0x25740b782c292a3 0x200640085b492a7) (w 0x259606e80db0d6d 0x275e06e80db0e21 0x14fa502c171098d 0x1841bc8189132a))) (q (q (w 0x101c240420f841e 0x1d5e1068756932b 0x4f452ac6790599 0xdc424e849b0cb6) (w 0x15042c684150832 0x1a8436b85ad0a7e 0x19b433888a3115e 0x2a3610684f90566)) (q (w 0x22bc24e85410b4d 0xe344c64aa59146 0x19340c4438d871e 0x13ec1b98716871f) (w 0x187c33782b2931b 0x2aa6059877c954f 0x2a3442e4aab8516 0x2aae42b881b1556)))) (q (q (q (w 0x198e0b181650cc5 0x1e6a556c5970bb1 0x145429d4aaf9546 0x60a559c4f71563) (w 0x8f255ac13502c2 0x11344ad4ab7844a 0xdc41b9831a92b7 0x2ae42c885c29573)) (q (w 0x2af627d85389577 0x243e243890f0a7d 0x25ca55fc44f0901 0x2b0e3868ac18cea) (w 0x2b1e4258ac58b06 0x2b2628a84490ba9 0x14ea557c20d155d 0x60a565c4e709d2))) (q (q (w 0x1862566c127024a 0x29c02280d90016 0x18940758187016e 0x141a06cc64d159a) (w 0x17f20c3c68f0dc6 0x36405b80a7019a 0x1c2206cc62501d6 0x1202371c5831426)) (q (w 0x2b3e2048a13889a 0x17f255fc409157d 0xd1c2884ad1814e 0x2b5628a853c95a7) (w 0x1c3456bc6750565 0x17405385f495b3 0x1a4c55c80d900be 0x2b6e1b98371157e))))) (q (q (q (q (w 0x16e256ec1350481 0xa6c3d44adf8b36 0x26544db85b895c3 0x265422d87a8932b) (w 0x19ac33988c111ee 0x17ac4498ae10562 0x1234292499588f6 0x13f409c853b093a)) (q (w 0x1b5437b86590dce 0x2afc56d8ab90cba 0xa5c362837306e2 0x22143ec87a90526) (w 0x1b9e4ca85bf1066 0x36402f805d15a1 0x243c55f86f70636 0x121206cc5970d8a))) (q (q (w 0x26324dbc4590d8a 0x26dc06c498d8826 0x22143ec86e70f52 0x3664c689951066) (w 0x1b9e3238add0311 0x1ea455f8ad11571 0x243c373805f00ba 0x19c433986a111ee)) (q (w 0x1f6406c82b10cde 0x165c1118833110a 0x2b1c3928875132a 0x184e005861281b3) (w 0x1e72373c40d1425 0xf3c42d490f9546 0x36639280d9131b 0x12da4cac0a30bf5)))) (q (q (q (w 0x284e24689b78a2e 0x2cc568c3cf1095 0xa2c392885b0f12 0x1bc04840d981b2) (w 0xdcc243409180f2 0x2b7614e85c695b7 0x2b8e02e80cd01d5 0x2b9627384e90a71)) (q (w 0x1bd2573c5170a71 0x83406c4ae981c6 0x2bae20a848681b3 0x25c2576c58b0dad) (w 0x2bc620a8aef915e 0x16aa579c4ed0b4d 0x25c44484af58b1e 0x17042ed889295ef))) (q (q (w 0x11242f682b10522 0x23dc29d84810a2a 0x1c7438f86750d42 0x13e423d8af70e42) (w 0x58c3784af79122 0x38c52846f18a36 0x2b1457b887494a3 0x2b4257bc20d01b2)) (q (w 0x216c4488af7082a 0x171206cc0d9158a 0xe9a57bc1dd03be 0x90257cc2bb056e) (w 0x196c34d4afb8446 0xb342fe86808d37 0x127257ec2b70052 0x19443294aff89d6)))))) (q (q (q (q (q (w 0x152425d465184e2 0x2bce2738af29603 0x1b3628182c90d99 0x140c19889f10b4d) (w 0x31630980c48a07 0x2a0a309c0470975 0x1c22581c1df03b6 0x160424e8b058da2)) (q (w 0xd6c25b4b07891a 0x1143094b0986aa 0x3ac312870c8c27 0xcc41664b0b8b02) (w 0x2c3e246849a961b 0x1ad405380a30855 0x2c46349865f0bea 0x2c4e120855b0b71))) (q (q (w 0x2c5627684e90b85 0x2c5e14a85930b8d 0x44a58cc33b0935 0xbcc2624b1b81e6) (w 0x2c7e2468612963b 0x115c24283530b85 0x2bfe2738afe9643 0xab2591c5050b51)) (q (w 0x125c37c4b25852a 0x27c42d444978b4a 0x27c601a82be8b4b 0x2c8a593c2930559) (w 0x1aea594c505133e 0x2cae009801d0032 0x1762596c1bf0b59 0x17c0c44b2f8bda)))) (q (q (q (w 0x1b8c0c4413d827a 0x2cc61ca83aa8dc7 0x27c2599c2910b8d 0x4d425049f1825a) (w 0x2cde14b82b0966b 0x2ce627384eb0935 0x1c2259dc5930b89 0x27a259ec5810dba)) (q (w 0x7416049e98a2a 0xcc419a889c967f 0x2d063438692913b 0x2d0e2ef824f0795) (w 0x195a362c6c50901 0x2bea5a2c1fd040a 0x6437d4b478516 0x2d2642c801d0026))) (q (q (w 0x2d2e33588c10b8d 0xab2333c6670541 0x2d2c1564b4d8cea 0x2d3e46085c89697) (w 0x170a5a8c59b0b75 0x9dc55b4b538a2a 0x29c05b85f4956f 0x162c4d64ae395c6)) (q (w 0xab25abc45b16ab 0x113434749cd939a 0x11343494b5988ae 0x2d3c35e4b5b88ae) (w 0x24062f08900969f 0x12025aec4f90a7d 0xdd42434b5f882a 0x2d8e20e848096c3))))) (q (q (q (q (w 0x2d96098812d0475 0x13221e3c3c70909 0x2cfa5b3c3cb0aba 0x121a59fc2ed05ea) (w 0xcc424d4b699572 0x120e379848296d7 0xaca5b6c58d0b4d 0xaca4f9c50113e6)) (q (w 0x27041964b6f91ba 0x270616282c10262 0x1242501c61f1405 0xf6c06c449189e6) (w 0x116c14d8a8696e3 0x2dd60fb852c96e7 0x259e2c589670561 0x239624088e50b85))) (q (q (w 0x28725bbc58b0b85 0x28725bcc26114f6 0x214c1f3883f1556 0x2de206ccb7101b2) (w 0xa6c53e4a1d8bc2 0x145c3ce8aab88b6 0x2de612e87f096e3 0x121a5bdc6050901)) (q (w 0x2dfe1b78b7d8c0a 0x205a5c0cb030561 0x2c242424b8395f2 0x2e1602482e89613) (w 0x2e1e1a9834f096d 0xaf424d4b099612 0x86c37c4b89856e 0x2e360fd819c9717)))) (q (q (q (w 0x94a5c7c135047d 0x12125c8c16b054a 0x5ac1294b9388b2 0x2e5e0e08142972b) (w 0x131a5ccc7030afd 0x16fc262836186c2 0x23dc3854b9b8aca 0x145c2c58a38973b)) (q (w 0x2e7e2b88a229473 0x29c25d0c3a10ac5 0x1a8429e4a718aea 0x2e9627c85a49747) (w 0xeda5d3c543076d 0x5e2471c48111c6 0x2ea602b81f30986 0x238a5d5c3790a7d))) (q (q (w 0xde438b4bad88aa 0x145c2e447178422 0x2ec614d845b175f 0x2ece29e86f3090d) (w 0x238a526ca4d0b59 0xb3a5dac9ad0a86 0x16b25dbc5ef0cf2 0x27f40ae496392c6)) (q (w 0xe5c1d54bb9847e 0x2ef62b385869777 0x10062628401098d 0x15ea5dfc4550909) (w 0x123c2534bc18e02 0x7dc53c4bc3899e 0x291e0bb8a4694f3 0x88c2b58a9d0b41))))))) (q (q (q (q (q (q (w 0x269e4d38480953b 0x2f162b384cf0b0d 0x2f1e1dd88ef096d 0x2ab24efc48d13bd) (w 0x29e44e54bc98aca 0x2f2e49f85db0bb2 0x28f645689591479 0x12724c7c287131d)) (q (w 0xe444714bcd891a 0xaca5e7c40b0896 0x29842bf4b2d965a 0x2f46582857a94c3) (w 0x2be25e9c48f0ac5 0x114c50b4bd5882a 0x255e4ab8bd497af 0x2c162be8b050935))) (q (q (w 0x13125ecca610771 0x2f6e2b6852705de 0x56a5eeca610769 0x12941d54bdf839e) (w 0x2f8622185ba894b 0x1b525f1c2d5095d 0x17845e44a3f947e 0x2f961a285109793)) (q (w 0x17625f3c50d02b5 0x15945f4c5d516ea 0x2fb616a84a697d7 0xbdc247817314dd) (w 0x2fbe0ea851294df 0x132a5f8c48f0955 0x144a265c57305e6 0x11543cb4bf383a6)))) (q (q (q (w 0x105430085f097eb 0x2fde47385c88be3 0x129a5fcc4550901 0x2f7e2ae84ab17be) (w 0xee41da810d1049 0xae43cb8bc1115a 0x66a086c81b0576 0x13dc29f4bfb82e2)) (q (w 0x2ffe1f8883297fb 0x2f745fa83ed103d 0xaec15c83dd1036 0x2fd62bb825a97bb) (w 0x2dea5eecbdd17fd 0x178c45f4bff880e 0x5c412b4c018872 0x160c1088ad89807))) (q (q (w 0xae422a83b495b3 0x7ec1554c058576 0xa444124c078522 0xaf415c89b69813) (w 0x302e31d8168936f 0x20ac3db86510559 0x97411e46518012 0x20ae1e7810c8f6f)) (q (w 0x303612e81511341 0x165c12d83c30bbd 0x26dc158883b0522 0x207c4ab8837041a) (w 0x12dc1ea81610a2a 0xae460687e70976 0x88c0868577057a 0x1c3433a80b90ffe))))) (q (q (q (q (w 0x1d542bf870112b2 0xf0e415881717ba 0x125a607c28b0481 0x7945a388370ca2) (w 0x127c25b81c1026a 0xf0c4118a971712 0x2e43ff82bd0572 0x2564451870d0cea)) (q (w 0x2cc3bb8b830e02 0xadc2bf870311e2 0x205c5ee87550576 0xf5440f43c39056) (w 0x4d45a3883717aa 0x1ffc08682bd093e 0x2cc3bb88a30172 0xadc2bf870311e2))) (q (q (w 0x20ac40b8bdd0eaa 0x166c07a827e892f 0x5540ac81b9056a 0xa044cb8b47048e) (w 0x255c0ba8177106e 0x1344179881f0992 0x125c411848f07aa 0x2cc3bb83c3104e)) (q (w 0x205c05c87ff0446 0x1eec08685771056 0x4365ee8755105a 0xf0e26c80730335) (w 0x64009801d0d8d 0x7b429744979092 0x544112823a83db 0x20ae1728a288ca3)))) (q (q (q (w 0x2f624cbc57504a5 0x15b42624a298716 0x26a62ba89a8968f 0x2e0e20a858b1165) (w 0x59a01ac03502b5 0x2f6625b84bb03ca 0x2c12608c48f0f79 0x162c4724b0589f2)) (q (w 0x2b406085fc91cb 0x305620a86009827 0x4c00c801d0dfd 0x24fc5cf4c178eca) (w 0x74c13a81b8973f 0x66260cc5b90b6a 0x1b6036814b042a 0x304260dc50d0959))) (q (q (w 0x7042d64c1189a6 0x7e41b5852c8383 0x24b40e08232983b 0xd3c17541c1915e) (w 0x4940948232983f 0x1534357889a9843 0x4ac094838b08a6 0x308e1c486908a9b)) (q (w 0x3096108892913b1 0x238a613c97d1599 0x30ae1c58c29882a 0x29841db88db113d) (w 0x1dba530c4670536 0x22b435e8bd71276 0x162c3ee84531136 0x1f0a2a6c2610a9a)))))) (q (q (q (q (q (w 0x33c3c7476f87b6 0x2b322a6c7bf0a9a 0x2b3632687dd841a 0x15363b783e70a99) (w 0x1cba3b7c3e70f7d 0xfc43a647bf969a 0x1d342a687c6969b 0x28743f083f107d6)) (q (w 0x2842616c7d30246 0x1a5c4848c2f8922 0x48c029816b02e2 0x984111823d0ad6) (w 0x30c64f5814f181a 0x1ebc1068c270565 0x1f8449f82531862 0x27f41f587c70a9a))) (q (q (w 0x15ac11187d30246 0xa0451a454d84c2 0x1f4c61685a10446 0x9842b5854d03de) (w 0x984111823d0246 0x145c25c454d969a 0x38c48b4b4d8f9e 0x63449f8252922f)) (q (w 0x1f4c091823f13fa 0x309e12e85710446 0x1ebc2be8acd0e19 0x49c26c8b4c959b) (w 0xa444aa4b4d8256 0x2d3461387e0985b 0x1f642c1870112b2 0x1f743d74b4d8a9a)))) (q (q (q (w 0x15ec386864d169a 0x1f623d7c54d0fb2 0x9744a847dd8b06 0x37406d869692a3) (w 0xdbc49987c6969b 0xb8c03b831507da 0x23dc24f84bb058e 0x1c0438588a312b2)) (q (w 0x4ac09281270e06 0x1f0c2b887e10f5e 0x1f2c2ba87cf0aee 0x15343ec857b181a) (w 0x4ae4a88b4c824f 0x29ca3e3c25d1341 0x48c3e38149152a 0x974093812b0fa6))) (q (q (w 0x4ae0678a60824f 0x14c0b88c2f01c9 0xab4148891d04a6 0x24242bf870d0cea) (w 0x303412e82230246 0x4ac3f08571075a 0x1d342a687d90f1e 0x974111823d024e)) (q (w 0x4ac3f085711722 0x15343ec82230f1e 0x14e093874d04ba 0x7ac34b814f032d) (w 0x5ac0f7825301c2 0x15dc12e89170f5e 0x248c34b41278446 0x15dc12e891701c2))))) (q (q (q (q (w 0x1e3e02987c30446 0x28413c89fd0371 0x1b044a88697073a 0x15dc48b81270f1e) (w 0x1f4c09180530f86 0x1f64566825d0446 0x5d452b40538a9a 0x49e47d83b68247)) (q (w 0x281a13cc561047d 0x123c58e454d82aa 0x1e3e54f84b88d2f 0x1ebe2ef85590795) (w 0x1f0e2b285e50b0d 0x1f1e2c584531485 0x1f2e2c584530b85 0x1a606e806901d9))) (q (q (w 0x14c3d9892d1841 0x1f4e16a83aa8f9f 0x5ce0b982f70991 0x129a3e7c7cf1731) (w 0x1f3c3ec47e1867e 0x1c3430382328f9f 0x144247dc57f0fb3 0x3b20eac34903aa)) (q (w 0x104c56d490980ee 0x9942708586922f 0x2e43d949338ad6 0x1f3c1f8874d00a6) (w 0x1f3e2b585868e9b 0x1f643ee874d0edd 0x14c3d981250252 0x49614d82ac80a7)))) (q (q (q (w 0x10aa094c5910d21 0x150c4d1474d8666 0x48a3b7cb21069e 0x9942c341238aea) (w 0x1f6624788f28f67 0x1d523eec7231485 0xd245f7475597ba 0x23ce1308a9c8693)) (q (w 0x100252bc0b90ea9 0x159c5e944018ace 0x1a6131806894c3 0x20723ecc4d30fb1) (w 0x107c366481d8b2e 0x206600688188d9b 0x2ca20c3c4e7030d 0x15dc5a14a9d837a))) (q (q (w 0x27ce10489f2953f 0x2cba566c5711795 0x1ac40c4b1d8ada 0x140e19985029033) (w 0x1d1a44ec41f1139 0x20d2594c7f900ea 0xc6a597c7f900d6 0x26525a1c4090826)) (q (w 0x12924cac053015e 0x16e42de8b130ab2 0xeaa252c28b0886 0x16f42ac81cf17ca) (w 0x110c14589251626 0x2d360ea810a9627 0x2e460b2805d0309 0x262a5ccc053176d))))))))) (q (q (q (q (q (q (q (q (w 0x15ac3d94bb78bc6 0xe4c06583b88f67 0x2cae4398b2a9797 0x165c5eec5710ac5) (w 0x308601f816697df 0x14c075809515f9 0x30be06583b6984f 0x196c2f7844b0722)) (q (w 0x19e602982cd0cf2 0x11b632e86b908d9 0x1ae62b7839b0795 0x2e6418d840f074d) (w 0xe9a618c0530bfa 0x22bc478841f13ca 0x17bc30880c293cb 0x9a448440c380a6))) (q (q (w 0x116c22a885e8c23 0x1e7422987ac9867 0x14a449b4c339866 0x17342e58562986b) (w 0x17364cf86d68b97 0x29345e6499f89f2 0x292e2788a4a949b 0x16ea4c5c5e11315)) (q (w 0x79429e4c37887a 0x239c52141db83b6 0x1ede11187b683cb 0x127419c84fd1229) (w 0x170a473c053093e 0xeda61cc59108ba 0xbaa61dc0cf08be 0x118c48a4c3d8d1a)))) (q (q (q (w 0xeaa61fc05308ba 0x33c0754c418aba 0x121419984809887 0x148e0298522988b) (w 0x20ba331c0530cc5 0x14c2f7482f80a6 0x2e029800a8bdf 0xe322f9c0530be5)) (q (w 0x14c2fe438d80a6 0x17d602985f48bfb 0x195a2fdc0530bf5 0x14c32c465780a6) (w 0x194e02986528cb3 0x193a2fcc0530bf1 0x14c0d4464f80a6 0x245602989148353))) (q (q (w 0x2b8a5a2c0531689 0x14c5884ae380a6 0x31602980c49623 0x304a57ec05315f9) (w 0x197c35a405380a6 0x17f2623c74d1827 0x2a408981150086 0x452624c0bb0206)) (q (w 0x14c07981130086 0x1acc624874d015a 0xd4c18d865b0c52 0x13a42408485188a) (w 0x19cc47b866b0c56 0x1a5e26886968087 0x253c2bf88330085 0x22642e482ad0cde))))) (q (q (q (q (w 0x116c2e3859312b6 0x17ec32b474d8536 0x17ec31f81669893 0x313606a83b69897) (w 0x295c40d83d1102d 0x19ac02188ad180a 0x171c2c9874d055a 0xa6c2e4889912b6)) (q (w 0x134c263404388b6 0x10a602c48f02e2 0x1e3a021c29b0f7e 0x182a3c7c48d0a2e) (w 0x1efe03285ef8bde 0x313e0a285fb0c69 0x3146329863b02cd 0x220a629c5651315))) (q (q (w 0x1c3a62ac5650ace 0x219c00e80130032 0x31662fe831a98af 0x316e2228437182d) (w 0x31760ce802d032d 0x157c2aa84d9098d 0x5b6097816c8aab 0x109a62fc25f03dd)) (q (w 0x313a359c65b0d66 0x14e2627c233004e 0x230428e85c306a2 0x318638486a10e02) (w 0x279a30ac5f30c29 0x2540614c6384ba 0x114422586928187 0x26ee0b589ba98cb)))) (q (q (q (w 0x9942b5825104aa 0x9444dd882098cf 0x31a612f8a769377 0x300a635c93f0bbd) (w 0x9744914c038aea 0x31b60b884cc9247 0x2812637c5751809 0x1a1c1754c718aea)) (q (w 0x3743344c738d26 0x162c45c466981b6 0x13cc2778bec98eb 0x1a6e34d837a97db) (w 0x1272280c5011229 0x114c51c4a3f947e 0x31e626f8bec98ef 0x13d41ca85770ac5))) (q (q (w 0x30f263dc22309e6 0xb8c50c4c3d8bfa 0x15d42668a1984b6 0x13c42798a0498fb) (w 0x12a401a84a6940b 0x31fe14d87a6806b 0x1e9a640c4550f4d 0x160c3868675130e)) (q (w 0x21cc48184a89907 0x13cc27781b7036a 0x13cc2788c70836f 0x22b4460891e9207) (w 0x13c42ba8c6c923f 0x29a41d54c7189e6 0x13d423885de94d3 0x31fc4474c8589e2)))))) (q (q (q (q (q (w 0x11e42ef4c7f990a 0x88c5078256990b 0x17bc0314c878ad6 0x32260bd82168bdf) (w 0x194a645c725110d 0x169a646c1430c62 0x2c34647c58d081e 0x324623387a6961b)) (q (w 0x8ca375c6590dd5 0x146c48a4c93826a 0x325e02187a6992b 0x326627984ef0951) (w 0x190e4dc86431505 0x203c1f380b91091 0x99c3b284bf1937 0x327e2c585a8993b))) (q (q (w 0x19e264ecc9d0f9d 0x1e3c0db46798056 0x168400a829102f2 0x158c50781610742) (w 0x6d427a8223190e 0x21f42f0888f0656 0x32742f388670802 0x562b584f309e2)) (q (w 0x540dac0b9101d 0xeb422983e71092 0xfc43b285e1111e 0x5664e85e710ce) (w 0x2162507c2091229 0x2f3200ac01507b6 0x19b433188a309fa 0x190c05280b5052a)))) (q (q (q (w 0x83409d8a870566 0x2fb440787f710e6 0x1394229826104ca 0x100443e8517105a) (w 0x178444784f309e2 0x179c43383f10eca 0x362331c015193a 0x9ac11a87f71932)) (q (w 0xfc43b285e710ce 0x198c42c83950ac6 0x542c284f309ea 0x325c4474235993a) (w 0x219c11a880f0bc2 0x6d211acc9d0bce 0x5411a884904c2 0x17a400ac3f10eca))) (q (q (w 0x2d7a11acc9d08f6 0xf6c47b88591902 0x212420a85ad0e3e 0xe5644584f907ce) (w 0x32742f28867002a 0x8342f888488b0b 0x129c3fb82c70752 0x158c2c28873036e)) (q (w 0x13cc27784f50446 0x219c2b280151116 0x1d9464d8c9d0bca 0x219a00ac23507e2) (w 0x5600a81b787d6 0x162c36c88af0dad 0x13ce22d87a6846b 0x161600a84e10fed))))) (q (q (q (q (w 0xcac193847917d5 0x13d400a84d508f6 0x223c22986c48bcb 0x13d42da84070bca) (w 0x21642c2820d09de 0x179463b888e8be3 0x8342f8888b09f2 0x21cc26a887d0b0a)) (q (w 0x179642c801509b6 0x21cc2f285e10729 0x1e9a1cac01509b6 0x21641ca888f1512) (w 0x135443e8585041a 0x245200ac3db002a 0x6da1cac4fd09f6 0x2e5c24d4015802a))) (q (q (w 0x87411941b7893e 0x115c29085c28b0b 0x4e410281888a43 0x17c6013849e8bcb) (w 0x320a331c2951675 0x83429f4a87841a 0x2fb600a8c8a97d7 0x177a63bc7f7041a)) (q (w 0x102c55c4c838ae2 0x17f2643c481090a 0x16a2065c0cb01a2 0xdc448a4c8b8b1e) (w 0x326624c8232992f 0xed443e82e318e1 0x31dc2c883911486 0x240a638c8c1115a)))) (q (q (q (w 0x15dc63f490389b2 0x9743604c7f8522 0xe4c01185f49937 0x194c1dd83b70082) (w 0x1e9c6218b27019e 0x189433a882d09ca 0x15fc38088ad0e1a 0x82400a88870eca)) (q (w 0x290a5f6cbed0402 0x31fc4334c9d8b16 0x221a5f6cbed10b2 0x2fb65f68015104a) (w 0xaaa502c4d91409 0x240c63b4ca18412 0x190455c84849207 0x12e406881e102ce))) (q (q (w 0x290c28b8541024e 0x1394638890310fa 0x22b463b817b105a 0x23dc38088c112b2) (w 0x2fb43b285830e16 0x31da481c015110e 0x6fc29c4c71940a 0x59c3208ab90a7a)) (q (w 0x12dc0f0804918a2 0x15042c885930972 0x31c443e8a430a2e 0x139448188590aee) (w 0x256463b817b105a 0x1c2435087011182 0x544438bed0b06 0x11ec1d183f29207))))))) (q (q (q (q (q (q (w 0x19e2638c01517da 0x2a0c24d84b70092 0x20b42728b07091a 0x31e44398015110e) (w 0x212439285350a6e 0x1c0c451885918e2 0x31143808959115a 0x23dc2428c7706e2)) (q (w 0x2fb43b285830e16 0x1c9233cc015110e 0x21ce00a88870412 0x245455f83cf1091) (w 0x1e9c14b829310e6 0xdc4502887d0cf2 0x223c2b88485188a 0x160c38588f71206))) (q (q (w 0x2fb463b882d09ca 0x19d41568015110e 0x5444385830e1a 0x21ce2f685d68cf3) (w 0x13c427a85e31175 0xccc19d85389177 0xa541598209187e 0x20b427285c10532)) (q (w 0x1c24350870d0cea 0x19e400a88870b06 0x22ec648888e89cb 0x219c44586790892) (w 0x19d463f82ac905b 0x54443857b0e1a 0x219c41688591177 0xa2c0598786905b)))) (q (q (q (w 0x6d43b28c770f6e 0x19e20dac88b0eca 0x281641689039902 0x21245028c7b10b1) (w 0x320442c4a05836a 0x110c2da4bed8cf2 0x2c42ef87870bd6 0x13c427a82ad0522)) (q (w 0x19e4224876509de 0x19d423d8577002a 0x5444385830e1a 0x2124502880f17da) (w 0x6d6445882d036a 0x14fa244c3870911 0xccc29c44ef8666 0x1c0c45784ff0b4e))) (q (q (w 0x25ba3b2c7090d42 0x5444381b509ca 0x1394641888e89cb 0x13c427a82ad0522) (w 0x1c3433a86790892 0x5444388590b06 0x1e1e649819489cb 0x139643388bb09c9)) (q (w 0x13ce27284f30cf1 0x1752416c90309c9 0x20b442c856f0bda 0x13c427a84f3111e) (w 0x11ec2d186790892 0x6d600a81b509ca 0x139614c82950cad 0x492279ca591171))))) (q (q (q (q (w 0x19e638685d58cea 0x2792416cb1f1451 0xfb40da48498716 0xc2418084ae9117) (w 0x6d449186688603 0x222c43343098446 0x219e10689548cd3 0x544438a87111d)) (q (w 0x2ec43d347f78fee 0x19a42c187011182 0x300c43e8015110e 0x9a444782230612) (w 0x12e2184c1b50fee 0x145c52187f78a82 0x23043a687a690fb 0x19a444785830e02))) (q (q (w 0xc244078015110e 0x13d41488c848613 0x15c4195832709e2 0x19a423d8309075a) (w 0x160c3868675055a 0x2d8200ac015110e 0x79c25c43098832 0xf740da432783c2)) (q (w 0x17d200ac01510b2 0x4e432b41b58182 0xd4429e432b8d1e 0x11c06144f186b6) (w 0x19a62f18aac89eb 0x17f43a6c2e70771 0x13fc29f47a78196 0x2c641d3480f913a)))) (q (q (q (w 0x195437c48598592 0x20b20d3c4ed034e 0x1ad4214465585ce 0x13ac0d344298cbe) (w 0x34402e80ea834f 0xd3c20486928cbf 0x12141da8c450902 0x33c3c946b58716)) (q (w 0xc6c61d8792905b 0x216441683b905ca 0x23c41c5848d0f4e 0x1c0445687031146) (w 0x221e3fa87e70b02 0x1e4a445cac51059 0x223e48387fd0256 0x30f40208c430f25))) (q (q (w 0x222c44d83b906aa 0x1c34312838b110e 0x2dc2c08701115a 0x221e56287e7014e) (w 0xab245dc0490309 0x2e62481c20509ca 0x84429f4025804a 0x1834198833900ca)) (q (w 0x310c02085f3004a 0x189444387e70f26 0x2dc38486a10e1a 0x22b444583b9014e) (w 0x2b141c585810e02 0x17f402080ea804b 0x1fd43f3831b110f 0xfdc45683b906aa)))))) (q (q (q (q (q (w 0x1fec145888e9247 0xe9c2038923083e 0x1c3431287ef004a 0x29c05b870311e2) (w 0x222c44d80b30ee6 0xe2c2c08701115a 0xcc45be4025958a 0x17f418d8b43074e)) (q (w 0x9422580eb0082 0x1c3431287f50fce 0x29c05b870311e2 0x226c1c583b906aa) (w 0x160438088ad1116 0x13b42d44025958a 0x103c18d488f89ce 0x279605c87949247))) (q (q (w 0x882502c0cf0f29 0x212418d4a878bf6 0x2c6622e84630b16 0x960128ac513d9) (w 0xaa20bec17d1505 0x11bc60b4b61968a 0x31c612f893a97db 0x2b2a63bc25f12c1)) (q (w 0x1c243508c79841a 0x31c43c64c7b8b02 0x32062fa86b498ff 0x2a2e43e8a8b175d) (w 0x1322540c0151501 0x108462c4c8382ee 0x622208c0bd0822 0x31da210c023004e)))) (q (q (q (w 0x13ac37c4c778446 0x31fc3b54c8589da 0xd3c1ab853898ff 0x2b762c98adc9923) (w 0x171c1ab85910635 0xd5c2144c938b92 0x328e2e385c90b22 0x96a652c51f0b91)) (q (w 0x7fc3294ca78ae2 0x1a4a103c20703ff 0x194a654c41f081e 0xaa4655c293052e) (w 0x10441ac81148553 0x78c08a41038206 0x814392411583c2 0x32b619c85ac8823))) (q (q (w 0x17d46548c31074e 0x32be2a285a69863 0x1d5404a80c11901 0x32061c583b5008e) (w 0xe9c1da802909e9 0x1c0c38088f1115a 0x1d541c5857b14ca 0x32c6619886c89eb)) (q (w 0x61245dc0411175 0x22ec1dc8045007a 0xcc419c853e807b 0x117c06084f10cfa) (w 0x10a419d84ee830b 0x117c0c283a709df 0x61605f84f10716 0x13be27883f709dd))))) (q (q (q (q (w 0x22ee098812f04a5 0xee2659c0c10cf9 0x18641aa846501ae 0xe2c029800b0636) (w 0x2e05680c10eaa 0x1e9230cc0dd0e1d 0x19fc31a4cb588ce 0x119c3ca4cb7859e)) (q (w 0xa43aa867c9973 0x2ff61b78bfc9977 0x32f62b68529176d 0x266a0dcc0150371) (w 0x54142499b802a 0xa0600a8280850b 0x24fa4c8c0151321 0x544c9493f802a))) (q (q (w 0x29ee00a8a7a9327 0x208254ac0151529 0x540094821802a 0x6600a80188027) (w 0x283200ec0150039 0x5450e4a0d802a 0x2cfe00a8b3e943b 0x3062566c0151599)) (q (w 0x545cf4c19802a 0x319e00a8c66973f 0x5b2635c01518d5 0x544dd416d802a) (w 0x186606d8618802b 0x26ee3aa80950c29 0x30a65fc0130e21 0x16aa061c75501aa)))) (q (q (q (w 0x1a041674cc187fe 0x331653c8c6a9987 0x331e111825f047d 0x1282664c75d100e) (w 0x8346164ccb89f2 0x31ac53c8992985b 0x165c4fe823d199b 0x21b4111825f0ae2)) (q (w 0x24fc2ec4ccf8f92 0x178c2cb88e90ae2 0x1d4c3ae876b0ed2 0x4b411f4cd18e9e) (w 0x178c4748acd19a7 0x1d4266ac25f0446 0xc6a012cac5004a 0x2be405382c90f4e))) (q (q (w 0x335e1c580b7074e 0xd541ad8b3d1191 0xe9c57c82c908da 0x22bc2d64b3d8716) (w 0x205405c876a99b3 0x15ec66c870299b7 0x245c33e4cd989f2 0x15ec38588f7056e)) (q (w 0x7400c8cbe99bb 0x334e0988cd2997f 0x14ea38cc2c70e31 0x7435b4cdf8d42) (w 0x29ec3db4ce18026 0x27964f2874a99c7 0x2792672cb2d0cad 0x2bd46724ce788aa)))))))) (q (q (q (q (q (q (q (w 0x33a603c803699cb 0x70431884990289 0xce42a28c650466 0xab224cc5ad0b56) (w 0x3396672872503ba 0x1154675cac50f25 0x17f402083b899db 0x29c06580eb19df)) (q (w 0x33643d04cf18716 0x11546768c0d0f56 0x33ce2a2823299db 0x33b43ca84990f55) (w 0x1c343038455158a 0xe9c0148af9115e 0xe2c2bd870311e2 0x97c12e80248933))) (q (q (w 0x33d62d5876899db 0x2df467883310635 0x1c04456870d0c4a 0x23c41d3802915f2) (w 0x33c61c5857b0e06 0x29c0678cef1885 0x17ec6724cef8716 0x2fc62698bf099cb)) (q (w 0xaaa67bc4650f29 0x33e61198c4f037a 0x33ee6068cd90ebd 0x33f62368cef0635) (w 0x1a041678b3d0f45 0xee406380cb1806 0x126467e835508ca 0x1c04456870d0c4a)))) (q (q (q (w 0x23c41d3802915f2 0x88c1c5857b0e06 0x9467d8cad19da 0x1c0c47883a7115e) (w 0x208259ec38b0af6 0x268453b815512ca 0x1ec43fe8cd90fe2 0x33ee6768223158a)) (q (w 0x33643d084651975 0x23c41d38cfb181a 0x39c1c5857b0e06 0xe9c4578cad167a) (w 0xe2c2bd870311e2 0x15ec38188af1982 0x1d7405c8806967b 0x151464c85ac9983))) (q (q (w 0x279264cccf50ea6 0xb2464c8cfd08ca 0x1c3430386250932 0x2be438088ad115e) (w 0x1c0c47883a70052 0x33ee1c58b3d0af6 0x12dc25784d30ec1 0x8cc1aa835b026a)) (q (w 0x15042d68cb309ee 0x33d43a9875f0a8a 0x2564457870d0c0e 0xe9c1638af90e02) (w 0xe2c2bd870311e2 0x32ce67d8025167a 0xd541dc80d11731 0x126465980a719fa))))) (q (q (q (q (w 0x1c04456870d0c4a 0x23c41d3802915f2 0x33ec1c5857b0e06 0x23c41d388af195a) (w 0x32ce1c5857b0e06 0x2cf4659845f13c9 0x33d667985aa9967 0x119422f8cad1975)) (q (w 0x2cf44b880e70f2a 0x22bc1c588f1074e 0x2cf6659857b0e06 0x7041198cb70289) (w 0x16b419c85ab0a8a 0xe9c0148971167a 0x1c0c30388f1115e 0x2b141c5857b0e1a))) (q (q (w 0x119422f8cfc967b 0xe9c05b82c90f56 0x1c0431288f1115a 0xe2c2c0870d0e06) (w 0x32b659e88370932 0x32b4659c3ed0ed1 0x32b624c8b3d10d6 0x1fec6568c0d10ed)) (q (w 0x32ca656cac5167a 0x21ac65688130172 0x305a24cc499167a 0x14a42938c190876) (w 0x1d3c2b68bb7155a 0x33c221dc5e30b2e 0x333259ec4510896 0x165c2b887b713fa)))) (q (q (q (w 0x88c012876b0e9e 0x178c5664bb799da 0x27f43bf878d025a 0x2cf4059893b047e) (w 0x11241118ced176e 0x123424f4bb78932 0x32ce28585b6995b 0x32de2cb85711989)) (q (w 0x27f466989931866 0x88c22483ad047a 0x27f45664cbb99da 0x1ec43fe87ef0bc6) (w 0x2b366768223158a 0x333c66985e319c5 0x32ec47e8acd19da 0x2b3624c8449176e))) (q (q (w 0x276c3a480bf0ea5 0x202405c875e93b7 0xdfc17788a0976f 0x252e4a5876c85df) (w 0xde43b681190e65 0x157c2644cbb96fa 0xee449f82e3132e 0x6744a680c70386)) (q (w 0x5c426c8bfb01da 0xe2c32a87a300ee 0x2c66e82630ae2 0x22b459e844b08a2) (w 0xe9c014870112b2 0xe2c2bd870311e2 0x11543c980bf1976 0x339c3ca8917158a)))))) (q (q (q (q (q (w 0x11542bd870b11ee 0x2cf614288e08cab 0x32ee2f1843d0f6a 0x32ec05c874f1679) (w 0x10f42f18aad054a 0x32ee2b889db1982 0x32ec662c3ed100d 0x112424c8acd0caa)) (q (w 0x46456c8740999b 0x2b52667c0bf0efe 0x317449b836f03f6 0x2b560b884d91142) (w 0x137c0a981fb033d 0x2c1648861030a 0xb8c56a886305ce 0x31c06d83b90e1e))) (q (q (w 0x1dc667806901da 0x1fbc131879f08be 0x39c3aa8ac50716 0x1c04456870311e2) (w 0xb1c2bd87090d42 0x6c008879880d3 0x33341f68068830b 0x15ec38188f1074e)) (q (w 0x11241c586551976 0x1a656684990b46 0x1a466d8c3311f9 0x264a034c3ad159a) (w 0x1edc66989fd196e 0x943d5845f8446 0x1a420a84550892 0x31c43d5449999da)))) (q (q (q (w 0x105420b84990eda 0x33ba24cc06908aa 0x1c343808625115a 0x195618d8581016e) (w 0xfdc20f879f08ca 0x12643ae881f00d2 0x2b3422f886a959b 0x2b143f78ced0892)) (q (w 0x186454a4acd8932 0x18663e48149029e 0x1fbc56680e71992 0x2b366768499158a) (w 0x1e8a56ac3ed0049 0x95c6018161097a 0x28a438080c712b2 0x11b41aa835b0b02))) (q (q (w 0x1a420f83f70f2e 0x88c6768ad50ae2 0x2e5649f8b9486b7 0xa1e3db82870502) (w 0x95a65bc5710446 0x2b52664c12f145e 0x15c45668cc9196e 0x2b561d6822319da)) (q (w 0x19563bb86550e91 0xa9449f82811235 0x119456a8654999b 0x107c24c83f706b6) (w 0xfb40348acd0846 0x3354012435b959a 0x32da32acac50ff6 0x15c411183ad1992))))) (q (q (q (q (w 0x178c53d890695ab 0x2b54059878b0ee2 0xfb432a8ced19a2 0x101c24c8acd06b6) (w 0x201a1adc44900d2 0x178c59e44999436 0x2b361ad8a1a8cab 0xc6c23680b719dd)) (q (w 0x33dc56ac06907ee 0x1c343808625115a 0x2b343ff87530af6 0xfb41ad8069083e) (w 0x2cf61ad8acd100e 0x165c2ec82a51831 0x2cf440985e3196f 0x1ed42b88acd100e))) (q (q (w 0x1a4203844906b6 0x2b36232879e86b7 0x248259ec2931229 0x2e94430492181ba) (w 0xb8c17388631822 0xe9402980d50772 0x10543f7881f0716 0xfdc236831b158a)) (q (w 0x22bc451881f083e 0x15ec38088ad0e06 0x2b341ad8069082a 0x2792236c069082a) (w 0xd6c22a89e5845e 0x2b361ad822f1982 0x332608c8ad90e65 0x14a429c82851219)))) (q (q (q (w 0x165c2b885df0a2a 0x15ec38486a11812 0xee40638908921b 0x61448687a305ce) (w 0x33243d5879304c6 0x22b423e8ac50716 0x2d0c02980390e02 0x15ec073875508a2)) (q (w 0xd6c2368acd08aa 0x1db42248069080e 0x6160348455082e 0x4643a0821109dd) (w 0x15ec38486a10efe 0x39c3aa818508da 0x42a486c069159a 0x1d04635807d051a))) (q (q (w 0x13bc29c82110a2a 0x15ec38486a1121a 0x15c42cb87c9080e 0x119421483330676) (w 0x1d541fb84490f3e 0x21ac3bf806901ce 0x2fc566818508da 0x27941ad418586b6)) (q (w 0x11b605c835a8853 0xb8c1738c110ec1 0x2e9406a875f0772 0xfdc1c583a50016) (w 0x1c0c45788a3004a 0x107c2c08701115a 0xd6c214846d00d2 0x2ab415286548017))))))) (q (q (q (q (q (q (w 0x15c400587690bc6 0x1124236874f0e92 0x2fc0c28069080e 0x2e0c283ed06b6) (w 0x1eb20c2c15118c5 0xfb43b5435b88ca 0x1894456835b15aa 0x20ec2bd870d0e02)) (q (w 0x1a420a886d083e 0x24ec44a40698016 0x287c676800b00d2 0x2052034c00b0ed6) (w 0x2c3b580690172 0xd6e1d68c3280d3 0x2c03488fd0016 0x1a606089ba8017))) (q (q (w 0x160c38588f716bd 0xfce1d683f28853 0x11b623d83a30af2 0x2ab4511836708f1) (w 0x5649f801489df 0x1d062b88ccd1935 0x1fec3ef878b1026 0x31c43f2490d9256)) (q (w 0xde439c4a1f8ee6 0x24ec4848119090a 0x5246314acd818e 0x1dd43b88a950512) (w 0x24ac4868a1f159a 0x1c2c47b8ac5018e 0x105c20a8a650af6 0x2436005846d16f6)))) (q (q (q (w 0x1c044568c8114c9 0x23dc23680e7121a 0x11b6005857b0e16 0x1d72486c1350939) (w 0x1d043b64a1f8c92 0x299406384f5019e 0x1da256ac025159b 0x9456a80b319c6)) (q (w 0x4c409789609937 0x1d7c5c0876092c3 0x2b3414886530166 0x30343608c030376) (w 0x2bd42b88223002a 0x22bc3868675004a 0xed402385f512b2 0xa404a8701115a))) (q (q (w 0x23c457c838b074e 0x31c4b0857b0e06 0x1da2566c00b14ca 0x2b5464d80b30bc6) (w 0x31c50f8961159a 0x2b36236800b14ca 0x1da250fca1f14c9 0xc5256ac7ab019e)) (q (w 0x33343a44af9867e 0x33c666876c9937 0x108c2b886c11936 0x29940638961004a) (w 0x544748ad49937 0x299406389611936 0x2b342038a1f004a 0x2992474c46d0016))))) (q (q (q (q (w 0x2c4748753140a 0x33b4502875291d3 0x23a600588e914ca 0x39c3aa80bd19c9) (w 0x19d438188af012a 0x39c27a857b0e1a 0x1c0445683b5008e 0x13d6532838b0af6)) (q (w 0x1f243bf82690e81 0x31c56283ed0fde 0x331427a842314ca 0x1864144823a89eb) (w 0x9a43e48223152a 0x1fbc4358a65018e 0x1abc1da4269958a 0x13d41f682688c33))) (q (q (w 0x3314474800b08da 0x287a134c46d11d2 0x209227ac46d0016 0x1a42fa87419956) (w 0x6ec07380950182 0x1f2440f8263002a 0x11c56287ef018e 0xe2c38088ad076a)) (q (w 0x11b427a8a650b02 0x1d0227ac00b04d2 0x295c06085f50376 0x16b419c82ce8e83) (w 0x8bc1c583a71932 0x157c65348e98b46 0x1d840b884d90f7a 0x24fc4748ca905ca)))) (q (q (q (w 0x1a42fa86810e82 0x1d3c04a80c100a6 0x181c06380250172 0x23c452b88af0e1a) (w 0x11c17185810e06 0x14e4108837a804b 0x2e7c28a853b1922 0x11bc60b832f0a1e)) (q (w 0x178c3a78cbb08e6 0x10f42f188bf09ee 0x14c4ed87690d3e 0x1a8427a822f0172) (w 0x940238a570e12 0x160438088ad076a 0x9a40058a650716 0x8ac601402588da))) (q (q (w 0x13d41f6802484d3 0x11b600c8ce0804b 0x13d6059893b0f19 0x1dac53280cf0f59) (w 0x300a287c0250016 0x10a447e469f8446 0x10a6012850f0016 0x143c0058b7b11f9)) (q (w 0x105c47e4741804a 0x10a444a8c7f0e82 0x10a6012850f01ce 0x143c0738c8111f9) (w 0x22b438588f714ca 0x10a440a85810e02 0x1ef2005c00b004a 0x9626c8c030abe)))))) (q (q (q (q (q (w 0x3114065834f0635 0x114c05b8485159e 0x13643de44298572 0x5c44cb450f8dfa) (w 0x23a60658b188e83 0x317a47ec27f0371 0x20a43c94a1f8aea 0x2b560928792959b)) (q (w 0x31fe0058ac51599 0x320605380b70bf9 0x125437c80970441 0xe9433e8af5137e) (w 0x886347858b0052 0x2e5a24ac2c50a1d 0x123424f849b004e 0x24da287c75f0ec2))) (q (q (w 0x5c426c825313d2 0x320417387a30aea 0x2c642c582e31182 0x1c0445683b90572) (w 0x119c2bd87030716 0x1d2c1118ced0016 0x27a6005846718fe 0x2e5e440893b0f05)) (q (w 0x24ec3c04c998d3e 0x24ec3b6478190ee 0x119c3a587ab0166 0x27a64f48ced0016) (w 0x2c6411086370a1d 0x1c04562838b0eaa 0x118c22e88af1146 0x162c2bd87031092)))) (q (q (q (w 0x1e5c47442218016 0x15ec3818221016e 0x1a7c606800b08ce 0x31fc67689e9018e) (w 0x23242e082ac8443 0x19d40598781172e 0x15ec38089590e1a 0x8843a58ced0766)) (q (w 0x31c6768c0d0d3e 0x2c2338c7f13d2 0x123c57387608443 0x1d7c0a884df0956) (w 0xc6c16483310672 0x118e16380290bfa 0x2c233845311fd 0x2182110c2210a1f))) (q (q (w 0x32a44cc45c187da 0x25dc2c580d70c2e 0x11c15c88c10e06 0x1c04456838b076a) (w 0x23a60058a650af6 0x185405e894b0c21 0xed402382b9018e 0x15ec38088ad0716)) (q (w 0x1846532809501ce 0x17c22e0cc0d0b81 0x216418d85fd0052 0x16442e483570b82) (w 0x1844365829b0a82 0x230438188a311e2 0xed402382b918fe 0x15ec38088ad0716))))) (q (q (q (q (w 0x2c1108a65012a 0x35e5d880d68b83 0x1ad41a7861718e6 0x2dec2098409090a) (w 0x1c2c47b80950b82 0xed402382b91182 0x15ec38088ad0716 0x39c005822114ca)) (q (w 0xc6c05b80ca8b83 0x162c42488e9081e 0x1c0445683b50572 0x23c41c58095074e) (w 0x2c532857b0e06 0x1d84676869e8be3 0x2ddc1ab85f08c23 0x22b41c583b51182))) (q (q (w 0x17c6005857b0e02 0x2cc5cb87d70f01 0x2564606874b0d3e 0x15ec38080c71182) (w 0x123442c461794ca 0x328c35ac8a311e2 0xa6c08187610ebe 0x303434f86170256)) (q (w 0x31fc386862d19da 0x11c15c80c71182 0x170438088ad076a 0x23c41c58095074e) (w 0x2c532857b0e06 0x24ea081c2210be2 0x10a43a4876919da 0x23dc2f8810317ae)))) (q (q (q (w 0x8841da8a650e16 0x15ec38088ad0716 0x2662081c5c10016 0x15ec381858b074a) (w 0x4a466b45f18016 0x32643c082e5091a 0x1c0c478838b181a 0x26ec0598701115a)) (q (w 0x118a094c047018e 0x1b2c308859105ca 0x1a8438088c10256 0xae4005857b0e12) (w 0xe94676812888c7 0x31c02384630052 0x254456838b076a 0x2c2bd870114ca))) (q (q (w 0x31fc04a8029150e 0x11c15c88c1162e 0x1c04456838b076a 0x17040058a650af6) (w 0x40e11081030be2 0x4a60818cb90015 0x15d460885dd1809 0x2d0c30d80d68443)) (q (w 0xfb440588071056 0x1ffc073892b004a 0x31c4608ac50fca 0x22b41da804705c6) (w 0xe9c53280950e02 0x2c2bd870311e2 0x35e08181290716 0x1d4c231c12b0f29)))))))))) (q (q (q (w 0x2c08180d70b83 0xfb45bd880681af 0x4a406b8103074a 0x35e081800b0b82) (w 0x40e005846713ca 0x4a62e285330555 0x162c2d489d309ca 0x40e28781028b83)) (q (w 0x14ea287caf70555 0xa1408545f18a3e 0x324c42c8cf88c23 0x1b2c14d85450a82) (w 0x30402386150bfa 0x23041da80b9015a 0x181c47888a3115a 0x1c3438187010cea))) (w 0xe2c2bd8a5714ca 0x40c06b800b158a 0x17 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,66527567732821),(9,119860593524869),(10,9408668234492650209430),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(18,1040440377923149974),(24,125355601207437),(26,71335183677961894102401192),(30,103374078441400680801665031),(33,69825498357791),(40,13825794191),(41,1842018981268332550),(52,3136185199805159628806),(54,8560068465856640852101),(72,7674638256169058181253),(97,26296055177628833565302788),(98,25389877416327517323706372),(101,15089828501747556081668),(108,8412530502476195242009),(123,9224371956933029240979),(134,991299),(138,10551960974367977103386),(145,1071984270167023791),(146,21475876895),(147,115465033918161135642271766),(148,14094753694022032531518),(149,572023678968258585),(158,10920927381589449711621),(161,10773132750418941878276),(162,10773348923201055662084),(163,10773348927599370608644),(173,810742502202318980),(174,1026915284316102788),(175,1026919682631049348),(179,1324083581899038726),(180,1324114368627269638),(182,1040433780048076967),(185,9076843046387410346119),(188,1035923583082487942),(190,108202919603131817482592293),(194,125906699329705),(195,307042076661112988414421516332),(201,846776247694729353),(211,15238812103564413272082),(212,1806001728584532012),(218,14647097636781151109126),(219,881501563282706316697627066372),(220,102266259734690),(224,15385147558008279416877),(234,15906668685),(237,202315508604967),(242,4686022490508124471376),(246,139654017433777),(247,1107986675551035542),(248,1144052860663316666),(255,14610298719827592052777),(259,1783483730447704105),(263,3984933591627522580497),(272,1144041314314469545),(282,197370861035621),(296,104465954029718),(300,8265145763751085457574),(308,1040432680334966931),(316,116010826244260),(317,1108009767241474203),(318,21475729489),(320,851279847053607069),(322,1139514621251829917),(323,631423775762667308418344435869),(340,14611262516536061296671),(346,80273342496835),(351,887298196832829572),(352,896305396087570564),(353,950348591616016516),(354,124804368744580),(358,1459212463857246212),(359,1459221259950268420),(368,1026937276964839556),(372,1468220762757849094),(373,1468229558850871302),(375,8523328114940160647304),(384,1062975419496824969),(388,1585335794821341201),(397,15053020595190753755202),(399,923326993851793540),(401,932334193106534532),(403,1612345298024652847),(404,986377388634980484),(405,17614319690372888063741565640026431525),(406,119860593524899),(420,16913375373),(429,139644487065687),(432,616568497283720817802066059390),(454,262468981064678267941168398340),(455,1950085029682249736),(458,269902968825080357342314709038),(464,981902380739747986),(481,8523224517305122979973),(483,154487894032464),(505,1117015867118518359),(512,9187550532977523703905),(520,8120541225),(528,162730942472197),(532,7139722649295479755817131203305495),(541,631425893117043759524246388760),(559,9408979010355736256681),(561,6641399890214407012377),(566,981897982156013608),(577,1661881595122647120),(580,9445746397716004733073),(584,15436906723),(586,7305671841799350550630),(587,981901280825409620),(588,1008905278953545780),(594,9445872502353392214173),(607,140754200363189),(608,3137893),(613,1071984270166909094),(626,1819524075560099884),(631,633902378470275643323539177662),(632,202316515500080),(633,115465624213971494951764030),(634,76776124426792095321858073),(640,2535571103424878000936832075251758),(641,14021128846212858519629),(643,13429788191944442740780),(647,14094753694022032146479),(648,130307430383788),(649,138554371571884),(656,14093884496543895789647),(657,314470321470415540720478142508),(658,13503584176538181550126),(662,131407076245678),(663,139654017433774),(678,9335097462319832539309),(682,1071983716921057446),(706,169328750534692),(714,14757962780698666025018),(720,136901949825174),(722,14021128846213328445508),(736,122115602805093649527840874),(741,9482775003198496850098),(742,14021128846213328445476),(746,29059178527),(749,1153061708313116862),(750,139654017376430),(754,1333121018059104264),(759,19948161548430509430849540),(760,1657394489108856879),(761,1769950938648330244),(762,1787965337157812228),(763,2809904),(764,1751958533056086060),(765,1823994134176776196),(766,1842008532686258180),(767,945855437886111891),(768,1878069770264944708),(769,3448953),(770,2891897),(771,3547445),(772,3579091736498750930966),(775,3481873),(776,76472675441733133845897356),(777,1612345298024325127),(778,19948382936384840604368900),(780,1932095923027591238),(783,3449113),(784,1771072099553237975048),(785,3514649),(786,3547417),(787,3318043),(788,3350811),(789,3383583),(790,3547423),(791,3219749),(792,3252517),(793,3285285),(795,3350821),(797,3252519),(798,3285287),(800,3350823),(801,33249260523574189116170278),(803,3449129),(804,1008859098927800343),(806,3547433),(807,1769972931565568044),(808,8449455565305607004329),(809,1783483730447679532),(810,77078356066364781036322973),(811,1819512527466643500),(812,1842030525603495980),(813,14352044320389790793794),(814,14499618272979467206722),(815,1261055727171215367),(816,1044961022799618212),(817,210015244632123),(819,14757962747159198941214),(820,9408979023552627589310),(826,3547457),(827,4686036011753105244222),(828,25301082143),(829,3219781),(830,262473514794756239832709087236),(831,3318085),(833,3187015),(835,3252551),(836,3285319),(837,3318087),(839,14942340130748496445506),(840,1878068121400131634),(841,14610298737421724516418),(842,3318109),(843,1108016365720871127),(844,80273342496875),(845,262472305868950137102397882384),(847,1040432681140428950),(848,3481969),(849,3449173),(851,2810153),(853,3449175),(855,3514711),(857,2150173130585465956269840052797468),(858,15385048483766427336781),(859,756685010740740136),(860,9408839397120100843670),(861,1026900988382969956),(864,1107989974287294614),(866,53332622934064),(867,954843394345042004),(869,1720444884831887391),(870,1878069770868924493),(871,3449189),(872,3481957),(875,208915598884965),(877,3449191),(878,3481959),(881,544961945942654984),(883,1585336894333083677),(884,1134987379439861884),(885,1652879341253935148),(888,3984960644562173681705),(889,3023201),(890,1143994578694602878),(892,1860053722890649650),(893,963850593599782998),(894,1035908187637710950),(895,684627416702812184),(898,3121529),(899,563005484933038128),(903,1008886589873487968),(904,810728206269186100),(905,657604719426961424),(907,59380138213393),(908,114856402490079214700298309),(913,3137895),(914,991280),(922,1878056574514536489),(925,1117012568181407864),(928,1040435979876712617),(934,12618036865013211381767),(938,548888),(939,68726255165481),(946,1697925787183595597),(951,945892588104301574292467490895),(956,1116976830361927800),(963,762626681281511635831277133874),(967,4685936921015491215398),(972,80273342496798),(979,8296352310013454361379438493581316),(983,631423777755100336306609701014),(985,140754200363177),(987,12617949353),(988,1044962122311188646),(990,1044962122311188649),(991,19948751844240868136501252),(993,1148554809748234424),(995,14093884498193163231319),(997,14093884498193632993367),(999,140754200363192),(1000,76171403262567752291106972),(1001,125908847075538),(1004,127008962699433),(1006,1616862093402497118),(1008,8560320698774741164228),(1012,9445872513899875238061),(1019,1612356293946564646),(1024,9445872513899271258316),(1031,114861531198320620314665008),(1036,8523422683936004055175),(1038,1148555906038276252),(1040,9408668237791386419350),(1042,991294),(1044,8523816991),(1046,756652568838610967),(1047,59152694578462176571797440854736879652),(1048,122407650373614628820762655),(1050,1116972980930379896),(1052,1035926878865449012),(1054,8120680465),(1075,8120680489),(1081,631425591586668726654827495614),(1086,14094924830806597419046),(1091,1012719579562548998697247719428),(1093,756671263690399767),(1095,25502392427),(1099,12618036870511105556559),(1100,1720444885033271358),(1101,1540282755446382614),(1102,14021056788617746849869),(1103,1720444882952806462),(1104,8523332619641111781512),(1105,3416421),(1106,196270208417840),(1107,3468379737509561810952),(1108,3579060201952221798408),(1109,12618009843414641926169),(1110,3383639),(1111,3416445),(1112,3121505),(1113,4612235516962065334364),(1114,4612235513113774637133),(1115,1071984270166614182),(1116,1720444884832018494),(1117,135252682408099),(1118,1540282755446104086),(1119,1153061709319864540),(1120,3383679),(1121,3137917),(1122,4612235518062315143248),(1123,1148557009912430812),(1124,1612349146651205702),(1125,136901277941812),(1126,98964100251700),(1127,8053751832),(1128,136349710483552),(1129,10268639328),(1130,8053850136),(1131,98966314844212),(1132,3137913),(1133,3137657),(1134,3121473),(1135,12950091770787864870978),(1136,1153061709319733436),(1137,3579091739247999860758),(1138,4686036005155297280092),(1139,59152795997940253360276976861945643044),(1141,123155570753620),(1142,10268442708),(1143,2941271),(1144,3416405),(1145,136901949825159),(1146,9076843046387410722982),(1147,3514721),(1148,2892097),(1149,66524010659876),(1150,619027450555899340452879679642),(1152,1148557009912430780),(1153,14906410433264178569257),(1154,3137857),(1155,1148557008301686972),(1156,828755250907390102),(1157,98966315139124),(1158,1603372184301772898),(1159,963840147366527024),(1160,3137905),(1161,3023207),(1162,262470492037476332793191841836),(1163,193520556744781),(1164,103366442524819),(1165,846777897163530409),(1166,1148522370933604502),(1167,15237582613719651237950),(1168,855785095612801159),(1169,1010196854899861886605644628034),(1170,9445872513898734067869),(1171,21476401200),(1172,23689936944),(1173,101715093651496),(1174,3416373),(1175,101715094102056),(1176,10268639318),(1177,17181909161),(1178,69822808715641422282408068),(1179,1071984270166769830),(1180,1071984270166769833),(1181,139100570427549),(1182,855785096015585430),(1183,140200551743650),(1184,9371909852130196578344),(1185,25703202864),(1186,1148557009912398008),(1187,9297843613625530097688),(1188,9445854497302006636713),(1190,1044936279962443912),(1191,3449209),(1192,12148088965),(1193,63777626147688221615734916),(1194,8120680496),(1195,563016480385048643),(1196,3383655),(1197,1720444883154198590),(1198,116010826121366),(1199,9335052421375286984858),(1200,140200081907862),(1201,563009333559525456),(1202,756688860172288040),(1203,572025879065509936),(1204,968375086901149846),(1205,118209849352345),(1206,1143998428126150782),(1207,69827377963100),(1208,208915598712924),(1209,2621481),(1210,2621617),(1211,1720444885033213983),(1212,136901613223960),(1213,2621457),(1214,2629929),(1215,1044961022799683748),(1216,684600476050317336),(1217,1585336894333091927),(1218,4686022481711024300054),(1219,175930383663135),(1220,209463475421276),(1221,9408979025203304448222),(1222,136353737015382),(1223,1031425481885720733),(1224,9298203974172413624516),(1225,1139514621721690274),(1226,1823994134915129350),(1227,1040435979876712614),(1229,76170886956420413016080517),(1230,563017030140936221),(1231,1711563579859968036),(1232,12349513892),(1233,12618144956902162448454),(1234,9335097462319832735940),(1235,4686022487209388245054),(1236,1126026915603955899),(1237,841870561897736548819600580690),(1238,563017030140936284),(1239,3121495),(1240,3579091739247999762454),(1241,4686035998007800537158),(1242,563017030140936277),(1243,196821105041475),(1244,10920927384338698674214),(1245,135121184504201220),(1246,3579091739247999860806),(1247,1711437685778645084),(1248,5132058759699407531524040141357188),(1249,53332622934078),(1250,1126035161941188755),(1251,136903559659604),(1252,21475344425),(1253,1148555905367113890),(1254,68727664902206),(1255,68727664902192),(1256,136900472635432),(1257,208915598884909),(1258,139654687866964),(1259,810732055700734004),(1260,193520556818449),(1261,98966516727893),(1262,1711436586065633372),(1263,1603350193733673028),(1264,4685909894469455069254),(1265,1261030437330010129),(1266,83568588398622),(1267,103366442524836),(1269,16711590052),(1270,810740297608003609),(1271,1711436585126035539),(1272,108312969494662),(1273,8389361709),(1274,9408947493954839863391),(1275,138001327235236),(1276,1333121018595975206),(1277,756674562896945192),(1278,101167217918125),(1279,515045322516465967765447049350),(1280,136901815607460),(1281,18858098736),(1282,810695765172363287),(1283,9335097462319832473764),(1284,16711589925),(1285,3375145),(1286,6789217068525882196125),(1287,262470492037476332793191866414),(1288,9224480046619869503635),(1289,1612358492500041798),(1290,1135006070466060313),(1291,1585320401457291293),(1292,846825343151766330858523050071),(1293,810701265616691252),(1294,1148557009911980194),(1295,1040431031470203030),(1296,2621631),(1297,9445881522749001547966),(1298,117656267702335),(1299,8560320698775009263749),(1300,544983389372465174),(1301,3506217),(1302,2891817),(1303,117658684162199),(1304,3506224),(1305,53332488618032),(1306,9298019301845659697308),(1307,1612349146651058246),(1308,4686036004056188305456),(1309,1153058410315186329),(1310,15237506057473788264470),(1311,32644723813277031559643172),(1312,136904230830164),(1313,1720444884832018526),(1314,17047216301),(1315,1121523316177813639),(1316,117657945956485),(1317,9408915964908889538722),(1318,4612172463818771496996),(1319,12617973941),(1320,1117010915222388856),(1321,954810955395702807),(1322,1747442840008957956),(1323,5704802357),(1324,1612356293946564678),(1325,9076838540034976899143),(1326,9076843046387410321479),(1327,1040435979876712623),(1328,9224493560170953719986),(1329,544987237797478422),(1330,544987237797502998),(1331,572025880273731646),(1332,107602515472476604881190948),(1333,1035944471051493460),(1334,1022420481855627428),(1335,9408884439714383601799),(1336,1040432680938946695),(1337,1144049557631836310),(1338,1711436586065502237),(1339,1031425481885761669),(1340,1108016912322150575),(1341,77380661434328480975593634),(1342,572017632124321840),(1343,572013783833624624),(1344,76473819184912146277613718),(1345,1612349146651205670),(1346,1040435979876737174),(1348,572013783363747871),(1349,115465624470698665555320926),(1350,4612163455519736479785),(1351,1657394489109307440),(1352,29058646064),(1353,1107986675349635135),(1354,9408668239440653861014),(1355,1612345298226036774),(1356,4686035992509906411542),(1357,208915733127260),(1358,14021128846212858257453),(1359,631424986680919950936589779111),(1360,572025877991653407),(1361,69827108929567),(1362,15385147566807594008612),(1363,2302000),(1364,963856087936311321),(1365,572017632325533727),(1366,9445881522749001416894),(1367,954832948111769641),(1368,202326179414064),(1369,202326180470832),(1370,1333157309995941929),(1371,138001260150965),(1372,15053020599039849799746),(1373,8276168942867349097396086977994818),(1374,1657385142790520909),(1375,1585320401255964703),(1376,3547177),(1377,3088425),(1378,991273),(1379,136353669611561),(1380,9445881521099733065823),(1381,24696938544),(1382,92367500550184),(1383,1585336894333083733),(1384,136353871233108),(1385,130307430523052),(1386,175933135773736),(1387,3547184),(1388,991249),(1389,193520556802125),(1390,1720444882952609823),(1391,1153060607593251003),(1392,136347965653055),(1393,119996218156275477900419097),(1394,24696938576),(1396,9371914346387263750270),(1397,1585335794821406800),(1398,208915733127269),(1399,229256563826780),(1400,1878069770869022805),(1401,208915598762076),(1402,208915598639163),(1403,1720444884831576111),(1404,8744801638765108428936),(1405,12617949348),(1406,378344154771636230),(1407,195720251220004),(1408,1612345296145506342),(1409,1612345298225864751),(1410,563016480653590596),(1411,544994935452770340),(1412,13209454080476299665487),(1413,66522131382280),(1414,940932357460450251106844975108),(1415,1603340847884836932),(1416,20605184100368234123130393486581350404),(1417,9445872501803636400285),(1418,210015244607582),(1421,47525620721578902731620967330032566290),(1422,631425591586668718407550746814),(1423,1612345298225651719),(1424,14094897809210108289103),(1425,1711436586065633325),(1426,21475876923),(1427,21475319839),(1428,1116968032187777040),(1429,1026940575633997924),(1430,1711543788650594349),(1431,9150242661430939549736),(1432,120960709206212),(1433,1720480069539807326),(1434,1603372184301772868),(1435,175925082054687),(1436,195720251220036),(1437,1720444884026376251),(1438,2150158270771006118244576347389983),(1439,8043748802220791185540),(1440,12064648055249806393410),(1441,123314344747336099095494722),(1442,1819512527466668073),(1443,9408911461862038323398),(1444,981902380337037398),(1445,69827176415294),(1446,8744783632612264771741),(1447,1589840494832894014),(1448,1139540462862303419),(1449,1720506457818873950),(1450,572025878663118940),(1451,572025878663102495),(1452,122408425186410819356295234),(1453,119688342092277903713206338),(1454,1657393389127729200),(1455,1585335794821480533),(1456,14906410421716353761321),(1457,1585335794821480477),(1458,103366442524835),(1459,609136625549340423124380074134),(1460,123323420585954960334340162),(1461,13134568224772871299149),(1462,1711436585126035547),(1463,3121200),(1464,7895778477331723239472),(1465,572013784034779167),(1466,131407076245695),(1467,1720444885033402462),(1468,1026922432013565992),(1469,66526963810396),(1470,66526963794000),(1471,114907086069852),(1472,13209309965288424849455),(1473,4686036004055785652309),(1474,1468220762757849127),(1475,1612345298024800335),(1476,195720318328899),(1477,1860085060582785106),(1478,8560118005452541853745),(1479,101167217917989),(1480,10920936384940078211079),(1481,1585320400517718047),(1482,631423775762653795970396266658),(1484,30225949706249592599789572),(1485,9408961004756541432034),(1486,3088737),(1487,9445881522748464136354),(1488,619044376919506660841263349906),(1489,233653603532848),(1490,1711563579859968068),(1491,1540298698834763798),(1492,131404995559591),(1493,1657384043010195473),(1494,3579082729299630088214),(1495,1720444883556876350),(1496,1720444883556900895),(1497,495449291499372592),(1498,4612122919274464075798),(1499,1026919681288339541),(1500,8412544059460740776068),(1501,120960977641668),(1502,1153058409375654072),(1503,1585320400987488287),(1504,3375225),(1505,1121526065091354820),(1506,1153058409308528824),(1507,33249260510085932839911446),(1508,1148557009912316094),(1509,1540278906014343187),(1510,1603340847884836900),(1511,563003285842878486),(1512,2924665),(1513,9224480049372071608498),(1514,1531292599292960835),(1515,12987079838376353505309),(1516,108209708004949294739423238),(1517,1148545463832297679),(1518,1148555359101272242),(1519,70126147096801536703266948),(1520,9335178530960543547549),(1521,1062977070777933988),(1522,130307430326444),(1523,71637304344289428509073540),(1524,77380661420849021262217422),(1525,202317387923497),(1526,77077323039681759478480920),(1527,1148557008368713906),(1528,1040457421158686884),(1529,138554371571901),(1530,968378385436033174),(1531,4685968444013859700798),(1532,1585320401323089951),(1533,8560329682881567031432),(1534,202326046023728),(1535,121504155836510),(1536,1148557009039925461),(1537,1040432680939102358),(1539,21476401329),(1540,1564793),(1541,1787985130246430726),(1542,15369412777),(1543,1139510223473770653),(1544,127008962560169),(1545,12876304794493026664514),(1546,1878069770600489028),(1547,981897982155882520),(1548,77380587633858430155210914),(1549,8449626711987856973988),(1550,16040902799),(1551,1468229559052197894),(1552,1324083581899038729),(1553,1878117051278311474),(1554,53332622688273),(1555,84627906768339931943206918),(1556,37782510954693660796141590),(1557,4612122919274128515094),(1558,12818784297),(1559,12617996332616565071891),(1560,4237604392511168490373094808816430610601000964),(1561,139652338819167),(1562,9408884439712303276198),(1563,9335178530961348853917),(1564,1720444884026613847),(1565,12617982821817683009561),(1566,30830486412040401280090116),(1567,2576128491667288936085707345477676),(1568,124809335447748),(1569,1261055726500126728),(1570,193520556818509),(1571,20605184100368234344513846969725632540),(1572,262463237744553761983627837444),(1573,19948973304261589440970756),(1574,12617996332616565121031),(1575,6247229765881803170348101124898822),(1576,32038674249289998237229062),(1577,1148557009912447198),(1578,136905774579814),(1579,1008926177124515936),(1580,262470492037476332790507159556),(1581,9335047910074916995096),(1582,8560118009301034123397),(1583,1107985025880760470),(1584,1697926886695206991),(1585,103366241099940),(1586,119687567288493311217205314),(1587,9187334327205899813014),(1588,1031423832416788613),(1589,77078245480485829779751074),(1590,9076870067985174806697),(1591,130857387729065),(1592,139100368904345),(1593,262474119257666047147430658054),(1594,1720444885033345086),(1595,1148517421923115158),(1596,24696938537),(1597,8121049129),(1598,6937173413731375992848760355668055),(1600,1842018981268103174),(1601,9076843046387410583687),(1602,227056332455986),(1603,123323420671528301392281666),(1604,97318457409577),(1605,208915598770235),(1606,262460819671553603842240454660),(1607,1711436585126027349),(1608,202317387915335),(1609,8276168942867201469388755357417534),(1610,2251609940426824538008949281472556),(1611,2150175605558518084890695901233196),(1614,1720444885033345118),(1615,208915733127276),(1616,21475344429),(1618,1720444882952634415),(1619,1148522370530853014),(1620,119688268305299409180672066),(1621,1783483730783207455),(1622,1603338098971279396),(1623,1711436585126035507),(1624,1144037465016746079),(1625,9445872513899338105005),(1626,69826169790551),(1627,77380661434359819607441570),(1630,9408979015306290380975),(1631,981897982156111924),(1632,1008905282778824789),(1633,1837523628649390084),(1635,12148048025),(1637,1603350193599184932),(1641,12349513891),(1644,68727597736028),(1647,233653603762224),(1649,77380661434325731995099298),(1652,7231862353554427674757),(1653,11275280414),(1654,833265444986740821),(1657,169333045501988),(1658,14020912673430140526628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753176,get4 s2753176 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753176 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5840b88a830ec1 0x40e49a802481af 0xb9c4388c1110f5 0x185e1dc8aff05c6) (w 0x1c044608cb50b85 0x2c27484ed0af6 0x5c425c887a8c37 0x1e0627584e902c2)) (q (w 0x1a240b384b905d5 0x25c0d3463d8c7a 0x95c06383b90c7a 0x1a4445689590f02) (w 0xe2c2bd87030e02 0x13a40d2831909da 0x15c456287f509d6 0x33b4111861b111a))) (q (q (w 0x185a31ec00b101a 0x18cc12b8143018e 0x22b44ac81a70f02 0x1c0400280011146) (w 0xe2c2bd863d0e06 0x15c456287f50346 0x33b4111861b111a 0x95a0d1c00b101a)) (q (w 0x1c0406389590f02 0x2c3fa857b14ca 0xfb443241a7958a 0x185c22a87a48c2f) (w 0x2c0d180b90ec6 0x69c2b8888c8c2f 0x230427486170b86 0x1c0c348821b0e02)))) (q (q (q (w 0x13ac1c584ed0af6 0x2e43b141a78016 0x2b1400581a7125e 0x88c3e8400b8346) (w 0x1ed44f587da8347 0x177426341a7825a 0xfac3d446178992 0x1e2405987668c37)) (q (w 0x2c233861a8c67 0x186e23384530f3e 0x18f63ca893b0f55 0x88c4498571050d) (w 0x1a2600583eb050f 0x2c3e8c3eb1021 0x69c34487d08faf 0xa94658482b8016))) (q (q (w 0x8f4140816b04a6 0x212611182870ad6 0x177c1d083250a59 0xd2401b48598ac6) (w 0x14f247fc4af11d3 0x212424c492f8de6 0x2c0d383ad1056 0x21261f686329057)) (q (w 0x26c37a49358016 0x9dc24887c30ac6 0x16844798171031a 0x303451a81a3051e) (w 0x88c4fe823d0ad6 0x1daa0c6c9eb029e 0xfbc22f828f89ea 0x1ea20c6c935031a))))) (q (q (q (q (w 0x1f0e43485a188aa 0x25b43c680b30ed5 0x284442c493594e6 0x68c53c81710922) (w 0x117c54a893f18d6 0x27f40a78935103a 0x6343e1856b13d6 0xeb41d18223181a)) (q (w 0x20420c6c4490016 0x12644ed800b07de 0x69c30d882b031a 0x32b443f418d8016) (w 0x1a7c16580271146 0x31c06780c30e4e 0x21d41c58a990d96 0x22442c58101181a))) (q (q (w 0x2c3d4800b1276 0x68e4a887788187 0x26ec2fe829b1925 0x26f402386b51182) (w 0x105c47186bf0d7a 0x21fc1f6886917ae 0x2f405581a30d3e 0x30c3c486330166)) (q (w 0x2c1c5883310ea 0x21aa061cc0d031a 0x127c1d283eb17f2 0x171c31e88770a82) (w 0x5ac12982911132 0x2c0d3893b0502 0x88c11e856b181a 0x1dfa0d1c9eb026a)))) (q (q (q (w 0x117e54d8423082a 0x12663c58bd710d5 0x186e3b68bd70f3d 0x36c3878bd7003d) (w 0x2cc3ae401f81ba 0x14d4157463d8efe 0x186c00f863d177e 0x5ac12982910b92)) (q (w 0xfac22f84991326 0x22bc35e872d0346 0x22b435786751146 0x31c44d86b10d52) (w 0x27ac11e8a73029e 0x69c11180c30ad6 0x7e2df818d0016 0x1f42061c0d10bf5))) (q (q (w 0x2c6a0d1c00b003e 0x18a43ca829b15ba 0x29c2428acf1572 0x1af439683f10ea6) (w 0x1ac445686af0c5a 0x4043ff80c71136 0x1266005890a88bf 0x94430dc1f70bb9)) (q (w 0x5c40128c030aaa 0x226c21483b4804b 0x10a61c586af11ee 0x10a439686df1515) (w 0x12643a980251016 0x6340d1880708be 0x2c00f88110b7e 0x117e1f889da8347)))))) (q (q (q (q (q (w 0x2c00f88110346 0x1a24614886c803f 0x94c06382a5112a 0x8f4140816b03de) (w 0xe2c49d82870ad6 0x2a520d1c2230016 0x224c31982878ef2 0x155611189fd12a2)) (q (w 0x12442b1809b0585 0x24fc479825302e2 0x53c49a881d152a 0x15542b589eb13fa) (w 0x2c1118c0d0346 0x2bbc4078b988347 0x17d44f986530402 0xe9c57a8c2b01a2))) (q (q (w 0x1b0c47888af0d42 0x204c20a8b5f0d7e 0x2dc27087b30bc2 0x201c24c8753014e) (w 0x20543ff838b0fae 0x63400f81a31022 0x1e7a00fc00b034e 0xfac435418d87d6)) (q (w 0x12660a4893e8347 0x155611e89931469 0x2382314c3eb100d 0x186c3de46898bc2) (w 0x157c12884d7116e 0x1e5230dc56b04ae 0x1f0e47886bf17f2 0x281a3ebc4d71779)))) (q (q (q (w 0x974408480f829a 0x7e005801f04ca 0x6e2415c51714b1 0x281c0dc48598a16) (w 0x7a44c9865114da 0x144a0f4c19b033e 0x194625584a9068a 0x23860638bad0f41)) (q (w 0x319249ac2810485 0x25340f4494b8bea 0x6f429d41e982a2 0x25b65d6874a929b) (w 0x25262b285e11291 0x6e244cc2991131 0x8f412182250292 0xdc417286089333))) (q (q (w 0x13fc28049e988a2 0x14fc1a9853a8a03 0x28463128c42940f 0x1ea2501ca0301d5) (w 0x33c3d44a598016 0x143e14c850e94cb 0x2c536c47b11a5 0x2a6605c801e950f)) (q (w 0xed22f8c2010be1 0xb642574ae785c6 0x1d9a58bc4df02a6 0x2c5438b198172) (w 0x23a458b4a87803e 0x952474c15305b2 0xfac5434b1b9442 0x15462a884aa950f))))) (q (q (q (q (w 0x226a5cbca870bd9 0x10542298a9b135e 0x2e661f88b96935f 0x26cc021804700d1) (w 0x9442e888b69367 0x1d72601c1711806 0x30165cc8a871532 0x7c05c80c712d9)) (q (w 0x26ba4b6c38b082a 0x4d45e649af9366 0x854601819f0ec2 0x1cc427086cf00ea) (w 0x13e42d687170e36 0x25b44d7876b002a 0x2e43a7841504ca 0x301405c875f003e))) (q (q (w 0x25b65cb801f1732 0x1da24d9c4d71805 0x25b454ccb991532 0x330400588d292db) (w 0x2a1e543801f045e 0x1d2a601c03f0975 0x30a605c8c0587e2 0xe2c20a80c7175a)) (q (w 0x30540148c309857 0x35417288f1115e 0x2eb44de86bf01a6 0x1d843a5845516be) (w 0x26bc5cc876b1366 0x105413284930716 0x2a1c61580b90eaa 0x2a6400f8b9712da)))) (q (q (q (w 0x25b62698bfa81a7 0x107e20f840f1229 0x121a4d7c22b1069 0x23443b34a8786f2) (w 0x13e46614a998016 0x16b4060805309fe 0x1afc06a88af182a 0x11545af8bad172f)) (q (w 0x2a643d484150716 0x7c00588911066 0x1f5a5ccc01f0172 0x34c49947d784ca) (w 0x4bc0cb40d39732 0xc1c0ce4b99825a 0x316260ac1710f7a 0x1842615c2e705ca))) (q (q (w 0x464048821300f2 0x2efc1b783790e8e 0x226c20388ad0d7a 0x11543ed838b175a) (w 0x8a452588b68123 0x2443c44611932e 0x31c3bc87a9017e 0x292e00580d3003e)) (q (w 0x30c600588691212 0x2472494c929177d 0x24a41488921135e 0x4643a383790422) (w 0x2fc3c488931862 0x7c4348a4b0f52 0x32ac61249298016 0x292e26f8a6e935f))))))) (q (q (q (q (q (q (w 0x29be10a82130371 0x2a62317c62f0c19 0x1ea2612c00b0b42 0x224c005801f0086) (w 0x2444944c318016 0x1ea42df847b01a6 0x30c400f80bf0f12 0x2eaa048c2630016)) (q (w 0x2443b349298422 0x2422048ca990016 0x26ba484c0c704c6 0x98c2fa80150376) (w 0x4643a387a901aa 0x2fc06087891212 0x1f6c419801f015a 0x24461880c70016))) (q (q (w 0x2c3b38c251532 0x46621e86548123 0x29fa32ac29b175d 0x2e404849098422) (w 0xfc46604091803e 0x179c00f822f135f 0x24253fc09101a6 0x7a54cc74b07e2)) (q (w 0x276253fca7f0086 0x2eae1bc8211125e 0x1daa53fca7f1531 0x178453f8a9987e2) (w 0x7c05c809101a6 0x34c499809081a7 0x29fe1048c5081a7 0x3062612c2850b71)))) (q (q (q (w 0x2ab421d8cbd085e 0x1212217c74f0b2e 0x218221dc5390de6 0x28ea379c863178a) (w 0x30aa51dc56709aa 0x1aa435a86910b22 0x12341c5889b178e 0xedc0638a8a8d6b)) (q (w 0x2a2e45689591182 0x2ab20ecc1d90a59 0x165c2eb836786ce 0xc601889f68baf) (w 0x1744fbc3711621 0x238c2428917159e 0x189405b838b01d6 0x226c45686bd0d62))) (q (q (w 0xfc43a84aad88a6 0xb640ac84aa978b 0x30c629484c6978f 0x2fc616c815317e1) (w 0x21f64ac88c110f9 0x15b40dc816d1861 0x269616989a482db 0x268a618c0471879)) (q (w 0x26ec023861311de 0x170c14a85228c27 0x10f448345238b8e 0x23be51d876a8b8f) (w 0x226a4ddca3b182d 0x19ac45683b51862 0xa444c584491392 0xe2c47785d70a4e))))) (q (q (q (q (w 0xd343aa85670962 0x30c651d8bb69393 0x11c4dc86a7076d 0x8344f08c3d0092) (w 0x33024dcc4530eaa 0x30c44dc8a3b9476 0x2b44dd834d1392 0x12c41c580b90182)) (q (w 0x31661f887609377 0xe3a63fc0b91531 0x1c5c36a81650bde 0x240427b8bcd147e) (w 0x3164246820d18fe 0x2e43aa80ad0182 0xe3e05c88d50276 0x17bc44d86a70311))) (q (q (w 0x2aac5d582e70c26 0x1234106851713c2 0x3041c5845318b2 0x4ec05c8755015a) (w 0x2e41c7861391aa 0x1a9e1f88bb6871f 0x2e462c438f871e 0x28fe49f85d68e2f)) (q (w 0xfc405c8c170e9e 0xe3c1468c7f0aca 0x101c21b84451376 0x184e05c8612871f) (w 0x184c43080430f41 0x10dc22289bb071e 0x14a4142438f880e 0x1bbc55849bb973e)))) (q (q (q (w 0x145c55587a08ddf 0x2ac6430886f041a 0x2e824c5c4791315 0xa1400d81310266) (w 0x2004190898b0a52 0x272447785970b72 0x23be2b383ad0746 0xdc428e84830a79)) (q (w 0x120e229820d1372 0x1aa401e80691135 0x120c1d287350c8a 0x23bc51d84530086) (w 0xe2c2588c310276 0x23be05680c10172 0x2f344c588a30ddd 0x200427b831d0642))) (q (q (w 0x31fc2cb85650b6a 0x83409d83ad0e2e 0x1bbe353838f11de 0xf40c489d90bdd) (w 0x1cd432286a90d7e 0x2b4060838b08a6 0x83409d80b90eaa 0x2e430983a511aa)) (q (w 0xe3c47786ef1562 0x184e2948b9e871f 0x117a377c28d1375 0xa34309438f871e) (w 0xe3a08cc9070232 0x14b4511438f87d6 0x1c5e4528bcc88bf 0x1fba452c4550f25)))))) (q (q (q (q (q (w 0x2e45e248ef87d6 0x2bfa1c7c38f1317 0x1d22260cb150982 0x178454c49b987e2) (w 0x1ab24e4c0b91377 0x2ae41db851d1746 0xe2c02980691686 0x102422980b90eaa)) (q (w 0x1914354803c9477 0xe940218a3b0e6a 0x4ec260820d0716 0x87432b464588a6) (w 0x1a40b184fd0d6a 0x2aac32187170bf6 0x120c4f0851705ce 0xe2c22984c10c8a))) (q (q (w 0x2e43aa80ad0182 0x179c4d7820d0276 0x262c1c789c90d4e 0x58e2cd885880d3) (w 0x28fa1c7c4551809 0x16e42db8c5b0a16 0xed2241c74f0b2e 0xfd43b089171856)) (q (w 0x13bc29488ad11ee 0xa945cf866b0ce6 0x120c142828d0566 0xfc44ed87630e9e) (w 0x11ec3aa838b075a 0x2b406080b90aca 0x2e454c820d071e 0x26ec05c806911aa)))) (q (q (q (w 0x30a2034c98b0172 0x1a405c88d50086 0x30619a818680d3 0x102455c80cb076d) (w 0x22b447b8481090a 0xacc05b866b0ce6 0x61e3ff880d0716 0x8340c3890b0ea5)) (q (w 0x18a403487e51436 0x58c2de406980d2 0x117a0b1c2850b72 0x175c5f641878bae) (w 0x2c544888aca871f 0x120e294812288bf 0x130614b8c0b1955 0xd2a277c5191929))) (q (q (w 0xb4c222838300fe 0x3134029434b8a12 0x1b245df8abf1572 0x1ea422a8ac10d62) (w 0x1fe441988850716 0x2e446a80691022 0xe82029c0691022 0x9fc201c09f0806)) (q (w 0x1ae22cdc2291352 0x15cc34b45d788ea 0x19161118c688c87 0x1a7a34bc2631241) (w 0x1d4177469f84ba 0xe3615d838c85df 0x31aa353c3911875 0x15cc5b346b58ae2))))) (q (q (q (q (w 0x17be3aa85ee8d73 0x30f230ac7550c29 0x9944d947178572 0x216603988e88e6b) (w 0x19f246acb651331 0xae4639467d856e 0x244612e8ce291d3 0x1402490c4d91829)) (q (w 0x139c1ca450189ce 0x262e15c8c2a872b 0x1552277c4e909dd 0x15b4217455599a6) (w 0x239e57f88e6885f 0x10ba252c4a51625 0x33c5d6442f8bc6 0x8bc0d38a1c9333))) (q (q (w 0x26be26a84be834f 0x7a4d9c12f1325 0x1d8c06949bb901a 0x1cb458a801e9393) (w 0x94063889b0d5e 0xc52012c453045e 0x119c32a42f185e2 0x153c2ad825a9437)) (q (w 0x147428b87168a9f 0xedc54886b09477 0x264c48d4a3f8716 0x149637585249237) (w 0x1ddc3c28aad0ee5 0x24ec2d184f50166 0x114c20b88e289eb 0xe2c27a876b0e92)))) (q (q (q (w 0x24ec063863d1276 0x13d62b5826114e6 0x1a2375c0611405 0xab2034c3f109ea) (w 0x1d9c214867315c2 0x2d82214c453110a 0x18542fd829b15ba 0x238c33a88c1008e)) (q (w 0x105c36486bd13c2 0x1e2405e80ab17ae 0x20cc442838b18e2 0x10a402980e708a6) (w 0x1a43fc88691126 0x1d3c059877080d3 0x1a40d380528157 0x10a61c58bac834f))) (q (q (w 0xfce0d383a307e5 0x105c54a80c71759 0x88c3d4878913fa 0x14c1c5825f18e2) (w 0x69c03483f30fb6 0x19144fe828680d3 0xa1e3ed825f0446 0x123c26785271735)) (q (w 0x1a40d3886887e7 0x1d44059877280d3 0x13d61f58068834f 0x2d340858031186d) (w 0x1baa018c28b087a 0x1d1c067820d0536 0x46c08e87a90ece 0xa2c2e388930062)))))))) (q (q (q (q (q (q (q (w 0x14c27a87f900d2 0xc627a80691092 0x42e3d480cf1309 0x24942e385891126) (w 0x2e421e88110516 0x1a41c587670c66 0x11430a411b89ea 0x171e4ac8a3d097a)) (q (w 0x14c08d82870061 0x287c43f461589ea 0x8f43bc89931512 0x224c12f82230c8a) (w 0x1fe43ed820d0c2a 0x13d43d4811b0062 0xa6c51f411b80a6 0x1d9c3d480cf08ce))) (q (q (w 0x1fe410685e31126 0x185627a80690236 0x29ca319c7f71171 0x19143bc887f0aea) (w 0xa6c53e851704be 0xc430a87a908ce 0x1fe410685e31126 0x14c27a80690236)) (q (w 0x6741148a6e8063 0x2724018405384a6 0x1a405c89ba80d3 0x1d0a034c3f10062) (w 0x27645d7802500ea 0x7ac35e872d033a 0x94c45686af0522 0x31c0b58453076e)))) (q (q (q (w 0x24ec53989930c7a 0xe2c2b587b70446 0x1a44a4826b19a6 0x2524135828f0062) (w 0xfc4018806909c2 0x80432c402587d6 0x264c46a40698412 0x221404880308237)) (q (w 0x2b9c2644025804a 0x101c2d889aa8063 0x960058024851f 0x172227ac12b0f41) (w 0x157c28a825b0522 0xb8c06384c9126e 0x22b446089a3076e 0x6e22d8c4530aea))) (q (q (w 0x5b230ac99315be 0x265c375c55f0452 0x8823a1c171127e 0x684627422183ee) (w 0x1dc614d87928343 0x1a3c60f83f90769 0x3441db47858d16 0x1e16347878507f2)) (q (w 0x29f43358a3b123d 0x1e12424c4530562 0xfac420478586e2 0x5a601f816891ab) (w 0x121248fc3e110d1 0x943cd4925925e 0x165c3f488be925f 0x22fe2fe8ab88fd3))))) (q (q (q (q (w 0x25524a4c3570e2d 0x13444bf49858532 0xd7404749bb891e 0x1b2c2338ba686bb) (w 0x99439a861a9393 0x6a4333461b82e2 0x1cd60f581b88ccf 0x13924f0c5e70fad)) (q (w 0x7240cc4a038412 0x54c5134a1f839e 0x22dc50c4a3b891e 0x170c1488515126e) (w 0x114c2d88543113e 0x16c646088ad0aea 0x10f621c843d0ef5 0x462110c22118dd))) (q (q (w 0xaca08cc4390bc6 0x17ec501c2ad1406 0x292c4e286fe9433 0x13642ba848f1476) (w 0x13342af8996947f 0x227c17185150522 0x23041db83bb024e 0x3092266c575115a)) (q (w 0x2d4c63e4a6f8886 0x2ccc2ab855b0b12 0x2a262c488ad1182 0x310426c83890061) (w 0x16d440083450756 0x4ac3cf40318886 0x2a461f088690b6b 0x192c3118c430f51)))) (q (q (q (w 0x7415f464b8312 0xb7c16d832d0032 0x2d402e8a189533 0x4ac3cd4aab814a) (w 0x2a44558c84b155b 0x1e145014a91804a 0x260c2428c450f0b 0x22b438686750eee)) (q (w 0x230458a870b11ee 0x2b2e229857f0e02 0x2a242d884d30061 0x22b4229857502e2) (w 0x15fc3808acb0063 0x16440854a898962 0x280c1b8868f0722 0x19ac35e8c45090a))) (q (q (w 0x221441987890062 0x2a4405884531512 0x1c3433a87848063 0x1c044608b15115a) (w 0x1c2c47b8453188a 0x4ac4c184850f2e 0x1c2c47b84530962 0x30c075410b8afe)) (q (w 0x19ac30e8aab1406 0x2722061c0a5016a 0x22b446087a9019e 0x221441987f90186) (w 0x2ac454880310216 0x34450c4031804a 0xeea085c0a5016a 0xaec1da47858082)))))) (q (q (q (q (q (w 0xf842f549c98572 0x2ac2018c0310b7e 0x2522018c031004a 0x3ac1dd812700ba) (w 0x286623188109293 0x186c3d940318062 0xf9c018461b89ae 0x67460380529513)) (q (w 0x3ac4ec80590e7a 0x114c335861d0d7a 0x186c42085b1018e 0x1f0413289e102e2) (w 0x135c2b380251512 0x2a9c07540538062 0x157452e83b893c3 0x8344f04a5d8712))) (q (q (w 0x188c3398aab1523 0x2c5405280b51292 0x114c1dd82b91182 0xaec4d14949915a) (w 0x9446a42b98572 0x191c09b81809347 0x17ec424866f09ca 0x252406880e90216)) (q (w 0x30c26a85b102c2 0x2d4258820d1346 0x1fac4238817014a 0x14c0188a89004a) (w 0x30e01288ca80a7 0xc2074c9030565 0x1dfa018c0530186 0x184c537405387c2)))) (q (q (q (w 0x30e2cb84430fd2 0x72085cad90f7d 0x24dc24a852701ee 0xeac17f82d705a2) (w 0xee41dd83890892 0x136408580390082 0x110c258817b02e2 0x15fc38088ad0b2e)) (q (w 0x4de56287ee81ef 0x29405a80eb01ee 0x15fc3868625103e 0x14c1f0886d10d2) (w 0xf8432480b10062 0x112408e848880a7 0x10402d83bb0e7a 0x3dc562810a81ef))) (q (q (w 0x189440b80cf1886 0x15fc38088ad0e1a 0x178c21e879b1096 0x14c427877b1082) (w 0x2d40588031004a 0x2b143fe4053814a 0x10408540f79126 0x60662188ab023b)) (q (w 0x2d407b817b0f5a 0x22b43868625014a 0x224c41d857f0e02 0x1c5a07bc0530062) (w 0x2b143b9443d86e2 0x18940c044898162 0x15fc38088ad0e1a 0x12240bd876d0303))))) (q (q (q (q (w 0x1e243bb80a5016a 0x287c28844898162 0xb4461a828517c2 0x165c1d587d305fe) (w 0x2974309c4d90886 0x15b4075805909b2 0x1c04456870d0c4a 0x10421e46498afe)) (q (w 0xeac1878612887b 0x1744263430f8886 0xc3c2b0855d194e 0x5c42b680c709b2) (w 0x184e0b886490186 0x184c3dd81810f21 0x10f4455418182f6 0x23dc38088ad177e))) (q (q (w 0x3ac675843d8e16 0x1c3431280a5016a 0x12c40c0888b0afe 0x14c24480a5016a) (w 0xb441d5418181ee 0x17445248ca685a3 0x1ef426382f70582 0xc3c2b0855d0732)) (q (w 0x30c2b6817109b2 0x2842187c7db0187 0x278221ec70d087a 0x2efc1b8871700ba) (w 0x2b5c35886c91156 0x1fe410687a9019e 0x2d425883ad061e 0x3dc2448181014a)))) (q (q (q (w 0x1044fb40f780a6 0x2fe40758485188a 0x33c22a88ab0d4e 0x22b447b879b0303) (w 0x1c34380870b0c4a 0x205c423884b0afe 0x2d401285a301ee 0x3de1f3805380a6)) (q (w 0xc3e18e832108f1 0x16e42038a2d17f1 0x1f5c3f588d50dde 0x1e6c2f085970f82) (w 0xc442780b10ef6 0x14e07b802500a6 0x188c35788f70301 0x11e621f8cbe81ef))) (q (q (w 0x1dd422487851329 0x82408c85d90cae 0x310c1488293052e 0x189445682ad0566) (w 0x15fc38687010cea 0x15b42cb87ff101a 0x9440185e3019e 0x204401888150f6a)) (q (w 0x96a244c0530f2a 0x108407b461381ca 0x834386870b0c9a 0x20342d187e50afe) (w 0x10f42c140f78ffe 0x30c3ba80a3015e 0x200c25883ad01ee 0xc440a80250f6a))))))) (q (q (q (q (q (q (w 0x1e5424488071022 0x10cc23c403180a6 0x200c1f3803081ef 0xeda018c053004a) (w 0x11e622e843d8722 0x1d9c3b588290e95 0x26ec3af44898062 0x233a324c1350276)) (q (w 0x9424486ef8af2 0x5c465344898062 0x2b04063893f0ea2 0x22b42b08389076e) (w 0xd1438687010756 0x11cc2378c170afe 0x178c21787e90892 0x1d643a78c010872))) (q (q (w 0xd1624480250062 0xb32061c3ad0185 0x127432b83390cfe 0x8cc2a4821d093e) (w 0x7741048199026a 0x2ec392882503f6 0x1cc403a80c30e92 0x28fc0b8875f15b2)) (q (w 0x1d643b1874f09b2 0x1c343038597004a 0x30e2bf87031146 0x298c1dc845105d5) (w 0x182c1c980950d06 0x62401f80630bde 0x2b6410684210306 0x1c04456870d0c9a)))) (q (q (q (w 0x30c3a886490afe 0xd143ae87530962 0x1d9c01287590912 0x943ac83e70062) (w 0x296c1da40318062 0x834108873680c7 0x98c06d8268812b 0x9a6414879e8187)) (q (w 0x17221a2c02511d9 0x1e6a031c89f00c6 0x29a2210c84b1052 0x29ea217c3890a8e) (w 0xcb4161446f84ba 0x11ce28a8b9e865b 0x121a244c68f1689 0x7f415845498836))) (q (q (w 0x17be0be8bcc83fb 0x7f2324c2d70755 0x1b2c3ca41fd8532 0x1a0e2c187011182) (w 0x17ba0b4c1690305 0x1c0c4518a8f0a2e 0x1c24350870112b2 0x245414987928bdf)) (q (w 0x1a3a365c371081a 0x2fe43c947499872 0x290c2a18a8a8eeb 0x2a2c1d881268eef) (w 0x256445685171426 0x1b2c24247859182 0x1fd43f38c450902 0xab41008209114a))))) (q (q (q (q (w 0x23dc38686750e4a 0x1522365c57f0e16 0x1a9c3c9484986e6 0x12042428371188e) (w 0x1f9c01285a3188a 0xfa43a888a50fea 0x1c2c45688f70d96 0x10aa365c57f0e02)) (q (w 0x5d461a442b9826 0x146417288c89117 0x22b43b78484913f 0x23dc380876f9182) (w 0x2b1436548cb8e16 0x23b658a888c8d97 0x32c2fe83930771 0x252610282b29207))) (q (q (w 0x268e1c1837f08d9 0x2786225840d0901 0x1214240840d1571 0x284628b8c3893ef) (w 0x10aa50fc0c714c5 0x17f2516c5390676 0x2c4251fc0b5014a 0x31141dd834f081a)) (q (w 0x152252dc4850902 0x19452d8c6506ea 0x28c2fa85f30c1a 0x28b424343758046) (w 0x1c24350870b11ee 0x2ec4c585c68a93 0x209432b82930152 0x1a3c29a82090402)))) (q (q (q (w 0x1c043aa89e10e4a 0xdc42c1870b11ee 0x12cc5c58ca68153 0xb5418a40bb82c2) (w 0x14d439244b389be 0x4540dd8c508b8f 0x12e4653874b127e 0x86c10e85c701ae)) (q (w 0x12cc3af848d0df2 0xed4063804705c6 0xe441fe83fb14c6 0x1cc403a80a9188e) (w 0x942d18ad906e2 0x1d3c3aa86cb02f6 0x8bc01887610ec6 0x22b4386862d07d2))) (q (q (w 0xdbc622870112b2 0x1c2c47b8481090a 0x145c3a440478b06 0x11c3b588cb1406) (w 0x19d446088f7188a 0x1c34380870b0ec2 0x1d5411785830062 0x7a2023c3e90ec6)) (q (w 0x287c4a940a989be 0x12444e28bef0712 0x15c42cb874f0d96 0x2e544c940d787d2) (w 0x15c4111825d0512 0x5c449f8996822b 0x61463180d70292 0x254412e874f022a)))))) (q (q (q (q (q (w 0x35e1f482230d96 0x2a43af87851781 0x145c5d5873100ea 0x13345e040a984ba) (w 0x1d8434f8171018e 0x97406b876b0152 0xfa436580470ea6 0x151c1d784b6808f)) (q (w 0xfa44c080468153 0x35e05a87be808f 0x189453180eb0726 0x1c0445689c90e1a) (w 0x22b41dd82e70b02 0x311a0f4c5810e02 0x2c435388ab05ca 0xebe2c08701115a))) (q (q (w 0x311a398c8c10eed 0x1c0445680b10d4e 0x2c2462347498b02 0x1dde2a383910162) (w 0xed41c880b1188d 0x6ec1008c508f0b 0x2ec148893f0562 0x1be410e85c70972)) (q (w 0x12340588c4707f6 0x1ccc03a84b30f42 0x1c3433a817b0f22 0xdbc2c1870112b2) (w 0x168c1d882e306e2 0x31c56c86cb004a 0x1e1402380cf01a2 0xdc462288ad1392)))) (q (q (q (w 0x12142408ad903d2 0x160c380870b11ee 0x94365817b008e 0x7a406787a50b46) (w 0x11c365817b15b2 0xdd41c980c48177 0xedc1dd80230082 0x28140f4c9c901d6)) (q (w 0x22b438588f7101a 0x160c38686250e02 0x2ec2d1802502f6 0x1eb205dc0470d96) (w 0x2c462383fb1486 0x168c1d78777112e 0x22b44e48959004a 0x23dc2408485188a))) (q (q (w 0x1c0446088ed0e16 0x20521bac0470b06 0x11c05d837508c6 0xdc43a487a28177) (w 0x22b44e480250b46 0x12042428c450e02 0x11c2c1870b11ee 0xc405d880b10f6)) (q (w 0x2c421540bb87d2 0x21241bac44b08a2 0x112c22884870a92 0xebe2c0870b11ee) (w 0x22b405a80a50f4d 0xeba1d8c5810e02 0x2a41d8844b1572 0xebe2c0870112b2))))) (q (q (q (q (w 0xb540a6850b095d 0x1e443d086b509be 0xcdc19d8b0f0b2e 0x1154224848706ea) (w 0x1c2c47b87031146 0x2ec1d785150b06 0x168c01286cb008e 0x942d183af0b8e)) (q (w 0x3aa1bac0470176 0xecc173821f01ae 0x13ac05484b7190a 0x5ec56c837509d2) (w 0x1c3431280bb0d96 0x11c2c1870112b2 0x1e5c3ca80bb06b6 0x11543d180bb08aa))) (q (q (w 0x2a61f480310176 0x7bc4b0891b1529 0x7a4063857104ba 0x8bc0bd80250b46) (w 0x1c04456870d0c4a 0x2a42c1870b11ee 0x279a05dc0470d96 0x97411182530932)) (q (w 0x1f543c081150ae2 0x160c38089590176 0x7a205dc0a90d96 0x1c343808625115a) (w 0x26cc12840d78b06 0x9744128291127a 0x2a042f585b883d3 0x7a44f38b650292)))) (q (q (q (w 0x31c23d857904ba 0x23b424080d7080e 0x1c0438588c111ee 0x942d180bb0b06) (w 0x8bc02386cb02f6 0x137c4bf40478152 0x209414888ba8177 0x1edc12e8571022a)) (q (w 0x11c61986cb0152 0x1cc43804047875a 0x35e621879e8153 0x7a602383e10fdd) (w 0x139434e883d06f5 0x13f427d868f0cba 0x7a21adc53b0a7a 0x11c1a241e9958a))) (q (q (w 0xf841a2c0470eba 0xdee50d874a86eb 0x31441ca8209151d 0x227c5418c3905ce) (w 0x256446086a11426 0xa5428b87010e12 0x28bc65343af8532 0xec6098812f0fc6)) (q (w 0x2d41dd80a50239 0x1c3431280cf1886 0x4762c18701115a 0x2a0c46482e71895) (w 0x34417383ba8767 0x12ce1c98c2e88c7 0x47640f811d0f3d 0xc9c05280b50765))))))))) (q (q (q (q (q (q (q (q (w 0x112408e43b3891a 0x15c41d985150bbe 0x160c3808959103e 0x476148886d0b2e) (w 0x2714129816f0e1d 0x15c412e822312a2 0x5ec148811d100e 0x476023886d0b2e)) (q (w 0x29440f87bf01ad 0x160c386862502f6 0x35a2a4c0b5107a 0x15241738a97007e) (w 0x1c044ac870d0c4a 0x8f206bc0470b06 0x201c12e8223022a 0x1f24436811d01ae))) (q (q (w 0x11cc1d940d7808e 0x1fa42c1870112b2 0x10e40f4817b0bc6 0x308c1d5411d86ea) (w 0x2c3c0d482c70b2a 0x239c1ca813f0462 0x123445186a70526 0x227c08e888d0f5a)) (q (w 0x10e445687030b46 0x1c044ac848d064e 0x35c14883b10b06 0xdd407381e90922) (w 0x13dc600411d875a 0x1c9209fc83b1712 0x22b43538293141e 0x1e520d4c5830e02)))) (q (q (q (w 0xece21c8907022a 0xecc0d489111019 0x178c400832f113e 0x228c09f84390b2e) (w 0x256424683270e06 0xa441d885830e02 0x239a0d4c3ad01ce 0x1eb43538293171e)) (q (w 0x205444f825d0446 0x22b4193811d0352 0x4fc246870112b2 0x228c0f4849101ae) (w 0x20941ba85830e06 0x14544c58a3c81af 0x1a9c5cf80a5016a 0x1c0445687a1019e))) (q (q (w 0x178c43887cd0b06 0x21e44838c0103a6 0x47602388610872 0xcbc08e846f1011) (w 0x178c48381d30a22 0x1f3443c84391802 0x7a402380d710c2 0x1e941d740d786ea)) (q (w 0x25644db812b02f6 0x29fa08ec5830e02 0xb9c276835b1606 0x22e461c8a831676) (w 0x47428b889f1426 0x1a84460817b008e 0x1c044ac89b70e12 0x35c09587a10b06))))) (q (q (q (q (w 0x176206bc1e906ea 0x14241f28571071e 0x4762cb8c010bc6 0xa4408e83e50ed5) (w 0x19d4156834501ae 0x15ea08ec57d0e1a 0xfa41bd40a98152 0x4742be87011182)) (q (w 0x42c1c4874c823b 0x310c05280b50756 0x22b43868625019e 0xb543cf85830e02) (w 0x2c43bf8443103e 0x21b209fc04702f6 0x4540c241a98b6a 0x11c09f88070f92))) (q (q (w 0x68209fc0470352 0xf8409f41a1843a 0x35e06b81e9023a 0x11c06b83e110c5) (w 0x476023813681af 0x1c3c10d80710f0d 0x1c9434b899703f6 0x5c406182ad0522)) (q (w 0x181c33a811d04c6 0x35c018857d0e1a 0x265a061c047100e 0x88c08a823b0932) (w 0x35c436825d02e2 0x30c08e80470f92 0x5ca023c04704d2 0x30e2ae855309b2)))) (q (q (q (w 0x229a023c3e1008d 0x35e068805d05ce 0x265a08ecae11125 0xd8c29641378522) (w 0x153c1e581f30986 0x15c42ec85db0ab2 0xbcc26c84c8827f 0x1ae42e9893682e7)) (q (w 0x7a61ed88568353 0x21c463d87d90fe9 0x215c43d81e9110a 0xbcc03a88a08437) (w 0x2b941b783790e8a 0x2ce416383d510ca 0x1c243fa88a30d42 0x215c2c08c7b0e06))) (q (q (w 0x21ec0f488850436 0x190463c816683d3 0x12e402482e90d1a 0x13a40d28319096e) (w 0x1a84380895909d6 0xf6c442857f0e12 0x27320d2c1e910ae 0x175439741e98536)) (q (w 0x8ee14d85c88437 0x2e0a18cc4d50989 0x2bbc336432f89f2 0xd6e06f825a868b) (w 0x2e1c1a885470769 0xdee22a879a86eb 0x96a1c7c4f90a75 0x94402405780ae)))))) (q (q (q (q (q (w 0x9436343af9006 0x73401a43b1808e 0x9424b41cd8952 0xbe45a343b39692) (w 0x8c07543e58a4e 0x2cb457a86528873 0x15bc238866888df 0x16ec2cb85ea88e7)) (q (w 0xbc0cc44998b7a 0x1312017c1530956 0x130e2b3848f099e 0x228c36d817d0939) (w 0x145c51c87270e52 0x5f627c848d193a 0x3114275c40b0635 0x162c59084531306))) (q (q (w 0x196432786650542 0xfc02084ba89db 0x153e58f80eb0a93 0x101c20a8b310d8d) (w 0x1c6c5e885a48b2b 0x1b9428345b58c06 0xdcc55e45078cb2 0x171e26784aa8b7b)) (q (w 0x22b451e8ac90775 0x99426b8bfa8ba7 0x17660ee89148bab 0x180e01280471081) (w 0x190609781330991 0x19a63e2857305e6 0x1a5e23b8475197d 0x1a764028047075d)))) (q (q (q (w 0x1ae62b285e1030d 0x1b2e3a783f10fb5 0x1aca372c26312d5 0x237c23546b38676) (w 0x1c3e14d879888d7 0x1b1a393c29b0f21 0x6c399c00b07d2 0x144a3a2c0170022)) (q (w 0x1d143a7474985b6 0x30b435b47458d96 0x4bc2bb835b0dca 0x6c00886fb0262) (w 0xdac3d7435b802e 0x6d21b2c56f06ca 0x1d141ad40ad815a 0x19820dac74f0d96))) (q (q (w 0x12a42898133025a 0xd6e099812d035a 0x20d41d883cf0df5 0x198600b801b0022) (w 0x2e40558c0f0f69 0x6d4073812d0262 0x1b2e5a082e88157 0x1b9625c8b85096d)) (q (w 0x2ae33080ab0f81 0x106432c86810599 0x22bc2d68c8b082a 0x77410487030052) (w 0x209439285830b6a 0x6c00888350faa 0x2ac3ef84f9002e 0x1d162058b6c8cc3))))) (q (q (q (q (w 0x1f8c2a98c0910e5 0x16242c5852d0fa6 0x144c2d4831d068e 0x6b416a84ad09ee) (w 0x1f7c23d81b10266 0x5c00d8011106a 0x14b6096835b09a2 0x1f0420a87190c01)) (q (w 0x160c38188af0a5a 0x4cc09686610f9a 0x4441a80ab0fbe 0xd6a055c0170036) (w 0x1eec546413389b6 0x168c09986bb0faa 0x2ac00b80110036 0x2e6403a821886b7))) (q (q (w 0x1384135852d8336 0x4b40d6835b0f62 0xd6e05581b1025e 0x6c1ad80b50e21) (w 0x1bea1adc0170022 0x4400d855387b6 0xf9c3634601802e 0x5c00d8011004a)) (q (w 0x1f7c30086618156 0x14b21adc0ab06b6 0x6c4097812d035a 0x2a343d884e104ca) (w 0x1aec3ef87d50f76 0x4400d80ab0266 0x1d43894133802e 0x6c0fd82110332)))) (q (q (q (w 0x4bc09680170022 0x2ac10687b109c2 0x13543308668825b 0x1eec0c041ad8156) (w 0x187c33588ad0faa 0x154c33988f70cde 0x5c008801b0f32 0x4cc1ad80ab0b46)) (q (w 0x1f8a096c12d0562 0x4b414886b90e4e 0x2ac0d88133035a 0xfac3e440ab836a) (w 0xf543e4412d8156 0x15cc0b940ab8156 0x4c451086128267 0x15fc38686750ae2))) (q (q (w 0x4bc008812d106a 0xeb40da80e70036 0x4ac3c84131802e 0x20d40da81310fc6) (w 0x5c00d8011025a 0x4b405586fa825b 0x4600d8011002e 0x20d200bc40f0b55)) (q (w 0x19bc4a783db0afe 0x2afc5b440ab855a 0x4c627f85a6825b 0xa5c32c86050259) (w 0x16544f987990526 0x2ac15f82b50d32 0xca418f832318ae 0xf3c363801107aa))))))) (q (q (q (q (q (q (w 0x88c5f740ab906a 0x1ba41ed80aa825b 0x4416282c3025a 0x2e41e786c68157) (w 0x2ac38883dd0dfe 0x1bf428a8c6c8157 0xb041628baf0b92 0x83435b88db0022)) (q (w 0xf5462b417392aa 0xc8c194879908b6 0x2ac37a8011063e 0x60438781728303) (w 0xf6c41a80ab0dea 0x2dc2fd40ab8aee 0x7cc2974173814e 0x1b920c0c4c9098a))) (q (q (w 0x26420d6c6930d0e 0xf8436341b189b6 0xb140d888350016 0xc8c0558b49057e) (w 0x6d60088329063e 0x168c0da87570d75 0xecc1f1873a836b 0x2d240da86e90762)) (q (w 0xca418f83230156 0x2e437f41b58022 0xf9c1f886c706b7 0x14b439988348a5b) (w 0xc7c19180ab1692 0x1bf22a9c0110652 0x134432982070de2 0x29401e89910bea)))) (q (q (q (w 0x15042a18b2b016a 0x32bc2d38aa50382 0xad434c82c5080e 0x22b4386864d057e) (w 0x322c2a986ff0e02 0x1ba42be8703115e 0xc8c0558b490762 0x20d40088329063e)) (q (w 0xf457e41c18a5a 0x127419b80a50a8e 0x1f4c35d8ccb154a 0xec437482c30382) (w 0x1c34326800b0d8e 0x1c0445687031146 0x20d40558b490afa 0xca42a986ff0a5a))) (q (q (w 0x706008831f0646 0x1f4c2038bf90f31 0xb0c09d82079656 0x2c36381b518ae) (w 0x2d242be870b11ee 0xca418f83230156 0x4ee29688350022 0x4ec0e084f9040d)) (q (w 0x1ba40da8c570586 0x23dc00586c70762 0x2ac5a4857d0e16 0xc8c194852d106a) (w 0x20d209dc011063e 0x137c4c883e70762 0x114448a41b5858a 0x102c101820b0383))))) (q (q (q (q (w 0x2a1c184853f090a 0x102c0e0420386f2 0x2df424281df0832 0x1efa0e0c5390a7e) (w 0x153c05a8c27014a 0x228437e848d161e 0xb0415f836f06e6 0x2564451870d0c4a)) (q (w 0x80c38980750e02 0x1a8438188af1916 0x160438588f70e12 0x2d241d886e909f2) (w 0xca434c82b50156 0x1adc008831f0646 0x2a740e041df8276 0xad434c81df0a7e))) (q (q (w 0x1a8438588f71146 0x1c0c4578c8b0e12 0xec437484f90b02 0xc7c19180ab1692) (w 0x315c37f80110652 0xf9c1f083e9106a 0x4418f83230652 0xafc0da86bb0746)) (q (w 0xc8c19480ab1692 0x4ec35b8011063e 0x2d2434c8090836b 0xc7c19480ab0d8e) (w 0xd6a048c0110646 0x4ec35b809107e2 0x1b1a048c1b50d8e 0x2d2434c83e7003e)))) (q (q (q (w 0xc7c19183290156 0xeaa09dc0910022 0x25c435d41b5880e 0x1c0c45789910383) (w 0x7c36382c3036a 0xafc048857b0d32 0x2d241d886e9058a 0xca409d88350156)) (q (w 0x77e008831f0646 0x6d40ef84df0381 0xb0c2bd8703115e 0xec400f86c70dd2) (w 0x2d2415f813b106a 0xca418f83230156 0x7e04886990022 0xa4427681d90bb5))) (q (q (w 0x2cb415886f50892 0x8344c18af50902 0xf8462b8bf90bda 0x2ac5a482b50d32) (w 0x4418f83230652 0x15e42d1801f0d6e 0x1c04460870d0cea 0x2c363870b11ee)) (q (w 0xc7c19180ab1692 0x264426880110652 0xc7c16285a3057e 0x160438188af0022) (w 0x1bd41118bdc803f 0x13e44ee89bf0b12 0x1c0c457801f0d76 0x4416182c50b02)))))) (q (q (q (q (q (w 0x2ef200fc0910e22 0x4ee18c84d50b96 0x4ec37e8a091799 0x1c6c3678ab703e2) (w 0x88c2b1858913ba 0x1aec27c856b04c2 0xb1400f873b0362 0xca416182c1057e)) (q (w 0x1c44008831f0646 0x315a00fc5a30122 0xf9c363841507d6 0x4418f83230652) (w 0x6d43634091803e 0x7c04888350016 0x2ac5a482c3057e 0x4418f83230652))) (q (q (w 0xecc1f3873a803f 0x2d2400f86e90762 0xc7c19183290156 0x150c1dc401f8022) (w 0x4ee3f089908123 0xcfc0ad802d0629 0x6d64c884a7039e 0x706278851d16ed)) (q (w 0x76606d80dd0df5 0x2e020efc0a50be5 0x19d4101c48d064e 0x81e38089590e1a) (w 0x20bc0bf81bd1919 0x81c392882504e6 0x228c24680030012 0x32141ff85810e06)))) (q (q (q (w 0x2c2c05280970d22 0x16043808703091a 0x50c31780648013 0x7a001c0050006) (w 0xd144b9417f8026 0x16b446e8972840f 0x9ce4578cf48417 0xad636486bf0c0e)) (q (w 0x17a2139c92d04e5 0x2754449411b8236 0xc261f38892858b 0x1b5a18cc419090d) (w 0x181c38e82330a8a 0x13e45e686d50da2 0x22544cf8878863f 0xca60708ae8864f))) (q (q (w 0x213a19fc44917fd 0x6fc3924345879e 0x11c27c889486b7 0xb141a2885f109e) (w 0x195c04b85fa8763 0x17c158827103c2 0x223401e81890306 0x8342a581351076)) (q (w 0x22b4386864d0cea 0xd1442f857f0e02 0xf6162835b058a 0x34415088311179) (w 0x195c32785fb0cca 0xd6c15982ad03ba 0x87413980b50676 0x1ff40a88815043e))))) (q (q (q (q (w 0x22341d88879007a 0x19d438181351076 0x15fc38088ad0e1a 0x217c4278047112a) (w 0x15142d482c5068a 0x22542bf8703115e 0xd1442f884f008e 0x1c94162403d858a)) (q (w 0x544193405f841a 0x22bc451805f0ffa 0x23ec40a857f0e06 0x213c0238135007a) (w 0xf6162834510be 0x213c01e83e90ed5 0x17e24785c6807b 0x130a04bc2df19d1))) (q (q (w 0x60e2478c5506c2 0x2df20c4c0cf0851 0x195a0f0c415113a 0x1ce210fc1fd16b2) (w 0xbb4009427180ea 0xe0465f42a1967e 0x7e404242c5870a 0xd86211820a864f)) (q (w 0xf9c40983db075d 0x2d6c2c88a428703 0xe1634286870cba 0x6b648b8b090359) (w 0xec607180e10e21 0x26aa1d9c29b12cd 0x2f321ffc3cb0aba 0x10a627e8a8f037a)))) (q (q (q (w 0xf1e4f18379078d 0x23041c2c3850dc9 0x8b405044c392b2 0x2a941d284a08143) (w 0x202431884f90286 0x168c59388590ca6 0x80410488a3101a 0x50e010820d0fca)) (q (w 0x43a116c36b064d 0x245407783278526 0x1214224845912be 0xfd41cd8437122e) (w 0xe0c1c38cbf100e 0x204c046836f06fe 0xec4ed80790286 0x20343ff87bf019a))) (q (q (w 0x23dc31686750e06 0x80410481fb0e16 0x1f94108873900ea 0x160c38680a7041a) (w 0x50e01088030ea6 0x245c24284590635 0xe1c65f880707ea 0x2341b7837f0706)) (q (w 0x276c06680790bfa 0x84116814301d6 0x23dc40687ff001a 0x1ce403a81fb0e16) (w 0x29c10687e50422 0x1e542c1870d0c4a 0x2dfa0a1c8030ea6 0x54c05d422d880e)))))))) (q (q (q (q (q (q (w 0x10c44ed880286d7 0x201c1be8cbf085a 0xcf61ee833d045a 0x10b41628ad90e71) (w 0x2c401822d100e 0x1f44116c33d100a 0x26643ca42c5900e 0x70c3a1433d8716)) (q (w 0xf9c19e880286fb 0x25cc3f2433d880e 0x204419e82c4870f 0x8b448542c5845a) (w 0x25ea162c2c50ea6 0x201219eca8711f2 0x8b440882c507b6 0x256446084f2845b))) (q (q (w 0x116c11d42c58a2e 0x8ee38088c10f2a 0xa3e2a3848b051d 0x20e2216c0290cf9) (w 0xe9a218c5150c86 0x8ec2c144a1885a 0x204434e83d5100e 0x7a11dc5a30702)) (q (w 0x9342b144ed97e2 0x13c665f839b0bae 0x13442648527134a 0x15bc1798643091e) (w 0x168c1c088110d3a 0x15bc27844f38b2e 0xe04408869d0b2e 0x9341e544f18b46)))) (q (q (q (w 0xcc161424d8ac2 0x6440b7808d0956 0x2474136818f0316 0x5e2019cc1d0ba2) (w 0xdb40d5880f0106 0xffa041c5970d6a 0x306449f84070a16 0x20c0f98033030e)) (q (w 0x9342b1839d077e 0x13c41bf85970ade 0x12e425e854705c6 0x1c0c47887b502c2) (w 0xf3c401870112b2 0xf742c18ad90e72 0x269434b84f31016 0x168c1c088110d3a))) (q (q (w 0x2ff2019c23b102a 0x177c18a84a70286 0x7c02c824b05b2 0x38407180eb0ac6) (w 0x1d4c1e780c7077e 0x1c24350870d0c4a 0x165c2b783dd0b06 0x204434e89a50d2e)) (q (w 0x24fa041c5a30702 0x25745fa826d101e 0x1ed404183cb0ac2 0x269434b856f07ba) (w 0x168c1c088110d3a 0x20e019823b102a 0x8344e0802f0fc9 0x101429d809d03f6))))) (q (q (q (q (w 0x129c2b1828f09ee 0xef415084b717d2 0xb8c17682f505fe 0x269434b80330106) (w 0x23c41e788030f6a 0x1a8438089590e06 0x1a742b785830e12 0x2054279880b0b2e)) (q (w 0x168c1c088110476 0x6b455f8794805f 0xeb440687ff0916 0xf5440383cf1006) (w 0x1c2c47b870112b2 0x13cc405869d0b06 0xe04408823b102a 0x137c1c340338b46))) (q (q (w 0x1c3433a8033005e 0x168c1c088110b06 0x1a5c60485de805f 0x2b644ed87390696) (w 0x10c440a856f0b2e 0xf74401802f0a2a 0xe04408869d079e 0x1a3c501402f8b46)) (q (w 0x19d409287948067 0xe04408857b0e1a 0x3dc62040838b46 0x6640a1852713e2) (w 0x5c43de8495126e 0x20c40a80e101c6 0x204434e82f30962 0x13640fd85a30702)))) (q (q (q (w 0x1ce410687e500ea 0x1c94408409d8422 0x27407bc5a30702 0xe04408869d01be) (w 0x37c34e409d8b46 0x50e2d183811022 0x127c33d84fb0599 0xc053860d179a)) (q (w 0x10e42a787bf00ca 0x31c3ff848d1616 0x228c38686251012 0x15f438089590e06) (w 0xe04408809d1016 0xbc0a187530b46 0xacc10682110412 0x20442be870d0cea))) (q (q (w 0x1a72001c5a30702 0x168c1c08811079e 0x14cc4868198813b 0x123425d88c902c2) (w 0xc1417182f31016 0xbc40486970796 0x1a7404188150ade 0xc2d183811022)) (q (w 0x8343f2807503f6 0x23f20a1c2110e72 0x23c142807d020e 0xd9429589db011a) (w 0x15841cd8cbf06fe 0x1ed434b81430bbe 0x27440185970ade 0x256438188a30006)))))) (q (q (q (w 0x1f9403a81fb0e02 0x1a741088739041a 0x20542d183811022 0x30c04241078106) (w 0x1fc0468c1d03f2 0x50e1c1831d00ea 0x2342ef805104b1 0x1d44ed807f0286)) (q (w 0x1fe1c1831d0522 0x1e541b884091679 0x1ffc22484850902 0x202a0a1c917101a) (w 0xb8c17985151192 0x1fc0a183cb0bbe 0xa442398807020e 0x83439c87e5104a))) (q (w 0x7ec10482010422 0x1c2c4ac88f701ee 0x202407385830e02 0x204434e856f005e) (w 0x200c2cb85a30702 0x20c40a8003013a 0x7 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139100300935193),(4,2454426608218827105615690177101843),(5,8120885333),(8,163),(9,119860593524869),(10,9408668234492650209430),(11,1711436586065551445),(12,119860593524871),(14,119860593524883),(15,9798992004),(18,16979255381),(24,1139537711398584407),(25,96718751519596099962241090),(26,71335183677961894102401192),(30,139649050722388),(33,69825498357791),(35,139102516093015),(40,13825794191),(41,76473081297118850762317849),(43,9076694405056497369223),(47,1121523316177797284),(49,63477573991950504935607605853692813374),(52,224857241894961),(54,8560068465856640852101),(72,1540298698364862486),(74,11275468849),(75,69218862224589580804358277),(80,945858736420995219),(84,6788973842805157511255),(85,118207298977924),(86,1787975785739886598),(93,1031448573777354916),(96,307042076661112990063823175724),(97,127007754363015),(98,25389877416327517323706372),(101,15089828501747556081668),(105,92915846799445),(107,3800452665380647936007),(108,8412530502476195242009),(116,1819630179841818665),(129,8523224517304854429828),(133,36572441193714143499173892),(134,991299),(138,9408978992213592973474),(140,77078356093389130196861085),(141,636377955247201097121539629218),(142,139654620708927),(145,1071984270167023791),(146,21475876895),(147,115465033918161135642271766),(148,14094753694022032531518),(149,572023678968258585),(150,1148557008368713909),(152,1711436586065559629),(153,1040455773166313638),(155,1040432680939077695),(157,9298203974172413665476),(158,10920927381589449711621),(159,9445881505704490549398),(162,10773348923201055662084),(163,10773348927599370608644),(173,810742502202318980),(174,1026915284316102788),(175,1026919682631049348),(177,77380587539282836839481501),(179,1324083581899038726),(180,732949363068038787095003955209),(182,631419546256495266526410383522),(185,1824004582758621190),(190,4686036001307275018281),(191,981897982155833478),(192,76775866388575340004491462),(193,75264413966151874383954022),(194,125906699329705),(196,3579082729299831414809),(198,16710893598),(201,846776247694729353),(208,762601289780520574314646487046),(209,138555176222816),(210,876630),(211,756690509506453544),(212,631419546256445733528854118550),(214,487342837693925946801428306419216640811074),(216,9298280535366078922948),(218,5111741693517791356361587926827173),(219,881501563282706316697627066372),(220,102266259734690),(224,14094969866804347396144),(230,71335183677961894102368397),(234,15906668685),(236,963854443031330902),(237,202315508604967),(239,14499438108649849929732),(240,114860497212376374477234253),(242,4686022490508124471376),(244,572025880340955167),(246,139654017433777),(247,1107986675551035542),(248,1144052860663316666),(254,175930383654953),(255,14610298719827592052777),(257,1612464595372122159),(259,68726255484969),(261,68726725247017),(263,3984933591627522580497),(269,25703735327),(271,53171695959888906963146080612499423273),(272,1144041314314608809),(278,121510062096436),(282,197370861035621),(294,9076798001593164652711),(296,104465954029718),(308,123153826127968),(312,810740850853576720),(313,1878069770264682532),(316,116010826244260),(317,1108009767241474203),(318,21475729489),(320,851279847053607069),(322,1139514621251829917),(323,9408956496205688545400),(340,14611262516536061296671),(346,1589839394112970788),(348,1540300898059345987),(351,887298196832829572),(352,896305396087570564),(354,1860056472005165118),(359,1459221259950268420),(360,120960574963917),(368,1026937276964839556),(372,1468220762757849094),(373,1468229558850871302),(375,1040445326530781329),(376,8560226112736332939399),(384,1062975419496824969),(388,139652271947896),(391,123160269340877),(396,1585335794821365837),(397,15053020595190753755202),(399,563006585048571940),(401,932334193106534532),(403,10551803339584053624846),(404,1144032512986611838),(405,17614319690372888063741565640026431525),(406,65894242622850078675615876),(407,4686036000207494955093),(414,6510313489),(415,122610378547297),(418,139652406165588),(420,16913375373),(421,1139536613564719249),(429,8121065517),(430,67405252188283597323616392),(432,563009332753801245),(435,77380661434359820748185790),(437,1031448573777354885),(442,108211478892374324280942662),(445,954816453692547156),(446,631419546256306110394057138338),(448,136901278269492),(450,4259929638372505564529364692962680494338179138),(454,32039670540121858879045636),(455,1657393389731881008),(458,32946955232168386186657838),(464,981902380739747986),(471,1139528367697461300),(472,968372886065676340),(473,572025879065395231),(481,8523224517305122979973),(483,3579091711206292111377),(498,9408884439714182652111),(505,1148554809681158351),(512,9187550532977523703905),(513,117661972979867),(520,8120541225),(527,2535563671855448907461402672087084),(528,136353669963860),(532,13578406989543475290157),(533,2515281262251981731506388558430236),(534,3911160153072420356165),(535,13135072689503989293092),(540,153933305790469),(541,495455339148984400),(542,1540282755714834454),(559,69826169782320),(561,12618036868861837647879),(565,2150173131189928875084353894891550),(566,981897982156013608),(567,119697677108564914904727598),(569,1148557008301646014),(572,1540300897656692758),(577,1148545463832322223),(580,262470492037476332793191866409),(584,15436906723),(587,981901280825409620),(588,9335169523762027266236),(592,6896281738756436541406337187823692),(594,1153060607123431581),(601,1540282755445891091),(607,140754200363189),(608,32040297639329678275895302),(609,562167573879150958004445300478435702440002),(613,1071984270166909094),(614,1022608294704956338390071697430),(626,1819524075560099884),(629,1010196854899879905402200621122),(630,1040457419346559110),(631,33551491928950896100589612),(634,8412287321291396669465),(640,37782953658532082238308398),(641,14021128846212858519629),(643,307042076882518952194490089516),(647,1720550988039798831),(648,130307430383788),(649,138554371571884),(656,14093884496543895789647),(657,7748194942240954539450896461873196),(658,311994441502579288907440308268),(663,139654017433774),(676,1612345298024210439),(678,9335097462319832539309),(679,108209191496116882018344967),(680,1112516666678870180),(682,7047484998006234005660),(706,169328750534692),(717,619039843447665090482360778939),(720,1116958684795887703),(722,14021128846213328445508),(728,124830151204883445431672919),(730,563016481123377220),(734,1657385142790660173),(736,122115602805093649527840874),(742,14021128846213328445476),(745,8377269068686499480202566817071126),(746,1121523312151003272),(747,1148538315932745878),(748,2150158270771006118244577152737324),(749,1153061708313116862),(750,139654017376430),(754,1333121018059104264),(759,13909417048110218911785),(760,202318663221295),(761,1769950938648330244),(762,1787965337157812228),(763,2809904),(764,1751958533056086060),(765,1823994134176776196),(766,1842008532686258180),(767,945855437886111891),(769,1139533859148005463),(770,2891897),(771,3547445),(772,3579091736498750930966),(775,3481873),(776,631419546256333135840313393314),(778,77380587498728999716487330),(779,76775866388575340004229286),(780,1932095923027591238),(781,136904701190294),(783,3449113),(784,1771072099553237975048),(785,3514649),(786,3547417),(787,3318043),(788,136901278040116),(789,3383583),(790,3547423),(792,3252517),(793,115465624213971494951698470),(795,3350821),(797,3252519),(798,1008892088639291477),(800,1108013067185733795),(801,130857387729111),(802,125906229338245),(803,3449129),(804,120960574963845),(805,614054530470086719375187058696),(806,3547433),(807,1769972931565568044),(808,9298203974172413362340),(809,1783483730447679532),(810,1720444883556876319),(811,1819512527466643500),(812,1842030525603495980),(813,14352044320389790793794),(815,1261055727171215367),(817,210015244632123),(819,38085074311363110877102110),(826,3547457),(827,4686036011753105244222),(828,25301082143),(830,32040223973969267557703684),(831,3318085),(833,6641399890766444814388),(835,3252551),(836,1148557009912299708),(837,3318087),(839,14942340130748496445506),(840,1878068121400131634),(841,14610298737421724516418),(842,3318109),(845,262472305868950137102397882384),(846,1139528365549494324),(847,127005741097110),(848,3481969),(849,3449173),(851,1540281106178498585),(853,3449175),(855,3514711),(857,2211045119104011747347490360803356),(858,9408965508355497230498),(859,756685010740740136),(864,1107989974287294614),(866,53332622934064),(867,954843394345042004),(869,262470492332633250670230126598),(870,1878069770868924493),(871,3449189),(875,208915598884965),(877,3449191),(878,3481959),(881,544961945942654984),(882,108210888628097960200814670),(883,1585336894333083677),(885,77077581330112742876848290),(887,16710795288),(889,77380439942792452984569952),(892,1860053722890649650),(893,963850593599782998),(898,3121529),(899,563005484933038128),(904,810728206269186100),(907,3763487110841554223108),(913,3137895),(914,991280),(920,15237839337041427152983),(922,860289795288826018),(928,1040435979876712617),(929,77077581330115491655917730),(930,1711436585126076507),(932,9298226492169678004396),(938,548888),(939,68726255165481),(946,1697925787183595597),(951,124834577955048839111696463),(952,92367500075048),(954,12987264485961411256360),(956,1116976830361927800),(967,4685936921015491215398),(979,8296352310013454361379438493581316),(985,140754200363177),(988,1044962122311188646),(990,1044962122311188649),(991,19948751844240868136501252),(993,12581490159535329566772),(995,14093884498193163231319),(997,14093884498193632993367),(999,140754200363192),(1001,125908847075538),(1003,140754200354985),(1004,127008962699433),(1006,1616862093402497118),(1019,1612356293946564646),(1036,8523422683936004055175),(1038,1148555906038276252),(1040,9408668237791386419350),(1042,991294),(1044,8523816991),(1045,1612358493842235462),(1046,756652568838610967),(1050,1116972980930379896),(1060,193520556679197),(1068,138553834414213),(1075,8120680489),(1086,1860056472005361702),(1091,1012719579562548998697247719428),(1093,1148545463832068271),(1095,25502392427),(1099,12618036870511105556559),(1100,1720444885033271343),(1101,1540282755446382614),(1102,14021056788617746849869),(1103,1612345298226176079),(1104,8523332619641111781512),(1105,3416421),(1106,756658070088245288),(1107,3468379737509561810952),(1108,3579060201952221798408),(1109,12618009843414641926169),(1110,3383639),(1111,3416445),(1112,3121505),(1113,4612235516962065334364),(1114,4612235513113774637133),(1115,1071984270166614182),(1119,262472608100405034158728986628),(1120,3383679),(1121,3137917),(1122,4612235518062315143248),(1123,1148557009912430812),(1126,98964100251700),(1127,8053751832),(1128,136349710483552),(1129,10268639328),(1130,136903425523796),(1131,98966314844212),(1132,3137913),(1136,68914343085157418468565074),(1137,3579091739247999860758),(1138,4686036005155297280092),(1140,32040297760945562395926534),(1141,123155570753620),(1143,136900472733736),(1144,3416405),(1145,136901949825159),(1146,9076843046387410722982),(1147,3514721),(1149,66524010659876),(1150,619027450555899340452879679642),(1151,76170886956403917052772485),(1152,1148557009912430780),(1153,1012738318503066872746860396548),(1154,3137857),(1156,572013783833624593),(1159,963840147366527024),(1161,3023207),(1162,262470492037476332793191841836),(1163,193520556744781),(1164,103366442524819),(1166,1148522370933604502),(1167,136353737015392),(1168,1040455771085996201),(1169,1010196854899861886605644628034),(1170,495449291633590320),(1171,21476401200),(1172,202317388062737),(1173,101715093651496),(1175,139102448705566),(1176,10268639318),(1177,17181909161),(1178,6789217066326187851933),(1179,1071984270166769830),(1180,1071984270166769833),(1181,139100570427549),(1183,140200551743650),(1184,9371909852130196578344),(1185,25703202864),(1186,1148557009912398008),(1187,9297843613625530097688),(1188,21475205161),(1189,2150175607069896720337864199553028),(1190,1657385143259996197),(1191,3449209),(1192,12148088965),(1194,8120680496),(1195,563016480385048643),(1196,3383655),(1197,1720444883154198590),(1199,9335052421375286984858),(1200,140200081907862),(1201,563009333559525456),(1202,756688860172288040),(1203,572025879065509936),(1204,968375086901149846),(1206,8523427187534893187208),(1207,69827377963100),(1209,2621481),(1210,2621617),(1211,1720444885033213983),(1212,136901613223960),(1213,2621457),(1214,2629929),(1215,1044961022799683748),(1218,69827108929583),(1219,175930383663135),(1220,209463475421276),(1221,262474421489161483201370275844),(1222,136353737015382),(1223,1031425481885720733),(1224,9298203974172413624516),(1225,1139514621721690274),(1226,1823994134915129350),(1227,1040435979876712614),(1228,3579082729299630088217),(1229,76170886956420413016080517),(1230,563017030140936221),(1232,12349513892),(1233,981899629007347752),(1234,1139538264443338957),(1235,4686022487209388245054),(1236,1126026915603955899),(1238,563017030140936284),(1239,140754200354997),(1240,3579091739247999762454),(1242,563017030140936277),(1243,196821105041475),(1244,136899666870296),(1245,127008962683044),(1246,3579091739247999860806),(1249,53332622934078),(1250,1126035161941188755),(1251,136903559659604),(1253,1148555905367113890),(1254,68727664902206),(1255,68727664902192),(1256,136900472635432),(1257,208915598884909),(1259,810732055700734004),(1260,193520556818449),(1262,1711436586065633372),(1263,1603350193733673028),(1264,1585320401255981085),(1266,83568588398622),(1268,463924093772226582),(1269,16711590052),(1270,810740297608003609),(1271,1711436585126035539),(1272,108312969494662),(1273,8389361709),(1274,9408947493954839863391),(1275,123323420585954960468361245),(1276,1333121018595975206),(1277,756674562896945192),(1278,101167217918125),(1279,515045322516465967765447049350),(1280,136901815607460),(1281,222122824687722),(1283,202317387915312),(1285,3375145),(1286,6789217068525882196125),(1288,1720444883556851799),(1289,1612358492500041798),(1290,1135006070466060313),(1291,1585320401457291293),(1292,9150395778317691551769),(1293,1720444883556818975),(1294,1148557009911980194),(1297,9445881522749001547966),(1298,117656267702335),(1299,8560320698775009263749),(1300,544983389372465174),(1301,3506217),(1304,3506224),(1305,53332488618032),(1306,9298019301845659697308),(1307,1612349146651058246),(1309,8560329707623531487365),(1311,1842008535035224070),(1312,136904230830164),(1313,1720444884832018526),(1314,17047216301),(1315,1121523316177813639),(1316,117657945956485),(1317,1148544913941799047),(1318,4612172463818771496996),(1319,12617973941),(1320,1117010915222388856),(1321,954810955395702807),(1322,1747442840008957956),(1323,5704802357),(1324,136345281011742),(1327,1040435979876712623),(1328,9224493560170953719986),(1329,544987237797478422),(1330,1116958684124225559),(1331,572025880273731646),(1333,1035944471051493460),(1334,15100747896),(1336,1040432680938946695),(1337,1144049557631836310),(1338,1711436586065502237),(1339,1031425481885761669),(1340,1108016912322150575),(1341,77380661434328480975593634),(1342,572017632124321840),(1345,1612349146651205670),(1346,1040435979876737174),(1347,193520556802065),(1350,4612163455519736479785),(1351,1657394489109307440),(1352,22541666271240),(1353,1107986675349635135),(1354,9408668239440653861014),(1356,1031444175731146949),(1357,208915733127260),(1359,631424986680919950936589779111),(1360,572025877991653407),(1361,69827108929567),(1364,963856087936311321),(1366,7821991510931818577945),(1367,954832948111769641),(1369,202326180470832),(1370,1333157309995941929),(1372,15053020599039849799746),(1373,8276168942867349097396086977994818),(1375,1585320401255964703),(1377,3088425),(1378,991273),(1379,136353669611561),(1382,92367500550184),(1383,1585336894333083733),(1384,136353871233108),(1385,130307430523052),(1386,175933135773736),(1388,991249),(1389,193520556802125),(1392,136347965653055),(1393,119996218156275477900419097),(1397,1585335794821406800),(1398,208915733127269),(1400,1878069770869022805),(1401,208915598762076),(1402,208915598639163),(1403,1720444884831576111),(1404,8744801638765108428936),(1405,12617949348),(1407,195720251220004),(1408,1612345296145506342),(1409,1612345298225864751),(1410,563016480653590596),(1411,544994935452770340),(1412,13209454080476299665487),(1413,66522131382280),(1414,940932357460450251106844975108),(1415,1603340847884836932),(1416,20605184100368234123130393486581350404),(1419,129757741392005),(1420,1116976278525354037),(1421,1441287133038264470),(1422,631425591586668718407550746814),(1424,14094897809210108289103),(1425,1711436586065633325),(1426,21475876923),(1427,21475319839),(1428,1116968032187777040),(1430,1711543788650594349),(1431,9150242661430939549736),(1434,1603372184301772868),(1435,175925082054687),(1437,1720444884026376251),(1441,123314344747336099095494722),(1442,1819512527466668073),(1445,69827176415294),(1447,1589840494832894014),(1448,1139540462862303419),(1450,572025878663118940),(1451,572025878663102495),(1452,122408425186410819356295234),(1454,1657393389127729200),(1455,1585335794821480533),(1457,1585335794821480477),(1461,13134568224772871299149),(1463,3121200),(1464,7895778477331723239472),(1465,572013784034779167),(1466,131407076245695),(1467,1720444885033402462),(1468,1026922432013565992),(1469,66526963810396),(1470,66526963794000),(1471,114907086069852),(1473,4686036004055785652309),(1478,8560118005452541853745),(1480,10920936384940078211079),(1481,1585320400517718047),(1483,58654720855398045476014700823958511639),(1485,9408961004756541432034),(1486,3088737),(1487,9445881522748464136354),(1490,1711563579859968068),(1492,131404995559591),(1493,60479649857553),(1494,3579082729299630088214),(1496,1720444883556900895),(1497,495449291499372592),(1498,4612122919274464075798),(1500,8412544059460740776068),(1501,120960977641668),(1503,1585320400987488287),(1505,1121526065091354820),(1507,1044961022799421573),(1508,1148557009912316094),(1509,1540278906014343187),(1510,1603340847884836900),(1511,563003285842878486),(1513,9224480049372071608498),(1514,1531292599292960835),(1516,108209708004949294739423238),(1517,1148545463832297679),(1519,70126147096801536703266948),(1520,9335178530960543547549),(1521,1062977070777933988),(1522,130307430326444),(1523,71637304344289428509073540),(1524,77380661420849021262217422),(1525,202317387923497),(1527,1148557008368713906),(1528,127008962322565),(1529,138554371571901),(1531,4685968444013859700798),(1532,1585320401323089951),(1537,13208332681418425573383),(1538,16710352920),(1540,1564793),(1542,15369412777),(1544,127008962560169),(1549,8449626711987856973988),(1552,1324083581899038729),(1561,139652338819167),(1564,1720444884026613847),(1567,2576128491667288936085707345477676),(1568,124809335447748),(1569,1261055726500126728),(1570,193520556818509),(1571,20605184100368234344513846969725632540),(1572,262463237744553761983627837444),(1576,32038674249289998237229062),(1577,1148557009912447198),(1582,8560118009301034123397),(1583,1107985025880760470),(1584,1697926886695206991),(1586,119687567288493311217205314),(1587,9187334327205899813014),(1594,1720444885033345086),(1595,1148517421923115158),(1600,1842018981268103174),(1601,9076843046387410583687),(1603,123323420671528301392281666),(1604,97318457409577),(1605,208915598770235),(1607,1711436585126027349),(1608,202317387915335),(1611,2150175605558518084890695901233196),(1614,1720444885033345118),(1615,208915733127276),(1616,21475344429),(1618,1720444882952634415),(1619,1148522370530853014),(1620,119688268305299409180672066),(1621,1783483730783207455),(1625,9445872513899338105005),(1627,77380661434359819607441570),(1632,1008905282778824789),(1635,12148048025),(1641,12349513891),(1644,68727597736028),(1647,233653603762224),(1657,169333045501988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753176 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0440883dd0d39 0xe00187530b46 0x6b2017c3d5100d 0xe341d3407f959e) (w 0x38412b4083816e 0x128204ec5770456 0xeaa07bc38b0896 0x622083c2d50732)) (q (w 0x244c29c4143882a 0x61e2c7891482f3 0x2fa20c4c0031025 0xf142ef418b8b3a) (w 0x22bc2d2418f8782 0x7dc29741919146 0x2c0c2a78c48835b 0x1c8c50941f9891a))) (q (q (w 0x2d40ef423b8caa 0x92e1a7837483bf 0x1b1a12cc4530edd 0x1cd2147c0dd01b6) (w 0x17d2150c275038a 0x17e2064c0c9019a 0x205a066c2970526 0x320a161c837008e)) (q (w 0x131a166c57505ee 0x8f4123893f035a 0x6b611185750b36 0x88c11e82490bfd) (w 0x48c0fb825a8493 0x6b2091c57502ea 0x1ee412d836304ea 0x6c111848f0aea)))) (q (q (q (w 0xe741cc8559035e 0x91c11e41ad8136 0x19420fbc22304ea 0x166c54282830472) (w 0xe642ac81af091e 0x131a11cc09b073a 0x15d411c81f7035a 0x272c30b41ad891e)) (q (w 0x123c11181ad0ac6 0x6bc0d9801b0aea 0x158c13d82770492 0x88c2478575035a) (w 0x12a40e98240835b 0x5d40dc81f782aa 0x6b400d8223091e 0x26942cc801c8473))) (q (q (w 0x9264bb879e848f 0xc8413ac2ff1321 0x26c2b1824703e2 0x7dc0dc84830246) (w 0x8e43dc84c706c6 0x123c2ba801b035a 0x48c297401b8446 0x1ee4263805505f6)) (q (w 0x123c111857502ee 0x1b1c01286fa835b 0x123c5e3801b035a 0x213c0058892835b) (w 0x91e5e382c08473 0x131c262812f02ee 0x4be00d848f0aea 0x24fc201899311f9))))) (q (q (q (q (w 0x6b45f785970a52 0x4bc111848f0a9a 0x12a416689f0835b 0xe8419085131322) (w 0x123c2ba89cb0ac6 0x9ee0d6801b0446 0xbb6111848f03ed 0x123c0bb85dd0f71)) (q (w 0xc8c0c0412f825e 0x123c2ba812f0582 0x4be176827b0036 0x12ac25482dd0a25) (w 0x6b4247812f02b2 0x154123412f85da 0x4bc0ba81230f72 0x4400d8223091e))) (q (q (w 0x12ac51382be825f 0x5dc1608159035b 0x6c24784c7098a 0x91e2ba812f0022) (w 0x6b60d68159003d 0x96c2ee81f7127d 0x5dc3dc80550246 0x6c111848f035a)) (q (w 0x91c2ba812f0022 0x15d417e8c828247 0x12a41418512825f 0xafc4f882dd0482) (w 0x5640554177891e 0xbb40dc81770956 0x15d4264864102ea 0x48c097801b0446)))) (q (q (q (w 0x6e09182f3091e 0x48e0ac82dd0959 0x4be0f883250a5d 0x17120bbc1551835) (w 0x119c53e41f79286 0x37453842478536 0x27f44108a7284f7 0x943ad42838446)) (q (w 0x943f642bf8eb2 0x134400d42c18fd6 0xb7654c84a68037 0x2012176c5831121) (w 0xbd640188110016 0xbee425802510b5 0x17a090c08d0241 0x123c54c82dd17ce))) (q (q (w 0x6cc0f842dd899e 0x88c13642fd8bba 0x4a2182c25b04a2 0x1c04460870d0cea) (w 0x1c0c457858b0b52 0x77419a89148253 0x2bd415982ad0b5a 0x2c144094365965a)) (q (w 0x11c556436d9012 0x2bc32f85f486eb 0x155c2cf816c870f 0x60e267818282db) (w 0x7621c6c4d31475 0x12c40c141d981be 0xef627385068307 0x311a141ccd30505)))))) (q (q (q (q (q (w 0x2bcc23743bf8666 0xd9657983648783 0x13b21e2ca150ed1 0x2bcc21643cb8456) (w 0x23644bb43ff874e 0x4449f44038afe 0x16341fb85aa880b 0x10b6012884287ef)) (q (w 0x86c4bb443190a6 0x119e0de849c8437 0x12aa237c58b13b9 0x23d224ac4d105b2) (w 0x12862b9848f09a2 0x2112256cae30d25 0x21fa25ec025008e 0x9442284bd07c6))) (q (q (w 0x4c21f1c3d510aa 0x31042554131866e 0x85a16fc15305be 0x1faa10bc1af0366) (w 0x34a19bc7fb008e 0x98414140d39112 0xe82255c56b078a 0x2f7c0d8800f0642)) (q (w 0x10ba0d8c4db0aba 0x1b2412c442f880e 0x2242262c61d0c4a 0x13c61f584ed8016) (w 0x2ee2279c3310cf9 0x31c14145079492 0x141c255451d8ad6 0xfc41d6822304c2)))) (q (q (q (w 0x12ae27683810036 0x1ac4349862515c5 0x226c4f484090826 0x1eac22a80cf1332) (w 0xfc43b484ab1102 0x13b41c588371112 0x12ae3fd84f110d6 0x8bc1e283f109d9)) (q (w 0x129a069c0d30956 0x27da1e2c2d315f2 0x3142fa85fd18ca 0x34c1ee885c8957) (w 0x25a2276c3e9109a 0x4d452644f18446 0x63a283c4f9047e 0x87c12688151752))) (q (q (w 0x78457a8b2d0892 0x20340bd841516be 0x6242ad85770ffe 0x1c3433a857704aa) (w 0x23dc38188af11e2 0x39c13685830e16 0x20420c7c81102f6 0xa440c7421f90ce)) (q (w 0xf3c401418f843e 0xcc44b1418f831e 0xe2c3e183a70672 0x200c40283af01a6) (w 0x1a841c782ce849b 0xac424081e70d86 0x1a0432b8b4518ca 0x197c64081730bea))))) (q (q (q (q (w 0x203433a8625165a 0x29c1d3824d0ffe 0x34c57a838b016e 0xb3e40283af1006) (w 0x24540f3838f01ed 0x188c3398b2d0562 0x1a3c2fa8b450cbe 0x2d7c228844b18ca)) (q (w 0x2bd416786c90dee 0x29c12687ff101a 0x20141d780d3016e 0x252c5af40f79006) (w 0x1c7c31288f70cbe 0x29c05b80f70e42 0xebc06987ff101a 0x3de1268803100a))) (q (q (w 0x11442258c810635 0x189435f865f16be 0x93407b86a511e2 0x203440183af01a6) (w 0xc6207bc8050ffe 0x1144225831b1572 0x141464f424d990e 0x2ad426342cf915e)) (q (w 0xc66268848f1376 0x12721d7c65b14a9 0x15042c681e70656 0x19d464586d70556) (w 0x8341c783530e1a 0x1c243508beb0a06 0x1c0c45188af09f2 0x1ffc40681890afa)))) (q (q (q (w 0xcae0678a908557 0x200c15583e71021 0xe8c20a80f68a0b 0x6243a983db0c52) (w 0x3de15588110a0a 0xfbc40384150415 0x14140c484f901ee 0xaa207bc2ab1022)) (q (w 0x2b8c65542a995c6 0xfbe64883b48557 0x195c48a867f1619 0x107c04143318662) (w 0x107e0a187948107 0x269a282c4591229 0x162c3ca829b08b6 0xc7419284468a57))) (q (q (w 0x8145b78b228a5b 0x151648281fc8a67 0x19ac33988f704b1 0x14ae20a852a8a9b) (w 0x2aa2a9c41d1465 0x107c3a940ab81c2 0xfac403838107e2 0xf6c4028579119a)) (q (w 0xf0e0a583c28703 0x286220fc8b704b5 0xcc22acc8150702 0x1054235829f053a) (w 0x323c5bb85c50a72 0xb3c46086a108de 0x1c0438482cb115e 0xdb43b28c610e06))))))) (q (q (q (q (q (q (w 0x162c28a84f90af6 0x204c49c88090916 0xbcc3ec84d90266 0x200c3ff880d0006) (w 0x20440b88805079e 0xa7640a85590702 0x2ddc3ca84610959 0x1ffc406858b0eca)) (q (w 0x230438686250fca 0xf3c40185810e02 0x6241a683811022 0xa7428a81750a5e) (w 0x128440a8559100a 0x190c4048559100a 0x3dc2ac88051012 0x1d4a14ec29d0fca))) (q (q (w 0xa7e403829d07b2 0x1e541c084031021 0x20140018813102a 0x14ac401429f853e) (w 0xc409829f102a 0x204c2c58682853f 0xa7c1e988050d3a 0x1d4c40a83811022)) (q (w 0xf0c081429d853a 0xa743da801502e2 0x25b40e48300802b 0x134c3a1814d032e) (w 0x2e32081c1711822 0xa44585895500b2 0x1c443a9822b0e82 0x20643a183c313ae)))) (q (q (q (w 0x54063810309b2 0xa741c088110f6a 0x104048401582e2 0xab465586d70bea) (w 0x20340cc814d1012 0x1640dd84d90ffe 0x22b438188af1616 0x189421c86750e02)) (q (w 0xc409857f0e1a 0xa7e1c08811100a 0x1ce4655805b0be9 0xa7c0fd82150562) (w 0x1c3433a86250872 0x3843ca8b0b0afe 0x5c43ff880d018e 0x540bd892b0ea6))) (q (q (w 0x24c0dd83811022 0xe044128810853f 0xbcc0d442cf8522 0xb3e1678ca68353) (w 0x5c414e822b053e 0xb342af82ce853f 0xb3e14e817109b2 0xb1c1d5822d1141)) (q (w 0xb3c07182f506da 0xb3403580c30916 0x136414e8a4b05ee 0x30e1c088110006) (w 0xddc1a980831005 0xb1c16b805b03ce 0x3ac645853b0a7e 0x22bc35080370562))))) (q (q (q (q (w 0x1c2433a862511e2 0x20342c1870d0e06 0x204400188130ffe 0x145420f405b8702) (w 0x1a84158853b0522 0x1c3438480c70cea 0x202427c858300b6 0x7ec0e381c9162e)) (q (w 0x1cc03681990e72 0xa7c06187110296 0x13640b885750376 0xe0440880031026) (w 0x5ec00a892b0ea6 0x1b61dd880480b7 0x1ad417182f30892 0xa743da85291116))) (q (q (w 0xf24171806c8107 0x5b435a89390892 0x13643758ca7018e 0x1ed402d893f02e2) (w 0x804198406d853a 0x14e424d83710412 0xf5427c88070a76 0x4cc3ec848b1012)) (q (w 0x9bc03685151492 0x22b435080830372 0x1c0438488a3115e 0x1ffc40685830e06) (w 0xe0440880031026 0x5b40bd80151256 0x13643758ca7018e 0x1ed402d893f02e2)))) (q (q (q (w 0x200a00ac021053a 0xe3417188051452 0xe044088c110fb2 0x13643758ca7018e) (w 0x1ed402d893f02e2 0x26c5e94083853a 0x15d452580830e22 0x13643758ca702da)) (q (w 0x1ed402d893f02e2 0x9c40cc4083853a 0x14ec0af81fb0422 0x20c40484f9002a) (w 0x22b4350806d0a2a 0x5c42bf87010e12 0x2044001881309b2 0x31200ac05b0702))) (q (q (w 0x3dc3f2405b8872 0x272c4d4406d802a 0x2acc25340838372 0x83426882d50632) (w 0x1c2432686a105ea 0x1f942ba857f0e1a 0x123c1c08811002a 0xc52036c06d1012)) (q (w 0x2a1c39c806f16fe 0x13441ea880705b2 0x543f280f71012 0x2e741c0881105e6) (w 0xf5440384150b06 0xe0440880031026 0x30e03683cf1006 0x201a07bc5970bd9)))))) (q (q (q (q (q (w 0x4ce224847116be 0xe0423d80030bd9 0xec414e813f005e 0x204a0a5c06d0186) (w 0x1c2c47b80030266 0x1b414e814b0b06 0xc12099c3811022 0xf343a98807031e)) (q (w 0xec4099880307a6 0x15d41c0806d0186 0x87a036c0150fca 0x14145af40c38702) (w 0x4ce55f8b2703c2 0x1b414880c30fc9 0x8040994015802a 0x203420a82b3165a))) (q (q (w 0x23c438686750ffe 0x1c2c47b8703115e 0xbc1c088110afa 0x6241c083a305ea) (w 0x235c3a9402f8f2a 0x2d8c02d406d805e 0x115406782e70966 0xf3c402405b9156)) (q (w 0x189440187ff00b6 0x23dc38088ad0e1a 0xc409857f0e16 0xe1c088111016) (w 0x1e5202dc365090d 0x1b401780150006 0xbc40183e1100e 0x12cc21c898a8007)))) (q (q (q (w 0x5622a88ab019e 0x202017c3250315 0xa41d7406d8682 0x144748bca8053) (w 0x30e20b884c800b 0x6e2099c0470859 0x1e4046414b84ee 0x265c081822082db)) (q (w 0x20ac521410382e2 0x62e40e80028313 0x63e42e80d31099 0x1c5a0e4c58b0ced) (w 0x31141a78041002a 0x11545e788ab090a 0x1c2c47b8701115a 0x1c34312843901d6))) (q (q (w 0x84607180aa83cf 0x87e3ac800b0eb5 0x1f12110c00b109d 0x1dea116c7c10016) (w 0x2452138c77d0016 0x13b43b442779916 0x105420e877a853b 0xb1e622842a853f)) (q (w 0x2142167c4bd10a9 0x4cc42942d78c06 0x17c3a484a88267 0xbd60ad84cf091e) (w 0xc0601a84f70415 0x13fc47888af07fd 0x82c336844b08a2 0xe2c10689730d8a))))) (q (q (q (q (w 0xfc43ac4305882a 0xfcc16e801c8633 0x159c4e2812f0b3a 0xbd40d781ab091e) (w 0xe7c53042dd8036 0x26c63342f58b3a 0x143449f808302b6 0x741698bc300be)) (q (w 0x123c1f9848305ea 0xbd6115801b099e 0x16b2198c5130069 0x74c084829f1312) (w 0x12020e9c4f70692 0x42414f82b5856a 0x12a40e681350396 0x111c619833103a6))) (q (q (w 0x123c04f81b105a6 0x1f5c1f3818f099e 0x6c001847b0bd2 0x60418e8330813f) (w 0x158c0f882fd035e 0x100400d8567013e 0x1f5c11584cf091e 0x60204fc47b0bd2)) (q (w 0x27c192832104ea 0x159c166801f05ea 0xf6c00884cf091e 0x273c2c5884e813f) (w 0xc043a841cb8172 0x73600184150172 0x8340e584830105 0x13dc0e687590fd6)))) (q (q (q (w 0x6c40c78bc302ae 0x2fc41ed82d9092a 0x4404f83f107ce 0x6c00184cf091e) (w 0x55e05c883e813f 0x27c01883db057e 0xf9c1f8801b0006 0x6c610d879a813f)) (q (w 0x8340e5caa10f3d 0x60e0c183eb0fde 0x6ac01a84f7139d 0x834267848f0bba) (w 0x68c436858b0fde 0x21041d48562806b 0xcc40d780b9025e 0x5d4122831d1322))) (q (q (w 0x1bcc01a84c90302 0x60c1f5875d0bd2 0x123c24985670962 0x6c00181a3099e) (w 0x266c16e801e806b 0x123c05c884105b6 0x4be00d8003099e 0x291c09781b500bd)) (q (w 0x4be00d84cf091e 0x20c00783e70741 0x26440e7815b0642 0x6c2478bc300be) (w 0xbfc26784830022 0xd45cd875d025e 0xf6c1f584cf091e 0xfac4284035813e)))))))) (q (q (q (q (q (q (q (w 0x27c1ed803500bf 0xc402f403587e2 0x6c1ed803507e2 0x162c0f44035813e) (w 0x27e46082488107 0x4408182cd0795 0x123c267803504ca 0x7b41be85d4806b)) (q (w 0x131c4908363060e 0x135c00885670f7a 0x1d02081c17104ca 0xbba097c55f148a) (w 0x4bc10c8a4905c2 0x1d042e8852f063a 0x57a097c55f14f2 0x291408dc0110236))) (q (q (w 0x17440978c5d032e 0x159c1f3817114f2 0x186c3d983eb07e2 0x40c2af874107b6) (w 0x46a097c26509ae 0x6740e181eb0e86 0x24e41838a490baa 0x40c2af8741025e)) (q (w 0xfc41f583db0c36 0x99426b80110f66 0x280a081c03502e2 0x141c3411b96b2) (w 0x106c456861f0d26 0x19ac337854d081a 0x1622982b30d8a 0x22ca097c4b3070d)))) (q (q (q (w 0xa0afc58d0896 0x86c3d041818eae 0x1dec012877c8307 0x6be1528a5e8357) (w 0x1d6c3ab80310ed1 0x2e44e841b58ebe 0xc13381030ea2 0xf9c0c741cd84c2)) (q (w 0xc3ab805303a7 0xc05c8267138e 0x17f412641e984c2 0x187c47b865f03db) (w 0x21dc4b9866f0ce6 0x7a4438885300a6 0xc05280b504ce 0x14c41b41e984c2))) (q (q (w 0xc411881b0eae 0x984133803503d2 0xd40e681b5039a 0xf6c130800304ce) (w 0x73606c8002836b 0x1e720f4c0490981 0xc1443b40438086 0x214c1f38843004a)) (q (w 0x8661f8803083e3 0xf9c1178757031e 0x7c601a83db03e2 0xfc410dc0b90eb5) (w 0x7c41ed83e7107e 0x86610c87ec83e3 0x2fe2122c22f13d9 0x10543c985ad1162))))) (q (q (q (q (w 0x1fec27c83e70fd6 0x7c43f887ed0432 0xf6c0818035045e 0x1fac19787fa83e3) (w 0x25043fe83e70582 0x50c3c942198fe2 0x28743fd89d10ea2 0x441f887ed0432)) (q (w 0x3641f8875a8433 0xafc2f489ae81b3 0x24ec00281aa8493 0x8340128817108e) (w 0x12fc2f48025109e 0xfc412484b109aa 0xc10c83e701b2 0x211c40b8a8c800b))) (q (q (w 0x12241c741ab9086 0x112422585df0a2a 0x2bfc1dc889b1922 0x4d40dc80c704de) (w 0x27f41418555103a 0x2f541d382c913d6 0x22b435186cf0d42 0x16b438a871b0e3a)) (q (w 0x88c27c8a4f0502 0xa0a124c4150716 0x92420a838b11c2 0x442b38223035e) (w 0xf9c0d5424981a6 0x8640088a1d0492 0x3640088a1d03a6 0x7c40018219000a)))) (q (q (q (w 0x40c01a81b507b6 0x22bc2e6400587d6 0x1dfa06cc4f91146 0xf9c4208361141a) (w 0x88c3f78011035e 0x21420d5c86109f2 0x1fbc106886d0396 0x9452041ab8356)) (q (w 0x21440d581af90d6 0x1fbc430818107b6 0x6ae1ed88508303 0x29040c0886b004a) (w 0x141f580350206 0x33041e888408303 0x1d5c435803110a2 0x60413382610006))) (q (q (w 0xfac00288610fde 0x125a002c0350206 0x245201ac437088a 0x112c21e4103913a) (w 0x6d627f89628303 0x1e720e5c9d304ed 0x10545ab41d3804a 0x8662f08cb683e3)) (q (w 0x202009c0130659 0x206047808b038e 0x7600e801902fd 0x1fb2009c0190025) (w 0xf6c41f401987b6 0x2d3c240417f87ce 0x10dc222801c838f 0x10cc21f801c8493)))))) (q (q (q (q (q (w 0x9ae135800284df 0x9d664e88c315d9 0x14ec29f833309dd 0x1c541b984c284ef) (w 0x145c27c89dd118a 0xe12164c58b091a 0xb2420c847d02f2 0x162c2468c9d0a42)) (q (w 0x11ba0bcc51709f2 0x79a0bcc1791186 0x12cc0f3c57f019e 0xb262bf8701115a) (w 0x1faa11ec23d0005 0x253424e42d38016 0x2c3f642db89fa 0xcda170c7eb05bb))) (q (q (w 0x115416442ef8016 0xf8416987f88593 0xeb400c42d387d6 0xbf6283800285eb) (w 0x6d2180c51d1759 0x88c00141b586e6 0x89e11380028447 0xc162c6840b1359)) (q (w 0x1b1415a81bd1955 0x2eb406a80ad1386 0xc02056c4150716 0xe2c20a814312f2) (w 0x274206ac9d10006 0x1f9c3fa8455015a 0xbd43f6879301aa 0x2bdc29e40ad8ff6)))) (q (q (q (w 0x11c42340d58a3e 0x6f467942b59112 0x6f61ad82b30b52 0xa0a4c1490005) (w 0x1b04001423f847e 0x98613080028603 0xa120c2410005 0x53c00142438486)) (q (w 0x64e0c98002829f 0xa12ec25d0005 0x8dc001425f84be 0x8961128002846f) (w 0xa0a8c1510005 0x564001415582aa 0x9b6117826c82b3 0xa0adc22f02b5))) (q (q (w 0xa24001428b8516 0xc1e49d80028513 0xa196ca010005 0x27ac00142818502) (w 0xcc625f8002865f 0xa19bc9fd0005 0x264c0014341946a 0xd3e53980028693)) (q (w 0xa1a9ca7b0005 0x7bc001435b952a 0xd864a8800283df 0xa1b1cafb0005) (w 0x23cc0014365941a 0xdde50e800286db 0xa1becb790005 0x17fc0014381931e))))) (q (q (q (q (w 0xe366068002870b 0xa1c7c9a10005 0x317c001439f894a 0xec632280028743) (w 0x33021e1cc770005 0x1a7c00143c9845e 0x6160c280028797 0xa1e8c9350005)) (q (w 0xa1c00143d39232 0xfce5e38002850f 0xa029c22f00a5 0x45400143ff8c2a) (w 0xc61178030822b 0xa096c12d0005 0x48c001422f8506 0x6b60d680028247))) (q (q (w 0xa0bbc1770005 0x6c001428394ee 0x100627880028037 0xa13cc2790005) (w 0x144224003998e 0x145c37244039096 0x23040e04417891a 0x70638486a10e02)) (q (w 0x107e21a84410039 0x176a216c6750235 0x3de2b685df01ee 0x155c2ae8a9f126d) (w 0xbe423b83e50a4e 0xf96023892e85f3 0x21520e9c1d30f35 0x1fe2219c403004a)))) (q (q (q (w 0x10640da443592e6 0x10f629380f6886f 0x4ba21fc25f0601 0x19ac33788ad0c3e) (w 0x1a3c34980e9025f 0x3a620d840d08a6 0x2524272865f1329 0x3a42a684c5055a)) (q (w 0x20cc097897281d3 0x10362a1899c825f 0x34a20dc1bf08cd 0x6c0e640d3804a) (w 0x119e5b8885e888b 0x1b8a235cb211229 0x544257447180ba 0xecc42f448389be))) (q (q (w 0x10c42843b38f3a 0x5e620a81788087 0x1fb2244c151071d 0x12264988489158a) (w 0x4e1cc83970025 0xbc6191806b05e1 0xc54026804b04b5 0x15602a8056809b)) (q (w 0x1e7202bc2f70629 0x132191c5830cf2 0x2fe43d4404d80aa 0x1562d6871f11ee) (w 0x49a24ac5a110b5 0x1ea2093c8ad1182 0x2ca224bc7670656 0x1642038497067a))))))) (q (q (q (q (q (q (w 0xf8442d88691882 0xcf61f482d5079e 0x41c22084431321 0x73c0ad817b165e) (w 0xc4c4bf84a7005a 0x64a0adc2d5067a 0x64e16a848317e6 0xcf62518bf306c5)) (q (w 0xcf425781350c95 0x64e0c987f9041a 0x89c22084431322 0xfa43b382d5020e) (w 0x56c1e7885b00b2 0x157c0c9433d8626 0xb5422084431322 0x216c02c83e90ece))) (q (q (w 0x64e189815b079e 0x13dc597820f0e8d 0x129c1f98067026a 0x64c62081ad12fe) (w 0xf841898869067a 0xfa43b382d50022 0x2c43c4415b82b6 0xfa43b3815b0327)) (q (w 0x83e1c687f8835b 0x23dc0438105150d 0x83433886730c1e 0x12aa043c97b06f2) (w 0x23dc057865f1092 0x25cc33786730c3e 0x1bc03388350126 0xe8c10780870e8e)))) (q (q (q (w 0x1e2402c88851066 0x6b41f4876702b6 0x1b12043c91f131a 0x902049c4070b42) (w 0x902057c34717e6 0x2ec2af80af0b66 0x2be16a81510906 0x416229851711c9)) (q (w 0x21a43fc820d0125 0x24e4c683e1015e 0x1684057c5f7076d 0xf3c42d8389041a) (w 0x299404987d30ff2 0xfa43b383cf10b6 0x56c0a880ba82b7 0x247c04982d51882))) (q (q (w 0xfa405887668127 0x8040c340bb8126 0x168436289ad060a 0x6d4442883313e6) (w 0xf3c42d891f1122 0x2ec3c4841f069a 0x197c51f40bb880e 0x56353801482b7)) (q (w 0x168445985431379 0x22fa0c3c2e31122 0x1154454860900ba 0x56c12641ad819e) (w 0x2940d687a882b7 0x7c01082df0ff2 0xbdc0c3840b020e 0x129c1e284f705c6))))) (q (q (q (q (w 0xb5424784d11322 0x224404388851066 0x2ec1e7885b0126 0x21e1f48767123e) (w 0x22b44ac8a370769 0x61e228851905ca 0x188c47b843903d9 0x6b442c87f8836b)) (q (w 0xe400082e7106a 0x2f3c43f88851066 0x247c44887a9019e 0x216c04383e90ece) (w 0x605d8107079e 0x22a43048023117d 0x266205dc455019e 0x6b620c84ff13de))) (q (q (w 0x6b40f6c0b51315 0x40da871f0176 0x2f3c43f88851066 0x29404387a9019e) (w 0x22441f48767123e 0x604983cf10b6 0x21e35784630369 0x64a05dc65913ed)) (q (w 0x1d9c04980010886 0x30e421541ad87d2 0x1af43578c450e5a 0x145c09383b711c6) (w 0xbc2107c9e908a6 0xb5400884df06d6 0xdbc1a5801d086a 0x247c4ec84850e8e)))) (q (q (q (w 0xfd435e866b0002 0x2efc4f483bf1882 0x1ea4067845517f2 0xe8c0808443020e) (w 0x168c442883305aa 0x4029887f123e 0x24c35e83cf10b6 0x24c0c983e90ece)) (q (w 0x49a000c3e90ece 0x1f4a029c4530a2e 0x1ea422a83b70712 0xf3c42d891f035a) (w 0x216c5328001115a 0x61f48767079e 0x1e4a093c67512f5 0x1fd422884b303ce))) (q (q (w 0x15fc38088ad05de 0x221a0c9c3e10fde 0xc6c41683bb0872 0x12cc2408c450816) (w 0x189417787e70fea 0x23dc38088ad0e1a 0xf843f7857f0e16 0xf843f788a50326)) (q (w 0x1ff433c87928327 0x1ec42bf83371042 0x64c3a8892b0446 0x12042178a62835b) (w 0xec43c987f108aa 0x228c0d680c712ca 0x4d438588f70e06 0x15fc0c987510006)))))) (q (q (q (q (q (w 0x325a0c9c3e10fde 0x31141828b2703ba 0x2efc0de8725055a 0x1f9c3fa879308aa) (w 0x1c34303867505de 0x1c2c47b8703115e 0x64c1f087ef0afe 0x6fc592846a8327)) (q (w 0x143c39284190816 0x19d42c58a9b0b52 0x23dc38088c10e1a 0x1ff20d6c57f0e16) (w 0xf3c3f641e7959a 0xf543f741938326 0xbbe17a87f885bf 0x1fe210cc5650431))) (q (q (w 0x23ba0c9c19307ce 0x19543c942f1815a 0x1cbc33a8ad485ef 0x124628431385ee) (w 0x2c1ee87ec867b 0x8421a5c1930fd6 0x2e4145836302b2 0xdae3a881930fd6)) (q (w 0x2474251826d06c5 0x1ff4202822b17de 0x9b61ce850b0af2 0x1bc05c8159006d) (w 0x1fac16c807980f2 0x9b435b41598326 0x1f9c01c8c8084db 0xa2a1bcc1930fd6)))) (q (q (q (w 0x564136438d8172 0xdac1bc838d0932 0x1cdc20487fb1572 0x2764240848516be) (w 0x2c3f6834b0ea2 0x1c2c47b8a170ee6 0x1f9c3fa85790afe 0x11ec18981930fd6)) (q (w 0x11d4284846c82b3 0x86416088c708ee 0x1ec40ac87f9015a 0x56618987fd0326) (w 0xfac3fc421985be 0x1fbc10c87ed0016 0x5660c987eb02b2 0x1fe210cc2991949))) (q (q (w 0x1fac20a800516f6 0xb743fc43138326 0xd2e0c987eb000a 0x6e41cd80f912bd) (w 0x2f6c2e7850b08da 0x269400285eb0932 0x1ec41428163091e 0xd2c250864303e6)) (q (w 0x1dcc0ac87f309a2 0x64c3f587ef142e 0x1fe418987fb0c0a 0xd2c1ea87ef000a) (w 0x6a07cc1590fe6 0x1fac1ee8751048a 0x76c3fb41598326 0x23044ac851701aa))))) (q (q (q (q (w 0x35638486a10e02 0xb7a0b1c2010a79 0x25bc0c987eb082a 0x150434286e483b7) (w 0x7ce59d85c50c9e 0x7cc06a80c10be1 0x1c3433a829b1942 0x1a8438088c112b2)) (q (w 0x118423485170e12 0x1fd42be81db0f26 0xeb407c84930fce 0x30617781590fe6) (w 0x3560c981a70fd5 0x1cda0edc4590f25 0x1fac06a8ad900f2 0xf6c3fc87510326))) (q (q (w 0x9b203cc2d907ba 0xe342dd836b06f2 0x2bac5a187fb0b2e 0x1ff43f387f5090e) (w 0x15fc38588f701aa 0x1d4406081930fd6 0x1e41ee83db0ff2 0x152203cc3d50fde)) (q (w 0x3241d38b0b0a8e 0x1a4c05b8c810cfa 0x256438188f10636 0xdcc060c57f0e02) (w 0x1e4c227807908fa 0x3e424987e70fea 0xf743a883d50fde 0xf6c3fc81930fd6)))) (q (q (q (w 0x1fba03cc1590fe6 0x1e407c83d503b6 0x64c3f582dd00f3 0x35417887f881ab) (w 0x1e60c980790582 0x3562028211027d 0x1e420389fb038d 0x1fe400287f30a2e)) (q (w 0xb0207cc771159a 0x1e209fc19307ba 0xf743a84159867e 0x71e0c987eb0172) (w 0x245c3c9844f0181 0x1f9c3fa813f0ea2 0x120424383510926 0x64c3f58079080e))) (q (q (w 0x352060c01b0fe6 0xd1c1a1812302ee 0xbc5f484470aae 0x6c2b885790bda) (w 0x18140e380c10a5a 0x1ff423d807902b2 0x1dd2017c19301f2 0x3062bf870b11ee)) (q (w 0x1e4203802f0fda 0x2b40128018805f 0x64c3f5802f0ff2 0x6416987ee8033) (w 0xbc1ea87ec805f 0x2dd200cc0190fde 0x2b45e48c5306be 0xec193402f800a))))))))) (q (q (q (q (q (q (q (q (w 0x10e407589151622 0x3bc3c980c708b2 0x268c1cd895f0bae 0x80404a8209090a) (w 0x1c94312862d11ee 0x104c386870b0ff6 0xc0c20384150812 0xbc3fc8b7d0b06)) (q (w 0xf543f787e70fea 0xf743a881930fd6 0x49c39b402f86de 0x11d424289a30d92) (w 0x1fbc1b7802f0892 0x14c45e6402f87aa 0xd8c34681350dca 0x1f9c5be80b91902))) (q (q (w 0x12342a787031146 0x1c34312870112b2 0x1fe40c987eb0b06 0x1e63a880190fe2) (w 0x153c03c8c811685 0x1fc43f387f5091a 0x1c3431283ad0032 0x1fe42c1870112b2)) (q (w 0xd343a881930fd6 0x1fcc604843c80f3 0x1fbc17a87f900f2 0x1fac1c683dd07aa) (w 0x1e61ee87510326 0x2560c980b90fd5 0x3fc0d9821713fd 0x3c006806f0642)))) (q (q (q (w 0x4240e7815d0a22 0x16ec39b81d506c6 0x1e4124838d15b2 0x2540c987eb0b2e) (w 0xbc17a87f90032 0x1c0a006c3dd0ea2 0xd8a017c58315e2 0x16ec27b83a5166a)) (q (w 0x112423b84810492 0x1fec2cb838d001a 0x228c47b8095005e 0x1fe42c187030e16) (w 0x1fc41ea87ef05ea 0x1d440c987eb0032 0xbe0f3800d87ba 0x1fc240842d0dc1))) (q (q (w 0x1e62468517122e 0x115c2de82db1229 0x1a841018663089a 0x19d44ac88c105ee) (w 0x1fd436486bd0d86 0x643f8848d0fce 0x58c48a40958a2e 0x121206ac45708fa)) (q (w 0x198c06a8219192e 0x1b74376872b05b6 0x245c03f807912b2 0x1fd44518095159e) (w 0x12340c987eb0fce 0x1e628b80190fe2 0x1e435f86d900fd 0x143f9848d0a2e))))) (q (q (q (q (w 0x1f9c3fa802f0ff2 0x1ff41d680190fe2 0xb7c0c987eb001a 0x3416987ec801b) (w 0x105406087f88033 0x34c00c87ef015a 0x1fac00687ed0582 0x234c3a8400d8326)) (q (w 0xb843fc80ad0166 0x64c3f583ad004a 0x69a00cc00d0ee6 0x340c987eb07ba) (w 0x284a006c0190fda 0x24fc1b340198fba 0x16e2017cb9f0ae2 0x8f203cc5b715a6))) (q (q (w 0x30fa03fc223022a 0x32743b286630532 0x1c04460851718ea 0x162c38188af13a6) (w 0x25644608632812b 0x61400640ad8a2e 0x5e2c680168183 0x30e14f80c30f15)) (q (w 0x96427802510bd 0x340e683e702ad 0x3562bc89310eb6 0x119c06a84db1289) (w 0x34106800510aa 0x98405c817e81ab 0x15e4498875b01aa 0x3be49980d580be)))) (q (q (q (w 0x1a2c20b40f98bc2 0x78c1ac81670c7e 0x1b6c12b80c7022e 0x1ca40b080490c5a) (w 0x2ec411d878f0e5e 0x88c429879d1866 0x21540bd856b030a 0x217c512826b000a)) (q (w 0x179c42880d501f2 0x1b4044404981de 0x39439f804b011e 0xa4415081f51212) (w 0x94c619811f0136 0x15ac0b581ef0ac6 0x1f140a882370922 0x9ac42f800510aa))) (q (q (w 0x53c42885791262 0xa241a4828b065e 0x3bc2f380490b5e 0x12607c80d50f8a) (w 0x217c02483eb0085 0x97c244404381f2 0x1c3433a805a8093 0x1c2c47b8703115e)) (q (w 0x1b60cf800c80b7 0x8fa044c1510019 0x37c1d0409b844e 0x3be112827e81ab) (w 0x210207cc55b0479 0xc64425411586f6 0x48e111827a822f 0x32078c0f10d25)))))) (q (q (q (q (q (w 0x97c1ad41278336 0x5a4371413f81be 0x566002885482a3 0x58e0b082910159) (w 0x1ea40b3cac50019 0xf2a0b4c25d04c2 0x111400683610422 0x58c1804177875a)) (q (w 0xd843d682110802 0x59c2bb879100fe 0x160c38081770f46 0x1fc1ed87a880ff) (w 0x1eac1ea879f02d2 0xf941f387a880ff 0x1eac03f879d03a6 0xd6221803480ff))) (q (q (w 0xc120b1c33b090d 0x34c161416787ee 0x5de06982b482d3 0x48a0c2c2cf0865) (w 0x2d7c069412384be 0x50e0a180d28327 0x2c720cdc4e90a49 0x1408e419f800a)) (q (w 0x69e15b83ae823b 0x3da014c2b70051 0x102c0af40f7800a 0x71e246854e82bf) (w 0x88c0edc9611041 0xcdc0a580f883c7 0x85400640f98ab6 0x5260a4800c8297)))) (q (q (q (w 0x320f3c4dd0019 0x134c00641ef89c2 0x85626f800c83e7 0x3210bc4d90019) (w 0x84c006421984ca 0x1d603a800c8427 0x3203bc0770019 0x1ac006407180e2)) (q (w 0x53e0a7800c80d7 0x32112c2630019 0x5ac006422784ba 0x5c60b8800c82d7) (w 0x320a6c14d0019 0x1cc006415382a6 0x5be0b7800c80e7 0x320cbc1970019))) (q (q (w 0x6740064195832a 0x360cc800c833b 0x138a0aec17b02b9 0x34c107417b82f6) (w 0x83e0b884c88333 0x83a11bc5710079 0x1c140d6420f8aea 0xfdc02d41ad8afe)) (q (w 0x121c1a88703115e 0xf0211dc70b11ee 0x9160e382030bea 0x1eaa0dbc1a7036d) (w 0x1dc09342499052 0x1443d4127844a 0x1b7c0c4425d910a 0xb6447f41898e5a))))) (q (q (q (q (w 0x11c3ac426382a6 0x11c0c242658ed2 0x18a135c3ad0062 0x94412b82910abe) (w 0x15d40b884cd018e 0x512031c8c1115a 0x36c00f4027804e 0x3d405040dd81ba)) (q (w 0x2e41e788408143 0x9b60a7800281eb 0x7cc2478153144d 0x163409c827684f7) (w 0x1b5c06c820b1916 0x19b4457820d09f2 0x4e64b986710d42 0x6e2105c14f0485))) (q (q (w 0x24fc114825102d6 0x27c38042299042 0x946044838e813f 0xb5c435809f0afd) (w 0xd541db409f875a 0x2c04119429f8772 0x1c34380860712b2 0x2c47542338b02)) (q (w 0xdb215ac3f110d2 0x53c0a4801f127e 0x94c1508196856f 0x1f40a581d6832f) (w 0x524121407d829a 0x36e06d822e8297 0x75e4958571045d 0x89c0b780e30801)))) (q (q (q (w 0x89c144814a8583 0xa2615a88508297 0xd4c0a580c100f1 0x1e611380110b2e) (w 0x1a615980690635 0x942161c14907a1 0x8ec24042d3844a 0xb6620d87248477)) (q (w 0x1e216ec4ff09dd 0x89c12840798bc6 0x165c52985d285bf 0xdc45c942e18ae2) (w 0xab4149806885df 0x19d448b82ef00d3 0x23dc55f8a570e1a 0x27942c182f18e16))) (q (q (w 0xf241ee83ad034a 0xbde1ea82f587ba 0x51461080410465 0x17ec06481f91616) (w 0x18c431d80a5016a 0x18941498cab0cae 0x15f438089590e1a 0x8243cd814583ba)) (q (w 0x205c42288250e4a 0xff408841f9908e 0xf740fc87588223 0xbc43ce41f985ee) (w 0x2144005857f10ae 0xbc60fc82338016 0xbc400583ed0435 0xa3c11442f183f2))))))) (q (q (q (q (q (q (w 0x7ec036814d02a6 0x1dc00882250e4a 0x142c03e414d842a 0x5360a6884280fb) (w 0x2a0c0c0804518a1 0x14d41df82090526 0x2fe439288250406 0x22b43868675177e)) (q (w 0x61c38588f712b2 0x4043cd857d0e02 0x2ea022c817108e 0x211c3cd81150526) (w 0x80c1048841102e 0x1143bd82ad0e4a 0x1c044ac870d0cea 0x21042be870b11ee))) (q (q (w 0x1762022c845029a 0xc1459388250496 0x2efc62281bd0e4a 0x205c423879b022a) (w 0x22bc38686070cea 0x1c044ac88ad0e06 0x21042be870b11ee 0x7e441f8845008a)) (q (w 0xccc00a404585e2 0x1c343128bbf17f2 0x1c2c47b8701115a 0x5362be80bb8f36) (w 0x1d6441f8847108a 0x7e41788841008a 0x42a17bc3ed008b 0x33c6218439014a)))) (q (q (q (w 0x205c170879b05ce 0x15f438686250e02 0x514412410b8bc6 0x181c33a81bd0e4a) (w 0x15f438188af0e1a 0x213440b88470f36 0x1d64422883f0216 0x1140fc82f105ee)) (q (w 0x42e10a8262808b 0x12340e382e917b1 0x8f40b5834883f3 0x8f60a5840504a6) (w 0x98e2b78223044e 0x21da170c011008a 0x18fc34381f905be 0x2afc177868f0d26))) (q (q (w 0xa7441b891700fe 0x256447b82e110d6 0x1c34380870b0c4a 0x2c0d280450af6) (w 0x8ee20a823a85c3 0x23dc38188f117aa 0xe9466c42e98e16 0xb7c430848d160a)) (q (w 0x15ec02282e105d2 0x98c174888085c3 0x1142bd82e110c6 0x248c12242e18022) (w 0x1b3445780b71902 0x18940e386750e06 0x15ec38089590e1a 0x88c2b8823c848b))))) (q (q (q (q (w 0x8ec0c7423d844e 0x206c3e28045047a 0x1c2c47b800b10a2 0xf5411dc2e10af6) (w 0x281c081853e847b 0x13fc2d64103991e 0xb8665480170d26 0x3040cb816b0501)) (q (w 0x89c11182150112 0x146416d865685d3 0x1c2435082450bf6 0x80c31281c7091a) (w 0x1c3433a870112b2 0xb2c45784f91916 0x15f438188a313be 0x15c41748853014e))) (q (q (w 0x9c4005881b10ae 0x8b403c818f0166 0x21541f6800b0eb6 0x114005823b047a) (w 0x8ee2b882e8845b 0x15c41d082c303c5 0x2c240d3423d844e 0x2c1c4ac88f70056)) (q (w 0x102c20c87010e16 0x15f427c848d160a 0xb7c426884319b2 0x211c3e0804504c6) (w 0xf541168841108a 0x245420c805a848b 0x228c39281670836 0x16e2c18703115e)))) (q (q (q (w 0x31145e78021034d 0x454063828f160a 0x23dc183823d109a 0x1234380870b030e) (w 0x24ac16988430af6 0x20fc42387c1008a 0x9141168841108a 0x8f40a68758847b)) (q (w 0x91441f88471082 0x8ea0a6c22d108a 0x24259423b8f82 0x33c21c80c50726) (w 0x1c044ac81c7115a 0x1e6c2c1870d0c4a 0x256411d8843113e 0xfb43ac85830e02))) (q (q (w 0x205c0228101029a 0x8b44228245107e 0x31602282d28013 0x6dc010828f03ad) (w 0x21244f0868f0c6a 0x1c2c451818711ee 0x15ec24687030e02 0x11442080c51086)) (q (w 0x91441f8817108e 0x8b4004877b108a 0x163421281a6818b 0x1b5c2d6802b113e) (w 0x1c0445780d912b2 0x211c2bd8b050e06 0x36642184f9091a 0x53612782a10329)))))) (q (q (q (q (q (w 0x2ea062c3ed0189 0x36205dc583108e 0x210403c884d05be 0x1dec06287590176) (w 0x20fc42280450012 0x52004c22d048a 0xa243ae4045988a 0x15b40d4825a80f3)) (q (w 0x31617a82328177 0x6740e184050c21 0x85c03b8225024e 0x366008800902e2) (w 0x31400583d50436 0x5c46048996818b 0x241118227024f 0x5b2062c0c50353))) (q (q (w 0x14e429d836f03f6 0x21424c807509ee 0xd439e821101c6 0x1dec56c80bb050a) (w 0x24dc058855f0a2a 0x5c417c820f1116 0x1a8442680110af2 0xbcc10b85830e12)) (q (w 0x31400483dd0eb2 0x16c47b82ee8177 0x160c14982970e16 0x83c421848b104a) (w 0x1e6c10b82f30942 0x205c423800902e2 0x31442080bb018a 0x12c406c826a80b7)))) (q (q (q (w 0x24062805b107e 0x161427c80268177 0x80431b86591916 0x19d4392824d037a) (w 0x1c0c457870d0c0e 0x9e2bf870b11ee 0x16c41f80bb031e 0x3144208817108e)) (q (w 0x152c47d405b87aa 0x10400683b9026a 0x1643df81fb042e 0x310c21c80a50566) (w 0x22b43128817019e 0x1c3433a897b0e02 0x240b8879b0afe 0x3643ac805b107e))) (q (q (w 0x3656281a9018a 0x245c1778abf0959 0x2ee207827680b7 0x240a062c41915b5) (w 0xdc41b98ab911d2 0x38e06f843e81b3 0x25a0b6c3cf0019 0x1b5c0d0409782a6)) (q (w 0x37e06f874a82a7 0x2b441ed83dd1631 0x79c2c341a187b6 0x6de05c884a8353) (w 0x218a0e1c3dd0ecd 0xa3403e41d787c6 0x16e47b805a80fb 0x6220f3c9470eb1))))) (q (q (q (q (w 0x13f40ee887d067a 0x2fdc35e88f70b26 0x12140f2843b124a 0xda41ae41e58a2e) (w 0x1ce039810a841f 0xa02085c0110371 0x441a441b98022 0x86e00883648423)) (q (w 0xf42116c011173d 0x4408c42338022 0x8ee00883fe8233 0xa8211ec01106ed) (w 0x4407c42458022 0xbe008802e81f3 0xada09fc011027d 0x440a6424f8022))) (q (q (w 0x65e0088196829b 0x288a008c0110451 0x1b2428a8675124e 0x1e6a114c4871766) (w 0x2e442242638172 0x150c357889684e3 0x114c17280190312 0x6242a1861884ef)) (q (w 0xac0d340198032 0x21c3698b0e8057 0x27a427c80a50052 0x64433680688313) (w 0x10ea034c4f90052 0x1a41b8860906ae 0x221441987a909f2 0x443a84f902be)))) (q (q (q (w 0x216c44880b91096 0x106424a8a650342 0x216c01888910ece 0x13e402a887f0342) (w 0x2e4425800110ea 0x216c43f80311122 0x1252018c7670342 0x9f45e640558342)) (q (w 0x1a4435e8231090a 0x1aa445686751146 0xfec1fc81810d62 0x2c44f4848d0856) (w 0xe441c981ec80d3 0x1a603489b111c6 0x10e425989290f7d 0x22b435089f901d6))) (q (q (w 0x12d417386250c9a 0x182436486bd0d86 0x13ec1b98c450876 0x2214419805500d2) (w 0x21d41d181a110b6 0x68442d8a650002 0x2ed420c81888303 0x57c442883300aa)) (q (w 0x6260d0885b09f2 0x6440c384190051 0x2ae435f86bd12c6 0x5040c480cb049a) (w 0x60427c831f02be 0x20cc1d1800110ea 0x6dc0d0885b110a 0x648f87670062)))))))) (q (q (q (q (q (q (w 0x123c0b881f3098d 0x1d9c00081b68063 0x2a6c35985a88003 0x10344de41818b16) (w 0xfa40004189883a 0x2d7c5cb8bb48323 0x1ea40dbc0d3082a 0x20cc02a81911096)) (q (w 0x446881a110b6 0xf9c4a2884c8003 0x1bba02ac1ef0432 0x2fe00080b1017e) (w 0x56a0c8c3e70ef5 0x19bc339861f11ee 0x2e40c8415b92e6 0x2fe05f80011372))) (q (q (w 0x20c8c9310eb5 0x10c42e41ed87d6 0x7ce1bf801c8087 0x282a118c3e70001) (w 0xb1c240427d80a6 0x66435e83910503 0x154012845300a6 0x211c05f810113d2)) (q (w 0x21340028185102e 0x684000804301a6 0x34c118884114a6 0x14e0d080010086) (w 0x8b4338851519bd 0x231c14684f712e6 0x1562f0820d0d12 0x45428580690861)))) (q (q (q (w 0xbc1b9828d1202 0x15420380350452 0x9f401285650bc2 0x83440b8847017e) (w 0x140c2884100a6 0x10c0698231109a 0x8c452981a10002 0x684000804301a6)) (q (w 0xbc1f882be805f 0x10c0698231109a 0x41f581a10002 0x199c2c78152805f) (w 0x5425981dd0412 0x22b415682b308c6 0x19d43128607115e 0x10dc36486bf0d7a))) (q (q (w 0x68408a8156802b 0x210a01ac0b90462 0x16fc13a85e90352 0x1fdc0e540538b46) (w 0xacc10085350a6e 0x19cc38f86df007e 0x28fc1b88087114e 0x5412684850196)) (q (w 0x102c4c5803500a6 0x29405a856b086e 0x9c442388170432 0x8c40d08157000a) (w 0xfe000802f0172 0x41401a80150901 0x40028271007e 0x205c42381a102ae))))) (q (q (q (q (w 0x56c118802f0172 0x55c05c8847102e 0x560d0802f0462 0x8c400a80b91081) (w 0x8c418c8000802b 0xfc400a874a805f 0x11540db40018002 0x1e40c8802f0002)) (q (w 0x7b400a87550342 0x5622583048003 0x2202017c5750061 0x11c3be4031859e) (w 0xcf425c40358f16 0x5ac129403f896e 0x156005826480a7 0x1a6441816d10a9))) (q (q (w 0x21e44a816d10b9 0x219205fc1710b61 0x1eb2080c4e90f96 0x21b2082c79d02da) (w 0x22320a9c85102da 0x20ea0adc85702da 0x21aa0c2c81b02da 0x75c44041918c06)) (q (w 0x68610b84ca8333 0x324087803b01d5 0x13ec5b58538821f 0x1c2435087031146) (w 0x6de1a2885e8353 0x72e01883cf14d5 0x14540e5802f0f41 0x72e2c88ab8805f)))) (q (q (q (w 0xef408d8abb0a71 0x14e20ebc6630cb2 0xbc0eb837302c6 0x6843ce402f8002) (w 0x14543d1816382e2 0x170c0e584848343 0x198c2de86590236 0x19e405c802f0342)) (q (w 0x1c04460870d0cea 0x1c24350870b11ee 0x1e72017c0010b06 0x3ca08dc79b079e) (w 0x58a079c10f08c2 0x160c3868675024a 0xbe000802f0332 0x46c14d80f30b91))) (q (q (w 0x198c386862d0c4a 0x160c38088c10a2a 0x194c31385fb0002 0xbc28a86630cae) (w 0x2c405c80b5014a 0x42c187011182 0x21e40b68852805f 0x9ec083801e81e7)) (q (w 0x113c0888480821f 0x43c42985bd0d1e 0x32401c80eb0076 0x195c329819b0bf6) (w 0xa4c412403985de 0x46442881050072 0x340b6877d0886 0x2e405a80a5036e)))))) (q (q (q (q (q (w 0xbc03480870162 0x23dc386862d0c4a 0x160c38486a10e16 0x2614000402f8002) (w 0x2cdc08240398402 0x19d401782010072 0x69400085830e1a 0xe60868000805f)) (q (w 0xee24782cd021d 0x107a017c039005d 0x85c247803b17b6 0x115417782808077) (w 0x22b406987ab0d4e 0x15fc38588f70e02 0x40bb81690162 0x3241f081908193))) (q (q (w 0xbc1d6826b031e 0x1c94000402f8002 0x7ca017c02f0412 0x2b1400040c98706) (w 0x7e2017c02f021b 0x5dc0d241118d0a 0xf3c41482628233 0x2e4427411b8002)) (q (w 0x40b6811b079e 0x402383228237 0x66641481d282c7 0x58e08d800102c6) (w 0x15841cb80c90099 0x25c3e98405003e 0x85416a810700fa 0x1f603a85710886)))) (q (q (q (w 0x71c0ef86390221 0x414177807d10a6 0x1c343128ad90e7e 0x1c2c47b870112b2) (w 0x4023885f0afe 0xd600080b1006a 0xd203ec00d0049 0x58c03e80471036)) (q (w 0x43401780010236 0xf34092879a806b 0x15f4386867501ea 0x25e05c80350002) (w 0x416b83e1107d 0x25c05c800106ea 0xf544364097806a 0xf8416b40f582da))) (q (q (w 0x25c00080f500fa 0x9240004035806a 0x1143d54097806a 0x18943d584551112) (w 0x23dc38088ad0e1a 0x25c043857f0e16 0xbe000802f006a 0x3401783e110d5)) (q (w 0x401a8097112a 0x223c01c81ac805f 0x15fc38188af006b 0x1df201cc001005e) (w 0x412022c78d02da 0xd1204bc0010072 0xbbc01440f582da 0x1c2c45788f702ce))))) (q (q (q (w 0x13e42c185b50e06 0x217c01d80f3086e 0x2e404b80f502ae 0x2c4034815b008a) (w 0xe601c8001005e 0x9a01dc00d109d 0x22bc44782c90f2e 0xbc01c857f0e06)) (q (w 0x8545f140278002 0xd601a80008073 0x13dc01c84f901e5 0x181c2c28c8b026a) (w 0x15fc38188af0e1a 0x2034c0010076 0x6140348667028a 0x1c940de81dd006a))) (w 0xbc05c82ad111e 0x22bc38686070cea 0x4013857f0e06 0x6b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,983093),(1,11007107124),(2,2040039),(4,1148544363044741160),(5,8120885333),(6,17114497145),(8,1148519071593185320),(9,117112150016204),(10,68725987041367),(11,208915598630997),(12,4685936921015491420230),(13,15504023604),(14,14631420108),(15,9798992004),(18,1144053407936053374),(19,5608269618899566526489),(20,3911115113777611767877),(21,32039855012066195602448421),(23,83571205644313),(24,1035945570361876582),(25,96718751519596099962241090),(26,5608247094854115721241),(28,1062975420436348968),(29,116556689252436),(30,139649050722388),(31,7261375016956275485885103471951912),(33,136903559970902),(34,702630819223224348),(35,139102516093015),(36,1031441972680376372),(38,74357498132406382861107335),(40,13825794191),(41,9076653869361316356136),(42,684615321202122776),(43,8560329696077518274695),(45,8701846998428679695807542055919641),(47,136903559741526),(49,124830114099704672834740264),(53,9195020328),(54,8560118009300698333224),(56,84121834528808),(57,138553834119208),(58,9731907624),(59,10268778536),(60,123159664394264),(62,1139528367697019001),(63,68173210828825),(64,515044717463179285298995593348),(65,69827377856543),(67,1134976383652405334),(68,125905154768936),(72,1540298698364862486),(73,1117018615964434484),(74,113945944534681756392677442),(77,101166076813364),(78,118209849376915),(79,1008876143640313943),(80,945858736622321811),(84,6788973842805157511255),(85,118207634522244),(86,1860056472005099558),(87,423386199231954966),(93,61147023374732768369352574224845635628),(95,124830151204862002941583400),(96,125906698272808),(97,1135023664799686749),(98,193522435891277),(100,14631444625),(101,15089828501747556081668),(102,1751958533391613983),(105,8322211925),(106,1108003717578432564),(107,3800452665380647936007),(108,465523892287833935297345225051994960478212),(109,1107986673671757876),(110,10268893316),(111,118207633670168),(113,1108003718585065524),(116,2576128492271973256361501207535641),(119,9224227824150619832372),(120,980480550526275350749570637851),(123,9408911461311812714686),(124,138001058742324),(128,14094321348458006274135),(129,4237642539859651407796473772545810763698520108),(130,69277353426974),(131,125908847075475),(133,12483674284),(134,434217),(135,8523427207329055031336),(138,1008922871139590228),(139,116556286296088),(140,8322490475),(142,139653479858239),(144,554660008236449403129098764424),(145,127003861770292),(146,21475876895),(147,1040432680938709032),(148,207266465685566),(149,572023678968258585),(150,1148557008368713780),(151,982999349021050009165509140505),(152,1711436586065436741),(153,1139536064412590180),(155,1040432680939077695),(156,563006585048678441),(157,9298203974172413665476),(158,10920927381589449711621),(159,1148536114023440436),(161,436896998315253785),(163,10773348927599370608644),(164,95118829191208),(165,139099831173160),(166,57733181584610906826932264),(167,90718635196456),(168,732949363769258257375692136484),(169,1008875593884500054),(170,125905692565556),(172,136903559790678),(174,1026915284114505769),(175,563009333559517271),(180,68177841807427),(181,11745419304),(182,17114521721),(183,11208286248),(184,15503515688),(185,1824004582758621190),(187,68177841971287),(188,2576175536713918192893777442152514),(189,1117020816129425449),(190,4686036001307275018281),(191,16710811732),(192,63140905975320217622819765365561114652),(193,1026890542418264151),(194,69277353427011),(195,1860043277463117903),(196,4612122919274128392221),(197,1148555906038071348),(198,16710893598),(199,138552828133500),(200,1008874494372872279),(201,1585320401457307733),(202,6789194543930004275240),(203,609136623999642763803825045544),(204,1139528367697027193),(206,8560118009300832550952),(207,77078319285472674971369662),(209,138555176222816),(210,876630),(211,32039855012066195602448388),(212,1697917539437002829),(213,136904230830166),(214,4686036011203215237186),(215,1121519460839850071),(216,954832948380229716),(218,71282386837639178132926640196285513734),(220,103915527053364),(222,114859760166774358537576493),(224,1697926886896295984),(225,136353871233048),(227,13209129821303329726471),(228,572025879401316414),(230,8412152194057900466201),(234,15906668685),(236,84122774044758),(237,1148519071996018838),(240,114860497212376374477234253),(241,1148519071593185332),(242,314468810313190573576662155304),(243,9298113859840010592280),(244,32040297675368920990933023),(247,16712015912),(248,572025878663045151),(251,572024230267830320),(254,175930383654953),(255,14610298719827592052777),(257,1612464595372122159),(259,68726255484969),(261,846777893941313576),(263,8228180198765087563912),(264,139100905914420),(265,97318524297256),(266,15638241320),(267,15638257704),(268,16711622696),(269,828760199649271860),(271,963886878691368984),(272,1144030862041358423),(273,1466420),(274,12416393256),(275,12415565864),(279,135252279476276),(281,828757999954927668),(282,197370861035621),(283,135800760025172),(284,1144050659022061655),(285,9445872497402972569652),(286,140204713123892),(287,101167016476724),(288,103366039732276),(289,103366442385460),(290,12819341489),(291,572017631654445087),(293,13209409044479287631951),(295,9408960964618594189352),(296,125906429837352),(300,15238595941778422685775),(302,8053940326),(303,12416393268),(304,16711622708),(308,123153826127968),(310,84121565429800),(311,139103053717710),(313,1878069770264682532),(314,572025879065829470),(315,4685936921015692746831),(316,116010826104884),(320,58488547095799759462919609156178034716),(321,1031425481684066356),(323,9408956496203809226804),(325,139100905775156),(334,16912449560),(335,1540278906820091926),(340,53174799168554637821224831493932834841),(341,5679337158002905140103077129609241),(346,123155570753623),(348,1540300898059345987),(352,118206560108584),(354,1860056472005165118),(356,37783396452457892075003929),(360,120960574963917),(364,1603347994576175149),(366,309518561534693502997133475884),(368,119697676230352540797616194),(373,1468229558850871302),(374,206725099487356),(375,193520556695583),(381,1139547059529613432),(382,55617155306169767685750836),(384,1107989974287040564),(387,139100570230836),(388,139652271947896),(391,123160269340877),(396,136903425425432),(401,117656267989078),(404,1144032512986611838),(405,391835709650182152),(406,136901815468084),(407,16711450676),(408,140754200363060),(411,101167016550452),(416,9298019301845458190388),(423,1144049557631582260),(446,1026922426577354792),(448,1031425481348718644),(450,945840594210676788),(451,983009019209995691254937231378),(458,32946955232168386186657838),(463,1153060607123234868),(472,125904350126132),(473,9371909828491099160624),(481,1148509174713466932),(483,3579091711206292111377),(489,103366442246196),(503,111233793463932744047935567),(513,116556286443604),(514,17114325164),(520,8120541225),(528,136353669963860),(532,13578406989543475290157),(539,8389402701),(559,69826169782320),(567,1711437685778587740),(568,4464328261162229768199),(569,1148557008301646014),(572,1540300897656692758),(584,15436906723),(588,9335169523762027266236),(601,1540282755445891091),(629,1010196854899879905402200621122),(631,33551491928950896100589612),(633,32040223973970916959363076),(634,8412287321291396669465),(640,37782953658532082238308398),(641,14021128846212858519629),(648,130307430383788),(657,7748194942240954539450896461873196),(665,563017030408970281),(674,210564999929897),(678,1445725305884565583),(680,1112516666678870180),(681,563003285104361501),(736,122115602805093649527840874),(754,1333121018059104264),(759,13909417048110218911785),(761,1769950938648330244),(762,1787965337157812228),(771,3547445),(783,3449113),(784,1771072099553237975048),(785,3514649),(786,3547417),(789,3383583),(792,3252517),(797,3252519),(798,1008892088639291477),(803,3449129),(804,120960574963845),(806,3547433),(809,1783483730447679532),(811,1819512527466643500),(815,1261055727171215367),(817,210015244632123),(819,38085074311363110877102110),(826,3547457),(837,3318087),(841,14610298737421724516418),(842,3318109),(845,262472305868950137102397882384),(848,3481969),(851,1540281106178498585),(853,3449175),(866,53332622934064),(869,262470492332633250670230126598),(871,3449189),(877,3449191),(878,3481959),(883,1585336894333083677),(892,1860053722890649650),(899,563005484933038128),(914,991280),(920,15237839337041427152983),(930,1711436585126076507),(938,548888),(956,1116976830361927800),(979,8296352310013454361379438493581316),(995,14093884498193163231319),(999,140754200363192),(1019,1612356293946564646),(1042,991294),(1044,8523816991),(1093,1148545463832068271),(1095,25502392427),(1100,1720444885033271343),(1103,1612345298226176079),(1105,3416421),(1108,3579060201952221798408),(1110,3383639),(1111,3416445),(1114,4612235513113774637133),(1120,3383679),(1127,8053751832),(1129,10268639328),(1130,136903425523796),(1137,3579091739247999860758),(1144,3416405),(1147,3514721),(1159,963840147366527024),(1162,262470492037476332793191841836),(1176,10268639318),(1188,21475205161),(1191,3449209),(1195,563016480385048643),(1196,3383655),(1197,1720444883154198590),(1203,572025879065509936),(1207,69827377963100),(1209,2621481),(1210,2621617),(1211,1720444885033213983),(1212,136901613223960),(1213,2621457),(1214,2629929),(1219,175930383663135),(1221,262474421489161483201370275844),(1224,9298203974172413624516),(1227,1040435979876712614),(1230,563017030140936221),(1242,563017030140936277),(1243,196821105041475),(1250,1126035161941188755),(1254,68727664902206),(1260,193520556818449),(1263,1603350193733673028),(1273,8389361709),(1274,9408947493954839863391),(1283,202317387915312),(1285,3375145),(1288,1720444883556851799),(1293,1720444883556818975),(1298,117656267702335),(1301,3506217),(1304,3506224),(1311,1842008535035224070),(1316,117657945956485),(1320,1117010915222388856),(1324,136345281011742),(1331,572025880273731646),(1333,1035944471051493460),(1334,15100747896),(1338,1711436586065502237),(1342,572017632124321840),(1345,1612349146651205670),(1351,1657394489109307440),(1353,1107986675349635135),(1360,572025877991653407),(1361,69827108929567),(1364,963856087936311321),(1367,954832948111769641),(1372,15053020599039849799746),(1377,3088425),(1378,991273),(1379,136353669611561),(1383,1585336894333083733),(1392,136347965653055),(1393,119996218156275477900419097),(1397,1585335794821406800),(1398,208915733127269),(1400,1878069770869022805),(1402,208915598639163),(1411,544994935452770340),(1421,1441287133038264470),(1426,21475876923),(1427,21475319839),(1428,1116968032187777040),(1445,69827176415294),(1448,1139540462862303419),(1450,572025878663118940),(1452,122408425186410819356295234),(1454,1657393389127729200),(1455,1585335794821480533),(1465,572013784034779167),(1473,4686036004055785652309),(1480,10920936384940078211079),(1490,1711563579859968068),(1493,60479649857553),(1494,3579082729299630088214),(1497,495449291499372592),(1498,4612122919274464075798),(1501,120960977641668),(1510,1603340847884836900),(1511,563003285842878486),(1520,9335178530960543547549),(1522,130307430326444),(1532,1585320401323089951),(1537,13208332681418425573383),(1538,16710352920),(1540,1564793),(1568,124809335447748),(1569,1261055726500126728),(1570,193520556818509),(1594,1720444885033345086),(1600,1842018981268103174),(1604,97318457409577),(1605,208915598770235),(1615,208915733127276),(1625,9445872513899338105005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753176 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11ec15c81010359 0x15fc38088c1115a 0x106427540698002 0xe609a8038812f) (w 0x3ce228824b0909 0x32c2a38c0301d5 0x25c4c58a3f0f4e 0x1c3431284190816)) (q (w 0x23dc07980a5016a 0x1c0445689590e16 0x22bc44780010afe 0x25e000857f0e06) (w 0x25c15d82bd0df1 0x199c10e8af50b1e 0x1c940de82c903ba 0xd403482ad111e))) (q (q (w 0x1c0433a8607115e 0x9c2bf870d0e06 0x132013c02f0002 0x31042b0801f0276) (w 0xd616a83ab020e 0x24423285010b51 0x19400380410776 0xab410080cd0c16)) (q (w 0x1a9c0118725037a 0x18946218b27019e 0x223c38088ad0c0e 0x19d44bd8703115e) (w 0x1e000857f0e1a 0x11e41da80d105d5 0x8e18b845d0722 0x1a5401180b9084d)))) (q (q (q (w 0x170405884ff0d16 0x1c3433a896f193e 0x223c38088c1115a 0x42bf8703115e) (w 0x1961f0803a8083 0x1043cf80010016 0x26dc04a4041800e 0x22bc447870112b2)) (q (w 0xf843cf40698e06 0x10400580690076 0x9c00380010afe 0x20a40004007805e) (w 0x1a61ea879c8083 0x602020c0070082 0x2d2c457846108d2 0x20c14d866d09ce))) (q (q (w 0x162c05880b9024a 0x402080648107 0x20c3cf40418172 0x4020881f02a6) (w 0x4340038027005e 0x5b4414876a800f 0x1c3ad874b0002 0xbe0798914804f)) (q (w 0xeb43ae83e1043d 0x1060038001004e 0xd1c087806b00ad 0xb5425389910276) (w 0x15e10b85a3091e 0x67c014844907dd 0x2e942c485430832 0x2fc3b585a90b5a))))) (q (q (q (q (w 0x228c23d87631812 0x1c243508701115a 0x1d141d182170b46 0x15fc38188af09f2) (w 0x15c3af8001004e 0x1daa014c041000e 0x85c014800d017e 0x1042bf8701000e)) (q (w 0x27d2014c001004e 0x6a4098847f0a2a 0x5040d3841906e6 0x13e44ef849d0e8a) (w 0x22bc4518763091a 0x302438588f70e06 0x15e2b880070002 0x16b413984f70071))) (q (q (w 0x22bc0398035080e 0x15c460485a30e06 0x1dac02b875f042a 0x1c040c388c10f8e) (w 0x2c3ac80410afe 0x401380290ec2 0x1c0138055000e 0x1e0008ac50002)) (q (w 0x672013ca250251 0x19d4112817112ea 0x1dc000857f0e1a 0x15fa014c217000e) (w 0xfa40034027804e 0xd40048220806b 0x6c201cc0010052 0xe401a80010016)))) (q (q (q (w 0x63c0cc80388083 0xe600080350082 0xd4004802710bd 0x9e00080290072) (w 0xe4004819910bd 0xa40138035031e 0xf7400340018002 0x5ac15340018002)) (q (w 0xe7404e80a104aa 0x2003c5770456 0xa2c5f04001821a 0x15440cb40098002) (w 0x88c04482d5042a 0x9e00080c1044e 0x9a014c0010135 0x1243ad402782de))) (q (q (w 0x9c00f40358002 0x88c11382830052 0x19d44b980010112 0x404985830e1a) (w 0x141d98854804f 0xe60b08a928053 0x42a013c3e7004d 0x2f4279404196a2)) (q (w 0x34c20a838b074e 0x15e311805a8093 0xdc433688f10091 0x5600a85530566) (w 0x7a024c0d30085 0x199a02dc06700de 0x22bc15882a915ea 0x1afc28d86750c4a)))))) (q (q (q (q (q (w 0x8345758bb30d92 0x28aa032c41513e6 0x411f405780ae 0x1be000830080cf) (w 0x90a039c0010481 0x411140838002 0x24600081468113 0xa2a049c00102a9)) (q (w 0x419640958002 0x26e0008978812f 0x6e204ec001060d 0x419740a18002) (w 0x2c60008330814b 0xd0205ac001066d 0x410840b98002 0x2fe000818a817b))) (q (q (w 0x86a060c0010399 0x41be40cb8002 0x3460008380819b 0xe7a075c0010709) (w 0x41d840f38002 0x40600083c281eb 0x8ca083c001069d 0x41e9410d8002)) (q (w 0x4460008286821f 0x8f208dc0010475 0x409641298002 0x4c6000822e825b) (w 0xbf200dc0010035 0x413c413b8002 0xe00080028283 0x9820a2c00104bd)))) (q (q (q (w 0x403f41478002 0x3e600080f880ff 0x48a077c00101dd 0x40a741238002) (w 0x55600081e2829f 0x89a09fc001027d 0x40a441578002 0x35600080d48293)) (q (w 0x82a0adc00104a1 0x406d41638002 0x52e000814a81b7 0xb020b3c001049d) (w 0x413641818002 0x600080e2830f 0xbea071c1a31121 0x216a0c5c18f0092))) (q (q (w 0xec425415982b2 0x54e0a988688077 0x66642d800d10bd 0x66e3b3800d0ed5) (w 0x67e436800d10d1 0x56a0d0c6751635 0x68e561815b82ae 0xf6c0138ac702b5)) (q (w 0x2f40498082834f 0x68e0d1857c8127 0x2a3c29e83350d95 0x2b416286a102ca) (w 0x19ac338859108d2 0xa6c4c381f714fa 0x1ea4056c517041a 0x6c0d1883310fe))))) (q (q (q (q (w 0x5960ad83ad034a 0x51406a8093027d 0x69402b40938aee 0x56c41981a7075a) (w 0x59444980930ece 0x67c3d481a31122 0x24e0d18165004e 0xa9420280bd1965)) (q (w 0x165c04985e308e6 0x5940d188911126 0x4567875c8127 0x70408182910a02) (w 0x15dc3aa820d0562 0x23c420883ad034a 0x1c2c47b8703115e 0x7f459287090d42))) (q (q (w 0x69c2bf870d0cea 0x2e440b940d582b6 0x56c00d881f10c6 0x7845ac8b5e8207) (w 0x2dc048810312ae 0x194c32b863101aa 0x22bc47b8b2503fa 0x1c2c33a864d11e2)) (q (w 0x15fc208870d0e06 0x69c1d681a50926 0xf643a540d582b6 0x3540ad820d1546) (w 0x5444db817281ab 0x18ec048820d08e2 0x2dc32986570c62 0x19344ac8b2503fa)))) (q (q (q (w 0x1c3438084110cea 0x69424980d50afe 0x2460ad81a7075a 0x2de2bb8c090001) (w 0x2b8c59381ff0561 0x66c20887ad0556 0x1c3433a8625016e 0x6940d381850afa)) (q (w 0x9c006815b075a 0x1fda048c0930122 0x2bd400b85ad05ba 0x19b44ac88af14ea) (w 0x1e240b082af0cd6 0x34408082910376 0x5143bc8001027e 0x1ea402b876701ea))) (q (q (w 0x15dc013819f082a 0x20cc0d383ad034a 0x24c10681651126 0x56c00d809110fe) (w 0xea000c3db07aa 0x63c06982fb1052 0x5e0008035004e 0x23dc0c98a67022d)) (q (w 0x9c14d89770e5a 0x403c803508aa 0x24e01382388123 0x66c049800d0221) (w 0x9c00b80910127 0x2ed200bc001006a 0x34c20a8131018e 0x5c2b581470632))))))) (q (q (q (q (q (q (w 0xd4013807908aa 0x34c53540178002 0x6c0138aa1048e 0x56c1068001006a) (w 0xd401380928123 0x5c1f580910002 0x20fc095884a802f 0x63c03e818a806b)) (q (w 0x21fc4b3818a80fb 0x261c337894f0afe 0x6c013829b006a 0x56c10680170002) (w 0xa7c57182e0806b 0x19bc45688af0c3e 0xe2c067866b0cda 0x20cc442809192e6))) (q (q (w 0xec0cc807d0016 0x5c0008027006a 0x286c41f403582b6 0x400d8027108a) (w 0x8344c3866b1182 0x2a840ac407d82b6 0x83403e804912ce 0x15e40ad80010536)) (q (w 0x33c057407d806a 0xe4c0da8a308127 0x210408a80d70126 0x205c423815b041a) (w 0x20fc067801b108a 0x4a4000818f002e 0x9c01a807d109e 0x17a03ec03507d6)))) (q (q (q (w 0x5c0d2881b00ae 0xd4000807d02b6 0x219440f809080bf 0x4024814302b6) (w 0x5c03e805f006a 0x1e7200bc03507d6 0x1e6a000c0170002 0x26d2013c027002e)) (q (w 0x34c01ac58b08a6 0x9c00b8a5880bf 0x5c0c6407d8002 0x4013807d00be) (w 0x1f400b8c0480bf 0x188402e8c808123 0x94c5e781611572 0x3440ed8405018e))) (q (q (w 0x124c03280150eda 0x51c2b5820d0112 0x9c04880d300fa 0x17c3d687970f4a) (w 0x5c00d87a302b6 0x1f400b818d0002 0x560a780668003 0x5400f80e10261)) (q (w 0x15dc04481570302 0x6e1e78420802f 0x6c013c32310b5 0x37c0d0870c8037) (w 0x15dc04488290afe 0x1740a2874a80bb 0x49403f405d9052 0x23dc386867516be))))) (q (q (q (q (w 0x11ba02fc57f0e16 0x116c03f87a1082a 0x15fc38188af00be 0x9a400d805d0002) (w 0x17e498876680bb 0x2743d481f11121 0x2cc3c4406582ae 0x17c060806500fb)) (q (w 0x400d805d10d2 0x58c00f401b804e 0x31c0834027821e 0x41c0a780aa80bb) (w 0x15a410c8181014a 0x5e40bf40658b7e 0x10c0ac885310ae 0x42bc80651036))) (q (q (w 0x19600d81ab0036 0x16fc5b980df020d 0x6c032809b0ad2 0x2441ef87608123) (w 0x194060801b000a 0x2b43cf40918002 0x218c432881f00ca 0x24600d80050122)) (q (w 0x24c442880c10eb5 0x6c2bc80650122 0x36c00f401b8002 0x21bc0918575030e) (w 0x9a032c001044a 0x55c0b5816f017a 0x401a8842804f 0x105402e88e2806b)))) (q (q (q (w 0x17622985bf0716 0x34c14083870d25 0x3a43624091988a 0x194a049c453040a) (w 0x2d2a04dc299052a 0x256c048409d8b26 0x1534460861f11ee 0x7f4335866f0ce6)) (q (w 0x114c051809d0ca6 0x4bc049809b0126 0x24e442883308a6 0x57204dc5451131) (w 0x2c94017409d816a 0x19d435586db11ee 0x148c39787290e5a 0x205c2018b550816))) (q (q (w 0x15ac0a3805d108e 0xd445a85330136 0x162c2bc801b08a6 0xd602a8766805f) (w 0x34c14e8047119d 0x4cc43b40558036 0xc202ec00110ea 0x2a4380809b80c6)) (q (w 0x55c1d6889105da 0x1af43738032814b 0x1cc413b83730cd6 0xce0ab845303ca) (w 0x7ac0fa8b29011d 0x1d1c203836f0236 0x27642408485023e 0x21fc03189970d7a)))))) (q (q (q (q (q (w 0x20cc44287890066 0x11c07980270296 0x55c02a80e7014a 0x2242df85eb08a6) (w 0xce00d83ad00ba 0x8a01ac3e90069 0x17cc04886851422 0x197c09e84b304b2)) (q (w 0x193445688c111ee 0x1c34380870b0c4a 0xeb402e883705da 0x8e229820d08be) (w 0x11c07980930f11 0x17ac01980350046 0x26a011c01b0b7e 0x2abc1d681570152))) (q (q (w 0x8c42585830e02 0x8e00d845301a6 0x1d7c03280cd0151 0xce000845310ea) (w 0x160c38188af15d9 0xd41f48766806b 0xce011801b0066 0x11e00084f510e9)) (q (w 0x9d40e4813710fd 0x55c3c480cb02d6 0x13e401a899d0112 0x6c2298033008e) (w 0x21d2019c0230b16 0x722023c001158a 0xd42df887f023a 0x114c023817d09f2)))) (q (q (q (w 0xce011801b0066 0x210a023cb831095 0x15600088750016 0x15427c8035008d) (w 0x6c22980230066 0x102019c3e70047 0x84c0ce4041817a 0x101c5f2804102d6)) (q (w 0x1af403a8481062a 0x1cc41b782e30e7a 0x52c0f280191756 0x63c229821903de) (w 0x210c0028a6b108e 0x8c2bc80490806 0x4019801b075a 0x51c3988a0a8033))) (q (q (w 0xeb402484030032 0x8c2bc801b08a6 0x7bc3e740198066 0x168c2f480230432) (w 0x6401785bf0032 0x21a200cc0230066 0x6400d8191035e 0x6c00c809e8047)) (q (w 0x2a0c01c8c748037 0x145c01189591182 0x224430800510c6 0x6c434856b028e) (w 0x2bb200dc0010032 0x2184011801b0e2a 0x60a00cc0010032 0x1c00f401b8002))))) (q (q (q (q (w 0x404e8066800f 0x17944be89488047 0x10a4331803e805f 0x228c28b848d0406) (w 0x1c0446089590e06 0xce2be87090d42 0x1a201cc3d50031 0x2732020c0191052)) (q (w 0x21d427c858b15c2 0xcc0938854808f 0x216c2be870d0cea 0xe442b88530086) (w 0x15600081570112 0x401c8853006a 0x94c14889cc80c7 0x145c11a8a8302c2))) (q (q (w 0x18c42d81590ad6 0x55c02a858b09f2 0x4044803910a6 0x10c487885a80ab) (w 0x10e01c8055041a 0x10c020802910b5 0x16fc01c8055041a 0x198c1ca85ee8053)) (q (w 0x80c019889f1422 0x1c0433a89591182 0x5dc0b4857d0e1a 0xeb428b857900ba) (w 0x55c09340338052 0xcc01880398112 0xc65628029075a 0xd4018801b0051)))) (q (q (q (w 0xf8400c401b8062 0xa400d80d31096 0xa400d80468053 0xfac00c401b8002) (w 0x5b43b540198036 0x62200dc0190eb6 0x42014c45105ca 0x5405a885f03b2)) (q (w 0x640ab8089002e 0x2fc4e2401b8036 0x5bc0658031803e 0x1dac2b8825302d6) (w 0x2240ab80151812 0x8dc09840338032 0x54019800301ba 0x640ab80890746))) (q (q (w 0xc005803a8007 0x425884910036 0x101412940038032 0x217c0a580270ae2) (w 0x640ab8089010e 0xa4c277803e8037 0x209439281bf0672 0x19c09a8b07093e)) (q (w 0x6c0b4807f0d4e 0x228c45689590406 0x1c3438187010cea 0x46402e848d0afa) (w 0x2240ab80170006 0x2241528052802f 0x19a00dc57102ae 0x9e0ab8089007a)))))))) (q (q (q (q (q (q (w 0xc2019c0190746 0x2e412940318ae2 0x6c065803102de 0x5c2d180330ae2) (w 0x2242588491002a 0x1a00bc00102ae 0x640c081570652 0x17d416c8652800f)) (q (w 0x29c59380070042 0x80c0598045020a 0x18944518959038e 0x1c0c380885f0cea) (w 0x15fc246800b0e1a 0x34446883b10f2 0x6400180170076 0x53404140038002))) (q (q (w 0x94c02584050292 0x32c018816f04ae 0x15c40ab8089002a 0xc0e140078036) (w 0x53c52880108017 0x6444981570292 0x43403e800a8023 0x6c0cc81570022)) (q (w 0xc44980070076 0x400c84b10922 0xfb418881208017 0x21403b80ed00da) (w 0x7140e880fd064a 0x434041814101d6 0xa8c0b78149003e 0x1de4037810102aa)))) (q (q (q (w 0x224c00d857102ae 0xc3401b40118032 0x55412281d100da 0x58c038857100de) (w 0x234a00ac14f02ae 0xe2c00a80c7175a 0x2843c484230f52 0x1d9c0ab801102c6)) (q (w 0xec00580d30036 0x12440018893000e 0x4600080190962 0x55c0aa81490219) (w 0x322c05d40158036 0x19b433888af0d42 0x1c1c06984f9055e 0x6ec0a4819503f6))) (q (q (w 0x1ac1298291080a 0x20cc0ab808902de 0x21d400580d30ae2 0x124444980070076) (w 0x400c80030962 0x1014077810a8017 0x43407c80990292 0x28400a800b003e)) (q (w 0xc0ab88930036 0xec008807d0032 0x12440018893000e 0x2e00080190962) (w 0x2c0a7810d00f9 0x1c01d81570036 0x12c424880031126 0xe00080190022))))) (q (q (q (q (w 0x124444180070019 0xc01c80010032 0x10140a480828017 0x21fc0b889971126) (w 0xc00581570112 0x85c0cb40118032 0x265c20281490022 0x224c43f857102e2)) (q (w 0xc04481570016 0x50c3d040038032 0x4600c80268017 0x28404b810f02cd) (w 0x5600d80030432 0x1b3c4ef802b0939 0xa421b85ad0e36 0x57c00a877b0186))) (q (q (w 0x123427c83db107e 0x213442288471086 0x12440088129000e 0x5e0008003000a) (w 0x7bc01285e90161 0x6e00c800307b6 0x43b0813b0ebd 0xfc40248aa9003f)) (q (w 0x5409480c307b6 0x5c23d83a30036 0xc00282190112 0x2e000800a8043) (w 0x1e0a012c0890275 0x8400580250166 0xf6c1f88049003e 0x30c0448219000a)))) (q (q (q (w 0x11ec00d8129002a 0x5e00b83a30006 0x1244008800711a9 0x400b8003000a) (w 0x21b41f58002800f 0x18f2008c019002e 0x5400383f107d6 0xe00b80030022)) (q (w 0x277c44f802b1799 0x2924098400789f2 0xc2b880890046 0x5656280028023) (w 0x541844017919e 0xf3c428401b8032 0x7e00180010182 0x2244008c1470021))) (q (q (w 0x7c1d6801501ce 0x3c2010c0170036 0xe1c08982ef188a 0x28c315861f11ee) (w 0xac4335866f0ce6 0xc0678455041a 0x18840f488a88047 0x9e00180cf005e)) (q (w 0xa4412d804d01c9 0x1b7425d82b102c2 0x1ac435682e30cea 0x16c1db80c9062a) (w 0x27141c483970752 0x1234248817b025a 0xeb4073820d0962 0x4a42b880890b2e)))))) (q (q (q (q (q (w 0xa02014c0010006 0x44c5fc82ef07fa 0x19ac339862b11ee 0x115410682b10046) (w 0x232011c003019e 0x96c0d980511912 0xc74190838301fe 0x14440078a49005a)) (q (w 0x7540e7810902ba 0x254221800900e6 0x2600080030112 0x144042804f04b5) (w 0xbfc18580811116 0x4c5dd8649061a 0x3e2b88089003a 0x1cc24c81cf0215))) (q (q (w 0x14a407d80bd04fe 0xc3c16880f70732 0x224137800f0642 0x15c4004811f0252) (w 0x5d4644400f8b2e 0x22c524807b04b6 0x3dc1b4820f0102 0x22418e852706fe)) (q (w 0x3c001811f0ae2 0xa44004802700b2 0x1d1c014887f0046 0x83422a80cf078e) (w 0x15c42cb83ad01ce 0x20cc43a888510d2 0x5400f80210252 0x400180170036)))) (q (q (q (w 0x5401081290f52 0x1c06c40098036 0x4f432f8b5d018a 0x191c30f86a111ee) (w 0x19cc45689591146 0x19ac336866f0ce2 0xc27c80c102be 0x20cc003c9730002)) (q (w 0x54106888510ea 0x400180170012 0x39c06083ad0022 0x4001801b002e) (w 0x1409c8862801f 0x3c430881f10d2 0x40018009002a 0x2b14449400987c2))) (q (q (w 0xea007c0030032 0x64004884f0252 0x44003884c8023 0x211c00b820d1082) (w 0xc00488171086 0x2401d83eb0002 0x3040a940078032 0x2600180010032)) (q (w 0x281c29f85030d35 0xe8c003401189f2 0x34004805e8027 0x1afa004c013001e) (w 0x1ea400acbf915e2 0x34c20a800d10ea 0x240098001000e 0x4c007800d10d2))))) (q (q (q (q (w 0xcaa00bc3d50013 0x4200dc00300c2 0x228c45786a10d4e 0x19ac3368671115a) (w 0xc106801b12e6 0x29b43b387a90023 0x11ec4198875110a 0x4006818b0332)) (q (w 0x5c00c80070026 0x1daa004c009001e 0xeb443680c107be 0x6400080030012) (w 0x81a006c00907d6 0x30414e875f03ce 0xc1ef8129075a 0x38a007c0010026))) (q (q (w 0x218440f88630272 0x4a42bc8005001e 0x3400480010006 0x4c2006c00907ae) (w 0x15ac3d08bad018e 0x15e4498838b04ce 0x240068049082a 0x24c2007c001000e)) (q (w 0x12420a8579002a 0x1c0078009001a 0x105413380248027 0x1c004800d0092) (w 0x15e449882b5001e 0x2c3af400f8012 0x3c006886110a6 0x92000c0070002)))) (q (q (w 0x340248415028e 0x1e7a005c0070012 0x207c03c88510022 0x124000800b10ca) (w 0x60038009001a 0x2400280130f45 0x1d8402b87a28017 0x209c431825d0016)) (q (w 0x242bc80050002 0x22000c0070006 0x107d6 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h10 h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4037,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u56 (R u32 Z1191 32) 56),(R u101 Z2313 101),Z3331⟩,⟨⟨(R Z298 u69 69),Z4152,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1532,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3641⟩,⟨Z671,(R u100 Z1848 100),(R u56 Z2768 56),Z3858⟩,⟨(R Z1010 u28 28),Z2046,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3953⟩⟩,⟨⟨⟨Z35,Z4086,Z35,Z35⟩,(R Z1256 u27 27),Z2347,Z3436⟩,⟨(R Z455 u74 74),(R Z1579 u27 27),(R (R Z2567 u52 52) u58 58),Z3708⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1891 101),Z2823,Z3879⟩,⟨(R u21 Z1046 21),Z2112,Z3155,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4115,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1339 u74 74) u122 122),Z2373,Z3506⟩,⟨(R u10 Z479 10),(R u101 (R u65 Z1698 65) 101),Z2636,Z3760⟩,⟨Z903,(R u101 Z1935 101),(R u57 Z2923 57),Z3909⟩,⟨(R u21 Z1083 21),(R u108 Z2201 108),Z3231,Z3996⟩⟩,⟨⟨⟨Z158,Z4133,Z158,Z158⟩,(R u91 Z1424 91),Z2398,Z3564⟩,⟨(R u91 Z554 91),Z1763,(R u100 Z2693 100),Z3792⟩,⟨Z936,(R u101 Z1995 101),(R u121 Z2944 121),Z3933⟩,⟨(R u21 Z1140 21),(R u108 (R u100 Z2260 100) 108),Z3291,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4042,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u56 (R u32 Z1197 32) 56),Z2330,Z3341⟩,⟨⟨Z400,Z4158,Z400,Z400⟩,Z1544,Z2485,Z3647⟩,⟨(R Z722 u74 74),(R u100 Z1854 100),Z2796,Z3862⟩,⟨(R (R Z1015 u28 28) u52 52),Z2064,Z3105,Z3958⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4090,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u121 (R u91 Z1274 91) 121),Z2353,Z3449⟩,⟨(R u10 Z465 10),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R Z2589 u122 122),Z3718⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),Z2850,Z3883⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 Z2145 108),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z1375 91),Z2382,Z3512⟩,⟨Z513,Z1729,Z2644,Z3764⟩,⟨Z920,(R u101 Z1941 101),(R u57 Z2927 57),Z3918⟩,⟨(R u85 Z1106 85),Z2214,(R (R Z3236 u59 59) u64 64),Z4000⟩⟩,⟨⟨⟨Z175,Z4138,Z175,Z175⟩,Z1434,Z2402,Z3613⟩,⟨(R u10 Z567 10),(R Z1787 u36 36),(R u37 (R u21 Z2716 21) 37),Z3823⟩,⟨(R Z962 u27 27),(R u101 Z1999 101),(R u121 Z3028 121),Z3938⟩,⟨(R u85 Z1156 85),(R u108 (R u100 Z2264 100) 108),(R (R Z3314 u96 96) u120 120),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4047,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2336,Z3412⟩,⟨⟨Z405,Z4165,Z405,Z405⟩,Z1553,Z2537,Z3663⟩,⟨(R Z746 u16 16),(R u108 (R u100 Z1861 100) 108),(R Z2802 u120 120),Z3868⟩,⟨Z1023,(R u57 Z2076 57),(R u57 Z3117 57),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u10 Z1296 10),Z2359,Z3491⟩,⟨(R u10 Z471 10),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2594,Z3724⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1906 37),(R u56 Z2862 56),Z3895⟩,⟨(R u85 Z1065 85),Z2185,Z3198,Z3982⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1388 91),Z2387,Z3519⟩,⟨Z521,(R u100 Z1749 100),(R u100 Z2676 100),Z3780⟩,⟨Z924,(R u37 Z1960 37),(R u121 Z2936 121),Z3922⟩,⟨(R u85 Z1110 85),(R u108 Z2252 108),Z3246,Z4004⟩⟩,⟨⟨⟨Z181,Z4142,Z181,Z181⟩,(R u21 Z1458 21),Z2414,Z3617⟩,⟨Z622,(R u100 Z1798 100),(R u101 (R u85 Z2742 85) 101),Z3828⟩,⟨(R u91 Z971 91),(R u56 Z2019 56),(R u121 (R u91 Z3038 91) 121),Z3942⟩,⟨(R u85 Z1167 85),(R u108 (R u100 Z2269 100) 108),Z3318,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1232 u96 96) u120 120),Z2343,Z3427⟩,⟨(R u65 Z443 65),(R u32 Z1562 32),Z2560,Z3670⟩,⟨Z814,(R u37 Z1880 37),(R u56 Z2812 56),Z3875⟩,⟨Z1038,(R u121 Z2100 121),(R u121 Z3137 121),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,Z1325,Z2367,Z3500⟩,⟨(R u10 Z475 10),(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u52 52) u59 59),Z3752⟩,⟨Z896,(R u37 Z1911 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3901⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2194 u44 44) u59 59),(R Z3207 u122 122),Z3990⟩⟩,⟨⟨⟨Z141,Z4128,Z141,Z141⟩,(R u91 Z1392 91),Z2391,Z3525⟩,⟨(R Z538 u27 27),(R u100 Z1754 100),(R u100 Z2683 100),Z3786⟩,⟨Z929,(R u37 Z1971 37),(R u121 Z2940 121),Z3929⟩,⟨Z1129,(R u108 Z2256 108),Z3260,Z4011⟩⟩,⟨⟨⟨Z284,Z4147,Z284,Z284⟩,(R u85 Z1487 85),(R Z2430 u79 79),Z3632⟩,⟨Z654,Z1808,(R u56 Z2764 56),Z3833⟩,⟨Z985,(R u56 Z2031 56),Z3052,Z3948⟩,⟨(R u85 Z1171 85),(R u37 Z2281 37),Z3323,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4039,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u56 Z1192 56),(R u101 Z2320 101),Z3333⟩,⟨⟨Z333,Z4153,Z333,Z333⟩,Z1533,(R (R Z2459 u16 16) u64 64),Z3642⟩,⟨(R u10 Z678 10),(R u108 (R u100 Z1849 100) 108),Z2770,Z3859⟩,⟨(R (R Z1011 u28 28) u52 52),(R u100 Z2050 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3954⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4087,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u121 (R u91 Z1265 91) 121),Z2348,Z3437⟩,⟨(R u10 Z460 10),(R u91 Z1592 91),Z2574,Z3710⟩,⟨Z830,(R u101 Z1894 101),Z2824,Z3880⟩,⟨(R u21 Z1048 21),Z2117,Z3158,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4116,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1340 u74 74) u122 122),Z2374,Z3508⟩,⟨(R u10 Z480 10),(R u101 (R u65 Z1703 65) 101),Z2639,Z3761⟩,⟨Z904,(R u101 Z1936 101),(R u57 Z2924 57),Z3911⟩,⟨(R u85 Z1103 85),(R u108 Z2203 108),(R (R Z3232 u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4134,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u91 Z1428 91),Z2399,Z3570⟩,⟨(R u91 Z558 91),Z1765,(R Z2695 u120 120),Z3816⟩,⟨Z943,(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122),Z3934⟩,⟨(R u21 Z1141 21),(R u108 Z2261 108),Z3293,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u56 Z1198 56),Z2332,Z3351⟩,⟨⟨Z401,Z4159,Z401,Z401⟩,Z1545,Z2488,Z3649⟩,⟨(R Z723 u74 74),(R u108 (R u100 Z1855 100) 108),Z2797,Z3863⟩,⟨Z1017,(R u57 Z2067 57),(R u57 Z3106 57),Z3959⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4091,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2354,Z3460⟩,⟨(R u10 Z466 10),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2591 u122 122),Z3719⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1901 101),Z2852,Z3884⟩,⟨(R u85 Z1060 85),(R (R Z2168 u74 74) u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4121,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1379 91),Z2383,Z3514⟩,⟨Z516,Z1732,Z2645,Z3775⟩,⟨Z921,Z1957,(R u57 Z2928 57),(R Z3919 u79 79)⟩,⟨(R u85 Z1107 85),Z2222,Z3239,Z4001⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4139,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1435,Z2404,Z3614⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1788 u36 36),(R u37 (R u21 Z2719 21) 37),Z3825⟩,⟨(R u91 Z967 91),(R u101 Z2000 101),(R u121 (R u91 Z3029 91) 121),Z3939⟩,⟨(R u85 Z1157 85),(R u108 (R u100 Z2266 100) 108),(R (R Z3315 u96 96) u120 120),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1214,Z2340,Z3417⟩,⟨⟨Z406,Z4166,Z406,Z406⟩,(R u32 Z1556 32),Z2541,Z3665⟩,⟨(R Z747 u16 16),(R u108 (R u100 Z1864 100) 108),(R Z2803 u120 120),Z3870⟩,⟨Z1029,(R u57 Z2080 57),(R u57 Z3118 57),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4097,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2361,Z3493⟩,⟨(R u10 Z472 10),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2610,Z3742⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1907 37),(R u56 Z2863 56),(R Z3897 u79 79)⟩,⟨(R u85 Z1066 85),Z2188,Z3204,Z3983⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4125,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u91 Z1389 91),Z2388,Z3521⟩,⟨Z525,(R u100 Z1750 100),Z2677,Z3782⟩,⟨Z925,(R u37 Z1961 37),(R u121 Z2937 121),Z3923⟩,⟨(R u85 Z1111 85),(R u108 Z2253 108),Z3257,Z4006⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4143,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1462 21),Z2416,Z3618⟩,⟨(R Z643 u5 5),(R u100 Z1799 100),(R u101 (R u85 Z2745 85) 101),Z3829⟩,⟨Z972,(R u56 Z2025 56),(R u121 Z3039 121),Z3943⟩,⟨(R u85 Z1168 85),(R u108 Z2272 108),Z3319,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1235,Z2344,Z3430⟩,⟨(R u65 Z447 65),(R u32 Z1563 32),(R (R Z2562 u52 52) u58 58),Z3689⟩,⟨Z816,(R u37 (R Z1888 u5 5) 37),(R u56 Z2813 56),Z3876⟩,⟨Z1039,(R u121 Z2102 121),(R u121 Z3138 121),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4101,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1336 u122 122),Z2369,Z3501⟩,⟨(R u10 Z476 10),(R u37 (R u1 Z1677 1) 37),(R (R Z2618 u52 52) u59 59),Z3756⟩,⟨Z898,(R u37 Z1913 37),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3905⟩,⟨Z1076,(R (R Z2195 u44 44) u59 59),(R Z3209 u122 122),Z3991⟩⟩,⟨⟨⟨Z146,Z4130,Z146,Z146⟩,(R u91 Z1393 91),Z2392,Z3557⟩,⟨(R u91 Z541 91),Z1755,(R u100 Z2687 100),Z3787⟩,⟨Z930,(R u37 Z1972 37),(R u121 Z2941 121),Z3930⟩,⟨(R u21 Z1130 21),(R u108 (R u100 Z2257 100) 108),Z3261,Z4012⟩⟩,⟨⟨⟨Z285,Z4148,Z285,Z285⟩,(R u85 Z1490 85),Z2435,Z3633⟩,⟨(R (R Z666 u69 69) u79 79),Z1810,(R u56 Z2765 56),Z3835⟩,⟨Z989,(R Z2033 u36 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3950⟩,⟨Z1182,(R u37 Z2284 37),Z3325,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4040,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1193 32),Z2325,Z3337⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4156,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1536,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3644⟩,⟨(R u10 Z689 10),(R u108 (R u100 Z1852 100) 108),Z2771,Z3860⟩,⟨(R (R Z1013 u28 28) u52 52),Z2052,Z3085,Z3955⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4088,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1268 121),Z2349,Z3439⟩,⟨(R u10 Z462 10),(R u91 Z1597 91),Z2586,Z3715⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),Z2832,Z3881⟩,⟨(R u21 Z1052 21),(R u10 Z2135 10),Z3166,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u91 Z1369 91),Z2375,Z3509⟩,⟨(R u10 Z484 10),(R u101 (R u65 Z1704 65) 101),Z2641,Z3762⟩,⟨Z906,(R u101 Z1937 101),(R u57 Z2925 57),Z3912⟩,⟨(R u85 Z1104 85),(R u108 Z2204 108),(R (R Z3233 u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4135,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u91 Z1429 91),Z2400,Z3608⟩,⟨(R Z560 u79 79),Z1782,Z2700,Z3817⟩,⟨Z946,(R u101 Z1997 101),(R u121 Z3026 121),Z3935⟩,⟨(R u21 Z1142 21),(R u108 Z2262 108),Z3296,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u56 (R u32 Z1200 32) 56),Z2333,Z3352⟩,⟨⟨Z402,Z4160,Z402,Z402⟩,Z1546,(R u57 Z2490 57),Z3651⟩,⟨Z743,(R u108 (R u100 Z1858 100) 108),Z2798,Z3864⟩,⟨Z1019,(R u57 Z2070 57),(R u57 Z3111 57),Z3960⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1280 121),Z2356,Z3467⟩,⟨(R u10 Z469 10),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R Z2592 u122 122),Z3721⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R Z1904 u69 69) 101),(R Z2855 u120 120),Z3885⟩,⟨(R u85 Z1061 85),Z2170,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1381 91),Z2385,Z3515⟩,⟨Z517,(R Z1734 u36 36),Z2646,Z3776⟩,⟨Z922,Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3920⟩,⟨(R u85 Z1108 85),(R u108 Z2250 108),Z3242,Z4002⟩⟩,⟨⟨⟨Z179,Z4140,Z179,Z179⟩,(R Z1446 u96 96),Z2406,Z3615⟩,⟨(R Z612 u74 74),(R u100 Z1796 100),(R u37 (R u21 Z2720 21) 37),Z3826⟩,⟨Z969,Z2009,(R u121 Z3036 121),(R Z3940 u79 79)⟩,⟨(R u85 Z1159 85),(R u108 (R u100 Z2267 100) 108),(R (R Z3316 u96 96) u120 120),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1220,Z2341,Z3424⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4167,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u32 Z1557 32),Z2547,Z3666⟩,⟨(R Z748 u16 16),(R u100 Z1867 100),Z2806,Z3873⟩,⟨Z1036,(R u121 Z2093 121),Z3129,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4098,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1316,Z2362,Z3495⟩,⟨(R u10 Z473 10),Z1659,Z2613,Z3746⟩,⟨Z883,(R u37 Z1908 37),(R u56 Z2869 56),Z3899⟩,⟨(R u85 Z1068 85),(R (R Z2191 u44 44) u59 59),(R Z3205 u122 122),Z3984⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1390 91),Z2389,Z3522⟩,⟨Z530,(R u100 Z1752 100),(R u100 Z2681 100),Z3783⟩,⟨Z927,(R u37 Z1969 37),(R u121 Z2938 121),Z3926⟩,⟨(R u85 Z1112 85),(R u108 (R u100 Z2254 100) 108),Z3258,Z4007⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4145,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1475 85),Z2420,Z3619⟩,⟨Z650,(R u100 Z1800 100),(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨(R u91 Z980 91),Z2026,(R u121 (R u91 Z3040 91) 121),Z3944⟩,⟨(R u85 Z1169 85),Z2276,Z3321,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1242 57),Z2345,Z3432⟩,⟨(R u65 Z449 65),Z1569,(R (R Z2563 u52 52) u58 58),Z3690⟩,⟨Z818,(R u101 Z1889 101),(R u56 Z2814 56),Z3877⟩,⟨Z1040,(R u121 Z2106 121),(R u121 Z3143 121),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4102,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1337 u74 74) u122 122),Z2371,Z3503⟩,⟨(R u10 Z477 10),(R u37 (R u1 Z1678 1) 37),(R (R Z2619 u52 52) u59 59),Z3758⟩,⟨Z899,(R u101 Z1933 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3907⟩,⟨(R u21 Z1077 21),(R u108 Z2198 108),(R Z3210 u122 122),Z3992⟩⟩,⟨⟨⟨Z149,Z4131,Z149,Z149⟩,(R u91 Z1422 91),Z2394,Z3559⟩,⟨(R u91 Z546 91),Z1757,Z2688,Z3789⟩,⟨Z932,(R u101 Z1986 101),(R u121 Z2942 121),Z3931⟩,⟨(R u21 Z1131 21),(R u108 (R u100 Z2258 100) 108),Z3262,Z4013⟩⟩,⟨⟨⟨Z287,Z4149,Z287,Z287⟩,(R u85 Z1493 85),Z2437,Z3635⟩,⟨(R (R Z668 u69 69) u79 79),Z1811,(R u56 Z2766 56),Z3840⟩,⟨Z990,(R u100 Z2042 100),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3951⟩,⟨(R u32 Z1187 32),(R u37 Z2285 37),Z3327,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4041,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u56 Z1195 56),Z2329,Z3339⟩,⟨⟨(R Z379 u16 16),Z4157,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1543,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3645⟩,⟨Z699,(R u108 (R u100 Z1853 100) 108),Z2778,Z3861⟩,⟨(R (R Z1014 u28 28) u52 52),(R u100 Z2055 100),(R Z3100 u122 122),Z3956⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4089,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u121 Z1271 121),Z2351,Z3447⟩,⟨(R u10 Z463 10),(R (R Z1603 u79 79) u96 96),(R Z2588 u122 122),Z3716⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),Z2849,Z3882⟩,⟨(R u21 Z1057 21),(R (R Z2138 u44 44) u58 58),(R (R Z3179 u58 58) u64 64),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z1372 91),Z2376,Z3510⟩,⟨Z512,Z1712,Z2642,Z3763⟩,⟨Z908,(R u101 Z1939 101),(R u57 Z2926 57),Z3915⟩,⟨(R u85 Z1105 85),Z2209,(R (R Z3234 u59 59) u64 64),Z3999⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4136,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u91 Z1430 91),Z2401,Z3610⟩,⟨Z565,Z1785,(R u37 (R u21 Z2710 21) 37),Z3820⟩,⟨(R Z957 u27 27),(R u101 Z1998 101),(R u121 Z3027 121),Z3937⟩,⟨(R u21 Z1144 21),(R u108 (R u100 Z2263 100) 108),Z3302,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u56 Z1201 56),Z2335,Z3395⟩,⟨⟨Z404,Z4161,Z404,Z404⟩,(R Z1550 u96 96),(R u121 Z2516 121),Z3661⟩,⟨(R Z745 u16 16),(R u108 (R u100 Z1859 100) 108),Z2799,Z3866⟩,⟨Z1020,(R u57 Z2074 57),(R u57 Z3112 57),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4093,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1288,Z2358,Z3489⟩,⟨(R u10 Z470 10),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z2593 u122 122),Z3722⟩,⟨(R u85 (R u65 Z868 65) 85),Z1905,(R Z2856 u120 120),Z3886⟩,⟨(R u85 Z1062 85),Z2181,Z3188,Z3981⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4123,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1384 91),Z2386,Z3517⟩,⟨Z519,(R Z1735 u36 36),Z2675,Z3778⟩,⟨Z923,(R u37 Z1959 37),(R u121 Z2935 121),Z3921⟩,⟨(R u85 Z1109 85),(R u108 (R u100 Z2251 100) 108),Z3245,Z4003⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4141,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1447,Z2411,Z3616⟩,⟨Z618,(R u100 Z1797 100),(R u101 (R u85 Z2736 85) 101),Z3827⟩,⟨(R u91 Z970 91),Z2011,(R u121 Z3037 121),Z3941⟩,⟨(R u85 Z1166 85),(R u108 Z2268 108),Z3317,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1230 u96 96) u120 120),Z2342,Z3425⟩,⟨(R u10 (R u1 Z414 1) 10),(R u32 Z1561 32),Z2548,Z3668⟩,⟨(R Z749 u16 16),(R u37 Z1879 37),(R u56 Z2811 56),Z3874⟩,⟨Z1037,(R u121 Z2096 121),(R u121 Z3132 121),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4099,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1319,Z2365,Z3496⟩,⟨(R u10 Z474 10),(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u52 52) u59 59),Z3747⟩,⟨Z894,(R u37 Z1910 37),(R u56 Z2875 56),Z3900⟩,⟨(R u85 Z1073 85),(R (R Z2193 u44 44) u59 59),(R Z3206 u122 122),Z3989⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4127,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1391 91),Z2390,Z3524⟩,⟨(R Z533 u27 27),(R u100 Z1753 100),Z2682,Z3784⟩,⟨Z928,(R u37 Z1970 37),(R u121 Z2939 121),Z3927⟩,⟨Z1128,(R u108 Z2255 108),Z3259,Z4008⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4146,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1482 85),Z2425,Z3620⟩,⟨Z651,(R u100 Z1801 100),Z2753,Z3832⟩,⟨(R u91 Z982 91),(R u56 Z2027 56),(R u121 (R u91 Z3041 91) 121),Z3947⟩,⟨(R u85 Z1170 85),(R u37 Z2278 37),Z3322,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4085,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1245 57),Z2346,Z3434⟩,⟨(R u65 Z450 65),Z1573,(R (R Z2565 u52 52) u58 58),Z3696⟩,⟨(R (R Z826 u79 79) u96 96),(R u101 Z1890 101),(R u56 Z2815 56),Z3878⟩,⟨Z1041,(R u121 Z2109 121),(R u121 Z3144 121),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4114,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1338 u74 74) u122 122),Z2372,Z3505⟩,⟨(R u10 Z478 10),(R u101 (R u65 Z1692 65) 101),Z2630,Z3759⟩,⟨Z901,(R u101 Z1934 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3908⟩,⟨(R u21 Z1080 21),(R u108 Z2200 108),Z3211,Z3995⟩⟩,⟨⟨⟨Z155,Z4132,Z155,Z155⟩,(R u91 Z1423 91),Z2395,Z3560⟩,⟨(R u91 Z548 91),Z1758,(R u100 Z2689 100),Z3791⟩,⟨Z934,(R u101 Z1987 101),(R u121 Z2943 121),Z3932⟩,⟨(R u21 Z1133 21),(R u108 Z2259 108),Z3263,Z4014⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,Z1496,(R (R Z2456 u44 44) u64 64),Z3639⟩,⟨(R (R Z670 u69 69) u79 79),(R u108 (R u100 Z1846 100) 108),(R u56 Z2767 56),Z3854⟩,⟨Z1001,(R u100 Z2044 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3952⟩,⟨(R u56 Z1189 56),(R u37 Z2290 37),Z3328,Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
