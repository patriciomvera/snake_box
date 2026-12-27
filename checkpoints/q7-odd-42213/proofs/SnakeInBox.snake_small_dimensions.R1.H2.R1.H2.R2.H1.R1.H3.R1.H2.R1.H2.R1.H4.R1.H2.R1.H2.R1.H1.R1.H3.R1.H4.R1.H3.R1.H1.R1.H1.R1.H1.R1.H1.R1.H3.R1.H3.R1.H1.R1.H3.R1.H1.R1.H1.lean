import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2753252 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819243183) (lf 53332555816989) (lf 3506485)) (node (lf 1543675923) (lf 8254873627) (lf 1603340847750594596) (lf 3211631)) (node (lf 10537361555) (lf 6912925767) (lf 132507192058031) (lf 1490998)) (node (lf 30239321546759) (lf 132505178579089) (lf 1711436586065559612) (lf 30239321546759))) (node (node (lf 13221568645) (lf 3288670225) (lf 121510733455517) (lf 3227973)) (node (lf 10182981046450943836164) (lf 8389107765) (lf 128108608413863) (lf 3219847)) (node (lf 10805797015) (lf 180325276237832) (lf 141303419314353) (lf 126459138850916)) (node (lf 819750800968704134) (lf 1531274456545771588) (lf 17248952545) (lf 819750800968704134))) (node (node (lf 11208351879) (lf 12148170899) (lf 1576312102422495310) (lf 3490133)) (node (lf 47832446984211) (lf 1564735) (lf 132506789388457) (lf 131951059927056)) (node (lf 1319057) (lf 14832738501) (lf 2056419) (lf 1319057)) (node (lf 1044931881915957412) (lf 52232641372183) (lf 3178761) (lf 1044931881915957412))) (node (node (lf 1155085) (lf 99517749035156) (lf 1585320401323032608) (lf 3539297)) (node (lf 14429642887) (lf 5704884293) (lf 139104396091621) (lf 125355600674856)) (node (lf 10773348927599370608644) (lf 16040845519) (lf 17181884648) (lf 10773348927599370608644)) (node (lf 11879686309) (lf 15101272279) (lf 3309863) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 53332555767885) (lf 3473719)) (node (lf 12013756563) (lf 12819325083) (lf 128108474179749) (lf 3408241)) (node (lf 1286173) (lf 56630687883271) (lf 131407076245678) (lf 138552693194836)) (node (lf 56628540137479) (lf 6107603027) (lf 141304224768221) (lf 56628540137479))) (node (node (lf 11074183301) (lf 132503030849705) (lf 123709890928797) (lf 3457353)) (node (lf 99516339626131) (lf 33538661785629) (lf 9076870068535266394278) (lf 3416479)) (node (lf 999887088542466190) (lf 1794253) (lf 9445818463007429755056) (lf 131956831289446)) (node (lf 1384489) (lf 1531274456545656852) (lf 3195139) (lf 1384489))) (node (node (lf 13356032135) (lf 1482805) (lf 15101321431) (lf 3473751)) (node (lf 12282159251) (lf 12819325111) (lf 1941613) (lf 98966515908636)) (node (lf 123705863938193) (lf 1695823) (lf 1859763) (lf 123705863938193)) (node (lf 163831125229612) (lf 1540282755446259734) (lf 3293467) (lf 163831125229612))) (node (node (lf 112710479126669) (lf 34638307581975) (lf 8302034753247350751392) (lf 3424613)) (node (lf 14563942551) (lf 5704818693) (lf 139104396091565) (lf 116560312827956)) (node (lf 125906229469349) (lf 7583965263) (lf 2056315) (lf 125906229469349)) (node (lf 11611185293) (lf 1777877) (lf 3457321) (lf 11611185293)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 53332555702301) (lf 3350935)) (node (lf 29139004465171) (lf 9224227824150620029082) (lf 1044961022799544484) (lf 3506545)) (node (lf 85837127663781805736230924) (lf 117661570228358) (lf 13577312605488510795824) (lf 126458199326806)) (node (lf 100617059377319) (lf 14430150867) (lf 1153060609606910172) (lf 100617059377319))) (node (node (lf 1543577607) (lf 1466419) (lf 121510330736797) (lf 3195211)) (node (lf 14295474325) (lf 103916399665309) (lf 9076870067985174806694) (lf 3539325)) (node (lf 1318945) (lf 5436448837) (lf 811091) (lf 1966192)) (node (lf 1333088032240467976) (lf 119311307415701) (lf 3326211) (lf 1333088032240467976))) (node (node (lf 2751537157) (lf 1387141674136125476) (lf 1008928926708973774) (lf 3244383)) (node (lf 1761431) (lf 4228358177) (lf 68727060930637) (lf 123155772080156)) (node (lf 55528357437477) (lf 7449731143) (lf 2023639) (lf 55528357437477)) (node (lf 12483674284) (lf 9076798002144061571222) (lf 3522845) (lf 12483674284))) (node (node (lf 11745239183) (lf 105015642841255) (lf 1859683) (lf 3359079)) (node (lf 14563942537) (lf 125908377247941) (lf 1135039063399170220) (lf 1474612)) (node (lf 125905692565637) (lf 53331750395921) (lf 16980599003) (lf 125905692565637)) (node (lf 15906218125) (lf 8255135771) (lf 3195179) (lf 15906218125)))) (node (node (node (lf 4630683653) (lf 3288703017) (lf 68725718556701) (lf 3473729)) (node (lf 46731190509573) (lf 8389107771) (lf 1612349146651181126) (lf 3424627)) (node (lf 8117288054694580748428) (lf 180325276237892) (lf 141303419363565) (lf 125359358771296)) (node (lf 127005875314855) (lf 14430134419) (lf 1153060608667254972) (lf 127005875314855))) (node (node (lf 4764917767) (lf 3959873587) (lf 1826911) (lf 3375445)) (node (lf 99516339626117) (lf 139100905971885) (lf 16175145191) (lf 100065222246416)) (node (lf 6509830161) (lf 14027432133) (lf 2056439) (lf 6509830161)) (node (lf 128104447402149) (lf 972894631594852500) (lf 3482023) (lf 128104447402149))) (node (node (lf 11342520455) (lf 1387141674136010772) (lf 53332689952801) (lf 3440993)) (node (lf 12282159251) (lf 1441185969645944864) (lf 68726792429613) (lf 138548935098396)) (node (lf 55528894341157) (lf 16040730831) (lf 16577650871) (lf 55528894341157)) (node (lf 7315267629) (lf 123709622509781) (lf 3309861) (lf 7315267629))) (node (node (lf 7674566190327676371080) (lf 1107989974220161174) (lf 1876069) (lf 3178861)) (node (lf 118757323341960) (lf 125358017388676) (lf 62129856897071) (lf 125356540198966)) (node (lf 1026919682362613892) (lf 62128917192721) (lf 68727732019293) (lf 1026919682362613892)) (node (lf 4228243495) (lf 9224371956933029675162) (lf 3375413) (lf 4228243495))))) (node (node (node (node (lf 141838207991812) (lf 16040468655) (lf 68725718605909) (lf 3522869)) (node (lf 10134659219) (lf 12819341499) (lf 1603336999258325028) (lf 3244399)) (node (lf 12550643867) (lf 5839052807) (lf 132507191861423) (lf 117661971955796)) (node (lf 56628540153895) (lf 1080987069898670284) (lf 14020088513050138345532) (lf 56628540153895))) (node (node (lf 10000375941) (lf 7583703081) (lf 139103053766813) (lf 3375433)) (node (lf 10537312403) (lf 4094009373) (lf 127008828350631) (lf 3309947)) (node (lf 10805764239) (lf 180325276221448) (lf 9445818464107210014928) (lf 131956697071716)) (node (lf 1035927981531660455) (lf 1531274456545771540) (lf 141304157569248) (lf 1035927981531660455))) (node (node (lf 13355835527) (lf 12550856883) (lf 123710025195735) (lf 3539285)) (node (lf 47832446984199) (lf 4228341815) (lf 15638241449) (lf 138548129792016)) (node (lf 1843361) (lf 15906480325) (lf 2056403) (lf 1843361)) (node (lf 1044928033423917192) (lf 1540282755446358086) (lf 3211529) (lf 1044928033423917192))) (node (node (lf 15944059559941) (lf 846776247694688404) (lf 141302345490653) (lf 3342691)) (node (lf 14429905047) (lf 6778626117) (lf 132507057823949) (lf 138549740404776)) (node (lf 99517413531813) (lf 16040714383) (lf 17181884632) (lf 99517413531813)) (node (lf 12685025453) (lf 1777879) (lf 3375401) (lf 12685025453)))) (node (node (node (lf 9798992004) (lf 12819226767) (lf 68725987057749) (lf 3506487)) (node (lf 14161240211) (lf 16845889723) (lf 130307497435301) (lf 3441009)) (node (lf 51129505521685) (lf 127008023109831) (lf 1974385) (lf 1736788)) (node (lf 10846928735012546469894) (lf 5704933395) (lf 141304224653533) (lf 10846928735012546469894))) (node (node (lf 13221666949) (lf 132503030833321) (lf 123709890863261) (lf 3490121)) (node (lf 117108525670547) (lf 68723570810925) (lf 8781695141208057757862) (lf 3441021)) (node (lf 999903581619568790) (lf 1794255) (lf 1007715) (lf 138553901154406)) (node (lf 26940786663461) (lf 121510330785989) (lf 3227907) (lf 26940786663461))) (node (node (lf 7305658333200028598407) (lf 29140480991253) (lf 15101321423) (lf 3490135)) (node (lf 14429642899) (lf 12819292335) (lf 68727060930661) (lf 100066027552796)) (node (lf 15100813457) (lf 5436465223) (lf 1728691) (lf 15100813457)) (node (lf 1433773) (lf 119311441649815) (lf 3391773) (lf 1433773))) (node (node (lf 95118293049477) (lf 1396149973036711974) (lf 9445746397716005191840) (lf 3457381)) (node (lf 14563860617) (lf 55531042086981) (lf 139104127590605) (lf 123157382692916)) (node (lf 125905424130181) (lf 62128917192783) (lf 8389615707) (lf 125905424130181)) (node (lf 15906218149) (lf 1843417) (lf 3506473) (lf 15906218149)))) (node (node (node (lf 4630585349) (lf 3288719401) (lf 68725987057693) (lf 3375425)) (node (lf 46731190509587) (lf 1548349) (lf 1062975421309026468) (lf 3539313)) (node (lf 121506572230805) (lf 126457663250566) (lf 13577312605488510795824) (lf 131955757547606)) (node (lf 96218610196615) (lf 14698586323) (lf 1153060609606910140) (lf 96218610196615))) (node (node (lf 2617319431) (lf 3691421747) (lf 139103053717661) (lf 3244363)) (node (lf 12147925125) (lf 139100906021045) (lf 132506789404901) (lf 3383707)) (node (lf 2214830097) (lf 6241787981) (lf 811059) (lf 2064508)) (node (lf 1333091880732508168) (lf 121510330671253) (lf 3350935) (lf 1333091880732508168))) (node (node (lf 2751602697) (lf 1387141674136125460) (lf 1843297) (lf 3318163)) (node (lf 12282159239) (lf 1441185969645944864) (lf 68727060930605) (lf 125354795368476)) (node (lf 29139809902597) (lf 7449862223) (lf 2023607) (lf 29139809902597)) (node (lf 1417261) (lf 9076770979996205891734) (lf 3178789) (lf 1417261))) (node (node (lf 13892722831) (lf 100617327796375) (lf 6913040483) (lf 3408231)) (node (lf 87970997764232) (lf 125908377182341) (lf 1135037413527748780) (lf 116560447045686)) (node (lf 125906229436549) (lf 7584096337) (lf 16980598971) (lf 125906229436549)) (node (lf 1433647) (lf 14967087323) (lf 3244331) (lf 1433647)))) (node (node (node (lf 9463472261) (lf 62125695672361) (lf 123709890978005) (lf 3506497)) (node (lf 46732801187861) (lf 68723570860085) (lf 1612349146651181094) (lf 3252619)) (node (lf 8117414157133615939732) (lf 1477224662940811272) (lf 141303419363505) (lf 126458870415456)) (node (lf 127004935774343) (lf 981902380739747986) (lf 17249050865) (lf 127004935774343))) (node (node (lf 10134560903) (lf 3691405331) (lf 53332690034775) (lf 3391829)) (node (lf 117110136348821) (lf 139100905971869) (lf 132506789404841) (lf 117657408552976)) (node (lf 1319069) (lf 14832771277) (lf 2023651) (lf 1319069)) (node (lf 128104447402121) (lf 990909030104334484) (lf 3514795) (lf 128104447402121))) (node (node (lf 9731907717) (lf 103915996995749) (lf 1585320401457348688) (lf 3473761)) (node (lf 14429642899) (lf 175926021586976) (lf 13429734148748914294828) (lf 1277980)) (node (lf 55528894275589) (lf 14966972615) (lf 17249001705) (lf 55528894275589)) (node (lf 4094009381) (lf 14564384981) (lf 3326245) (lf 4094009381))) (node (node (lf 7674638247921714299016) (lf 1107986125593821334) (lf 59930162520133) (lf 3244397)) (node (lf 118757994446984) (lf 1630279) (lf 1648379043718479918) (lf 126456051843126)) (node (lf 1368103) (lf 132506252353743) (lf 68727732019261) (lf 1368103)) (node (lf 7449468967) (lf 1810525) (lf 3391797) (lf 7449468967))))) (node (node (node (node (lf 1106053) (lf 12819226791) (lf 51133398294557) (lf 3359031)) (node (lf 12013723795) (lf 12685107355) (lf 1603340847750348836) (lf 3342703)) (node (lf 14698127515) (lf 6912794631) (lf 131407143362735) (lf 126458065109076)) (node (lf 56627600613383) (lf 1728595) (lf 1711436585126035516) (lf 56627600613383))) (node (node (lf 11074117765) (lf 62125695639569) (lf 123709890928845) (lf 3408201)) (node (lf 12147925139) (lf 8389107757) (lf 131407143297191) (lf 3375485)) (node (lf 14966841505) (lf 181425459019852) (lf 9445818464107210014896) (lf 138553766936676)) (node (lf 1035923583082487942) (lf 1531270608053633044) (lf 3162371) (lf 1035923583082487942))) (node (node (lf 11208417415) (lf 12282388627) (lf 15101321435) (lf 3359063)) (node (lf 1252030384766599174) (lf 4228309039) (lf 16175145129) (lf 1179664)) (node (lf 10805813393) (lf 13758931085) (lf 2056371) (lf 10805813393)) (node (lf 1044931881915957384) (lf 1540282755446358038) (lf 3178773) (lf 1044931881915957384))) (node (node (lf 24740957921293) (lf 103366241058964) (lf 141302345490593) (lf 3375461)) (node (lf 118209782145159) (lf 5167947781) (lf 132507057823917) (lf 1376296)) (node (lf 125905692598437) (lf 1712209) (lf 16510681304) (lf 125905692598437)) (node (lf 15906250925) (lf 15101272277) (lf 3408169) (lf 15906250925)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 53332555767837) (lf 3522871)) (node (lf 7748434236364146507923) (lf 12550824091) (lf 1062977070778040516) (lf 3457393)) (node (lf 85835946946058649289785356) (lf 118211393151111) (lf 62129856946257) (lf 123159664394326)) (node (lf 10847144907794660253702) (lf 6107619411) (lf 141304224653501) (lf 10847144907794660253702))) (node (node (lf 13221798021) (lf 132503030800529) (lf 139103322218653) (lf 3539273)) (node (lf 10537312389) (lf 68723570810909) (lf 9076843046387410583718) (lf 3473789)) (node (lf 999903581619536014) (lf 14631420108) (lf 1007699) (lf 1884262)) (node (lf 22542605918217) (lf 117112149942421) (lf 3252619) (lf 22542605918217))) (node (node (lf 1122313) (lf 33538661720085) (lf 14967070935) (lf 3539287)) (node (lf 1237127) (lf 105015844192430) (lf 62129722662989) (lf 116558702215196)) (node (lf 1351717) (lf 6376005711) (lf 1126035161941164210) (lf 1351717)) (node (lf 1532077) (lf 9076798002144061571270) (lf 3440925) (lf 1532077))) (node (node (lf 918828892453707908) (lf 1396149973036711958) (lf 9445746397715736690848) (lf 3506533)) (node (lf 14563942549) (lf 55531042021381) (lf 139104127590573) (lf 125356405981236)) (node (lf 99517413499013) (lf 6510223437) (lf 8389615675) (lf 99517413499013)) (node (lf 12684992653) (lf 1794139) (lf 3522857) (lf 12684992653)))) (node (node (node (lf 2483134469) (lf 3288719377) (lf 68725718556749) (lf 3408193)) (node (lf 46732801122323) (lf 4094124085) (lf 1062977070777794724) (lf 3359091)) (node (lf 121508719763613) (lf 5436399685) (lf 1657386792661942320) (lf 138552827412566)) (node (lf 127005338443943) (lf 14295916691) (lf 1153060609606779068) (lf 127005338443943))) (node (node (lf 4764803079) (lf 3959857203) (lf 139103053652125) (lf 3293515)) (node (lf 14295408773) (lf 139100906021021) (lf 15638257893) (lf 85771570872336)) (node (lf 53328528777233) (lf 7315529805) (lf 679987) (lf 53328528777233)) (node (lf 1333091880732491784) (lf 990910679573217476) (lf 3416479) (lf 1333091880732491784))) (node (node (lf 9740061023700435124228) (lf 1387137825643986964) (lf 53332690051153) (lf 3375457)) (node (lf 14429642887) (lf 175926021685296) (lf 62129722466349) (lf 126454307012636)) (node (lf 55528894308389) (lf 14027448519) (lf 16577781975) (lf 55528894308389)) (node (lf 3288703013) (lf 9076798002144061472918) (lf 3195173) (lf 3288703013))) (node (node (lf 13892706439) (lf 855784546461073558) (lf 194620404039779) (lf 3457383)) (node (lf 972865490509791368) (lf 125358554316997) (lf 1957999) (lf 117659958689846)) (node (lf 810742502202318980) (lf 6510223377) (lf 138555311210682) (lf 810742502202318980)) (node (lf 3288719399) (lf 14967070875) (lf 3309867) (lf 3288719399)))) (node (node (node (lf 10000343173) (lf 3288702993) (lf 123709890977949) (lf 3522881)) (node (lf 46732801122309) (lf 4094074925) (lf 1612345298024710182) (lf 3449251)) (node (lf 8117414155484147122316) (lf 1477224662940811272) (lf 141303419347121) (lf 131956428636256)) (node (lf 127005875364007) (lf 1744981) (lf 17249050849) (lf 127005875364007))) (node (node (lf 11208302727) (lf 12282405043) (lf 53332690001999) (lf 3424597)) (node (lf 7822230220957683957892) (lf 139100905906333) (lf 15638257833) (lf 125353990062096)) (node (lf 10805813393) (lf 15906513101) (lf 2023635) (lf 10805813393)) (node (lf 128104447385737) (lf 990910679573102740) (lf 3547567) (lf 128104447385737))) (node (node (lf 11342520453) (lf 103366241173668) (lf 1585320401457348640) (lf 3490145)) (node (lf 118209782145171) (lf 175925887369248) (lf 13429788193594314162220) (lf 116559507521576)) (node (lf 10773132750418941878276) (lf 16040714439) (lf 17248887001) (lf 10773132750418941878276)) (node (lf 7315234853) (lf 14564384981) (lf 3211559) (lf 7315234853))) (node (node (lf 7674638256168252850312) (lf 1107989974220062870) (lf 59930162274341) (lf 3309933)) (node (lf 118757994430600) (lf 5839118407) (lf 1648378493358686254) (lf 131953610063926)) (node (lf 30239724216359) (lf 132506252353741) (lf 1711436586065690716) (lf 30239724216359)) (node (lf 7449600047) (lf 53332555817045) (lf 3424565) (lf 7449600047))))) (node (node (node (node (lf 1204357) (lf 11745419407) (lf 68725718605853) (lf 3408183)) (node (lf 14161207443) (lf 16845873339) (lf 130307766132933) (lf 3375473)) (node (lf 981886983818403986) (lf 56630687948871) (lf 131957436039342) (lf 131955623329876)) (node (lf 56628540203047) (lf 5839167571) (lf 141304224768237) (lf 56628540203047))) (node (node (lf 13221601413) (lf 7583703057) (lf 139103322218709) (lf 3424585)) (node (lf 14295408787) (lf 8389107741) (lf 9076870068535266394310) (lf 3391869)) (node (lf 855771900466610318) (lf 1695949) (lf 8892402629997261095088) (lf 1867876)) (node (lf 1035927981531652230) (lf 12544200348022960848916) (lf 3187075) (lf 1035927981531652230))) (node (node (lf 13355901063) (lf 837769598330101906) (lf 123710025162959) (lf 3408215)) (node (lf 1237139) (lf 1432179320012849198) (lf 1080992019110461608) (lf 92369446043676)) (node (lf 15100813469) (lf 15906480269) (lf 1859795) (lf 15100813469)) (node (lf 1044931881915941000) (lf 1540278906820018198) (lf 3211543) (lf 1044931881915941000))) (node (node (lf 86321394720901) (lf 1499191) (lf 141302345474209) (lf 3391845)) (node (lf 10805764233) (lf 6778691653) (lf 139104396091597) (lf 100067638165556)) (node (lf 99517145063557) (lf 6510223439) (lf 17181769944) (lf 99517145063557)) (node (lf 12684992677) (lf 15101272277) (lf 3424553) (lf 12684992677)))) (node (node (node (lf 1409359877) (lf 16040452239) (lf 68725987057741) (lf 3211583)) (node (lf 1220629) (lf 16845856923) (lf 1062977070778040484) (lf 3482023)) (node (lf 85837127663781805736280084) (lf 127008023044231) (lf 1657386792662171728) (lf 125358687682646)) (node (lf 10847144912193109417990) (lf 5839151123) (lf 141304224522429) (lf 10847144912193109417990))) (node (node (lf 7231862348606289805445) (lf 1080961229026328744) (lf 139103053717709) (lf 3162443)) (node (lf 12147990677) (lf 68723570745373) (lf 9076870068535266164902) (lf 3506557)) (node (lf 999903581216882830) (lf 1679437) (lf 1007667) (lf 138554572243056)) (node (lf 1333091880732508196) (lf 121510599237829) (lf 3293443) (lf 1333091880732508196))) (node (node (lf 2751537159) (lf 11363464594523139899412) (lf 14967038159) (lf 3211615)) (node (lf 1499287) (lf 4228358193) (lf 62129722662957) (lf 117658213859356)) (node (lf 29140078370853) (lf 6375989319) (lf 2023655) (lf 29140078370853)) (node (lf 1532079) (lf 8191327264458147414166) (lf 3490077) (lf 1532079))) (node (node (lf 9731956871) (lf 1396146124410372118) (lf 9445746396616225063072) (lf 3539301)) (node (lf 14563844233) (lf 11953940565911115702276) (lf 1080994217999302828) (lf 126455917625396)) (node (lf 125906229502117) (lf 62128917192781) (lf 1702428837122097210) (lf 125906229502117)) (node (lf 15906349229) (lf 6376104027) (lf 3162411) (lf 15906349229)))) (node (node (node (lf 2483200005) (lf 7583703087) (lf 51132995575837) (lf 3440961)) (node (lf 29139004465157) (lf 4094124061) (lf 1892455) (lf 3391859)) (node (lf 6936696433977169445004) (lf 4765294601) (lf 1657386792527724592) (lf 1753174)) (node (lf 100616656707719) (lf 14698602707) (lf 1139548160517701820) (lf 100616656707719))) (node (node (lf 2617434119) (lf 3557187603) (lf 9298167940976811344076) (lf 3342667)) (node (lf 14295670933) (lf 103915996946589) (lf 128108608659625) (lf 92368640737296)) (node (lf 6509830173) (lf 7315497029) (lf 1666398938913718322) (lf 6509830173)) (node (lf 92919941079177) (lf 990910679573217428) (lf 3449251) (lf 92919941079177))) (node (node (lf 9731907719) (lf 11363464594523139899412) (lf 53332690051105) (lf 3408225)) (node (lf 14429905047) (lf 175926021685280) (lf 68726792429645) (lf 131951865233436)) (node (lf 55528088969221) (lf 14966989007) (lf 16577781943) (lf 55528088969221)) (node (lf 4094042157) (lf 9076798001593970114710) (lf 3227941) (lf 4094042157))) (node (node (lf 6493974569610265067656) (lf 1107989974220161190) (lf 15504023779) (lf 3539303)) (node (lf 118757994446996) (lf 116561924366468) (lf 62129856897103) (lf 123157516910646)) (node (lf 1026915284316102788) (lf 7583965201) (lf 2072701) (lf 1026915284316102788)) (node (lf 4228259887) (lf 14698569883) (lf 3326251) (lf 4228259887)))) (node (node (node (lf 11074084997) (lf 7583703085) (lf 139103053766869) (lf 3547567)) (node (lf 10182836931262867980292) (lf 4094074909) (lf 1612349146650951718) (lf 3187075)) (node (lf 8117414157133615890572) (lf 180324605132808) (lf 141303419314385) (lf 1835104)) (node (lf 127005875298439) (lf 51132995510293) (lf 141304224686305) (lf 127005875298439))) (node (node (lf 13355786375) (lf 12550840499) (lf 1576312652513886286) (lf 3473749)) (node (lf 1237015) (lf 1135011022429847708) (lf 16175145189) (lf 126453501706256)) (node (lf 15100813469) (lf 14027432077) (lf 2023603) (lf 15100813469)) (node (lf 792726454291169416) (lf 1761367) (lf 3383707) (lf 792726454291169416))) (node (node (lf 11342585993) (lf 103366241173652) (lf 1585320401457250336) (lf 3514795)) (node (lf 12282159239) (lf 1613893) (lf 13429788191944442740780) (lf 117659019165736)) (node (lf 10773348923201055662084) (lf 13893165199) (lf 140753999036632) (lf 10773348923201055662084)) (node (lf 7315365933) (lf 15101272279) (lf 3227943) (lf 7315365933))) (node (node (lf 7674638256168252833928) (lf 4228358203) (lf 1603340847750594628) (lf 3342701)) (node (lf 1270064576834265106) (lf 6912860231) (lf 132507192058063) (lf 138550679928886)) (node (lf 56628003282983) (lf 123709085556881) (lf 1711436586065690684) (lf 56628003282983)) (node (lf 11879702695) (lf 68725987057755) (lf 3473717) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0a39ac3010785 0x9f239bc307087a 0x196213ac2750a7e 0x8f413c427d8d3a) (w 0x2e40b382648e73 0x1cf61c383c48e77 0x1cfe2be852d0741 0x16dc2dc86ab0c7e)) (q (w 0xb9c24286690cd6 0x1aa433347418996 0x1d1635986448e87 0x14cc13747478c46) (w 0x16ec33a860b093a 0xf24324864b0b72 0x18122dcc3010306 0x1aa435347498d66))) (q (q (w 0x4723a6c6570e97 0x12a208ec3450682 0xbe23a7c53f0a92 0xed41db84e10056) (w 0x1d461c985710b22 0x112c222c4450659 0x16442a183b68ea7 0x1d5e1c383a28eab)) (q (w 0x2943acc0b30015 0x1d76066800a8eb7 0x14f41ea475f818e 0x14e42c843cf879e) (w 0x1d860a180fa87ab 0x172a3b1c4730931 0x2dc1db45cb8d52 0x191435986388ecb)))) (q (q (q (w 0x14e42c987328ecf 0x1aa430a47698ac6 0x1db635086308ed7 0xe923b7c6b30ca9) (w 0x1a5429b47718ece 0x1a742fe46958b7e 0x19d434786488ee7 0x1dde29884828eeb)) (q (w 0x195c3bcc6a90c75 0x1dbe3b786448ef7 0x197c32e477d8786 0x117c3c0c61b0eff) (w 0x1e163b585fa8f07 0x3fa169c24f05a6 0x18f2140c3f10502 0xe9c2e683f18d3a))) (q (q (w 0x171c06245cd8222 0x171e3a48612818b 0x1b2636480b70d99 0x3ca3c3c53f04bd) (w 0x4ec09447898276 0x1e36302826a8f17 0x1c5a127c233049d 0x1acc343478f8aa2)) (q (w 0x16ec2e747918ce2 0x1e4e05b870a8b9f 0x194c31a47958de2 0x1e5e0e483250bea) (w 0x158a3ccc5510ac5 0x90412f479b8aa6 0x7242d985f68f3b 0x1e7e29984828bef))))) (q (q (q (q (w 0x1b2405780b10dd1 0x1ba621983b68d93 0x16623d0c6a90bf5 0x1802273c43509ce) (w 0x9543d1c6410cbe 0x8cc3d3c3a50f4b 0x19ac347863e8f53 0x1eb624183a50f57)) (q (w 0x97a3d7c77b08c1 0x1e1416e47b18576 0x95c29a83a68f67 0x1ede3d783a88f6b) (w 0xf3a3dcc65f0c81 0x1acc33847bb8892 0x14f42a5827a8f7b 0x1f061fd85948f7f))) (q (q (w 0x1ec22fac5f50391 0x32400547b1847a 0x1c043e2c0d30f87 0x1f262e382d68f8f) (w 0x1aaa3b9c7730d55 0x1dcc2c047cb8d3a 0x88c3d982588ee7 0x149c2d147cd82aa)) (q (w 0x1e1412947cf89e6 0x4c402680fc8fa3 0x1f56051800a8fa7 0x1dac35347d7815a) (w 0x17923ecc2d70ed7 0x6bc3edc5fb0d52 0x55411182510fbb 0x1f8605680fc8fbf)))) (q (q (q (w 0x11423f1c34309e1 0x49c1ad83f587ea 0x1f4416e4451825a 0x104c3b982508fa3) (w 0xa7c16e4773855a 0x1f9e34e86268fcb 0x1fae19087e98cb2 0x17cc3f6c69b0b55)) (q (w 0x7ac27847ef8006 0x7423f8c48d0922 0x1a742f347f38572 0x1fce15987f28feb) (w 0x1fb431947f784be 0x16023f6c3250006 0x16023fcc5b50d4e 0x1ff623087fb8e9a))) (q (q (w 0x9823ffc23304a1 0x1aa43124801847a 0x201618c88038c76 0xfe22dfc5bf0f19) (w 0x123a1fcc1050846 0x8cc135478d89d6 0xad415e81d0900f 0x202e0aa84829013)) (q (w 0x4b409482890599 0x16c2406c0bf059b 0x90404645b18b66 0x79428e87e28b67) (w 0x5a424781c70922 0xe84298847e8a3b 0x199e2da863b0cce 0x97c16481e703a1)))))) (q (q (q (q (q (w 0x203e11e873904c2 0x192a408c2430a99 0x1e72409c60b0cbe 0x1e7600580a98152) (w 0x5540d7473b8e76 0x205e12181d0902b 0x153205cc0b90f61 0x26c1d147b18ae2)) (q (w 0x1d342304819881a 0x11743c082d69037 0x1df63be845c903b 0xf0a40fc2a104a5) (w 0x1f642c04821870e 0x208e3c282d68fb3 0xdcc230482584a6 0x20a63fd845c904f))) (q (q (w 0x6ca415c76b0afd 0x18ac2dd85eb0446 0x9ba416c3730642 0x197c31548139026) (w 0xc84418c5eb105f 0x11341e848338366 0x20de17383a0906b 0xea441cc3f10d55)) (q (w 0x124426482df0afa 0x14b41d1483b891e 0x1aac320883d8b02 0x17f430085b70b76) (w 0x16ae2d580028b77 0x18f41d145ad8b5a 0x94c35585350b6e 0x148a2fec5bb0b02)))) (q (q (q (w 0x40c095452386ca 0x21c045812e907f 0x1bb2097c5750a9a 0xb9c37c484185ce) (w 0x211640b82789087 0x189c18c4847833a 0x16de23086590b6e 0x179a424c23d04b9)) (q (w 0xa2c2a6427d84fa 0x6740e888470486 0x179e2de85ec8517 0xc6a2f6c5bd0c19) (w 0x2a306c4610fd2 0xdcc190484b8482 0x180e2de8602909b 0x21223f7c7ef0391))) (q (q (w 0xd0c17b484f82de 0x123c248802110a3 0x118228ec1690a3a 0xb7c24848538fd2) (w 0x16ec1294855829a 0xea242cc52f10af 0x1c9c1b982e7100a 0xdcc18c485b8e62)) (q (w 0x17ce2f981c890bb 0x11fa42fc8390745 0x18cc19248618a56 0xadc15881d090c7) (w 0x97c0b3884a90cb 0x1dac2c2486784ca 0x21a629685808ed7 0x18ec353886b8742))))) (q (q (q (q (w 0x1a3c346486d8b6a 0x145c437c65b0d1b 0xb9c2db487188c2 0xb9c18c487386e6) (w 0x1ccc2cd873090eb 0x21e620687b690ef 0x18923dbc3730f6d 0x88c40a487b8e86)) (q (w 0xb9c417831890fb 0x145c2de869290ff 0x79c12f45bd8c3a 0x220e20688729103) (w 0x91a314c68f0c51 0x200c1d240898112 0x221e033811e910b 0x123a081c1030521))) (q (q (w 0x10241d0429189da 0x169c2d280029113 0x169e30a82dc8b4b 0xf1a2f4c68f0bd1) (w 0x195c413488b9026 0x7442c38810911b 0x6543f988669023 0x68411e87f6911f)) (q (w 0x224617984908fef 0x90400581730f9d 0x1f3e2b0825f04ca 0x1cee0ca88650e75) (w 0x6c2449c2a10afd 0x1f24403489582aa 0xb0405f84508f93 0x160244bc26b04de)))) (q (q (q (w 0x226e12988998a5e 0x16d62da85fb0d4e 0x117a2fdc2a10f91 0xef23e4c3c90ede) (w 0x7342ba42f385e6 0x13ca44ec5430516 0x7362938575039a 0x226a046c1010119)) (q (w 0x159244dc6af0c02 0x12842a7889f87d2 0x1f403483829143 0x1f2451c14500ee) (w 0x13402986c50282 0x21dc37288a5905a 0x5ec44787f703fe 0xc441af835505f6))) (q (q (w 0x12842a7856507c6 0x1f23fbc0490eb6 0x14c15f86c3028a 0x7fc41687cf009a) (w 0x68437181cb039e 0x1b0e3ad845302f6 0x1b6439281371105 0x153c361873b0a3a)) (q (w 0x128c250804905f6 0x1b0e43b8709094a 0x1ce42a680c90735 0x79c0e88283050e) (w 0x8f40ce880104be 0x1bc43ad87f70d86 0xc9c195835506be 0x153c2b283e30622))))))) (q (q (q (q (q (q (w 0x228425184a10092 0x1b0e250854f0ac2 0x1cca39dc08b0735 0x19b424247f78ae6) (w 0xf8c2b248838cbe 0x2286250854f111f 0xc64453c37310ed 0x21f443b48a98c4a)) (q (w 0xc64315865f0bd6 0x13c2d5462b85ce 0x21dc319882d0d36 0x102404a809d064a) (w 0x18ec1d083a507fa 0x16ae1c388a90d52 0x1532319c0cf01e5 0x90c003839b0fee))) (q (q (w 0x124427281d102ea 0x16ac16f87f1091a 0xbec0bd862b0e4a 0x67436182490946) (w 0x1b8c38a84a10a9e 0xcac19388a70332 0x228402483110692 0xa441cd88108b57)) (q (w 0xbdc0168007091e 0xe6c2a642f585ea 0x5d412180070e2b 0x12442c384ed03a2) (w 0xdcc3154587891a 0x216a315c6c70dae 0x18ae315809b081a 0x18aa408c0531059)))) (q (q (q (w 0x204435e485b8276 0x78403d885b0e46 0xbe07680f1005e 0x1ac078c62b0e4d) (w 0x1b94145802f00d7 0x15941af835501d2 0xc9c17a85870b36 0x6740bd82fb0b56)) (q (w 0xcac003839b0492 0x1b0c0cc88a10622 0x1242a784a10946 0x1fdc03581d0805f) (w 0x8c07982730a9a 0x114200dc17b0036 0x16242a6827104e6 0x12440487d7023e))) (q (q (w 0xe6c017801b01e2 0x166c1af8453000e 0x16ac19382f50b0e 0xc44195817b05f6) (w 0x6640ce88a10092 0x128425186c30492 0x4043c5401b8a9e 0x6c3e2800b01e2)) (q (w 0x16ac2cd82f50b0e 0xcac193819d0492 0x124188835f06b6 0x1b0c0cc84a31142) (w 0x12842a7817b05f6 0x12842a785610e16 0x6e250854f113e 0x1f403b833f0705))))) (q (q (q (q (w 0xbe35985e28047 0x8cc44b406b8c0a 0x192c40683c681d3 0xbec074860b0cbe) (w 0x3a638b83870e02 0x190440c813b0db5 0x89c3f240f1870e 0x50409d86c50db6)) (q (w 0x4c4078865f0c36 0x65444f870b01d2 0x114c250854f02f6 0x3a638b801b0d86) (w 0x68437281ff1149 0xbec0bd887701d2 0xd7c1aa835b0036 0x22842b080490622))) (q (q (w 0x206200dc4a10a9e 0x3a61c3840d0f5e 0x3c6156809b10ad 0x1b14139c05f0dc9) (w 0x208c128428b81fa 0xcfe265857c85eb 0x114408082710e29 0x1532138c13b0f16)) (q (w 0xa2404485750e76 0xf42044c4510252 0xa342a643838722 0x1974230428d851e) (w 0xb7430d865f06ea 0x2fc445428f8442 0x1b6c09d80888aeb 0x5ec44580f1017e)))) (q (q (q (w 0xe1c124857705f6 0x1c04119870b0e2e 0x161e3b7845a8113 0x1c2c20584530111) (w 0x190432f889a8113 0x1b6c15688190136 0x128c067889d04e2 0xe1c205857708a6)) (q (w 0xd7c044870b0e2e 0xf8c188832b06b6 0x1242a7889f0aca 0x22600d84a30942) (w 0x1104192876d0c9d 0x110611382d884e3 0x197432f861b05b9 0x88416e458988c2))) (q (q (w 0x22604486f08b57 0x1c2a2f1c1e7057d 0x18162a784a1113e 0x6840b681ff0f9d) (w 0x97c120823d0016 0x1c5a0b6c86704ca 0x1a7431e83a1070e 0x161424886ab05be)) (q (w 0x168c29384c909e6 0x13ce149857704b6 0x182e38987410e1d 0xe1c1e380bf0f11) (w 0x1a9c35486470c16 0x5cc2b481cd0b02 0x2c1cd854d003e 0x534205889f0aee)))))) (q (q (q (q (q (w 0x13cc097875b04c2 0x73c0ff8205057e 0xcac25182fb0396 0x1814205829306be) (w 0xc9c1ad835502da 0x2243ad88a10622 0x128425284530aee 0x4be00d854f0092)) (q (w 0x153442380870735 0x79c0e882870506 0x128c2a7823d1002 0x7360a086c4810f) (w 0x118405f8375059a 0x1aa43238657078e 0x1c9c17383a10c76 0x1c5c1c386db026e))) (q (q (w 0x21c0d0851d0816 0x5b4302812f10ca 0xcac1ad835506be 0x2243ad8311064e) (w 0xbec2a788a1113e 0x129425184a10092 0x6e00d857708a6 0x1284043c54f0ac1)) (q (w 0x33c13c401b8036 0x4be2a7855e8113 0x15920b6c48f0e4d 0x12842a7828787d6) (w 0xc7a250c01b0e3e 0xb7c1de44a39062 0x11a61aa8468894b 0xb9c2c288390741)))) (q (q (q (w 0x14761c883b889e7 0x1992078c41901e1 0x10642fe454d8d66 0x14cc2404605855a) (w 0x1d5c41c85808c17 0x18ae156809b0832 0x126231ec3db0ac9 0x1d5a325c3c70a62)) (q (w 0xf7c3cc465d8832 0x1a9e20c83a28cbf 0x1582359c3e50ac5 0x1af62a784b90b42) (w 0x153c25a84770959 0x1c5640183228d87 0x15fc391c7cb0cd1 0x111c1e6473b890a))) (q (q (w 0xe5c22183cc8edb 0x1ebe42f85808f33 0x127c3e5c775078d 0x1f9635486728f9f) (w 0x1fde023804904f5 0x1272406c35d0a0d 0x1d1c18f48118a62 0x215e34e868a9047)) (q (w 0x1efc13c82050349 0xf407d485b8a96 0x1d5c3b383c690bf 0x982433c3870602) (w 0x225e05980fd003e 0x26c15684190f69 0x227641c85828f6b 0x1a7433448a1874e))))) (q (q (q (q (w 0x22963d5847e8cd3 0x19d2453c4c90b25 0x1f9431d46758d1e 0xe1c42083a48c77) (w 0x110c20e846a8fcb 0xbe0178670883b 0x12c2338c4cb0afd 0x12c60bd84f505f6)) (q (w 0x1cee17384cb0e75 0x1ed2320c8830c81 0x19aa3dac63f0bfe 0x7407b466b8d1e) (w 0x2d41db401d81f6 0x153c25a85648d1f 0x22a625c85669107 0xa0c2f148ab8b42))) (q (q (w 0x9922f1c26104be 0x215c31348ad815e 0xddc19185170c4f 0x151412f485780a6) (w 0xe941fd808f0b2a 0x229c24248af8742 0x99412f814d0a8a 0x22ce40883c69163)) (q (w 0x1c4245ac4e10b25 0x1c4a388c705070e 0x153432247138602 0xc0417383c70906) (w 0xfc256454d88e6 0x22de05b83b88c8b 0xc8a45cc54904b9 0x152413048bb86ee)))) (q (q (q (w 0x22fe1c888b6917b 0xc8a2d8c5b10005 0x67c13d48c180a6 0x1cc411286c49187) (w 0x231e20c86da918b 0x1602464c06f00f9 0x5cc13048cb8832 0x1ce4102827a919b)) (q (w 0x220413048cf847a 0x2346442831e9103 0x1872469c46701f9 0x81c096461d8c3e) (w 0x145a103c2cb04ea 0x9408f48d586ee 0xc04239849c91af 0x203e467880e91b3))) (q (q (w 0x1a9a46dc427076d 0x841dc48dd8136 0x238606780f691bf 0x124a320c6410741) (w 0xb9c39248e38a82 0x940f4817691cb 0x1ce62a98738804b 0x18f2473c5530ac1)) (q (w 0xf7445f463d8aa2 0x2262a98088917f 0x1812423c557108d 0x14f442d46058136) (w 0x896112885690b7 0xa2d7c5af0005 0x17bc0e440038b52 0x7262f881c88b53)))))))) (q (q (q (q (q (q (q (w 0xc922f7c62f0649 0x18d419245f18c62 0xc9631b83248c5f 0x14da23ac66308e9) (w 0x1a6429b46318d2e 0x15be351856e8a6f 0x14da318c6a90c61 0x187c2e845378d3a)) (q (w 0x16a634f85a88ba3 0x17522f7c69f0bdd 0x1a8400145d58d42 0x72635081c88007) (w 0x175a2f8c6a10be1 0x1a6c2ef45d78d36 0x187e34d86208bbf 0x16ba2e4c6530b91))) (q (q (w 0x194c31745af8ca6 0x176e30885da8c43 0x1d42308c84704e9 0x1324249462f8652) (w 0xee41fd85470b0a 0x5542424493877a 0x5543cf82508c6b 0xa7c15086d88c6f)) (q (w 0x8dc11a87ee8ca7 0x96412981530cc7 0x220400f81768d2f 0x1d0c31b469984c2) (w 0x16d430a469b8f42 0x19a430582508d3b 0x15fc35886ab0c06 0x12b2305c1550996)))) (q (q (q (w 0x165234fc1990aae 0x150c350c4ef03de 0x1d541db83bd0686 0x2d400546a3884e) (w 0x23523a8c0a70d53 0x1c9a3cfc2270996 0x65c005484785ce 0x1a86350859090af)) (q (w 0x173246ac3950015 0x1202031c2ed00c6 0x94429585ff0cd6 0xbb626581550c16) (w 0x9422e6c4330b31 0x14bc17648e98f66 0x9408f42ed8c16 0xe243f6460b84ca))) (q (q (w 0xdcc19148eb8716 0x214e429832291db 0x14c4132814d0905 0x1d0c1d483a1011e) (w 0x21642fe48ef8ef2 0x15441ed85628bfb 0x5fc0c287ee90b3 0xdac1b7832491e3)) (q (w 0x23d62a2859691e7 0xfe247bc22305b9 0xfe62b8844d072e 0x137a47cc3fd0649) (w 0x9b226fc6210cfa 0x11ec31848fb8476 0x23f601682f888f7 0xc8a47fc1830939))))) (q (q (q (q (w 0x187416e46278c4e 0x240e0c0826e9203 0x1602482c36f08c1 0x19e426e49078ada) (w 0x12722f7c5ef09bb 0x7dc13546798a66 0x242e0eb85849213 0x243626b82eb0ccd)) (q (w 0x127214cc299120d 0x11fa01cc0370072 0x13242c8490f88e6 0x15fe430857e9223) (w 0x242a489c02d0015 0xcd4333490b83b2 0x19f426d43318662 0x8642fa467d8c42))) (q (q (w 0x67425449158426 0x1fa419149178a02 0x1fac230432388be 0x1fae1c483a08fd3) (w 0x11fa48cc5730b2d 0x19cc24e491b8e46 0x1fc091807a923b 0x48e2b9859280ff)) (q (w 0xcb248fc7770741 0x24861db83b90682 0x1f62491c5ed0ced 0xb5a3ecc413054e) (w 0x1a5431c482b9056 0xe441ed83b6924b 0x24a6205845c924f 0xf5a495c41308b9)))) (q (q (q (w 0x21b21ebc0bf05f6 0x199a496c8ef0526 0x9b2497c40b0996 0xb72498c6130e92) (w 0x1dae15284d30ed6 0x12b425382090341 0x9f613e81b29267 0x24d622e877b0745)) (q (w 0x2a453c293114d 0x168c2b149378732 0x24ee20587409273 0x24f617184d708fd) (w 0xe8249fc34305f1 0x9aa4a0c66d0f72 0x13ea4a1c2c5030e 0x5ec0e249458d02))) (q (q (w 0x25260c88276928f 0x12a206dc0db0015 0xf8c2b144a18942 0xdd422f494b8aa2) (w 0x253e057825e929b 0x154c4a8c59d0ac5 0x109c1de495387d6 0x255e270859092ab)) (q (w 0x230a4acc4870d41 0x189c3cf48c38aae 0x14c4450462786ee 0x1ee41d348a18a56) (w 0x11fc296866d074f 0xc4a450c8a10b06 0xf4322495b807e 0x9ec01e80f88c8b)))))) (q (q (q (q (q (w 0x132c48d858492bb 0x1dbc1e2491b8542 0x16c07e495f88ba 0x258e02d87c492c3) (w 0x15924b2c2fd10c5 0x166c2b149678972 0x35c3df83d292d3 0x89c1bc887092d7)) (q (w 0xf441ad831292db 0xe644b8c3d312df 0x33407d49738aa2 0x25de02b814112eb) (w 0x25e627b82ff0931 0x25ee28a886f08c1 0x5da4bec0d501f5 0x3f24bfc02d0912))) (q (q (w 0x16124c0c0f70076 0x22040bb481b9036 0x1e4424f417784c2 0x204640887348f23) (w 0x260e272816f091d 0x26162a784b90ac1 0x3a2320c2e70c81 0x6c25440e9826e)) (q (w 0xb2c0444987894e 0x262e3b388369313 0x11dc247498d8e6a 0x264625f8560931f) (w 0x19d42c0852b0939 0x1cd432386490e96 0x264e180840b070e 0x2656056805b01e5)))) (q (q (q (w 0x265e25a84770919 0x68403881ff00ed 0x266e1c883d29333 0x23624c8c59b1321) (w 0x1140d2499d8f7a 0x12d423b8986933f 0x12d42b049a18a9e 0x7742f749a38a9e)) (q (w 0x13841ea89908bdf 0x2696440897e87ab 0x269e23982e70f59 0x192e3a287bd0c95) (w 0x213a4d4c8a50749 0x37c13d484f856e 0x26b623984809357 0x1344413874d0b09))) (q (q (w 0x242c16e474d881e 0x8cc12942a5854a 0xbb615082ec904f 0x1f820f7c1ef057d) (w 0x904489490b80ba 0xeec489c26504be 0x26c60a1846a935f 0x9924d9c7a304a5)) (q (w 0x111c23449b582d2 0x26de026831e88d3 0xf4a4dcc09b04a5 0x7ac0ba49bb8aaa) (w 0x26fe2198596937b 0xf4a4e0c6030cdd 0xf424e1c3d106b6 0x94a4e2c55107b6))))) (q (q (q (q (w 0x3ca4e3c6950bf2 0x236a4e4c14100be 0xd041dc48db87ca 0x48407e49cb876e) (w 0x8407e412181f2 0x17fc3358482939b 0x274649882d6939f 0x4ba4d8c3fb1361)) (q (w 0x11c1e849d3896a 0xc341e74047879a 0xf6c02340e181c2 0x223a186c5510722) (w 0x16842af49d58aa2 0x15924ebc55107be 0x153c2b149d98a9e 0x277625f856693b7))) (q (q (w 0x255429e84870abd 0x163c12f49558eaa 0x277e45b83bd0a96 0x11ba374c0b10dd1) (w 0xe541db49e18286 0x48e270812293c7 0xe924f2c4770921 0x150c2c849b39366)) (q (w 0x279e19c833d076a 0x27a611383770a29 0x185a4f5c4bd0ac9 0x88c28a49ed8fce) (w 0x27c6150858493df 0x27ce32486290631 0x12724fac6af13e1 0x12f444749f78f7a)))) (q (q (q (w 0xd6429249f98aa2 0x140c29249fb8a52 0x27f609b82d68a07 0x70a4ffc0d101e9) (w 0x2dc4934a018336 0x20d61cb88349407 0x9ea502c39707a1 0x26f42464a07848a)) (q (w 0x154c2b249bd8922 0x2576069895c9413 0x158a505c14701ed 0xfec4884a0d87d2) (w 0x92c318491188fe 0x28462cd8560941f 0x6d2509c0490625 0x109c1da4a158442))) (q (q (w 0x28660cc827a942f 0x3da50dc0b704c1 0xac07c4a1d8286 0xfc4b54a1f8042) (w 0x227a4b5c559007a 0x15641c14a218aa6 0x5a405282608707 0x289615082d69447)) (q (w 0xf3c1e8830f126d 0x2043f749378aaa 0x9ac4a1826f0586 0x156425f888e944f) (w 0x5a411f825c911f 0x12ac2aa83109453 0x6b418f4a2b8952 0x5d2516c8d90602))))))) (q (q (q (q (q (q (w 0x12340f38a2f805a 0x62a519c48f1463 0x28d624c849d03f6 0x246251bc4770d3d) (w 0x16c248cc1d11012 0x21b251cc095013a 0xa240834a3b8816 0xa2614181d0820f)) (q (w 0x4a2331c66304a5 0x29c1dc4107820e 0x2202094c53d07d2 0xf841e74a3d8166) (w 0x12dc51b4a3f81ae 0x30c481815e946f 0x17d42f985af0bae 0x9440ee85849483))) (q (q (w 0x290e3a587a10556 0x3f2522c2e70905 0xe1c2a64a478286 0x104c15388288a9b) (w 0x1f2e3e5849c9493 0x222525c3010939 0xfa445b4a4d8582 0x29462ce894a949f)) (q (w 0xbda529c54b04c1 0xa4c2cb4a5582e6 0xdcc28a4a578992 0x227c29f8a1a94b3) (w 0x2976205875694b7 0x28aa52fc37508c1 0xc421aac4ab06aa 0x29862548a2b86ba)))) (q (q (q (w 0x298e2a784b9113d 0x7c61a381f109dd 0x1652277c4091209 0x23c2524905885a) (w 0x29961ab846e894b 0x265a081c2430205 0x17fc1284a6785be 0x17407e4a698bd2)) (q (w 0x14a41ac850894d7 0xb417b45258a4a 0x27161c889c48a53 0x279a4c3c54f130d) (w 0x166c1ea433b8676 0x18be20f862e87ab 0x25ca486c4151219 0x4dc3ec49738012))) (q (q (w 0x18e04c80628fb3 0x12ba3b5c21f0ed5 0x288a255c4ab0a76 0xccc19844af8482) (w 0x28e447c83a08663 0xdb41b3804f11d6 0xcce04e8319063e 0x23e61fe84090649)) (q (w 0xe924f3c4731015 0x7c408f4a23941e 0xe43f741f18b32 0x9440fb827f0102) (w 0x201c13781af04aa 0x8cc2f685e70c06 0x75c128427f8306 0x179c301827f035e))))) (q (q (q (q (w 0x9520ebc1830466 0x8cc30181d7001e 0x19bc18b848283af 0x60c24e81b103ae) (w 0x56c12a427f88e6 0x1c5638a83a0862f 0x962536c38705ce 0xfec14983a30f46)) (q (w 0x2842537c5910b26 0x18ec46c4a71898a 0x19ac51684828c77 0x18e431f87bd0c52) (w 0x29ce2398387106e 0x14fc45b89a51435 0xfa405b85630a7a 0x14a61a08528934b))) (q (q (w 0x13841ea848d091e 0x29de51c88f894eb 0x239a53cc837074a 0x273c12a4a7b898a) (w 0x29f626181c0939f 0x14d42c088390d4d 0x122417c4a7f8a5e 0x132c40d4a81805a)) (q (w 0xc0424c4a8386e6 0x62a542c4730933 0x35406d4a878066 0x2400280bc81b7) (w 0x17c4327843e817b 0x2a2618083c68c9f 0x2a2e060823b04dd 0x27a546c1fb09f9)))) (q (q (q (w 0x58204fc5a50b8a 0x174c0b04a8f83aa 0x2586059896082c3 0x11aa548c0c70015) (w 0x30c04f4a6594ca 0x7ec28a4a938182 0x24c416a41f583ea 0x2a562d18a0c9263)) (q (w 0x46c10581ed0511 0x466095878b0232 0x46e01d803f079d 0x4ae2a8859b0abd) (w 0x1c0a0f6c4c31411 0xfa4383420b87c6 0x1c0e2cd8a7a8513 0xe42d785e10315))) (q (q (w 0xc1424e418b8102 0x82e1f4820a952f 0x131425e87130e51 0x2a663a7827a8e27) (w 0x9ea284c5090a4d 0x246429c85450322 0x16bc2ec45278b2e 0x153c39645d982be)) (q (w 0xb7416189149233 0xbf418c4a9b85ae 0x4dc4954a9d86ce 0x2a7e26b87969257) (w 0x2a86315852f01e1 0xf3a1c1c0d70705 0x1762551c9370626 0x17661288253002e)))))) (q (q (q (q (q (w 0x27a062c0030189 0x10ec4314aa58102 0x64440b4aa7887a 0x6462a9827504f2) (w 0x26e240bc0b31199 0xb843f649b9853e 0x28662ab8a189553 0xc42555c1551275)) (q (w 0x5540da4aad807e 0x3ec04180fc955f 0x2ace0c188069563 0x9e255ac4d30f2d) (w 0x29ca4cfc277133e 0x2d407e4ab785ce 0x2aee18083189573 0xbda534ca690369))) (q (q (w 0x5342474abd8056 0x2b060298aae957f 0x28be2478a2f0919 0xf12561c0ad01e5) (w 0x29c07b4ac58182 0x217e022885e958f 0x218a564c0d701f5 0x16b404f8405082e)) (q (w 0xf463df83d0813f 0x17da202c0cf04e9 0x279a565c295053a 0xc044084acd85ce) (w 0xc2406188b29023 0x19e633c826a959f 0x3d2568c53f04b9 0x2a224adc3d312b6)))) (q (q (q (w 0x2540624ad38e8a 0x1d143de8810818b 0x2b562fb86849023 0x282256bc4f90f2d) (w 0x93416e4ad987c6 0x2b6e05b825e849b 0x11fa2f0c5af0bc1 0xe1c1d04add8cd6)) (q (w 0x11fc43d831895bf 0x133c266879695c3 0x20e641c8836899f 0x24da571c04d0ec1) (w 0x24de0a180d1003a 0xc4a572c15504a1 0xb9c1d240438086 0x2ba611a825095cf))) (q (q (w 0x1fae17384030fd5 0xcc626683310a2d 0x2bae2f981810b59 0xb52576c2230a2d) (w 0x10242304aef8446 0x292e0bd8a4a95e3 0x2042561c05d1585 0xb0c3cb48118306)) (q (w 0x16b2579c1f7043a 0x6ac4034af58186 0x62456741ab85aa 0xb442778796959f) (w 0x91404644ef858a 0x2bde17483a8811b 0x55423981d70361 0x20dc173877683af))))) (q (q (q (q (w 0x26e429a88188eef 0x16b257cc6030ef2 0xd3428a4afb813a 0xa9c4654afd86a6) (w 0x2bfe1c38ae69197 0x2c062d887eb0649 0x2a3c0d94b038606 0xbac4444a8f8362)) (q (w 0x2c1e052800a960b 0x1fb617482fd0fd9 0x2c2600780170369 0xd2e1a583510a1d) (w 0xd460a7829d04b1 0x11d2062c09d0189 0x12a580c5b11602 0x100c431404b80de))) (q (q (w 0xa6c5744b0b882a 0x2c3648a82d495d3 0x1fb2587c26905a9 0xcb23f6c2e10606) (w 0x1340d94b118ae2 0x53c15482589627 0x2c5606083c68553 0x2c5e181804f063d)) (q (w 0x2a58cc183093d 0x12cc2464b1b81a6 0x23ee06088fa963b 0x6041e38035151d) (w 0xd62ea80030186 0x3ca547c4ed02e9 0xd3418c49b7936e 0x2c7623b8b1c869b)))) (q (q (q (w 0x1c0211cc2390d29 0x2a4407b4b1f8c66 0x8e62b682389643 0xd32591c2c50be9) (w 0x1d9c544434d869e 0x594272848e964b 0x290c2ec4b278982 0x59427284949653)) (q (w 0x41c0964b2b8982 0x28d2083c0cd00ea 0x14bc1284a358072 0x279625b89e4965b) (w 0x9442ec81d505a9 0xa5414e85f4965f 0x2cb659685809663 0x2cce0618303078d))) (q (q (w 0x1b4259ac4730905 0x1ad2368c13b0286 0x121259bc13b0282 0x8ac0e844858996) (w 0x5a44244b398452 0xb2c16481d09677 0x201640283a4967b 0x94208cc1010231)) (q (w 0x201a0acc29d02b2 0x2a3627e8a8d058a 0x1a7a59fc40d0db5 0x6325a0ca190a92) (w 0x63654588fb03f2 0x2d0e02c80cd01e5 0x6fa08cc0c70231 0x2aa25a2c19300b2))))))))) (q (q (q (q (q (q (q (q (w 0x12dc0e14aa985d2 0x20fc0e844b78336 0x16b4585483f967a 0xe941d08095013a) (w 0x12ee25d8b40968f 0x57a5a0c3fd0fd9 0x76e12a825303b6 0x237420c82ad1139)) (q (w 0x28760678a1c913b 0x25225a4c0cf101d 0x97c4408865167a 0x23624a4c23d0aa6) (w 0x12b25a5ca890eea 0x2a22530c4bd14c2 0xfac07b47758eea 0x130c2b24b4d828e))) (q (q (w 0x21be4378514969f 0x1f124a4c0af1291 0x1d625a8c80102ce 0x1d660698b510106) (w 0x2d4612f87f30bc5 0x294059885704f5 0x1ce42a988cf16a2 0x1d664a48759047a)) (q (w 0x71242bc59d1209 0x7441158905955a 0x1a7c106880d06ba 0x152413a84bd0e9e) (w 0x25262a9827b0486 0x18ee376863b0fc9 0x1f9629584711075 0x22323acc7590de1)))) (q (q (q (w 0x12f4043483b8ef2 0x2ab60b28290911b 0x71a52fc13914bd 0x85416c4b518452) (w 0xb6641d8836842b 0x20ee1c38b25106d 0x22b2592c6471511 0x80409648ad8576)) (q (w 0x22e414881d096a7 0x71c0ff87f31452 0x3045544a298386 0x20e641c858096ab) (w 0x242c13089811095 0x212e1f58147015e 0x2d5e02c80cd0ec1 0x1cc456884c50ac9))) (q (q (w 0xfac41c833f0526 0x2d6641b87b90d5e 0x13145adc5a10acd 0x18fc2958adc96bb) (w 0x1064265883716b2 0xe1c17386db0e62 0x2a56ec3eb16ba 0x2940598b5796ae)) (q (w 0x212c56e873296b3 0x50c5a18b209097 0x212c0b38b5915bb 0x136454f484b87d6) (w 0x13cc0f9856b0ada 0x99414988651072 0x218419f4a9f815e 0x2c862628b5090c3))))) (q (q (q (q (w 0x28ec54f86251539 0xe1c173871f0816 0x2a7e05782650526 0x1cb42628501130d) (w 0x97c11f81d10e62 0x11c423988390526 0x18fc33584830a56 0x1c7c205893b106e)) (q (w 0x58c057838705ce 0x24ee4258a9f029a 0x1ee433586af10c1 0x218641b84cb0c7e) (w 0x71c54fc0590015 0x4418f871316a3 0x7440ae81e3001a 0x1e5c19281f30bb6))) (q (q (w 0x132c26c84d70906 0x13cc295856b0ada 0xa4c11f82411072 0x6a41df826504c2) (w 0xe1c41b863f0cd6 0x102c4968625153a 0x2ce45a84b5985ce 0x12f45004b51898a)) (q (w 0x2d44005872900b2 0x8c411f869508e6 0x20e419f829304ba 0x20dc3dc86af0c72) (w 0xcfe11686c484bb 0xcfc005819b0e51 0x159407781c70386 0xdd418087131232)))) (q (q (q (w 0x5740088a6d063e 0xc9426584d90bb6 0x15ac23f893d0906 0x294059825d0a56) (w 0x19ac0d483bf16b2 0x2a741c388370c7e 0xb9c205892d0c4a 0x20e415386da82bb)) (q (w 0x5740a684830a56 0x102c41b863f0cd6 0x24ec1c382e70e3e 0x17454f415d9096) (w 0x2a2400b8a9284bb 0x1d0c3a283a50906 0xc6431286230ef2 0xcfe1c384730602))) (q (q (w 0x21940e8823f129d 0x1c4e09b82d88bb7 0x123a0aec15d0e65 0x2c823f1c4910fc6) (w 0x1f8a425cb5100ba 0x90442587270986 0x98443282b1056e 0xade0578265117a)) (q (w 0xadc3f1c1690e4d 0x8fc0f742b782ba 0x26d445e8261091e 0x7be39381690986) (w 0x14ec2488851091d 0xe7439384c3050e 0x70c525872c9097 0x1f940058059096e)))))) (q (q (q (q (q (w 0x102c1d186390f7a 0x212c39384c30e3e 0x7bc04780a50166 0x1f8c0ae82b7070e) (w 0x2194132415d82ba 0x57439941ef815e 0xade1f5895082bb 0x1b5425bc40d0e25)) (q (w 0x12dc37e47138e52 0x17ba3f1c6cb0dee 0x11fc21d850d06da 0x1cdc54283190906) (w 0x1ef4314866b1042 0x20dc31c863f0e8a 0x1c4c2398301167e 0x17be2bb838705ce))) (q (q (w 0x131425e87e58e3e 0x98429f82b7115a 0x70c02c8a609097 0x212c50887e5032a) (w 0x9843f9853f056e 0x22b41df8265117a 0x164419e89e08fcb 0xfac5ab484b8d42)) (q (w 0x1c4e389871a925b 0x11fc18c850d0e61 0x1c4c2398301150a 0x18fc3de86290cd6) (w 0xe1c17383a50c72 0x66c0054713811e 0x12f42b280ef0386 0x2944568a710e26)))) (q (q (q (w 0x2ce45a240ef8166 0x2c15987f30bde 0x3bc2a78ad10e3e 0x1f9405280b3125a) (w 0x10ec5aa40ef915a 0x1cd439b8a890632 0x66e1c38b330602 0x1c9a159c61d0d25)) (q (w 0x21ec43a40ef81de 0x17be23983010906 0x298410180590389 0x253c0ca85490952) (w 0x1f8c0cac2bb0bb6 0xdcc2f786fb097a 0xefc42186f70dfa 0x71653882b7070e))) (q (q (w 0x176e45887ab115d 0x20dc1a6800f013d 0x20bc3dc8821063e 0x30c332866d0e8a) (w 0x269c2a684830182 0xb9c1c384730602 0x1c4e0a6872d013f 0x7123d5c9410905)) (q (w 0x3bc0a681630e26 0x6520e2c75902ba 0x1c7a0cac4bd02c6 0x12dc36d4713856e) (w 0xe1c38987e390ee 0x65425e85610aee 0x57407781c5077e 0x1ef40c588d8832b))))) (q (q (q (q (w 0x153424180990cca 0x1bec3658473134e 0x24620e2c2e7070e 0x1d640d481c5013e) (w 0x7cc15d854f029a 0x6540ae87870fe6 0x1c7a0cac15d01de 0x1cb425e85610fc6)) (q (w 0x24b42bb8387134e 0xe1c4d38918838b 0x23c05780a5038a 0x3bc0b3814d032a) (w 0x28a2077c72702ba 0x130c257825d02d2 0x2b82077c15d01de 0x148a0aec3730996))) (q (q (w 0xc04542831909ea 0x71615d85da832b 0x12be262859b0acd 0x2142291c54f13d5) (w 0xae248848f0056 0x176e29d853f04c2 0x10f41b583070f91 0x1f262688ab48eb3)) (q (w 0xe82077c0ef0de1 0x24441d047e3914a 0x210e17388608fcb 0xe1c41b87671665) (w 0x14ac357857c8ecf 0xbac1d087e30f72 0x85c16d485189ae 0x2ccc181882290c3)))) (q (q (q (w 0x21ee17b87f09047 0x154c38e83eb0ac5 0xfac5ae471d94f6 0x1c7437b86fd114b) (w 0x71605781c48def 0x288a38ec2e70fc5 0x2a242a686470ef2 0x153623982e7070e)) (q (w 0x18c41d2824b0905 0x2412125c7790e86 0x90c3a7835d1672 0xd760cc8a190976) (w 0x16b451c815b0f51 0x100c20a8b0b064a 0xc0c04a8b008907 0xf1c1d2847f0696))) (q (q (w 0x1d141f886690d1a 0x56c35286ab0d5a 0xb9c39d86710a9a 0xe1c26584f3082a) (w 0xf1c1a58b028977 0x1d0c3a287b90d12 0x25404e86650cda 0x12ec29589a908fe)) (q (w 0xe1c17384f3082a 0x12ee150834b8996 0x237420c87b913e9 0xda417e887e8c63) (w 0x13cc23f84830cda 0x132c150838705ce 0x2d344c08a908907 0x1644ba473b87d6))))))) (q (q (q (q (q (q (w 0x242c39d80a30016 0x114c30286d10dae 0x2fc1a5460587d6 0x114c07786d101ee) (w 0xe1c265863107d6 0x2b9a1a5c0ef0542 0x1aac1f8834b011e 0xa841c386050ce2)) (q (w 0x23c4d4434b81de 0x242c3e382e701ee 0x304061848287e3 0x1b6c0a383f10976) (w 0x14ac39884cb0c62 0x3bc1c383eb0696 0x2b721f8c5a10697 0x972241c14314d6))) (q (q (w 0xfac07d8b4d0146 0x6644a4425d828e 0xfc61f887328977 0x242c5a689810f85) (w 0x26c36983eb028e 0xfc43934605811e 0x2d1c01987ce87e3 0xc6418f83690a1a)) (q (w 0xa844498581073e 0x191c3a587790602 0xe1c54486490c52 0x18c64bc8aa8863f) (w 0x1de433a8979168d 0x191c324852b0312 0xc04544831f1116 0x18c2338c233070e)))) (q (q (q (w 0x14ac2b581890cea 0xc7c338888b0c92 0x8cc1c383011512 0x1e84594431f812a) (w 0x1cf417e864e8c63 0x100c2fc8745078e 0xe1c2fe8253082a 0xa641628a408ce3)) (q (w 0x1d2c521826d04a2 0x193432385ed0c06 0x2cba368c2330542 0x2bf239dc61d0c06) (w 0x1a442ec8821043e 0x188c41786030e8a 0xda417e83190c5a 0x6a451c839f064a))) (q (q (w 0x29823e1c0ef0466 0xfac50447cf8332 0xfac441487f8986 0x8cc338831f0e5a) (w 0x114c398887f0e02 0xc7e05f80ef0542 0x1b6a0c8cb3d0321 0x1c0411980f104ba)) (q (w 0xfc4077831f10fe 0x242c005431f8b42 0x4fc1f580cd018e 0xc7e18f873287e3) (w 0xc92338c53b0921 0x15ac51c8625153a 0xb9c41c87671476 0x1c9c1c3840b10a2))))) (q (q (q (q (w 0x102c15087010bfa 0x3bc067871f0ecf 0x7ec46c487f863e 0x2a7439687970932) (w 0x136431286730976 0x14ac2b5856d1476 0xefc41c82e709e6 0x1c9c1c3840b10a2)) (q (w 0x136607782a10e3e 0x1c7c3b3c76701dd 0x136643f831f09b2 0x25b2428c62510e9) (w 0x1fdc005487f8272 0x22c61c3898c915f 0x31226cc4d90e65 0x1ef41d283c70072))) (q (q (w 0x189431187790e8a 0xb9c1b9830110ea 0x222a46ec473070e 0x208e18188230066) (w 0x2a9c54e87470e79 0x27451c85ad11f2 0x26e23a3c409012a 0x1e8e11988190f46)) (q (w 0xb9c1b983011009 0xc7c38f4819870e 0x11c40bd891c920b 0xb7c2478a7d1476) (w 0x8ac59584e502ca 0x1cb418081910986 0x130c1df85a306ba 0x242e09d8ac286bb)))) (q (q (q (w 0x136406782a106b9 0xd760778905063e 0x2c8428d89a1034d 0x1740b581c70386) (w 0x168c06680c70016 0x7fc0d3451b8986 0x24460e381c3034f 0xd7426c831f0a35)) (q (w 0xc0c318431f920a 0xdd423087e90cae 0x3cc362804d0272 0x25436d813b1392) (w 0x8cc3d185fd011e 0xa840d483870e02 0x3bc23c851b8816 0x13641ae8905063e))) (q (q (w 0x23e41d0431f8e66 0x1d643cb435d9552 0x94c161829d05a2 0x61c2f6860304da) (w 0x8cc544888b0c9a 0x18a40cd41878602 0x17e42ff819b8e8a 0x18e40cd863e89b3)) (q (w 0x18c602680fa8337 0x161e1b985870e69 0x1d661d1877b08b5 0x1f3a3bdc37d08dd) (w 0x29ea06fc0df0aa6 0x130c47347cf863e 0x130c1a58726920b 0x229418f83eb0ace)))))) (q (q (q (q (q (w 0x24761f5879a8697 0x26cc32983f104b9 0x1bfc1198483011e 0x159c26188e5123a) (w 0x3bc1c3834b07d6 0x2374396425d863e 0x210a1a5c71f0e62 0xd2c07743f18816)) (q (w 0x1f3c18f888d04ce 0x97418f89050e4e 0x65626281948697 0x120e38f84790ecd) (w 0x2a223b3c4c30ac1 0x1cb428d80bf0da2 0x17f404e8095070e 0x1c0407782a10816))) (q (q (w 0xc7c44684830e3e 0x976399834b04ba 0x298218fc5df154d 0x2214476434b8a9e) (w 0x146e01983208907 0x165c29385411559 0xe842b7847a8a4f 0x115c14a86210a2e)) (q (w 0xb6c16a833108b2 0x1d2434686130ef2 0xcc6119826d0c12 0xb0c1628b050f2d) (w 0x1e843bc81590662 0x1d1c1d043318466 0x10ec21e83871552 0x18a428d447b812a)))) (q (q (q (w 0x2ccc18186491116 0x1a3454689e88a37 0x18fc0cd80550bda 0x1a142e087150c86) (w 0x1694554874708f6 0x6a41c3851b1472 0x10ec21e83730466 0x11ee077809d012a)) (q (w 0x3041e08aa91009 0xff43e1456f8186 0x117c22d82d10812 0x1d142f6865504da) (w 0xe1c39e851b0c9a 0x3bc04a83730466 0x94c168845e8b83 0x17b4301865504da))) (q (q (w 0x8cc39e864d0e8a 0x20845a083a28da3 0x17e430087450f72 0x174e2d285d303b6) (w 0x181c3448a8d0a1d 0xbac3f1866708e6 0x23e44798325099a 0x1a3428b46858d0a)) (q (w 0xe8426a821f0c7e 0x23e447983250be6 0x27404a8a390b5a 0x195c277826c8f87) (w 0x1de414e82950bda 0x8cc1d289b30c86 0x7d414a87c289df 0x23cc119826b0e76))))) (q (q (q (q (w 0x18fc34686430bda 0x1cee51c88f90742 0x1cec16182c50f85 0x1e8417481da8e77) (w 0x222a0edc779074a 0x1fba3e1c1890612 0x2c8a3e7c2c3058a 0x2ce428147e38586)) (q (w 0x27ea15ac2b51012 0x138415a81231672 0x8542fb41238982 0xad64808692842b) (w 0x140e12e859d0e3d 0x1254293843505ed 0x594276890b057a 0x3a439386db0986))) (q (q (w 0x644396837311ba 0xefc1ce80cf0976 0x140c380857710ee 0x1cea0c8c0ef04ba) (w 0x30c51c8aa90d0a 0x10f40d4809508f6 0x15dc0c888770876 0x974281838701de)) (q (w 0x21dc17384ee857b 0x10f42bb843b057a 0x3bc12e85030322 0x76c3034527870e) (w 0x16c42eb85df031a 0x146c5538325030e 0x6a41b982e905c2 0x10ec43b84ef0466)))) (q (q (q (w 0x140c0c8843d0aee 0x149c1c380ef04ba 0xaf41b9856f057a 0x64443b843b087a) (w 0x97428183870aee 0x17043a3898a830f 0x15dc43b81870e7a 0xe1c07781910a06)) (q (w 0x4e4191418d84ba 0x272407986c5009a 0x4ec0c3818d017e 0x6443d186db06e6) (w 0x15dc43b838701de 0x636047850304ba 0x279407981b70695 0x170439680bf08ee))) (q (q (w 0xe7c42382e70b0e 0x21dc0c383bf05be 0x1b6c09d808f1686 0x140c2bb83870f46) (w 0x6de12e80ef0322 0x6dc0c680c31045 0xe1c07781910466 0x2a7447c845a831b)) (q (w 0x4431486570b62 0x1ea4241863f0ef2 0x3040618387074a 0x174a008c3730da2) (w 0x30400882e905ce 0xdcc0c686d10186 0xe1c0c8823310ee 0x9742bb80ef0352)))))))) (q (q (q (q (q (q (q (w 0x1c6a008c1870a06 0x11b20c3c6fb12a6 0x22340c3418d87d6 0x1de43a187e48323) (w 0x2a242a686470ad2 0x6de23982e7070e 0x1d0c12585690fc9 0x13e40c541db8ef2)) (q (w 0x76c33988d90ec6 0xe1c1738473036e 0x1c620c5c09d0602 0x62c38089050c0a) (w 0x92e37b81910352 0x19cc43a850d0ec5 0x11cc4d481db0c4a 0x241439342bd85ce))) (q (q (w 0x92c15e87010647 0xe1c0c883010dee 0x646008825d01de 0x1cc2125c88d0e59) (w 0x1cc20c5c1a90316 0x1c0c191818b1032 0x3bc0c887010496 0x1c4a0c5c01104ba)) (q (w 0x26c36d41919232 0x212c15e842d0647 0x159c26183010e4e 0x22941f587310a72) (w 0x6441c3871f0e26 0x92e008824a8323 0x11cc43a81db0c49 0x1cc4393884706e6)))) (q (q (q (w 0x26da15eca710ece 0x6dc0ed80bf0c4a 0xc041c3847305ce 0x1b1405f89c88697) (w 0x1cc42c3887f08f6 0x164c45a83fb0992 0xc0415e85390b2a 0x4ec047834b0e4e)) (q (w 0x6441c387a30db6 0x974008818b0496 0x10d4196446d81de 0x48e4ab81230846) (w 0x1e34488805d05ed 0x1364128814d0ce2 0xa4c091873106e6 0xd2c39384c308da))) (q (q (w 0x99c1ce808f1686 0x1e8c36d813b092e 0xaf429d85390466 0x62c0c8824b0602) (w 0xe1c077825d0022 0x19cc26481948697 0x76c4d487310c4a 0xe1c239881905ce)) (q (w 0xe9442a8254832b 0x1cc41b9819b09b2 0x65439384c30246 0xaf429c853b0696) (w 0x1e8c11986db0602 0x62c12e80110322 0x46125838701de 0x48e23982e703b5))))) (q (q (q (q (w 0xf120c5c7bd04fd 0x30c3e141919026 0x55417387a6832b 0x92e3d283a283b7) (w 0x222a12ac4c90c69 0xb3212ec1810606 0xaf6282836106c6 0x83410784510d85)) (q (w 0x22ea1a5c5070412 0xdd4460436180a6 0x19942f3818a88a3 0x11cc0aa84810cde) (w 0x1bb44208a728317 0xaf615e834a88db 0x1eb21a5ca2b1265 0xb9c0ed847b8a66))) (q (q (w 0xaa434b41db82aa 0x162c53383a08907 0x15c42ca44d987f6 0x30c0c0819089df) (w 0x123454784908a07 0x146e02284ac8a1b 0x9fa293c65708b5 0x55430485e90cea)) (q (w 0x261c28081d08a9b 0x15a627485410ae6 0x7422b7c4ff0659 0x155c54c44e989d2) (w 0x40e08181d08b17 0x17fc264866b1359 0x17060aa825914de 0x17fc10c85e9035d)))) (q (q (q (w 0x2740ca8251144e 0x170411981830a9a 0xe1c2af85390e02 0x22d210cc1550b36) (w 0x138429c853b1466 0x29022a6c4bf0b36 0x2acc4a18a8b0586 0x190c0a781530bda)) (q (w 0x8cc1c383a30496 0x108c2cb424b8306 0x76c39345c18ae2 0x1ee419945d3870e) (w 0x48c180866d0c4a 0x1c9c3968847159a 0x5543204333870e 0x166c26485690f82))) (q (q (w 0x139c2b789868ad3 0x164c36d85410ae2 0x166c1c387270ad2 0x166c19985d30136) (w 0x2c5c53c45418ba6 0x9422b4c7b9153a 0x23e430187ab0a66 0x2c5c53c85b10c86)) (q (w 0xb9c34d8625153a 0x25404e838702aa 0x18162e982930e4e 0x18142a084b90665) (w 0x1506378859b0ba6 0x312302c59b11cd 0x6dc0918625162e 0xb9c30284b9030e)))))) (q (q (q (q (q (w 0x99c2cd838703b6 0x48c4a987188247 0x61e0f988088247 0x215c2738a651621) (w 0x1b6c1f5842d028e 0x21a0dbc59b0e3e 0x6da043c4b90b36 0x6de1c381db0136)) (q (w 0xfac09782190e59 0x9fc39642198b36 0x86425c81550e02 0x1a6c33985e50e3e) (w 0x48c17381b70526 0x1baa091c7270a82 0xfac09741b792a6 0x137423f412f8972))) (q (q (w 0x30420b87430b4a 0x2d2c54986730186 0x5440ab863b11b2 0x11b404f84730306) (w 0x6dc373812f0dde 0x48c37688410dd6 0x142c2bb83870a82 0x15344c8409f8b36)) (q (w 0x15a204fc6e5013e 0x48e1738387105e 0x11ba097c4b3131d 0x2cf4308413f827e) (w 0x6de06780fa82a3 0x201a10cc5af1661 0xb140be887d00d6 0x1854587873c882f)))) (q (q (q (w 0x1f7c2fc87a10e8a 0x140c2d78b3104a2 0x8cc0aa8223070e 0x179443e4417882e) (w 0x28e406181810662 0x105c21e843b0d0a 0x25404e8577070e 0x2cf408141818446)) (q (w 0xd2a081c59709da 0xe9416f850d000a 0x13d44f786890ef2 0x12d423b89a111ce) (w 0xe1c1df854f0ba6 0x1cd4396433186e6 0x105e1c386870e8a 0x193426f860306a1))) (q (q (w 0x1cd427b840907fa 0xe1c0ed85770b0e 0x145c28a872d08db 0xdcc1118331082e) (w 0x17840c743318e62 0x21f40da81f5009e 0x60409185eb0d22 0x25404e872702aa)) (q (w 0x125c091c22306e6 0x2c5c54e8a768303 0x1dfc22d8417873e 0x27bc34586910fce) (w 0xdcc0c089a109ea 0x1cd41cf89f28303 0xdcc1c385870602 0x1cc40c0872d09bb))))) (q (q (q (q (w 0x268c39341818662 0x48a198c38703b6 0xcc424b87311346 0x2c7c089878a8663) (w 0xcb40d2803d00ea 0x17042a2843504f6 0x20fc27685930b32 0x99c2a980cf040e)) (q (w 0xe9203ac13b0872 0x66c0ca888b16aa 0xc041c382330306 0x1d410388088227) (w 0x44c03ac701019e 0x1b6c39687270276 0x3a421d843d0872 0x13b61c381db06e6))) (q (q (w 0x66c0ca8a3906b9 0xd7604a83870466 0x1b6c396813b00ea 0x10ec21e84390666) (w 0xdcc074833109da 0x1e5a03ac1810e62 0x1d43724181846a 0xcc61f589d280eb)) (q (w 0x1c9a199c33d0d41 0xcc61c381db0662 0xdfc31283610d89 0x15c4149832d0d36) (w 0x11bc0f88727108e 0x51c53289d31096 0x26c36d83eb085a 0x1d438f8331011e)))) (q (q (q (w 0xfac09f41f18e62 0xfec1b286db027f 0x76c53985ef0136 0xe1c393884702aa) (w 0x94c06082188663 0x1c0411985b90186 0x1de41d282e912a6 0xf0c32686470c06)) (q (w 0x127a10cc301070e 0x192427c817f0cea 0xc041c383c30432 0x92e4d8824a8433) (w 0xfac12589530e01 0xcc423c82190872 0x7c439680750e3e 0x179c58942198e62))) (q (q (w 0xf0c05f864d01ea 0x8cc0c184390322 0x51c216870108d6 0x26c36d83eb12a6) (w 0x88c1808219011e 0xe1c398872d0e3e 0x164203ac1f100ea 0x1d437241918666)) (q (w 0x7c617b850c80eb 0x2b446b4219800a 0x1434248813b0b1a 0xe9426c82df132e) (w 0x13d44f786890ef2 0xe1c25a84771342 0x167438f857710ee 0x296423685168497))))))) (q (q (q (q (q (q (w 0xe1c39a86490d1a 0x137a198c3730446 0x1a3418c851705c2 0x151452643338c52) (w 0xfec22b810305b6 0xccc30c863f0eae 0x81c404883f03a6 0x44c09d8701019e)) (q (w 0xcc421c843d0876 0x1c9c125872d0602 0x1b6c111838703b6 0x15dc43b837301d2) (w 0x2132081c59d0e3e 0x10ec55487ed009e 0x105c1d0845b087a 0x1a443bc87e70efe))) (q (q (w 0xdcc1c386890d16 0x26840914113812a 0x3145694123892e 0x20b442681850c46) (w 0xd7409d8b1f009a 0xc0426e84f70876 0x296427a81230e5a 0x1b6c081808f0226)) (q (w 0x1c7c111837301d2 0x16742bb838710ee 0x7441218088818b 0x31403a40e9967a) (w 0x1d604f86f10dca 0x2c2404fc83111d9 0x13dc56b400f801e 0x40e3c182dc818b)))) (q (q (q (w 0x53c12841138272 0x61605688868247 0x22e04583f70735 0x9720e9c04f0365) (w 0xf741c141db8186 0x92e11e8816840f 0xf4212ec557122d 0x106453f43318ab2)) (q (w 0xdfe224893686bb 0x29d2083c009020d 0x55413f4383897e 0xe6e15d80a884ff) (w 0x122c4d78005127d 0x15142cb854b0776 0x2ec132843304be 0x1a3c17c40bb8576))) (q (q (w 0xed41a18567090e 0x109c2c883e50a7a 0xeee2ce86b30a72 0x41a1bfc3e106fd) (w 0x28c08c41078656 0x2c0cf89aa8233 0x2e411e83c38a9e 0x12dc38f40b98736)) (q (w 0x1c9c39886db12a6 0x25ea1e8c0b9010e 0x2684206837309ea 0x1b6c38f8223026e) (w 0x12d4473859d10ee 0x1b9405c857707a2 0x266205cc075070e 0x942ae874f019a))))) (q (q (q (q (w 0x22b407e825f01e6 0x1b6c15d81c5015e 0x1343628b3709ea 0x23b41b08a59096e) (w 0xadc398871f0446 0x18fc314868d010e 0xe1c3938847074a 0x1d7415e43618a9e)) (q (w 0xe6c456813b02e6 0xa1c38f89a1010e 0x118215ec54f096a 0xaf436d8137081a) (w 0x13d44f786910efe 0x1c7c39883731342 0xd8425a8287010e 0x2e4372854f077e))) (q (q (w 0x6b44ce40b980ea 0x2b9c4d388d10c72 0xc041c38727108e 0x21240b780e886c3) (w 0x92c3e388cf0fe6 0x154c39686e506c2 0x3a605c807504ce 0xe0e4c8853b0705)) (q (w 0x97c07982310ae9 0xe6e15d80af028a 0xe6c36d840d0ead 0x66c02680530d8a) (w 0x60c38f8373105a 0xe1c1c187310602 0x6ca0cdc39d06c2 0x190c05f85e715c6)))) (q (q (q (w 0xe6e0c1875710ce 0x299423584eb0889 0xfec1cd43a58b22 0xfac29c8143074a) (w 0x88c0cd859d056e 0x1c041b083830e62 0x3a41ce872d0dca 0x13a205cc0750172)) (q (w 0x20242ca85990ae6 0x2e600880b881d3 0x66e3de85e904fd 0x13f213fc9230939) (w 0xb0c16282fd15aa 0x208452c8aed03be 0x1a3416e82db0e6a 0x195432d861d0e8a))) (q (q (w 0x88c1c3845f0cc2 0x1ac0d741df86e6 0x60c5a5406b84de 0x23c5a48074856f) (w 0x1aa1b0c5530172 0x22b412f814d0462 0x71459f406b8576 0x1cb44238727156e)) (q (w 0xe742cd80870706 0xfec5364087870e 0xaec09d80510c16 0x1c9c25b86db154a) (w 0xdcc124808f070e 0x60c416439b8dca 0x2a9439680510602 0x9241df8109057a)))))) (q (q (q (q (q (w 0xcca1d2c7010186 0x10ec1e0865b09aa 0x11844388aa7087a 0x4dc20685ad03be) (w 0x11e41d286db0132 0x15dc04080c30736 0x1b9411183730e02 0x13d41aa80788667)) (q (w 0x296403980cd0aba 0x1a2436280f30242 0x23bc1968139009a 0x108c21a82d914da) (w 0x4ec305811707f6 0x97c012817b0a92 0x22b40e2806b0e5a 0x12dc36d833f0576))) (q (q (w 0x9241c388470e4e 0x21c398822306e6 0xaf439640258dca 0x1c041df806b0306) (w 0xb1434084fc80d7 0xb6c544803514b2 0x18742f387450d1a 0x10f433086550cb6)) (q (w 0x4dc20681df08c2 0x1ac36d80990126 0x88c199802508f2 0x1c04043873106e6) (w 0x92404783870dca 0x2e403a83610e3e 0xd604f81b4804b 0x291a035c05b01e9)))) (q (q (q (w 0xfac4a8853f0d32 0x1d401280b9011e 0x50c3af80f6810f 0x254429f88cd07d6) (w 0x2e4047808707d6 0x1bc2012c075004a 0x2d4c16640758646 0x17b433a8678810f)) (q (w 0x22a204fc64d0c92 0x4401240b98b36 0x87c10b85f6804b 0x11dc518812e8243) (w 0x1774019818e838b 0xa5414e81f90392 0x77e217832c831f 0x21bc22f42bd883e))) (q (q (w 0xa601483bc859b 0x1f2033c0670015 0x1ce039812d06ae 0x17d2100c20103a1) (w 0xb7214bc2970546 0x75614e825903aa 0x2902151c2f10659 0x6d216cc155029e)) (q (w 0x8cc16c424d849a 0x18742f3824c85b3 0x16942e280a0849b 0xcce1c78ac48143) (w 0x40a007c019001d 0x2862081c3730446 0x89c35b433f819e 0x14c0d943558446))))) (q (q (q (q (w 0x1e6037807886af 0xd6619c83590659 0xcb21b0c0c31205 0x11bc532862f06fa) (w 0x50c2cf83e7084e 0x1a6c25282588737 0xf4604b85ae874b 0x9621fbc2f9142d)) (q (w 0x13404781b50fb6 0x1c7a20bc0fb01ee 0x8cc57244238776 0x10d64d28566885b) (w 0x57a222c097062d 0x12cc0e2446d802a 0x49c1fa812c838b 0x2b92039c07100e6))) (q (q (w 0x62e119818b114e 0xfd646c802f1129 0x255a237c3e9095d 0x13fc1d782a30ae2) (w 0x2e427089a1132e 0x9bc298827e890f 0xfa421a427f9116 0x122e4e08258886b)) (q (w 0xfda252c18311b1 0x1e6a1fbc4270d1e 0xfa42b344af87d2 0xcec2a183f68967) (w 0x236a0c8c4270322 0xcee1f2842712aa 0x62e33b86030315 0xfde286832705ed)))) (w 0x75e2f3818303ad 0x2a6a26ac36d0be1 0x104423044d9852e 0x274c36d09bb)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,216055242866692),(7,4169401036213244305413),(8,11342110805),(13,127006949040225),(14,118757994446981),(17,594278926303732231058777817224),(18,16979255381),(20,8117540287062857785477),(21,8560320698774942154901),(23,2941225),(26,34155733378734739530481672),(28,1612345298024325127),(33,126457663250575),(35,9076798002144061571207),(37,7305658333200229924999),(49,2048751176628746425861783922286597),(51,707145415577936006),(53,7969714098256210960517),(57,4543789646985258791548578461524104),(58,98966516178965),(60,7674566190327542120583),(63,7674638251220450508936),(67,8191174121176740053134),(68,12752183474),(69,117661972979867),(70,7748456756011550802067),(79,12654930343813439741990),(80,3099179116718851145732),(84,103366241001619),(92,139104396042456),(93,139102516584605),(94,954862087519248519),(98,34156250045217882449068076),(109,14429642884),(111,8523413693229625057431),(112,999917878962151559),(116,9445872508950931685533),(119,92914571714612),(120,562996686222671901),(129,4169401061503286976544),(131,999912927468421255),(137,3579091732649117876241),(140,999920074294010003),(141,999917878961578119),(142,7564052382712138514580),(144,224857711657009),(145,11363464594523139973161),(148,135803981824147),(149,1139543212446908631),(151,1085497268072390820),(159,1153045214430625949),(168,127005875339414),(172,1387164214124494893),(174,37783101282035265012547652),(176,14315123789751604518916),(182,1062977070576205924),(187,8412530547011919970436),(192,27203708975707367282163756),(194,8117414157133615865989),(195,139100905775151),(197,7282018949484845723486252287041577),(198,1153045214564843680),(199,30829932964675598999150601),(200,633901773527669425848832401617),(202,3800421137435417001991),(205,128463605808585524549951529),(211,1035927981732978822),(213,792375319181330021054232731685),(219,118759538032776),(226,72846488535441619373424808),(228,216057927548972),(230,1318928),(233,1333091880732508167),(234,11807303344999421444116),(235,130879428305966674848686121),(237,3210102794234831904775),(239,1139532216391082190),(246,125908578394281),(247,99517480599709),(248,5132024103121443089840328007811204),(250,1657386790648406055),(256,105015844151468),(259,122060220833975),(261,14563328084),(266,1012731668488676748207876997137),(268,5132024103121443089840328007811207),(274,508966136084504593),(284,15237573608719084118071),(293,125906363785349),(294,130868175544350745624223752),(295,11363464595622852853780),(298,13135149189122788597801),(302,8892375605650314944687),(312,427891448395448396),(313,9731907624),(314,104465886920854),(318,1589797059492626440),(319,31133049903827740552118294),(320,155039394127890),(323,16510681313),(324,131955958874196),(325,972865490374688784),(326,1108009767241474203),(327,3579082714453471658001),(328,9335097462319832473764),(331,222105442828317),(332,208915598639163),(337,1031444175731146949),(338,14020966716625668907040),(340,11363433064927097757716),(345,3023169),(346,202863922249760),(347,31133566489237841827405846),(350,139103053717710),(358,34156213124710336557350944),(361,153522700714261451710388240404),(364,51509349549918677013035279974718914564),(374,563012082606710825),(377,8449599696438547349637),(378,2287666510258040504352),(390,122060220833927),(395,11363649242107861958661),(399,1328615222764298316),(401,85767611654165),(402,224306412503116),(408,8191327264456335212694),(409,1540282755446136851),(413,9445872502354197782676),(415,127005875388585),(421,4990064567963310287404147288637574),(422,180326282944580),(424,1387137825308483604),(426,92368641335345),(427,1333091880732508177),(428,131406270963909),(430,4612068857384486019092),(432,11437373169107428777991),(447,15503990999),(449,139104396026068),(461,139104395993301),(466,69292256807205571728195901653097193508),(467,15827720793143261036564),(477,16980386005),(481,1040432131183100036),(487,999917878962077846),(488,14942101406429315481606),(490,139104396026076),(491,9076798001593969074199),(504,4612194980717128228946),(506,31133566489221897969254408),(507,5132024103121443089841977275252868),(508,139102919516317),(514,12752183462),(523,534838459538362331154197323812),(526,77379554476576516559077533),(529,16980287584),(534,11363649245956488470569),(538,140751784026280),(544,11806425148020893155345),(546,11363649242107862032389),(552,1477234008655208465),(564,68010194893611054185111712),(566,10773348923201055662093),(567,139104395894953),(570,224307217989731),(573,30528513261094473547677716),(577,762589200042650528713487319046),(578,13134644792563807584292),(579,77380587593332083373285473),(581,1607818055877165076),(585,7707882691215480920226931841933372),(588,1612349146651181143),(592,9076870068535266394311),(593,163282174902280),(594,13208332683068834242601),(597,1071984270166769830),(599,17181614263),(600,9076838540031285583911),(601,17181769941),(603,4169419077552741957661),(605,1040449173949063318),(615,34156176249234388490338350),(618,1769967985911013454),(620,122113313945007991782899741),(622,12986944721041012031517),(623,37480722248671019093557292),(627,9445872508949925167261),(628,1585320400316006429),(631,1153060607593504956),(633,37782916814591228576940092),(644,596758434119235748101247860910),(653,74357498236005667501695111),(654,972895731307806868),(657,15503917225),(658,77380144848956866029813934),(659,1873550777609060432),(660,121510263562405),(667,1896082519909613618),(695,1085498917339742412),(703,114861087508179586625601596),(707,34155954870293305429254226),(708,3579082725449863135264),(709,8781695141205171814550),(723,228702445502496),(724,213858904293420),(725,1441184868859117585),(726,218254266122244),(727,222652312633348),(728,224851335888900),(729,7748447747163028619411),(730,15385147558008749203476),(731,3579082725450534387744),(733,11400650838089163833364),(734,1445717610041311280),(735,1860020734655873062),(739,2629943),(740,3318043),(741,3416349),(742,9445872506201682968733),(743,3514653),(744,3547421),(746,3219749),(747,3252517),(748,6247229764068414440926157362839558),(749,9113736533434378395812),(751,3252519),(753,9298019300196190748820),(755,3547433),(756,3481897),(758,3547447),(760,216060075294796),(761,217707194990636),(762,222105241501740),(763,224854020571180),(765,4611965271844411719712),(766,4612100396326377136148),(769,3547445),(774,29319845686890777704398856),(776,1040435979809554582),(782,3547457),(783,3252549),(784,222657145061452),(787,4612194980715181514760),(788,3481929),(789,4612235505416387600413),(792,118757994446857),(793,100616052572296),(794,13134568224770857803817),(795,107605761594952351419375657),(798,15571017941),(802,9076843046387410083975),(805,15237506057473788264470),(807,432397797070323788),(809,138548934582325),(814,12544348967910376710164),(815,17181712599),(817,762589200042650530362150666244),(819,15385071001765033975876),(820,3449189),(821,3481957),(826,3481959),(830,33853944789827131569438764),(838,3481969),(839,990910679573217413),(842,1860053722890649650),(843,762589200042650530363560067078),(844,8412530547011919970441),(845,15385039458423552778281),(846,11843372695856515293204),(847,8560329705973257527465),(849,633901773527669425848832401556),(851,12544348966810663755796),(852,117107988775046),(857,140753998979285),(862,16175128801),(868,81919253839900),(884,1139529467276443805),(904,1035945576267300947),(906,3394583760616229994504),(910,3984951637365872042066),(913,3121509),(922,1540287703718486098),(923,12618036870511105556559),(924,104465887043734),(927,114860497212369227316109380),(928,4612194980716792684580),(929,3416421),(930,3383639),(932,3383607),(933,3416445),(934,4612194978516762591264),(936,14295408774),(937,15101321420),(938,77380587570808037050065044),(940,29319919527918515348176916),(941,12147925126),(943,1237124),(944,123709554868360),(946,990910679573217461),(948,1153051261475979388),(949,563012082002665504),(950,74357239914028594649227462),(951,2892119),(952,1544781406935744532),(953,37783433305389451108974621),(954,1616848896913981462),(955,13135613059886018633764),(956,3416405),(957,77380144799410672119685280),(958,29319919527919614859722784),(959,3514721),(960,2892097),(962,2629941),(963,135802303979668),(964,86321730322568),(965,999885439275024526),(967,2023510),(968,1661888742552027174),(969,12147925076),(970,9999908916),(971,3320765255823988736044),(972,9076811514592278274246),(973,17181638839),(974,846776246285156484),(975,1657393389933207569),(976,3416373),(979,25692699239112873404039188),(982,30528992889958886600376340),(983,37783433282889047305846804),(984,9335160511064878760114),(985,169878573416480),(986,128150748948012475185659933),(987,34155733486841473364394004),(988,3514709),(989,1013428677844189334),(990,3383655),(991,116010759012502),(994,12282159236),(995,10134519862),(996,37783101318059662709833774),(997,31133455808773400576704534),(998,34155880916661280966967316),(999,2324537475457372700676),(1000,2213848007116409012244),(1001,118757188182025),(1002,86321663099012),(1003,10537312390),(1004,563017030140674077),(1006,1391638675888324644),(1007,34155880916661281571020838),(1008,972865490979455109),(1009,222105577119788),(1011,3449161),(1012,3579082725450534092808),(1013,1531292599561445461),(1014,3320805793169309999122),(1016,76171182117838041390874820),(1017,139100905971886),(1018,3449129),(1019,1107994922022486151),(1020,1878069772278267964),(1021,1589839396126556220),(1022,37783433305410893599178784),(1023,1387141674270367780),(1024,100617461989524),(1025,2793801),(1029,13134536697924198768681),(1030,131957435981998),(1031,1107986125795016852),(1032,15237474527328594223145),(1034,10920927384338698674214),(1037,37782916796576829731733536),(1038,3579091739246321958944),(1039,1387177408264028180),(1040,1540282755446382662),(1042,2287666510258040471572),(1043,1387141674270367764),(1044,37783433305411993916112928),(1045,4612235516959716245536),(1046,4169401048307872350216),(1049,2951794330158475034632),(1050,1108005919353659542),(1051,1531279404817883218),(1052,37783433323425292444385340),(1053,3800484193329906098198),(1054,114860497212360430753120276),(1057,4612194980716792684626),(1058,9076653868811292082326),(1059,15301517381),(1060,103366375415972),(1062,1477242806694625288),(1063,1031424932129906845),(1064,1873552976028237894),(1065,3579082725450399875080),(1068,17181630677),(1069,8486452634044358377606),(1070,1477242806694625348),(1071,118758464290951),(1072,1441214007326662688),(1073,217709342736460),(1074,103915996954781),(1075,3800443658184345960468),(1076,1711436584052219964),(1077,114860497212360430753185852),(1078,15385147558010427047996),(1080,34156139337732942207516704),(1081,34155881083315910609518624),(1083,17247993968),(1084,29319587432472643843104788),(1085,623994323909329235074583462020),(1086,10920981453922841731110),(1088,99517749108884),(1089,15504023768),(1092,12544222866021097775172),(1095,132506520838327),(1096,8560320698775009263749),(1097,1711436586065690677),(1099,972877037261029509),(1100,1711436584052031539),(1101,15790975927630359339028),(1102,37783433354946641343717405),(1103,16510681301),(1104,7707625167042179892444456842395668),(1105,594278926303732229409510375560),(1108,140753663484120),(1109,132506655138008),(1110,139100368961693),(1111,9076694401208206639236),(1112,3800484194429753286741),(1113,108211478892374323542409238),(1115,972894631594852533),(1116,124807187701924),(1118,124806717800596),(1119,118211795779765),(1121,1040432131183132807),(1122,131951059410985),(1123,85770296336469),(1124,7674638256168252801159),(1125,1711436586065502237),(1127,1107986125795221654),(1129,9482639885313399488648),(1130,117112149426308),(1132,1612345298226176038),(1135,7969952822021810364549),(1136,118759538032788),(1137,1130533264211607716),(1140,2213848007116409045024),(1141,3136320334185749331972),(1143,126037453485803870320500804),(1144,31131979875570177766735876),(1146,1139540462862303411),(1147,1441214007192395808),(1148,1837521980522930254),(1149,1396163717401862163),(1150,125358017388709),(1151,13208332681418425950249),(1155,1711436584052031547),(1156,11437229051170506792998),(1158,1878069770868924493),(1159,1603340847884836932),(1161,887312492832915590),(1162,222105241526313),(1164,2023526),(1165,37783101282035264676986933),(1166,17181712567),(1167,107606942186586264648056868),(1168,8043753310768959438996),(1169,2941239),(1170,1535794549719973938),(1171,120960709206164),(1172,12987070831177568526368),(1173,1585335794821480477),(1175,126035128889805808591347780),(1176,2287666511357552230422),(1177,609136625549358428175966994566),(1178,29319919527918515347783700),(1180,1135042362135544024),(1182,1603350193599430733),(1185,1396172513025081391),(1186,1765472634030112814),(1187,1044931881915711527),(1189,2097367),(1190,1585320401456857105),(1192,139104731537624),(1193,16980385975),(1196,5192923331761425261500518847054021),(1197,4990042280206309504228330138943636),(1198,9076770962401871954055),(1199,29319919527919614859411478),(1200,972877036052947077),(1201,100615448567945),(1202,1783474936301060167),(1203,135256105345240),(1204,139104731668696),(1205,972895729294057607),(1207,609136020532996765652402487430),(1208,74357424381469331744276614),(1209,1035946675980648595),(1211,14496702599),(1212,1612350795918622799),(1213,34156213124709237045723168),(1214,972895727750545543),(1215,1049447026616762533),(1216,118757994430599),(1217,8892375604550803300525),(1218,17181843687),(1219,1071984270166999137),(1220,12282380463),(1225,309516143240291881925116133414),(1226,720662262109577349),(1227,129757876101316),(1229,9076770979996407218326),(1231,74357424264358147099312296),(1233,17181761765),(1245,8523368657784919343254),(1246,70126147164355531113824388),(1247,9335178530960543547549),(1249,9076770979996205965462),(1250,122060220833942),(1251,36875853429412795251048468),(1253,972894631594926228),(1254,972885832145993861),(1255,30528992813381748808515604),(1256,2287666511357552099350),(1257,140752992379096),(1258,1900759),(1259,132506722246871),(1260,15571149016),(1261,17181761752),(1262,140753663467736),(1263,77682818935635852163195028),(1264,1153045214430691536),(1265,990910679572709523),(1267,13134545706772720951337),(1270,2695489),(1271,1657386792661942313),(1272,1711436585126035509),(1275,1860043277530087462),(1276,15503909033),(1278,1441205211233746973),(1279,972895727750643848),(1281,120960709206197),(1282,9076798003793396162710),(1283,1107986124788383891),(1284,15571026103),(1285,1013428673951482004),(1286,17181884629),(1287,126035018141776923609833493),(1288,139104731668712),(1289,126457663250599),(1290,1333088032106094600),(1293,117110136520868),(1294,123709555138708),(1295,118760477474949),(1296,15571001527),(1298,1441220604396478496),(1299,6287802009404685512048074960191492),(1302,886464203846024866999950450725),(1303,71335183677961894102401192),(1306,886453927976544622506294968343),(1307,1040457421293019305),(1308,1842018980395655174),(1309,15385147560759206117436),(1310,99517749108869),(1311,1013431976379072695),(1313,15385147558008279416877),(1314,1603336999258464292),(1316,4612235510914549547037),(1319,117112082825397),(1320,16980386007),(1321,116010624778388),(1322,8449563661043385147557),(1323,1139548159443050557),(1324,1657386792662081584),(1325,127557644492964),(1326,12544348973408069525524),(1327,193520556802065),(1329,16175128789),(1332,18135842874297623232413704),(1334,3726656681889508229128),(1344,128106796458149),(1345,37783101282034714921107488),(1346,1612349146651205719),(1347,10846928735012546469897),(1348,1540287703248683030),(1349,1396163716931960851),(1350,110628149976019908373700661),(1353,26296165952668867930267652),(1354,1135042362135544021),(1355,1612345298024448007),(1357,14906410396427116421152),(1359,92918531563652),(1360,562997787881807901),(1361,67103352950438941372235908),(1363,1783478785128718412),(1364,3320796782121629925382),(1365,37783101282034714451288105),(1367,10920927384338698674184),(1368,118757994422408),(1369,11437445230550093045801),(1371,3800484193329906098217),(1372,972894628238917765),(1373,1477237308465479748),(1374,116561924366485),(1375,1062977070778040357),(1376,10920927384338698674193),(1379,972894628239032467),(1380,972895729294246024),(1381,224854221955118),(1382,13134545706773861802025),(1383,13209409044479287418887),(1388,15571017911),(1389,117110606307506),(1391,1531274456680013892),(1394,11363649245956354228265),(1395,1531279404348096532),(1396,1387177408666705956),(1397,143617668984422448746939432964),(1398,1657386792527724585),(1399,1441214007326769193),(1400,12986944723789992796192),(1401,27203708975712865108762641),(1402,14647106637931078631428),(1403,1531274456545263621),(1404,15976758422209103831069),(1405,14647097629632178044934),(1406,1657386791655301168),(1407,1531279404482338836),(1411,99515802632324),(1412,1333091880732368901),(1413,1783494178157273166),(1414,14906410397526963732521),(1418,12617964804669589348371),(1420,13208364209364596613161),(1421,100615448576132),(1422,1085497268072390852),(1426,1873554075674099734),(1427,1085493419445690537),(1430,114859316620739711664037924),(1432,222105442885678),(1433,1540278906819895303),(1434,1603338098971279396),(1435,10804756496),(1437,1031427681043259561),(1438,12819292332),(1439,85768417288277),(1444,135252212621460),(1446,123705595445396),(1447,135255299915945),(1450,222855504344242878904793227270),(1453,132506722246872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753252,get4 s2753252 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753252 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1364162821305b5 0x13660298a148427 0x1f8a093c285024d 0xa1616e82d7043e) (w 0x2b921b7c36f09b9 0x15c07944ed846a 0x133c59884ec89fb 0x7d6576887d03ea)) (q (w 0x2182267c0170141 0x18841428297058a 0x13b60608af4852f 0x23642f881fb1289) (w 0x4c1774503950a 0x2a9a177c3210632 0x2c52286c2ef0c3e 0x1542e18003071e))) (q (q (w 0x2b3c18c83210026 0xdc426e40138602 0x1376037800a871f 0x127a28ac0a7153d) (w 0x9a63de864b04d2 0x14e629f85491265 0x150634d8a570c69 0x1292040c0810141)) (q (w 0x21f20c5c7270316 0x1c9c43b84a5005e 0x1b94378872d0306 0x7d2017c5770966) (w 0x18843d087f50d1a 0x10ec30a86170c32 0xdcc08182dd087a 0x288438041f58446)))) (q (q (q (w 0x84a017c02f0a8b 0x1b6c30e85af026e 0xfd4374867700a2 0x150c06180c1094a) (w 0x60c0c5827f0e4e 0x1c7c39682330602 0x166c1f486f10dca 0x1e6c380802f098e)) (q (w 0xbc263859b07d2 0x109c0c889e0805f 0xbc1cd859d07ce 0x166c0c5c435005f) (w 0x1e1c2c783b68323 0x2dc1f485650a7a 0x62c0c884c70737 0x4e435a402f805e))) (q (q (w 0x153c506418b826e 0x1e145724191805e 0xfd609b829f05ba 0x152c45b89cb11f9) (w 0x2dc1f4826504be 0x152c4bf8a1a884f 0xae42c78765077a 0xae61f480b7084e)) (q (w 0x2962213cb3701f9 0x1a2440a83190962 0x12c61b985e50c4a 0x88c25887430a81) (w 0xb7c43b87270de2 0x1ba41de85430a8e 0x15dc21980b10176 0x169a05dc3e90a9e))))) (q (q (q (q (w 0xe6a2a0c29f0d36 0xb8c0fa42b98572 0x4dc378829f0a82 0x21dc39386db0446) (w 0xbc37285770176 0xbe0c884230572 0x1eb205dc2e7125d 0x55417389cf0a6a)) (q (w 0x7d650982748323 0x2baa211c59b090d 0x88c1fa448782fa 0xcde19b84da87eb) (w 0xc4226dc4131505 0x9ec27f83cb0fee 0x68227fc4a9095a 0x12625484a70092))) (q (q (w 0x6860a982e90f4d 0x243a254c2b30a25 0xb9c48745138e86 0x123c0f48a2e8a83) (w 0x134c26585d88a9b 0x15a63f189308abb 0x153c23b84b5094d 0x48e15581228ae3)) (q (w 0x15822b9c4b50921 0x8342c545618b46 0x6760e5819d0c22 0x1f222bac3eb1439) (w 0xb522c6c56d0ad6 0x1e4452c45918542 0xc9c19c85088b27 0x6442988ae68a13)))) (q (q (q (w 0x166625f89bc8b2b 0x167e55989230949 0xc62097c4e1025d 0x272c17c45a585fe) (w 0x16e604a8afa8b4f 0xdcc20580bb0a4d 0x17e40cd85fe8a4f 0x170621483bc8337)) (q (w 0x171635586690a81 0x174e1f080d10f75 0x141a2ecc4030b01 0x82625684a70412) (w 0x116a253c3db0771 0x193c1e244ad8816 0x102c1c38b0b09da 0x2082201c403082a))) (q (q (w 0x100c1a6c2fd069a 0x18a4335848502ae 0xb9c31c863f0e8a 0xdcc05d885082af) (w 0x100e25e889e8177 0xf9c2e045e18a9e 0x112c0a181068b83 0x11e2218046820f)) (q (w 0xe1c1d088031575 0x14b4295871c8897 0x24543f182da8bd7 0x15f62f5857c8bdf) (w 0xee2302c0570015 0x994305c9cb1502 0x18be3a58b2c8c23 0x95c29785350f5d)))))) (q (q (q (q (q (w 0x226457242578b76 0x16aa2ddc7a10e96 0x1e8431745ab8272 0x18d629585808c5f) (w 0x9431dc40b0e65 0xf9419d86a28c83 0xd0c4ac855e8677 0xef43aa853d0a86)) (q (w 0x1d0c48f464b876e 0x6f407c464f8ef2 0x36c3c783e30aca 0x196e0b380250e2e) (w 0xe6c0de875f01f1 0x59c32d870b07d2 0x10bc17c8a4e8cb7 0x196c506864b0a7a))) (q (q (w 0xfa4237816902ce 0x277c24482b885f3 0xfa417c84350736 0xbe623385a28573) (w 0x1e1c2a586110ac9 0x1c021cdc3e915b6 0x73c396899f056e 0x14f41c2871714c6)) (q (w 0x2fc2d185e3057e 0x119c08a83b9117e 0x1a6444b802d01f2 0xae41f4872702ee) (w 0x96c0f384350dca 0xbe44c041158736 0xe542b2800b097e 0x6c212dc3e90a7a)))) (q (q (q (w 0x1d7c07c804d0946 0x1e3c38083010306 0xb7c4bf85651442 0x5cc396825b149e) (w 0xfa40a681151106 0x79c21a86e50572 0x25fc2b241158736 0x4541db83bd0a7a)) (q (w 0x4561f4839b03ce 0x14f40b9c5a7149d 0x5ca12dc3e90aca 0x52c362417387d2) (w 0x158c2d1879f056f 0x1d0c34481730a7a 0x1cc407e84cb0902 0x11cc12d84c5037a))) (q (q (w 0x59c29187270e5a 0xae4399811502d2 0x1c2c0a6879507d2 0x1f1413d41158de2) (w 0x84e2d7821284b7 0x72c0f081eb0a49 0x1cb448c89668573 0x88c1508a68857f)) (q (w 0x16842ce87310e66 0xb4244817885f3 0x10d647b88768737 0xae2014c02d0051) (w 0x2a344f742b9897e 0x1c04362818306f2 0xc34080cf0282 0x6bc0da80910066))))) (q (q (q (q (w 0x1e843fa868d04b2 0x185430b86190e92 0xa7c1a484350c26 0x10cc21786db065a) (w 0x142c11185a30aee 0xce098800d08a6 0xafc150862f1649 0x1c5c019873110ee)) (q (w 0xe441c980bf141a 0x3e41fd853d070a 0xb401483b901fa 0xfa40a680b5003e) (w 0xa843d087fe8067 0x20b40d888770bca 0x257442d41b18306 0x154c510860b0a96))) (q (q (w 0x3e402681b10e02 0x1cb40a683010ebe 0x1b9401981791106 0xafe38b83e90492) (w 0x1e8430a85ab0399 0x2c436d829f04b2 0x53415f86e5011e 0x168c1f981de839b)) (q (w 0xe6c25f835b076a 0x154431e83d3138a 0x5e41f480db0722 0x1b6c14f841683bf) (w 0x1cc43af80b10446 0x5e40a684bf057e 0xcc0ef81cd07d2 0xafe12484530dca)))) (q (q (q (w 0xc043af86310361 0x73415f8a210e02 0x114c0a681df0e2e 0xcc0bc88830e5a) (w 0x6c61f482490dca 0x1cc43ff82230fb9 0x1c0425f82a10306 0x6c425785670ed2)) (q (w 0x220c0f581e70e5a 0x534019817902ea 0xce1f486e50492 0xa7c39985cd0db5) (w 0x5343ff41b18542 0x5d40f581e70362 0x88c0d741b18492 0x17a415c8731039b))) (q (q (w 0x1cb40c181b10bfe 0xfa4372814d13a6 0x5e6124817502f2 0x137208fc13b023d) (w 0x50407a8077014e 0x6c615082f480ef 0x77e0c1830104fd 0x1b120f3c2ed0e65)) (q (w 0xbe4026805300ee 0x5e43af81e103d2 0x9240a6802902ea 0xcc38f83e90dca) (w 0x2b1c00540778466 0x41c0a183e90ebe 0x10a420d8425065a 0x1de019871f00ee))))))) (q (q (q (q (q (q (w 0x41e05a801f01f9 0x1c7c1f4814300ee 0x234c01440778066 0x105a0bcc0b5003e) (w 0x88c0bc87c70286 0x1ccc2d082a10e62 0x5343808953095e 0xcc38f83e90dca)) (q (w 0x78611185908067 0x3da019c0770065 0x1de3af80fb0a2a 0x41e1f48143020e) (w 0xb7c18083fb0c19 0x4c43c78375076e 0x1b141ca80a70252 0x17c0058077113e))) (q (q (w 0x13402c801f037a 0x17e1f485230e5a 0x3e41dc802d0ebd 0x7a610e87e28253) (w 0xb5c21d843d15e5 0x185422f838f05ba 0x93c30087a10efe 0xae609d86db053e)) (q (w 0x104c3b98281021d 0x8743f188770b92 0x18042e78233044e 0x1e8430a82d705ba) (w 0x2a2a087c29f04b2 0xb740878211128e 0x18544bb86c50316 0x9642fc87a10e92)))) (q (q (q (w 0x2c05886db053e 0x4a404780a7016a 0x227c380853d0f1e 0x17c1f4814d1442) (w 0xb4a087c1070e3e 0x96c20282310582 0x1c043d9824e8253 0x1b14113829f0252)) (q (w 0x1dc36d89770262 0x29c05a80b10016 0x1dbc2304129811e 0x1c5c01483fb1512) (w 0xe4409880bf0ebe 0x182c07e80f9070a 0x156c39883730252 0x53408784c50372))) (q (q (w 0x17c1f485230e5a 0x1b12014c1070e3e 0x1dc4bb81310572 0x29c05a83730016) (w 0x1c043058731011e 0x1e6c29e878f098a 0x1c7c0148a0d0966 0xcc0a683e9020e)) (q (w 0xce1c884a68053 0xa638580290229 0x1db202fc51b1265 0x1dea03bc5550616) (w 0xd4c27d4107884a 0x45609d8118821f 0x466153813305b9 0x15ca094c5a113b9))))) (q (q (q (q (w 0x1134151418b88ee 0x87605886da8373 0x1cca127c421076d 0xa8414f86db0dd2) (w 0x8cc0cd8ae484b7 0xa0605885c08337 0x195a15cc3e901ed 0x15c215fc66115f2)) (q (w 0xb4e23b89190942 0x1cca17ac4491545 0x119c4e642f98776 0x23521adc68f0772) (w 0x260407e83b70042 0xa060a384290502 0x2c042860b1435 0xedc23380f71302))) (q (q (w 0x25fc23383bc810b 0x2c4408a1b1302 0x216042854b072a 0x2140bc8a5306b5) (w 0x5e606583d2810b 0xfec20986c9076d 0x106c196435b873a 0x1d4c0c6846b06f6)) (q (w 0x16840a183eb020e 0x6360a580fc820f 0x162a1bdc59b1295 0xe3e1e5819d101a) (w 0xa321cdc7fb08b5 0x86c28b408b8116 0xa362718b1c8437 0x15441f180d11409)))) (q (q (q (w 0x1016170888887e7 0x26ea210c05700f1 0x37413d430f861e 0x237a214c559048a) (w 0x144c344442f816a 0x2162235c79f0996 0x20c005446f8b46 0x1a3c493830d138a)) (q (w 0x1b2041c39107b6 0x1b603d807d028a 0x1f614181e30401 0x1ec2100c1371491) (w 0x34c4614283872e 0x2a240c23d01a7 0x203a240c4810496 0x122624085570192))) (q (q (w 0x120624480a50901 0x122636e80250dbd 0x3c6078809b06b9 0xd161a38345132d) (w 0x1e5a1a3c2210231 0xb5c2c281f7066a 0xcd6152829905ba 0x138458e8529025d)) (q (w 0xd762d089d2825f 0x13f2169c4b505a5 0xfac0db44a1819a 0x125c16944a38286) (w 0xfce22683f285a7 0x11a0c2c1450309 0x167419d4047872e 0x5e61cc81788677)))))) (q (q (q (q (q (w 0x1422078c2ad01e1 0x2dc0b943978686 0x1136173864e82e7 0x682253c9c312b5) (w 0x155c27f41a1813a 0xa3e09c828e89bb 0xfbe2b583ef0b01 0x2072271c36d15e1)) (q (w 0xa841198a430fc6 0xe8400c8a930b5e 0x195c06180c10ef2 0xe1c494893512be) (w 0x24240d740198816 0x2ae05589e2835f 0xbd227ec4bf13ad 0x50c00e80fb007e))) (q (q (w 0xbd606885d307c2 0x15241218b2703a1 0x7e40fe849e8487 0xe1c3b88a8883f3) (w 0x127e06880fa83fb 0x8221d3c531074d 0x11ec3d343118622 0x17b430e81aa88f7)) (q (w 0x13fe12280888357 0x21ea26ec19909b9 0x8244998327000a 0x2a9c39a420988ee) (w 0xc2406187ca8a13 0x12c42388a448613 0x55431f87790cd6 0x152c44b44b185ce)))) (q (q (q (w 0x294457442f885e 0x1282289c23d0166 0xe2c55444a18282 0xe261d483a30712) (w 0x84a1d4c01f0015 0x214c330804f0c3a 0x14c441b421388c2 0x126220ac93d082a)) (q (w 0x89c08c4515818a 0x13e40bf849a8233 0x126e2e2857c82ff 0x136e09b82a709b5) (w 0x4dc15384130b11 0x14d43ba88fe8a37 0x2b7a292c1df0a66 0x298c54a45298816))) (q (q (w 0x4ec15c45558a9e 0x195c29687f88aaf 0x243432b84e28ab7 0xd9c17f85b68acf) (w 0x10ec1c6877c8ae3 0x15ce27c897a871b 0x2532035c0ad00d5 0xcd423040ad8272)) (q (w 0x127219ac413054e 0xe14298826f07ae 0xb142d443d78a6a 0x86e269821a8a6b) (w 0x1f2219ac1370669 0xd7c021457d858a 0x17b42f381ae8087 0x1034384417d82fa))))) (q (q (q (q (w 0x1e5c10b867c835f 0x180c0d587fe86bf 0xc3e187800a8357 0x39e07580e7085d) (w 0x5da075c23d1435 0x102c1d1442f960e 0x1476489851c8747 0x39607280dd0015)) (q (w 0xee01e803b04e9 0x162620584130d99 0x153c024880d0411 0x274c2d084b508ee) (w 0x91e12382828093 0xb72097c12f07a9 0x108c09742838952 0x97412184dc87ab))) (q (q (w 0x1c2a121c477096a 0x47c36d425d87d2 0x153401682f70682 0x1464246848f038a) (w 0x11dc25a89871346 0x17f404780f1073a 0x120437882a10816 0x2824399824304ba)) (q (w 0x88c141402d896a 0x12d4504411f86e6 0x90e2d189a2838b 0x12ea016c02d08a6) (w 0x13c451740df81be 0xa0e1f181c484bb 0xc4600283270621 0x7b451b838f01bd)))) (q (q (q (w 0x7b625a84770332 0xa44283817107ed 0x7b40678151033a 0x12d423b89870902) (w 0x12d45108701005a 0x1c0401683d50e02 0x7ac1888174805b 0x153c4cb818b0fe2)) (q (w 0x20320b8c4b508ee 0xa0c380419d8396 0x9741a1817083db 0x90a141c1cb145e) (w 0xc4638081c507d6 0x288438580250e19 0x7b40e2831107d6 0x716380802d096a))) (q (q (w 0xb40e286bd0e3d 0x1a7c1e580de805b 0x153c13b82750a92 0x37e25e8a090332) (w 0x203434f8549067d 0x37e06f84bd041a 0x66406f80cf0b15 0x4437a40df897a)) (q (w 0x153c44f83e30de6 0xf3206fc0df097a 0x210c17d8439070a 0x2ee20580bb0a4e) (w 0x18b206fc0df0a45 0x14c09c8451049a 0xf3c2a3805e8333 0x17e185844700ee)))))))) (q (q (q (q (q (q (q (w 0x2120e2c38707e1 0x153c2b28085816e 0x7b638080df0f36 0xae4106c96301f9) (w 0x1bc417686e484ef 0x15fa0f6c0df03da 0x18fc3dc866b0d5e 0xdfc36f82e715fe)) (q (w 0xa8417684cb01be 0x1adc17386268573 0x3f43e2804d00b6 0x26c3638147169a) (w 0x37c17682b9011e 0x16e38081ed0e16 0x225c3a08147118d 0x20040bb814d0de2))) (q (q (w 0xae6378823d0e16 0x2cc185c0a50785 0x16c378823d0572 0x1c040f680df005a) (w 0x16e1f5802d0e4e 0x16c0f6c9530e65 0x1e841d2405b8e02 0xfec2dd42b982aa)) (q (w 0x16c39843118572 0x10bc0598b4880b7 0x34e11e854f01a6 0x17fc335840b0eed) (w 0xc3a19fc6010f72 0x63c0da40e581ca 0x179447b82db10fa 0x63e11181550c2a)))) (q (q (q (w 0x9d42a5801b07a5 0x35c1f1854f0112 0x5e400d8428836b 0x67c3df41798a9e) (w 0xf3a072c0e50016 0x35c1f183310036 0x6c09281b48037 0x35c0bc80e5003a)) (q (w 0x1cca00dc70107c6 0x1f4c55740bb8176 0x39611185e5031e 0x23dc14f813b0d9d) (w 0x1fd456041798262 0x5e40a086170d76 0x88c0aa80cf082e 0x1d0c16f825482f3))) (q (q (w 0x150c07283bd137e 0x1b3c37480b10866 0x82c0bc8293053e 0x125c2aa870b005e) (w 0xb406f805b0036 0x396380870b0e62 0x2c41f4814504ed 0x12bc01785a282f3)) (q (w 0x6c38580e50e1e 0xb406f870100b6 0x63e10680f681cb 0x26c36781450c65) (w 0x14c2ca86bb011e 0x88c01a84b1009a 0x2aac1738733004a 0x153c072872702aa))))) (q (q (q (q (w 0xb438087310036 0x644298847a81cb 0x1b7c01784888323 0x4e415a879e833f) (w 0x1b1c0bc86b706aa 0x1b8c38084db0542 0x1b84398801b033e 0x6d606f802d01ca)) (q (w 0x1b8c0da81c50db9 0x39437086df033e 0x6c39880df005a 0x6c06986f08037) (w 0x6e38080df005a 0x1c7a069c02f03cd 0x2b6200dc01b00b6 0xe9c405405b8972))) (q (q (w 0x1ed412c866b0c02 0x10640aa82ad0136 0x1c7c35e801a81bf 0xdf4215813e81cb) (w 0xb9c0aa8190827f 0x67e4c2801a8323 0x16e380805b0035 0x27620dac6450015)) (q (w 0xa8431b41c58972 0x203c51e830a83cf 0x1b940f386f1047a 0x19ac06784bb02a2) (w 0x20dc321863f0c06 0x1c5c4238641070e 0x153c531805b0e16 0x39428588770e02)))) (q (q (q (w 0x67c00d802d0e4e 0x4600887168037 0x23c4b0875f1699 0x1b6c0a4815715fe) (w 0xfc420c86c50e3e 0x211c2658843044a 0x159439384b90e62 0x1ccc00d854f1106)) (q (w 0x1b9438b8387004a 0x47452a402d8022 0x2194246848f0116 0x260c280851903a2) (w 0xb4a02dc4770a9e 0xb7c423828d0ade 0xe8439382430117 0x19040128387106e))) (q (q (w 0x26543ce40e58e3e 0xf142c080bf0526 0x18e43dc87450d5e 0x2bc36284a101ca) (w 0x6436d81310272 0xfb42b5843b0402 0x1c7c1c3801b0c82 0x16ca00cc0250e66)) (q (w 0x12e408089330a8e 0x265439884a10016 0x2fc17d8373015e 0xf14410845b0db6) (w 0x44133854f1256 0x1b140a086390e8a 0x19043bc865714be 0xfac38f83870036)))))) (q (q (q (q (q (w 0x1c5c0128733005a 0x5dc02d82d2823b 0x2654250800b0482 0x261425c8141015e) (w 0xa9431085ee80b7 0x2a20a4c29909c6 0x3416a800b0526 0x2a9c31085ad122a)) (q (w 0xa4c5864151887a 0x2c00681850b5e 0x5441978437022a 0x128421c871f11f6) (w 0x1404432400d815e 0x5ec29c84ab04be 0x2fc1e3826f05f6 0x1f2439884b900b6))) (q (q (w 0xb442c085850a5e 0x6c38b8267058a 0x45605784a10532 0x1cc413680bf00b5) (w 0x1b942c08aef0a5e 0x19c08b405b8036 0x41402d82930152 0x12840a48115001a)) (q (w 0x10f419a86db015e 0xa643628141023a 0x195c3578b3314be 0x1ee430e85ed0e8a) (w 0xe7432186390ef2 0x6c32080110dca 0x94399871f070e 0x1c5c01683eb0032)))) (q (q (q (w 0x123428c87f0801b 0x11dc25a82d31346 0x39439382df0652 0x190400688370742) (w 0x941c383eb0e3e 0x207a006c02d0e2e 0x297439940198466 0xd74141402d804a)) (q (w 0x6c13383eb0092 0x207a024c4b508ee 0x1c7c1d186430c06 0xe740c887270092) (w 0x1c5c0128733070e 0x1bc411980110dca 0x21ea02dc01b001a 0x17ca033c2f70b32))) (q (q (w 0x2ba4321812302fa 0x8cc0aa8837067e 0x20842b5896481cb 0x1ccc1c387450d2a) (w 0x22c0b84105804a 0x41431c83a105be 0x11d41978329154e 0x3943938a39092e)) (q (w 0x16c11981db0b72 0x1b9400686f10c82 0x9439983870022 0x19a045c01b0e2e) (w 0x22c25a834b000a 0x394393847705a6 0xe742a781db0b72 0x1b941c380250e66))))) (q (q (q (q (w 0x1bc411982670022 0x190402d801b001a 0xa8457240058e2e 0x22e00d823300cf) (w 0x10543f5834d10c5 0x1d14314866b0f72 0x22c2fc85ff0c02 0x76c39388470b72)) (q (w 0x16c002871f0092 0x1b9400686f10466 0x9439983870022 0x161ce801b0e2e) (w 0x17c20e813f0659 0x51c39884b90b42 0xcfc335871f090a 0x6c133854f0bfe))) (q (q (w 0x19c00283e305ce 0xb9c0aa80df0db6 0x3600d81a90466 0x1464104819d09e1) (w 0x5340c5848f0686 0xf8c4e982a104a2 0x141ce82670a9e 0x15dc00d81a90466)) (q (w 0x1c9c16984b508ee 0xb7c4354011801a 0x274c28c89970542 0x1c7c20582d307c6) (w 0x34393800509fa 0x180c35886010f72 0xddc28840498022 0x7c03d88c50d8a)))) (q (q (q (w 0xd0c19e818b02ea 0x97451783450992 0x20340e58203041e 0x1a3402487310412) (w 0xb4c27a80110bfe 0x343938477096a 0x6c133854f0aee 0x360d48249073a)) (q (w 0x7c41968007048d 0x73c2828a2f09d6 0x862003c4770396 0x20342838933064e) (w 0xb4c003812f08ee 0x6c133854f096a 0x27fa003c005073a 0x23c03a86c5028a))) (q (q (w 0xd40c8804d00a6 0x4611181550492 0x1cc40088a510e3d 0x1c9c42383e30172) (w 0x6a40068733000e 0x12003c249000a 0x1e00386e513f2 0x84a006c37f0009)) (q (w 0x12dc429838b00a2 0x461b98137081a 0x14c07e81450d89 0x2bc0a68035009a) (w 0x88c00886db115a 0x1c9c42387310176 0x27e444184b90dca 0x6c2a783e313aa))))))) (q (q (q (q (q (q (w 0x1c7c00386f1000a 0x5544e74005801a 0x143c940078466 0x22a43b98434801b) (w 0x1c39886150a56 0x1c2c0aa83f50572 0x4dc00d8233000a 0x146408f8730800f)) (q (w 0x274c24784f50992 0x1c9c23b84b505a6 0x2c436d8137000e 0xa400686f104b6) (w 0x23c38f80050e16 0x142f0870a800f 0x4620186e4801b 0x153c1d883ad000e))) (q (q (w 0x1e16f80050e16 0x4200dc0210369 0x7e002870b0a9e 0xd607a806b0c09) (w 0x12600285550e15 0x894117806d0d89 0xd64264850506c6 0xbc414882a30036)) (q (w 0x12d41698891091e 0x2e4017864b10ee 0xe541c980490aee 0x153c1f483b70a8e) (w 0x249c38b82df0052 0x6a4002870b000e 0x294c1db4007803e 0x14385802907d2)))) (q (q (q (w 0x6e00282490f2a 0xa8c39382ed05f1 0x1cc404180770886 0x1bc400383e51156) (w 0x1438583ad0036 0x6a40698726803f 0x1c5c02dc8830093 0xf944558731003e)) (q (w 0x1bc4002870b000e 0x1c2c2a780110036 0x16c3724011800a 0x444938717001a) (w 0x22ac398801b0de2 0x14385800707ca 0x248406889c2800f 0x153c22985a3083e))) (q (q (w 0x1c1d983ab075e 0x2482006c0050e16 0x1c7a008c41b00ee 0xeac1d98011001a) (w 0x143858007075e 0x463f189d0801b 0x1c2c00383af0389 0x214378401b800a)) (q (w 0x1c5c01780490b46 0x148c2b286e5001a 0x1c2c00383af0a9e 0x220c00d8731000a) (w 0x1c002870b075e 0x1c2c00383af13b6 0xf6c1da4007800a 0x36c187400d8722))))) (q (q (q (q (w 0xf6c01980a7016a 0x1438580070722 0x148c02486e48037 0x6c38b83b90f2a) (w 0x62c38588ab0e62 0x7e0028029000e 0x1b9450d80490de1 0xa4003818b0a46)) (q (w 0x22ac398801b0e2e 0x7c2a580050e16 0x148c0178554803f 0x1c0c5870b003e) (w 0x6c38b80050052 0x16002870b07d2 0xf22003c2270225 0xe6a00dc0c30606))) (q (q (w 0x227200fc3ff0ad6 0xbe26584190bd6 0x1e7a019c2bf08c1 0x1bc202dc1190566) (w 0xe4c127405f8a3a 0x1b60a0842080cf 0x1f3a03ac25f0de1 0x8cc2f681ab06c2)) (q (w 0x1ee2d1894a80ef 0xa4c51d408588a6 0x21e2045c40b11de 0x1de41c440b9826e) (w 0x6c42648abe8177 0x246a069c2a11056 0x60c0e640df88e6 0x3d6161853481cb)))) (q (q (q (w 0x416012865d0e65 0x2652089c5510f31 0xed208ac13d019e 0x10f422d41178546) (w 0xfbc21f411d86d6 0x4be2b58838823f 0x16e209ec3ff0719 0x2bc378413f832a)) (q (w 0x52615085fc815f 0x1bc20a8c7390de1 0x60412941578482 0xb5c16e81f703aa) (w 0x15ac1ff882882e3 0x135c1b8881a82eb 0x190c358883c82ef 0x5ec2e8811082f7))) (q (q (w 0x58c378417d8832 0x60613086f082c7 0x1bc205bc0b70de1 0x994378418584c6) (w 0x29605286f08317 0x1bc2059c0b30de1 0x8f4378416782ce 0x67e11f86f0833b)) (q (w 0x1bc20d8c2b10de1 0x5bc378416982d2 0x6d615d86f082df 0x1bc20e2c7650de1) (w 0x203c37841cd9092 0x79e43286f0839f 0x1bc20f8c7f30de1 0x22e437841f7919e)))))) (q (q (q (q (q (w 0x82645e86f08407 0x1bc2105c8ef0de1 0x1d6c378420d909e 0x84e50186f0841f) (w 0x1bc210cca5b0de1 0x92405e422592c2 0x8be12586f0817b 0x1bc2054c0a90de1)) (q (w 0x7bc378423d9676 0x8fe2ed86f083df 0x1bc2120c8ad0de1 0x293c378417382e6) (w 0x91e24086f08487 0x1bc2124ca530de1 0x3ac378424b8a26 0x39e07386f081d7))) (q (q (w 0x2602045c08b0de1 0x53c12c40bd817a 0x217c0dd81a4849f 0x23da128c0fb04f6) (w 0x6c40c242558d3a 0xe4408b4185833e 0xf9c14041b187b2 0x121c0e985ae84bb)) (q (w 0x243c39188a083a7 0x2d605a82f284bf 0x1cca100c52d0401 0x16844a54261804a) (w 0x9960a5822484c7 0x274213bc53f0301 0x158a140c233053e 0x534249428384ee)))) (q (q (q (w 0xa0c29e860a851b 0xa4605b8a0d0966 0xa96265840b0935 0xac655886a901f9) (w 0x1fd41ab42b392ee 0x2bc07e42b58c2e 0x14cc0bf86628573 0x964129814f02a6)) (q (w 0x13940b7849482ff 0xafe26f85168577 0x1e84086801504b1 0x5bc0e640158b96) (w 0x4360fb81f103a2 0x12b2094c3eb0251 0xda428741f186e6 0x44c023831285a3))) (q (q (w 0xc62023c55107be 0x982089c2e106da 0xcac02342d39542 0x10c0964047800a) (w 0x28ec23e862e8087 0x1d2c20582a113e2 0x103409b87b6825b 0xbce012870a85ab)) (q (w 0x1c5a0e9c1d30be9 0xbe61dd82f385e6 0x74e16282c303a5 0x176211ec23d0dc9) (w 0x23c454b43038ad6 0x8d411b815302fe 0x5fe12982590a66 0x6be2c481af0db1))))) (q (q (q (q (w 0x118211bc1351035 0x1cfa09ac379026a 0x1b92185c7790e96 0x5a437241c7838e) (w 0x1d62a5807482d3 0x55e05281570301 0x7da187c92311fd 0x1d41e941f781ae)) (q (w 0x1d606a80f9007e 0x9c6271827108b9 0x1b92189c52904c1 0xea407e4319969e) (w 0x16437243279302 0xca60c1883280b3 0xf8c00280cb12e5 0xcae047817e8197))) (q (q (w 0x1b9212ec0b104b9 0x5c04041c38386 0xf42a9827a8103 0xcbe25180cf033a) (w 0x83e197820f0ae9 0x1c7a197c553039d 0x2bc36d420f841e 0x33c107832f026e)) (q (w 0xcbe4718596841f 0x382198c1451329 0x51403540e1889e 0x23606c808c80d7) (w 0x257206cc62b04c1 0x62418443358aa6 0x5604b80148313 0xd2184c99304c1)))) (q (q (q (w 0xde4003433d828a 0xb660a982d8800f 0x15a20ecc1d906bd 0x8840cc433f8466) (w 0x15042bc8a0e8333 0x1b9407784731076 0x192433a8629145a 0x191c3a18b3503fa)) (q (w 0xb9c13083871512 0x7f626286e481df 0x1b92115c22b0dc9 0x130c372416382c6) (w 0xd0e26086e48683 0x1b92116c22d0dc9 0x17437242298452 0x59e0b386e480bb))) (q (q (w 0x1b920ddc1bb0dc9 0x59437241938326 0x5ae0b586e482cb 0x1b920dec1bd0dc9) (w 0x7043724197832e 0x6fe0df86e48383 0x6920d1c1a90345 0x6a426341a58352)) (q (w 0xab420982368353 0x7f41f58b5a846f 0x8ac11481d0868b 0xd3620589f08697) (w 0x1ee430186af1659 0x281c00543558c86 0x6ee02e80590376 0x97e20c82e704bd))))))))) (q (q (q (q (q (q (q (q (w 0x3ea168c4f705a1 0x2a1abcab11636 0x57a1acc3570076 0x2ba41298017802e) (w 0x17540e4829b046a 0x266c4e181f48393 0x1f520fac5590722 0x35c07d80f712d6)) (q (w 0x171c0f0435d803a 0x27521afc2c11566 0x13b419f43638682 0x15ac26888630c42) (w 0xda615085810b0a 0xa3216cc2c305b1 0x1fd418e84d905be 0xef2146c0530fce))) (q (q (w 0x7d2178c43105e2 0xcd400541f581ae 0x39218ec54b072a 0x9ac545894305b2) (w 0x17e42ff87490bd2 0x462135c1830466 0x18d447f4119856a 0x17e430187bd0d62)) (q (w 0xb664b7899a856b 0x2aca021c043079d 0x2ae41ab430f861e 0xd5e1a08a08866b) (w 0xdae05981670315 0xb620e2c58f0389 0xfc4cd42d98722 0x1544002839112e2)))) (q (q (q (w 0x9e410281a4807f 0x37612280dd0852 0x1f5a102c0590ea1 0x91607b80fb00b2) (w 0x69e0e381a70385 0xb3c33b85e71029 0x60c2cf84a50336 0x132458585828337)) (q (w 0x208458c848f06a6 0x1d2c33a852b08e2 0x181c304830f013e 0x1ffc51387e3029a) (w 0x8cc0c180190246 0x2c6204fc2610542 0x1ef44a18821021e 0x17e413587490e8a))) (q (q (w 0x55c005410f8466 0x6f602c805d037a 0x10b2187c1fd1421 0x58c0e343538c06) (w 0x7040c9803d03a2 0x64e02e800a82c7 0x7ac0e3437180b2 0x6ec07d41eb83ca)) (q (w 0x32405281ce86f3 0x486090832486fb 0x8a40b18193038d 0xd0c05781ef030a) (w 0xb420b1c16902ae 0x13442c241858aba 0x64e585830310c6 0xe8a0f7c1470571))))) (q (q (q (q (w 0x102c3bc874b10d2 0xae629889f68453 0xdc2168c37101f5 0xc2a063c0fd018e) (w 0x782185c4c905be 0x80c01543438582 0xdfe5848af68057 0x741ac41d383a6)) (q (w 0x47e57e811e86b3 0x60008b090d2d 0x161207ac0f502c1 0x102c3a58a3b066e) (w 0xcde119812282c3 0x6aa14dc29b120d 0x1d402f41ab8542 0xf7410980b70b1e))) (q (q (w 0x1d61ee81f480bf 0xcb21c4cb310cc5 0x2cfc385438d8692 0x1cb45668726871f) (w 0xe560aa844c8727 0x53c19781870f2d 0x4ec1bc414d829a 0x15641f180d715b2)) (q (w 0xcbe1b881b6830f 0xb3c16680c50e59 0x1874002825303aa 0x75622f86610c06) (w 0x3441f180cb05a1 0x4ec24f42cd8276 0x139c1c68796859f 0xa542778293053a)))) (q (q (q (w 0x3a607481f30526 0xe3a0f9c1251591 0x7f4095438d859a 0x89c11987d08737) (w 0xe8639886c50e02 0x49403a86db053e 0x35407d89770262 0xe6c05383710016)) (q (w 0xf6c493868f011e 0x141c683910106 0x11ba06ac3fb059a 0xb340d740fb88a6) (w 0x3ee06a80fb035f 0x6ba166cb3d1089 0x35407d81fd0c7a 0x55424589e681ab))) (q (q (w 0x6be05886d481f7 0x6e21c6c0b10da5 0x3ec1c681b9889e 0x249c16f808f035e) (w 0x141508083001a 0xfec20584130e16 0x13dc26f438d81aa 0x1a34154851713de)) (q (w 0x23dc30a86190f42 0x4dc14f822306e6 0x1284198800a8553 0x1a341a882be8663) (w 0x88c30a86190f42 0x1a3427b89ee857f 0xd215fc619057e 0xd7201ac14501a2)))))) (q (q (q (q (q (w 0x14396435d87c6 0x23c493870a8737 0x87449343a387f6 0xe961fd81090e16) (w 0xa7c09b87cd0551 0x1b6c39884110802 0x6a451086f88553 0xe9415443a7800a)) (q (w 0xe6c1c680d50746 0xe8e06b835c8553 0x32c0cc80350d89 0xd61cf83e3011e) (w 0xc8a0ccc13b0745 0x6460c88035806a 0x7543cb834f0b25 0xa7414a82c5018a))) (q (q (w 0x8cc11188f705b6 0x68a062c3730306 0x17a407241a383fe 0x94c16185ff029a) (w 0x13dc47c8acb15de 0x12c17d859309f2 0x1a403c83390346 0x1bc196802309d6)) (q (w 0x1ac005805701c2 0xafc06281390d8a 0x1422983730196 0x60c11983e30446) (w 0x1c04068813b07f2 0x64439981990e4e 0xfec1fe8409006a 0xaa420686db0e62)))) (q (q (q (w 0x8e1cd838d01aa 0x1c9404181b90019 0x12fc39340358e12 0xd601a83e30256) (w 0x249c16f808f01f5 0xdec3848653001a 0x3541fd83a5006a 0xd6011839b071a)) (q (w 0x1c0407483530cdd 0x1e6c25f87270726 0x141fd859b0256 0x1ccc1f1840907fa) (w 0x8c01a839d071e 0x1c9a011c0d5071a 0x8c38f403581f6 0x1400480dc80d3))) (q (q (w 0x11a417a40098aa2 0xfec0a383df0ba6 0xa8c01a406980d2 0x111c22182df011e) (w 0xa7c041800d124e 0x1436d870b0e5a 0xdc44be400d8e3e 0x2834053875108ca)) (q (w 0xf8c2a88083124e 0x1c7c006870b006b 0x10645288732801b 0x1a4006871f0db6) (w 0x1c1a006c02307f6 0x1c12011c72f0816 0x93a034c72b0816 0x18ec385406b8556))))) (q (q (q (q (w 0x110c22381b080f3 0x20d415e81168107 0x2a062c3911386 0xe5c17b40d5803a) (w 0x5940e3849500ba 0x3a61b385a481bb 0x3ee25383990679 0xc1417f824d0175)) (q (w 0x297c3f486610cae 0x14c1ba82210272 0x18bc0a781608177 0x5363a58192822f) (w 0xc1417f85e50b72 0x88c150882d0366 0x20c212832c82cb 0x25dc1d04083888e))) (q (q (w 0x34407c82d9011e 0x32c1b88551000a 0x6461f1839104b6 0x1d603a81f3040d) (w 0x1ba436d81370321 0x1403a839107c6 0x1d61f180cb06e2 0xb3c19180b90db5)) (q (w 0xdcc393870b05ce 0xf8c065837106c6 0x154449c80750e62 0xac203ac71f07c6) (w 0xd42318467061a 0xdc41f185510d66 0x211c06f40358196 0x1cc439687270e16)))) (q (q (q (w 0x25443998363000a 0x1d401a83e30aa2 0xad44134035801a 0xbec39989cb011e) (w 0x266c06289c3065a 0x1f7c06883f30e4e 0x8cc1cd818304b6 0x1d61c883e30aa2)) (q (w 0x12bc0d480c50b45 0x1d438080d71442 0x1d600283e30aa2 0x1952019c1370065) (w 0x116c3ac82fb0572 0x21c0d184390096 0x15c03781411146 0x3ec3eb808f01c2))) (q (q (w 0x1b140a080330db6 0x60c38580d10176 0xf8c2a882670736 0x12e03a8373000a) (w 0x1437d81990da9 0x1b140a283a280df 0x1bc05d87010db6 0x1d4025870b0066)) (q (w 0x10a019c71f06e6 0x344224814306be 0x141cd8a510e66 0x81a021c03507c6) (w 0xc8c12a404b8106 0x1be1508131028e 0x1bc1ae80bd01a9 0xbb4393804b0e16))))))) (q (q (q (q (q (q (w 0x1c0406b89530e66 0x11c06583e30086 0x1cc400680350066 0x8ac27280dc8067) (w 0x4940fa40358396 0x7f42b24043836e 0x1b2023c3e30aa2 0x4dc088838100c2)) (q (w 0x1cb2025c6cb0d72 0x16ac0258019056a 0x16d444d86150b9e 0x25a402186530e66) (w 0xcb44e5808f0162 0xb6401f89c305f6 0x141c889c51336 0x34402383e30aa2))) (q (q (w 0x2cdc07d403f87e6 0x19bc33981d68087 0x1c043938393072a 0x1425f872d0e16) (w 0x1b12025c03f008e 0x3c404783230086 0x1c2c15085fd0176 0x12c095872d0e66)) (q (w 0x11c1f18551000a 0x2382021c03f01a2 0x3c4147808f166e 0x25a439982a10292) (w 0x154401f80430e16 0x1c7a01fc04707c6 0xcc01f804384c6 0x16f416e400d801a)))) (q (q (q (w 0x8cc0c1827e8067 0x11e1398072807f 0x161a025caa90895 0x1861b9845b0ab6) (w 0x195c357811d0325 0x102c1898a3b0f72 0x54c317862480db 0x2a9c30f84ed05de)) (q (w 0x1e042d5406f8782 0x5643f14073815a 0x185427687a10502 0x4dc14b8aa70c42) (w 0x1d621e843b0466 0x11b407f84010221 0xc5c00a85d704b2 0x87c2d785f3012e))) (q (q (w 0x6c2e482c50586 0xa144fe82dd0666 0x187430185d10e8a 0x117c33086570caa) (w 0x8cc14f813706e6 0x53c0728a8c802b 0x13a42f884df0d02 0x1fd4346877f14b2)) (q (w 0x186c28d80330e92 0x88c30986170c32 0x4dc1b988f707ea 0x1df2041c233053e) (w 0x2b609b84130402 0x290c162800106d1 0x179c30181ab0e96 0xa8411186930d12))))) (q (q (q (q (w 0x1bc19f40018466 0x2bb410d84d10c42 0x10ec21e84570002 0xbb4150822306e6) (w 0xccc00785ae8003 0xd8419b80190fc6 0x17b430181ab0e8a 0x8cc11186930d0e)) (q (w 0x6404087fe801f 0x6c3a487a104da 0x78432686130c2a 0x6e11982a10356) (w 0xa8451281e905b9 0x1ffc040801080df 0x1e841b083370032 0x2a6c30986150e92))) (q (q (w 0xd52008c2a10466 0x1d2040c83702aa 0x186c0ad877f06de 0xa7c11982dd11d2) (w 0x1f8c276828080eb 0x18543d08a43088a 0x5dc553862100de 0x10ec209829f0466)) (q (w 0x217c0df406f887a 0x29e053875106e2 0x2a242dc814d0c8d 0x9841c38233032a) (w 0x287410283348177 0xca205ec3e70286 0x104c3fe40c58602 0x18439840dd855a)))) (q (q (q (w 0x1b6c15684130e5a 0x37e002800d0e2e 0xd0418c853b091d 0x20c070c4c90e4e) (w 0x10ec21e803300ea 0x5043628007044e 0x1c5c38f83730262 0x3ee14f8731001a)) (q (w 0x186c1fd877f0269 0x1f422081e511ea 0x9d40df82c1167a 0x3e43a8819704f6) (w 0x23da07fc0cf0376 0x3fc029884d13da 0xc0439881310d8a 0x28842a9829f0e5a))) (q (q (w 0xa41f480fb0e02 0x1c5c38f86db004a 0x50400682f3000a 0x13440ec857281f7) (w 0x206c21e856d0b1a 0x37c209813d01ba 0xc041b9829f09b6 0x1b6c39687310e66)) (q (w 0x1c7c07d80dd800a 0x37e00681310e2e 0xa7c019807501c1 0x89c053828a80eb) (w 0x10f404180750422 0x1d61f483730876 0xa7c03a81030029 0x187447b8378802b)))))) (q (q (q (q (q (w 0x134190862d019e 0x1c042a98a21066a 0xdcc1f4829f002a 0x1cc417980290602) (w 0x9400286db0e5a 0x1b6c09b800d0e2e 0x1c7c36d813701ba 0x5600680df0e2e)) (q (w 0x1d143de87e70025 0x1d6257870a804b 0xaca041c00d0e2d 0x1d42053c27307d2) (w 0x29a06ec18f12ee 0x29e38586c50282 0x37e00682f90e65 0x4cc02d80e10065))) (q (q (w 0x29c0148377044e 0x16e1ce83e5053e 0x16e02d82d30e15 0x42c3e482c30bf5) (w 0x13e42c08893080e 0x23fc58c852b09ee 0x25c03b86770d62 0x9ac09182530122)) (q (w 0x24614f82330306 0xddc146821b0655 0x1e8430987bd0c2e 0x186434686150e96) (w 0x2443804097868e 0x37c02d839b0602 0x16e0068717002a 0x2f43858711005d)))) (q (q (q (w 0x141f583570e42 0x7ec3e4402f801a 0x126424e897913e2 0x15ac2b687bd0d5e) (w 0x36431c87b90a56 0x1c2c04d8419020a 0x1c5c0178301017a 0x8c4412402f801a)) (q (w 0x1afc160827b0266 0x1d4402b803b007a 0x287425180cf011e 0xf942a9829f000a) (w 0x15e14f8096807b 0x184c3de806b02fd 0x372035c6150f42 0xe9c02b86c50296))) (q (q (w 0x1c2c1f2803d0602 0x99c006871705a6 0x16c0f6802f05da 0x5636d8731002a) (w 0xbe09d80c70489 0x54058803d87d2 0x16e09d88e080af 0xc72048c0bf0aad)) (q (w 0x1c041f486e9016a 0x10cc084821d0092 0x25e180803f0093 0x2842d783510711) (w 0x9ac2c9805109f2 0x60c06180c50182 0x1461b983010446 0x4241cd80970092))))) (q (q (q (q (w 0x15c38b8261002a 0x1bfa024c00d0e3e 0xfa4058803f00b6 0x244002872b0602) (w 0x5402b80490162 0x984385800d0e2e 0x192a024c00d0e2e 0x10cc14480b110ee)) (q (w 0x54024872f0e0e 0x126006871704c2 0x1c2c39980b10675 0x3438b82610092) (w 0x6bc01e4049802a 0x1e5a01ec109000a 0x1d2c52189430536 0xbbc31686250bda))) (q (q (w 0x10f421d8aa70c3e 0x1aaa02bc2330602 0x13444f886a5004a 0x2a1a012c37300ae) (w 0x2364009832109f2 0x1d143de87e7150a 0x115c4f886a50d56 0x132c1b983010272)) (q (w 0x87c00b8ae88027 0xa140b881f9058e 0x180c3de82d705ba 0xbbc31686230c3a) (w 0x183c31082a10602 0x2a9c2eb861f0be2 0xa8421e843b0e9a 0x77400b405786e6)))) (q (q (q (w 0x1d2c2da862f13e2 0x175c30f82ef0c4a 0x22ca00bc2a1154e 0x177402a8a870062) (w 0x85c10f81c90b86 0x2174190851705ca 0x1d143de87e70d1a 0x1a9435586ad0c06)) (q (w 0x5c26889f10d62 0x15c09c8457004a 0x271a00bc30106e6 0x15b411a808f070a) (w 0xfec09083bd076a 0x574541803305be 0x132c239830106e6 0x4a012c2a10e9a))) (q (q (w 0x57401282e3063e 0x10ec1ce801708e6 0xba009c301087a 0x4a00bc109043a) (w 0x1c5c38f803d07d2 0x4e0248015001a 0x1c0588371084d 0x1841fd80ab0212)) (q (w 0x1c5c00a82a1007a 0x4c006871f0092 0x1440ef400787d2 0x188400840138466) (w 0x16c37d80010e9a 0x1415081090876 0x2bb4161857c8003 0x5e437d800f0036)))))))) (q (q (q (q (q (q (w 0x4039801f0d7e 0xdcc178832d0692 0x140d7872100ce 0xbb4150839d0212) (w 0x4c02d87008003 0xfa400080b10212 0x1c7c00380490e2e 0x1cc400a839d001a)) (q (w 0x412e80148003 0x13b409f88668003 0xd32003c3870466 0x1ee40af86af09a6) (w 0x102c150802d04ae 0x134c29585148023 0x19d41a685810536 0xa8432386490e96))) (q (q (w 0x10ec1b9844b05c2 0x4e20583870b0e 0x1ef42c0852b1469 0xc8431286230e96) (w 0x28e40098a890062 0x175c2ef80070022 0x10ec21e8aa7064a 0x112c2c382e105d2)) (q (w 0xdcc38583870816 0x12400082a10602 0xe6c00687170e3e 0x4152870a800f) (w 0x1c7c1cd80070092 0x198410d8076800f 0xb8455381f1001e 0x8cc0ed85b900da)))) (q (q (q (w 0x27404a83730542 0xb2c0d287be801f 0x128400584ff011a 0x3c37d8115019e) (w 0x524147808f0d7e 0x5403487050e22 0x1c5c15080010aee 0x3e0248005001a)) (q (w 0x592008c0010e15 0x10ec0258031006e 0x161c39b8a89012a 0xe1c20580130292) (w 0x3438b83730022 0x1c7c003800f0092 0x1541b6831a800f 0x297c21d8aa71552))) (q (q (w 0x191c32b87350e6e 0xc2e183870c4a 0x4b452181608007 0x28e42dc867f0006) (w 0xa841c38233032a 0x1cc2001c09d012a 0x10f41844007800e 0xc0c0a7867d11e2)) (q (w 0x18bc202834d0536 0xa841c387790e96 0x2adc0a4809d012a 0x2540c280ba801f) (w 0x1924301868d0032 0x91405f83c70c9a 0x8cc0ca83eb028e 0x4e18083870542))))) (q (q (q (q (w 0x3243e283710fc1 0x1c040a383eb048a 0x20c008839b0026 0x4600a8049000e) (w 0x1a4c358811f0e69 0xcdc03b86510c9a 0x68413580c109da 0xe1c1118301007e)) (q (w 0x1c2c22982a10466 0x4400687170736 0x60248001000e 0x28c035834306b1) (w 0x51c02d80cf011e 0x4150870107d6 0x4400380150736 0x5d2000c7310092))) (q (q (w 0x133c3ff40078876 0x12ca008c23304a6 0x21da009c00103fa 0x5b200ac0010a16) (w 0x8dc05684c900de 0x4e41ba86db0a76 0x29c1f48017113e 0x40fe87010052)) (q (w 0xe6c00980150602 0x7f4510800d0e2e 0x372009c70b0002 0x14ec2af40158282) (w 0x1c9c25f84e1091e 0x1ccc03a87010336 0x1c5c000850b10ee 0xa4002872d001a)))) (q (q (q (w 0x1f8a00bc70b07d2 0xb1419b848307a2 0x4dc20985fb056a 0x143200cc1830542) (w 0x18a4207881108aa 0x442fc85ff056a 0x77c06080c30032 0x1cb418082330336)) (q (w 0xa840068717000a 0x52008c013002e 0x18542d586c507d2 0x151425f87270622) (w 0x5c15080110e02 0x4009870b07d2 0x10ec21e85028023 0x1c7c08380008027))) (q (q (w 0x522008c70b0022 0x1439683010006 0x98420580010a16 0xe008800d0e2e) (w 0x189432381130a11 0xd5200ac301070e 0x101438a826f035a 0x2a9c22c83c10fda)) (q (w 0x2a6c30385b90876 0x2542d782a10c2a 0x76c0d0840b0292 0x9841c382330006) (w 0x5e00687170022 0x218c189856b1249 0x5c22d836d062a 0x102c0a485b905fa)))))) (q (q (q (q (q (w 0x8cc00181db04c2 0x3438b8011070e 0x44c55340178cae 0x5242dc80171042) (w 0xc0ed82610816 0x1c5c00883870466 0x11d43238625001a 0xa84000850b022e)) (q (w 0x5242dc867b1472 0xc0ed82610816 0x1c5c00883870466 0x13ec58c4017801a) (w 0x19cc18089430e6e 0x45c00b86070c8e 0x16e433d86830102 0xc0ed82a10292))) (q (q (w 0xe1c000850b0466 0x3438b82610816 0x2cf413c40038022 0x12340b585490f8a) (w 0x27c416f84c9092a 0xa84205874b10da 0xe74002803504c2 0x1c042a9800103fa)) (q (w 0xc008800d0e2e 0x8b40a08046802f 0x2fc36282cd167a 0x191c32b8a8914be) (w 0x1c0401a8553002e 0x102c1c380050e4e 0xe6c130800103fa 0xe7422980030e2e)))) (q (q (q (w 0x140a00bc00d0022 0x10ec21e84d70ce6 0xb9c45884f31476 0x142c150839b002e) (w 0x98420583870002 0x5e008800d0e2e 0x14cc295845901a5 0xe419082c10a8e)) (q (w 0x16e402684ff011a 0x3cc00587351512 0x18943238673002a 0x12fc06781150942) (w 0x1b141918b37001e 0x428587270e02 0x20414780f10006 0x5c0a4808f0542))) (q (q (w 0x984205839b0602 0x3438b8011070e 0xc1a2871e8007 0x43c04f400f8002) (w 0x16bc0008301097e 0x13b434181db0182 0xe1c11981a103be 0x3438b8011001e)) (q (w 0xe6a008c39b0e4e 0x1c5c00780110336 0x2474380400d801a 0x1c7c00085a1001a) (w 0x46c3ea40018006 0x11243b080f7003a 0xa42001c0d107c2 0x36000859b07d2))))) (q (q (q (w 0xa412481c50315 0x2dc1ce83e90522 0x123a007c7330002 0x88406240118406) (w 0x1ff200ac37500a6 0x13ec295868109aa 0x4f43de826911fe 0x88c08c40178602)) (q (w 0x70c03e803a8033 0x86200dc1970382 0x41ce84bf0052 0x7e1808524803b) (w 0x3c2bb84530b45 0x400e83e90522 0x3f4073875e801f 0x3c38f814301ee))) (q (q (w 0x3e00080b707d2 0x76005805d034d 0x14c110827d14bd 0x184c29785be804b) (w 0x4dc15387d905ae 0x5c31c8312805f 0x30c060843d1552 0x1c205801f0612)) (q (w 0x7ac008401784c2 0x40b481c703c6 0x10ec0278b548023 0x31400f844b087a) (w 0x98420583870b0e 0x3186e6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,123709487841437),(2,231),(3,4612122917624860868640),(4,118209782112297),(6,16980517077),(7,1876181),(8,1044961019242283048),(9,886398921851765682523886772300),(10,3800466176180469702673),(11,1248981943571540551569419261922703408122609696),(12,4612194947727819513873),(13,8560140531147125874728),(14,70126183859667700460601384),(15,463918594066292758),(17,9298239993615932465245),(18,436899744141590545),(20,1351764),(21,70126147101300737210228788),(22,1531277205459083284),(23,4612122901679794602013),(24,279805582297411229028620566569),(33,16174997600),(44,9195020328),(47,9482765999846794633268),(49,2048751176628746425861783922286597),(60,138552692973661),(61,138554573062359),(62,12819341489),(63,7674638251220450508936),(66,138554572988513),(67,8191174121176740053134),(68,12752183474),(69,126035128835760413234200628),(82,10000425012),(84,103364630306868),(86,4612122919274128392221),(87,10537312308),(89,10000310324),(91,14295408692),(92,3579051200253008257044),(98,31133049948863736691630088),(101,1761427),(106,972865490509774982),(109,14429642884),(114,10920981455022487576612),(116,1477237309136560196),(117,117110270623796),(119,463926292795531286),(122,30225470027845586531950596),(134,76473634920136141930938420),(147,7010614031154278482062),(148,16175112417),(151,37782658519641250241069116),(168,104465886789684),(171,11007057972),(177,1085493414814187560),(179,90718635196456),(180,125905154768936),(183,125905692565556),(185,1026937827122774068),(187,309515538777373061912037949457),(189,15938549880221713530900),(190,37782068079683264107937804),(192,97867541938228),(195,118209782194216),(196,3800470679781909127175),(197,103365100077108),(198,1013428673347461256),(206,12282388532),(207,12550823988),(211,70126183859667699789512744),(212,1080992019110461481),(218,139100905775156),(222,128102298976296),(225,1044926384022028328),(227,1044931881580167208),(230,103366375276596),(231,1107986123714625588),(233,56498193641908264719571547557837742098),(243,103915527053364),(247,1013428673951367220),(251,1108003718115483700),(254,16175145000),(260,124805576818740),(261,126037453125510951858634804),(262,1031424931592904756),(263,12281348129),(265,120960709206068),(266,1012731668488676748207876997137),(268,127557644353588),(274,972865490174124084),(276,15385147560759206051860),(278,132503030603816),(279,125906363392052),(284,15237573608719084118071),(286,1031427681042202664),(287,9113736533434378256436),(288,139099228053556),(289,117112082825268),(291,127008962437172),(292,116009483796532),(293,1107994922022248500),(296,4990049712077822357036746902077590),(303,309517654618958853192301125652),(304,8322211925),(306,1013428673146036276),(312,871539107502639649100195807264),(313,9731907624),(315,135800693096500),(321,1153040262869712948),(323,16510681313),(332,208915598639163),(338,4612194981816908390485),(347,15100813328),(349,8892375604548789968948),(360,972865490509774888),(362,4169401056556021424148),(377,16980295892),(388,31133418946813200335077414),(389,15385652018895737552981),(391,139104731668520),(396,135255299915816),(402,224306412503116),(403,972868239959949458),(407,972878135564582952),(408,707147614802559121),(416,15638241320),(418,16175079464),(421,132503634845736),(429,65289853517990023437983796),(433,15369691176),(437,103363018915880),(445,16980517079),(446,135252212342836),(447,102769615554113014088409093),(449,139104396026068),(455,116558702321757),(459,72846340956972236466946222),(487,999917878962077846),(491,7261870235288784176542525006733350),(552,1477234008655208465),(565,4612194981816908152849),(570,224307217989731),(603,4169419077552741957661),(667,1896082519909613618),(688,1135042362135609568),(691,4612140935321771155488),(696,3800466178930859606048),(728,224851335888900),(755,3547433),(763,224854020571180),(782,3547457),(784,222657145061452),(800,53332555784277),(815,17181712599),(819,15385071001765033975876),(820,3449189),(839,990910679573217413),(851,12544348966810663755796),(933,3416445),(943,1237124),(949,563012082002665504),(956,3416405),(964,86321730322568),(965,999885439275024526),(967,2023510),(970,9999908916),(994,12282159236),(1009,222105577119788),(1059,15301517381),(1078,15385147558010427047996),(1080,34156139337732942207516704),(1081,34155881083315910609518624),(1095,132506520838327),(1111,9076694401208206639236),(1124,7674638256168252801159),(1125,1711436586065502237),(1129,9482639885313399488648),(1141,3136320334185749331972),(1147,1441214007192395808),(1173,1585335794821480477),(1189,2097367),(1193,16980385975),(1211,14496702599),(1216,118757994430599),(1220,12282380463),(1258,1900759),(1284,15571026103),(1285,1013428673951482004),(1295,118760477474949),(1311,1013431976379072695),(1320,16980386007),(1334,3726656681889508229128),(1371,3800484193329906098217),(1374,116561924366485),(1438,12819292332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753252 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xce248830b091d 0x1c1a01ac2610e2d 0xde399800f0706 0x1c5c399837b0e61) (w 0x1c2a01bc03704c2 0x3b40c04039801e 0xd2c020819f010e 0x33421c81c70386)) (q (w 0x7418c80ad00b2 0x58c0ab823f0db6 0x1c5c180800f02d2 0x1439684bf13aa) (w 0x10e43c5403b8002 0xa4c0f3830900e2 0x2bc19880a90202 0xb1400b403d8002))) (q (q (w 0x5e09b82a7005e 0x2fc362803d0db6 0xec0c1801f002a 0xdc00280390e5a) (w 0x1c0425f89d50e2e 0xd0411f8560802b 0xdc2bb845302d2 0xbe000800f002a)) (q (w 0x2fc01e80170dad 0x60c01286c1003e 0x2604112800a802f 0xee00080af028a) (w 0xbc00b807b0e2d 0x1bf438387290046 0x3c01b8577002a 0x62a00ac00508a6)))) (q (q (q (w 0x5e000800f0056 0x8e13083630e2d 0x904057813b064d 0x25dc06a402b8002) (w 0x943628141005f 0x60c068802b071e 0x8c06583e30e5a 0x3c39982610e2e)) (q (w 0x822011c039000a 0x195c0198229011e 0x5c149837308c2 0x102c00a81690682) (w 0xc439640338002 0x39423a85368063 0x3d42fb823b0716 0xa642bd82c503a6))) (q (q (w 0x1d2c47b82db06fe 0x196430e85e70ef2 0x118443886610cae 0x102c3b5822306e6) (w 0x11e401180330002 0x1b6a011c039002a 0x4dc1f180cb0056 0x5a41a080168057)) (q (w 0xac38b40178002 0x8c01c873304c2 0x11409381d08057 0x70c03e81ff0082) (w 0x7402c81c70022 0x5a41a0801702ae 0x460008131000a 0x1c5a00bc50b0109))))) (q (q (q (q (w 0x4411180170062 0x15dc0118015000a 0x4638080390056 0x5600081b50b45) (w 0x29200bc0010315 0x4059401d8002 0xae000819c8047 0x732018c00102dd)) (q (w 0x40a840338002 0xf600081ce806f 0x83201fc0010415 0x410940418002) (w 0x11e0008218808b 0x8fa024c001045d 0x43ca404b8002 0x1460008172809f))) (q (q (w 0x90a02ac00106b5 0x405b40578002 0x16e000824680b3 0x92a02ec0010491) (w 0x407540618002 0x1a6000808a80cf 0x992035c001015d 0x4141406d8002)) (q (w 0x1c600082ba80df 0x9da039c0010219 0x40b440758002 0x206000816680ef) (w 0x7da041c001041d 0x40ab40858002 0x22e00081bc810f 0xdaa046c0010479)))) (q (q (q (w 0x40f740918002 0x25e000837c812b 0x1c7a000c00100bd 0x26e094805f8022) (w 0x3c1a0804b050d 0x51c001404b80ee 0x2764bb800a8007 0x1c7a04dc09b0e61)) (q (w 0x312025c0110096 0xba029c05306ee 0x64362814301a2 0x167439980030db6) (w 0x1cb44a580cb0306 0xf7c02580050136 0x7404e400380be 0x2fc0a5806d01ee))) (q (q (w 0xfac029801f0d8a 0x1404d872d0446 0x44001871f0e2e 0x2a001c7010096) (w 0xc03b8049010e 0x232a008c3410036 0x1de43a586a70a5a 0x23403b80108033)) (q (w 0x22bc51f40118006 0xc2ac802b0092 0x156416480728037 0x1ea00fc003006e) (w 0xc071801f111e 0x6c2328250803f 0xac02487c5010a 0x2824001855900b6)))))) (q (q (q (q (q (w 0x2400f83df0cbe 0x2638b80110006 0x1f144c4814304a1 0x4602483eb050e) (w 0xcc55e807d072d 0x2cf401e803100e2 0x12404487c51312 0x154c02d802b001e)) (q (w 0x3e39884bf0006 0x154c02d802b0021 0x6432b40118006 0x10404784610db6) (w 0x1f1459e803d06e6 0x20c01580490112 0x102c00780030aa6 0x1c7c004803904c2))) (q (q (w 0xa4c01f40038022 0x2c1b288c88013 0x23c00e80230172 0x8b4139814101e6) (w 0xabc032817c8017 0xbac2668666801f 0x26004886c8023 0x275200cc0d70079)) (q (w 0x282a00dc0050352 0x234c022401d80d6 0x44475401f80b2 0x118404c83050cae) (w 0x12dc16a88730ae2 0x461b982e7081a 0x2b2015c081034d 0x852017c43d060e)))) (q (q (q (w 0x18e43f1861d0472 0x24c016800f02f6 0x18c19286210b62 0x1c205838702ee) (w 0x622003c137054e 0x632007c38708e6 0xa4023402d84e6 0x1ac3c44031873a)) (q (w 0x1b14423800a8067 0xcc36d802f000e 0x1b141ba8a6c800f 0xc393804d04e6) (w 0x3c23980068017 0x1e40058727006a 0xc438589d505e6 0x1cb41a2871f03fa))) (q (q (w 0xaa003c003000a 0x2c003875f019a 0xc438582f300f2 0x7f438f89d50e2e) (w 0x1e0028701068a 0x1ccc26582a704bd 0x1b6c008871f14a2 0x4c4047806b009e)) (q (w 0x1439682d101f2 0x22c06583e30e4e 0x168a005c00313aa 0x52000c001003e) (w 0x11ac362400f812a 0x1c7c528802d0e66 0x211c00786db0022 0x3f409880010e16))))) (q (q (q (q (w 0x2c06d80230122 0x27544a583e30116 0x1439687170f1e 0x600187310e4e) (w 0x1c2c02783e901f1 0x19a4423847e8017 0x106415385850d56 0xd426580330db6)) (q (w 0x1cb439884730016 0x41df8727000a 0x168a005c003000e 0x14434784670b1e) (w 0x17403a80170ac6 0xa402783e901fa 0x2fc07780030e16 0x1c9c002872d0016))) (q (q (w 0x2e00180070002 0x1c2c01a884708d5 0x9cc04586c50062 0x1cc400083bf0016) (w 0x143968727000e 0xc39340018006 0x1c2c0148066800f 0x275438b400b8002)) (q (w 0x195c339845d0026 0x1ccc03c856700d2 0x20c39881fd061e 0x211c1ce80010aa6) (w 0x1c9c002872d0016 0x61c01a400f8006 0x3c00882a50db6 0x20c002872d0e4e)))) (q (q (q (w 0x3e001800b0002 0xfac23582b7065d 0x154c4a980970e66 0x1c9c002872d0002) (w 0xd14398800b108e 0x6001800f0e3e 0x9c50f807f0d89 0x147c29080250042)) (q (w 0x60c02b805100aa 0x1cb402e873300de 0x14018800d07d2 0x1c0438f8029009e) (w 0xa403380030002 0x1ba005c7310e16 0xa402783e70b42 0x2e398800b0e16))) (q (q (w 0x142c00281a90061 0x1c2c00080030016 0x4ba006c39d0017 0xefc0c1827107ae) (w 0xf3a007c0010016 0x1c0406b801900c2 0xa9c4958439001e 0x1b1401d86db026e)) (q (w 0x195c339845101d2 0x32c00486070c4a 0xf8c3998079108e 0x14396855106f6) (w 0xc00580010e4e 0x400d8043001a 0x190455b40098006 0x1c9c39687170e3e))))))) (q (w 0x40058009000a 0x2438b40038006 0x106400e86da801b 0xfac0778ab7017e) (w 0x2c0018009006a 0x1cb400680070002 0xa 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h36 h44 h52 h58 h59 h63 h64 h76 h79 h92 h100 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u124 := (R (R (R Z4166 u60 60) u63 63) u127 127)
  have good : Claims4 f s2753252 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1157 85),Z2333,Z3569⟩,⟨(R u1 Z408 1),(R u21 Z1467 21),(R (R Z2563 u52 52) u58 58),Z3820⟩,⟨(R u79 Z645 79),(R u36 Z1773 36),Z2839,(R (R Z4064 u63 63) u127 127)⟩,⟨Z944,Z2053,(R (R Z3181 u58 58) u64 64),Z944⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1199 32),Z2362,Z3635⟩,⟨(R Z481 u12 12),(R u32 Z1513 32),Z2630,Z3868⟩,⟨(R u79 Z751 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2903,Z4141⟩,⟨(R Z983 u81 81),(R (R Z2138 u44 44) u58 58),(R u124 Z3307 124),(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1271 121),(R (R Z2408 u15 15) u63 63),Z3713⟩,⟨Z528,Z1553,Z2686,Z3914⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 Z1936 101),(R u121 Z2939 121),(R u79 (R u76 Z808 76) 79)⟩,⟨(R Z1037 u92 92),Z2188,Z3351,(R Z1037 u92 92)⟩⟩,⟨⟨Z247,(R (R Z1338 u92 92) u122 122),(R (R Z2461 u44 44) u64 64),Z3764⟩,⟨(R u79 Z556 79),(R u36 Z1723 36),Z2790,Z4026⟩,⟨(R Z908 u17 17),(R u101 Z1998 101),(R u124 (R (R Z3100 u92 92) u122 122) 124),(R Z908 u17 17)⟩,⟨(R u85 Z1103 85),(R u76 Z2256 76),Z3505,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),Z2340,Z3577⟩,⟨(R u65 Z449 65),(R u85 Z1487 85),Z2583,Z3827⟩,⟨Z671,Z1785,(R (R Z2858 u117 117) u127 127),Z4122⟩,⟨Z956,(R u57 Z2070 57),Z3187,Z956⟩⟩,⟨⟨(R u65 Z69 65),Z1215,Z2368,Z3656⟩,⟨Z491,Z1517,Z2642,Z3875⟩,⟨(R u79 Z772 79),(R u101 Z1891 101),Z2911,Z4150⟩,⟨Z989,(R (R Z2143 u44 44) u58 58),Z3319,Z989⟩⟩,⟨⟨(R u65 Z130 65),Z1288,(R u79 Z2415 79),Z3721⟩,⟨(R u76 Z541 76),(R u79 Z1591 79),Z2753,Z3944⟩,⟨Z818,Z1958,(R u121 Z2943 121),Z818⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2195 u44 44) u59 59),Z3447,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z288,Z1358,Z2483,Z3778⟩,⟨(R u76 Z598 76),(R u36 Z1727 36),Z2794,Z4039⟩,⟨Z924,(R u36 Z2017 36),Z3105,Z924⟩,⟨(R u85 Z1108 85),(R u124 (R u76 Z2265 76) 124),Z3512,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,Z2344,Z3613⟩,⟨Z465,Z1496,(R Z2591 u122 122),Z3831⟩,⟨Z697,(R (R Z1813 u97 97) u100 100),(R Z2882 u52 52),Z4126⟩,⟨Z967,(R u121 Z2093 121),(R Z3205 u122 122),Z967⟩⟩,⟨⟨(R u1 Z90 1),Z1235,Z2373,Z3663⟩,⟨(R u76 Z498 76),Z1532,Z2646,Z3879⟩,⟨Z777,(R u37 Z1906 37),(R u57 Z2926 57),(R (R Z4164 u63 63) u127 127)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2158,Z3327,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1310 u28 28) u58 58),(R Z2429 u127 127),Z3753⟩,⟨(R u79 (R u76 Z545 76) 79),(R u32 Z1609 32),Z2767,Z3952⟩,⟨Z896,(R u37 Z1970 37),(R u124 (R u121 Z3028 121) 124),Z896⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2219,Z3458,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u79 Z334 79),Z1378,Z2488,Z3784⟩,⟨(R u76 Z609 76),Z1755,(R Z2803 u117 117),(R (R Z4049 u63 63) u127 127)⟩,⟨Z928,Z2026,(R u121 Z3137 121),Z928⟩,⟨(R u85 Z1112 85),(R u37 Z2296 37),Z3519,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1193 32),Z2348,Z3617⟩,⟨Z477,(R u32 Z1504 32),(R (R Z2615 u52 52) u59 59),Z3837⟩,⟨Z719,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2887,Z4133⟩,⟨Z971,(R u121 Z2106 121),(R Z3210 u122 122),Z971⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1248 57),Z2382,Z3707⟩,⟨Z502,Z1544,(R u124 Z2678 124),Z3902⟩,⟨(R u32 Z797 32),(R u101 Z1932 101),(R u121 Z2935 121),(R u32 Z797 32)⟩,⟨Z1019,(R Z2167 u122 122),Z3335,Z1019⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1314 u28 28) u58 58),Z2444,Z3760⟩,⟨(R u79 Z550 79),(R (R u32 Z1630 32) u64 64),Z2771,Z3959⟩,⟨Z901,(R u101 Z1987 101),(R u121 Z3041 121),Z901⟩,⟨(R u21 Z1080 21),Z2250,Z3495,(R u21 Z1080 21)⟩⟩,⟨⟨Z401,(R Z1390 u92 92),Z2541,Z3810⟩,⟨(R (R u76 Z615 76) u92 92),(R (R Z1761 u97 97) u100 100),Z2813,Z4057⟩,⟨(R Z933 u81 81),Z2031,Z3166,(R Z933 u81 81)⟩,⟨(R u21 Z1140 21),Z2325,Z3563,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1159 85),Z2335,Z3570⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),(R (R Z2565 u52 52) u58 58),Z3821⟩,⟨(R u79 Z647 79),(R u36 Z1774 36),Z2842,Z4114⟩,⟨Z945,(R Z2058 u100 100),(R Z3183 u58 58),Z945⟩⟩,⟨⟨(R u65 Z66 65),(R u32 Z1200 32),Z2365,Z3652⟩,⟨(R u76 Z486 76),(R u32 Z1514 32),Z2636,Z3871⟩,⟨(R u79 Z755 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2906,Z4144⟩,⟨(R Z984 u81 81),(R (R Z2140 u44 44) u58 58),(R (R Z3314 u96 96) u127 127),(R Z984 u81 81)⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1274 121),Z2409,Z3715⟩,⟨Z532,(R u32 Z1554 32),(R u124 Z2688 124),Z3916⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1937 101),(R u121 Z2940 121),(R u79 (R u76 Z810 76) 79)⟩,⟨(R Z1039 u92 92),(R (R Z2191 u44 44) u59 59),Z3352,(R Z1039 u92 92)⟩⟩,⟨⟨Z258,(R Z1339 u122 122),Z2464,Z3774⟩,⟨(R u79 Z557 79),(R u36 Z1724 36),Z2791,Z4032⟩,⟨Z920,(R u101 Z2000 101),(R u124 (R (R Z3101 u92 92) u122 122) 124),Z920⟩,⟨(R u85 Z1104 85),(R u124 (R u76 Z2259 76) 124),Z3508,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1169 85),Z2341,Z3578⟩,⟨(R u65 Z450 65),(R u85 Z1488 85),Z2586,Z3828⟩,⟨Z684,Z1808,Z2859,(R (R Z4123 u63 63) u127 127)⟩,⟨(R Z957 u17 17),(R u57 Z2074 57),Z3198,(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z70 65),Z1221,Z2370,Z3658⟩,⟨Z492,Z1518,Z2643,Z3876⟩,⟨(R u79 Z773 79),(R u101 Z1895 101),(R u57 Z2923 57),Z4152⟩,⟨Z990,Z2148,Z3321,Z990⟩⟩,⟨⟨Z139,Z1296,(R u79 Z2417 79),Z3722⟩,⟨(R u76 Z542 76),(R u79 Z1596 79),Z2764,Z3945⟩,⟨(R u76 Z821 76),(R u37 Z1959 37),(R u121 Z2944 121),(R u76 Z821 76)⟩,⟨(R u85 Z1060 85),Z2205,Z3452,(R u85 Z1060 85)⟩⟩,⟨⟨Z290,(R (R Z1363 u28 28) u59 59),Z2484,Z3780⟩,⟨(R u76 Z600 76),Z1729,Z2796,Z4041⟩,⟨Z925,Z2019,(R u57 Z3111 57),Z925⟩,⟨(R u85 Z1109 85),(R u124 (R u76 Z2268 76) 124),Z3514,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1187 32),Z2345,Z3614⟩,⟨Z466,Z1500,(R Z2592 u122 122),Z3832⟩,⟨Z704,(R (R Z1814 u97 97) u100 100),(R Z2883 u64 64),Z4129⟩,⟨Z968,(R u121 Z2096 121),(R Z3206 u122 122),Z968⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1239 57),Z2374,Z3665⟩,⟨(R u76 Z499 76),Z1533,Z2674,Z3881⟩,⟨(R u32 Z791 32),(R u37 Z1907 37),(R u57 Z2927 57),(R (R Z4167 u63 63) u127 127)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2161,Z3328,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1311 u28 28) u58 58),Z2435,Z3756⟩,⟨(R u76 Z546 76),(R u32 (R Z1627 u28 28) 32),Z2768,Z3953⟩,⟨Z897,(R u37 Z1972 37),(R u124 (R u121 Z3029 121) 124),Z897⟩,⟨Z1076,Z2220,Z3488,Z1076⟩⟩,⟨⟨(R u79 Z335 79),Z1381,(R u57 Z2490 57),Z3786⟩,⟨(R (R u76 Z612 76) u92 92),Z1758,(R Z2804 u117 117),Z4054⟩,⟨Z929,(R u36 Z2028 36),(R u121 Z3138 121),Z929⟩,⟨Z1129,(R u101 Z2304 101),Z3521,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1195,Z2356,Z3618⟩,⟨Z478,Z1507,(R (R Z2616 u52 52) u59 59),Z3854⟩,⟨Z720,(R (R u36 Z1840 36) u44 44),Z2894,Z4134⟩,⟨Z972,(R Z2112 u97 97),(R u124 Z3301 124),Z972⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1251 57),Z2383,Z3708⟩,⟨Z504,Z1545,Z2680,Z3908⟩,⟨(R u79 (R u76 Z804 76) 79),(R u101 Z1933 101),(R u121 Z2936 121),(R u79 (R u76 Z804 76) 79)⟩,⟨Z1025,(R Z2168 u122 122),Z3337,Z1025⟩⟩,⟨⟨(R u76 Z178 76),Z1319,(R (R Z2456 u44 44) u64 64),Z3761⟩,⟨(R u79 Z551 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2776 u53 53),(R (R Z3960 u63 63) u127 127)⟩,⟨Z903,(R u101 Z1995 101),(R u124 Z3083 124),Z903⟩,⟨(R u21 Z1081 21),(R u124 Z2252 124),Z3496,(R u21 Z1081 21)⟩⟩,⟨⟨Z402,(R Z1391 u92 92),Z2547,Z3813⟩,⟨(R (R u76 Z616 76) u92 92),Z1765,(R (R Z2830 u53 53) u63 63),Z4058⟩,⟨Z936,Z2045,Z3167,Z936⟩,⟨(R u21 Z1142 21),Z2329,Z3564,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1166 85),Z2336,Z3572⟩,⟨(R u65 Z446 65),(R u85 Z1481 85),(R (R Z2567 u52 52) u58 58),Z3825⟩,⟨(R u79 Z648 79),(R u36 Z1775 36),Z2851,Z4117⟩,⟨Z946,Z2064,(R (R Z3184 u58 58) u64 64),Z946⟩⟩,⟨⟨(R u65 Z67 65),Z1201,Z2366,Z3653⟩,⟨(R u76 Z488 76),(R u32 Z1515 32),Z2639,Z3873⟩,⟨(R u79 Z760 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2907,Z4146⟩,⟨(R Z985 u81 81),(R (R Z2141 u44 44) u58 58),Z3317,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1277 121),(R u79 Z2412 79),Z3716⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 Z1558 32),(R u124 Z2691 124),(R (R Z3917 u63 63) u127 127)⟩,⟨(R u76 Z814 76),(R u101 Z1938 101),(R u121 Z2941 121),(R u76 Z814 76)⟩,⟨(R Z1040 u92 92),(R (R Z2193 u44 44) u59 59),Z3412,(R Z1040 u92 92)⟩⟩,⟨⟨Z261,(R (R Z1340 u92 92) u122 122),Z2471,Z3775⟩,⟨Z558,(R u36 Z1725 36),Z2792,(R (R Z4033 u63 63) u127 127)⟩,⟨Z922,Z2011,(R u124 (R (R Z3102 u92 92) u122 122) 124),Z922⟩,⟨(R u85 Z1106 85),(R u124 Z2261 124),Z3509,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1170 85),Z2342,Z3579⟩,⟨Z455,(R u85 Z1490 85),(R Z2588 u122 122),Z3829⟩,⟨Z692,Z1809,Z2862,Z4124⟩,⟨(R Z959 u17 17),(R u57 Z2076 57),Z3199,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z71 65),Z1227,Z2371,Z3660⟩,⟨(R u76 Z496 76),Z1519,Z2644,Z3877⟩,⟨(R u79 Z775 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2924 57),(R (R Z4153 u63 63) u127 127)⟩,⟨Z992,Z2152,Z3322,Z992⟩⟩,⟨⟨Z141,Z1305,(R u79 Z2421 79),Z3724⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R Z1601 u96 96) u127 127),Z2765,Z3950⟩,⟨Z883,(R u37 Z1960 37),(R (R u121 Z2945 121) u122 122),Z883⟩,⟨(R u85 Z1062 85),Z2217,Z3454,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1364 u28 28) u59 59),Z2486,Z3782⟩,⟨(R u76 Z604 76),Z1732,Z2797,Z4042⟩,⟨Z926,(R u36 Z2022 36),(R u57 Z3112 57),Z926⟩,⟨(R u85 Z1110 85),Z2276,Z3515,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u32 Z1190 32),Z2346,Z3615⟩,⟨Z469,(R u32 Z1501 32),(R Z2593 u122 122),Z3833⟩,⟨Z713,(R u36 Z1819 36),(R (R Z2884 u52 52) u64 64),Z4131⟩,⟨Z969,(R u121 Z2100 121),(R Z3207 u122 122),Z969⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1242 57),Z2375,Z3668⟩,⟨(R u76 Z500 76),Z1536,(R u124 Z2675 124),Z3896⟩,⟨Z792,(R u37 Z1908 37),(R u57 Z2928 57),Z792⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2164 u122 122),Z3331,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z1312 u28 28) u58 58),Z2437,Z3758⟩,⟨(R u76 Z547 76),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2769,Z3954⟩,⟨Z898,(R u101 Z1985 101),(R u121 Z3039 121),Z898⟩,⟨(R u21 Z1077 21),Z2221,Z3489,(R u21 Z1077 21)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1388 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3789⟩,⟨(R u76 Z613 76),(R (R Z1759 u97 97) u100 100),Z2806,Z4055⟩,⟨(R Z930 u81 81),(R u36 Z2029 36),(R (R Z3155 u117 117) u127 127),(R Z930 u81 81)⟩,⟨(R u21 Z1130 21),(R u101 Z2317 101),Z3524,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1196 32),Z2359,Z3619⟩,⟨Z479,(R u32 Z1511 32),(R (R Z2618 u52 52) u59 59),Z3861⟩,⟨Z722,(R (R u36 Z1841 36) u52 52),Z2900,Z4137⟩,⟨Z980,Z2117,(R u124 Z3302 124),Z980⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1265 121),Z2387,Z3710⟩,⟨Z510,Z1546,(R u124 Z2682 124),Z3910⟩,⟨(R u79 Z805 79),(R u101 Z1934 101),(R u121 Z2937 121),(R u79 Z805 79)⟩,⟨Z1031,(R Z2169 u122 122),Z3339,Z1031⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1336 u92 92) u122 122),(R (R Z2458 u44 44) u64 64),Z3762⟩,⟨Z554,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2777 u53 53),Z4023⟩,⟨(R Z904 u17 17),(R u101 Z1996 101),(R u124 Z3095 124),(R Z904 u17 17)⟩,⟨(R u21 Z1083 21),(R u76 Z2253 76),Z3500,(R u21 Z1083 21)⟩⟩,⟨⟨Z404,(R Z1392 u92 92),Z2560,Z3816⟩,⟨(R (R u76 Z617 76) u92 92),(R u36 Z1770 36),(R (R Z2832 u53 53) u63 63),Z4061⟩,⟨Z941,Z2051,(R (R Z3179 u58 58) u64 64),Z941⟩,⟨(R u21 Z1144 21),Z2330,Z3566,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1167 85),Z2339,Z3574⟩,⟨(R u65 Z447 65),(R u85 Z1482 85),Z2579,Z3826⟩,⟨(R Z669 u69 69),Z1782,(R (R Z2856 u117 117) u127 127),Z4120⟩,⟨Z954,(R u57 Z2067 57),Z3186,Z954⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1202 32),Z2367,Z3654⟩,⟨(R u76 Z489 76),(R u32 Z1516 32),Z2641,Z3874⟩,⟨(R u79 Z771 79),(R u101 Z1889 101),Z2908,(R (R Z4147 u63 63) u127 127)⟩,⟨(R Z988 u81 81),(R Z2142 u58 58),Z3318,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u81 81),Z2413,Z3718⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R Z1579 u15 15) u63 63),(R Z2696 u100 100),Z3943⟩,⟨(R u76 Z816 76),(R u101 Z1941 101),(R u121 Z2942 121),(R u76 Z816 76)⟩,⟨(R Z1041 u92 92),(R (R Z2194 u44 44) u59 59),Z3424,(R Z1041 u92 92)⟩⟩,⟨⟨Z284,Z1341,Z2477,Z3776⟩,⟨(R u76 Z596 76),(R u36 Z1726 36),Z2793,Z4034⟩,⟨Z923,(R u36 Z2016 36),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z923⟩,⟨(R u85 Z1107 85),(R u76 Z2262 76),Z3510,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1171 85),Z2343,Z3608⟩,⟨Z459,(R u85 Z1493 85),(R Z2589 u122 122),Z3830⟩,⟨Z694,Z1811,(R (R Z2880 u52 52) u64 64),Z4125⟩,⟨(R Z962 u17 17),(R u57 Z2080 57),Z3200,(R Z962 u17 17)⟩⟩,⟨⟨Z87,(R Z1230 u96 96),Z2372,Z3661⟩,⟨(R u76 Z497 76),Z1520,Z2645,Z3878⟩,⟨(R u79 Z776 79),Z1905,(R u57 Z2925 57),Z4163⟩,⟨(R (R Z1011 u28 28) u52 52),Z2154,Z3325,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z151 36),(R Z1309 u28 28),(R u79 Z2426 79),Z3752⟩,⟨(R u79 (R u76 Z544 76) 79),(R u32 Z1608 32),Z2766,Z3951⟩,⟨Z894,(R u37 Z1969 37),(R u124 (R u121 Z3027 121) 124),Z894⟩,⟨(R u85 Z1066 85),Z2218,Z3456,(R u85 Z1066 85)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1365 u28 28) u59 59),Z2487,Z3783⟩,⟨(R u76 Z606 76),(R Z1737 u33 33),(R Z2802 u117 117),Z4043⟩,⟨Z927,Z2025,(R (R Z3129 u53 53) u63 63),Z927⟩,⟨(R u85 Z1111 85),(R u37 Z2278 37),Z3517,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1191 32),Z2347,Z3616⟩,⟨Z476,(R u32 Z1503 32),Z2594,Z3835⟩,⟨Z718,(R u36 Z1822 36),(R (R Z2885 u52 52) u64 64),(R (R Z4132 u63 63) u127 127)⟩,⟨Z970,(R u121 Z2102 121),(R Z3209 u122 122),Z970⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1245 57),Z2376,Z3670⟩,⟨(R u76 Z501 76),Z1543,Z2677,Z3900⟩,⟨(R u32 Z793 32),(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u32 Z793 32)⟩,⟨Z1018,(R Z2166 u122 122),Z3333,Z1018⟩⟩,⟨⟨(R u76 Z172 76),(R Z1313 u58 58),Z2439,Z3759⟩,⟨(R u76 Z548 76),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2770,Z3957⟩,⟨Z899,(R u101 Z1986 101),(R u121 Z3040 121),Z899⟩,⟨(R u21 Z1078 21),Z2222,Z3491,(R u21 Z1078 21)⟩⟩,⟨⟨Z400,(R Z1389 u92 92),(R u121 Z2516 121),Z3792⟩,⟨(R (R u76 Z614 76) u92 92),(R (R Z1760 u97 97) u100 100),Z2812,Z4056⟩,⟨(R Z932 u81 81),(R u36 Z2030 36),Z3158,(R Z932 u81 81)⟩,⟨(R u21 Z1131 21),(R u101 Z2320 101),Z3525,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1197 32),Z2361,Z3620⟩,⟨(R Z480 u12 12),(R u32 Z1512 32),(R (R Z2619 u52 52) u59 59),Z3866⟩,⟨Z723,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2902,(R (R Z4140 u63 63) u127 127)⟩,⟨Z982,Z2135,Z3304,Z982⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1268 121),(R (R Z2406 u15 15) u63 63),Z3712⟩,⟨Z512,(R Z1550 u96 96),(R u124 Z2684 124),Z3911⟩,⟨(R u79 Z807 79),(R u101 Z1935 101),(R u121 Z2938 121),(R u79 Z807 79)⟩,⟨(R Z1036 u92 92),Z2170,Z3341,(R Z1036 u92 92)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1337 u92 92) u122 122),(R (R Z2460 u44 44) u64 64),Z3763⟩,⟨(R u79 Z555 79),Z1712,(R Z2778 u53 53),Z4024⟩,⟨(R Z906 u17 17),(R u101 Z1997 101),(R u124 (R Z3099 u122 122) 124),(R Z906 u17 17)⟩,⟨(R u21 Z1085 21),(R u124 Z2255 124),Z3501,(R u21 Z1085 21)⟩⟩,⟨⟨Z405,(R u21 Z1449 21),(R (R Z2562 u52 52) u58 58),Z3817⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z1771 36),Z2838,Z4063⟩,⟨Z943,Z2052,(R (R Z3180 u58 58) u64 64),Z943⟩,⟨(R u85 Z1156 85),Z2332,Z3568,(R u85 Z1156 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
