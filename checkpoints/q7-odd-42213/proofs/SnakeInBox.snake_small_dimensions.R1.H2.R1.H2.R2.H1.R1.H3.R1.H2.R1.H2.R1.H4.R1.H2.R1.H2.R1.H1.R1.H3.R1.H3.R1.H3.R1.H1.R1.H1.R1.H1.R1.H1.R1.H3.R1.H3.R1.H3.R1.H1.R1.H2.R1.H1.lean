import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2722844 : Store4 := (node (node (node (node (node (lf 155653) (lf 106114751766673) (lf 136904298930391) (lf 9408965512754617893054)) (node (lf 44533509398537) (lf 69823350956091) (lf 53332690051105) (lf 3195179)) (node (lf 119307280490633) (lf 7047094343) (lf 136904835916005) (lf 125353990062096)) (node (lf 11879620745) (lf 7583965201) (lf 1007715) (lf 131956831289446))) (node (node (lf 11074084997) (lf 102266662445202) (lf 6376087635) (lf 17248821441)) (node (lf 10134659219) (lf 35738356260897) (lf 1859683) (lf 3227975)) (node (lf 10805764239) (lf 1679437) (lf 132507057823917) (lf 1572928)) (node (lf 1417261) (lf 5839167571) (lf 1728691) (lf 1417261))) (node (node (lf 13355786375) (lf 4161159206) (lf 14832804045) (lf 3178761)) (node (lf 117110136283283) (lf 6778626117) (lf 1044961022799544484) (lf 3293533)) (node (lf 10805780625) (lf 15906480269) (lf 13503521126143398363182) (lf 136351522422836)) (node (lf 4228259887) (lf 46734747664404) (lf 8523833403) (lf 4228259887))) (node (node (lf 84122371432581) (lf 9224227824150620029082) (lf 123710025162959) (lf 3326235)) (node (lf 10268893331) (lf 6912860231) (lf 8781695141208057757862) (lf 3260783)) (node (lf 15369347237) (lf 13893165199) (lf 1974385) (lf 139652204838996)) (node (lf 1450033) (lf 51682885648454) (lf 140754267373756) (lf 1450033)))) (node (node (node (lf 1204357) (lf 16174817457) (lf 123709622493337) (lf 17249067201)) (node (lf 6493974569610265067656) (lf 8523341883) (lf 53332622934048) (lf 3326251)) (node (lf 972861642219094152) (lf 43985163288584) (lf 16712016103) (lf 1245208)) (node (lf 127555161342116) (lf 123709085573265) (lf 811059) (lf 139654083887216))) (node (node (lf 11074183301) (lf 32988906012708) (lf 14967070875) (lf 141303419248833)) (node (lf 29138736029715) (lf 35738289143840) (lf 1876069) (lf 3162443)) (node (lf 855771900466610318) (lf 6241755205) (lf 15906676941) (lf 1867876)) (node (lf 4094009381) (lf 5839151123) (lf 16712130775) (lf 4094009381))) (node (node (lf 13356032135) (lf 1531963) (lf 69825498701915) (lf 3326217)) (node (lf 117110136283269) (lf 6778560517) (lf 61029808365607) (lf 3277151)) (node (lf 15100813457) (lf 7449747535) (lf 132507192058063) (lf 123158187999296)) (node (lf 7449468967) (lf 121510599237781) (lf 2056379) (lf 7449468967))) (node (node (lf 684626317392527492) (lf 1423172670715281452) (lf 15101321423) (lf 3178789)) (node (lf 118207768879239) (lf 56630687948871) (lf 1908841) (lf 3252619)) (node (lf 125906229502117) (lf 8781650092566125265038) (lf 508967238281003056) (lf 131955757547606)) (node (lf 62126769446929) (lf 119311441748167) (lf 69827243663455) (lf 62126769446929)))) (node (node (node (lf 1409359877) (lf 434227) (lf 1008925627905638552) (lf 141304358904033)) (node (lf 7674638256168252850312) (lf 140200686117051) (lf 123710025212121) (lf 3309873)) (node (lf 155037179789339) (lf 647245) (lf 16712081641) (lf 117657945423896)) (node (lf 127555161325704) (lf 132505178579089) (lf 2023651) (lf 127555161325704))) (node (node (lf 1543577607) (lf 103915996881045) (lf 53332555767885) (lf 3195139)) (node (lf 46730922074117) (lf 869299194305052832) (lf 3984965149814424109092) (lf 3293515)) (node (lf 999903581216882830) (lf 14027432133) (lf 1957999) (lf 2080894)) (node (lf 12685025453) (lf 14295916691) (lf 2039929) (lf 12685025453))) (node (node (lf 13745036271621) (lf 4228341787) (lf 69825364451415) (lf 3227925)) (node (lf 1677910035) (lf 11953940565911115702276) (lf 495453140528414758) (lf 3228003)) (node (lf 123708011454617) (lf 7449862223) (lf 132507191861423) (lf 136352327729216)) (node (lf 11879702695) (lf 990910679573217428) (lf 17249034477) (lf 11879702695))) (node (node (lf 1216014783430647814) (lf 12685107381) (lf 17114587355) (lf 3326245)) (node (lf 18143619768341) (lf 118211393151111) (lf 66528037642343) (lf 3342715)) (node (lf 6912532487) (lf 62128917192783) (lf 132507057856721) (lf 126458870415456)) (node (lf 11879702673) (lf 8191327264458147414166) (lf 69827176546366) (lf 11879702673)))) (node (node (node (lf 4630683653) (lf 417811) (lf 1794139) (lf 17249018081)) (node (lf 1812111379) (lf 17114325179) (lf 9445746397716005191840) (lf 3309885)) (node (lf 119859250946194) (lf 1695949) (lf 62129722662957) (lf 131951596797976)) (node (lf 163831125229612) (lf 1080978823360118928) (lf 2056403) (lf 163831125229612))) (node (node (lf 4764917767) (lf 846776247694688404) (lf 15101305051) (lf 3293443)) (node (lf 10182981044251920580612) (lf 1153027620231053472) (lf 128108474179749) (lf 3342675)) (node (lf 53330676293657) (lf 14832738501) (lf 69826572574799) (lf 123157382692916)) (node (lf 15906218125) (lf 51132995625029) (lf 136905708339416) (lf 15906218125))) (node (node (lf 9739988966106397196292) (lf 12819325107) (lf 12913288357382577635406) (lf 3211543)) (node (lf 5838675991) (lf 116561924366468) (lf 128108608413863) (lf 3309933)) (node (lf 55528894275589) (lf 14966989007) (lf 140203773255855) (lf 125358553464916)) (node (lf 12819226767) (lf 1761367) (lf 17248788669) (lf 12819226767))) (node (node (lf 11745222791) (lf 12685058221) (lf 17114587343) (lf 3260711)) (node (lf 17593863946248) (lf 117661570228358) (lf 7584161893) (lf 105562780467216)) (node (lf 15503515783) (lf 62128917192781) (lf 8892402629997261095088) (lf 126459138850916)) (node (lf 132503030849681) (lf 9076798001593970114710) (lf 9445881521099734106302) (lf 132503030849681))))) (node (node (node (node (lf 155655) (lf 132504104607917) (lf 123709622509721) (lf 17249067257)) (node (lf 2951695242168969052172) (lf 4362592303) (lf 53332689952801) (lf 3244331)) (node (lf 720660063086346376) (lf 5436399625) (lf 15638257893) (lf 126453501706256)) (node (lf 15637815461) (lf 62128917192721) (lf 1007699) (lf 136354877866086))) (node (node (lf 13221568645) (lf 1482805) (lf 8255168603) (lf 141303956250849)) (node (lf 12013756563) (lf 35738356162593) (lf 6913040483) (lf 3260743)) (node (lf 12819112087) (lf 5436448837) (lf 16175177933) (lf 1736788)) (node (lf 3288703013) (lf 6107603027) (lf 1126035161941164210) (lf 3288703013))) (node (node (lf 11208351879) (lf 4161159190) (lf 1008927827197329612) (lf 3211529)) (node (lf 99516071190661) (lf 5167947781) (lf 1062975421309026468) (lf 3342685)) (node (lf 12953329817) (lf 1695823) (lf 13503584177088541343790) (lf 139650057355316)) (node (lf 7449485359) (lf 50583239688212) (lf 1702429936633724986) (lf 7449485359))) (node (node (lf 9731907717) (lf 1548349) (lf 140202833862871) (lf 3178785)) (node (lf 118207768879251) (lf 6912925767) (lf 9076843046387410583718) (lf 3285391)) (node (lf 12148056197) (lf 16040845519) (lf 62129856716849) (lf 123159664394326)) (node (lf 35737416622097) (lf 51682885648406) (lf 137454792966332) (lf 35737416622097)))) (node (node (node (lf 1204359) (lf 16174686353) (lf 136903762026649) (lf 141304358969585)) (node (lf 7674566190327676371080) (lf 8523341871) (lf 436900847076114464) (lf 3178801)) (node (lf 972865490711134344) (lf 57179302821896) (lf 136905372803301) (lf 98966247473176)) (node (lf 1044931881714614408) (lf 132505178595473) (lf 679987) (lf 139654620758136))) (node (node (lf 13221666949) (lf 32988906012692) (lf 9224371956933029675162) (lf 9482770504547611443392)) (node (lf 46730922074131) (lf 35738289045536) (lf 55531981545509) (lf 3195211)) (node (lf 999887088542466190) (lf 7315497029) (lf 15906676909) (lf 1884262)) (node (lf 7315234853) (lf 12470404365078758055954) (lf 17114783975) (lf 7315234853))) (node (node (lf 7305658333200028598407) (lf 4228358203) (lf 53332690001999) (lf 3244303)) (node (lf 810731505810817156) (lf 55531042086981) (lf 56631493189671) (lf 3293535)) (node (lf 15101075617) (lf 6375989319) (lf 132507192058031) (lf 125357211287616)) (node (lf 4228243471) (lf 119311307415701) (lf 17114816731) (lf 4228243471))) (node (node (lf 95117487743109) (lf 1423171021246464044) (lf 17114603743) (lf 3195173)) (node (lf 14429642899) (lf 56630687883271) (lf 62129454243941) (lf 3187075)) (node (lf 125906229436549) (lf 1712209) (lf 508967238012370992) (lf 136353804124246)) (node (lf 11215908654132681342992) (lf 122610110881991) (lf 69827243532351) (lf 11215908654132681342992)))) (node (node (node (lf 2483101701) (lf 3959857203) (lf 1117012018962530456) (lf 141304358904001)) (node (lf 7674638256168252833928) (lf 12953575599) (lf 141302345441489) (lf 3326257)) (node (lf 12550627475) (lf 745549) (lf 1117024664621465828) (lf 123155503644696)) (node (lf 385069) (lf 132506252353681) (lf 2023635) (lf 385069))) (node (node (lf 2617319431) (lf 103366241173668) (lf 1567305453124927564) (lf 3227907)) (node (lf 46732801155093) (lf 1153027620231151792) (lf 468429893160960036) (lf 3342667)) (node (lf 1318945) (lf 14832771277) (lf 69826572574823) (lf 105565196386356)) (node (lf 15906250925) (lf 14698602707) (lf 1153058410315186392) (lf 15906250925))) (node (node (lf 1140924421) (lf 4501284810151336230938) (lf 69825364418639) (lf 3277077)) (node (lf 47830433718291) (lf 125908377247941) (lf 468430992672604198) (lf 3309923)) (node (lf 123708011454609) (lf 7449731087) (lf 140203773452495) (lf 139650862661696)) (node (lf 12819243183) (lf 972894631594852500) (lf 17249034429) (lf 12819243183))) (node (node (lf 9731956871) (lf 106115557138605) (lf 140202699579599) (lf 3162407)) (node (lf 18143619768329) (lf 127007486173319) (lf 7584161895) (lf 83572547584016)) (node (lf 1324114368627269638) (lf 53331750412305) (lf 132507057660081) (lf 131956428636256)) (node (lf 16174686383) (lf 9076798002144061571222) (lf 69827176415294) (lf 16174686383)))) (node (node (node (lf 4630814725) (lf 12550840499) (lf 6376104027) (lf 17249018049)) (node (lf 3422724115) (lf 17114325167) (lf 9445746397716005126304) (lf 3277119)) (node (lf 10805797015) (lf 1794253) (lf 1639371844329504812) (lf 136349643374616)) (node (lf 1433773) (lf 1080987069898670224) (lf 2056371) (lf 1433773))) (node (node (lf 4765048839) (lf 103366241058964) (lf 14832853205) (lf 3318163)) (node (lf 10182981059645083369476) (lf 1153027620096835744) (lf 130307497435301) (lf 3178845)) (node (lf 53330676293649) (lf 15906480325) (lf 69826572574767) (lf 125356405981236)) (node (lf 8707709976289488437388) (lf 51132995510293) (lf 140754200363224) (lf 8707709976289488437388))) (node (node (lf 84122371432583) (lf 12819325083) (lf 123710025195735) (lf 3277079)) (node (lf 5838659603) (lf 125358017388676) (lf 127008828350631) (lf 3342701)) (node (lf 1315079681447600132) (lf 16040730831) (lf 1080995317645164718) (lf 126458065109076)) (node (lf 16040583343) (lf 52232641470535) (lf 15906611389) (lf 16040583343))) (node (node (lf 13892706439) (lf 864795044787683500) (lf 9371954918371161194702) (lf 3309863)) (node (lf 17593863929864) (lf 126457663250566) (lf 8121032805) (lf 116557896908816)) (node (lf 126455515504774) (lf 53331750395921) (lf 9445818464107209818288) (lf 131956697071716)) (node (lf 12953460909) (lf 123709622509781) (lf 9445881521099733975230) (lf 12953460909))))) (node (node (node (node (lf 141838207991812) (lf 132503030833297) (lf 136903762043033) (lf 17249067249)) (node (lf 88520417992841) (lf 8523358271) (lf 53332555735073) (lf 3260715)) (node (lf 7969714099905612644488) (lf 5436383241) (lf 136905372803303) (lf 131951059927056)) (node (lf 15637717129) (lf 101553901350691461298487312) (lf 1007667) (lf 139653412798566))) (node (node (lf 11074117765) (lf 29140480991253) (lf 6376087579) (lf 141303956250817)) (node (lf 7748434236364146507923) (lf 35738221944865) (lf 194620404039779) (lf 3293511)) (node (lf 14966841505) (lf 6241787981) (lf 16175177901) (lf 1753174)) (node (lf 4094042157) (lf 5704933395) (lf 17114800375) (lf 4094042157))) (node (node (lf 13355835527) (lf 3355754518) (lf 1826911) (lf 3227913)) (node (lf 117108257235077) (lf 6778691653) (lf 1062977070777794724) (lf 3211615)) (node (lf 15100813465) (lf 5436465223) (lf 13503584176538181550126) (lf 116561118134336)) (node (lf 4228243495) (lf 117112149942421) (lf 2089211) (lf 4228243495))) (node (node (lf 10268778629) (lf 35738222026805) (lf 15101321431) (lf 3211553)) (node (lf 10268893319) (lf 5839052807) (lf 9076870068535266164902) (lf 3309935)) (node (lf 15369412773) (lf 14966972559) (lf 62129722499121) (lf 125358687682646)) (node (lf 62126769446959) (lf 47834259308566) (lf 140753327849660) (lf 62126769446959)))) (node (node (node (lf 9798992004) (lf 132504104607889) (lf 136904298930329) (lf 141304358969569)) (node (lf 7674638247921714299016) (lf 11732696719620923932718) (lf 53332622835744) (lf 3211569)) (node (lf 972865490711117960) (lf 57179973926920) (lf 16175145189) (lf 105563317338136)) (node (lf 127554490237064) (lf 132506252353741) (lf 67076786634802) (lf 127554490237064))) (node (node (lf 13221798021) (lf 29140413874196) (lf 1810525) (lf 3162371)) (node (lf 46732801122323) (lf 35738154827808) (lf 486445941139456068) (lf 3244363)) (node (lf 999903581619568790) (lf 7315628109) (lf 15906480301) (lf 1966192)) (node (lf 7315365933) (lf 14430150867) (lf 17114783959) (lf 7315365933))) (node (node (lf 1122313) (lf 4094124083) (lf 69825498701911) (lf 3178773)) (node (lf 954846693886673028) (lf 46734412128261) (lf 61029808136231) (lf 3318163)) (node (lf 106113677861009) (lf 7449731143) (lf 140203907735759) (lf 126456722931776)) (node (lf 7449600047) (lf 121510330671253) (lf 17114816699) (lf 7449600047))) (node (node (lf 112711552868493) (lf 106115557187765) (lf 140202699612375) (lf 3227941)) (node (lf 14429642887) (lf 12027736550504854511622) (lf 66527500755045) (lf 3219847)) (node (lf 1368103) (lf 6510223439) (lf 508966138500743216) (lf 139652339056726)) (node (lf 11216124826914795126800) (lf 119311441649815) (lf 69826438225983) (lf 11216124826914795126800)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 1117015867454570648) (lf 141304358772929)) (node (lf 1204243) (lf 140200686117039) (lf 9445746397716005191888) (lf 3178813)) (node (lf 14698111123) (lf 745551) (lf 1941613) (lf 125354526933016)) (node (lf 483373) (lf 1080987069898670284) (lf 2023603) (lf 483373))) (node (node (lf 4764803079) (lf 103366241173652) (lf 1567303803656110156) (lf 3252619)) (node (lf 46732801122309) (lf 1153027620231151776) (lf 486445941139210276) (lf 3293521)) (node (lf 35736342700049) (lf 15906513101) (lf 62129856897103) (lf 116560312827956)) (node (lf 15906218149) (lf 14430134419) (lf 140754200477928) (lf 15906218149))) (node (node (lf 1677795333) (lf 12819341499) (lf 12913153249393756520526) (lf 3326229)) (node (lf 1677910023) (lf 117111747289221) (lf 495453140528185382) (lf 3342691)) (node (lf 1351717) (lf 4058707078566841466894) (lf 140203773452463) (lf 117661971955796)) (node (lf 16040468655) (lf 990909030104334484) (lf 16846266557) (lf 16040468655))) (node (node (lf 11745239183) (lf 12953559221) (lf 14967038159) (lf 3211559)) (node (lf 17593863946260) (lf 127008023044231) (lf 8121032807) (lf 1179664)) (node (lf 11745419399) (lf 6510223437) (lf 9445818464107210014928) (lf 136354475212896)) (node (lf 106114751783057) (lf 9076770979996205891734) (lf 69826371108926) (lf 106114751783057)))) (node (node (node (lf 9463472261) (lf 12148170899) (lf 6241869907) (lf 17248952545)) (node (lf 1812127763) (lf 1144019871287689390) (lf 9445746397715736690848) (lf 3350935)) (node (lf 10805797007) (lf 1794255) (lf 1639370194458083372) (lf 139648178307096)) (node (lf 1532079) (lf 1080987069898653840) (lf 1859795) (lf 1532079))) (node (node (lf 10134560903) (lf 3422871575) (lf 15101305045) (lf 3326211)) (node (lf 99516071190675) (lf 1613893) (lf 1062977070778040516) (lf 3244381)) (node (lf 1297089471455625232) (lf 13758931085) (lf 69826438291535) (lf 126455917625396)) (node (lf 1433647) (lf 50583239802948) (lf 2056315) (lf 1433647))) (node (node (lf 9731907719) (lf 12550824091) (lf 140202833862875) (lf 3293463)) (node (lf 5838659591) (lf 1630279) (lf 9076870068535266394310) (lf 3211631)) (node (lf 1315106069726666756) (lf 14966972615) (lf 1144046262788145326) (lf 131955623329876)) (node (lf 16040452239) (lf 52232641470487) (lf 140754267504860) (lf 16040452239))) (node (node (lf 927837190414786694) (lf 1564735) (lf 1843297) (lf 3326247)) (node (lf 88520954929301) (lf 5436399685) (lf 8121098345) (lf 117657408552976)) (node (lf 11879637157) (lf 7584096337) (lf 9445818464106941382832) (lf 136354743648356)) (node (lf 11879686289) (lf 136903762043093) (lf 9445881521099197104318) (lf 11879686289))))) (node (node (node (node (lf 1106053) (lf 12953460881) (lf 136904298930389) (lf 17249067233)) (node (lf 97317584773263) (lf 69823350956079) (lf 53332622934096) (lf 3309867)) (node (lf 972865490711134356) (lf 57179973926980) (lf 16175145191) (lf 139647641436176)) (node (lf 96768164659336) (lf 132506252353743) (lf 811091) (lf 136355548954736))) (node (node (lf 13221601413) (lf 33538661720085) (lf 14967087323) (lf 141303956119745)) (node (lf 1220629) (lf 35738289143856) (lf 15504023779) (lf 3342663)) (node (lf 12819030159) (lf 7315529805) (lf 132507057627309) (lf 1835104)) (node (lf 7315267629) (lf 6107619411) (lf 16712130791) (lf 7315267629))) (node (node (lf 13355901063) (lf 4161060886) (lf 53332690034775) (lf 3293449)) (node (lf 117110136316053) (lf 5704818693) (lf 1892455) (lf 3244383)) (node (lf 12953329809) (lf 6376005711) (lf 140203907735783) (lf 117660629778496)) (node (lf 3154436111) (lf 121510599237829) (lf 2056411) (lf 3154436111))) (node (node (lf 10268844169) (lf 35738221977645) (lf 140202833862863) (lf 3244321)) (node (lf 14429659287) (lf 6912794631) (lf 9076870067985174806694) (lf 3342703)) (node (lf 15369281669) (lf 16040714383) (lf 508967238281003088) (lf 126458199326806)) (node (lf 62126769446957) (lf 51682885550102) (lf 2089087) (lf 62126769446957)))) (node (node (node (lf 1089541) (lf 1466419) (lf 1117015867454570708) (lf 141304358969537)) (node (lf 7674638256168252850316) (lf 12953575611) (lf 53332488618016) (lf 3244337)) (node (lf 155037179535378) (lf 57179973910536) (lf 16712016101) (lf 116558433779736)) (node (lf 127555161342088) (lf 123709085556881) (lf 2056439) (lf 127555161342088))) (node (node (lf 1105927) (lf 32988905898004) (lf 53332555817045) (lf 3187075)) (node (lf 29138736029701) (lf 141300197744817) (lf 486445941139456036) (lf 3260747)) (node (lf 999903581619536014) (lf 6241755149) (lf 1080994217999302828) (lf 2031736)) (node (lf 11879686309) (lf 14698586323) (lf 16577781975) (lf 11879686309))) (node (node (lf 1677795335) (lf 8254890043) (lf 69825498701903) (lf 3195157)) (node (lf 1237015) (lf 55531042021381) (lf 495453140528414790) (lf 3342687)) (node (lf 123705863905425) (lf 5302181903) (lf 140203907735727) (lf 131954281152576)) (node (lf 4058562945784431820814) (lf 990910679573217476) (lf 16846119099) (lf 4058562945784431820814))) (node (node (lf 112161729912964) (lf 12953559227) (lf 14967070935) (lf 3309861)) (node (lf 1253401) (lf 127008023109831) (lf 7047274597) (lf 3309947)) (node (lf 6912598055) (lf 7583965263) (lf 132507192107217) (lf 125359358771296)) (node (lf 12953460911) (lf 9076798002144061571270) (lf 69827176546398) (lf 12953460911)))) (node (node (node (lf 2483200005) (lf 483379) (lf 1117015867454554264) (lf 17249018097)) (node (lf 1543675923) (lf 17114341567) (lf 8302034753247350751392) (lf 3277117)) (node (lf 14698373275) (lf 181425459019852) (lf 62129722662989) (lf 126454038577176)) (node (lf 483375) (lf 1008921229322190992) (lf 2056419) (lf 483375))) (node (node (lf 2617434119) (lf 99517749035156) (lf 123709890978005) (lf 3260675)) (node (lf 10182836929063844724740) (lf 9445602264933595480224) (lf 130307766132933) (lf 3277139)) (node (lf 53328528744465) (lf 14027432077) (lf 62129856897071) (lf 117659824472116)) (node (lf 15906349229) (lf 1744981) (lf 140754200477912) (lf 15906349229))) (node (node (lf 1677860873) (lf 12685107355) (lf 12913288357932669026382) (lf 3162391)) (node (lf 47830433718279) (lf 125908377182341) (lf 128108608643271) (lf 3178861)) (node (lf 55528894341157) (lf 14027448519) (lf 131407143362735) (lf 123159530176596)) (node (lf 16040452263) (lf 990910679573102740) (lf 17248919741) (lf 16040452263))) (node (node (lf 13892722831) (lf 12953559213) (lf 17114587351) (lf 3227943)) (node (lf 13745371906056) (lf 126458200178887) (lf 66528037642341) (lf 98965710602256)) (node (lf 15503581351) (lf 7583965261) (lf 9445818464107210014896) (lf 139653010145376)) (node (lf 132504104607919) (lf 9076798002144061472918) (lf 9445881521099734106334) (lf 132504104607919)))) (node (node (node (lf 10000343173) (lf 12550824083) (lf 8255152219) (lf 17248952513)) (node (lf 3025491222364862709779) (lf 1581121) (lf 9445746396616225063072) (lf 3227973)) (node (lf 12819112091) (lf 14631420108) (lf 16175177957) (lf 1474612)) (node (lf 12483674284) (lf 1728595) (lf 1859763) (lf 12483674284))) (node (node (lf 11208302727) (lf 4228177943) (lf 15101305037) (lf 3350935)) (node (lf 117108257235091) (lf 5704884293) (lf 1062977070778040484) (lf 3277149)) (node (lf 1297089473536073752) (lf 15906611405) (lf 69826438291503) (lf 131953475846196)) (node (lf 3288719399) (lf 50583239802900) (lf 8523833435) (lf 3288719399))) (node (node (lf 10268778631) (lf 16845856923) (lf 15101321435) (lf 3195163)) (node (lf 10256777027746147745798) (lf 5839118407) (lf 9076870068535266394278) (lf 3244399)) (node (lf 12148121765) (lf 16040714439) (lf 1144045712428351662) (lf 136353669906516)) (node (lf 8781505959783715618958) (lf 52232641372183) (lf 140754267504828) (lf 8781505959783715618958))) (node (node (lf 26940249612297) (lf 4362592315) (lf 53332690051153) (lf 3162411)) (node (lf 119307817394325) (lf 4765294601) (lf 132506789404901) (lf 123154966773776)) (node (lf 15637733541) (lf 6510223377) (lf 9445818463007429755056) (lf 139653278580836)) (node (lf 16174686381) (lf 119311441764505) (lf 9445881518900173848766) (lf 16174686381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf8a3c6c2e307c1 0xa540cf478f8742 0x160c2f942918522 0x1e4e30a849e8f23) (w 0x8443cac0b30455 0x16b423983ee8f2f 0x18bc334815c8f33 0x137a3cdc0050c5a)) (q (w 0x3d23cec5950b3e 0x14cc2f8479f81b2 0x5940af852e8f43 0x16841e2833b0472) (w 0x164c2cc85f6878b 0x147c01582da8f47 0x171c2ee83cf07a2 0x15c07c47a5875e))) (q (q (w 0x1ea62c282428f4f 0x11a6234845f063d 0xf423d5c58b07c5 0x90a3d6c5dd0b32) (w 0x17142ee47af8422 0x1ece1d083be8f63 0x1ed607385ad07e5 0x1ede05e80c30019)) (q (w 0x3843dcc0e50019 0xfc42c983f68f77 0xfde371867887e3 0x1cea33cc6030f61) (w 0x1d623dec73f0a3e 0x1d223dfc75d0a3e 0x17723e0c61b0c32 0x51408547c38b1e)))) (q (q (q (w 0xa3c149819e8f8b 0x1f260a1810a8f8f 0x17823e5c4a3099d 0xf423e6c5c50c12) (w 0x52c3a847cf818e 0x186c3a947d18eea 0x147c3d847d38c06 0x1f563a9874f0e96)) (q (w 0x17823ebc6ed0d55 0x9d43e647d98b8a 0x1f761d083e08fb7 0x181c2e282790bc1) (w 0x1f8614d819e8fbf 0x15aa3f1c6030b65 0x1f243a447e589e2 0x17ea3f3c10b028a))) (q (q (w 0x18243a847e9852e 0x12ca3f5c7d30f16 0x160c2f747ed8b0e 0xf023f8c3e10fdf) (w 0x17142ef47f38742 0x1fde14285f28feb 0x1f623fcc1790095 0x1bb432f47fb8c0e)) (q (w 0x1c7c06387228cbf 0x1ffe2ca82348ffb 0x8b2400c1fb033d 0x71c12048038422) (w 0x82415d41c78396 0x10b428a85e2900b 0x1d04063875e900f 0x202e28f85e49013))))) (q (q (q (q (w 0x177a31dc63b0cb9 0x31c3b0465d8b36 0x594119480d8e86 0x1cfc063875c901f) (w 0x1a1c36686b09023 0x8d2409c199062e 0x3240ac0c1043a 0xd4c3f848178182)) (q (w 0x824159434f869e 0x1fc613a85e086a7 0x20660a182970571 0x206e21682630bc1) (w 0x1a260cc863f0d11 0xf8240ec3ad07a1 0xa5c097481f8f22 0x57c14882b29043))) (q (q (w 0x1624259482384ea 0x209e2e4819e904b 0x17d23dac4770f69 0x6bc0cf48298a66) (w 0x20b629185e49057 0x1cca417c6030b69 0x1792418c73902a2 0xa1415548338a2a)) (q (w 0x20de23283f0906b 0x10aa41cc5bf0be5 0x10fc24a483b8b8e 0x20fe2c583c0907b) (w 0x16da343c6870331 0x11ac24e48418b4a 0x14c42fa4843828a 0x7ec0af8190908b)))) (q (q (q (w 0x212610482b8908f 0x20860a5846b1041 0x205a425c58f0bc1 0xa1412048178192) (w 0x1d143078760909b 0xd74214847a909f 0x168a094c12f0252 0x1f5c36e44298b9e)) (q (w 0x21462a0847b862e 0x1fda429c2bd060d 0x215e42688558b0a 0x17142fb4859889a) (w 0x2176374863290b7 0x67a42fc0050d06 0x17641ea486184f2 0x218e11b823b0b42))) (q (q (w 0x1ab2430c27110c1 0x217618b800510ba 0x8a2432c16d0489 0x11341f048678422) (w 0x21ae16283bc90d3 0x168a436c529097d 0x21c610f886f8b92 0x902439c5890481)) (q (w 0x13e418348758422 0x4ac12d829c90ef 0x18fc31e4879825e 0xef42c384ac8c7b) (w 0x21ee16283068c7f 0x16ca43ec28510e9 0x169c2da487f8822 0x1232441c4d91103)))))) (q (q (q (q (q (w 0x11dc2fb488586fa 0x2226162874a910f 0x4e4445c37d091d 0xd5c293831e911b) (w 0x15d2293c57d0aee 0x16ca447c57d0366 0x17340cf489187fa 0x225606c83e69127)) (q (w 0x33c07c4897889a 0x226e1c1848c9133 0x123a44ec2c50785 0x18cc002489f86d6) (w 0xecc21446338c6a 0x18d6162873a8853 0x67a450c21d0019 0x2cc40148a382ee))) (q (q (w 0x229e22785f2914b 0x123a42fc85f0331 0xaf426048a986fe 0x161411548ab82aa) (w 0x22be1be8306915b 0x12b2341c6830331 0x1ab418b48b18b02 0x13e41be887a8d5b)) (q (w 0x8d40b188a090f7 0xb1443b48a18476 0x180c30b878890ef 0x67c1da88709167) (w 0x21c60b38161001a 0x220445ac6030e61 0x7a415548b789b2 0x874437819e9173)))) (q (q (q (w 0x21d439f486f82be 0x5b43a7828510de 0x21f439d48bb82ee 0x1d2a45ec16d10ee) (w 0x22f61be88bd10ee 0x3445d887110de 0x136c02485a705ba 0x229439f487182ee)) (q (w 0x21c40b18167117a 0x186c30b85b907d2 0x169c16e81551106 0x21c638488b709b2) (w 0x16d245dc0b30459 0x186c2da48bd8c2e 0x16d430b872c917f 0x168a460c5a709b2))) (q (q (w 0x2132461c2330ba6 0x1c82462c72102da 0x83c46248c78272 0x21c09648c59186) (w 0x168c12e82590262 0x1be40fe819f0b92 0x3ec02680570322 0x642464c7330166)) (q (w 0x1c7a042c087010a 0x232e07d80878166 0x168c12e82590259 0x6440fe819f0b92) (w 0x1f404288cb009a 0x4c203ec049118e 0x17242d1825d04b2 0x28e0518220810b))))) (q (q (q (q (w 0x6ea110c87b0e01 0xc7c11081fd00da 0x17442e985c7097e 0x67c09880a30b46) (w 0x179c03e8085053a 0x136c0bb82dd118a 0x7a441a406d89b2 0x231446388c900da)) (q (w 0x16e41f583ed07d2 0x22fc0bb82ef09b6 0x230443885a709b2 0x169c2da8709116e) (w 0x14ac25f406d89b2 0x21615e83c080fb 0xef2098c5850be5 0x18b400242218862))) (q (q (w 0x3641f242598c5e 0xfae22687dc853b 0x1f4c22688950e11 0xb7430d806d0e8e) (w 0x174642c874287db 0x1cc22e9c0a701e9 0xfb4316c16d10b2 0xfb603687250c06)) (q (w 0x21fa317c5c50bf1 0x169c1db806d07da 0x912036c4d908fa 0x58c00643ed8422) (w 0x213410788c310de 0x21643aa83e902ee 0x1d8426d804902da 0x220c30d87450c06)))) (q (q (q (w 0x13642d385b900da 0xfa443e873487d3 0x1b40b687450ec2 0x1b644186030c36) (w 0x5b43a3887d0e6d 0x10ec18f43e9889a 0xf4c1e8833909b7 0x136e22084da8e6b)) (q (w 0x284006802b079e 0xff41d683f30e6a 0x216602485a705de 0xfa6222861b07d2) (w 0x21be1ea82bd0611 0x215a438c1391109 0x1d3a42bc16d07d2 0x231c42b887f910a))) (q (q (w 0x1b430d83e90c2e 0x9121f4c7091106 0x111442c876d01b2 0x1b40b6821110e2) (w 0x1f4c30187431166 0xfa6384888307d2 0x215e0bb88611141 0x123242cc049102e)) (q (w 0x21641f44871889a 0x162c122406d80da 0x130242cc3e507d3 0x36442c488385ae) (w 0x225605780fa90b3 0xbe2450c3fd0b71 0x113424348b78092 0x230e14c86009183))))))) (q (q (q (q (q (q (w 0x1cca462c40b0b71 0x1cdc30d86030ba2 0x169c2dc840502da 0x215a2e8c06d09b2) (w 0x174403680490f6e 0x174626c85a70b6a 0x169c39bc4050b71 0x22a42bc06d09b2)) (q (w 0xcdc1ca406180c2 0x242045c0910112 0x5b443e48c980ce 0xfac3a245d18ba2) (w 0x23142da861b0e8e 0x136416e85a70ba2 0x1db2036c85700da 0x16d430187d30c5a))) (q (q (w 0x13642d3885700da 0x1366026830c80db 0x97e12f825d0b45 0x174618b87d70d89) (w 0x1734461462d88b2 0x215e10588c88faf 0x16ea461c1331115 0xe8414e48c9881a)) (q (w 0x23361d083e49197 0xf5a467c40d0b71 0xd5c24b48d1857a 0x235609982a891a7) (w 0x235e2be83350aed 0xf9446cc587099d 0xad4295829091b7 0x23762e282750bbe)))) (q (q (q (w 0x177c2cd81af0465 0x1d404841af8366 0x238629985ee91bf 0x138a471c4070b6d) (w 0x23962d38501094e 0xfba473c555033d 0x1fb41e048e988c2 0x11ac2fd48eb858a)) (q (w 0x23be44483c091db 0x134a478c35f0ab9 0x160426748f38b0e 0xe8431a83c091eb) (w 0x23e6232849c91ef 0x23ee1c384610939 0x23f629882dd09cd 0x23fe085801f020d))) (q (q (w 0x1f1a480c5050b75 0x240e15a82bb0402 0xf92482c59b0469 0xb8c1f3490791e6) (w 0x7c010823a9213 0x242e28f85de803f 0x24363ae85330eb5 0xf92487c2e30ed1)) (q (w 0x74c415491185c6 0x244e02084e29057 0x8d411d821b1055 0x31c1e9482b8576) (w 0x245e2cf8232922b 0xc3a48cc5ab09c5 0x167c11b491b8702 0x24561d68914923b))))) (q (q (q (q (w 0x121a0c34100dd 0x14cc2b4463d8c7a 0x2486171874c923f 0x134a491c3810ad9) (w 0x222492c2e30946 0xae2021c03f0086 0x332493c14b0f8e 0x1bca494c00b000e)) (q (w 0x10f41e8492b8702 0x9dc137819e925b 0x24c625384dc925f 0x17fc2fd854f1125) (w 0x16ac2a387d70fc2 0x9cc10182ba9267 0x24de2cb84c2926b 0xa642fd49398bba))) (q (q (w 0xad249dc893033e 0x17fa415c2751056 0x22422fec5fd0b1e 0x97405145ff8b52) (w 0x9762d488a08147 0x2492448c3ff1229 0x9e40d748a189de 0x240e0a38902835f)) (q (w 0x121a7c453069d 0x18c400246398c72 0x1631b80048c63 0x66231bc67f0331) (w 0x1a140cc467f8d02 0x1a0635483168333 0xc5a342c6ab062d 0x1ac418b46a98d5e)))) (q (q (q (w 0xc5e35983168d57 0xeaa357c6b70755 0x1b4425243ab8d72 0x1ace36a84a48d63) (w 0x170a252c6d30949 0x1bbc2e146b78de2 0x195e37586568b87 0x18da339c6eb0ce5)) (q (w 0x1bac34046378dd6 0x193e376864e8d03 0x18c2335c6ed0cd5 0x1bb433f46318dda) (w 0x1a1637686848cff 0x1942322c6e90c89 0x1ba433646518dd2 0x19de37486768cdb))) (q (q (w 0x1a8234fc6e90d3d 0x1ba435846a18dd2 0x1ae637186e08d63 0x12351c6e30d45) (w 0x1b8c0cc40058dc6 0x1aa637186a88333 0x1a92323c6cd0c8d 0x1b3435a46a58d9a)) (q (w 0x1b0636686c08d6b 0x18e2365c6cd0d95 0x1b3435546398d9a 0x19c634e86708d57) (w 0x19f2330c69d0cc1 0x1a74324467d8d3a 0x195634e86548c93 0x1e92349c69d0d25)))))) (q (q (q (q (q (w 0x182446e469d8636 0x854109885e8d9b 0x17240ff827a8da3 0x147c2f285dd0afe) (w 0x6dc2f046d38a1a 0x1664370c52f0dab 0x1eb41e883d70676 0x84411546e3887a)) (q (w 0x1bae171873c8dd3 0x1bb628385470aed 0xf9c1d482e50c65 0xb143bf46ef87c6) (w 0x1e960b182368de3 0x1e0246ec4fb0efd 0x177248ac4ed09ee 0xe1c24a46e18dc2))) (q (q (w 0xf3c19d86e0924b 0x24f621e87b10b8a 0x248a49fc4fb0e75 0xaf41ea492389fa) (w 0x250e29885f09283 0x21724a2c0290465 0xc3a4a3c3a50746 0x554259494986fa)) (q (w 0xef405385870476 0x6d4297494b8786 0x177c2f08233067e 0x8aa4a6c58f0b2a) (w 0x6cc413494f907e 0x16da413c5e50bc2 0x17ea4a8c5a907fa 0x7d40cf49538b8a)))) (q (q (q (w 0x34431941f58402 0x20e622488388403 0xdc61b88379062d 0x159a1bcc59b0bc5) (w 0x201c2b649558a2e 0x11142fb4807891e 0x3ac05249578a62 0x1b6428e40a5876a)) (q (w 0x86412149598d56 0xef24aec0d112b7 0x1124244495f885e 0x11dc4a94961885e) (w 0x16b44a949638b5a 0x259e236831e92cb 0x17824b4c58b0485 0x66434b496b8b92))) (q (q (w 0x2592135c26b0d2f 0x25b63048477052e 0x1ba329c0050ca5 0x11142f9496f867a) (w 0x25ce19f85e092e3 0x25d62518533099d 0xfca4bbc5850481 0x10b41df4979819e)) (q (w 0x25f628a856692f7 0x159a100c0d50401 0x66434d497f8a66 0x16320ccc24b051a) (w 0x16b4300428d842e 0x3ac076800c8d37 0x7040e185f09303 0x7040e185f49307))))) (q (q (q (q (w 0x261e30487f4930b 0x1a0634086d70a35 0x7040df89771305 0x2626302885a92ef) (w 0x91a4c5c1d710c1 0x2ea4c6c1c1037e 0x11dc3a940bb8ca6 0x263e01c84d28ca7)) (q (w 0x251a4c8c4a3095d 0x264e1df83c30596 0x26561a58351099d 0x15f24c7c037131d) (w 0x128c25649978a8e 0x266e19686809333 0x2676194832d0969 0x18cc35f80ab0869))) (q (q (w 0x17824cfc6ad0d52 0x9d44d0c2390b36 0xa042e085f29347 0x1814304874e934b) (w 0x1d4c30f8788934f 0xcb425649a7934e 0x26ae1d683d49353 0x17724d6c2630551)) (q (w 0xd242f749af8a2a 0x2ea4d8c44f091a 0x197c08749b3812e 0x197e1bf830e821f) (w 0x12d24dac44507e1 0xc9c31f49b782aa 0xb744da43278646 0x26e62e085f0936b)))) (q (q (q (w 0x1fd24ddc54d10b5 0x1f624dec2790a4a 0x18144de49bf8c0a 0x270e1d683f89383) (w 0xef24e2c9a51025 0x215412149c78746 0x8340a382b690ab 0x24c090808c841b)) (q (w 0xf4c19c82da8243 0x2406089c987a2 0x216c0ed893a8013 0x177a4e5c9bd12ca) (w 0x27360cf88610a4a 0x1aaa4e7c2bd0615 0x1ab24e8c44f0892 0x11624e9c44f0892))) (q (q (w 0xe8c4af44598836 0x275623b876092bf 0x275e1d683fd07a1 0x67a4ecc6030fe9) (w 0x1232101c20303ee 0x26f414849db86fe 0x27762cd8236937b 0x277e06782dd07f1)) (q (w 0x123242ac28510a9 0x251411a49e1888a 0x278e0ed855a928b 0x27624f2c96510b6) (w 0xed400649e792e6 0x148c22087b093d3 0x153c14d85f893d7 0x169430585b293db)))))))) (q (q (q (q (q (q (q (w 0x1a9e35382ec93df 0x123232fc0570cbd 0x27c61b683070696 0x12324f9c33b05b5) (w 0xb841834995932a 0xc2616e830893eb 0x9024fbc04d0315 0x9124fcc28302de)) (q (w 0x18e410089fb82e2 0x133a4fec6870d06 0x26541a4c349068a 0x27fe16e8306932b) (w 0x23a500c6dd0a85 0xfba501c091003a 0x6ac0ad4a0588da 0x16a420285b6940f))) (q (q (w 0x282e09b89da9413 0x16da506c0dd02e5 0x18344204a0f8c32 0x284e310882a9423) (w 0xf5a50ac61d0bb9 0x147c2ee4a17887a 0x286e162830a9433 0x2102489c03f1225)) (q (w 0x1454256460f8c1e 0x2876304862e9083 0x16da50fc61b0b6d 0xd7417d4a218c2e) (w 0xed41fa8a2387e6 0xb8426743b58b52 0xa4415a4a258a6a 0x41c01e810c944f)))) (q (q (q (w 0x28a629585e2821b 0xd3429d85c11025 0x28ae1f085f50be6 0x1f5a479c8f30f19) (w 0x5a425f47d78a62 0x1b426f4a2d8a42 0x129c25f406d89ba 0x28c617183ea945f)) (q (w 0x1e32519c50b0b69 0xeb41fa4a358742 0x28e630b8a32946f 0x169c28084a700d9) (w 0x28f630d89509477 0x1a0251fc5390bdd 0x35c31e4a418356 0xc5c37780d781a6))) (q (q (w 0xd3c1aa4a438d5a 0x28e21a7c53905be 0x110a1aac51f0f86 0xb8c18647c38632) (w 0x291e16284b2948b 0x7d60a381f50561 0x1792524c0571235 0xb141e04a4b887a)) (q (w 0x128c27584ae949b 0x294625385a2949f 0x294e1e7802b07a1 0x163252ac13901e9) (w 0x186c3f84a578422 0x296e2a785fc94b3 0x29762fe81dd025d 0x126a3e7c4090f9d))))) (q (q (q (q (w 0x8ea52fc61d0726 0x151c2fb4a6182ca 0x93c1464a638b56 0xeb41ff87b4851b) (w 0x234e23088d28f6b 0xfd2532c4670bf9 0x50c0834a678b5e 0x153423c85fc94d3)) (q (w 0x171413b85de94d7 0x19b40ae4a6d8a56 0x29c62e289ec94df 0x23b2539c285054d) (w 0x18642d285c50536 0x29de02b80fa94eb 0xfd253cc1430569 0xfca1fac3f306ba))) (q (q (w 0xfca53dc5a907fa 0x19c081497192e2 0x169c2d94a7d8282 0x2a0614282a894ff) (w 0xf4a541c4071259 0x1e62542c3d10672 0x189c2dd4a8785de 0x140453f4627881a)) (q (w 0xfbc02383f28a03 0x29fe19d852e808f 0x2a2607682f107e1 0x16a41d683fd008d) (w 0x2a3607683f89517 0x16ca547c51f097d 0x1eb450b8593096e 0x147c29182da9523)))) (q (q (q (w 0x1f1602f87c49527 0x278e2fb89e30bf5 0x29c1154a958b4a 0x2a6602f818e952f) (w 0xac2178c2f107f1 0x16640234a9b8f8e 0x54424c4a9d8b1e 0x3940814a9f8c42)) (q (w 0x74e0e9857a9543 0x20ea551c4a70981 0x18843f84aa588b6 0x11742e5842a954f) (w 0xd641ad85fc9553 0xf3c2cc85dc9557 0x127a556c331066a 0xa141214aaf828a))) (q (q (w 0x364559c2111563 0x7a41c0856a956b 0x2ae61d98046956f 0x16ea55dc5090b71) (w 0x144445e4abd8a22 0x29c63028a70957f 0x13124e5c6051395 0x15442bb4ac182aa)) (q (w 0x2b1617d83ee9587 0x207606383ff1039 0x15b2563c3b307e5 0x202a564c5e30a2a) (w 0x18142ee4acb8c3a 0x16da566c5c50a3e 0x102c2db4acf8c06 0x12b421689ae95a3)))))) (q (q (q (q (q (w 0x141628288bc935f 0x1ec2569c43d079d 0x8da56ac43d0c0e 0x5140834ad7818e) (w 0x8c015810895b3 0x2b7621685e295b7 0x2b7e0b280bd046d 0x26ea570c1330215)) (q (w 0x44c13049bb88ce 0x146e0d5851a84c3 0x27a2571c7ab0489 0x16bc1f883f305ea) (w 0xbd403987f893d3 0x59410d82328ff3 0x20060f7880095cb 0x2b9e0bb81f3031d))) (q (q (w 0xc5a574c5ab09b9 0x204a575c32d0836 0x2892576c2890516 0x2d431e4a2589e6) (w 0xecc5524aef815a 0x96c08c4aa58872 0x96e30388ec8233 0x2bc627a84fd0f01)) (q (w 0x1eae06c87ab0485 0x17740db8255033d 0x740c34af38bc2 0x1b44115401d804a) (w 0x16b41d98a04804b 0x46608c812a8da3 0x121a095c40f020d 0x1ba217ec3e105fa)))) (q (q (q (w 0x29bc3414a058776 0x7741b3855a94df 0x91401d83e495eb 0x1aac2e14af781ba) (w 0x2bee226878e95f3 0x1e92508c40d1421 0x11141f147a58192 0x2b7656e83bc95fb)) (q (w 0x8da3f7c7ef07c5 0x14bc2ef4aff8b42 0x5a403e4b01887e 0x258e13e89629607) (w 0x2c162a385ab0c5d 0x10b428a82630bc5 0x4ec247856d055a 0x1fe21c1c1e90706))) (q (q (w 0x182c2da47f980ba 0xcec16c460b8a22 0x2c2622288e0960f 0x18362d2860d0b69) (w 0x2b5e462859515ad 0x27a2585c5ab0bf5 0x2c360a280e711fe 0x2b9254dc1431535)) (q (w 0x11ec2a14b0f84da 0x137c1af82f888f7 0x2c4e02f81029623 0x237a58ac54f125d) (w 0xd6424f48df83e2 0x2c660a88a9f162f 0x10d258dc5bf0b19 0x160c4344b1d864a))))) (q (q (q (q (w 0x123258fc9b1068a 0x4e41564b2186d6 0x2c9601682d89647 0x2c9e291838d0afd) (w 0x2ca61d683fb1259 0x29ea595c04d061d 0x18245364a7b875a 0x2c163028b0494db)) (q (w 0x1b2567c5a5159d 0xccc556406d8b4e 0xd5630b8354955b 0x2b9a3fcc0ed0ff1) (w 0x10ec34e4ae78a0e 0x25d627589748d3b 0xed24c8c4ed1321 0x17144f343b58016))) (q (q (w 0x2cb630c85ba93cf 0x208a3eac9a70fa9 0x181c49e48238c12 0x27962d689e4927b) (w 0xd3a4dec6131379 0xc641cd434f88a6 0x1644272439b873a 0x87456f439d89c2)) (q (w 0x261d8800889c3 0x2cb2272c60313cd 0xc9419349e7880e 0x2b7e226878c864f) (w 0x272a1a7c36f069d 0x10c418b49cb8b5a 0x5641164b2d885e 0x2cc61d0886a965f)))) (q (q (q (w 0x15fa599c60710b5 0x24ea102c525040a 0x16944e08b3594e2 0x2cde222844d0ea6) (w 0x179259cc0d90f1d 0x24243a64b3b8676 0x2cdc06c85b50b4e 0x279c2ff87490e8e)) (q (w 0x17fe38686170a22 0x1d1c4f3c2e31195 0x16d42d385a90e9a 0x17fc3a286170a22) (w 0xce459245ff8e1a 0xd5425e84bf166f 0x28c43a24b3d8a3e 0x102c3a687530e92))) (q (q (w 0x1d1c2d385a5081a 0x17fc50485b50b76 0xf922ffc6170a22 0x34e17183a901a6) (w 0x902209c4130931 0x134259fc24b049a 0x21ce0e181c110e6 0xb601684b905b5)) (q (w 0x128c25cc2e3099d 0xc1c1cf89409683 0x36407b4b4387c2 0x17143048b0a968b) (w 0x149413c85e49617 0x1a143628456968f 0x2d2e28b84ac9693 0xfe25a6c5870582))))))) (q (q (q (q (q (q (w 0x9125a7c5ad0766 0x15125a8c0db0432 0x193405b4b538392 0xd1c1864b5584b2) (w 0x41a5abc2df0fba 0x24225acc0e3017a 0x1dea5adc779089a 0x1c125aec4fd09f6)) (q (w 0x123c5afc37d06fe 0x2d8e2aa860096c3 0x8ec0af81ef1535 0x86c0cf80c704ea) (w 0x9d411d815f046a 0x239c2734b65818e 0x146c25648e78b56 0x126228dc5870966))) (q (q (w 0x180c42d4b17962e 0x36c06e8b5496cf 0x7242b54b5581b2 0x160c51f4b69837e) (w 0x2dae1fd8ad2947f 0x159c2b581a712b1 0x1abe21086ae92b3 0x90c120803701bd)) (q (w 0x16fc22885ee96db 0x2dc63d485f096df 0x204a5b9c2cd0781 0xc1a5bac45108a6) (w 0x84c3ca4b7789f6 0xe3c1c4831e8f2b 0x123419284888713 0x16a430b85b2871f)))) (q (q (q (w 0x28862d48a2096f3 0x2dee284850f0ef1 0x1c0e38b80670e05 0x2df631c867b02e5) (w 0x19ba5bfc6a90d7d 0x16945b34b818c72 0x2e0e2008a0e96cf 0x2be25c2c37d0ad5)) (q (w 0x264e2c68993083e 0x291a57cc44d0be9 0x169c3c24a478946 0xb7c1834b878b4a) (w 0x26f41a94b8986da 0xc7a4dec2750c12 0x28744a98553084e 0x1f6c19f86090b56))) (q (q (w 0xada5c5c275130e 0x1c642ad81d51186 0x9d418f84390e26 0x67a461c33f085a) (w 0x6cc2978b8d961e 0x182446185590566 0x1f6c13a8987067e 0xc7a461cb8b137a)) (q (w 0x17f42138b8b88f2 0x1f6c19f86091186 0x230e14b8275130e 0x287259dc3391675) (w 0x840c44b15962a 0x24ac38c4021831e 0x2e3e05987229257 0x1e6a5c8c8a30739))))) (q (q (q (q (w 0x2e4e114822b002e 0x13ec1e082270969 0xb7c1f04b95858a 0x2bbc3594b9788a6) (w 0x9ea5ccc2e305ca 0x8a25cdc19b033a 0xbd42714b9d82ae 0x111c3564b9f82f2)) (q (w 0x70c2a04ba18896 0x2e9615f885c9747 0x90a5d3c0c907a9 0xbe25d4c21101b2) (w 0x13fc26f4bab8082 0x2a3617a8a8c975b 0x3da5d7c1c902e5 0xb8c1834bb18166))) (q (q (w 0x2ed616e839c9767 0xb625dbc0d915c5 0x162c14e4bb98056 0x29c3744bbb848a) (w 0x2efe06d83e2977b 0x21525e0c5ab1439 0x9025e1c44d01b2 0x16ac59941318262)) (q (w 0x3644b4829c978b 0x2dae1d68b6a978f 0x2f2621e83ad14a5 0x2f2e33a81a90cfd) (w 0x14cc3d085810971 0x2f3e05a8b2e979b 0x56a5e8c2e3178d 0x39c0814bd3802e)))) (q (q (q (w 0x20be2d2882e97ab 0x1a225ebc1390555 0x1e325ecc26504ce 0xb8c4794bdb8f22) (w 0xbac06e890691e7 0x2f762ca8232920f 0x8a25efc04905f5 0x14dc4094be182aa)) (q (w 0x14cc06c88da97c7 0x14cc46d4be585c6 0x29325f3c4f305c6 0xb143f94be98166) (w 0x1cde2d4873697d7 0x8ba5f6c2850be9 0xb8c4ba4bef82aa 0x23061be88c097e3))) (q (q (w 0xb6a5f9c0b3129d 0x25d23d2c5a10f4a 0x145c4094bf585ba 0x11417d4bf78a32) (w 0x2fee13e8ba897f3 0x27f25fec0550401 0x98c1154bff8152 0x300e06880f49803)) (q (w 0x12b21d5c63d0755 0x26ca503c4b3140e 0xb144a749b38032 0xfec24b4c058166) (w 0xca42474c0788ca 0x123a604c375061e 0x302e1ba82c11352 0x15402786310d19)))))) (q (q (q (q (q (w 0xa044dc4c0d83da 0x304613185e4981f 0x159a609c1e7054d 0x305e2b58c15834e) (w 0x123a60cc2c1060d 0xcc5dd4c1b8862 0x4425ddc0d9006a 0x19fc33a411184a2)) (q (w 0x3076192856c84a3 0x307e1a3834b060d 0x1a1a128c25102e5 0x1e82140c2870502) (w 0x17043d0428791ea 0x30860b6824691eb 0x1342611c1a30451 0x3743194c258b02))) (q (q (w 0x30a6207810a984f 0x1342483c171120d 0x196a268c1c5039a 0x273a002cb6d000a) (w 0x6b42b649cf809a 0x30b6162894a9857 0x12ca3f6c2c50fd9 0x21ac44e8587044e)) (q (w 0x30c605a8632985f 0x30ce1a883470ad5 0xf9261ac60712a5 0xbae06b863d05d6) (w 0x163261bc41b138d 0x1afc2194c39883e 0xc5421946bf8d52 0xc5c16583bc862b)))) (q (q (q (w 0x30ee13a87208867 0x112c07a80d71659 0x30f61d083bf0902 0x17c2585c2971615) (w 0x170c2c64c3f850a 0xf9417f80f68b87 0x120400a80fa85ff 0xe841e083bf187a)) (q (w 0xe8417f83c0987b 0x31060f4856c85ff 0x8ba34bc69704d1 0x2172621c26702ae) (w 0xaea622c2c705be 0x1632623c2750c42 0x230c38e4c49849e 0x14544db48c38e16))) (q (q (w 0x159a4d0c5e51342 0xc5a4dbc345069a 0x17d42f9834d0b7e 0x31362a584e69897) (w 0xafc6228b991635 0x313e05683a1058a 0x17ca628c52b0985 0x2ba2629c5c10496)) (q (w 0x315627f8547094e 0xb7c17186ab0949 0x315c35585c298af 0xcb428e4c5985be) (w 0xc56188831498b7 0x107e20f824f0d6d 0x130a35bc92f0f99 0x72c0384c5d8bb6))))) (q (q (q (q (w 0x3164624822a80e3 0xe8462b8c45042a 0x10c45968aef0782 0x72e16f83a1085e) (w 0x312630386050ee5 0x202c1318bef1271 0xb9462249398a3e 0x187c3a44bef857e)) (q (w 0xcb460e4c458c3a 0x3076619841b0d7e 0x1d2262bc6210eed 0x1d4a62fc6090c0e) (w 0xde262bcc5f18ae 0x36c04f4c5f8a56 0x318606d83e4813f 0x16ac25385471759))) (q (q (w 0x318e2cb84bc975b 0x31962d585551665 0x13fc25e4c6790c2 0x256e06d895a98d3) (w 0x1f6c3fd8c670e99 0x31ae008830e98cf 0x1ddc3a981511055 0x31b63a18c570e3a)) (q (w 0x1512634c4a718d1 0x31be2b3856d0386 0x1ccc3a18b0b0e79 0x50c0a587129617) (w 0x31ce141868698e3 0x1c7438c89330e2d 0x1c840a386f49267 0xad4136880098eb)))) (q (q (q (w 0x185614b86150572 0x1c3438e871318e2 0x31e61088af698ef 0x9cc1484c7b95de) (w 0x289a139c2b90576 0x9ce13981fb04ea 0x1c22513c14b0e4d 0x7ec1484c7d810e)) (q (w 0x131263fc2b50576 0x148628681610a42 0x12940b7853709a9 0xc4c22b45379732) (w 0x2fbc1f243118622 0x2ac1d080d9077a 0x2bbc2194b999186 0x1ecc1d08b9918f2))) (q (q (w 0x21a219c44b088e 0x29c3048a271056 0x2cc384482b9186 0x10cc3d9882b1733) (w 0x298439444338e62 0x1c2404382751057 0x10ce21987b3014e 0x8d4411821b1001)) (q (w 0x2002411c2750476 0x206463f8c8184de 0xae240cc6090286 0x9bc1488c839002) (w 0x32163048c7f04ee 0x20642194c879062 0x2a6c0b081908867 0x2c3c2e48b009913))))))))) (q (q (q (q (q (q (q (q (w 0x7bc0d78801104e 0x209e13a8c47100a 0x10ce39084330e61 0x296a580c9ed1275) (w 0x311e4308a5b8536 0x27045808595046a 0x2cd42974b018b8a 0x17842ca815f067e)) (q (w 0x298411a823b0fea 0x4640974b358b8a 0x31ea03dc0e500f6 0xd41f241198742) (w 0x2ac06b80f90c7a 0x2d5a63dc3a10272 0x2a8a645c103009a 0x68c1534aa38a06))) (q (q (w 0x5ca646c2291726 0x91414184cb8996 0x150a647c3df0486 0xab426a813d1246) (w 0x32340d181ab047e 0x248e10882291726 0x324613282670d0d 0x324e38980b30e71)) (q (w 0x2bcc64ac43f063d 0x2ccc4a985550aa6 0x325e30385c50b56 0x131264cc1350de9) (w 0x1caa64dc50d0a3e 0x1ca40b282e31546 0xef415e83a1053a 0x327659887090742)))) (q (q (q (w 0xf94647827f0b85 0x2d54001809b12b6 0x181458040b7816e 0x37417283e48b87) (w 0x9fc15f8c58993f 0x2d541f2809b12b6 0x1ecc1de80190446 0x2d541f28bef0742)) (q (w 0xe841de80190446 0x10cc2238b310f66 0x2fbe25184b28137 0x21842ca829b12a5) (w 0x5945308c59846e 0x17f457a812e9943 0x24ec0cf85ab0532 0x297614d8a5c9947))) (q (q (w 0x328448e85d70985 0x1de2650c16514c2 0x33c2d58ca59222 0x51414d8a5d11da) (w 0x1dbc3038b3510c2 0x1362653c5c51942 0x33c24d810306d6 0x1e1448882e3028a)) (q (w 0x317426185030bae 0x594530891d0982 0xe8465387770efe 0xef415e80a7088a) (w 0xe8404d8b31077e 0x31f41df409b993a 0x2d8a26cc3a10136 0x2da598c5ab0536))))) (q (q (q (q (w 0xc5c32886770232 0x112c1d08ba10d56 0xef400c82bf088e 0x3bc1d08433077e) (w 0x21ac394465189b2 0x7a402c4b638742 0x17f25abcc3316ae 0x7942a24c5d8a62)) (q (w 0x328a64ec56d0ace 0x26c38f4ca394ba 0x329e0a287268137 0x248c13282670d05) (w 0x323c252853707ca 0x2d5c5a484230b1a 0x1b3c18886330dce 0x198c32082110232))) (q (q (w 0x31e431c867b04b2 0x2f82188c0ad0742 0x1cb44858c9b04c6 0x26c10883111892) (w 0x17143288b630952 0xefc1de8019057a 0x136407783a10866 0x50437a409b8e62)) (q (w 0x53c45c86f48623 0x2eec4cf414f8266 0x1c3406c80b101f2 0x12960588c7a8867) (w 0x1c2226cc0111291 0x10b43ed8433094a 0x2cb421884810836 0x1c82219c09b0896)))) (q (q (q (w 0x170c39644a58fb6 0x12942e283110706 0x394007800c8a6f 0x14dc09580b701c2) (w 0x29c21980ef094a 0x16c41d083d9076e 0x1aac23e842d088a 0x195433e84310836)) (q (w 0x10ce225809b165a 0x264a2e1cc3d0e11 0xaa457b8c8f04fe 0x8ec11b8263041e) (w 0xb3c1f2800d02c6 0x1ca406780e101ca 0x10c429b8ca10256 0xf0415e84a50cfa))) (q (q (w 0x16c4222847d0742 0x112c59683b707b2 0x170c04d842d0902 0x181462389be8a6f) (w 0x6e402181868ca3 0x67c0f085e302be 0xa6c14c82ab10c2 0x1bd4039812f04fa)) (q (w 0x194439683830622 0x30c00680e500be 0x17142528537017a 0x10b422284330b86) (w 0x18ca021c09b0902 0xf0405880ab193e 0x1afc22b83290d8e 0xe8438488cb0696)))))) (q (q (q (q (q (w 0x10ce021809b0836 0x12941e08c6b016d 0x1b24365864f07ee 0x115c19283290d8a) (w 0x106c21683a11692 0x10cc02180ef0136 0x1c9c30a8720816f 0x15cc26243f7994e)) (q (w 0x1844286849b0322 0x190c0b28b570e5a 0xb1c16286310e52 0x1fcc00682bd00be) (w 0x322c05380bd0186 0x33c06e80db0e4e 0x10b422283f7119a 0x2dc1a58ca701de))) (q (q (w 0x10e21980430136 0x222405bc1651545 0x10c38f43f7857a 0x10ce64387328087) (w 0x7fe0f981ff033d 0x18cc4ad8111013d 0x46411683c10036 0x19841d08c790422)) (q (w 0x10c45d08b2d013f 0x10c04d841b0896 0xbfe06c82fe8223 0x1c8229bc09f0d59) (w 0x2bbc1e045c39032 0x2d2422b83290d9e 0x27c35e44578836 0x106c22b83150d86)))) (q (q (q (w 0x26c08883a118f2 0x132c2c640438086 0x10e02187308137 0x72a04fc8c30e19) (w 0x1c22088c7f3058a 0x2cb20e5c0431672 0x446088811905be 0xbf61d082fd0779)) (q (w 0x2e2a22bc8190395 0x153c2bd44cb88e2 0xccc138886103fe 0x171429185dd0bbe) (w 0x195602182fc8c9f 0xe8463c811107c1 0x10c21684a50e66 0x12a22bc4570caa))) (q (q (w 0x1942252c17500f2 0x193e302864f0996 0xc4437a80671851 0x1c7c327872d0706) (w 0x16c41ec83b70b8a 0x10b43c780cf08fa 0x10c0e5845705fa 0x195609d889a88af)) (q (w 0xe417e811108ad 0x10c1d0878f07c2 0x2ce463b870a8223 0x4aa17ec1110086) (w 0xedc3d980a70c2a 0x115e0a185b107b2 0xef41f083f71241 0x1e3c06784570742))))) (q (q (q (q (w 0x115e21687da87ef 0xe841f082e318cd 0x178230ac46b085a 0x18543a4466190c2) (w 0x44417e83f708ae 0x44417e84330086 0xab40f486f285fb 0x328c13181330292)) (q (w 0x181c23587df0ff6 0xb8c49943f78e32 0x181c23587191382 0x325c17187168867) (w 0x10cc2b083f70872 0xf84067870b08d6 0x1c4c17e878f0742 0xbf608880431672))) (q (q (w 0x19438084e10019 0x328a1fbc05f00ce 0x11ac0a28b3504f2 0x181c2358b010c0e) (w 0x33c1df80a70867 0xbf41d087270f1e 0xf8222bc0430222 0x130c25386158dd6)) (q (w 0xaf431a81610a56 0x16ac49d83a1077a 0x11ac0a28a5d0dd6 0x181c3c780cf07c2) (w 0xbf41d084570e72 0x129222bc0430222 0x3443084a580be 0x10cc05e80c3019e)))) (q (q (q (w 0x33c1f082dd0ff6 0xbf41d087270f1e 0x115c21680430222 0x99c5ce42fd8e3e) (w 0x115e08887268867 0x21d22e1c5c30395 0x18d62a28b530506 0x5cc343827f10e9)) (q (w 0x4f40df82aa8cc7 0x68455b88750cc6 0x23b449d872d04fa 0x1cac31a85ab14c6) (w 0x11ac17182df14ba 0x19d465385c50c0e 0x18c431c86e70cca 0x3bc05680b515de))) (q (q (w 0xe841f08039019e 0x72c2e180430f1e 0x10e08882fd08ae 0x10b450282630ff5) (w 0x115c1d083c1077e 0x10e39882fd0086 0x44614181e50555 0x256c09ec1c502e5)) (q (w 0xd1418b41cb96a2 0x12344b0838f01ae 0xbf622680f10162 0x1bcc099889b0e31) (w 0x12c02e82b10c3e 0x1f1c159807902ea 0x58c400819f001a 0x8ec10d821d02be))))))) (q (q (q (q (q (q (w 0x1c2c3868275046a 0x1e3c06780a705fa 0x10c43482dd089a 0x290c384404b8742) (w 0xca42268b97058e 0x12c1df842f0782 0x1c9a025c0430742 0x1c840538a271426)) (q (w 0x4cc3cf8c7080f3 0x115e310882685fb 0x1e417e82ff0e26 0xbfc38642fd8096) (w 0x12e025807905fa 0x1c2c17f80870e15 0xa2c04d404b8096 0x1e612182450bd6))) (q (q (w 0x21e13a89050fe1 0x58c22b87bb0255 0x16c41ec83b70476 0x1f9a04dc2750286) (w 0x3402f80e5081e 0x11342d883d9076e 0x26c06180bd0086 0x26c0a184568137)) (q (w 0x17c550409b8096 0x26e04d87208257 0xaec17ec1fb0f8d 0x200449345c394f2) (w 0x170c31ac27704de 0x20c439986638c42 0x10c226809b0e72 0x50c025409b8096)))) (q (q (q (w 0x8ec0c082b08ccb 0x57c06781030f8e 0x199413a878f0476 0x30a20c0c04b0136) (w 0xf641db878f019e 0x115c006805f0b62 0x5d402f81868d87 0x2f406186c28d8f)) (q (w 0x26c02586650302 0x3072025c71f0e42 0xb342a083bd03ce 0x1a14318867f0dce) (w 0xec0b986750cfa 0x91c26681c9042e 0xe841f28b710486 0xf04008830a8137))) (q (q (w 0xb1c5d24181858e 0xf041bb8c6a8ccb 0x18c437382cd0a82 0x5cc33a867d0d0a) (w 0x16fc1a684cd0392 0x1fdc06d85f50262 0xe841f08039050a 0x18f201cc0430f1e)) (q (w 0xab2166c0ab0162 0x113404d46c38346 0xa144ad845308a2 0xc94183409b8086) (w 0x209e29d85f08fcf 0xb941f280310615 0x6045aa83c09137 0xa144ad83a10cca))))) (q (q (q (q (w 0xf7c06e804b0086 0x12c22884530136 0x1acc58d409b8086 0x12c04d80389197) (w 0x26e0a286628097 0x318a331c53b0ad1 0x233650c850d0a3e 0x572476c1ab0ad9)) (q (w 0x2e545ce49058352 0x19fc575858d0d66 0x19f40e285eb0512 0x1e412282430cea) (w 0x8441d083df05c6 0x1f9c18b407988a6 0x60406d863d0cca 0xe8463c807907ca))) (q (q (w 0x10c22984510096 0x14640ab84b480f3 0x16342a086830d66 0x16fc5b7828b0512) (w 0x1b9c10886bf1896 0x21d45d785f48303 0x20c0d28c228bd7 0xa2c14480710d06)) (q (w 0xcbc18780590bd6 0x19d409f8181064a 0x18c432586670c82 0x2d408c863304b2) (w 0x2e5c01c82110782 0x31e43ee804305c6 0x12c3c780db0742 0x199431e88ca8073)))) (q (q (q (w 0xb8c01c82c7058a 0x31e41088043172e 0x1e3c06d87dd0742 0x10bc29b40398096) (w 0x2e5c01c8b2d0862 0x12c59c80430742 0x114c332403980f2 0x31e41de804308a2)) (q (w 0xe8401c83bf015a 0x313c3ee40718096 0xe41de83bf00e2 0x10c1d08c790422) (w 0x2c4427140398096 0x23c426f40438a12 0x1c609d848c8097 0x252203cca7d0dee))) (q (q (w 0x1ce2041c0110032 0x180c3ec413f95f6 0xc9630c84108303 0x18e2197cbab031d) (w 0x14244404537801e 0x192e0b0807c8c83 0x2faa333c54b09bd 0x4ec45447d9814e)) (q (w 0x220601c872e8fbb 0x1b842ee83350935 0x22a62e2860708d6 0x15ea465c523063d) (w 0x176c0f988f18aa2 0x11c418f492190c2 0x1dd43e884569247 0x2bec3c547d18ea2)))))) (q (q (q (q (q (w 0x25343f44933937a 0x11343c587eb0b8a 0x12a4499878f088a 0x1f463e8875104ea) (w 0x12fa3f4c61d1431 0x67a499c51f0a1a 0x2184572891700fa 0x1f60c6819103a2)) (q (w 0x16ea4c9cc590475 0x324e0c5110c46 0x10345074a0580be 0x1dc45f887729427) (w 0xe843c6872a944f 0x1772513ca27089a 0x1cc4521c6031082 0x1cac251886b085a))) (q (q (w 0x289e51383a1058a 0x284c2cd85110a12 0x10a52ec2370b2a 0x289c0bb818d00be) (w 0x166c5098a5d117a 0x247411b88610b2a 0x2aba021c3d90476 0x289e37085dd066a)) (q (w 0x10e39487d90085 0x29760aa8a470e55 0x2766272852f13b1 0x29e64408a5d0085) (w 0x28aa550ca130e4d 0x30ec14284b50a32 0xb141d08431085e 0xe84396886b089a)))) (q (q (q (w 0xcbc271486b82aa 0x67c45181d50aae 0x8d42cf821b00da 0x57c550873110d6) (w 0x14242da8603157e 0x22040218a7907b2 0x22042d38a5c80db 0x1f64440804300da)) (q (w 0x1b6434876e8087 0x12fa021c0430e51 0xcbe11d891d0bae 0x281203ec16500f9) (w 0x21ae03e87d980ca 0x2204021850f09c2 0x28ae1be8bb28087 0x17c402a853b16f9))) (q (q (w 0x144430b85ba94bb 0x2a86320872a94f3 0x12444c94aa38c32 0x1c645f8871d1486) (w 0x16542cd8a0f157e 0x186416280a7046e 0x5541e08aa30946 0x2a8c16283a1148e)) (q (w 0xb8c14e88810086 0x124644083a11546 0x2bea521c5a71575 0x1c5c3c28a4781b2) (w 0x28ac38c4aa38ee2 0xb8c14e82c50e26 0x2b3c53c8a431546 0xf641db84910822))))) (q (q (q (q (w 0x124602188810742 0x36430c86411949 0x2d6c3bf4a2b8742 0x10443b78acf1486) (w 0x124438a80d91456 0x10c44083d9076e 0x12fc0158b068923 0x165411b8a2b8982)) (q (w 0xc942da4aa38b22 0x143c0b28aa30b72 0x22041ec83b70922 0x57c0cf40438086) (w 0x124611a823b0436 0x186c52c858f0b69 0x1cfc4ba873a94b3 0x16ec53c87430a1e))) (q (q (w 0x1bac39e840d1422 0x1c2a557c6190c82 0x19043758aaf053a 0x10c3a083a10c32) (w 0x10c09f829d8072 0x23dc0538078827f 0x11341be813f019e 0x1ccc021829d0e72)) (q (w 0x190455f861b0e7e 0x113451a873d0b4e 0xa7439c80390e82 0x21ea03cc0430e16) (w 0x182c320873f0dd6 0x1e43a185a50c06 0xa7439c80390e82 0x1cca03cc0430e76)))) (q (q (q (w 0x1904298861b17da 0x1d041f586eb1476 0x20bc3a1844d0072 0xe43a080790a1e) (w 0x1e6021829d0e72 0x104409f8acf0e85 0xe43a083d9076e 0x1e406c80ef053a)) (q (w 0x26bc1de40438086 0x4fe5b48b7c80f3 0x270214ec5590c01 0xe1c49048f7881a) (w 0x59455185b49243 0xdac4ff49af8a1e 0x1384286886a9383 0x28d62a98bc490d7))) (q (q (w 0x110a557c4a71265 0x245c5154abb884e 0x16943054ae594c2 0x177c29287c68c17) (w 0x163c13a8af78566 0x2c0655f85ff0412 0x9d441180ff18fd 0x67c4518666960f)) (q (w 0x3252588c5970b92 0x14ac3e34b1b8872 0x52c31a85df056a 0xf0411284b2966b) (w 0x79433142258b1a 0x2d5602780f68cc7 0x18025abc5310739 0x13025adc12f15ea)))))))) (q (q (q (q (q (q (q (w 0x2e245964b63810a 0xcc2694b8995de 0x21426244d38616 0x2e2e0e8817a810b) (w 0xf025cac50f0b71 0xe1c5d544ab8956 0x2e9615e8bf2973b 0x1c525d5c50f0b69)) (q (w 0x1c5247bc76f11ee 0xad25d7c76f0c4e 0x98c5e2c27d0266 0x3643cb82430f3e) (w 0x6a40cc4be18422 0x1e5c4528245038a 0x5c442f4bed9752 0x2d5e16e8b56983b))) (q (q (w 0xa1410880cf0485 0x276e09d89da9847 0x10a45cc13b1171 0x1f9c1de4c299566) (w 0xf7c5778665062e 0x114c1d08c2901ba 0x30a602180ad08a2 0xf041df82bf0d7d)) (q (w 0x114c1d08c29188f 0xa142f54c2988a2 0x2d42f5c6310cea 0x10c3c780db01ba) (w 0xef2624c3a10f1a 0x112c1d086651712 0xe8464f80ad088e 0x99c0ae4b898086)))) (q (q (q (w 0x19a4625c22b045a 0x19ac3214c4f84b2 0x9fc141885e8cd7 0x318e13f8c7298b3) (w 0x16ac2aa829b0c5d 0x9bc3e38c8298d7 0x31ce0a185c304ee 0x31de1e082c7189d)) (q (w 0x31ee3f485971265 0x129c281815516c5 0x14ac3fa4b639006 0x320e1c6831e98ff) (w 0x1fa436985c7070e 0xf641db84128da7 0x1dd40a5844501de 0x104e05983a112f6))) (q (q (w 0x92c643c1a90d2d 0x58429580849917 0x186439340858a1e 0x113445a41619102) (w 0x1e3c45ac88102c2 0x29f40388706991f 0x29f44ed870480e3 0xe8456f85ea94fb)) (q (w 0x22d464780dd01b6 0xf0402180b502c2 0xb1c2f54c958742 0xe8456f8c950bd7) (w 0x36c06e88b502c2 0x230264ac043191e 0x584577834f165a 0x185c3a780dd0086))))) (q (q (q (q (w 0x220430d8c8f192a 0x10bc1a786649183 0x23041d083c1077e 0x37406d8c950e9e) (w 0x220430b861b191e 0x33c03848c182c2 0x1c741be88b5191e 0x230445986030fa6)) (q (w 0x1c605381611102 0x1fcc16382c5189d 0x1c43c780dd01b6 0x10c10888c10fa6) (w 0x22d459c88b51102 0x16ec206877080e3 0xddc35f41618c82 0x23062268c28916b))) (q (q (w 0x3122614c6410e2d 0x5846144c499182 0x1e345f58b7b02c3 0x1c444083a11182) (w 0x2dee0218ab51892 0x1fcc06e80db0bd5 0x2dec2268adf15f6 0x17ae0218c490742)) (q (w 0x128c11285bd00f1 0x1c7203cc3a1058a 0x1dc2112c7771426 0x2bca509ca110c82) (w 0x254c64b8c650872 0x1c4c2358b7b8b8a 0x2e1c1128a130e2e 0x28445d5876e844b)))) (q (q (q (w 0x1e463e8a118b4a 0x21449d4a138446 0x1c4c38a8a7508d6 0x169403c8a131422) (w 0x2161d082250e62 0x89644080711541 0x2eac3c4887b0efd 0x2e243c6487b957e)) (q (w 0x1c411280850742 0x28462f580431102 0x143c1e088ab0459 0x164450880790efe) (w 0x21410882e310f6 0x10c44080710bd6 0x8aa042c2250742 0xe8450883bf1036))) (q (q (w 0x171402180710422 0x2fec4a94085810a 0x2ce422287310b4a 0x220402185eb010a) (w 0x31cc3a5408580e2 0x16946398752844b 0x1e411245eb9756 0x10c0388a310bd6)) (q (w 0x894639874c844b 0x1c72112c0710c82 0x1c5c208860f15be 0xf641db82250e1a) (w 0x11f403886410742 0x2eac2c78b34844b 0x1c5c02180790e2a 0x1c3438980710c82)))))) (q (q (q (q (q (w 0x1c46394225844a 0xad2112c2250e42 0x30f459c42fd85fa 0xbf415d45eb8166) (w 0x18d60a5863505fb 0x1e7c1318bc51751 0x2cc0388be09037 0x212c5d5487b8086)) (q (w 0x1e5c3a5842d04c6 0x2cc43d80790f66 0x1ece0218071044a 0x1e5c131814b05f9) (w 0x17ac3d9874d0ee2 0x1c43208043044a 0x8965e5817280e3 0x21e217ec375061d))) (q (q (w 0xd9e2ab836306ce 0x76c0ee812911c9 0xa42094c55d03ae 0x254a0ebc5fb14da) (w 0x7762e285f906c6 0x29ba094c3670251 0x31fc49d43678352 0x155e4a9829b10c2)) (q (w 0x1c8403884e9117d 0x1ece279874e8bd7 0x169c425cc730e2d 0x17ac03884ef0c36) (w 0x1dc4313871690f3 0xf641db84108c4f 0x31cc30d85bb08fa 0x21ee30d807109d2)))) (q (q (q (w 0x2cf438c840d0ee5 0x189c5d785bb09e6 0x13a41db887910f6 0x17ac2d3859100e2) (w 0x2c044a6440d8c36 0x21e65238b868c4f 0x21ee2f585a70e55 0x189e30d82750c4d)) (q (w 0x21ee03884ef10f5 0x1de443c8b350ee1 0x21e630d85a70b1e 0x2cc108881b0455) (w 0x1cea40dc40d0c36 0x13cc39f46278c4e 0x22ac13a880e9157 0x13a41db8627167a))) (q (q (w 0x206c2ca859100e2 0x17ac206887b10f2 0x13a459e87b2881b 0x17fe2ff87328c4f) (w 0x1d3443d86270e95 0x17ac2c885a7081a 0x2204038c071076e 0x1c4639871a881b)) (q (w 0x189e038872e8bd7 0x1f1a38dcb3b05b1 0x20040c747b384ee 0x206e2aa8bc0901f) (w 0x2aba43cc55509bd 0x1c6c25e487b82ca 0x129c499851f02ce 0x1c6c63987148e37))))) (q (q (q (q (w 0x1c62455c4e9076e 0x22ae45588e598e6 0x534199835b072d 0xaec2bf857702a2) (w 0x1de4104851f1016 0x13a44558af10e2e 0xbe21cbc4fd09f6 0x147c1ab87151532)) (q (w 0x152c2be85771722 0x9dc4518209125e 0xf6447288ab84de 0x13f427d83971096) (w 0xe5e313840d09d2 0x187c425c4fd0e59 0xe5e2068627072e 0x18843f58adf0ee9))) (q (q (w 0xe5c03883a10bd6 0x103427a8038881b 0x12c2714397872e 0x1e3c22684128097) (w 0x3643e8440d81b2 0x9dc148881a8827 0x24143cb45eb925e 0x29c41547d1914a)) (q (w 0x206e05982fe8fd7 0x2c2c10880d917d9 0x324a415c397088a 0x3bc17f8b39089a) (w 0x1dec278877885ff 0xe5c038840c91cb 0x24ba206c0710e82 0x82438d85770a96)))) (q (q (q (w 0x24fc39f873d0f7a 0x13ec27a881b09d2 0xedc206803909fa 0x188417f440d872e) (w 0x2b9217fc397081a 0x104c1cb440d82ca 0x9d4274840d0efa 0x1c444083b705fe)) (q (w 0x4cc3f5879e80e3 0xedc206877b100a 0x13a427d84fd04ea 0x10345ae44138072) (w 0xe427484130c3e 0xedc17f827500e2 0x20ac59c4071872e 0x1c4313803909ea))) (q (q (w 0x26f43bd42ff872e 0xbfc13a840d0efe 0xe427e84fb09d2 0x1c61db80710c4e) (w 0x16ac0cf88a310f1 0xe5e291857e85ff 0x1c82206c4fb0071 0x14940cf407180e2)) (q (w 0x14940d885768827 0x15d62a885748c4f 0x1f8238dc16d16ad 0x2cec59247bd8532) (w 0x242c2cb84bd097e 0x1f86285851f0c2e 0x28ba03cc4ef00f1 0x156c31747eb89fe))))))) (q (q (q (q (q (q (w 0x206e31c8c908c5f 0x204a415c1291475 0xcd437048798426 0x18be0ee862e9103) (w 0x177212ac25504f5 0x79464848819102 0x284629a8be2937b 0x25ba179c2f309c5)) (q (w 0x11b45a7496f804e 0x28be2d48b829427 0x26ea518c3fb1791 0x13e45a649bb8c0e) (w 0x2a6630e8b2694eb 0x247a4e5c4771395 0x119458644f189e2 0x1ee005807a923f))) (q (q (w 0x2cf22e1c1430b85 0x5bc439450b8a16 0xe00181ca90e7 0x2dea0e5c2891371) (w 0x18744904aa18b56 0x2b7e00389f29243 0x16ec25b8a5305b5 0x101c2c983cf0676)) (q (w 0x238c2c7843d0bba 0x13bc5a048e38c32 0x247e201891e95cb 0x18d203dc31d00f5) (w 0x182458346358c42 0x2a863038aa09603 0x2bca282c5a70a09 0x142a583c95318ca)))) (q (q (q (w 0x2732285ca390b22 0x11ac2ab4a398532 0x56e5c0815a8aaf 0x17842f285c90825) (w 0x2c360b289328827 0x212592c82f0e61 0x1c45928b2789d2 0x4d609a8a76966b)) (q (w 0x18644f386410e79 0x1c455a8a470e72 0x1cf4282873e9673 0x14142858778967b) (w 0x23da5a0c3b70e5a 0x23de1db850b07d6 0xb8c47b83eb0ee5 0xfae59c8beb1682))) (q (q (w 0x1e3c06e80db18ed 0x1e3e22683a10422 0x1cf4422c8451475 0xa1422687290f1e) (w 0x1ce45b187708f1f 0xfac279878f0ede 0x2cd45f580710742 0x5821f5c071010a)) (q (w 0x1f820b0c61908fa 0x1c5438c82111802 0x58427983b70e16 0x1864464808517d6) (w 0x2c9c59a8b3907d6 0x404192416180e2 0x26bc551832f0b72 0x1ca2080c07d02ca))))) (q (q (q (q (w 0xedc1ec810117d6 0x5860b08071164e 0x33c0b6812909bd 0x179c14f8ab310fa) (w 0x289a094c4a70b4e 0x10a192c5c70872 0x15a2197c22309f2 0x58439743eb835a)) (q (w 0x16e6235865082c3 0x17146358a391609 0x25cc3fa478f8c0a 0x23de09c87088fc3) (w 0xa7623c829b0539 0x1f8a480c6171201 0x31f40b047e38b4a 0x26be434877292e7))) (q (q (w 0x26bc3c684f31181 0xb8c03c806d0a16 0x1cac03883a1076e 0x29f2036cb350c82) (w 0x1dcc2268afb019e 0x1c0c415870080f3 0x33c188810300ce 0x3bc1ec8afb1172)) (q (w 0x1c0614285e7053e 0x329c3b881290edd 0xf6427984f90e02 0x29c038861700f2) (w 0x1b404284e902c2 0x1b60388973166a 0x142c59e84ef0e75 0x211439d40798ac2)))) (q (q (q (w 0x1cfc27984f90e7a 0x1d0c226828500f2 0x1ce402184e9105e 0x1b603883b700da) (w 0x1b430c8b271191 0x10a036c97300e2 0x1414395872909de 0xedc1ec81010446)) (q (w 0x404394832f0e5a 0x2c9c03683b707b2 0x13bc042404380e2 0x1b6038872b0e52) (w 0x1cba03cc8610921 0xa8445640438086 0x4c438d85f4810b 0x2b72080c44d10d2))) (q (q (w 0xa1408041298a3e 0xcbe46e803882c3 0x11c40ff852705fd 0x151c531829915d2) (w 0x12462e28605160a 0x10c01c84e9065e 0x67c29286ec8a4f 0x2c14538829903fe)) (q (w 0x1644021832f0c0a 0x45c21545278a4e 0x1c0e20680428e03 0x149c38184f50ef1) (w 0x1ce2293c0430072 0x5843b7482b82c2 0xe427483a1081a 0x103602180710a4e)))))) (q (q (q (q (q (w 0x295a293c7030e51 0xef411486b3083e 0xe843f982110232 0x5843934119898e) (w 0x12a403883a10232 0x12f415e87eb02aa 0xe427484a70a3e 0x20ac3a141198086)) (q (w 0x1c41d084910232 0xe42748527094e 0x5f437641198086 0x147c3f58605175a) (w 0x1b4c21f82d882c3 0x12f40b381190c3a 0x13a41db84a70fd6 0x10c038829f0072))) (q (q (w 0x1cc2038c5270a3e 0x227c2bf4119959a 0x1caa20fc2ad03c2 0x10c01c849189ea) (w 0x13b438b407180e2 0x13b439445278e2a 0x103403646b38e56 0x2184538873080db)) (q (w 0x326c15e85910252 0xe840b289330b2e 0x1c22094c06d00e2 0x21ac0948727148e) (w 0x67a036c07100da 0x1c52094c86112d6 0x2e742be440d89f6 0x7cc2a58ae71722)))) (q (q (q (w 0x1bb609486d3833a 0xe841ec897b168e 0x1c4036861d09d2 0x1b4a1d0c0430072) (w 0xe8405380790336 0xe427483d90d66 0x1b430e80710086 0x242c490831e8743)) (q (w 0x24cc21c843f0b2e 0x18741d0816518f6 0x2392036c07100da 0x165c2f04071922a) (w 0x6541328b928743 0x13f4036872c832b 0x8b2036c0430072 0x5640124215842a))) (q (q (w 0x11a2012cc43045e 0x11345854469955a 0x17ac3e646d3888a 0x171436a87b08e07) (w 0x7de0fb82b68dab 0xc7a3f9cb1f0919 0x18143bb482b8882 0x26f415548458c3a)) (q (w 0x22b6140889f8552 0x1dc09783590121 0x14a416984c29183 0x23961bb85669193) (w 0x190244ac0551129 0x79c14049158c36 0x129c0b388829243 0x24ce21e872282cf))))) (q (q (q (q (w 0x924b5c59715e5 0x248415640259922 0x145c47249218552 0x2092472cb6f062e) (w 0x20960ac8b2f0592 0x2c1a4b9c33105b5 0x17142d5860708d6 0x24840c98c9092f7)) (q (w 0xa945644193915a 0x84c11548ad84c6 0x256c52e8b449243 0x1ea45e382e5048e) (w 0x2ed45e349af81b2 0x308406c8b710a62 0x289e28389bd81b2 0x92c0e2804f0449))) (q (q (w 0x90c1228b450dd2 0x28ee06c82111006 0x1c7a523c3a916f9 0x1fba52ec4c71476) (w 0x1c6e44b8ae30e36 0x2b8c1f1828b148d 0x8ba523c0d90f56 0x1c6a361c2670d86)) (q (w 0x1c0a38dc44d01b2 0x29743844a71887a 0x14ec5b481ce94bb 0x18dc14581c712ee) (w 0x13f41be82690d2a 0x40253ec44d18a6 0xf9a080c44d0f22 0x3741228ac98076)))) (q (q (q (w 0x2ab6556831e95bb 0x2b9e5598a0d10f9 0x297a57dc35b09cd 0xb4c18f4a5f8292) (w 0x2c1e09c82a885a7 0xdac24988d1061d 0x2c2e036872291a3 0x2c7e06c8ab30e41)) (q (w 0x2fdc00c80170961 0x162410b8b7d0e76 0x256c41384510a06 0xd3c1728243048e) (w 0x13f45e38855137a 0x36414287a9098e 0xa1451344518e7e 0x2c7c3a0873308a2))) (q (q (w 0x21bc391445194ba 0x1884499849b06d6 0xf9c09984450e4e 0xec1cf80f9112e) (w 0x1b45be8c790066 0xa2c10880d9048a 0x2a405780a71752 0x291c01d88968963)) (q (w 0x1ea622680d915c6 0x297422884c70961 0x2b8c5648a4688a3 0x114438f486f81b2) (w 0x101c28086e288a3 0x2acc3a445018c32 0x140422880d9122a 0x24ce52e80a708a2)))))))))) (q (q (q (q (q (w 0x24cc05784c70f51 0x1ea6228850514ba 0x114455989150e89 0x114603687a901b2) (w 0x140620389010a01 0x1c9a228c4510e3d 0x25ea3d4c73114e2 0x11443988727087a)) (q (w 0x31ba499c06d0e46 0x1cc2513c6dd15d6 0x18f45134a4788a2 0xaf41cf889b0c62) (w 0x105422583d707a2 0x13f41be888d110a 0x1c84463847d07b2 0x2bc05384c70e06))) (q (q (w 0x289e397872d0152 0x154c23c8bfb0c01 0x289c21d8441063e 0x114449985ab0b8a) (w 0x11465858a4714ba 0x11445238bfb1609 0x1b544f0893a88a3 0x24ee23c8b669267)) (q (w 0x231c49949e18aa6 0x1cb41be84db0e06 0x180c39385a718d6 0x14064f080a70a02) (w 0x140458284db15e5 0x180c2e28c6b13c2 0x1c8c2288a5d148e 0x11e4415445180da)))) (q (q (q (w 0x27b4579850188e2 0x17143028b0514c6 0x114438f482b8b56 0x24ce12b827a88a3) (w 0x1c224f0c6350e19 0x19dc57349ed88a2 0x193405c4a278d06 0x5c11440b984b2)) (q (w 0xea45df464d8172 0x5b45ab8868948f 0x113442687910bea 0xd9424b4a5d850a) (w 0x9c1c4831f00c2 0xf441d783d705aa 0x31400640618812 0x1f140064365817e))) (q (q (w 0x2b6420480bf018a 0x42a1c4c9ed0812 0x11a424f47c580be 0x1ccc4188621153e) (w 0x2fc06287b888d3 0xc7c0b68afa8f73 0x125c1988211048a 0xf8c1f2844505ba)) (q (w 0x285c21e8145019e 0xebc2ce839f0b26 0x27b43dc8409125a 0x22b415347b98712) (w 0x13f40f483810556 0x294c03085990dee 0x384072800d018a 0x102421e8285028a))))) (q (q (q (w 0x1d0c3a0873f08d2 0x10f420483890f72 0x320a030c72713da 0x10f424f8b170d3a) (w 0x3860a2861d0812 0x1ba2030c9ed00c2 0xe2610880e58c9a 0x2b4a234c0610e4d)) (q (w 0x102c521464d85b6 0x402234c9ed08d2 0xebc1e746f7850a 0x317446d47418876) (w 0xc7c21d87cc8f73 0x20c62a7854d125e 0xa5c41884cb0bf9 0x45c13d483193d6))) (q (q (w 0x10ec21586d50bc2 0x29ac2fd831f0b26 0x29c62e289eb0996 0x15ec15e836b1765) (w 0x1ba405383d30362 0x1e8c313826309d2 0xc7c292854d0fea 0x2bcc14c843b033e)) (w 0x1d342658a5b14e2 0x27ac2e282231062 0x363 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,161635055099923),(2,25994192743172843956649988),(4,1026939476591943827),(14,96768164470917),(15,103366240837765),(16,127555161342085),(18,122105234316143551899140102),(22,128106796458149),(28,66527433515093),(33,8053776469),(35,9076798002144061571207),(37,628947897750361596845895303334),(48,628948501881198475737626837079),(54,712789),(56,1080990369707925609),(60,12148129940),(61,999912927468396679),(62,127558718234760),(65,508963939007242245),(66,4538191810746502094868),(67,1153042463839395988),(69,594278926303732231058777817224),(77,15101075609),(79,684616416888258584),(81,12081062043),(82,968371786755506323),(91,127008962543797),(92,3099161102320341663748),(93,3099287203109908037636),(105,56630687506451),(107,1842020078028251140),(112,132506252386457),(114,25389656059914327467114502),(128,8560329651540653170750),(134,972865490711117959),(135,216060074876946),(136,62126769430560),(140,132506520879230),(144,7674638251220450508936),(148,1153042463034032300),(149,87971199090823),(152,69825297104934),(154,35735805788177),(158,1324114369768120326),(159,279805884713302022934367354884),(167,8301759996829528236094),(173,1918659562391570792452),(176,140203907670245),(179,1044962122512638085),(192,140204444451004),(201,14905541230836763238432),(202,30225543832836830037950470),(204,4648867771589669011500),(215,140749636509869),(216,5192928280801130279420632391745589),(227,3355828239),(229,8523726907),(233,77380144857966262831538351),(235,77380661420849021195108545),(238,1153061708849864894),(250,869299194305134737),(251,77380144655278989490118816),(255,16174760113),(256,218254736023556),(257,132504104681649),(258,9445818460806795600017),(262,9445818439365111021713),(266,29139474219027),(272,436895898602676292),(274,30829859164184106292781062),(296,3763397025106856566790),(298,864796144500637868),(300,213856219611140),(301,1148555360443572414),(302,136904768676053),(303,1108009767241474203),(304,9224227824150620029075),(309,274751466596843564),(313,1153061705292882080),(320,1819524072808636460),(323,38387564232378275183771710),(326,53881573187643),(328,140200686117036),(334,1148555360443424943),(358,1842018978516606982),(361,1031444175731146949),(373,123616465476733266517180420),(376,74357129229057803783684231),(377,74357498236005668105797767),(382,468427692728418312),(383,9408884439714182414508),(388,109406776229896),(392,10805780496),(394,191321466445903),(395,224306412503116),(402,77380107919436072563179673),(403,468429892288651341),(407,9371972879436846129237),(416,130303671771268),(420,468430992672694351),(423,69826572378191),(425,1153054008711561404),(426,136905372770524),(434,117108257235078),(435,3689623566208104439812),(440,1837530776884428881),(444,129757137567923),(449,9223881000793783410705),(452,3099323249499515797510),(455,53332622811168),(459,9445818460806795862192),(461,131956429430928),(462,1071984270166769830),(464,140752723869884),(469,27204004159657834113449988),(474,9187514495383337353363),(482,72544293892951421138469045),(500,5570347030),(501,4169459613796068098093),(502,3557081110),(504,999917878962077846),(506,9076770979996205965462),(507,815235654388318224),(518,1026904286045216792),(521,1153054010523484334),(527,5192893616968946265236065999093792),(532,9076816018191838306482),(537,454899300049502253),(552,1040430480170344473),(555,123708011618464),(556,12913288357382778961998),(564,9371986438068443545687),(573,38085295888482371839295534),(584,15436030057),(594,891808943755673735),(597,3726688205987186515988),(600,58335356728815574210256917),(604,495453140528414807),(613,17114587340),(616,468430992672546863),(617,3837386691973973835783),(620,4169432588350482718725),(621,14832804046),(624,125906229338259),(626,140204444328124),(632,4686017992406793510960),(640,140202699628757),(642,16712081639),(645,136905372770516),(653,110016382124033657992216644),(656,132506520682669),(659,8486529178192438960152),(667,222660030251014),(683,9445881518899569893557),(698,77380144848956864553672879),(732,1148550411231920309),(737,140750441906329),(744,192970331111500),(745,81915763957782),(757,140203236270269),(766,1153061708313116862),(767,1121528811251826740),(773,17114800369),(774,140204444549345),(775,140204444418241),(778,8486312973522206081076),(787,9445818464106941227181),(790,4649007398023202455628),(791,77380661402831324217589934),(792,216055242866692),(793,218254266122244),(794,1843393),(795,213858904293420),(796,222652312633348),(797,3318039),(798,224851335888900),(799,3984965149814021595204),(800,17181909223),(802,3252489),(803,3318025),(804,3350793),(805,127558718603437),(806,68917073725761663851397252),(807,140203907580085),(808,1148550411030593717),(809,1004420927289540672),(810,508960090515578897),(811,3186967),(814,140753327587507),(815,468427692124086289),(816,1153058958325751982),(817,4685981960860726730799),(818,3320796782121629925382),(819,74357830281905344559308966),(821,2400521),(822,3252517),(824,3350821),(825,3186983),(827,3252519),(828,140204444582108),(830,3350823),(831,216057927548972),(832,4132561614353581309996),(833,217707194990636),(834,216060075294796),(835,222105241501740),(836,224854020571180),(841,3350833),(843,288263915149049900),(845,9408965508355497582782),(846,1153054010456604885),(847,3252549),(848,3252551),(849,3285319),(850,3318087),(851,15053002578593220976646),(852,220458121805900),(853,222657145061452),(854,217709342736460),(855,14757823148216879308818),(856,218259904036963),(857,126459139006569),(858,3318097),(859,140202498072750),(860,3285359),(863,432396697558696012),(864,3318109),(865,292763115857379348),(867,792729752691744903),(869,3318111),(870,1148543812014350496),(872,1148538315999994054),(873,54405425455350746106560564),(874,140754602918061),(880,9445858997602831007948),(881,77380107919436072361828500),(884,4026966036),(885,1035926876180766772),(886,5192893615759984128664420453097644),(887,1787980734951243780),(888,1144039658134085701),(891,8560329651540653170753),(896,9224371956933029675195),(897,140203236491457),(909,8560329651540653170713),(922,972894631594934420),(923,136904768675993),(928,120411020501188),(966,56631157776466),(967,140203907670197),(968,69825297276990),(969,77077323026176458423279776),(970,382838957635182617),(971,46733271146521),(972,9408812373322977894598),(973,3689546993467687747588),(974,1071984270166614182),(975,47830903496724),(976,572024230469492798),(977,1153061708313116883),(978,8412674680344354005173),(979,17593863946257),(980,1040448624863985760),(981,51682885484569),(982,9445795936212126179476),(983,4161183766),(984,140754603049180),(985,12953575613),(986,140202162692249),(987,99516071190662),(988,5192928275057256392261615642787862),(989,10268893316),(990,17114325164),(991,1067469667436363860),(992,141303955062848),(993,1008927827197329615),(994,972865490711134343),(995,12953575596),(996,972883632652992648),(997,495453140528439366),(998,140202498072764),(999,8302025742199402438809),(1000,10773348945741916348420),(1001,141303955308608),(1002,8117432152837407408192),(1003,1148553159809392751),(1004,10268852361),(1005,140202498072757),(1006,53332488495121),(1007,1148541614803034285),(1008,1153061709118283964),(1009,140204444549336),(1010,4464621033075656753200),(1011,468425493705179204),(1012,1126032413363544284),(1013,1085497268072390820),(1014,468429892288667684),(1015,572017632124526614),(1016,1153058958325850293),(1017,4685909895568966672416),(1018,140754603049148),(1019,69827176415297),(1020,127008022601863),(1021,140202833838268),(1022,84122639433780),(1023,135802303979668),(1024,12953534641),(1025,3557064724),(1026,1153054008711544992),(1027,619026843325644613372061548576),(1028,9150274193224595308596),(1029,1153054011127726268),(1030,9371635122109512581172),(1031,1044941228905644168),(1032,8855126288044705611828),(1033,3320765255823988736044),(1034,117110606307475),(1035,117110136283270),(1036,17114341529),(1037,19647295310230786880356356),(1038,990910129817165977),(1039,572008835561603134),(1040,1148541612990840974),(1041,140200686035092),(1042,468429890140667909),(1043,572024230469156911),(1044,572019281996005438),(1045,140203907670229),(1046,1153054010523623612),(1047,17114800360),(1048,1153061708514369729),(1049,140752253845613),(1050,69823350833184),(1051,1013428677844189334),(1052,69825498669118),(1053,999920078253867162),(1054,9445746397715736690893),(1055,46733808001044),(1056,1067410293070250052),(1057,9445881507353825247385),(1058,141303418437728),(1059,1044941228570157192),(1060,1153054008711561376),(1061,16107118697),(1062,69823350849574),(1063,9482747966750613733440),(1064,33854018585810625662386222),(1065,108308875313222),(1066,69825297129494),(1067,8892267480221696008334),(1068,47833453740057),(1069,1153061708850118878),(1070,3320765255821304053764),(1071,2140029502323630850052),(1072,12685058222),(1073,9482585828371627016340),(1074,11207589910),(1075,4026966052),(1076,572010484829143110),(1077,132506520559769),(1078,1044961022799618212),(1079,4685932413567103082500),(1080,572010484829126688),(1081,57181517258799),(1082,4161183782),(1083,508962288934977606),(1084,27203708975707367282163756),(1085,132506655170741),(1086,69823350874150),(1087,8855301899841662615584),(1088,9445858997602831007953),(1089,8560320698775009263749),(1090,62128917299232),(1091,9445881521099734106327),(1092,1026926273861558336),(1093,62128917282848),(1094,508960090381361177),(1095,9445818464106941382829),(1096,968391031027835033),(1097,140204578291884),(1098,29139205824517),(1099,572010484829044761),(1100,83015275585544),(1101,468422195505823751),(1102,55531511914516),(1103,14905478154053499658272),(1104,56631627538470),(1105,127006076666023),(1106,46732801245209),(1107,572024229395554366),(1108,9408920466861867106464),(1109,5192893615759984079109979466661912),(1110,619036514732201521058603835425),(1111,508963939007643716),(1112,554002134774620228),(1113,141303955308656),(1114,4169396557355917385806),(1115,117661570228391),(1116,508960088569397265),(1117,382835108740366361),(1118,136905708413160),(1119,136905708339393),(1120,62568921720526574835605640),(1121,869278299422359576),(1122,1121531562716471449),(1123,105559626096665),(1124,1031448573777649828),(1125,132507057733838),(1126,1153054011127726276),(1127,1121531562716569753),(1128,636369190387565558250957766664),(1129,68010194893611054185111712),(1130,88515048620092),(1131,9445818464106941358256),(1132,495453140528291910),(1133,4058752127208035762198),(1134,1144039658134380649),(1135,936844940499099784),(1136,572024230469492830),(1137,16711950549),(1138,1010197459621102682592735060046),(1139,77077544414117043620905126),(1140,74357239914028594649227462),(1141,468429892288282644),(1142,4169432579003291901989),(1143,8412580035474758303764),(1144,77380144848943670346776751),(1145,468430992404308006),(1146,572019281995743291),(1147,83569393803297),(1148,9445746394417134698656),(1149,77380144799408473029337248),(1150,9076838540034976899143),(1151,972865490711134341),(1152,136905372786904),(1153,140750441906321),(1154,1315106070867517444),(1155,57181517570055),(1156,56631157776406),(1157,1153058959735431356),(1158,8855473099851636269140),(1159,1080981565830127687),(1160,56630687973398),(1161,9076843046387410083975),(1162,16711999681),(1163,124807187701924),(1164,9408884439714182512806),(1165,508963937061052424),(1166,124806717800596),(1167,127008694263961),(1168,32989308690452),(1169,140202699505868),(1170,77380144799411771899838671),(1171,1153045212618424492),(1172,116558434312327),(1173,1080947483116970008),(1174,1013428677710069908),(1175,12953559214),(1176,9076870068535266418886),(1177,864795044384964763),(1178,9445818439364506919072),(1179,1130533264211607716),(1180,77380144817425069285744660),(1181,140204444598479),(1182,77077876464532415068152018),(1183,1026919679208005684),(1184,990909030103941189),(1185,131400163344446),(1186,103366241173637),(1187,3136320334185749331972),(1188,508963939007627272),(1189,56826191711672146827321412),(1190,9445845486803948634293),(1191,382843355748802580),(1192,140754200223957),(1193,1153061708849987774),(1194,4169459613798752714829),(1195,9445881521099733065823),(1196,279807698175908521207222878284),(1197,5838979091),(1198,4160954387),(1199,53332421550148),(1200,572010485097603104),(1201,140754602876991),(1202,1153061707239317694),(1203,1148540514956067020),(1204,5570543638),(1205,1153046313942114478),(1206,17114521793),(1207,13221855373),(1208,609131789255712075314554159166),(1209,125358352932996),(1210,572019281996062790),(1211,8523227183),(1212,9076798002144061571095),(1213,140203236532444),(1214,1067415241476603984),(1215,4685981960860727042128),(1216,14429642884),(1217,69827176046639),(1218,69825296998447),(1219,140203571814588),(1220,1148553161084879070),(1221,131404324577447),(1222,3288719382),(1223,468430992672219143),(1224,544994935452770340),(1225,9445881505702208635028),(1226,3837386691975785865248),(1227,77380661380308928101482672),(1228,486445941273698372),(1229,4132561616003654074412),(1230,468429892825489444),(1231,230284051016056423103342886916),(1232,633891797970984509971146514500),(1233,9445723863772332064916),(1234,69825297129531),(1235,141295700803648),(1236,3837377684776262672452),(1237,990910129817288852),(1238,103908211408928),(1239,38387564196340129564139540),(1240,572024229395554336),(1241,3099363781346339233798),(1242,972895727079120967),(1243,508966138500735047),(1244,69826370846779),(1245,1148553161084772559),(1246,8560329651539981877273),(1247,140203907580092),(1248,114912320618564),(1249,9076798001594171441302),(1250,314465183056012789434441646124),(1251,50583642480708),(1252,8412688192243149996164),(1253,140203907539125),(1254,9445858998149767930030),(1255,108311090102342),(1256,1824027674583752780),(1257,1783495277937418316),(1258,1004420928631717972),(1259,1121517267924459668),(1260,9408961005855784272044),(1261,53332622712849),(1262,138000857333908),(1263,9076798001593969074199),(1264,123705259196440),(1265,633902378359595187678180262094),(1266,77380661375804228358561998),(1267,56630687997977),(1268,8523395679932774531204),(1269,1153061708514369741),(1270,127005673848919),(1271,1148554810352271576),(1272,468427692862636064),(1273,130307430326404),(1274,468430991464718404),(1275,1044931881714614281),(1276,56629211316271),(1277,56628204453895),(1278,255033179362054345897000714244),(1279,109408386940996),(1280,14462814868921438027822),(1281,7674638256168252850309),(1282,84122438541444),(1283,88255422209552704338296836),(1284,140754200223897),(1285,53332622385169),(1286,10847144930335051276311),(1287,136905708282072),(1288,34156250045217882449068076),(1289,1148538315932745878),(1290,1126032413833306332),(1291,1013428677709955220),(1292,1153058959735431388),(1293,468429892288561160),(1294,1148553160883183806),(1295,136905708208321),(1296,136905372664023),(1297,609136020532996765652402487430),(1298,62129319985231),(1299,314467600796912997558967975980),(1300,1126025815689494701),(1301,8560320698774942154901),(1302,8892375604550803300525),(1303,16711950551),(1304,123709488275589),(1305,1153058410315260133),(1306,1148544913673797839),(1307,9076770979996407218326),(1308,77380661420846269865566382),(1309,459414994304573460),(1310,136903627808961),(1311,572019281391935567),(1312,4132561614353581309989),(1313,16711999704),(1314,468430991934488584),(1315,6308945939),(1316,508963937061117969),(1317,1153051262080164028),(1318,55531042127892),(1319,508966138433806372),(1320,9224480049372071608498),(1321,990910679573217413),(1322,436884899660742676),(1323,67076786634805),(1324,1121523865329606837),(1325,1153061708514443439),(1326,70126220505421030774808626),(1327,1085491220154384529),(1328,125906699329684),(1329,9445881521099398504670),(1330,9445881514501254799550),(1331,8523368657784919343254),(1332,972883632652992660),(1333,1153061708514320574),(1334,140203102052525),(1335,3689610048812018343940),(1336,77380661380298480123625652),(1337,69823350931504),(1338,62129185644621),(1339,17593863929873),(1340,16712081624),(1341,1121518367436087446),(1342,2576165635309002670179756387221548),(1343,1080994217999245484),(1344,69823350931488),(1345,1121520016569286804),(1346,972894631594926228),(1347,9408879927867479834831),(1348,999917878962151559),(1349,1121518367436087431),(1350,9076838537839242788999),(1351,1085495068914892964),(1352,5192913421893696946588765216465044),(1353,132507057561732),(1354,633902378359608698477062373582),(1355,81917643235378),(1356,1085495068646285488),(1357,869298093988085913),(1358,1130525566757953671),(1359,8302034753247350628505),(1360,140203236532446),(1361,9113736533434378395812),(1362,123709756727450),(1363,1126023616666280117),(1364,9408852908469007302810),(1365,1153061706366836926),(1366,9445714869219608895694),(1367,132506655170724),(1368,69823350849558),(1369,69823350874134),(1370,572004985794371609),(1371,508967238012248081),(1372,9076798003793396162695),(1373,1008928926910283980),(1374,140754200436952),(1375,16712122609),(1376,1062977070777794597),(1377,77380144848956864486310063),(1378,609136020754362200886062203014),(1379,9076798003793396162710),(1381,1085493419378966716),(1382,140203907653852),(1383,17114800344),(1384,1153058410315030681),(1385,1013428677710069956),(1386,140203572076757),(1387,9187523500931043066009),(1388,1013428673683046548),(1389,972885831676248197),(1390,51682885386247),(1391,130307430326407),(1392,972861642218995745),(1393,51682885287958),(1394,60480052568151),(1396,9408911461862038323398),(1397,1837528577726980174),(1398,4685878361574743728172),(1399,1842018980395655174),(1400,131956831363177),(1401,1153058958325833902),(1402,131957436235919),(1403,9445858998150237749424),(1404,572017632325853246),(1406,122601385639958),(1407,116010624778388),(1408,1148537214944583833),(1409,1044961022799421613),(1410,140203907670206),(1411,436884902144081945),(1412,1004372544080191591),(1413,1736791),(1414,132506520928437),(1415,125907034923189),(1416,9261373543017250349228),(1417,720660063086346375),(1418,9408947495604309180605),(1420,77379554481080115649847449),(1421,15101305038),(1422,1567303803656110161),(1424,114905475432480),(1425,436884902009765913),(1426,16712007806),(1428,123709488275604),(1429,75323526479940),(1430,1837521980522930254),(1431,454892702778163205),(1432,1148555359436914863),(1433,1148553160883445982),(1435,121510263562405),(1437,140751247286460),(1439,4094124070),(1441,544757998046166471821327204422),(1442,47830433693704),(1443,1153054010523426989),(1444,4649011904371877331020),(1445,4169432590551519699012),(1448,5838782483),(1449,13503584176538181550119),(1450,13745371906055),(1452,7969961813278951940243),(1453,5172633493308612027649046307143830),(1454,131956697145449),(1455,131951059804241),(1456,1080943081916432416),(1458,117110941851801),(1459,140204444598494),(1460,508963937866604583),(1461,123709488275652),(1462,10256777048638680662034),(1464,69826370846742),(1465,382851053470777349),(1466,38386900045993434027507756),(1467,544991085618315332),(1468,1121528813937426647),(1470,3763342978061292322820),(1471,191870819483724),(1474,508967238012510256),(1475,136905774579814),(1477,126455716831366),(1478,1031430429688053932),(1479,116551789518869),(1481,30225359338372845508116486),(1482,136905708314840),(1483,69824827506767),(1484,83568588398613),(1485,105565801316527),(1487,9076843046387410722951),(1488,1783478785128718412),(1489,13503521126143398363185),(1490,887255859863134233),(1491,8117526774614708363397),(1492,47832916992025),(1493,140754200477925),(1494,1148550411634647206),(1496,382835107062530056),(1497,468430991934488644),(1499,51682885287961),(1500,116561924366485),(1501,47830433603591),(1502,9999712309),(1505,572010484829003801),(1507,47833453936665),(1510,4685981958661636546622),(1511,454910295165779973),(1512,56630687809561),(1513,1315079681447600149),(1514,968361891083747464),(1515,436884902143983641),(1516,1842007985816510510),(1517,572013783833829438),(1518,135802303979684),(1519,126457663250599),(1522,4685981958661636546585),(1523,572019281995948054),(1524,454910297111961625),(1527,468430992873914404),(1528,572019281996062807),(1529,382843355748802585),(1530,896286152419237989),(1532,126457663250575),(1534,218254736023561),(1535,2089231806240791149269436493635588),(1537,17593863929875),(1538,454910295635566617),(1539,8302025743299115614368),(1540,468427692728123400),(1541,3837377684776531107872),(1542,277313379838514087694780465161),(1543,69826370871355),(1544,140753327849533),(1545,508942496182009901),(1546,4169459613797343174701),(1547,508967238012370989),(1548,468429891953074246),(1549,436895898468458528),(1550,31131979884579026288918532),(1551,57180980633668),(1553,83021651255349),(1554,554003234286264358),(1555,1787976882365546500),(1557,4169432579004164341805),(1558,6936790980428728860757),(1559,31435797966661147397955637),(1560,14647097629632178044934),(1561,508963938873499696),(1562,1148553160011006142),(1563,52232909922372),(1564,441403896880578610),(1565,12685058112),(1567,69827176546369),(1568,4169450606598088564753),(1570,141303418191936),(1571,3542180232853445001236),(1573,88255274473445787856699396),(1574,74357830277398994273820838),(1576,1031448572636536996),(1578,1148550411634647238),(1579,141295700672576),(1580,2398360480549229871108),(1581,1639370194458222636),(1582,1153061707239112815),(1583,1031445273564831917),(1584,47834259308563),(1585,222105711403052),(1587,77077323035185854888591424),(1588,1085497268072390852),(1590,76772250349281104523329560),(1592,106113677393944),(1593,17181450393),(1594,10805051408),(1597,1085493419378966692),(1600,12953559217),(1601,1085491219885859022),(1602,17114341536),(1603,288263915149049893),(1604,70126147015732345095528584),(1605,288265014862004261),(1606,247607655189311302961954177030),(1608,1819489987679658030),(1609,8264952076524132671509),(1612,79169199546393),(1614,7423673909982550660257605707481153),(1615,5839142919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722844,get4 s2722844 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722844 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171453189eb0995 0x163c62641b18362 0x1fc45a383a10252 0x12a44a64ac984ea) (w 0x29b45c64ae784ea 0x17f42ac8ae70ef6 0x110418f847903ba 0x20c439f87db0876)) (q (w 0x57c11941dd852e 0x2bdc3e3859b14db 0xd4e13a820906a6 0x29aa0eec1dd0e86) (w 0xa664e6831f0532 0x2b9e13b82911629 0xc7a49dc54d1275 0xa6c5794af78a52))) (q (q (w 0x165c4854afb8b8a 0xd541e384bc962b 0x171c16943558a3e 0x138a466ca19119a) (w 0xcec1eb486590ca 0xf5e2e287b10dc2 0x296a3d8c45d14c5 0x4cc2e9447988f2)) (q (w 0x9d44a089a08ba7 0x104a4a0c7f10b32 0x136c4664413925e 0x7fc561819e9343) (w 0x147c2cb85c90c96 0x2b0c4974b178a1a 0xa545324ac38412 0x2c7e572871694cb)))) (q (q (q (w 0x1eb2593c8cb1495 0x98c5de869d1196 0x10f4204869d164e 0x95c52d819e8f5b) (w 0x2c9e1d7845d1552 0x27ac3fd86d5063e 0x1eb621e87ad0e3a 0x9ec1d782571551)) (q (w 0x27ac3fd86d5063e 0x95e3d6843d0e86 0x10f436a8b270ff5 0x10aa13dc9eb063e) (w 0x149422f87ad9266 0x171c1d78a150bc2 0x2b943c24b27887a 0x2a642bd85070a62))) (q (q (w 0xe3450a85c903fe 0x1dfc593831f0a46 0x16e213dc43d04f6 0x1b7a54cc731087a) (w 0x2bec2fe4b278cee 0x119c12a85fc966b 0x10f43fd854d0daa 0x1e9450b4b398e62)) (q (w 0x10f420487cf018e 0xbac21086ee8f4b 0x1b9c36f868501ae 0xb2416085430dba) (w 0xb8c25680d30f96 0x1dfc38e87850946 0x145427485070b72 0x7cc2a8857b0afa))))) (q (q (q (q (w 0xd0c2b08129037a 0x2ce43d28b47070e 0x193206bc319087a 0x23320dec43d14a6) (w 0x5443c942eb962e 0x31c1eb44218812 0xc7a1ebc43d0812 0x10f42048a9f08ba)) (q (w 0x24ca2dccad50a52 0x1fec1d78aa90f9e 0xc94556464d887a 0x10f42048151093e) (w 0x1bbe2048b18864b 0x9522acc55914c9 0xd6c55587a30f9e 0x1e4e2338409092a))) (q (q (w 0x10f421085b91101 0x14c450e44218b8a 0x29c1ea859315ca 0x1c0c14887170dd2) (w 0x1b542f387151186 0x1b8419d87fb04c6 0x16e656a85c5087a 0x1ea4395839f1221)) (q (w 0x36437480a707aa 0x28941d3885c9187 0x12b400d891101a6 0x1cf42518991120e) (w 0x1cb4461873b0e06 0x98c28a85e701b2 0xcec19087db0ff6 0x2b542e2843d0dc2)))) (q (q (q (w 0x1c0c03845b98b72 0x20822dcc43d0b72 0x14c457a88db019e 0x1c5c27e82e30bfa) (w 0x1adc38c8aa1052a 0x5b44fb830a852b 0x12dc25d82e31002 0x1ea43958245057a)) (q (w 0x84411580a707aa 0x1bac3dc44b781b2 0x12dc38182910e7a 0x1f6c36a85e701b2) (w 0xa443818af08523 0x2bdc1d7845d052a 0x98c13784210b72 0xa4621e8ad50ff6))) (q (q (w 0x1d0c22b85d3010d 0x5942cd8232810f 0x24ba14ac2750fe2 0x108621e87fb0ab2) (w 0x171444084091085 0x2bf44a9445d887a 0x29c1ea8593073e 0x3645d486e904fa)) (q (w 0x24442228c66896f 0xcec1ea839f07c6 0x2b542e2843d0dc2 0x3d409988a88977) (w 0x12ee21e84bb014e 0x2f1c46d827d18b9 0x156c2fe455981b2 0x32a2adcb9b04aa)))))) (q (q (q (q (q (w 0x1bbc19246b78142 0x14bc5254325887a 0x1b842cd827514da 0x102c2dd46ef887a) (w 0x10f45488a828f53 0x2e6c31747b9880e 0x10f43fd86d504aa 0x119e2338a349043)) (q (w 0x4a242ec0af1049 0x11141f348c3968e 0xa622acc0d90ab2 0x132c3288a5b0876) (w 0x27ac2e2873d0533 0x1e3411f87909267 0x7724c8c8f31212 0x171414c41dd8ac2))) (q (q (w 0xaf425b429993d6 0x29ac23c8a3893ef 0x248c32844798b8a 0x11e426d465188f2) (w 0x1caa23cc7310e3e 0x30ec38f49238b56 0x23842c1878c943b 0xaa40f38c62946b)) (q (w 0x2dfc21a4a39855a 0x1cc24cec99d14cb 0xba43e54a6d8c12 0xea41f24a838a6a) (w 0x17bc0e685409523 0x159c3eb819e953f 0x2cc42d585150a56 0x11ec25c47d78b8a)))) (q (q (q (w 0x1e340b78587074e 0x187c639447b91e6 0x20c630f88308973 0x31ca0eec61f03b9) (w 0x221439648f394da 0x1ba40ab8a7c94db 0x1362550c2111006 0x1ca455080b90592)) (q (w 0xa7c077806d0e5a 0x2b7447984b9148e 0x13665b2871f0422 0x2c120ecc1d9125d) (w 0x2a86398872b15f6 0x3962f0826301c9 0x84456e87310b8a 0x10b452380ef00da))) (q (q (w 0x20ac4994aa98912 0x237e0a088de9057 0x1d0c38388c300ce 0xdfc23d8aa91056) (w 0xdac1c7856106da 0x1c1e244842d091a 0x1c1c554c6050e61 0x84403680e48e0f)) (q (w 0x1dc42b40e58b8a 0xdfc26d86f500ef 0x394216848706d6 0x1c1c0998a4701de) (w 0x1cc4302821115ba 0x11ee1b6847a81cb 0x20ac1718b4306ea 0x1b439884790ffa))))) (q (q (q (q (w 0x39655480e50ac2 0x29942df87f70e41 0x724513447980da 0x21f414282670bea) (w 0x15021c4c9a50712 0x1e345cb8173164e 0x17d43c880dd0392 0x1c8414288550262)) (q (w 0x396072856109b2 0x1c1e39f881100f1 0x2e2415c0e514d9 0x136439040838106) (w 0x22b42e2873089b3 0x291c03686e90712 0x1ba42bc487085a 0x2240488337003a))) (q (q (w 0x1d40f8817700ce 0x1e437a872b0336 0xb9404188570e3e 0x3bc0368b4305c6) (w 0x121c2168a470266 0x4ec072872d06fa 0x9200ec82b09b2 0x209442b863913f2)) (q (w 0x343948211005e 0x29c06280bf0ffa 0x1cb41be84d9003a 0x394077806d148e) (w 0x5dc497401d9056 0x1cc2037cc89031e 0xe3c25c8acd08f2 0x10b4246836d003a)))) (q (q (q (w 0x396442872d0912 0xe220cdc4b90e41 0x84456e8a471322 0x82c302857c83e3) (w 0x1bd4398838b0a9a 0x466286811909b6 0x7c408087910c29 0x66c09d8119050a)) (q (w 0x3bc036850d10d6 0x1cc208cc0e5003a 0x1ba440181a914fa 0x1b440c872d0106) (w 0x2b7408c8a4701de 0x1c7a0cdc7210422 0x66c3fe8a1d14c2 0x17920cdc01d00da))) (q (q (w 0x15b42e285150c56 0x10b413182a5115a 0xdf404184870dd2 0x1b41088add0e5a) (w 0x291c077847d0b62 0x3940cd829f0232 0x19c281807c8107 0x7c637a871f0e56)) (q (w 0x7c21c4c6f70e85 0x10b45a184d985c6 0x1ff4396837d090e 0x4640cd813b0106) (w 0x7600e806d01ca 0x20e5b284b90e7d 0x1cca072cb650e95 0x20e2b0886b0106))))))) (q (q (q (q (q (q (w 0x140c033820700dd 0x36e06d8c2680df 0x31ca08cc0330c65 0x1134479419b934e) (w 0x1d0a30ac721003a 0x1eb23fecb651032 0x29ac4a9831f0b26 0x1b5413182a904fa)) (q (w 0x171430289eb137e 0x11143988223053e 0x1eb600e8615089a 0x1bd426d831100ed) (w 0x10b4247836b06fe 0x9fc12840778f5a 0xf7c3d782450506 0x161c25183071136))) (q (q (w 0x10cc5328c0b0582 0x123c10884470896 0x185400e806d0e52 0x20ae1be872c8f5b) (w 0x1e23d6c0770f5a 0x194439d4857818e 0x17f4298893315ca 0x26fc13182a904fa)) (q (w 0x18144f585c514c6 0x1a140e48a008ca3 0x1cea44dcae51142 0x296c499889b10ae) (w 0x1944216848f06ea 0x15842e2860514c6 0x112c22684450e62 0x1eb430a801d088e)))) (q (q (q (w 0x90c3238c628ca3 0x327c1ef81e700b2 0x4c2c483070ada 0x302c160832d14ea) (w 0x1b44ce8a651812 0xdf424784470896 0x1944077872d0706 0x1ca42e2801d0c2a)) (q (w 0x185600e844d0e62 0x6c412a83c70a41 0x269c3a98a710fea 0x88c254844d0faa) (w 0x107a0d8c51f0ac2 0x1814485842d04c6 0xf1e28f85c5159a 0xb420cdc19b0e9d))) (q (q (w 0xb461868307002a 0xf7c1718b530489 0x1a7c36e895905a2 0x112c2268ba10d0a) (w 0x246220fc37d088e 0x14860b684a70a06 0xf7c17182450e9a 0xca440c830705ba)) (q (w 0x66c1be848f083e 0x1cc4254844d00da 0x14843c04651889a 0xb741ef82e3048a) (w 0x112c5328329060e 0x14862478211088e 0x1ebc36e827f0cfd 0x79c1ef82e30a8a))))) (q (q (q (q (w 0x159c2b6830703ca 0x113420f832d0652 0x14843d6c2110896 0x1b441584a9091e) (w 0x185410880770ca2 0x1eb42474521803a 0x1944290878906fa 0x1134036821100ee)) (q (w 0x1de30a84a9003a 0x21ac04183c70e85 0x1eec25240838a1a 0xa7416b800d05ee) (w 0x1e42ca88631662 0x13842e282371326 0x1ccc3a98165018e 0x218c171885285ef))) (q (q (w 0x59459889930f02 0x1b439f88110e0e 0x136418344a58b8a 0x123c0368a650652) (w 0xbdc04184a50706 0x113430a80770ffa 0x112c22383d9088a 0x237a252c5c5003a)) (q (w 0x1cfc383870507ee 0xfde1b5837d06fe 0x20c1fb84a50e61 0x1b430a84a900ee) (w 0xf1a03bc01d089a 0x1a7c5d040838a1a 0x123c183832905a2 0xb8c60c889a85a3)))) (q (q (q (w 0x298c395872907ef 0x113422285610c0a 0x1dc24184470896 0x2a42252c5c5003a) (w 0xb045d0863301b6 0xb8c48383070592 0x148640c874c89b3 0x19d429889550d09)) (q (w 0x71413e81730c02 0xf7c17282450486 0x4641224615888a 0x2e8433b80db0006) (w 0xc1c18682c90582 0x136429085ab0c2a 0x111c225844d0336 0x318c3d741198b8a))) (q (q (w 0xb045d086ab01b6 0x16ac30a83070592 0x10cc39684d90e56 0x120c223844b0232) (w 0x8442e2801d00ee 0x148208cc729094a 0x31c26c80791662 0x120c222874b0e66)) (q (w 0x46422687fd0b8a 0x24ca160c01d00ee 0x15843028a6307ee 0x4c25943f78b8a) (w 0x18cc2c482c9061e 0x19dc00182e50c2a 0x327c01983e885cb 0xc34164805901b6)))))) (q (q (q (q (q (w 0x36e32282e5060e 0x1b7c5d085171939 0x136439585ab01b6 0x111407783f70e5a) (w 0x120c223844b089a 0x1dc09d801d0b8a 0x36e39482c10232 0x2e408cc3a918c1)) (q (w 0x6c2160c2e3120e 0x46431841b19062 0x1fc08cc0590c86 0x66c20f832b0ada) (w 0xc1c18680150362 0x3bc03682e3120e 0x7403b8483089a 0x6c610880db0952))) (q (q (w 0xb2616e83df10c9 0xc1c15e87d70979 0x5842d5819b0592 0x6c429084a70a06) (w 0x1dc241844d088a 0x66e10880db003a 0xb0402c866b1895 0x241c183830d002a)) (q (w 0x1caa0d8c21105c6 0xb962e2860514c6 0xaf425e87d70e59 0x140c2d582c9060e) (w 0x6c4172872b094e 0x1b4108819b0276 0x1dc241844501de 0x66e06d84a9003a)))) (q (q (q (w 0xc1c18680150231 0x7c408cc2e3120e 0x66c3fe82f70276 0x111407783d901b6) (w 0x7403b8483089a 0x7600e844d0e62 0x1de3558c911471 0x1cac06dc2e30ab1)) (q (w 0x27b439086090e12 0x29920cdc01d0446 0x18f20d8c567065a 0xf9a0f8c0af0152) (w 0x1c82164c48d0606 0x291c06986d31046 0x29c0088bbb0176 0x36403680f501f2))) (q (q (w 0x1a1400c82fc85ef 0x5cc02a8675168a 0xec17182df16fa 0xadc10386f485bf) (w 0x287439082970c12 0x27c17b8133026e 0x27e2f3801d0336 0x66e17184d905a1)) (q (w 0x2c7214bc01d0e11 0x123424483e3074e 0x150c1be819a85a3 0xb4422582e311b6) (w 0x18c412c86dd0d76 0x2a41418bbb16fa 0x2ea407c8245015e 0x1b414b80d914aa))))) (q (q (q (q (w 0x66e04f82110bce 0x4641ba837d08f5 0x4e438b813b0bce 0x27c11189ed0336) (w 0x120c08c42d1803a 0x4e409d871705a2 0x27c11189ed0336 0x136c327419b803a)) (q (w 0x1cb43028a6b0e3e 0x4405d895d04fa 0x36452a80f91776 0x1b404f819b052e) (w 0x1334491860085a3 0x6c424742f78a62 0xf9413e82f706fa 0x2ec1d48b5112ba))) (q (q (w 0x1114225844705a2 0x3e45dd80110592 0x1b414b80d914aa 0x23dc0cd809f0b8a) (w 0xd4a00ec01d013e 0x1134398409f8c3e 0x7141d382de8177 0x2b8c52383e707c6)) (q (w 0x2ec14b80d90f56 0x11c44a9401d803a 0x161c1ed84ce8177 0x6c643c822a8337) (w 0x7214bc741063d 0x27b438b42c989ea 0xb7e164881905a3 0x1c1217bc4b905a1)))) (q (q (q (w 0x12341bf8b5d00de 0xbdc168801d0f02 0x1be00e84fd0592 0x1bc22684fd0f11) (w 0xb2400e82df05ee 0xb7e27d874a80df 0x11e217bc01d02c2 0x11341c784890fe6)) (q (w 0x13f43a782f70ea6 0x74164806f0e9a 0x744188af080df 0xbde03780ef08a2) (w 0x1cf451d84b10f09 0x3bc22882f70592 0xb243a642f780de 0x1bc077845105ee))) (q (q (w 0x13a41e386b280df 0x15f217bc06f003a 0x111415581e11642 0x151c5828a6304fa) (w 0x74274860505ee 0x7217bc5c500de 0x212c00e42fd95e2 0xd4e5ae801c8607)) (q (w 0xcc619a83310979 0x207a17bc2f70605 0x1134142848d0602 0x297439843018f0a) (w 0xcd600e84e90422 0xbdc037801d0602 0x1bdc39e438f8592 0x74274838f0e86)))))))) (q (q (q (q (q (q (q (w 0x1be16482f700de 0x1c5214cc6050531 0x9d448b40e581ca 0x21ac0b28b0d0e1a) (w 0x74072c4fb01ca 0x27c3a642f780de 0x74274871a813f 0xe3c0ee8752871f)) (q (w 0xa6417b8223013e 0x24ca04fc2c900de 0x776111878f0c0a 0x7427486f711b9) (w 0x740ee830110f6 0x27e04f82c900de 0x1c642708a0500f9 0x168a0eec4e909fa))) (q (q (w 0xbfc138821b078a 0x1e24164c5c50b56 0x12fc0ee871b09fa 0x2dc25381671606) (w 0x13a41a9816505fa 0x1be037809f003a 0x27e3a684ed0e95 0xb7a0eec4910039)) (q (w 0x27b400e82df8972 0x22ac15d42f783ba 0x12a439082090c3e 0x4cc27483d905ee) (w 0x77400e806f01ca 0xa6438d873080df 0x77403780ef08a2 0x2a82037c01d09d2)))) (q (q (q (w 0x237430282e50a02 0x13a449f821114ba 0xe22072c4c7003a 0x13a40728161066a) (w 0x1be0ee806f003a 0x21ec072c4fb0e51 0xc0c00e81dd00de 0x1be27a8784803b)) (q (w 0x5861718285178d 0x1e3415e839f15a5 0x12641b58445060e 0x10f40a88409093e) (w 0x193418f41dd85c6 0x1b5429482998f26 0xb9621e8ad50ff6 0x1b8a17bc1490935))) (q (q (w 0x208217ec0c70812 0x181c49e83d70b26 0xb96172870c85ff 0x1c9a180c80d0e39) (w 0x3844f04303803a 0x188419243358606 0xd4e5f88752864b 0xc943a7874b05fe)) (q (w 0xc961818409066a 0x16e438e8533163d 0x1c5438c870d0c42 0x741818335064a) (w 0x98c4fb8998864b 0x10f456a87cd0a2a 0x1bac2ac43358e62 0xe3e31a83028713))))) (q (q (q (q (w 0x156448485ed0ea5 0x2b9417180d9178e 0xc9404f801d188a 0x1dda04fc38f0e96) (w 0xb8c4ba8c570ab2 0xe3e00e876f0ee6 0x242219ac6210669 0x2ea419a8ae50bda)) (q (w 0x2fc439f433581b2 0x115c2e989408753 0x10f406c80870752 0x7407786210b72) (w 0x1dfa043c38f066a 0x16e4043877b17ca 0x3bc00e838f0c42 0x21e04f8071064a))) (q (q (w 0x10f43fd8263096d 0x12ea19ac01d0e92 0xcec19a873301b2 0x10f42e28ad50dc2) (w 0xd4c19ac01d0e92 0x315a1a9c74b0e9e 0x1d3c3a5835317e2 0x74192809f010e)) (q (w 0x17a41ee858c810f 0x27e2518ae517b6 0x27a192c9691221 0x8f64508325047a) (w 0xf7c5b84353850a 0xe9c53a8b48871f 0xe9e11f89091222 0x22821d4c4451211)))) (q (q (q (w 0xa143c48a83074e 0x25d41ef8828874f 0x90c04f8730878b 0x384108801d074e) (w 0x33c4e78108878f 0xc041718325142e 0x20a21ebc40900da 0xe3e2998975071e)) (q (w 0x741d3823d07ad 0xa7c07082ff078e 0x8f61818409010e 0xe9e2c083df099d) (w 0xa145b885f10bea 0x1dec3bf83c78a66 0x102411e80e105fe 0x8f60438303053e))) (q (q (w 0x95e30e80d704ad 0x95c142809f1565 0x1c5414f82230422 0x1c2c1a98a98813f) (w 0x156a04fc715013e 0x1b5423586e10632 0x10f42e286070ff6 0xa141e28ab284af)) (q (w 0xa7c11182570e3a 0x2c7a12bc7190e2a 0x181c2358b350a62 0x1c5421e82850e3a) (w 0x68c00d815a85ff 0x98c5278999054e 0x10f456a87fb0a2a 0x56c1c7871c82b7)))))) (q (q (q (q (q (w 0x1c6412b82ff12b6 0x241c11e8715013e 0x149a04fc0870606 0xc0c04f807101c2) (w 0x34c42e89fc813f 0x27c04382110866 0x56e1c4874281a7 0x187413f80d31532)) (q (w 0x27c25184d10606 0x88c13d40d3810e 0x27a06bc61d01ae 0x1cea069c0d317a2) (w 0xa7c0698a9901ae 0x27c0b080870606 0x36a069c6b3010e 0x35e18187310c0e))) (q (q (w 0x5840698071013e 0x1f52038c087013e 0x10f456588cd1586 0x158428f850d0952) (w 0x26845618986810f 0x143404387490eee 0x2682043c8450a3e 0x27e422877714d6)) (q (w 0x34e21e82eb0fd1 0x1fd42a6862704a9 0x34c3bb89a1013e 0x147c4228087053e) (w 0xa42043c2230a1a 0x74172809f8842 0x8f664082b881b7 0x1ba411480170581)))) (q (q (q (w 0x1b43fd82630422 0x181c14c4257887a 0x14ac294843d0ff6 0x95c398427b95aa) (w 0x740438af10606 0x8fc26a408780e2 0x95e299823f91b6 0xa46639861f0ee6)) (q (w 0x31cc30f8bcd0ee5 0x1d2438982e30522 0x34a148c087003a 0x26c3a74299988a) (w 0x1c414c82e304ae 0xb8c11f4257803a 0x21c12b87190a66 0x7403882910532))) (q (q (w 0x1d3c31081dc847f 0x1c414c81dd979a 0x2f3438c42b9803a 0xa4414c823f0572) (w 0x8fe0438071003a 0x18e2069c61d01a5 0x32445ba83070586 0x2f6c222849706d6)) (q (w 0x241c10889f905c6 0xa46133828512b6 0xa663d083a71051 0x51464681950521) (w 0xa14108890712b6 0x21c2548409087a 0xa460388303047e 0x14cc14282991565))))) (q (q (q (q (w 0xc0c06982910e32 0x21e0438071047e 0x180400681d50d8d 0xc7c1ea847105ae) (w 0x8fe14d829d09b6 0x168411f83c70eed 0x8dc03c85950b36 0x1dcc48e88c90e92)) (q (w 0x21ac0b28b65018e 0x21c389873909c2 0x1e600e807109ea 0x315c06d830118d9) (w 0x36e069801d00da 0x13d4043807904ae 0x36c06981dd00e2 0x1c427a808700f2))) (q (q (w 0x24b40b28afe81b7 0x77620483010e86 0x33c5e6881115b1 0x9ec0ee8285064a) (w 0x1b420480db053e 0x1e406984f5010e 0x188414a40db80e2 0xdac17b892a83bb)) (q (w 0x11ac2fe85310ace 0x145409487190536 0x1c7456a86070fbe 0xf1c385823f887a) (w 0x1c2c0ee870d0e32 0x1e421e80d301b6 0x1e603884f5010e 0x7462b85590e61)))) (q (q (q (w 0x24242f688da810f 0xb8c06c8ba901b7 0x1d4a043c2e3010e 0xb8c2ac815b03ba) (w 0xc0c21e801d18ae 0x21e0388079010e 0xb8c06c80db178d 0x34c5788079010e)) (q (w 0x652043c0710606 0x58406b40db8426 0x34c5788079010e 0x1172038c0710606) (w 0x29c3cf40798c0e 0x1c439540878266 0x137445b84de81af 0x2134506824282b7))) (q (q (w 0x65614289bc82c3 0x16c4070807900c1 0xc0c06b89ed003a 0x14bc59d83d480c3) (w 0x2a9c2f281b50b32 0x10f431082751346 0x3864bd873080f3 0xb5400681450219)) (q (w 0x31c3d28009142e 0x18418181b58812 0x1c34638845684af 0x184181801d04ae) (w 0x6760ce88c284af 0x54c010804100d1 0x115c104880f1592 0x2d1c0ce88a30e42))))))) (q (q (q (q (q (q (w 0x10f406b85070c3a 0x95c07780610606 0x95c19a87528043 0x1a600e8c570042) (w 0x1a422b808700f1 0x8412b80610606 0x8403c872080d3 0x18f203cc30300c2)) (q (w 0x17b4472867d0006 0x3dc5dd805510de 0xe06c834f135e 0x76c27382dd178d) (w 0x200409482b304fa 0x25342e4852d1146 0x2a9c37785e50742 0x10f406b862104ea))) (q (q (w 0x1d3a043c0610606 0x29c043874b0006 0x95c010806900f2 0x1bb2010c0d7098e) (w 0x187421e8b470a0e 0x18418180d707b2 0xc0c0da823e80d3 0x1c2203cc06900c2)) (q (w 0x1a4030830305fa 0x3de13188d4810f 0xb540068235021a 0x1e940048a170b42) (w 0x43621e84090f9e 0x23c1d8896f07a9 0x13403188d1001a 0x25bc50b405d80ba)))) (q (q (q (w 0x17404880890926 0x7a409986f300ea 0x218453982a903c2 0xa1421e826304f2) (w 0x4a6142816080bb 0x3406e85370cf5 0x83c10e82430252 0x2b7c142895b098e)) (q (w 0xf541bc85150cc6 0xc0c21e80d70b42 0x8d4010807900c2 0x434034871900ba) (w 0x8403c8087050a 0x1c2202ec30300c2 0x176030805d018e 0x1cc42e285ab04b5))) (q (q (w 0x22a4398407984fa 0x98c03c82a90266 0x1e43fd873080f3 0x1a4181843d01ae) (w 0x79c2a040798042 0x19f4539867f0dce 0x8d40b982630cea 0xec10782170392)) (q (w 0x91c1218b7108a6 0x1e41428855178e 0x18406b84c701b2 0x382010c05d0042) (w 0x131c394872d0006 0x1a402e8021014e 0xe181843d01ae 0xe001806916b9))))) (q (q (q (q (w 0x11a2010c0970171 0x35c00e89ed04f6 0x182404f405d8006 0x35c00e846900ba) (w 0x76181800301a6 0x34169817905e5 0x285c2c983b1075e 0x140c0b384a7125a)) (q (w 0x62a02ec409018e 0x774390406183aa 0xc181801d087a 0x1c240ca873080d3) (w 0xb24034805d0a06 0x2dc18180d3097e 0x140c325801d02ca 0xe06b8003094e))) (q (q (w 0x1a2a00ec28517b5 0x66a02ec1ed0c6e 0x11145b389110a62 0x4ec37a406987ce) (w 0x170414485f280f3 0x27e226801c810f 0x2de1d683fb07dd 0x24c205cc405159d)) (q (w 0xe7c1fc40d38a92 0x376057863281af 0x2014493826d0405 0x181c4f240e1926a) (w 0xc7434e8398821b 0x54e3af81298636 0xb1427784a31081 0x16bc3be85dd0f06)))) (q (q (q (w 0x46c1cc8ac70fd2 0x54c036876b154a 0x12542e3831b063a 0x54e21c84990292) (w 0x58616284ef1331 0x15c45bc87670eca 0xc741cc89010fd2 0x10e42ee85150636)) (q (w 0x4a43aa418b8b8e 0xe640c5857116f2 0x10e42ee831b063a 0x13bc522418b8b8e) (w 0x1bec02b87bf0eb6 0x4a42b089010e1e 0xdac18d831d0732 0x54c2ee818b0086))) (q (q (w 0x5240a284950b8e 0x1c8a021c4390932 0x67a094c06d0006 0xfc42d78bdf03be) (w 0x15bc392831d158e 0x47c08e83990ae6 0xc6c18e81170236 0x12640a480430252)) (q (w 0x17742f081b7092a 0x1c9208bc5c70872 0x10c0948117154a 0x3e44ef830c8087) (w 0x149413b85e4822f 0x3ec02b86fa8237 0x54e2d68b32823f 0x10a0c5c357063d)))))) (q (q (q (q (q (w 0x14e42fa404388b6 0x13cc5d94195889e 0x154c1778ae88337 0x3e400880f4833b) (w 0x6de43f8748836b 0x7762d684631869 0x17942f185c50c55 0x1724137826083bf)) (q (w 0x31540248bac8407 0x16642de89708093 0x141c588423f8b1e 0xc400a894684af) (w 0x3d407d83c3077e 0x96e4c682aa8063 0x3e410b803310bd 0x96c1218247036a))) (q (q (w 0xe43a341b592ba 0x1a2436d851c84b7 0x9be2268a3484db 0xf9a014c0291455) (w 0x1d5a13bc8db12ae 0x144a13dc06d0006 0x6341048801161e 0xca43f34291830e)) (q (w 0xa662e28600852b 0x54a15cc5d108a9 0xa145b8415388c6 0xb0e1a489f48583) (w 0xb262e286051215 0x84405680b50009 0xb960568c30800b 0xbae0b882e709a9)))) (q (q (q (w 0xbce05683a5077d 0xbde07a8bfd01f5 0xbf633f868d03d5 0x126217fc3330931) (w 0x20cc2564301886e 0x39c41b4303885a 0x11dc1fc431b8806 0xcd60678854864b)) (q (w 0xd261bb836f0571 0x2ae05580b10c71 0x1b221a7c61b1755 0x2d40ae43538d72) (w 0x99410982290456 0x2a1401683d28427 0xde63f683bc805b 0xfba069c2ef01a5))) (q (q (w 0xd8e2d784dd06c6 0x23a206ec0a901b9 0x3e21c4c5af05de 0x1eba1c7c04f01aa) (w 0xdbc45a439984fa 0xe1c31184948743 0xebe23782d2874f 0xec60d281a3045d)) (q (w 0x2eaa1e2c611132d 0xe5a1e3c6030b4a 0x13444c43918722 0xf4e2028a42872f) (w 0x2cfa1eac98113d1 0x1c06543d796fa 0x32e3128abc800f 0xbea069c5af01a5))))) (q (q (q (q (w 0x18ca1edc6d11572 0xbe21eec055009e 0x298a024cc550092 0x1e8c3cc42f98c26) (w 0xa1a1abc35b06ae 0x263c4fd42878a66 0x11bc23a831e87bf 0x18242d681d687c7)) (q (w 0x1234217862c83af 0xfbc16e84ce87cb 0x4321f3c39f0b0e 0x16b44c4410d88c6) (w 0x8821f4c54d08e6 0x13fc0694221857e 0xfde54f85f281a7 0xdb42f7834d060d))) (q (q (w 0xd41764409889e 0x121a20fc307061e 0x251a210c44f06da 0x299a204c0130812) (w 0x4e454042f585ea 0x104e30f84128873 0x321f9c5af07e5 0x2865458a7b0142)) (q (w 0x15e2228c0ed05e9 0x44c05244538a1a 0x44e0d484b4814b 0xaaa003c00b000d) (w 0xaaa005c281130a 0x6d421c8457834a 0x1e9a22ec139050a 0x172c4f14469826e)))) (q (q (q (w 0x11c60d281b488d7 0x216a23cc60513d5 0x17142fd8af303b6 0x294c05089d688f7) (w 0x11ea050c3ad07fa 0x3b417844938c0a 0x129c281864a85e3 0x9c19e82d88933)) (q (w 0x126e441800c867b 0x5ae24d816b0019 0x130a24dc4410bc5 0x5a4628449f867a) (w 0x129616984bc82d3 0x2aba258c2c50c7d 0x12ce28f8c69166e 0x91225bc0f10551))) (q (q (w 0x293209ec243027a 0x19bc12c80ab074a 0x12ee02780550cd2 0x130e61983770571) (w 0x2822038c4c700e1 0x87c05244d18c36 0x4ae0a1812a814b 0x80a26ac6190f71)) (q (w 0x11cc1ab4203851e 0xd5e27d8a1a851f 0xd8a12bc58f04ad 0x18a4070436385de) (w 0xde6162837881c3 0x1ec210ac0a90429 0x137a26cc6110b96 0x16ac2cb889303a2))))))))) (q (q (q (q (q (q (q (q (w 0x144431285b483a3 0x139e036875889c3 0x3ec07c80d50599 0x13b61ba8c1a81f3) (w 0x13c100899f14a9 0x1ab418b80f900aa 0x1406218842f0272 0x13c31e82cd1805)) (q (w 0x1d1a28ec0f900aa 0x32290c74500da 0x92c121452781d2 0x24dc485424d849a) (w 0x11a297c61f0a3e 0x292a29bc5ad08c6 0xbfc47c45418c3a 0xc3ad42ff88ca))) (q (q (w 0x2a74562454380da 0x15362cc858f0632 0xc02038c0710e45 0xa3c24e430188be) (w 0x127626687ee88bf 0x19922acc0ef0821 0xf0c1df83a3074a 0x15be44a881a8ab7)) (q (w 0x2e8c1b88295091d 0x1a1435286e705da 0x5cc33a867b0cfa 0x93c59f8c0f114e) (w 0x69441c8bc304d6 0x25dc22e80d50ade 0x10e4142895d106a 0xcb44a342ed8272)))) (q (q (q (w 0x117616283c3149a 0x12522b7c2cd0d4d 0x147418b457188ca 0xcf619e81ba8ae7) (w 0x124e24983e909b5 0x8822bcc2830c6d 0xb7406b45b98b06 0xd0206bc877149a)) (q (w 0xfc0bd41b98372 0xd0602a830e82f7 0x11aa2e8c0d516a9 0x2c6c23d446b863a) (w 0x179610c813c8ba7 0x159c2b581a705f9 0xbf64a383c0834f 0x1ea1b0c36117f1))) (q (q (w 0x22419b839506b2 0x16e039805b0122 0x1c7a039c2750e3d 0x3444fe4359961e) (w 0x129c27f8a2c8bf7 0x85c14482528bfb 0x187441e42178b82 0x139e00184e684a7)) (q (w 0x2bb230ac1391359 0x259a310c791147e 0x23f42b5462588e6 0x3a417a4627860e) (w 0x9d613a880485eb 0x73a235c46d08d5 0x71c29f816f10e6 0x225410046458516))))) (q (q (q (q (w 0x73e4bb81ce8c9b 0xa2c0e3853f02de 0xc036875c8a7f 0x9340e28c868c9f) (w 0x3072126c2450486 0x8443d78245038a 0x1db40368760838b 0x198e15e8ac08ca3)) (q (w 0x1d6a332cb0b0e49 0x1c7a335c76700da 0x150c3b3467d939a 0x9ee13d87628a87) (w 0x2862273c4e70ec9 0x95e24c82570966 0xe5224cc2650f29 0x1004021467f86b6))) (q (q (w 0x27440c946858c32 0xcde19b867e8327 0xe7233fc06d0e49 0x8e22a4c54905de) (w 0x27b2344c21d0182 0xff41e7468b8446 0x21c4398468d875a 0x1c441be860311ee)) (q (w 0x1c4c320850904ba 0x24543868a43080e 0x22f438c46418e1e 0x190628485a70c82) (w 0x190234ec47707a9 0x190628485a7118a 0x190438783d30cc9 0x190627c8c2c87a7)))) (q (q (q (w 0x8b4002c0370009 0x8441428ab310fa 0xf4e33f83d28d3f 0xf4c28487370e11) (w 0x90c002824087a7 0x149c4f440058422 0x149c07189e88a4f 0x1a9605f800c8a4f)) (q (w 0x41a353c94b0e3d 0x39c22888ff0d4a 0x1c7a352c3ad0286 0x180c23d4235846a) (w 0x1ae62df82b88d67 0x1b1e52184010e4d 0xf4a368c5090b69 0x15663638a430ab2))) (q (q (w 0x15642d386190da1 0x1d2420087468ab3 0x154c239885a8b4f 0x156420387268d8f) (w 0x13b418b45599486 0x1404445451d8a3a 0x140614281950272 0x1cb2368c71b0e49)) (q (w 0x1b441fe87230a02 0x156428485050e62 0x24543908a4307a6 0x2e121e9c509105e) (w 0x140612881bf0392 0x119e2338b1b12f5 0x1d3c282c8c71115 0x156626d87028a13)))))) (q (q (q (q (q (w 0x31d2368c9d3010d 0xa7c09980fb00ae 0x18642d946d38562 0x14640ab8a4e8b67) (w 0x15e613f85788a33 0x11be1d9846f0e01 0xf3a30cc9cb0e3d 0x260c2b546d585a6)) (q (w 0x1b760738a688db7 0x1b7e1cf89790f5d 0x22ea370c9450e3d 0x2cc2c485870956) (w 0xe9e23083a68957 0x17e2129c38d04a5 0xf6a0e9c54f03a6 0x1c7a1edc31d08da))) (q (q (w 0x1b0c0d8421d843a 0x6c615482ad0382 0x46a29dc53b0db5 0x1334434411b8c3e) (w 0x13c22a7caf90f22 0x57c38f44f18356 0x8ce119871e82bf 0x1c7a11bc2370e3d)) (q (w 0x8e438f40c7818e 0x8ee11d871e8473 0x1c7a05ec0bd0e3d 0x30c38f40c18182) (w 0x326064871e8187 0x1c7a0b1c1630e3d 0x9c438f421b8436 0x5960b2871e84e3)))) (q (q (q (w 0x1c7a118c2310e3d 0x211c38f427984f2 0x28e11180a28db7 0x1c7a366c6cd0e3d) (w 0x224438f401f803e 0x6be0d7871e8dc7 0x1c7a373c8610e3d 0x247438f46eb922e)) (q (w 0x26004871e8ddb 0x1c7a377c7db0e3d 0x205c38f46f39316 0x1c063f8871e8def) (w 0x1c7a383c7cf0e3d 0x207438f470b8f6e 0x1cce3ff871e8e37 0x1c7a39ccad70e3d))) (q (q (w 0x2d6438f473b96ca 0x1cfe5d3871e8e7b 0x2e6a3a0cbdd0e3d 0x88c64947438446) (w 0x9ce139871e8ea7 0x1c7a3bec8230e3d 0x2c0438f478d94b2 0x1e4e551871e8f1f)) (q (w 0x1c7a3cac9930e3d 0x155c38f407d80fa 0x95611182548aaf 0x1c7a168c22305a1) (w 0x38438f42918522 0x1986330871e81c3 0x1c7a35bc2230d6d 0x5ac38f4799902a))))) (q (q (q (q (w 0x1e111800682d7 0x1c7a0b4c1690e3d 0x2bfc38f422393ba 0x9d613a871e8f3f) (w 0x1c7a344c6890e3d 0x190438f45fd8bfa 0xb3c41f8b2e8c83 0xf042c588ba859f)) (q (w 0x5600a80130e3f 0x1e8e3af83d30eb5 0xa623d2cbd915d5 0x86c2d142998b56) (w 0xeb436a45a38b9a 0x16b44e145cd87f6 0x1e9e30d8c728dab 0x16b42e5846d0bed))) (q (q (w 0x166c5dc82388bef 0x202c485852f0672 0x2daa19cc0730c3e 0x14be2a08a311526) (w 0x119451883fb07a9 0x16562ca82368a83 0x212222fc46308bd 0x99c12847ab8c3e)) (q (w 0x201206dc0db191a 0x1eb630f88490f66 0xb22dbc5950b6d 0x2b443d485b70b26) (w 0x29c44e402d818e 0x7240e688748b27 0x16de10e8234839b 0x3823d8c94717d1)))) (q (q (q (w 0x127443740e18296 0x113406c8bb7112e 0x1b9a3dbc0af093b 0xf822bac5d90aea) (w 0x112c29a82e911b2 0xeb4053892c85d3 0xd431e43e187f6 0x18f628a897e8897)) (q (w 0x15a2359c5a50d65 0x99c0f382290356 0x1efe13289208f73 0x79c2b481ad054d) (w 0x1f360d188668ad3 0x1c7a3e7c36f0acd 0x12f425f82bd02aa 0x1cc11a44bd8166))) (q (q (w 0x1f5605980048e3f 0x8661d282190b19 0x14cc29d8b691849 0xafc1ba83068a77) (w 0x115e22b82a886eb 0xfbc24a854d0315 0x6fc612418b8b32 0x305461943ef9306)) (q (w 0xd840974347868e 0x21d401b87ae86c3 0xf0c19180308a9b 0x160c58483e68063) (w 0xdf41d043238a66 0x307c4ed80588743 0xb9431886ad0c86 0xa942b542e5815a))))))) (q (q (q (q (q (q (w 0x11744a7834d13e2 0xd3627c837d060e 0x257c1a680b305c9 0xc1c01a851709f2) (w 0xb3a1a6c4f906fa 0xd417242cf816a 0x257c4a48431060e 0x21042f142e586fa)) (q (w 0x44a1f3c5bd0b02 0xd141ab4113835a 0x1f0c3594345861e 0xf4c301846b13ca) (w 0x10fc416446b8b52 0x1636001872e887f 0x1ec22ccc0030e49 0x12ac0ac8c2f1352))) (q (q (w 0x2e643874159858a 0x58c11d4643971e 0x8740b1800c8d5b 0x1f0e38582350476) (w 0x19923ebc0030cc9 0x1f5c39787db91c6 0xb0c0ac47df8e4a 0xf7c1628c05114a)) (q (w 0x9420acc2110946 0x187412b47e78a9a 0x1fa60a0805a84af 0x171431787430bc1) (w 0x14cc61287a08c5f 0xc1c008844a8e87 0x35412c444b861e 0xcc09e425981a2)))) (q (q (q (w 0x19cc12c83ed1762 0x844019c7d10cd2 0xc6418e8442827b 0xc7620887e28633) (w 0x136c298897d0cf1 0x16f43d045f98bf2 0x2e541e582d88ce7 0x21b411d84c1003e)) (q (w 0x59403e87410dd6 0xe04620401f8a1e 0xe064a1857a80fb 0x15ee06180730d59) (w 0x1f8e05e821d0e3d 0x261a2bdc57b001a 0x1fb603986ef067e 0x1c9c0a884030f89))) (q (q (w 0x546392857b01d2 0x15ee05e821d046d 0x9d23e2c14317a9 0x2aec56342758c3e) (w 0x1fb407e8319063e 0x1df4642878f0dde 0x2d8207ec5ad0e76 0x3f23bec14d0266)) (q (w 0x3f6392815108fa 0x2c4a13ac14304e9 0x1cc356800d01d2 0xf9c204478f8fc6) (w 0xb144758a4d1292 0x8cc62f8a9a8813 0x1cc1ac81651002 0x1ca421884088fdb))))) (q (q (q (q (w 0x10b439887230e5a 0x61c0bc85128813 0x17c54d815f0db6 0x1fb45ae84088db7) (w 0x29c061800d005e 0x1f8c039842d0f1e 0x1df4204c1430e76 0x16e103805a8efb)) (q (w 0x14ac375849f0375 0x1cc54d86db02be 0x1d744868b848377 0x1084378449f8ec2) (w 0xe7424f83c30ab6 0x1ec097855d008a 0x5f40c18487088a 0xd6410d8b5d0466))) (q (q (w 0x784157880103de 0x170c02d8b5f0376 0x30c006802f01d2 0x1f8c3be878f014e) (w 0x16c423e873b00e6 0x1c9407e82750812 0x1344397404582a2 0x16da022c0450e4a)) (q (w 0x30c356405b817a 0x3f62cd823480f7 0x34400821d04c1 0x1ab409587c71536) (w 0x1cc11d80fd02be 0x12bc28a898681fb 0x17c14881550462 0x131c25188a102da)))) (q (q (q (w 0x1c2c40484f5008a 0x50c366412b81fa 0x4ac07e80c70eb2 0x9bc13a88108257) (w 0x1d5c09587610287 0x11431a80fd018e 0x18d40a187568257 0x50e07e80c7008a)) (q (w 0x213c30780ff04e5 0xa7c09581430ec2 0x11403680fd018e 0x1e2c037803881ff) (w 0x50e03680448257 0x3fc02281290f45 0x1160a180fd018e 0x10141e980e30769))) (q (q (w 0x6742cb82f881c7 0x92c4dc40fd88e6 0x17142d6888681ff 0x54614588268287) (w 0x5f6213833f063d 0x1c9a010c0170041 0x1f5c392418391ee 0x8c618984548377)) (q (w 0x1f8211ac61d087d 0x94109424b8b8a 0x1aac409867115de 0xc1c01a89b7165a) (w 0x70c21784311292 0xdf42b681e70ace 0x142a6855a8427 0x98622e8160800b)))))) (q (q (q (q (q (w 0x146c15482270781 0x1a0436c8c63096a 0x257c27689f10d56 0x89e1088433058a) (w 0x9ce2d680e70649 0x80a13ac5a9157d 0x1bdc3914203843e 0xa462e7846e843f)) (q (w 0x1c2157c4751511 0x16ac363407180da 0xc4e2d683da85f3 0x2a52192ca2f0fb5) (w 0x17140eb433f87a6 0xd66303855683af 0x1a921cec4fb0961 0x70c1f743b587fe))) (q (q (w 0xf6e2ed85748387 0x521a2c4fb0689 0x163c0c540158162 0xaac23882a88163) (w 0xfbe0b284c08317 0x260c02e44098a1a 0xf643ef827a80bb 0x1086170826084f7)) (q (w 0x24a213c2590499 0x24e03581fd00c6 0x10fe14d85550531 0x123c246844f1659) (w 0x1c5c3d3874c88bb 0x40ae446f87a6 0x18ec31b80df0cd2 0x8b4648826504ce)))) (q (q (q (w 0x1f5412181710456 0xe9a06fc2110482 0x14d43e7415d8802 0x129c28184be82e3) (w 0x1a2c001866a8483 0x10dc18f424387b2 0x10de1338c12874f 0x1cda238c5410e99)) (q (w 0x143c12e44738a1e 0x127e5118a3684bb 0xfc20b3c50302cd 0x1a7c0b2436186c2) (w 0x26d414344af82aa 0xb5c37144b19052 0x146e0b2823689a3 0x28da2aac1650e71))) (q (q (w 0x127a2abc5a917ea 0x10451b449f875a 0x87428d403d807a 0x143c2aa40098012) (w 0x6445c5818c8a37 0x6c00c88028aab 0x6142bd800c8033 0x2b9a00dc05f00ca)) (q (w 0xccc0e941858b5a 0x148c12585dd0dce 0x61439041d38b8a 0xe644b241858592) (w 0x2902199c477019e 0x128c0b08bef0586 0x148e163879a8733 0xfc0cf815f0321))))) (q (q (q (q (w 0xf40c3403f82ea 0x178433e81750792 0x3242cd821b001a 0x1a243a0823b0466) (w 0x199a01ec20900e6 0x15622adc50702ee 0x1184492455985f2 0x128442085768abb)) (q (w 0x141c2a5855b03e6 0x15d631a87448a97 0x118c2d682f90ba5 0x24e41318ba485f3) (w 0x266a2c7c0b31016 0xf0c1d182c30226 0x23bc2518c0502c2 0x2cc2c7874b1112))) (q (q (w 0x30122c7c4f50ac2 0x2a3a2dbc5151822 0x59426245c3962a 0x14dc56244c58a1a) (w 0x7422e7c5ad08c6 0x7462a383c5111e 0x1bdc1e88a85074d 0xfe01f8188874f)) (q (w 0xbfc18088fb063d 0x52e1fd814b05ff 0x22217fc3fb05fd 0x1f940f08091066e) (w 0x227a180c53115ea 0xa5453243378c72 0x96e12d8744878b 0x128c1dd87bf04d9)))) (q (q (q (w 0x27c429a8171068e 0x123c20d8077132a 0x27e4276837d110a 0x133443b40778422) (w 0xa845c2887501be 0x8444fc837d054a 0x2bc403b872c854b 0xb0c13045358e56)) (q (w 0x37c25182c5059e 0x9863ea821113f2 0x99413085010f01 0x15343ea81a10dd2) (w 0x2d6c13e87bd10ea 0x39c23b85350266 0x2bc42d683d901de 0x112a161c7230b8a))) (q (q (w 0x30aa167c0ad0776 0xb0c3904501834a 0xe8c1d0830e8587 0x200c1e183c10026) (w 0x1c9a05ac0b50032 0x23b40e242c38586 0x2b4067827f0546 0x219c37481070faa)) (q (w 0xdf409982a5152e 0x1d9c3b48077016a 0x96c10880ef0072 0x1e94156407795e2) (w 0x7a44ed807d0fba 0x27e41be81190276 0x1d6c3ae875505d2 0x96c10880ef00ee)))))))) (q (q (q (q (q (q (q (w 0xb0c207872715e2 0x59428940778b62 0x26b2083c187031e 0x145413681df04fe) (w 0xd441a382c50ace 0x106c216862d13e2 0x13b44428111091e 0x63e1be80390b62)) (q (w 0x16c00687e90de9 0x2d6c3de827900f6 0x17142d680e708ee 0x1ef40fe807880b7) (w 0x39c23b805b16b6 0x179c1c1818f0266 0x1cb42e285ad15e2 0x16e57880390e4a))) (q (q (w 0x1c2c3de81fd0fd1 0x19c0a0810316b6 0x2bc42e283830df6 0x16b44ea80e70eba) (w 0x50603b805b0bce 0x111c0d6827f1421 0x2adc45c832b055a 0x4ec0f489db00fa)) (q (w 0x5043aa81190336 0x16c3ad875d06fa 0x1c8403b80ef15e2 0xe5c180405b8e4e) (w 0xcda03bc60116b6 0x109c334411992ba 0x179c0c7413b8fa2 0x1cb402d818315e2)))) (q (q (q (w 0x204c1a587ca8283 0x159c60b832d04da 0x9fc14186010a62 0x66e20d844504fa) (w 0xb740b882950c59 0x33c2f183f10a2a 0x2c1c22b81b504c6 0x179c1ec85ad0336)) (q (w 0x106c222842d06fa 0x6b62e28139110a 0x1d5417182e90789 0x4e4442841b035a) (w 0x1c3c3ad875d111a 0x16c20b8af10282 0x16e39387210b62 0x1ca20a0c95f0731))) (q (q (w 0x6b60418561044e 0x37a0a0c2c50281 0x8443bc89f912c6 0x7164b187d4836b) (w 0x181416482630dd2 0x10c41cc872a83d3 0x2272113c2c50ac2 0xb144af8227038a)) (q (w 0xe40f48605036a 0x3bc02d8665036b 0x71430c8664838b 0x6d20e2c49100b6) (w 0x1d920d6c1ad0272 0x1d9c09c81590106 0xe402d81ad0e22 0x74c18f41ad838a))))) (q (q (q (q (w 0x18142d683e90626 0x13b40a084e6836b 0x1c443b381390106 0x16c2b081ad036a) (w 0x71401c85b1082e 0x50636185fa8107 0x30e2041c4910105 0x20c39141ad883a)) (q (w 0x284c19986188107 0xc841ba831f05ba 0x22243a5895f0732 0x158430283e9030a) (w 0x1d3427a825b00b6 0x16e39380830e8a 0x181c086828f1085 0x53c39640838806))) (q (q (w 0x4340ee845f04fa 0x16c33284030c0e 0x2d41b3414f8e42 0x200c374849902b2) (w 0x27e45cc87090e5a 0x53c3958af10422 0x280c0dc414f8e42 0x32640f085df011e)) (q (w 0xaa415386e70266 0x9f457a81db06b6 0x171408681dd02a6 0x1ca2047c7090c0e) (w 0x177c28a816106b2 0x4362d686070b8a 0x1cac041808f04c6 0x20e0a7805b0376)))) (q (q (q (w 0x318c34180ab05ed 0x23e14182a1071e 0x54c0ed86e70219 0x20c290874d03ba) (w 0x20e391814f00b6 0x184423d89bb1635 0x16c04185ad08c6 0xc7a02dc05b0fbe)) (q (w 0x25b402d40838176 0x1e5c108813a80b7 0x14c48d40bb914a 0x4c008880280a7) (w 0x19fa008c0191292 0x3d202dc72300b6 0x79c5ff410d8c9a 0x2c1c59186e904fe))) (q (q (w 0x4e444a81110422 0x53e1658b4a8277 0x54e1a682130739 0x35c1a682e50739) (w 0xb1407384771292 0x1cb439480b506fa 0x56639385ab0e42 0xd40568c590fa9)) (q (w 0xb1443b80d71292 0x2b621983d90022 0x5620c2c59d04e5 0xc3a0acc50309d2) (w 0x441be82c502a6 0x1c3438c87130e2a 0x13a4281815902a7 0x8840f2826c82b3)))))) (q (q (q (q (q (w 0xe7c3dc8b850ace 0xa64124825f0a62 0x1ef40cf8133025a 0x16ac2f3864b031e) (w 0x10fc25384a90422 0x39c23b872106fa 0x1cb4384805b02b2 0x844056412d9096)) (q (w 0x39c2d5872906fa 0x2d7402d847702a6 0x1c9c096872d0e42 0x4b6007869c815b) (w 0x293404784770dbd 0x1e5c0d485ab0932 0x4b409e80b31006 0x131c2d880ef082e))) (q (q (w 0x33c06b415380b6 0x1d241be8477049a 0x4b409e81530e9e 0x105c40182110f2e) (w 0x16c405680ef0166 0x19fc02d85ab098e 0x16c30382f8815b 0x2b32056c665015a)) (q (w 0x18140a1412d8966 0x50e056805b0a8e 0xe2c0be896b02b5 0x1bf4105857d0aee) (w 0xb1427d854b13b6 0x216c09684450eca 0x1b43b18605160a 0x16c28385470b56)))) (q (q (q (w 0x50c2908143015a 0x7440ce8c82825b 0x18442318a630b2e 0x141c09687df09b2) (w 0x2b64b6805b015a 0x4b6008837d027d 0x1c0c125846d0885 0x4fe30485eb03ae)) (q (w 0x1c62056c0ad0cc9 0x3f418f414389fa 0x3f62a386130bee 0x12fc51585d70475) (w 0xc7a0a9c4a702ca 0xfa430281d30bee 0x259c3ca41598a8e 0x54c0ce8a2b10da))) (q (q (w 0x54e253850302ca 0x1454473827103bd 0xb1443b84b505ba 0xde4216842f0742) (w 0x16c40aa815f02fe 0x2b40a98b5d0e52 0xb14313415b80b6 0x86c119417d86fa)) (q (w 0x61c0f0817c82ff 0x34373807a82fb 0x15ec0be817902ee 0x6c5ae85ab02b6) (w 0x16c05681530e52 0x167426b827282b7 0x1c9c02d872d02b6 0x5e437987c282b7))))) (q (q (q (q (w 0xb740c284dd09c6 0x2b42d5837d10ee 0x54c394872d00b6 0x56c393805b015a) (w 0x1c5409c818e82a7 0x23dc0c7415b8ef6 0x6162f384e902fb 0x4e44af89f10a39)) (q (w 0x6140c7c719058a 0x140c27485e702b6 0x67a0c2c7270e42 0x11b41d985a3087e) (w 0x192c0ce886d063e 0x6d62d584a702ca 0x56c0c785e702f9 0x1c9c3908b5d0bce))) (q (q (w 0x2b40a98185036a 0x204155415380b6 0xc5c35580f918c6 0x2061bd813906e6) (w 0x54c05685ab02b1 0x16a0a9c67f00b6 0x1a9a09fc153027e 0x1bbc2168729058a)) (q (w 0x54c09f8b5d00e6 0x235c07e40ad815a 0x82430985470a0e 0x199402d8153015a) (w 0x118c30385d2815b 0x2b4233805a81fb 0xd4c22c40ad8e46 0xf0a09fc3510a8a)))) (q (q (q (w 0x6620a9c22d0cc6 0x1bac51541598a02 0x5f610d842882b7 0xcec37482630935) (w 0x110454283cf014e 0x63e3da80ac830b 0x3d413e80a9066d 0x1b5429880cf0d36)) (q (w 0xa5419682dd0ace 0xeb408b8055009e 0x10d20ccc5ad015a 0x191c36080591812) (w 0x1c5c0cd854d113e 0x17141c18011076e 0x123c442841b015a 0x79c2bc41b586fa))) (q (q (w 0x299421a8c330d76 0x6d41c781990232 0xedc442848f0836 0x442e285ad015a) (w 0x666396818306fa 0x8444fc814114a9 0x2bc40cc41418272 0x1da0ccc4770e4e)) (q (w 0x1de1be827d18ea 0x1af416e82950869 0x1ebc067820107f2 0x106c02b86f900ee) (w 0xedc0db888b022e 0x441be80ad075a 0x17143a787490e9a 0x1c3446385ad15e2))))))) (q (q (q (q (w 0x194c0c781990e92 0x1de0c785e70332 0x14540ef86f3020d 0x14c45c2856703c2) (w 0x10b41be8af10b62 0xa542668b3e8333 0x5c42b38a6504d6 0x98c0f281df0a2a)) (q (w 0x66c15484570556 0x2214247842d0836 0x2b42e283b70b62 0x1c5c0c1817186fa) (w 0x17920cdc5ad0e32 0x1a0c31c86770402 0x18042988c1718c6 0x6d613e827f0506))) (q (q (w 0x18e40f283d70d0d 0x25745838bd708ae 0x45c0278055036a 0xeb42d6837d02e2) (w 0x5c609c85c5015a 0x1cb20dbc0571819 0x63c03b819b02e2 0x5c6393847715e2)) (q (w 0x201c347887303d5 0x257437381a107ba 0x1a6c13e829b0f7a 0x45c02680570332) (w 0x16b4442888b088a 0x1dc05685c5075a 0x1d243a7837d0e9a 0x2bc40c781710e1a)))) (q (q (q (w 0x5c43a4870d118e 0xaf44574077831e 0x16b424941719356 0x1ba41328140831f) (w 0x2cca0a0c139112a 0x16b405680b706be 0x2b41fd83ad0b9e 0x41a03bc96d00ee)) (q (w 0x10617d8bdf0082 0x2de16e86f702e1 0x149c54384db14a5 0x462083c3ad07fe) (w 0xdf409c838f036a 0x4dc53b41718022 0x1cb40b887208333 0x1c242e284c70b5a))) (w 0x1c9c03b80ad020e 0x21d42a6812c82e3 0x19b92ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14295179351),(2,27808467073966002502279192),(3,83572884037685),(4,972894627433701428),(5,122106193677446371126640672),(8,508963939007504389),(10,382835107062423557),(12,4630945797),(13,128103373414452),(14,572013783833829441),(15,136904567128116),(16,3099219650765100589062),(18,122105234316143551899140102),(20,8560320698774942032005),(22,9445854480808056922164),(24,27808430162463454560198676),(25,30831298131822894605606916),(28,66527433515093),(30,77380144754370826011443252),(31,8560127016499953066036),(32,74962256289203566765539380),(33,1153045214363582679),(34,12953264180),(35,9076798002144061571207),(36,9408924972111030304974),(37,628947897750361596845895303334),(41,508963937061052421),(45,140203169316985),(46,38387896282753508818911248),(48,8818588598565124472968),(52,77078207947412309178630166),(54,712789),(55,1144040757646008425),(56,8121016407),(57,12953559092),(59,9408920467961177366649),(60,79171347292193),(61,103364361756724),(62,508966138500620305),(64,240187571588616422324382670865),(65,9445881518898026217662),(66,4538191810746502094868),(67,8523595835),(69,594278926303732231058777817224),(71,25692072027300767725879321),(73,936843840987472005),(77,15101075609),(79,572013784035156033),(80,1121518367771648213),(81,12013756469),(82,118210050556051),(85,1824004580007124998),(86,17114497145),(88,5192918373956085552022920720220375),(90,508963938202198021),(91,4462662491402902508951421315719220),(92,140204444410009),(93,3689731655898165878788),(94,84122639949876),(96,117107988783156),(97,84122639835188),(99,117108257234996),(100,117107988668468),(101,136905372664001),(105,1085494519158989007),(107,4990022472861050969603798968434708),(109,16949685348168987959449474318762917894),(110,1787958190802116614),(111,2089335803179020490696668783951896),(112,132506252222516),(113,136903627317395),(114,15301812329),(123,103914653884478),(124,1842018978986401800),(126,1148553160010948814),(127,69826370838587),(128,8560329651540653170750),(131,9408879931166014742681),(134,1787958191271911444),(135,216060074876946),(136,62126769430560),(137,468429891147636781),(139,4990022472863264538348699038982152),(140,279794096210699653365389901828),(141,132505916678317),(143,7822068051780827291668),(144,7674638251220450508936),(148,991319),(149,9372063008604333727829),(150,279805884713378591826023432198),(152,69825297104934),(154,35735805788177),(157,34155954870277360362889241),(158,3763586197732286734340),(159,38085258954464577559642158),(160,3800466164085707448340),(161,1080947481573662744),(165,9445818456958974992577),(167,4169432590551519764557),(168,69827176570927),(169,584377824689260301902013677588),(172,311995045891603033039141576750),(173,70126147101300737210228788),(174,9187564039927376830671),(175,11611185204),(176,59380540940373),(177,11074052148),(178,15369281588),(179,127008962683013),(180,1031448572636536884),(181,70126147164364874680680500),(184,5172608727858070161805942603972661),(189,126455515504777),(190,9076816018191838306356),(191,103366643712052),(192,140204444451004),(193,123155503390753),(194,9224344931486370734133),(197,292768062787231766),(199,1148550411030552789),(201,314470925711986937148620578848),(202,572019281593229374),(204,53327991832593),(205,34155991786301098239107097),(206,9408884439714182652111),(211,279807698175818434919547650064),(214,53882311630898),(215,140749368041524),(216,222852783929048800919285923860),(219,33851730937318614220554249),(222,8412728726289265606860),(225,572014334193311791),(227,3355828239),(229,8523726907),(230,7449518127),(231,4685968424769251753998),(236,106115691421839),(239,74962256316235061543829692),(248,1842001386330562566),(250,869299194305134737),(251,77380144655278989490118816),(255,16174760113),(256,218254736023556),(257,12953542803),(258,9445818460806795600017),(262,9445818439365111021713),(266,29139474259987),(267,69823015378970),(268,67076786659347),(269,12550823988),(270,12013690932),(271,81922609545268),(273,137999716352052),(274,30829859164184106292781062),(280,12913153249393488019533),(281,103366039732276),(282,132506252320956),(283,97867541938228),(284,846774597487591476),(285,103365100077108),(286,1153027620231159968),(287,9261238420729274294334),(288,129757876101284),(289,684613670659612725),(294,288263914612105238),(296,3763397025106856566790),(297,1085491220154351821),(298,864796144500572213),(299,1085494519159070932),(300,213856689512452),(302,136904567349461),(304,2109625640422907873402265429803014),(309,274751466596843564),(311,572019281996030039),(312,12685107252),(314,16712081623),(315,5192928283521803164900275335512086),(316,12684992564),(317,8120959063),(320,1819524072808636460),(323,4685981958661636407358),(326,53881573187643),(328,120960977658043),(331,972894631326482628),(332,1148548762367148222),(334,1148555360443424943),(343,118761685901447),(348,3542202753600629358668),(352,69826370871318),(358,1842018978516606982),(359,123616502397244664659222549),(360,684603224292237336),(361,1031444175731146949),(367,8892357548363804909632),(373,60480119693319),(374,4685941425165075750937),(376,9076798001593970188423),(377,50583239565331),(378,8523368657784918974599),(382,25692551701197325070286852),(383,9445818456958974992544),(385,77378188899537875133767748),(388,109406776229896),(392,10805780496),(394,191321466445903),(395,224306412503116),(396,123160135106767),(397,123709488152729),(398,77078208523939590459523224),(401,609131789255338256202973634643),(402,2040033),(403,468429892288651341),(407,9371972879436846129237),(408,1044961022799651021),(410,83021651492929),(412,8892362084403857621044),(414,71334445664062866655125668),(415,77380661420850671200747726),(416,468418346275250181),(418,4464566976134622248968),(420,4169396558455429054545),(423,136905708314817),(426,75264524646615216929054933),(427,544991085953859592),(428,1148553160279466036),(432,69521425955105634350530710),(433,70126220951342823417462991),(434,117108257235078),(440,1837530776884428881),(444,468429892758446116),(448,633898146602546530435076145214),(452,8523409190731657134287),(455,2147688455),(456,9445818460806594298001),(460,277330004671719354166206365764),(461,131956429430928),(462,544994935318478933),(467,68010047306144916779876404),(468,122602459422742),(469,27204004159657834113449988),(471,8449613206687674122437),(472,29140346839060),(474,1040449725718339737),(483,17114800357),(489,2040039),(490,1040453574210543748),(493,72846340916441489759248436),(494,218254735982601),(495,468430992672440327),(496,123709488275477),(497,14967038156),(498,2555823798538430366061444473651232),(499,8117414136789093621828),(500,140203907539151),(501,4169459613796068098093),(502,3557081110),(503,1044961022799544372),(504,999917878962077846),(505,8523395679932775022742),(506,9076770979996205965462),(507,110621398517234025747955790),(516,1085493419445878836),(518,1026904286045216792),(521,132505916678318),(527,98531291680774055686422596),(528,31133566480224592909615108),(539,508942496181952557),(540,572010483352567833),(543,140203236507823),(549,15089905070640688439314),(552,1040450275608510599),(553,8892402629997059768496),(555,35738289020960),(558,15053115174631689027616),(564,53327991848977),(565,77078208559968388015382740),(567,136896043286552),(568,8302003224200056979520),(569,136904567349401),(572,140203907522765),(584,15436030057),(588,382841706414252057),(590,572010484828676100),(591,74357424381469331945603206),(594,71335183677961896652873934),(597,454917993894682649),(599,69217091170486281784795160),(600,534855082268683806469490794558),(601,1085494519159038164),(603,2398355985746165424149),(604,16174817433),(605,1319610221861216265),(606,71335183677961887726084121),(609,279805884492008676086373818416),(610,1085497267937902644),(613,17114587340),(616,8449577176787116400692),(617,3837386691973973835783),(618,1121522216397873300),(621,14832804046),(624,136905708413121),(626,140204444328124),(630,53332018831392),(632,38387859393793699971702821),(640,508963937866719277),(642,864753257372418073),(644,8855301899841528397849),(645,136905372770516),(652,508963389520125997),(653,1121522215592075316),(656,117661972824128),(657,30226281747630826018979846),(663,1085491219684565180),(667,9408852906269715611783),(669,4685981958661636489263),(671,69825900986415),(672,127008694264021),(673,126458199482470),(676,8892375605649576943782),(678,4161183751),(679,38387195238944507204976679),(682,1044961568394117254),(683,5050854846393859012713111079411813),(684,9445881510652293062849),(685,1108018014988288175),(686,77380144799410672119767247),(692,4169459613796336648237),(695,252565763055637102942576877574),(696,9445746396616225120464),(697,3320796782122099802137),(698,123709285892160),(701,90170222338100),(710,16644743255),(711,42540184470583438174978803705401745433),(713,81920395018325),(714,135800693096500),(716,14363041913),(723,9187455935386055524416),(729,1121531562716569816),(731,77379369513676589809180697),(732,67626475364429),(737,9445818460808205009060),(742,69219305198682468769243342),(744,1677885447),(764,348491517940625600189223279344968610414672),(766,1085494519158644788),(767,1121528811251826740),(773,17114800369),(774,140204444549345),(778,851233660249554969),(784,38387564160312983222321196),(786,140202699579596),(791,5192928282312656551874643172507701),(792,216055242866692),(793,218254266122244),(794,1843393),(795,213858904293420),(796,222652312633348),(797,3318039),(798,8744328710220390654032),(799,3984965149814021595204),(800,6936484734004196188212),(801,116558433525781),(802,572014334193319983),(804,3350793),(805,127558718603437),(807,131949516423255),(808,139652339761278),(810,508960090515578897),(811,3186967),(814,140753327587507),(815,468427692124086289),(816,1153058958325694516),(818,1753300),(822,3252517),(825,1130473333042503742),(827,3252519),(828,140204444582108),(831,1753173),(833,217707194990636),(834,136904298946775),(835,222105241501740),(836,959370085729984564),(838,1121517267924459716),(841,3350833),(843,288263915149049900),(847,38386567995586860351258648),(848,3252551),(849,3285319),(851,56823350899569048402034740),(852,220458121805900),(853,222657145061452),(855,14757823148216879308818),(856,218259904036963),(857,140204444467420),(858,3318097),(859,684630166488514613),(860,38387933104204405648506956),(863,432396697558696012),(864,3318109),(865,292763115857379348),(869,3318111),(872,1783495277937262651),(873,7121298999746991693844),(878,972895729965277332),(880,103366039478324),(881,968391031027605556),(883,12685000756),(884,4026966036),(885,124807187562548),(886,124805576818740),(889,131404324462644),(891,117107988676660),(896,1153058958325850164),(899,8302025742199402209332),(909,990910129816936500),(911,106114818670644),(921,135802303709236),(922,972894631594934420),(923,136904768675993),(926,7969961801733610037300),(927,8117526774614707970100),(928,135802303840308),(929,4685981958661636341798),(937,8264825944947502260245),(966,1121523865329606708),(968,69825297276990),(969,9113736533434378256436),(970,9445881505701067653172),(971,46733271146521),(972,117110606028852),(974,1071984270166614182),(975,116009483796532),(976,572024230469492798),(977,116556286443604),(979,16711688345),(980,1153058409375506585),(981,132504104714400),(982,16174817440),(983,4161183766),(984,250089580487348004608691716100),(985,12953575613),(987,4685909891718393831445),(988,34156213156219589218418733),(989,10268893316),(990,17114325164),(992,141303955062848),(994,968380033025605768),(995,12953575596),(996,972883632652992648),(998,32988906004525),(1001,141303955308608),(1002,387356301359226901),(1004,10268852361),(1006,53332488495121),(1007,1843414),(1011,30829896057676102472400935),(1013,1085497268072390820),(1019,69827176415297),(1020,127008022601863),(1024,12953534641),(1025,3557064724),(1033,3320765255823988736044),(1037,19647295310230786880356356),(1042,468429890140667909),(1044,572019281996005438),(1047,17114800360),(1050,69823350833184),(1052,69825498669118),(1053,999920078253867162),(1061,16107118697),(1062,69823350849574),(1064,33854018585810625662386222),(1066,69825297129494),(1068,47833453740057),(1075,4026966052),(1081,57181517258799),(1082,4161183782),(1083,508962288934977606),(1086,69823350874150),(1088,9445858997602831007953),(1090,62128917299232),(1092,1026926273861558336),(1093,62128917282848),(1094,508960090381361177),(1098,29139205824517),(1099,572010484829044761),(1102,55531511914516),(1106,46732801245209),(1111,508963939007643716),(1112,554002134774620228),(1113,141303955308656),(1116,508960088569397265),(1117,382835108740366361),(1119,136905708339393),(1120,62568921720526574835605640),(1124,1031448573777649828),(1125,132507057733838),(1127,1121531562716569753),(1129,68010194893611054185111712),(1136,572024230469492830),(1137,16711950549),(1141,468429892288282644),(1144,77380144848943670346776751),(1146,572019281995743291),(1151,972865490711134341),(1153,140750441906321),(1154,1315106070867517444),(1159,1080981565830127687),(1161,9076843046387410083975),(1167,127008694263961),(1172,116558434312327),(1181,140204444623055),(1188,508963939007627272),(1192,140754200223957),(1193,1153061708849987774),(1196,279807698175908521207222878284),(1198,4160954387),(1200,572010485097603104),(1206,17114521793),(1209,125358352932996),(1210,572019281996062790),(1211,8523227183),(1216,14429642884),(1224,572014334193680471),(1226,3837386691975785865248),(1234,69825297129531),(1240,572024229395554336),(1241,3099363781346339233798),(1248,114912320618564),(1250,314465183056012789434441646124),(1251,50583642480708),(1252,8412688192243149996164),(1256,1824027674583752780),(1257,1783495277937418316),(1258,1004420928631717972),(1259,1121517267924459668),(1260,9408961005855784272044),(1267,56630687997977),(1271,1148554810352271576),(1272,468427692862636064),(1273,130307430326404),(1276,56629211316271),(1278,255033179362054345897000714244),(1279,109408386940996),(1282,84122438541444),(1283,88255422209552704338296836),(1285,53332622385169),(1287,136905708282072),(1290,1126032413833306332),(1292,1153058959735431388),(1294,12684099636),(1295,136905708208321),(1296,136905372664023),(1298,62129319985231),(1300,1126025815689494701),(1301,8560320698774942154901),(1303,16711950551),(1304,123709488275589),(1305,1153058410315260133),(1307,9076770979996407218326),(1308,1819516376227217440),(1309,459414994304573460),(1310,136903627808961),(1316,508963937061117969),(1318,55531042127892),(1320,9224480049372071608498),(1321,990910679573217413),(1323,67076786634805),(1327,1085491220154384529),(1329,9445881521099398504670),(1335,3689610048812018343940),(1337,69823350931504),(1340,16712081624),(1341,1121518367436087446),(1343,1080994217999245484),(1344,69823350931488),(1349,1121518367436087431),(1350,9076838537839242788999),(1351,1085495068914892964),(1358,1130525566757953671),(1367,132506655170724),(1368,69823350849558),(1369,69823350874134),(1370,572004985794371609),(1373,1008928926910283980),(1375,16712122609),(1379,9076798003793396162710),(1383,17114800344),(1384,1153058410315030681),(1389,972885831676248197),(1392,972861642218995745),(1398,4685878361574743728172),(1399,1842018980395655174),(1400,131956831363177),(1421,15101305038),(1426,16712007806),(1428,123709488275604),(1429,75323526479940),(1430,1837521980522930254),(1431,454892702778163205),(1439,4094124070),(1454,131956697145449),(1460,508963937866604583),(1461,123709488275652),(1462,10256777048638680662034),(1464,69826370846742),(1465,382851053470777349),(1467,544991085618315332),(1470,3763342978061292322820),(1474,508967238012510256),(1475,136905774579814),(1479,116551789518869),(1481,30225359338372845508116486),(1482,136905708314840),(1487,9076843046387410722951),(1492,47832916992025),(1493,140754200477925),(1505,572010484829003801),(1511,454910295165779973),(1513,1315079681447600149),(1515,436884902143983641),(1516,1842007985816510510),(1517,572013783833829438),(1523,572019281995948054),(1529,382843355748802585),(1539,8302025743299115614368),(1541,3837377684776531107872),(1543,69826370871355),(1547,508967238012370989),(1551,57180980633668),(1553,83021651255349),(1563,52232909922372),(1567,69827176546369),(1570,141303418191936),(1571,3542180232853445001236),(1573,88255274473445787856699396),(1578,1148550411634647238),(1581,1639370194458222636),(1594,10805051408),(1597,1085493419378966692),(1603,288263915149049893),(1605,288265014862004261),(1608,1819489987679658030),(1612,79169199546393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722844 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ec18f85290949 0x171426d8a510146 0x2d74253819d094e 0xeb42d6817109d2) (w 0x1562051c0ad00ee 0x1dc05181718c12 0x16b407e40a3815a 0x1dc1d683fb0712)) (q (w 0x1c22051c0ad0146 0x3f60568077020e 0x15b42b381e5027d 0x4e4446888506fa) (w 0x1a240af819e820f 0x232052c0c1014a 0x1bfa046c093023a 0x1dca03ec10700fa))) (q (q (w 0x23403e87050cbe 0xc7c1ca81b30856 0x9c01182bd14fe 0x340b3873f05aa) (w 0x1b9c0ef8515014a 0xf642d8843f151a 0x131c1d685ad0bce 0x171407e80a300ee)) (q (w 0x1be203ec0ad09b6 0x11a40f083950242 0x1cfc16a80270046 0x145400680cf0ada) (w 0x2dc0ef80a507f2 0xdf421f8a8d0dce 0x136c03e874f0e92 0x1dc1d685ad0b62)))) (q (q (q (w 0x9e05680fd0146 0x18c03581fd0111 0x3ac1b4800d0736 0xbc409181270f7a) (w 0x16b417783f90aa6 0xeb401385530532 0x1dc0b880ad00ee 0xe241d34027815a)) (q (w 0x18e1d683fb0a6e 0x294410e8b9f0019 0x67426082d30b96 0x2d740b38165094e) (w 0x28c031802709d2 0x2b41d685ad00ee 0x18e10083ec804f 0x11dc056818f004d))) (q (q (w 0x13b40c98720804f 0x2214398872300d7 0x14c173842080ef 0x25640f582c512ea) (w 0x14cc29d8b85182e 0x2cb43958693059e 0x113c391837d09da 0x123c03b829f0e62)) (q (w 0x1cb4029c37d110a 0x1cc203bc419004e 0x129c014407d804e 0x21dc39487c50a06) (w 0x1c8c442837d00d6 0xfe43ec800d05ba 0x20ec0738a8d022a 0x22142478445085a))))) (q (q (q (q (w 0x16bc1d9837d00fa 0xa6384872d00ee 0x1ac41cf85e914ad 0x39c06b83f912b2) (w 0x117421882cf13a6 0x11142d784c706fa 0x70c5ec406b8836 0x1b0c14082a90556)) (q (w 0x2934163890480ef 0xb3c20f88030dd2 0x1ac3914089891e 0xdf424788850686) (w 0x106c029870905de 0x9c1be8885091e 0xa418f807d0e5a 0xf7448282148053))) (q (q (w 0x113c4e987b10cda 0xbf200ac04f002a 0x1ae246836d060a 0x16bc1778ac7063d) (w 0x111420d805307e2 0x33c013888b110a 0x105c3968b8f01ea 0x11f42d8802901de)) (q (w 0x23626482188053 0x107c24783b90111 0x113c1ec837d098e 0x1a840298723110a) (w 0x274c22483170cda 0x1cb40138885089e 0xa6014832100fa 0x78c625858500b9)))) (q (q (q (w 0x324416382c50556 0x6c420f828104ca 0xc5c16780770d86 0x14e24784ed12c2) (w 0x2db42a6808d02e5 0x65c2e08b3f0396 0x1ba40d4826915da 0x1202ec2111006)) (q (w 0x2c4e24005850a 0xb9c269400b8d56 0x8a42c2858907ee 0xab457783bb0346) (w 0x122400582670d86 0xdb435586e5062e 0x2e2768961091a 0x1de4018c870dd1))) (q (q (w 0x22631980971895 0x3ec27680150dd1 0x17200ac06b0166 0x158424782cf00a6) (w 0x1a6433d866f062e 0x113c354865b0d56 0x13b44e986a10892 0x113c1ec800480a7)) (q (w 0xc443d68720800b 0xdfc23f80050e12 0xa403e83d900a6 0x1eac0ec82ba800b) (w 0x82c0a6861f0122 0x1c2437a872100ce 0x1234005836b06fe 0xa42b0807d000a)))))) (q (q (q (q (q (w 0x13b400a8730800b 0x2e3c07d8055009e 0x163918027000a 0x1f12005c38b063d) (w 0x5605383bb1656 0x9840e682250dd1 0xa1401b85f50faa 0x844558869f10fa)) (q (w 0x7342fa4029934a 0x14e03b804f8516 0x2bb403f82bf1291 0xa2c60b856b034e) (w 0x6431840558512 0x2db43ea86590786 0x17617982110a9a 0xc3c16382c50175))) (q (q (w 0x4e4242824d01e6 0x1ae45287970422 0xbcc1e1889d0a45 0x1204043805280ff) (w 0x23621b825080a7 0x85c3d0809d0259 0xdc14285c104ca 0xde1088ab110fa)) (q (w 0x72c14485330335 0x17bc04285f48123 0xa4240805c810b 0xf6409c8731050a) (w 0x14a014c005004e 0x12143848721002a 0x56002807d0052 0x154029c4b90e59)))) (q (q (q (w 0x17b4224844f0906 0x1f400a872100ba 0x1561ec80050052 0x154243837d00a5) (w 0x1c2401480150e42 0x17440d4807e802b 0x2e3c3cb88bb00d6 0x1c8c0028211002a)) (q (w 0x12442578aae800b 0x1c8200ac84b01ca 0x129c2ad84b30826 0xa416f840c8053) (w 0x1f400a884b0922 0x1424885af07b2 0x55455780e4802b 0x212c24880151176))) (q (q (w 0x1639180050422 0x561158c8b0459 0xa61be81930919 0x14e227853d0be9) (w 0x165c2a88331063d 0x1c5a02ac57f0aee 0x147c229406b89e6 0x1acc23688ca80ff)) (q (w 0x42a049c3e90cf2 0x25e32a80e70622 0xa0404ec0e70961 0x14643ec809713a2) (w 0x2e4275873101c6 0x10c420284730e52 0x9d439683d30e56 0x18bc2968254812f))))) (q (q (q (q (w 0x1acc0c086030c4a 0x28e2d483d30cf2 0x1cb404b81830051 0x28c398847d0862) (w 0x1c8c216829f04ea 0x24c05140298e5e 0x3407485568127 0xff423980bf0e52)) (q (w 0x127a04bc3d30e56 0x1cb2003c6b7000e 0x28840038731012e 0xff44eb8a530126) (w 0xf4c2d48029075a 0x1e14f842d0e5e 0x12f2014c475075d 0x24e25384ff0a3e))) (q (q (w 0x25e1428c230961 0x28bc39340a389d6 0x157418f4007800e 0x10e30e82530086) (w 0x152003c0070e5d 0x28da02aca190a3e 0xaf41be898113fe 0xa43a584eb0e92)) (q (w 0x16a41e9874f0e9a 0xeb4529868d0142 0xff450f83fd085a 0x29613a85a9000e) (w 0x2eaa05bc5a91729 0x1c390861b0b52 0xb142db84ac8177 0x1c8c394872b0946)))) (q (q (q (w 0x10b405d85b509d2 0x1c8430d85a907a6 0x2963848007014a 0x1cba02ac5c700a9) (w 0x59c00640a5814a 0x2ee1d685af151a 0x1d42060c5af1519 0x35e05280070c6a)) (q (w 0x3d622d84610b99 0x115207ec2c70681 0x2c4440410785c2 0x16cc2878465092a) (w 0xf4c23e87c10d0a 0x35c21684010b52 0x2da058c007014a 0xe342b841158802))) (q (q (w 0x5743118685063e 0x29406b84010162 0x1c39040a5885a 0x1e052872f0f4e) (w 0x23040cf80750115 0x192c00687c70406 0x81c28184a702ce 0x71c5b481ce8117)) (q (w 0x1c44540a58516 0x2acc06a81188163 0xec18640d7850a 0x10f407a80428077) (w 0x2fc3ec40f587f6 0x2fe07387c90dba 0x1ca4321889d0e45 0x16a430d8bab07fa))))))) (q (q (q (q (q (q (w 0x169c284870c823b 0x69a08ec3d9023a 0x222c39641218396 0x1c08e81830e4e) (w 0x1c6208ec72f0802 0x60c38640b18162 0x11aa058c0b112da 0x16a450f412788ee)) (q (w 0x1412096c11d0e5e 0x4fe396812d000e 0x1ac38b811d012d 0x1c3439783d30e32) (w 0x1ae09f871d025a 0x4b627984f90ef1 0x4fc035847d0161 0xf4c507877080d7))) (q (q (w 0x1d5c3a9889c8163 0x1ddc051876e827f 0x2dc0588a0f0e92 0x47403585a9143e) (w 0x283c3b940a38e5e 0x2b3c05140b18b52 0x1ac08e872f0162 0x42c099848a80d7)) (q (w 0x39c2028a7b088a 0x1f64003872d06fa 0x28e397806b01c6 0x101424780e715c1) (w 0x1c1be80e30fb2 0x422058c72f00d6 0x1d743bd80e70b26 0x101400380a30162)))) (q (q (q (w 0x1ac07187d908e6 0x13cc04b40078e5e 0x1dc43b987490eee 0x1e9c20283d3000e) (w 0x1014567872f00d6 0x283a003c06b0e5e 0x1cbc00384050b52 0x3a41fa400780d6)) (q (w 0x9d4003406b801a 0x5ec0c840078e5e 0x55c43340a38312 0x2de11e82b48163) (w 0x46c20987c703ed 0x3a606c8be681c7 0x1cb4395826f0e61 0x1c39283d3023b))) (q (q (w 0x3a43b8414d8e5e 0x5360a6872681d3 0x2de05b87b31205 0x36427982e300d1) (w 0xf4c39587090e5a 0x53439780070e4a 0x1694568866480d3 0x1c0a6860300d2)) (q (w 0x36413b40698e5e 0x1c3c3d38744829b 0x59e003872482bb 0x1c620b8c8e30ae9) (w 0x1cba0bdc74f0f4e 0x9da034c069064a 0xf4c395418185c6 0x51c05b418f8e5e))))) (q (q (q (q (w 0x64e44b8749016f 0x36437a84690e4d 0xb8c0c9419d82ce 0x185c0c7819d02ce) (w 0x1cc20c9c72f00d2 0x64c39780690c16 0x59a0b8c72f02e2 0x5c60b8819380da)) (q (w 0x20a0cec167156a 0x1a45d4827d1276 0x1a423c872f02ce 0x1d82041c19d0e62) (w 0x169439841a1863a 0x3bc00381a10106 0x1cbc0ce80690a22 0x15602a8a188107))) (q (q (w 0x101c4f78ab50e61 0x59c39780690a22 0x64c041872302e2 0x20e39780690c2e) (w 0x28cc2c883550b75 0x1a430b872e82cf 0x16ec205870882e3 0x1a4288815d02e2)) (q (w 0x1c720aec0830e5e 0x1a428887a9013e 0x1c940ae818f0e5e 0x20e0b880070106) (w 0x574041809f0ec1 0x182c0038725031e 0x1c9a034c72f00d2 0x1a400380838fbe)))) (q (q (q (w 0x1e003872500da 0x1bd402680eb0115 0x252405d80c118ea 0x130415e80290cbe) (w 0x1cac4258503094e 0x1a61d6872d0e42 0x22e3948727000e 0xd40d180951725)) (q (w 0x2524457856d0176 0x12fc15e85150052 0xdf428184a70982 0x1c6438b87130e2a) (w 0x16c420a808b0286 0x1c43381550422 0x129c1b18734813f 0x22c38b87150a06))) (q (q (w 0x55404f8725075a 0x84411580a710ce 0x27e1458a6e8117 0x1c25482430115) (w 0x1dfc24e876e8183 0x8ac43380170116 0x912045c0c10422 0x8041ee86330076)) (q (w 0xdf40cd828b0d06 0x1cc401dc2110122 0x2a443380170e5a 0x1c5ae82110456) (w 0x22c060886702ae 0x27a045c7090e4e 0x460cd80110122 0x51c0978075033d)))))) (q (q (q (q (q (w 0x2ec38280eb0406 0xaf401487c70cbe 0x140c25384c10c96 0x443c087690e9e) (w 0x8b40d4884b02aa 0xea03ac0070422 0x2a4057837d0a02 0x1d439684fd0077)) (q (w 0x441164075800e 0x461be803b0a02 0x1d404fc7b71475 0x443bf40758e62) (w 0x84403a8b5d0ef6 0x2cfa008c727000e 0x9a433a819702e6 0x96406886950c62))) (q (q (w 0x18a03ac1a9049a 0x2cbc03a406384a2 0x2ee10885d1045a 0x13ec05d803b0e59) (w 0x2e12060c0070022 0x66c0ac81cd0382 0x13ec060878906fa 0x1a0a008c0070022)) (q (w 0x44393406380c6 0x8440e680a48023 0x22c0088708814b 0x1d8400b849c8023) (w 0x1e5c433822b0eaa 0x29400a408b8422 0x13f41be819b0076 0x14108809f0ed2)))) (q (q (q (w 0x140458651000e 0x188201dc011000e 0xf041bb84450746 0x3c00c80fd07aa) (w 0x2ec3b181a9027a 0x13f403687971176 0x1d5c3bb87530ee2 0x105c108803b0ee6)) (q (w 0x3e00385b10022 0x1c3c01c80050e21 0x4400781430e26 0xe3c031400f800e) (w 0xaa40d181c104fe 0x4644a82ad10ce 0x21f441a89770fcd 0x18a01cc139050a))) (q (q (w 0xe43c4838f0222 0x2254008826704ca 0x12dc11540398272 0x2da421184c28077) (w 0x9440a88977009e 0x153421b803b04ca 0xa145588ab510fa 0xe43b9877709fa)) (q (w 0x23201cc0070422 0xdc43e80a50a9a 0x1c4c38e837d050a 0x3c01c81430e32) (w 0x305c4fe400f800e 0x19141be80910a66 0x2a4433801709ea 0x1cb400382110456))))) (q (q (q (q (w 0x2442808696802f 0x84427a864506fa 0x1cc400b872d000e 0x4ec21c8788802f) (w 0x2a41c786391922 0x5044fc8139015e 0x1da00bc211002e 0x72c10884f50c8a)) (q (w 0x1a0c06e80070a66 0x13d417582110c8a 0xde00385330396 0x1c9a01cc1a507d5) (w 0x3e384800f002e 0x5e29c844f0bdd 0x22e5058445022d 0x2b400380270b31))) (q (q (w 0x1c92007c00f000e 0xf52046c007004e 0x35c518878508ca 0x18d423883fb112a) (w 0x27e31a84708123 0xc3c15080f30f5d 0x2dac05382bd0dd2 0x3c00384fd1652)) (q (w 0xdac21e8c068183 0x4cc007809f0182 0x1e5a048c00f0122 0x15d4059813d0176) (w 0x2440078895013f 0x99c04787608183 0x4406b811904ca 0x244060838f112a)))) (q (q (q (w 0x15d405a809e8023 0x23e007800709fa 0x53c5b4836f0f61 0x18c01988750956) (w 0x2d42e882a104ce 0x2cc27e82110f2e 0x23c39180070932 0xd22008c0910022)) (q (w 0x544052804f0b7e 0x4600887248067 0x1ba407f810d0d05 0x18e1f0804f8a66) (w 0x18c01c83e10dd1 0x18e299800709fa 0xdbc1bb86b91051 0x13f429d828b02a2))) (q (q (w 0x1ba401c804e811f 0x23c03187230166 0x14cc00384fd08fa 0xec4278822e809f) (w 0xe41f08063800e 0x246299800709fa 0x44007804f0e49 0xa1c2df8106809f)) (q (w 0x1b2c2998285187e 0x303c0428687013f 0x23c29984fd006e 0x1c8a01bc00708fa) (w 0xdc05380b31652 0x2445c78062806f 0x1c27e80370072 0x4400787250a66)))))))) (q (q (q (q (q (q (q (w 0x460468731009e 0x3c01bc3d90fbd 0x4639680110073 0x43a027c635001d) (w 0x19d43748099084a 0x5cc1328217134a 0x10dc2a6803304a2 0xce108884d050a)) (q (w 0x11541bb844b0d9d 0x18e60f8c370572 0x50c007847d0065 0x1c7438c804f0e1a) (w 0x1c0088711004e 0x20a2019c01105a2 0xa143dc8687013e 0x303c23e821113f2))) (q (q (w 0x50c00786350e1a 0x1c44013871d0a66 0xcc0088719000e 0x2abc3b7400f8072) (w 0x3ec03a8137165e 0x1744374821100ae 0x812008c80302aa 0x38c3e3843b0016)) (q (w 0xe4430f8147041a 0x98c10485070c3e 0xa7c37480110dea 0x4dc1bf808a8017) (w 0x1c9c1d685af0067 0x2da01cc0570e4a 0xe437a804f8c3e 0x4201cc00f0e56)))) (q (q (q (w 0xbb437f4011826a 0xa2c34b40758df2 0x5b44268875167e 0x4403a820b0312) (w 0x1ba440181a902aa 0x1c9a03ac5070422 0xe601c872105da 0x1c3b880050ecd)) (q (w 0x1d5c00287548117 0x1437e408d800e 0x1d92048c0070dfe 0x1c00280bb155e) (w 0x4fc216811a8133 0x2abc106876f0f8e 0x3c14f8099188a 0x98c04680b30116))) (q (q (w 0x440aa809100ea 0x2340598797114a 0x4600780390116 0xe6314814b0e49) (w 0xea03ac52f001d 0x1d41428ab304c6 0x1f7c108803908e2 0xc0a01cc00f0022)) (q (w 0x22243a583c30956 0xa440ff40758aea 0x15240c48b1b063e 0x2abc03a884d02da) (w 0x141c108861d046a 0x55437482630c6a 0xe439586431006 0x46008800f0fbe))))) (q (q (q (q (w 0xe63c280270ecd 0x1c94045c07d000d 0x1c04585988123 0x4600880908117) (w 0x2cc5f9826300e9 0x36a03ac5751112 0x20d44ae854d037e 0x246108828510fa)) (q (w 0x274c1fc83290611 0x123c0678201088a 0x4dc1bf84691416 0x13c37a872700ae) (w 0x2c05783ad0b5e 0x242005c7210e56 0x1c27d800b0306 0x2e392800f0022))) (q (q (w 0x1d92027c0930edd 0x23402780050126 0x1cac00384fb0016 0x7fa005c00f0022) (w 0x25cc50a857f0b92 0x10f451880f513e6 0x13a4392861d16d6 0x13ec12b8728809f)) (q (w 0x1cac005804f000e 0x3152005c011001e 0x1d94531804906ba 0x1cc401385c50c0a) (w 0x1c01c800709f6 0x90c00780110016 0x15c019400b800e 0x1d8c01387768023)))) (q (q (q (w 0x136c02a855e8067 0x147c2bb857f06b6 0x43436840398a1a 0x6b4244404980ee) (w 0x7c4319831713a6 0x265460580490152 0x128c1ef8645112a 0x12600384f50422)) (q (w 0x257441c83ab0519 0x1dc00a822b104a 0x98c05840158422 0x9f414482b713fa) (w 0x2bc05480f10f5e 0xf7c0248133002a 0x187c01c87290946 0x13d432285e7098e))) (q (q (w 0x8241db80070422 0x2c00780050e42 0x563938725000e 0x5201cc50d0b85) (w 0x10f402140498c6a 0x10b40a9404f87f6 0x2cc2c7850d0a3e 0x1194027857500ea)) (q (w 0x12430e80070422 0x13d400780150e4a 0x1c9200ac0070016 0x1c00a804980fa) (w 0xe141188084802b 0xc3c18582e1099a 0x1b2c08683dd0032 0x50434189fd0d6a)))))) (q (q (q (q (q (w 0x25740d482651922 0xa1440186e910fa 0x4d427a82110c8a 0x119452f4019800e) (w 0x6400a404f9932 0x3e00785610016 0x2ac42a6881b0075 0x2bc1088645050a)) (q (w 0x3c00384f50152 0x1c024800b002a 0x3c0388006801f 0x29ca005c7090016) (w 0x612007c2670f9a 0x3d41fd81bd047e 0x21f200ac3ad050a 0x1d8200cc2850fce))) (q (q (w 0x247c005403b815a 0x156393872b0106 0x8aa02bc003000d 0x2c07782290042) (w 0x1c62cc80068043 0x1c41ff83ad07e5 0x640e485f5088a 0x21342a6802104ca)) (q (w 0x2c3d780cf001e 0xa1410883b7098e 0xffc05f40198116 0x136c07383f480eb) (w 0x16bc17a836507a2 0x2c3a383ff075a 0x166200cc0570032 0x2c00c8007076a)))) (q (q (q (w 0x15400286650033 0x660038019098e 0x1d8202bc44d1321 0x13d402b40778256) (w 0x1dc003854304f6 0x64038805b0b62 0x153c0984057800e 0x15e02b872480b7)) (q (w 0xc42038c00700fa 0xf44082842d0fba 0xabc14b40778016 0x1dc062836505b6) (w 0x12a400583ad07fe 0x25400087d90112 0x1a0c31d866d16da 0x614395853f1922))) (q (q (w 0x33c010823f04ca 0xa140078ab30a9a 0xeb41ff83b70422 0x64390800b01de) (w 0x602b83d900e2 0xc6c0a289c1180d 0x1d2421e8b6b057a 0x54396400f8016)) (q (w 0x25c3938ab3019e 0x15c02a800b07fe 0x1c402b8001001e 0x1c00280568003) (w 0xc54623400f8002 0xe9410c85bf00ba 0x2f3c01286390d82 0x1c8c3ea80df0946))))) (q (q (q (q (w 0x84414286450a9a 0x154000800b01de 0x5602b83d9001e 0x1d3c54e863d0bc5) (w 0x125c02182fb06d6 0x1ba4216826311a6 0xd8413e87d500ba 0xc6c073814508ca)) (q (w 0x543a287490806 0x400c800b01de 0x15c1ec800f00aa 0x15c1ec80070092) (w 0x1cac27a80068003 0x12000c0010032 0x2c000805700ea 0x26c3934005800e))) (q (q (w 0x600080050016 0x163bf87eb0f09 0x59428686ed151d 0x165403540078002) (w 0xffc06381650012 0x136c00084d1075a 0x1664004c0010e36 0x3e000851a8017)) (q (w 0x14c428181770f39 0x9bc14285f50f06 0x6c0c34015889a 0x175c37981d5097e) (w 0x1ef426589530c02 0x4373827902ca 0x437380150f16 0x1dd421e8706802b)))) (q (q (q (w 0x23240078787002a 0x8ec2ca86ed0446 0x594003879f046e 0x1e3928001018e) (w 0x5ec393826f0fa5 0x17fc26a802d08de 0x1c9400387510816 0x31c02280090016)) (q (w 0x5f2003c00101de 0xb4c004c19f0002 0x17f4069855b0812 0x2e00085af094e) (w 0x10e417688f504d5 0xf2007c001050a 0x33c25840158c3e 0x6629982850582))) (q (q (w 0x8e2010c0070e11 0x17545284025879a 0x178a016c21d0d12 0xaa2012c001004a) (w 0x3d450e82850306 0x165c2cf802504c6 0x147c262850d151e 0x1fa01ec00102ca)) (q (w 0xc1c267836b0a62 0xa44c083f905ba 0x7cc01e800500de 0xaf416b80250dce) (w 0x16442cb859f0942 0x14340058a8f098a 0xeb40b284a90a3e 0x1cb2002c001004e))))))) (q (q (q (q (q (q (w 0x2f5c22b8873001e 0x2e142813905da 0x1cb422880190e55 0x1c9c59483fb043e) (w 0x41d683b70016 0x3e000802c8017 0x9040078b9f02d5 0x13a457885af094e)) (q (w 0x3e00083ad02ca 0x3c001800b0091 0x660108007000a 0x14cc29f837d0241) (w 0x83c00880690e5a 0x1c8403982330e82 0x3c1d6816508fa 0x7bc0cf40118002))) (q (q (w 0xfe41e5804102d2 0xf8c076804705e2 0x23243a083ad0b62 0x34119821b0dd6) (w 0x1cc344823b0192 0x632012c00102ca 0x9428181791226 0x1d0411d80c9001a)) (q (w 0x1d2403986890dd6 0x301a012c00102ca 0x23c0a481a706d6 0x14cc52481cb0df2) (w 0x2dac238874f057a 0x44012843d0c6a 0x1c002800f0006 0xc02480190042)))) (q (q (q (w 0x52002c0030e4a 0x97439740078002 0x59463d400f800a 0x1439740118002) (w 0x5b4026818c800b 0x59a00ac859061a 0x47200cc50f0c2e 0x3a43b940258bce)) (q (w 0x841e98019004a 0x14471800f0e4a 0x13cc1be8014804f 0x594287882f0f12) (w 0x9c00082e30032 0x1400787250042 0x563018baa801f 0x238c00783c70eed))) (q (q (w 0x52007c005004e 0x9c0078785170e 0x22fa002c00507a6 0x3e00080730e82) (w 0x66200ac00101c1 0x432f84691366 0x3405e87088033 0x9c401581f3007e)) (q (w 0x131437586ed0dce 0x14340b2851f151e 0x1942aa40218002 0x5fc0cf4027801a) (w 0x6340d781750dce 0xa6000805f0322 0x1ec0c681770dcd 0xa4006802700ca))))) (q (q (q (q (w 0x2562013c0010af6 0x65429987a10b72 0x20e4396872b06fa 0x142548723050a) (w 0x9c27485030e62 0xa7c010862b02ca 0x1cba010c00108fa 0x1c240028021015a)) (q (w 0x402287208043 0x1852010c7090042 0x2f0c3b04027850a 0x1c8a014c06d015a) (w 0x14cc0f6402b800a 0x1a4407c817300a2 0x274459686770c66 0x72c59f89b113a6))) (q (q (w 0x10c4135824f010e 0x7b2016c001034a 0xb3405583710d22 0x123c22780310102) (w 0x69406a802d0912 0x62c154895d12ee 0x4e4142883512c2 0xa40158049005b)) (q (w 0x1c82014c021000a 0x1401481650672 0x4dc08f402b8002 0x143e381f50df6) (w 0x8cc10d823b014e 0x5a2018c00102ca 0xc429581fb067a 0x140b280730dd6)))) (q (q (q (w 0xa400287450002 0x1f1c36940318042 0x86c514819f03de 0x8ec11980a70b36) (w 0x5942168a1d0e42 0xc8c395403d8002 0x140c20b872d0e4a 0xefc15e83ef09d2)) (q (w 0x1d0437580a70786 0xf439080730476 0x1b400280ef08fa 0x2b4398800102ca) (w 0x25842b9403d800a 0x8401e8030807f 0x8ea010c02b0052 0x84397402982b6))) (q (q (w 0x1d7439b867e8043 0x14287850b0e32 0x14285402b8042 0xa613180288063) (w 0xaa2018c0310041 0x2eac45982850052 0x16a400281650a1e 0x409c806d0e4a)) (q (w 0x1d3a014c0050eba 0x1c942d48029069e 0xc4002875d00da 0x1d52014c0210056) (w 0x143d1826f08e6 0xf1c3b0402b8b62 0x1438780050056 0x1c22014c0210052)))))) (q (q (q (q (q (w 0xa4036872508e6 0x400f40298042 0x7c0138b24803f 0x7e01480210a1e) (w 0x143c0b2800f0e41 0x3e010801f0002 0x8e200fc0010465 0x411d40218002)) (q (w 0xa600080c2804f 0x86a015c0010191 0x403940318002 0x10600086e2807b) (w 0x1a9a021c0010dcd 0x413540478002 0x14600086f2809b 0x1c0202ac0010dc1))) (q (q (w 0x439940578002 0x17e000873c80bb 0x1e32032c0010bfd 0x43c940698002) (w 0x1be000879480d7 0x1982038c00106b1 0x43cc40738002 0x1de0008a0680eb)) (q (w 0x87a03dc0010ded 0x4320407d8002 0x20600080c680ff 0xfba042c00107b5) (w 0x40b240898002 0x11600080448117 0x58a046c0010e3d 0x40af408f8002)))) (q (q (q (w 0x6e000801a8123 0x233a000c00117a5 0x22c002850f00d6 0x24e007872680d7) (w 0x2562df841b0be5 0xe458d83870109 0x1434045861d0022 0xef2008c72d0126)) (q (w 0xafc36b856718b6 0x5bc409863706ee 0x1d0c2c185bf05c2 0xa142b487a1050e) (w 0x12a439185330396 0x2dca01cc011000a 0x1b143678631059a 0x133c1a582b908aa))) (q (q (w 0x3542c085830b7e 0x2dc42f8895d1052 0x18d439040858a66 0x158457880390126) (w 0x1cba01cc72b0022 0xe601c8093022a 0x860cf80310041 0xbbc0bb8009063d)) (q (w 0x262d784dd09be 0x8602881770041 0x2401080610095 0x8c51585af0c96) (w 0x22c25f833b05b2 0x442b085e7000a 0xe425385030112 0x1d7a004c0050cca))))) (q (q (q (q (w 0xcc3ba40118076 0x8e00480488043 0x16b400480710f15 0x84011876b0f16) (w 0x440368009001e 0x1c72010c009000a 0x3c393860d00d6 0x279c3c2400f8a1e)) (q (w 0x454306876d0ec2 0xf4c287800f0126 0x1600480050042 0x2722004c5bd0701) (w 0x1041ff80e715b6 0x1c2400283ad0102 0x1aba007c7250e46 0x14c043828d0d52))) (q (q (w 0x1ca402684a31816 0x25744bb883905da 0x4e421c883508ae 0x140728005050a) (w 0x1c9c390800f0e5e 0x8614284b0801f 0x8e02688510395 0x8a019c0050e51)) (q (w 0x13b44f889770732 0x20e415582a908ae 0x1e42011c2c5050a 0x29c44e8a4d0902) (w 0x4cc03c80670206 0x39c14280330046 0x392011c709001e 0x19a2011c023000a)))) (q (q (q (w 0x6ac0008b6d0cae 0x18fc1bc858b074a 0x616283bd0786 0x1b2419386a3083d) (w 0x30fc1a884550d7e 0x10b404a83e70fee 0x1c9a01cc2c5050a 0x4c47540238046)) (q (w 0xd432480a700b2 0x19c4a48b2d0206 0x1bd4162800110ee 0xc445ae837d0e52) (w 0x22e40ca856101ce 0x3c0118005050a 0x15ba000c7270e12 0xd1459f81cb099a))) (q (q (w 0x6dc026835701f6 0xaa422b838f12ee 0xb14142895d106a 0x401687268027) (w 0x6390872f001e 0x113c2188481007d 0x60008724801f 0xf4104861f0565)) (q (w 0x8c04887c68047 0x23c0134007800e 0x1c2201dc00d005b 0x244051403f808a) (w 0xac428982930f8e 0x31d437a82070ff2 0x39414f802f0032 0x1f401d4019800a))))))))) (q (q (q (q (q (q (w 0xf403a80070032 0x34015802c800f 0x4003803e801b 0x1d400640078e46) (w 0x1e0038726801b 0x7a00cc03f0001 0x1f1c04885250cba 0x8e01e861f0046)) (q (w 0x161c00b856f1499 0x12ec03b83e711c2 0x3f4216800f006a 0x1fc1be8877061e) (w 0x8c5ae872d058a 0x1c00c803d0066 0x332000c0050002 0xc4101808d00aa))) (q (q (w 0x1c9a003c03d008a 0x145c31f40018002 0x4392400f8596 0x5e16283e68003) (w 0x32000c0010e5d 0x662ec84db055e 0x1ec07685570e59 0x2542015c3fd13ae)) (q (w 0x1caa00cc3fd0032 0x2afc1e980190056 0x176400640198b52 0x364a88a8b0142) (w 0xcc00080190e49 0xae33985e28033 0x222c21680170be1 0x13ac04e40178a66)))) (q (q (q (w 0x1cb42028285005b 0xcc38485a9157e 0xf4c39580010e4a 0x98c00b402f8002) (w 0x14c41c86ab1472 0x12b428b8139050a 0x1c8c25184f9058a 0x16a455f80330e5a)) (q (w 0xf4c017872b0e4a 0x5e39080010032 0xa14002802d0edd 0x1dcc1e98771080a) (w 0x11a00cc5a9157e 0xcd2015c02b085a 0xff40068021088a 0x1dcc27c83d30ee2))) (q (q (w 0x1d242d48abf0ede 0x98c015400d800a 0xa140b085151502 0x343ab82c509f2) (w 0x1dc43b980190306 0x2afc00b876f0e92 0x41e987250b52 0xc6417d400d800a)) (q (w 0x1684494805707f2 0x24400f80270b36 0xaec3e38123024a 0xf4c00388010566) (w 0x186c01e85a9008a 0x1c940068001147a 0xc00e87508003 0x16a003c001089a))))) (q (q (q (q (w 0x11341ec8521050a 0x2003c0070002 0x141c080400d8b1a 0xf64290875b050a) (w 0x1b4003800d0002 0x193c3c340078002 0x1c5a003c001000e 0x1943d4828517b6)) (q (w 0xf4c22685110c2e 0x5e003872d0002 0x364226885500c9 0x2f0c3a740198002) (w 0x1c00080170032 0x1e8c00e8744802f 0x19fc2d8844d002e 0x1e00083d9000e))) (q (q (w 0x1c00180230f0d 0x4a43af40178002 0x5e00b800100da 0x17200cc091004d) (w 0x144401e80690792 0xf4c01284e10196 0x104453c875c803b 0x1b402283d9003a)) (q (w 0x1e00380170002 0x41ec800d0cc9 0x1c1378000801b 0x1c9c00683d30e56) (w 0x14bc07b82fe8003 0x2812003c61d0fbe 0x39c02f810b11fe 0x1c240008403028a)))) (q (q (q (w 0x36000847d0106 0x430e80090bbd 0x176c1c388f08013 0x7e4021861d1636) (w 0x1c00040178086 0x14540044007850a 0x5c1c9820b073a 0x4c0278c99085a)) (q (w 0x3400080070e46 0x1c82003c2850066 0x1c940038001002a 0x28bc39740078e5a) (w 0x1e3928001000e 0x1a004ca2f0001 0x2003c001006e 0x561ec80138fbe))) (q (q (w 0x2e00385610015 0x2c39180850e55 0x1c142800108fa 0x1504000400b801a) (w 0x271c0318620802f 0xe41e1800f077a 0x11f427b82630226 0x3e16280070002)) (q (w 0xd40798b7d048d 0x257407e8b77061e 0x22c461f401d858a 0x79400e85630aca) (w 0xb1400782a9054e 0x2c26380170e46 0xcc27b828512ba 0x243978007001a)))))) (q (q (q (q (w 0x431a87210026 0x1e0248001802a 0x4e444684ed07c9 0x26512800106fa) (w 0x2e00080030021 0x2c0028001065d 0xc003400b800e 0xe397800b015a)) (q (w 0x422003c0010e61 0x2e4392400b8816 0x2a006c003000e 0x2e00187230102) (w 0x139418c8abb067d 0x3e30185c50bc2 0xc003840b159d 0x2c07387248023))) (q (q (w 0x2c036800c8027 0x180c1d4806e8017 0x1d6c3dd8029011e 0xc00383d30026) (w 0x3600580cf0022 0x3433f80e70015 0x2c00d882e8017 0x2762005c003000e)) (q (w 0x36002860b0032 0x169414d829d0bf1 0x32008c6030b8a 0x4402180730792) (w 0x2e0058708801b 0x2544392890f0299 0x1e0430184ef0b8a 0x142d283d30ef6)))) (q (q (q (w 0x2b3c301800c8023 0x44096837d0b8a 0xf4c00580070c16 0x602006c0050006) (w 0x180c3b1877101b2 0x2b3c1fe84070b8a 0xf4c008812d001a 0x1c30585a50016)) (q (w 0x11aa006c0050006 0x1044000847d13aa 0x2c30580ef08fa 0x340018007159e) (w 0x4419287568023 0x1e22008c003001a 0x1dfc2518abf0012 0x1b400583d30f0a))) (q (q (w 0xc008867f0b52 0x49a002c0050002 0x4433f847d076e 0x1600180050c16) (w 0x28bc55f81270eed 0xedc001867f0b52 0x1c8400080050022 0x182c01e800e8003)) (w 0x340018001000e 0x10c6a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h20 h28 h36 h44 h58 h59 h62 h64 h78 h79 h91 h92 h100 h122 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u84 := (R (R (R Z3943 u14 14) u20 20) u78 78)
  have u27 := (R (R (R Z3945 u14 14) u78 78) u91 91)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722844 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1222,Z2255,Z3263⟩,⟨Z372,Z1557,Z2439,Z3519⟩,⟨Z606,(R u36 Z1824 36),Z2675,Z3910⟩,⟨(R u84 Z1027 84),(R u36 Z2030 36),(R u57 Z2923 57),Z4150⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1282 u81 81) u91 91),(R u37 Z2287 37),(R u126 Z3306 126)⟩,⟨(R u65 Z434 65),Z1609,Z2488,Z3645⟩,⟨(R u79 Z755 79),Z1905,Z2792,(R (R Z3946 u14 14) u78 78)⟩,⟨Z1076,(R u57 Z2067 57),(R u121 Z2944 121),Z1076⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u126 Z2372 126),Z3351⟩,⟨Z495,(R u36 Z1724 36),(R Z2591 u122 122),Z3747⟩,⟨(R u79 Z808 79),(R u101 Z1941 101),(R Z2829 u53 53),Z4047⟩,⟨(R u21 Z1131 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3118 57),(R u21 Z1131 21)⟩⟩,⟨⟨Z178,Z1496,Z2413,Z3449⟩,⟨(R u79 Z539 79),(R u36 Z1771 36),Z2643,Z3822⟩,⟨(R u84 Z922 84),(R u101 Z1997 101),Z2859,Z4123⟩,⟨Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u126 (R Z3207 u122 122) 126),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u84 Z1226 84),Z2262,(R u126 Z3294 126)⟩,⟨Z400,(R u27 Z1566 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩,⟨(R Z615 u92 92),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u84 Z2682 84),(R (R Z3918 u14 14) u78 78)⟩,⟨(R (R u84 Z1037 84) u92 92),Z2046,(R u57 Z2927 57),Z4164⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3310⟩,⟨Z462,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2541,Z3661⟩,⟨(R u79 Z771 79),(R u37 Z1910 37),(R u126 Z2796 126),(R (R Z3953 u14 14) u78 78)⟩,⟨(R u21 Z1081 21),(R u57 Z2080 57),(R u121 Z3028 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1447,Z2385,Z3359⟩,⟨Z505,(R u36 Z1728 36),Z2607,Z3754⟩,⟨(R u79 Z812 79),(R u37 Z1961 37),Z2838,Z4070⟩,⟨(R u21 Z1142 21),Z2156,(R u126 (R u121 Z3138 121) 126),(R u21 Z1142 21)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z1524 u14 14) u62 62),(R u79 Z2417 79),Z3488⟩,⟨Z547,Z1782,Z2647,Z3854⟩,⟨Z927,Z2009,(R (R Z2881 u64 64) u184 184),Z4129⟩,⟨Z1202,Z2198,Z3225,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 (R u27 Z1239 27) 57),(R Z2271 u100 100),Z3298⟩,⟨Z404,Z1583,Z2462,Z3550⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1873 37),(R u84 Z2691 84),Z3930⟩,⟨(R (R u84 Z1041 84) u92 92),Z2053,(R u121 Z2936 121),(R (R u84 Z1041 84) u92 92)⟩⟩,⟨⟨(R u1 Z90 1),Z1331,Z2340,Z3319⟩,⟨Z474,(R Z1653 u92 92),(R Z2564 u178 178),Z3668⟩,⟨(R u79 Z776 79),(R u101 Z1932 101),Z2806,(R (R Z3960 u14 14) u78 78)⟩,⟨(R u85 Z1104 85),(R u121 Z2100 121),Z3052,(R u85 Z1104 85)⟩⟩,⟨⟨Z152,(R u21 Z1461 21),Z2394,Z3415⟩,⟨(R u27 Z515 27),(R Z1737 u33 33),(R (R Z2616 u59 59) u179 179),Z3769⟩,⟨Z822,(R u37 Z1972 37),Z2842,Z4076⟩,⟨(R u85 Z1156 85),(R Z2166 u122 122),(R u126 Z3186 126),(R u85 Z1156 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u126 Z1533 126),(R u79 Z2424 79),Z3496⟩,⟨Z566,Z1809,Z2652,Z3872⟩,⟨(R u27 Z956 27),Z2019,Z2897,Z4134⟩,⟨(R u84 Z1214 84),Z2218,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 (R u27 Z1251 27) 57),Z2276,(R u126 Z3302 126)⟩,⟨(R u1 Z411 1),(R u79 Z1595 79),Z2484,Z3603⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1889 101),Z2766,Z3936⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2060 u100 100),(R u121 Z2940 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1339 u122 122),(R u126 Z2358 126),Z3325⟩,⟨(R Z481 u14 14),(R Z1657 u92 92),Z2583,Z3706⟩,⟨Z796,(R u101 Z1936 101),Z2814,Z4041⟩,⟨(R u85 Z1112 85),Z2122,(R (R Z3102 u92 92) u122 122),(R u85 Z1112 85)⟩⟩,⟨⟨(R Z162 u20 20),(R u85 Z1484 85),(R Z2408 u15 15),Z3424⟩,⟨(R u27 Z522 27),(R (R Z1760 u97 97) u100 100),Z2630,Z3816⟩,⟨Z903,(R u101 Z1986 101),Z2852,Z4116⟩,⟨(R u85 Z1169 85),Z2170,(R u126 Z3200 126),(R u85 Z1169 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u126 Z1544 126),(R u79 Z2428 79),Z3503⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1813 u97 97) u100 100),(R u36 Z2659 36),Z3903⟩,⟨(R u84 Z972 84),Z2025,Z2908,Z4141⟩,⟨Z1218,Z2222,Z3259,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1223,Z2256,(R u126 Z3291 126)⟩,⟨(R Z377 u136 136),(R u27 Z1558 27),Z2444,Z3521⟩,⟨(R Z612 u92 92),(R u36 Z1825 36),(R u84 Z2677 84),Z3911⟩,⟨(R u84 Z1028 84),Z2031,(R u57 Z2924 57),Z4151⟩⟩,⟨⟨(R u65 Z65 65),Z1288,(R u37 Z2290 37),Z3307⟩,⟨(R u65 Z449 65),Z1614,(R u57 Z2490 57),Z3647⟩,⟨(R u79 Z756 79),(R u37 Z1906 37),(R u126 Z2793 126),(R (R Z3950 u14 14) u78 78)⟩,⟨(R u21 Z1077 21),(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2377 u78 78),Z3352⟩,⟨Z499,(R u36 Z1725 36),(R Z2592 u122 122),Z3749⟩,⟨(R u79 Z809 79),Z1958,(R Z2830 u53 53),Z4049⟩,⟨(R u21 Z1133 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3129 u53 53) u62 62),(R u21 Z1133 21)⟩⟩,⟨⟨(R u84 Z179 84),Z1500,Z2414,Z3469⟩,⟨Z542,(R u36 Z1773 36),Z2644,Z3823⟩,⟨(R u84 Z923 84),(R u101 Z1998 101),Z2869,Z4124⟩,⟨Z1190,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u126 (R Z3209 u122 122) 126),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z1227 84),Z2265,Z3295⟩,⟨Z401,(R u27 Z1571 27),(R (R Z2459 u64 64) u176 176),Z3545⟩,⟨(R Z616 u92 92),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2684,Z3923⟩,⟨(R u84 Z1038 84),Z2047,(R u57 Z2928 57),Z4166⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2325,Z3315⟩,⟨Z463,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2551,Z3663⟩,⟨(R u79 Z772 79),(R u37 Z1911 37),(R u126 Z2797 126),(R (R Z3954 u14 14) u78 78)⟩,⟨(R u21 Z1083 21),(R Z2086 u33 33),(R u121 Z3036 121),(R u21 Z1083 21)⟩⟩,⟨⟨Z139,(R u21 Z1449 21),Z2387,Z3385⟩,⟨(R Z506 u78 78),Z1729,Z2610,Z3755⟩,⟨(R u79 Z813 79),(R u37 Z1969 37),Z2839,Z4071⟩,⟨(R u21 Z1143 21),Z2158,(R u121 Z3143 121),(R u21 Z1143 21)⟩⟩,⟨⟨Z285,(R (R Z1525 u14 14) u62 62),(R u79 Z2418 79),Z3489⟩,⟨(R u79 Z551 79),Z1785,Z2648,Z3866⟩,⟨Z929,Z2011,(R (R Z2884 u64 64) u184 184),Z4130⟩,⟨(R Z1203 u20 20),Z2201,Z3227,(R Z1203 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1242 57),(R Z2273 u100 100),Z3299⟩,⟨Z405,(R u79 Z1587 79),Z2478,Z3551⟩,⟨(R u79 Z656 79),(R u37 Z1875 37),(R Z2694 u100 100),Z3931⟩,⟨(R u21 Z1044 21),Z2057,(R u121 Z2937 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1336 u92 92) u122 122),(R (R Z2353 u14 14) u62 62),Z3321⟩,⟨Z475,(R Z1654 u92 92),(R (R Z2565 u58 58) u178 178),Z3670⟩,⟨Z777,(R u101 Z1933 101),Z2811,Z4035⟩,⟨(R u85 Z1106 85),(R u121 Z2102 121),(R Z3099 u122 122),(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z154 36),(R Z1470 u157 157),Z2399,Z3417⟩,⟨Z516,Z1755,(R (R Z2618 u59 59) u179 179),Z3773⟩,⟨Z823,(R u37 Z1974 37),Z2849,Z4078⟩,⟨(R u85 Z1157 85),(R Z2167 u122 122),(R u126 Z3188 126),(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1537,Z2425,Z3498⟩,⟨Z570,Z1810,(R u36 Z2653 36),Z3895⟩,⟨(R (R Z959 u17 17) u20 20),Z2020,Z2901,Z4137⟩,⟨(R u84 Z1215 84),Z2219,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1268 121),(R u37 Z2278 37),(R u126 Z3303 126)⟩,⟨(R u1 Z414 1),(R u79 Z1599 79),Z2485,Z3610⟩,⟨(R u79 Z751 79),(R u101 Z1891 101),(R (R Z2777 u53 53) u62 62),Z3937⟩,⟨(R u85 Z1060 85),(R Z2062 u100 100),(R u121 Z2941 121),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1340 u92 92) u122 122),(R u126 Z2361 126),Z3326⟩,⟨(R Z484 u14 14),(R Z1658 u92 92),Z2586,Z3742⟩,⟨Z797,(R u101 Z1937 101),Z2815,Z4042⟩,⟨Z1128,Z2135,(R (R Z3104 u92 92) u122 122),Z1128⟩⟩,⟨⟨Z172,(R u85 Z1487 85),Z2409,Z3427⟩,⟨(R u27 Z528 27),(R (R Z1761 u97 97) u100 100),Z2636,Z3817⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1987 101),(R Z2855 u117 117),Z4117⟩,⟨(R u85 Z1170 85),Z2181,(R u126 Z3204 126),(R u85 Z1170 85)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1547 u78 78),Z2429,Z3505⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1814 u97 97) u100 100),(R u36 Z2661 36),Z3907⟩,⟨(R (R Z988 u81 81) u91 91),Z2026,Z2909,Z4144⟩,⟨(R u84 Z1219 84),Z2250,Z3260,(R u84 Z1219 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1224,Z2259,(R u126 Z3292 126)⟩,⟨Z384,(R u27 Z1560 27),Z2450,Z3522⟩,⟨Z613,(R u36 Z1831 36),Z2678,Z3914⟩,⟨(R u84 Z1031 84),Z2035,(R u57 Z2925 57),Z4153⟩⟩,⟨⟨(R u65 Z67 65),Z1296,(R u37 Z2291 37),Z3308⟩,⟨Z455,Z1620,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3649⟩,⟨(R u79 Z760 79),(R u37 Z1907 37),(R u126 Z2794 126),(R (R Z3951 u14 14) u78 78)⟩,⟨(R u21 Z1078 21),(R u57 Z2074 57),(R u121 Z3026 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2382,Z3353⟩,⟨Z500,(R u36 Z1726 36),(R Z2593 u122 122),Z3752⟩,⟨(R u79 Z810 79),(R u37 Z1959 37),(R Z2832 u53 53),Z4068⟩,⟨(R u21 Z1140 21),Z2152,(R u126 (R u121 Z3132 121) 126),(R u21 Z1140 21)⟩⟩,⟨⟨(R u84 Z181 84),Z1501,(R u79 Z2415 79),Z3470⟩,⟨(R u79 Z543 79),(R u36 Z1774 36),Z2645,Z3824⟩,⟨(R u84 Z924 84),(R u101 Z1999 101),Z2875,Z4125⟩,⟨Z1191,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u126 (R Z3210 u122 122) 126),Z1191⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1228,Z2268,Z3296⟩,⟨Z402,(R Z1577 u15 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3546⟩,⟨(R Z617 u92 92),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u84 Z2686 84),Z3925⟩,⟨(R (R u84 Z1039 84) u92 92),Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,Z3317⟩,⟨Z469,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3665⟩,⟨(R u79 Z773 79),(R u37 Z1913 37),(R u126 Z2799 126),(R (R Z3957 u14 14) u78 78)⟩,⟨(R u21 Z1085 21),(R u121 Z2093 121),(R u121 Z3037 121),(R u21 Z1085 21)⟩⟩,⟨⟨Z141,(R u21 Z1452 21),Z2388,Z3412⟩,⟨(R Z507 u78 78),Z1730,Z2613,Z3756⟩,⟨Z820,(R u37 Z1970 37),Z2840,Z4072⟩,⟨(R u21 Z1144 21),Z2161,(R u121 Z3144 121),(R u21 Z1144 21)⟩⟩,⟨⟨Z289,Z1527,Z2420,Z3491⟩,⟨(R u79 Z556 79),(R Z1791 u33 33),Z2649,Z3868⟩,⟨Z936,(R u36 Z2016 36),(R (R Z2885 u64 64) u184 184),Z4132⟩,⟨(R Z1205 u20 20),Z2205,Z3231,(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),(R Z2274 u100 100),Z3300⟩,⟨Z406,Z1588,Z2482,Z3598⟩,⟨(R u79 Z657 79),(R u37 Z1879 37),Z2753,Z3932⟩,⟨(R u21 Z1046 21),(R Z2058 u100 100),(R u121 Z2938 121),(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1337 u92 92) u122 122),(R (R Z2354 u14 14) u62 62),Z3322⟩,⟨Z479,(R Z1655 u92 92),(R (R Z2567 u58 58) u178 178),Z3694⟩,⟨Z794,(R u101 Z1934 101),Z2812,Z4039⟩,⟨(R u85 Z1109 85),(R u121 Z2106 121),(R (R Z3100 u92 92) u122 122),(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1475 85),(R Z2404 u15 15),Z3420⟩,⟨(R u27 Z520 27),Z1756,(R (R Z2619 u59 59) u179 179),Z3774⟩,⟨Z883,(R Z1983 u167 167),Z2850,Z4114⟩,⟨(R u85 Z1159 85),(R Z2168 u122 122),(R u126 Z3193 126),(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u126 Z1539 126),(R u79 Z2426 79),Z3500⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1811,(R u36 Z2655 36),(R (R Z3896 u14 14) u78 78)⟩,⟨(R u84 Z968 84),(R u36 Z2022 36),Z2906,Z4138⟩,⟨Z1216,Z2220,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1271 121),(R u37 Z2281 37),(R u126 Z3304 126)⟩,⟨(R u1 Z417 1),(R Z1601 u91 91),Z2486,Z3613⟩,⟨(R u79 Z752 79),(R u101 Z1895 101),(R (R Z2778 u53 53) u62 62),Z3939⟩,⟨(R u85 Z1066 85),(R Z2063 u100 100),(R u121 Z2942 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u27 Z1355 27),(R u126 Z2367 126),Z3327⟩,⟨Z488,Z1712,(R Z2588 u122 122),Z3745⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1938 101),Z2823,Z4043⟩,⟨Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105,Z1129⟩⟩,⟨⟨(R u84 Z173 84),(R u85 Z1490 85),Z2411,Z3428⟩,⟨(R u27 Z532 27),Z1765,Z2641,Z3820⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z1995 101),(R Z2856 u117 117),Z4120⟩,⟨(R u85 Z1171 85),Z2183,(R u126 (R Z3205 u122 122) 126),(R u85 Z1171 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1553,Z2435,Z3506⟩,⟨Z592,(R u36 Z1819 36),(R u36 Z2664 36),Z3908⟩,⟨(R u84 Z1016 84),(R u36 Z2028 36),Z2910,Z4145⟩,⟨(R u84 Z1220 84),Z2252,Z3261,(R u84 Z1220 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u84 Z1225 84),Z2261,(R u126 Z3293 126)⟩,⟨Z387,Z1562,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨(R Z614 u92 92),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u84 Z2680 84),Z3917⟩,⟨(R (R u84 Z1036 84) u92 92),Z2045,(R u57 Z2926 57),Z4162⟩⟩,⟨⟨(R u65 Z68 65),Z1305,(R u101 Z2304 101),Z3309⟩,⟨Z459,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3651⟩,⟨(R u79 Z767 79),(R u37 Z1908 37),Z2795,(R (R Z3952 u14 14) u78 78)⟩,⟨(R u21 Z1080 21),(R u57 Z2076 57),(R u121 Z3027 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2383,Z3357⟩,⟨Z501,(R u36 Z1727 36),Z2594,Z3753⟩,⟨(R u79 Z811 79),(R u37 Z1960 37),Z2837,Z4069⟩,⟨(R u21 Z1141 21),Z2154,(R u126 (R u121 Z3137 121) 126),(R u21 Z1141 21)⟩⟩,⟨⟨(R u84 Z184 84),Z1511,Z2416,Z3471⟩,⟨(R u79 Z545 79),(R u36 Z1775 36),Z2646,Z3825⟩,⟨(R u84 Z925 84),(R u101 Z2000 101),(R (R Z2880 u64 64) u184 184),Z4126⟩,⟨Z1197,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3211,Z1197⟩⟩⟩,⟨⟨⟨Z35,Z1235,(R Z2270 u100 100),Z3297⟩,⟨Z403,(R u79 Z1582 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3547⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u84 Z2688 84),Z3929⟩,⟨(R (R u84 Z1040 84) u92 92),Z2052,(R u121 Z2935 121),(R (R u84 Z1040 84) u92 92)⟩⟩,⟨⟨Z88,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2330,Z3318⟩,⟨Z473,Z1641,(R (R Z2563 u58 58) u178 178),Z3666⟩,⟨(R u79 Z775 79),(R u37 Z1914 37),(R Z2802 u117 117),(R (R Z3958 u14 14) u78 78)⟩,⟨(R u85 Z1103 85),(R u121 Z2096 121),(R u121 Z3039 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1456 21),Z2390,Z3413⟩,⟨Z512,Z1732,(R (R Z2615 u59 59) u179 179),Z3757⟩,⟨Z821,(R u37 Z1971 37),Z2841,Z4075⟩,⟨(R Z1154 u151 151),(R Z2164 u122 122),(R u121 Z3150 121),(R Z1154 u151 151)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u126 Z1530 126),(R u79 Z2421 79),Z3495⟩,⟨Z565,Z1808,(R u36 Z2650 36),Z3871⟩,⟨(R u27 Z954 27),(R u36 Z2017 36),Z2888,Z4133⟩,⟨(R u84 Z1213 84),Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 (R u27 Z1248 27) 57),(R Z2275 u100 100),(R u126 Z3301 126)⟩,⟨(R u1 Z408 1),(R u79 Z1589 79),Z2483,Z3602⟩,⟨(R u79 Z660 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2765,Z3933⟩,⟨(R u21 Z1050 21),(R Z2059 u100 100),(R u121 Z2939 121),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1338 u92 92) u122 122),Z2356,Z3323⟩,⟨(R Z480 u14 14),Z1656,Z2579,Z3703⟩,⟨Z795,(R u101 Z1935 101),Z2813,Z4040⟩,⟨(R u85 Z1111 85),Z2117,(R (R Z3101 u92 92) u122 122),(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1481 85),(R Z2406 u15 15),Z3422⟩,⟨Z521,Z1758,Z2623,Z3810⟩,⟨Z901,(R u101 Z1985 101),Z2851,Z4115⟩,⟨(R u85 Z1168 85),(R Z2169 u122 122),(R u126 Z3199 126),(R u85 Z1168 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u126 Z1541 126),(R u79 Z2427 79),Z3501⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1812 u97 97) u100 100),Z2658,Z3901⟩,⟨(R u84 Z969 84),(R u36 Z2023 36),Z2907,Z4140⟩,⟨Z1217,Z2221,Z3258,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1280 121),(R u37 Z2284 37),(R u126 Z3305 126)⟩,⟨(R Z429 u137 137),Z1606,Z2487,Z3635⟩,⟨(R u79 Z753 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u126 Z2790 126),(R (R Z3944 u14 14) u78 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2064,(R u121 Z2943 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z117 65),(R u27 Z1358 27),(R u126 Z2369 126),Z3328⟩,⟨Z489,(R u36 Z1723 36),(R Z2589 u122 122),Z3746⟩,⟨(R (R Z800 u14 14) u15 15),(R u101 Z1939 101),Z2824,Z4046⟩,⟨(R u21 Z1130 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3117 57),(R u21 Z1130 21)⟩⟩,⟨⟨(R u84 Z175 84),(R u85 Z1493 85),(R u79 Z2412 79),Z3443⟩,⟨(R Z534 u15 15),(R u36 Z1770 36),Z2642,Z3821⟩,⟨(R u84 Z920 84),(R u101 Z1996 101),(R Z2858 u117 117),Z4121⟩,⟨Z1180,Z2188,(R u126 (R Z3206 u122 122) 126),Z1180⟩⟩,⟨⟨Z370,(R u27 Z1554 27),Z2437,Z3517⟩,⟨Z604,(R u36 Z1822 36),Z2674,Z3909⟩,⟨(R u84 Z1019 84),(R u36 Z2029 36),Z2911,Z4147⟩,⟨(R u84 Z1221 84),Z2253,Z3262,(R u84 Z1221 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
