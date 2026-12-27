import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2570439 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8560262142083443769540) (lf 17181909224) (lf 13422362691)) (node (lf 1777813) (lf 5839151123) (lf 3227941) (lf 1777813)) (node (lf 128655344124076) (lf 9298167940976408625308) (lf 3506535) (lf 128655344124076)) (node (lf 103916399665309) (lf 991337) (lf 524318) (lf 103916399665309))) (node (node (lf 2617319431) (lf 5436448837) (lf 1711436586065690716) (lf 17046683715)) (node (lf 8117414157133615890572) (lf 188022797295698) (lf 3408193) (lf 8117414157133615890572)) (node (lf 7449468943) (lf 123160269373646) (lf 3539321) (lf 7449468943)) (node (lf 17114325179) (lf 1958123) (lf 1597475) (lf 17114325179))) (node (node (lf 24740957921293) (lf 14966989007) (lf 14093884496544365527102) (lf 136353669906516)) (node (lf 319523) (lf 8255168603) (lf 3293515) (lf 319523)) (node (lf 12550840499) (lf 141302345441441) (lf 3506559) (lf 12550840499)) (node (lf 1613893) (lf 1040495) (lf 15033761888) (lf 1613893))) (node (node (lf 46731190509587) (lf 123709085573321) (lf 3227907) (lf 15301697636)) (node (lf 1368103) (lf 68725718491165) (lf 3375457) (lf 1368103)) (node (lf 94905178124558541550665754) (lf 13134568226422339960868) (lf 10469507100) (lf 94905178124558541550665754)) (node (lf 8412670172895966150788) (lf 1007699) (lf 15772057652) (lf 8412670172895966150788)))) (node (node (node (lf 4630585349) (lf 8560262142083443769480) (lf 2056315) (lf 704579)) (node (lf 14563844233) (lf 51132995510293) (lf 3195179) (lf 14563844233)) (node (lf 7315365933) (lf 53332690034719) (lf 3408241) (lf 7315365933)) (node (lf 139100905971885) (lf 7047258185) (lf 14227767326) (lf 139100905971885))) (node (node (lf 40133315338245) (lf 5167947789) (lf 1711436585126035516) (lf 123158724870216)) (node (lf 35736342749213) (lf 123709622493385) (lf 3547567) (lf 35736342749213)) (node (lf 16040452263) (lf 12986944728738600452128) (lf 3375485) (lf 16040452263)) (node (lf 4362575921) (lf 8389501029) (lf 15033172003) (lf 4362575921))) (node (node (lf 95117487743109) (lf 13893165199) (lf 1153061708313116862) (lf 15301640278)) (node (lf 55528894341157) (lf 1810525) (lf 3424597) (lf 55528894341157)) (node (lf 4094074901) (lf 9445746397716005126304) (lf 9664200720) (lf 4094074901)) (node (lf 46734143692805) (lf 8523735087) (lf 16644374648) (lf 46734143692805))) (node (node (lf 10537312389) (lf 123709085556881) (lf 3416479) (lf 139653278580836)) (node (lf 128104447402149) (lf 139103053766869) (lf 3490145) (lf 128104447402149)) (node (lf 35738222026805) (lf 1062977070778040484) (lf 116558702215196) (lf 35738222026805)) (node (lf 5839069255) (lf 1666398938913718322) (lf 548928) (lf 5839069255)))) (node (node (node (lf 9463472261) (lf 1679555) (lf 8523833435) (lf 15301640259)) (node (lf 32437673615379) (lf 12544200348022960848916) (lf 3277107) (lf 32437673615379)) (node (lf 15906218149) (lf 69825498701855) (lf 3391859) (lf 15906218149)) (node (lf 1135011022429913260) (lf 136904835899561) (lf 876574) (lf 1135011022429913260))) (node (node (lf 11342520453) (lf 15906513101) (lf 1153060609606779068) (lf 136352864600136)) (node (lf 53330676293663) (lf 14564368585) (lf 3375433) (lf 53330676293663)) (node (lf 3288719377) (lf 1585320401323032608) (lf 3473789) (lf 3288719377)) (node (lf 565315) (lf 68726792429645) (lf 17046683683) (lf 565315))) (node (node (lf 25840603766799) (lf 5436465225) (lf 141304358969569) (lf 16912449622)) (node (lf 95119098552453) (lf 53332555767885) (lf 3359063) (lf 95119098552453)) (node (lf 103366241173668) (lf 827491) (lf 123154966773776) (lf 103366241173668)) (node (lf 97926681115943859833552900) (lf 7449747505) (lf 12080144436) (lf 97926681115943859833552900))) (node (node (lf 14295408773) (lf 1008921229322190992) (lf 3547567) (lf 16913358972)) (node (lf 1044928033423917192) (lf 123709890928797) (lf 3391845) (lf 1044928033423917192)) (node (lf 68723570860061) (lf 1612349146718289990) (lf 10469859356) (lf 68723570860061)) (node (lf 5839052807) (lf 1859795) (lf 704576) (lf 5839052807)))) (node (node (node (lf 11074183301) (lf 1794255) (lf 16980598971) (lf 16643981379)) (node (lf 85837127663781805736280084) (lf 972894631594852500) (lf 3522869) (lf 85837127663781805736280084)) (node (lf 1433647) (lf 52232641437727) (lf 3424633) (lf 1433647)) (node (lf 69823350956091) (lf 909419) (lf 17046683678) (lf 69823350956091))) (node (node (lf 13490069641) (lf 6376005711) (lf 1720444884832075870) (lf 123159530176596)) (node (lf 15100813469) (lf 16711950553) (lf 3490121) (lf 15100813469)) (node (lf 97318390276241) (lf 123709890961617) (lf 3383707) (lf 97318390276241)) (node (lf 1614019) (lf 139104127590573) (lf 1597608) (lf 1614019))) (node (node (lf 7674638247921714299016) (lf 6510223433) (lf 141304291852512) (lf 15772418144)) (node (lf 125905424130181) (lf 68725987057693) (lf 3490135) (lf 125905424130181)) (node (lf 1564851) (lf 59930162274341) (lf 139647641436176) (lf 1564851)) (node (lf 117111747289221) (lf 1657385143260479536) (lf 12080300084) (lf 117111747289221))) (node (node (lf 117110136348821) (lf 5839167571) (lf 3440925) (lf 139654620758136)) (node (lf 876603) (lf 139103053717661) (lf 3359079) (lf 876603)) (node (lf 68723839311917) (lf 1908841) (lf 139648446742556) (lf 68723839311917)) (node (lf 12101532530700077023300) (lf 2039929) (lf 1925184) (lf 12101532530700077023300))))) (node (node (node (node (lf 1597573) (lf 7969930299079227113608) (lf 17181909208) (lf 13423370312)) (node (lf 1319049) (lf 14698586323) (lf 3211559) (lf 1319049)) (node (lf 1417261) (lf 1826911) (lf 3309933) (lf 1417261)) (node (lf 139100906021045) (lf 860233) (lf 548894) (lf 139100906021045))) (node (node (lf 4764803079) (lf 6241787981) (lf 1711436586065690684) (lf 17047249022)) (node (lf 10551960982613844549658) (lf 188022327492678) (lf 3473729) (lf 10551960982613844549658)) (node (lf 11879702695) (lf 1843297) (lf 3187075) (lf 11879702695)) (node (lf 17114325167) (lf 1925347) (lf 13422362659) (lf 17114325167))) (node (node (lf 42333143965709) (lf 16040730831) (lf 1153061709118554334) (lf 138552693194836)) (node (lf 417827) (lf 6107586587) (lf 3342667) (lf 417827)) (node (lf 1532083) (lf 9445746397716005191888) (lf 3539327) (lf 1532083)) (node (lf 46734412161093) (lf 909391) (lf 15302197348) (lf 46734412161093))) (node (node (lf 46732801122323) (lf 114912858284177) (lf 3252619) (lf 15772450916)) (node (lf 1324083581831888902) (lf 105181121531399715726917660) (lf 3408225) (lf 1324083581831888902)) (node (lf 12819341499) (lf 128108474179749) (lf 10469531676) (lf 12819341499)) (node (lf 1630279) (lf 1007667) (lf 136351522422836) (lf 1630279)))) (node (node (node (lf 2483134469) (lf 8560262142083443753096) (lf 8523849851) (lf 1597526)) (node (lf 118757994430600) (lf 1531274456545771588) (lf 3244331) (lf 118757994430600)) (node (lf 12685025453) (lf 53332690001999) (lf 3457393) (lf 12685025453)) (node (lf 139100905971869) (lf 66527500738633) (lf 704542) (lf 139100905971869))) (node (node (lf 1188959098322862084) (lf 7315628109) (lf 141304224653501) (lf 125357748158536)) (node (lf 53328528793629) (lf 136904298930389) (lf 3178821) (lf 53328528793629)) (node (lf 16040583343) (lf 1585320401457348640) (lf 3391869) (lf 16040583343)) (node (lf 35738221944865) (lf 7315693645) (lf 15301640227) (lf 35738221944865))) (node (node (lf 95118293049477) (lf 16040845519) (lf 1148555359906676926) (lf 876630)) (node (lf 55528894275589) (lf 53332555817045) (lf 3473749) (lf 55528894275589)) (node (lf 3557072917) (lf 9445746397715736690848) (lf 109960827043856) (lf 3557072917)) (node (lf 55531042086981) (lf 131407344681134) (lf 16912810108) (lf 55531042086981))) (node (node (lf 12147990677) (lf 123709085524113) (lf 3449251) (lf 16643981419)) (node (lf 128104447385737) (lf 139103053766813) (lf 3514795) (lf 128104447385737)) (node (lf 35738222026781) (lf 1044961022799544484) (lf 10469687324) (lf 35738222026781)) (node (lf 47833655336967) (lf 2056419) (lf 1597504) (lf 47833655336967)))) (node (node (node (lf 10000343173) (lf 1794253) (lf 8523833403) (lf 15302418532)) (node (lf 14631256219) (lf 1531274456545656852) (lf 3309875) (lf 14631256219)) (node (lf 12684992653) (lf 69825364451415) (lf 3252619) (lf 12684992653)) (node (lf 1135011022429847708) (lf 128108474212521) (lf 1925150) (lf 1135011022429847708))) (node (node (lf 13490004101) (lf 14832738501) (lf 1139548160517701820) (lf 138551887888456)) (node (lf 53330676293661) (lf 16711885013) (lf 3408201) (lf 53330676293661)) (node (lf 4362477613) (lf 123710025212121) (lf 3506557) (lf 4362477613)) (node (lf 581699) (lf 68726792429613) (lf 12080971828) (lf 581699))) (node (node (lf 43432789811215) (lf 6510223439) (lf 141304224751841) (lf 17046683734)) (node (lf 125905692598437) (lf 68725987057749) (lf 3408215) (lf 125905692598437)) (node (lf 103366241173652) (lf 128658163130562) (lf 125353990062096) (lf 103366241173652)) (node (lf 125908377215173) (lf 7315529777) (lf 13087703092) (lf 125908377215173))) (node (node (lf 14295670933) (lf 1008921229322158224) (lf 3383707) (lf 17046683755)) (node (lf 1044931881915957384) (lf 139103322218701) (lf 3424613) (lf 1044931881915957384)) (node (lf 35738221977645) (lf 1612349146718289958) (lf 15771861020) (lf 35738221977645)) (node (lf 13826056386) (lf 1859763) (lf 15033172032) (lf 13826056386)))) (node (node (node (lf 13221666949) (lf 1925327) (lf 17114816699) (lf 16644595832)) (node (lf 85837127663781805736230924) (lf 990909030104334484) (lf 3391803) (lf 85837127663781805736230924)) (node (lf 3288719399) (lf 69825364418591) (lf 3449251) (lf 3288719399)) (node (lf 35738356146207) (lf 876643) (lf 1376291) (lf 35738356146207))) (node (node (lf 110512261177481) (lf 7449731143) (lf 1720444884832075838) (lf 125358553464916)) (node (lf 15100813457) (lf 16711885001) (lf 3162443) (lf 15100813457)) (node (lf 3959857203) (lf 141302345474265) (lf 3408255) (lf 3959857203)) (node (lf 1630403) (lf 1067481769849749676) (lf 13423149128) (lf 1630403))) (node (node (lf 7674638256168252833928) (lf 53331750363153) (lf 141304157634784) (lf 136354475212896)) (node (lf 125905692565637) (lf 68725718556749) (lf 3539287) (lf 125905692565637)) (node (lf 1564839) (lf 13134568226422340206660) (lf 10469228572) (lf 1564839)) (node (lf 125908377182341) (lf 1657385142991847472) (lf 123157382692916) (lf 125908377182341))) (node (node (lf 117110136283269) (lf 6107603027) (lf 3522845) (lf 139654889193596)) (node (lf 10994736881380318609442) (lf 9298167940976811344076) (lf 3408231) (lf 10994736881380318609442)) (node (lf 68723839311901) (lf 860261) (lf 286750) (lf 68723839311901)) (node (lf 12101532526851584983048) (lf 25233924200) (lf 16643981376) (lf 12101532526851584983048))))) (node (node (node (node (lf 1589380) (lf 8560226109437932765320) (lf 16712007896) (lf 14227767363)) (node (lf 1777825) (lf 119860996235458) (lf 3227943) (lf 1777825)) (node (lf 7315267629) (lf 53332690034775) (lf 3285391) (lf 7315267629)) (node (lf 139100906021021) (lf 8121032777) (lf 1597470) (lf 139100906021021))) (node (node (lf 4765048839) (lf 6241755205) (lf 1711436586065559612) (lf 116561655005256)) (node (lf 10551960982613844549646) (lf 188022797295686) (lf 3506497) (lf 10551960982613844549646)) (node (lf 11879702671) (lf 53332690051105) (lf 3219847) (lf 11879702671)) (node (lf 35738356260913) (lf 2056427) (lf 14227767331) (lf 35738356260913))) (node (node (lf 9887797121270329483268) (lf 14966972615) (lf 1153061709118554302) (lf 139652204838996)) (node (lf 811043) (lf 14967087323) (lf 3375445) (lf 811043)) (node (lf 1482805) (lf 8302034753247350751392) (lf 11275468816) (lf 1482805)) (node (lf 55530505183301) (lf 909359) (lf 1376363) (lf 55530505183301))) (node (node (lf 46732801187861) (lf 123709085573265) (lf 3326211) (lf 136354743648356)) (node (lf 11745435815) (lf 123709890978005) (lf 3440993) (lf 11745435815)) (node (lf 12685107355) (lf 130307497435301) (lf 13087506460) (lf 12685107355)) (node (lf 47834058006599) (lf 811091) (lf 138550545711156) (lf 47834058006599)))) (node (node (node (lf 4630683653) (lf 12175328519692063703106) (lf 8389615707) (lf 15033172035)) (node (lf 32437673631771) (lf 1531274456545771540) (lf 3309867) (lf 32437673631771)) (node (lf 15906250925) (lf 69825498701911) (lf 3482023) (lf 15906250925)) (node (lf 139100905906333) (lf 8121032777) (lf 15033171998) (lf 139100905906333))) (node (node (lf 9731907717) (lf 14027432133) (lf 1153060609606910172) (lf 13422649416)) (node (lf 35736342749201) (lf 15101272277) (lf 3227973) (lf 35736342749201)) (node (lf 1450033) (lf 12986944728738600452128) (lf 3416479) (lf 1450033)) (node (lf 11806208975238779502624) (lf 8389501005) (lf 16643981347) (lf 11806208975238779502624))) (node (node (lf 112710479093893) (lf 1712209) (lf 141304359002361) (lf 1925206)) (node (lf 10773348923200854310916) (lf 68725987057755) (lf 3490133) (lf 10773348923200854310916)) (node (lf 11363464594523139899412) (lf 9445746396616225063072) (lf 116557896908816) (lf 11363464594523139899412)) (node (lf 97926090784102505085681668) (lf 7449976913) (lf 17047027838) (lf 97926090784102505085681668))) (node (node (lf 14295474325) (lf 1008921229322191048) (lf 3482023) (lf 16644923512)) (node (lf 792726454291169416) (lf 123709890928845) (lf 3539297) (lf 792726454291169416)) (node (lf 68723839311931) (lf 1062975421309026468) (lf 123155772080156) (lf 68723839311931)) (node (lf 4899528711) (lf 2056403) (lf 13422362688) (lf 4899528711)))) (node (node (node (lf 11074084997) (lf 1925325) (lf 114248139091603012690067514) (lf 1597547)) (node (lf 1286173) (lf 990910679573217476) (lf 3424565) (lf 1286173)) (node (lf 15906349229) (lf 52232909938719) (lf 3375481) (lf 15906349229)) (node (lf 1564735) (lf 136904835670185) (lf 16643981342) (lf 1564735))) (node (node (lf 110512261111941) (lf 15906480325) (lf 1153060608667254972) (lf 139651399532616)) (node (lf 53330676293649) (lf 136904298930377) (lf 3424585) (lf 53330676293649)) (node (lf 4362477585) (lf 141302345490649) (lf 3539325) (lf 4362477585)) (node (lf 680003) (lf 110016824868412175078228012) (lf 1376320) (lf 680003))) (node (node (lf 13825851535) (lf 5436448841) (lf 141304291885304) (lf 125359358771296)) (node (lf 99517145063557) (lf 53332555767837) (lf 3424599) (lf 99517145063557)) (node (lf 99517749035156) (lf 1876069) (lf 136349106503696) (lf 99517749035156)) (node (lf 117111478853765) (lf 7047094321) (lf 109963242962996) (lf 117111478853765))) (node (node (lf 99516339626117) (lf 1008921229187940496) (lf 3178761) (lf 17047576702)) (node (lf 1044931881915941000) (lf 139103322218653) (lf 3457381) (lf 1044931881915941000)) (node (lf 35738221977629) (lf 1612345847780524070) (lf 136349911810076) (lf 35738221977629)) (node (lf 1646665) (lf 1728691) (lf 15301640256) (lf 1646665)))) (node (node (node (lf 13221798021) (lf 1794243) (lf 2072701) (lf 16912449603)) (node (lf 103914654638229) (lf 990910679573102740) (lf 3350935) (lf 103914654638229)) (node (lf 4228243495) (lf 140202833862875) (lf 3473785) (lf 4228243495)) (node (lf 69823350956063) (lf 1007723) (lf 12080021539) (lf 69823350956063))) (node (node (lf 13490266249) (lf 7449862223) (lf 1720444884831944766) (lf 14227955796)) (node (lf 123156108116112) (lf 1117015867454554312) (lf 3244363) (lf 123156108116112)) (node (lf 11289668610479358230546) (lf 141302345474257) (lf 3441023) (lf 11289668610479358230546)) (node (lf 1728707) (lf 1135037413930401964) (lf 14228455508) (lf 1728707))) (node (node (lf 3422724115) (lf 5436416017) (lf 3162371) (lf 138553498501216)) (node (lf 125906229436549) (lf 51132995575837) (lf 3277149) (lf 125906229436549)) (node (lf 12752142502) (lf 13134568226422340206628) (lf 11275567132) (lf 12752142502)) (node (lf 7822338331541218279556) (lf 1657384043480219696) (lf 125356405981236) (lf 7822338331541218279556))) (node (node (lf 1319061) (lf 5704933395) (lf 3440927) (lf 1319061)) (node (lf 1433773) (lf 9298167940976811344028) (lf 3424615) (lf 1433773)) (node (lf 68723570810925) (lf 8121032805) (lf 1376286) (lf 68723570810925)) (node (lf 12101532530700077023240) (lf 141303956185305) (lf 16912449600) (lf 12101532530700077023240))))) (node (node (node (node (lf 1089541) (lf 8560262138234951729288) (lf 140754200363224) (lf 14228676692)) (node (lf 1777801) (lf 1744981) (lf 3260711) (lf 1777801)) (node (lf 3020201997) (lf 69825498701915) (lf 3375473) (lf 3020201997)) (node (lf 103915996946589) (lf 8121032805) (lf 13422362654) (lf 103915996946589))) (node (node (lf 1122313) (lf 7315497029) (lf 14020088513050138345532) (lf 13422477384)) (node (lf 1318945) (lf 1540282755446358086) (lf 3522881) (lf 1318945)) (node (lf 16040468655) (lf 1585320401457348688) (lf 3309947) (lf 16040468655)) (node (lf 4362592289) (lf 1941613) (lf 704547) (lf 4362592289))) (node (node (lf 86321394720901) (lf 16040714439) (lf 1153061709118423230) (lf 15033172054)) (node (lf 1351717) (lf 14967070875) (lf 3391829) (lf 1351717)) (node (lf 29140480991253) (lf 9445746397716005191840) (lf 98965710602256) (lf 29140480991253)) (node (lf 55531042054213) (lf 8523735119) (lf 1925288) (lf 55531042054213))) (node (node (lf 46732801122309) (lf 123709085556937) (lf 3350935) (lf 138553766936676)) (node (lf 11678318759) (lf 139103322218715) (lf 3473761) (lf 11678318759)) (node (lf 1548349) (lf 1062977070778040516) (lf 109961632350236) (lf 1548349)) (node (lf 5302198343) (lf 679987) (lf 139650057355316) (lf 5302198343)))) (node (node (node (lf 4630814725) (lf 1695949) (lf 8389615675) (lf 15033983072)) (node (lf 50029859676187) (lf 1531270608053633044) (lf 3326251) (lf 50029859676187)) (node (lf 12684992677) (lf 53332690001951) (lf 3359091) (lf 12684992677)) (node (lf 851282596235411612) (lf 136904835899593) (lf 15301640222) (lf 851282596235411612))) (node (node (lf 110510650499205) (lf 14832771277) (lf 1153060609606910140) (lf 15772221512)) (node (lf 53328528793617) (lf 136903762026697) (lf 3342661) (lf 53328528793617)) (node (lf 4362477615) (lf 1585320401457250336) (lf 3441021) (lf 4362477615)) (node (lf 1597507) (lf 8389500973) (lf 16912449571) (lf 1597507))) (node (node (lf 918828892453732493) (lf 53331750412361) (lf 141304359002337) (lf 16643981398)) (node (lf 99517413531813) (lf 68725718605909) (lf 3539285) (lf 99517413531813)) (node (lf 103915996881045) (lf 1859683) (lf 9664380944) (lf 103915996881045)) (node (lf 97926681079912863791333380) (lf 7449944145) (lf 12080119860) (lf 97926681079912863791333380))) (node (node (lf 12147925125) (lf 941365585509941392) (lf 3514795) (lf 16912449643)) (node (lf 1044931881915957412) (lf 139103322218709) (lf 3375461) (lf 1044931881915957412)) (node (lf 68723570860085) (lf 1062977070777794724) (lf 125354795368476) (lf 68723570860085)) (node (lf 5839118407) (lf 2056371) (lf 14227767360) (lf 5839118407)))) (node (node (node (lf 13221568645) (lf 1695939) (lf 17114833147) (lf 1925315)) (node (lf 51129237069845) (lf 990910679573217428) (lf 3506485) (lf 51129237069845)) (node (lf 15906218125) (lf 69825364418639) (lf 3408249) (lf 15906218125)) (node (lf 35738356244511) (lf 893035) (lf 16912449566) (lf 35738356244511))) (node (node (lf 11342585993) (lf 15906480269) (lf 2089087) (lf 14227783764)) (node (lf 10805813393) (lf 15101272265) (lf 3457353) (lf 10805813393)) (node (lf 97318524493969) (lf 123710025113761) (lf 3359103) (lf 97318524493969)) (node (lf 811075) (lf 139104127590605) (lf 1376323) (lf 811075))) (node (node (lf 7674566190327676371080) (lf 6510223437) (lf 141304291885280) (lf 15033262176)) (node (lf 125906229469349) (lf 68725987057741) (lf 3473751) (lf 125906229469349)) (node (lf 103366241058964) (lf 59930162520133) (lf 138548129792016) (lf 103366241058964)) (node (lf 125907571875973) (lf 1657385143260479568) (lf 116560312827956) (lf 125907571875973))) (node (node (lf 117108525670533) (lf 1728595) (lf 3326221) (lf 138555109113976)) (node (lf 876591) (lf 139103053717709) (lf 3506533) (lf 876591)) (node (lf 68723839311925) (lf 1612349146718060582) (lf 138548935098396) (lf 68723839311925)) (node (lf 57729796874309) (lf 137454121795762) (lf 876608) (lf 57729796874309)))) (node (node (node (lf 7231862348606289805445) (lf 1053962173398220994) (lf 68727732019293) (lf 16913031292)) (node (lf 8117288054694580748428) (lf 1540282755446358086) (lf 3375425) (lf 8117288054694580748428)) (node (lf 7449468967) (lf 140202833862863) (lf 3506553) (lf 7449468967)) (node (lf 69823216705567) (lf 1941739) (lf 524323) (lf 69823216705567))) (node (node (lf 1155085) (lf 14027448519) (lf 1720444884026638398) (lf 15772319828)) (node (lf 303139) (lf 6241869851) (lf 3260747) (lf 303139)) (node (lf 1482931) (lf 141302345474209) (lf 3473791) (lf 1482931)) (node (lf 1859779) (lf 1957999) (lf 1376342) (lf 1859779))) (node (node (lf 1220629) (lf 6510223377) (lf 3187075) (lf 139653010145376)) (node (lf 1026915284316102788) (lf 68725718556701) (lf 3318163) (lf 1026915284316102788)) (node (lf 8120705077) (lf 13134550210374361710628) (lf 98966515908636) (lf 8120705077)) (node (lf 8412634141899923931268) (lf 1007715) (lf 12080472116) (lf 8412634141899923931268))) (node (node (lf 1220745) (lf 6107619411) (lf 3522847) (lf 1220745)) (node (lf 1532079) (lf 9298167940976811278492) (lf 3457383) (lf 1532079)) (node (lf 68723570810909) (lf 7047258185) (lf 12080021534) (lf 68723570810909)) (node (lf 12101532530700077006856) (lf 140754200363224) (lf 17046683712) (lf 12101532530700077006856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7a20ac39d0829 0x3540ab467d83d2 0x102c21e467f80ea 0x1a0e13c82a08d03) (w 0x132c21083e10515 0x13d4235846d0a5e 0x71c1c4836109e6 0xf8421e446d8752)) (q (w 0x1a1e29684f08d0b 0x14e426846898a12 0x14aa346c4b10d17 0x1a46271868f8a5a) (w 0x1a5619586938842 0x24a34bc3c10875 0x24e04f80a102ca 0x59621683ed052d))) (q (q (w 0xa3234cc4170859 0x14e429b469b84f2 0x10f434fc5290d3b 0x1a86205831b084a) (w 0x1084351c68f0a11 0x141424346a587ae 0x1a9e2268698890f 0x1aa62fe84530be5)) (q (w 0x175a355c35106e1 0x1ab62f185d5055e 0x1abe15982bb0c49 0x1abc31882b10c81) (w 0xaec15c86288d5f 0x196c15b86308d63 0xac42eb46b38d62 0x1cc14b46b58baa)))) (q (q (q (w 0x134429c84c48d6f 0x11cc28783e88d73 0x128629684a08a1f 0x17fc35dc44d0bf9) (w 0x16f415685c08d7b 0x1b0620b84308d7f 0x14dc361c53909c1 0x10c2363c32f0d8b)) (q (w 0x1b2622784170312 0xcba365c44d07fd 0x13a419746cd89c2 0x129625286cf88de) (w 0x135a368c6bd0bf5 0x101a369c4ff0a1a 0x14b426346d5872a 0x17d236cc4e30daf))) (q (q (w 0x1b6e2da85fb0722 0x134236ec39306cd 0x138c19846c38d86 0x1b8626384690dbf) (w 0x1b8e23984d1053d 0x13a2372c6c3053d 0x12940d644e989d6 0x132628d84c8894b)) (q (w 0x11e604d829108f2 0x17ca363c6c70879 0x197a373c5ed056e 0x10ba374c635056e) (w 0x14e424f442f882e 0x1bb622786c08dd7 0x15a2377c5390a51 0x178a378c55f00e6))))) (q (q (q (q (w 0x10fa379c5d50576 0x1cc2d946f58782 0x14e428346f78b7a 0x1bee1ca84048df3) (w 0x130237ec68907b9 0x3ec106848d09be 0x1bfe0678156891b 0x123e07d8467091d)) (q (w 0x1bc4035806d0bad 0x1c0609f81528de3 0x8b6103822d0411 0x132a30dc61b0009) (w 0x54a381c4f50a1a 0x68408047058316 0x1bae37585368343 0x1332383c6e10525))) (q (q (w 0x1134200470989d6 0x1c3605c85f28e17 0x1462387c0b90b19 0x1b5c28b47118a36) (w 0x1c5629c84f88e27 0x104421e471789de 0x14de37c85368e33 0xa8237cc71307f5)) (q (w 0x1614002471b8d0a 0x1c1609f87048b0b 0x14ba311c6230009 0xea4214471d8a36) (w 0x1c8616c84248e3f 0x14aa391c2c90849 0x1a404544a18942 0x1c9e15784048e4b)))) (q (q (q (w 0x14f4394c51b09a9 0x12d2396c29f0e57 0x1cbe27284b58a36 0x1cce197873183fa) (w 0x118239ac4170885 0x4441de47378a26 0x40239cc36706d6 0x12f20c1c1830312)) (q (w 0x1cde10680010e6e 0x1092349c693064d 0x1cf6198873b8d22 0xd7239fc5130979) (w 0x4fc0aa474187be 0x1d16186829e8e87 0x1d1e263852d0965 0x6160c2818d0201))) (q (q (w 0x1b1e0ce83110d8d 0xd6a232c46708c9 0x131c278828b07ca 0x1362233c4b308d2) (w 0x1d438244d989d6 0x13c6205842080eb 0x1d2616a80650519 0xcc23a5c259065d)) (q (w 0x1b94195474d8d22 0x17d40e385ec8dcb 0x1d4636c832a8e9f 0x40239dc73b0655) (w 0xebc21147538836 0x12e627584b88eab 0xa2a275c25f065d 0x13242974757838e)))))) (q (q (q (q (q (w 0x10941f0828c8eb3 0x11bc29784cd0eb7 0x11ae24a849708d6 0x118623184610001) (w 0x1772231c3a90c55 0x1082237c5d5038e 0x4fc0a84495844e 0x11c62388498892f)) (q (w 0x7e224cc72f0661 0x122c07d44cd84b2 0x1d763ac828c8917 0xf7c1ad475f8842) (w 0x12f625e820c8ec3 0x6060c381810201 0x10a23b1c5f90ac2 0xf8421244a18942))) (q (q (w 0x11a4263852b0516 0x142e286850a88d3 0xcc41ee852b89ce 0xcc439781f88ecb) (w 0x9640e383890e5f 0x71c1c481f88ecf 0x199c22686688ed3 0x1db616a87068ed7)) (q (w 0x54a3b7c6870965 0x43c0a947718032 0x1dd628684b68ee7 0x23bbc3b906d1) (w 0xcaa22ec45f08ba 0xe943a9445f85aa 0x11cc26882a28ea7 0x1de61468473898a)))) (q (q (q (w 0x1d123bdc4170889 0x1b0c197477d84f2 0xc342e6477f854a 0x9643bf47818b7e) (w 0x1e1601680568f07 0x10123c3c0b10af9 0xaec20247898566 0xb5437087488f17)) (q (w 0x11ac0a6478d84f2 0x5fc055873a8f1f 0x1e4e1d484208f23 0x5f61d7817d0845) (w 0xaec3cac03d0115 0x1e6609a81ac8f2f 0x1e4a3cdc17f0ac1 0x43c0c947938a66))) (q (q (w 0x101e15c84068f3b 0xa723cfc2b90809 0xf7c164835b0382 0x10a43ac828a8f43) (w 0x14e427747a3838e 0xc6c0ce843c8f4b 0x1a6c3ac84248f4f 0x1ea60bf806505be)) (q (w 0x11061b883df0881 0xa8c3d5c3e506e1 0x1ebe16f869a8f5b 0x12dc28684d70545) (w 0x1ec61e08438896f 0x12323d9c2df0519 0x14f2046c08d011e 0xaac201408f8a36))))) (q (q (q (q (w 0x1ede38e84f28f6b 0x125a3dcc3610846 0x1eee09f87718ee2 0x1ef634186b90519) (w 0x13e23dfc74f051d 0xea41b984230dde 0xe3c20244f986a2 0x1d763ae84248ddf)) (q (w 0x1f0e20587c185be 0x1f161bb86d30545 0x55a3e3c52d09f5 0x1dbc0fd47c9818e) (w 0x1f361f283748f97 0x13e23e7c01d01bd 0x1de23e8c40b0782 0x5523bcc27903d2))) (q (q (w 0x1f4e037808b002a 0xf623eac71706b9 0x99c1a646898d12 0x146c27942f385e6) (w 0x1f5e381835a89e7 0x13fa047c08f09f9 0xb7c3bc44ff8a1a 0x131e3e384c68fb3)) (q (w 0x7d413c846f051d 0x1f6e01987248f8f 0x108a028c0510119 0xea43dc47dd8752) (w 0xc6c2cb47b9838e 0x13d23efc6510cf6 0x58c3ce44f58a1a 0x1462286c15502a6)))) (q (q (q (w 0x14661fd84250e3a 0x1a2c28a471d8816 0xfec3f0c2a50f3b 0x1e7415047e383d2) (w 0x1f9e13c87e587f6 0x1fa6009801502ad 0x1c4e1fd87130519 0xa8c1af87a509a1)) (q (w 0x1e961a881e9038e 0xa623cec79d07f5 0xc6c3f347eb80e6 0x1fbe1f981508fdb) (w 0x21f9c3f302a9 0x674350400188ca 0x6860d181a088cb 0xd2a350c0dd02a9))) (q (q (w 0x25c05147f1849a 0x131423e828f0516 0x134426a85390a36 0x25e13c81c70542) (w 0x1114094c12902b9 0x10fa268c4170346 0x13561e081ad0dd6 0x55229cc35106e5)) (q (w 0x145c1fd46eb8ee6 0xc6c0ce84d48ee7 0x1f260b387c889ab 0x11960bd82df08c9) (w 0x6b4253c4a9094d 0x6740d647f38a86 0x1fde12e83dc8feb 0x13440c1808102a5))))))) (q (q (q (q (q (q (w 0xdd23fcc13f089e 0xa823fdc1e906a2 0xc6c3d3872b8e56 0x13440c147fd8816) (w 0x23c21f47ff827e 0x7a41e083771003 0x13f628d84fc86ef 0x1ef228dc0650f65)) (q (w 0x12840d647bd84f2 0x102c3dc44a18752 0x11fe254847e9007 0x159a402c40b0f4d) (w 0x111a403c63302f6 0x1cfc2564809832a 0x73e0e784ad841a 0xeea39fc7cf02a9))) (q (q (w 0x8d40aa86eb06ca 0x1adc14e816507ea 0x1f3e03982ad05de 0xbbc3e7839f02c9) (w 0xdb20b2c073055a 0x199a1f5c42d07d6 0x7ca3e7c633038e 0xe841e541f38376)) (q (w 0xd4e0df83528743 0x782142c1bd0509 0x6e40ee41e18372 0x77e0dc81de83bb) (w 0xef21ddc39f0775 0xe5c1da43bd873e 0x38e06080e2876b 0x74209ec0c30279)))) (q (q (q (w 0x6c40e641d18362 0x33605f80cc839b 0x1f421e5c37f0ff5 0xe2440147d186f6) (w 0x1e4616c87908ff7 0xdda3dcc3890f71 0xdec27c43778706 0x3ee24480fa89f3)) (q (w 0x4f2244c4910279 0x126c0b0413d8926 0x124625d820c82c3 0x832249c4bf0419) (w 0x130c106449b8982 0xfa628883e8841b 0x58220ac5270829 0x14b41f441618a5a))) (q (q (w 0x11ee254847a87d3 0x3ea248c5230921 0x144c24040fb8a4a 0x121628984848903) (w 0x126a249c5050925 0x127423b449b89be 0x127630b800488ef 0x1210bc2170009)) (q (w 0x6e400241bd837a 0x12a62d080048373 0x1225dc6150009 0x6ec00241af835e) (w 0x6fe0df80048377 0x12108c2110009 0x16e4002421d843a 0x13063098004897f))))) (q (q (q (q (w 0x12261c6030009 0x17ac00244df8c0e 0x144630f80048a0b 0x12289c60b0009) (w 0x174c00245238c1e 0x162b280048a4b 0x1b1a001c003043d 0xe143f1421f8162)) (q (w 0x14b61bf87a48a4f 0x159621483a706d9 0xa7414c82c907e2 0xa740ea81bc8b43) (w 0x174e17785b9852e 0x554375801501bd 0x19b4001861a802b 0x17ae286815c81bf))) (q (q (w 0x180e16f80650ef1 0xeec303c1150861 0x1bac0c981528c17 0x1fda20dc3ef0836) (w 0x1752307c1350752 0xc5424d461383d2 0x3540aa46158632 0x157a30fc13f0c2f)) (q (w 0x10b2363c17702f6 0x1e843ee460b8c16 0x1424343868f0852 0x2923d0c60f0752) (w 0x29402980a300a2 0x14e09a854a80a3 0x7323d2c1c10535 0xf7c21044ab8956)))) (q (q (q (w 0x1f8e343868f06ba 0x9ee13e827b0e6d 0xd7a13ec49903fd 0x17c1f28157018e) (w 0x1b5c34382930516 0x126620b84468527 0x83238cc3070e31 0xcaa39bc25304ae)) (q (w 0xc0c22143098612 0x140c1da47f7877e 0x1b1419543b58936 0xc1e16583070e32) (w 0xa32184c2cb0611 0x138436b869d0d0a 0x14e224dc32b09c6 0xf041b845038782))) (q (q (w 0xc282468586a2 0x11c017805a8d8b 0x200e12b83308e33 0xf5a0cfc19f0879) (w 0x16aa405c3970732 0x203605f80c506ba 0xf5a407c0c7092d 0xea41ad48118782)) (q (w 0x6c40db86110c3a 0x205620587dc9027 0x109231dc6430c76 0x5c60b88817881e) (w 0x20660da81b10515 0x340e68001095d 0xd441ad41cd8362 0x8941158360895f)))))) (q (q (q (q (q (w 0xe741cc8438844b 0x73614481cc9037 0x10b2115c22b06b5 0x1d84211481d874e) (w 0x207e00184c08ec3 0xd6a362c5f90d89 0x10ea410c3970736 0x13fc28e443b8826)) (q (w 0x193400185129047 0x1cc63988330904b 0xd6a413c4190865 0x1a1c41047b78f6e) (w 0x20ae226842e9053 0x11a2416c2d90655 0x12149c29302ce 0xd6a417c07900f6))) (q (q (w 0x78410348318d0e 0xe8c1a9422d845a 0x1b6636c828c86a7 0x4ac1d048338656) (w 0x11b6169846c906b 0xec60e283b106b5 0x6cc0d881f90c01 0x20e6072815c906f)) (q (w 0xfea28cc3e10a31 0xcac388c4e50e22 0x20f60bb84229077 0xbf241fc259064d) (w 0x1c1217ec3010426 0x2cc22f430180d6 0x2106035815288bf 0x100a421c4530805)))) (q (q (q (w 0x6a41ec4845856e 0x170c0d4c3a90fba 0x142c3cf8379071e 0x1a5c29d868f0a7e) (w 0x16d420583c1033a 0x11442e684530b96 0x12fa422c57d108a 0x114420148478fb6)) (q (w 0x1c4e13c87129093 0x16cc09f87d3097d 0xadc2da815f1097 0x16d2422c8450b92) (w 0x13542df484d82be 0x172c0bd88490b9a 0x1342427c843026a 0xe1c3f685cd089e))) (q (q (w 0x171c2e981830b7a 0x15142da884f0b92 0x15f405c855d0176 0x16fc0a982b7014e) (w 0x4fc25f86a10b86 0x39c0ae44d180fa 0x1434073c19301fe 0x1f4375815309a2)) (q (w 0x57c2d9813f0172 0x15142da884f0b92 0x2e405d857d0aba 0x64e15b8845014e) (w 0x134609f807d02a5 0x1a742df831b0e35 0x4d40d6849f0d16 0x29c22785cd033a))))) (q (q (q (q (w 0x16d405d85450afa 0x25a2e9c4d102ce 0x16fc2e1871b8636 0x4fc03e84bf0d42) (w 0x16f42e6819d014e 0x13442e981650ffe 0x2e42be855d0b6a 0xe141fd41658b8e)) (q (w 0x2a40ce871a89a3 0x15742e185b50b9a 0x1a842df87f90d7e 0x15f403787d300ea) (w 0x171c09f8165097e 0x1d60c985bb0646 0xa720b2c2b91085 0x21342e445d385de))) (q (q (w 0x1d603a85b302ca 0x16fa38dc541087d 0xae442485cd08ca 0x15742be80750b96) (w 0x1dca3e9c5b50172 0x12fa149c1c70526 0x1ecc02f87ed8d42 0x146414985c30df2)) (q (w 0x1fb228cc13f05be 0xe1428c47f9827e 0x17240af85b31087 0x5ec0c985bb0fa6) (w 0x172c05c855d0b6a 0x39c0a947d380ea 0x1bdc09f86eb0a1a 0x2e42da815f0b66)))) (q (q (q (w 0x1722073c7d300ea 0x1f4c2de80e70f6a 0x127c34e869681cf 0x102c0ce8135035a) (w 0x1bda286c4510b9a 0x210e2d987d39086 0x16f414e86eb0e7d 0x1fe42e1838b0a32)) (q (w 0x57c2d9813f1086 0xcfc1a0850d0b92 0x15142da817b01ce 0x2e405d857d0aba) (w 0x172c0c985bb014e 0x5404540e780ea 0xd1200ac5b30dee 0x86410982c704de))) (q (q (w 0x440168093013e 0xb24035808b097e 0xe2c28c82930aba 0x1fa425f40118b76) (w 0x5ec2ae806b0116 0x4fc00a801102ce 0xa8a008c5c30b66 0x1454345801583d2)) (q (w 0x16fc04fc27907f6 0x170c1c580110d7e 0x1fb2008c5bb0646 0x9be2d9813f00d6) (w 0x15740bd87d30ff1 0x57c2d9801104de 0x1d42e581930b76 0xae4425401181ce)))))))) (q (q (q (q (q (q (q (w 0x2b4286840284df 0xa4e15c802d0a8a 0x1c42ae87d90b79 0xa4c045805f00d2) (w 0x5dc25f85bf0afa 0x442e482b904de 0x1d42e581930b76 0xf84213401181ce)) (q (w 0x13d438485310522 0x1dca03ac35b09ee 0x1c425f40e78d0e 0x9be345867c8327) (w 0xdba149c2b90805 0xae442442c7874e 0x4600885b48683 0x1a2c15082770531))) (q (q (w 0x2bc164832909c2 0x151414e830f04b6 0xb400b857d0b76 0x170425f85bf0066) (w 0x64e0c9808b0022 0x1384194c68b0541 0x14360f482a4884f 0x29c19584e10d16)) (q (w 0x1afe348832c8a33 0x16fc39fc30f0af9 0x1f4e00885c10ee7 0x16ea3ecc3e10541) (w 0xa5c0ea82c90a32 0x64c00885c10532 0xcba28cc7d3097e 0x7542dd8259084e)))) (q (q (q (w 0xea43db84288fd3 0x109c19547b782ee 0xa7416485c1084f 0x170405382770fd2) (w 0x1f4c25f81930022 0x64a28cc5bf0a32 0xcba0c9c51900fa 0xc3c2df45198e22)) (q (w 0x1fb616c883a8fd3 0x146c0bf83e10e75 0xb4c19584e30dae 0xe3412c85189087) (w 0x1a4016808a8a33 0x2ac057855d0a8a 0xb605384bf0afa 0x1a0a422c1e90efd))) (q (q (w 0x2112425c4c50d16 0x9bc270484f84b2 0x2c442785be90a3 0x214e2da80110b82) (w 0xcac271868f0e3d 0x5dc202838f0b86 0x17240c985bd05a6 0x442e080b102be)) (q (w 0x215642985bb0b6a 0x97c42380b70a89 0x9e43a4832f0aba 0x150436b84e90b7e) (w 0x6741e0843f0a76 0x172c201844d0b9a 0x16f442985bb10aa 0x2c40af85c90326))))) (q (q (q (q (w 0x1fa42da80110b82 0x64e2be80110b82 0x1122a2c25f07b9 0xc3c213404588ee) (w 0x16fc2be827908ef 0x97c3b247e9805a 0xb4c2e54847826a 0x442e087050fd2)) (q (w 0x64c2d9806b0b7a 0x964187884490a7 0xf0c0f3837090ab 0x67418886f490af) (w 0xf6c295833090b3 0x157416a87e890b7 0x214c00885bd0b82 0x214e16484268fd3))) (q (q (w 0xc3c3f5829d04ee 0x12fc2be801d0b7e 0x170409f8155005a 0x16cc3f480730022) (w 0xf84213402d8326 0x1f9a3f4c73b0327 0xdaa42ec5c306fa 0x217406e885f87e6)) (q (w 0xa2c0e087e706f2 0x9e415084d30dae 0x172415885bd0fa6 0x37601685bf0576) (w 0xb542e587050ab9 0x442e080dd05a6 0x37601682b10b7a 0x12fa3a6c74d0851)))) (q (q (q (w 0x376016808101ba 0x12323e9c38107f5 0x10f411d83c90826 0x1a2c34e829f087e) (w 0xf2628a87d28477 0x172406e884d0b65 0xc9a06ec02d0576 0xc9a388c30f0e22)) (q (w 0x1f3433e484d90a2 0x14f4394867c8f9b 0x102420b85cd087a 0x9e4428485d84f2) (w 0x4fc3b884be90c3 0x1dc62e4815f0b66 0x10c41648861107d 0x17340ce857c90c3))) (q (q (w 0x16f4430841710ba 0x442e082b30b7e 0x16d406e85bb005a 0x17043b985b50ee2) (w 0x1dc42da485d8022 0xa3c0a5835e8ee3 0x1a2c05886cc90c3 0x16d4431c2a10afa)) (q (w 0xacc2de82790f02 0x96401685bf089a 0x3742dd885d0ee2 0x1c6a3b8c0110b82) (w 0x19f438dc3c109b2 0x1a2c0d386cc8f03 0x217612c867d0f02 0x218636b868710c1)))))) (q (q (q (q (q (w 0x2196058830f065d 0x9642da873f10c5 0x442e080dd0b76 0x20ee164883a90c7) (w 0x742e1829b0716 0x4fc0aa84bf0ff2 0x1dcc2ae80b310cf 0x57c2d986f70316)) (q (w 0x9e42de82b30b92 0x442e0886304ee 0x16d406e85bb005a 0xca22aec5bf0ee2) (w 0xfec433851504ee 0x15f42e180b10716 0x1fe42df82bd0ee6 0x17242dd85c10102))) (q (q (w 0xb42e4815f0b66 0xe2e00885b501ba 0xc9c1ef81f706e9 0x11a427f84e1084a) (w 0x134c26b868b0d1e 0x7a416982790cfa 0x1e1c39f86e483ef 0x16f4169827903d2)) (q (w 0xe2c01685bf0566 0x16ec2da855d0b96 0x4600885c101ba 0xca2016c12b0251) (w 0xcbc10f84e107c2 0x4a6369837081bb 0x1a743d8412b854a 0xf5a194c32f09c2)))) (q (q (q (w 0xf043d8838b8a6e 0x111c01687528abb 0x1eb2224c1a10892 0xa3a2bec68b0e2a) (w 0x11cc14745c38fae 0x59c407447384f2 0xd441bd835c8def 0xc1413f84268e7f)) (q (w 0xc43924753859a 0x1dce16988188ee3 0x13aa22fc30d08bd 0x75414e40af815e) (w 0x35c0ab407780ee 0x13602680928f0f 0x12623d6c6fb0b6d 0x8cc14c47f9889a))) (q (q (w 0x2c41954233852e 0x16de1c885b6901f 0x13321ddc2350775 0x204a266c1b10366) (w 0x18441c481f90ede 0x111a40cc1b10366 0x1c9a41ac443106a 0xaec37d4863872a)) (q (w 0x45e08b83bc90cf 0x1a12434c0bb0115 0x5e43aa486b89fe 0x4d412e83da82f3) (w 0xe0c34688368eab 0x6d430082590cfa 0x20c641884d2906f 0xf2237cc6f90515))))) (q (q (q (q (w 0x6cc1e4c2a30d16 0x1862436c609036a 0x16dc437c86d080a 0x1e763ce82a28b6f) (w 0x21c60da81b30c12 0x16dc30c886f06f2 0x183418788368b6f 0x21b430c82b90576)) (q (w 0x16de2c186090b6e 0xb241d386a70c41 0x1a2c3ab835b0e8a 0x12c440c86d70d0e) (w 0xe2426682590966 0x6dc0d881b50366 0x113420141b78c22 0x204c38187728963))) (q (q (w 0x21ac26b44cd8c3a 0x133425886210e8a 0xdec30881b50366 0x18440db86010576) (w 0x160c18782a6836f 0x13bc34581b50366 0xa9e1bc84b11026 0x188418687ad106d)) (q (w 0x18141598789054e 0x1e720dbc5b7036e 0x6cc0db8619070e 0x6de2db8611036a) (w 0x2072153c2b30805 0xfa2266c35b0592 0x208c1fd4601828e 0x6de0db86088e07)))) (q (q (q (w 0x13bc34e88050b05 0xde431085e91026 0xae42db84051092 0x6dc30681650c3a) (w 0xe1c30841b78c12 0x160e0db86190b6e 0x160c0db88710c31 0x160e1778294836f)) (q (w 0x16de177844f0d31 0x1bba308c07302a9 0xde420246218576 0x1d1606b87428ddf) (w 0x137a017c02f0405 0x137a3b9c63f0006 0x5040a8479d80de 0x7bc3be415181ae))) (q (q (w 0x1d2405587508f5b 0xaac1ff475185aa 0xea4073835a9027 0x20661c1885681cf) (w 0x20760808185104d 0x208e03180670001 0x1dea413c2d308d1 0x58c08048378342)) (q (w 0x215e218842d022a 0x1c86205817f0e41 0x21ae01e82b10115 0x30443383770b45) (w 0x14b613c852c86ef 0x1a82436c3950b35 0x42c076486f80de 0x213612c884c90e3))))))) (q (q (q (q (q (q (w 0x31406081e906e9 0x21d615987ea90e7 0x31406083c106e5 0xea4406487786f2) (w 0x1ec30b480d8b56 0x2fc0e3835e80f7 0x1bc30f4879818a 0x3c2254c4a910f7)) (q (w 0x1f92009c0d50026 0x166a43ec44b0606 0x2ac24d44a98952 0xdca24dc2d50622) (w 0x114420048019002 0xea43ea887290ff 0x168c2cd83910b56 0x31405f837910da))) (q (q (w 0x102c18684388fab 0x1a6e169869a90db 0x2032440c25b0661 0x1672406c3790722) (w 0x220e2cf84a902be 0x1a1c2cd880d0f11 0x221644185ac901b 0x1f4a406c5a5101a)) (q (w 0x166a443c80d0a2e 0x21cc2d148898df6 0xacc40684fb1112 0x20362d288870b5a) (w 0x169439383830b45 0x20341bc88870b5a 0x1c5e38b88788e4f 0x1e3a406c14302b9)))) (q (q (q (w 0x12a42ce80bf0186 0x16b43ea84008f1f 0x2fc23648799106 0x11443fd85b088db) (w 0x1c9c05f846d0b52 0x167c0bb88830b5a 0x2fe43c84a90b3a 0x102c28785290fb9)) (q (w 0x31406184510b62 0x29c23b857a8187 0x1e3c02f859b0f2e 0x168c06185a905a6) (w 0x16740bb8279017e 0x220c2d6859f0952 0x15ea05fc8790e4e 0xae42d481f7061e))) (q (q (w 0x12a42ce81770182 0x18842d187270b3e 0x220c2d680bf0b56 0x2fc3ea8404817f) (w 0x1e5205fc8830b5a 0xb4440140c1856e 0x168c38b88728187 0xde41c883950b56)) (q (w 0x316442859b0802 0x166c433885d0b45 0x16a42cf85b1061a 0x9e40628453089a) (w 0x31605f85af110a 0x7de06287890b49 0x21dc19784e90a01 0xddc2d181a704b2))))) (q (q (q (q (w 0xc340fb859b072a 0x16a425885b10b3e 0x3142d281650566 0x2fe44280bf0b5e) (w 0x169a062c1e3040d 0x740ee40bf817e 0x45e11b8116834f 0x14e20eec0730f39)) (q (w 0xdec34241f786fa 0xdde1c4860e846f 0xed220dc4170835 0xe1c07343b5872e) (w 0x37618680dc81cf 0x9ce13a820f04e5 0x8b213ac30d0f01 0x83200dc2070036))) (q (q (w 0xa3a116c2cb05a2 0x113c39a446d8c02 0x12a617a856088ef 0x3ba2bdc06f0a09) (w 0x1d643d9459b8722 0x16761f183e7084a 0x8cc00e836303bd 0x9641d4874c83bf)) (q (w 0xd8e0f483708467 0x9dc3d2437186a2 0x1454345829f03f2 0x207a2cfc51f0972) (w 0x105c1fb45a38cc6 0x169e01080e28b4b 0xf940e283ab06b5 0xb6c24a828a8b53)))) (q (q (q (w 0x1ea24ac68f0dae 0xc3c329407b827e 0xc342cc45ab8622 0xa922d5c5ab0b16) (w 0x1d043ee45ad8d86 0xc9c36186828b5f 0x47c1ed45b185a6 0x4141da411b8236)) (q (w 0xba307c3d707b6 0xc4c21c402f83aa 0xc5c24644118822 0xcaa189c0bf0626) (w 0x232111c32f0446 0x2fc22e408d817e 0x9ee05f827a88bb 0x1182000c0bf0001))) (q (q (w 0x2fc0284461817e 0x123e05f848e80a3 0x3ea245c0bf0915 0x2fc24640fb817e) (w 0x73605f81cc891b 0x208a11dc0bf0475 0xe4420240bf817e 0x18dc159864e8d0b)) (q (w 0xc443a546c387f2 0x2c442c854109d2 0x53404881cc8e2f 0x104c09d8161065a) (w 0xd7c07d83d30756 0x38c063848306ba 0x14e4070802501da 0x4bc09983c1006e)))))) (q (q (q (q (q (w 0x18ac0298351046e 0x11c418887170c5a 0x14f427e853b0d0e 0x6b4096854109d2) (w 0x441ca839106f2 0x67442c8543094e 0x96426140918162 0xd4440040fb90ce)) (q (w 0x9641e883d50c56 0x3cc07080fb01b2 0x13a4197886701ea 0x4404883110a82) (w 0x150c25381ad025a 0x246058819d10b2 0x24401b825900a5 0x1504274832f10ce))) (q (q (w 0x129c0d680110622 0x2c40ce88590a86 0xa3c05f820c80a7 0x1df413c87ad03e2) (w 0x81435781c1060e 0x6dc32781f30412 0x15d2048c1f50cd6 0x34c1b28677103a)) (q (w 0x740f082d305aa 0x82410282b10d5e 0xf40fa82c90cda 0x78c152864e803b) (w 0x394048820f003a 0x7601e80f501e6 0x74048c2590c61 0xcac1978223049a)))) (q (q (q (w 0x1ca429d86d70622 0x4b42a084e90a7a 0x57c0298011035a 0x67442c8543094e) (w 0xe4c048401d8162 0x1a1c1e9873e81a7 0x3ce06986650a76 0xf407680e10a05)) (q (w 0x3cc063809106f2 0x14f427e80d30cca 0x14c00e832f025a 0x13a40d6815f0022) (w 0x21642a18541094e 0x760588311033a 0x14e245848501c5 0x24618282cb1065))) (q (q (w 0x148a069c7710c35 0x1a0a079c6590006 0x410640fb8e52 0x93c0f281f88003) (w 0x586059882c8277 0xdba0e6c7cb06b5 0x3fc0c740db81b6 0xc1425e40ff81fa)) (q (w 0x68422541e18616 0x1c4158829c840b 0x69c1b4420983aa 0xe8c1cf821506ce) (w 0xb7c1d48074834f 0xe44200407582fe 0x8561d7848c841b 0x7e2111c0710115))))) (q (q (q (q (w 0xe94216431183d2 0x4fc3084367873e 0xf460af85f88747 0x19c21e9c87b0939) (w 0x7a43e6436786ce 0xb24169836687ab 0x198c1d4867086cf 0x164a238c391089a)) (q (w 0x9e43ab44838162 0xf5224ec2ef0c7e 0x12321eac68b0e2a 0x7a42394503878a) (w 0x198c346876888e7 0x69c12c81e90cfa 0x1e2c31f82790c5e 0x113433a864d061a))) (q (q (w 0x1e2420084530cb2 0x184638a83628a87 0xcbc19484e107be 0xc341e082590706) (w 0xea40e384668653 0x7a41c186630ed2 0x193431781a704b2 0x18fc16984050576)) (q (w 0x69e2a186710f12 0x69e0d3879f0cb1 0x13f433e83e506c5 0xc34436853d0e52) (w 0x19340f4876888cf 0xe4433182a70c7e 0x12d40d383950c5e 0x196412c832709ca)))) (q (q (q (w 0x20d425883030666 0x69c1ca862f0436 0xe941cf842d0592 0x1c5e18683268a87) (w 0x127432c472784b2 0x140436b84e90e4e 0xf04164837109f6 0x10b42a186750c9a)) (q (w 0x198c1bc839f074a 0x69c1ca862f0722 0x9641b38326873f 0x86c1d288350606) (w 0x71c1ad84f709d2 0xe5431782a70c7e 0xe7c33883790752 0x69c1c8866306a2))) (q (q (w 0x86c1a086588437 0xf640d286968437 0x1a3c283853f0fba 0xea427d871509fe) (w 0x19320d2c40b0782 0xf041b3c1a506e2 0xe7c338821b0cea 0xe5431785f906f2)) (q (w 0x86e0d383910cc6 0x1a4c27083e104dd 0xc3c2c9426f864e 0x7e2137c25904de) (w 0x15ca1adc35b0ede 0xb2416c829d00da 0x7040e3863f04de 0xd441bc81e906b6))))))))) (q (q (q (q (q (q (q (q (w 0x1934331862f04b2 0x12c423886590ce2 0xff41ca839108a2 0x9be0d385c70436) (w 0x17e424183290c99 0x9bc33a84530cb2 0x171c1ca862f0436 0xd9c338421b834e)) (q (w 0x9bc33a83c10436 0xe441ca86630c5e 0x17e40d383790b8e 0x86e39687b0834f) (w 0x14f41f284fd06c5 0x7a41e087b10436 0x9be0e3828e8437 0x1ec20ccc1990875))) (q (q (w 0x9e424a43678816 0xe961e885e0873f 0x19b41d283d30021 0xf7c1b941a7834e) (w 0xf6a1d2c3c10f62 0xa8a11cc23d0472 0x8ac145423d83e2 0x1224287422b8396)) (q (w 0xb8a07cc39d01f2 0x3e2171c49309ba 0x103c21140f98736 0xf4e1e0860e87a3) (w 0xf721fec4150a1d 0x5b41e84415826a 0x7240f2800082db 0x10ee18085788393)))) (q (q (q (w 0x20da0cfc413033d 0x69c0d04413834e 0xb6c16784bc8343 0x120e25485f288e3) (w 0x12260cb819b0915 0xa8c0e181eb0391 0x72618a806304f2 0x122e2ff844f0be5)) (q (w 0x199c09f86a10a21 0x102422144938bca 0x4060d38100892b 0x6020c2c1a70309) (w 0x69c39c4181834e 0x60e0d38182893b 0xa254c1a70ffd 0x69c2244003834e))) (q (q (w 0x13760d388568893 0x73a0d3c1a70409 0x3600681b7002a 0x73e04580150dcd) (w 0x10a2102c0030a49 0x69a280c7e30f92 0x1ac0aa450f805a 0x150e2ed856d027e)) (q (w 0x54c0d3802d0305 0x197c09f84170dd6 0x164e0d084468ae7 0x171e22784170d92) (w 0xfec28b868f0a01 0x17c38945018752 0x17e602f85008bc3 0x17f2307c6b90029))))) (q (q (q (q (w 0xd7a280c5e10a02 0x13d40a5862f86a2 0x17b43a787570996 0x1c34060835504f2) (w 0x16d402f80650ac2 0x14042e787130be6 0x1592280c581061e 0x35c3c383f302ce)) (q (w 0x18fe18785808acb 0x3042f681c90b01 0x145434585f30bd2 0x173c03285610e1a) (w 0x1b5c14581c10aca 0xfec28b868f04f2 0x16d42fe85f500be 0x140638985010c7e))) (q (q (w 0x1c022b2c35106b9 0x17a602f84a98952 0x120c360818d0b25 0x17a42e780650ac2) (w 0xe82241c4170606 0x1c4a2c9c3490486 0x140424585ff0906 0xfe422d44838c7e)) (q (w 0x11c00f445b8646 0x14060af857e8917 0x5dc21445e9861e 0x4fc37584488c9b) (w 0x116c389805f0606 0x35c1c9885e88b7 0xc3c22d85008cb3 0x179a22dc5ab0906)))) (q (q (q (w 0xc288466382be 0x17e62fc87128cdb 0x17e42c783190019 0x1a2c02f80110e8a) (w 0x145c36b828b0a2a 0x17e6389827907f6 0x89c21481670e01 0x1a3c389805f0bf2)) (q (w 0xfec28b86d70516 0x59c0a945f984f2 0x4fc2fc82c1084a 0x145c347871300be) (w 0x1b1c38f42c187f6 0x176c23780c10172 0x17e6008815f06aa 0x1b1a006c2790019))) (q (q (w 0x175421480c10172 0xc5400681c3044e 0x17e42ed857f0632 0x9e436b828b0582) (w 0x145c34785150d16 0x116c389805f07f6 0x120c0af80110906 0x14440c0867e844f)) (q (w 0x83c1d042c181ca 0x44c0d3804f005a 0x144406a801f02ae 0x30405d80b90836) (w 0x1f3c2f0803d027e 0xd5437c85cb0382 0x197433d830304f2 0x1d12027c45b044e)))))) (q (q (q (q (q (w 0x172c02786670bc2 0x724319404f844e 0x15dc05c80c10b2e 0xa34145805f00ca) (w 0x145c28a86d70d16 0x197402783fb0bca 0x116c11385cb0c3a 0x105c287404f84f2)) (q (w 0x1bac0c185ab0227 0xc0c389805f02a6 0x113c25441c9827e 0x21ec31185e10ae6) (w 0x13c18181c90022 0x31606282a28393 0x22a113c70f0ab5 0x4f41fe445b806e))) (q (q (w 0xed41ab816b0c2a 0xf6c1ec81ad0442 0x157c2a38061026a 0x6dc05380b90176) (w 0x148425385150e26 0x1b5c145851d0a16 0xc6413c83fb0a2e 0xefc20e857f062a)) (q (w 0x684081819508ee 0x17a42ed844f0932 0x724181804f0906 0xd540e1800c809f) (w 0x13c060846f0baa 0x176c2bf8319062a 0x17c0e485e90b66 0xa2c28a868b0e26)))) (q (q (q (w 0x120c1fd85170dae 0x198c241815f04f2 0x60a006c4830392 0xc042cb404f8226) (w 0xc3c16982d50ab6 0xea41b04061801a 0x5ae06a8522827b 0x197424b8189009d)) (q (w 0x17040b5854305be 0x4fc030800d0606 0x1860d08838809f 0x5ae09f81870ec6) (w 0x1c040c380610301 0x6840c086fe80c3 0x7a426141878346 0x39415181810cfe))) (q (q (w 0x1ac09f818702ba 0x3041fd85150d16 0x62613c806b0172 0x33c0e4c87102ad) (w 0x4fc0ae80830342 0xefc0ad844a8107 0x15bc04180e10a72 0x1c5403e87450836)) (q (w 0x722041c3fb0a2a 0x140e4c0cf0062 0x88609f815d0342 0x159c11080e10795) (w 0x8863a280c10ade 0x1c54110806f0009 0x62404183fb0a2a 0x3418182df0022))))) (q (q (q (q (w 0x1c0c0fb4083809e 0x3840ad887d077e 0x61c160815c8313 0x14420c3c13f00d6) (w 0x4fc0ae81a10392 0x9e4249841b0312 0x1bc2884187830e 0x20c00885c7030e)) (q (w 0x341648303009e 0x20e187857e809f 0x184c1514187809e 0x2e413c85b30182) (w 0x157c1fd85150d16 0x340c385db05be 0x1a42924189809e 0xb7c2af81890393))) (q (q (w 0x11da0c4c04f001a 0x105c22381a30b26 0x68c26e41f7889e 0x113c160c4470443) (w 0x6242f28357882e 0xc0c02781870bb6 0x1232027c00d0592 0x57c2f94187832e)) (q (w 0xd860af85808313 0x13a1dac04f061e 0x15820c4c3b50312 0x1a40e743b58172) (w 0x141419182790062 0x16d41fd85150d16 0x57c0c48561076a 0x9841d041cf809e)))) (q (q (q (w 0xd5c2fe42618686 0x73c16f82c90606 0x13c0af8189001a 0x13e06b8496801b) (w 0x1ba40c4c7710c45 0xff643d8622839f 0x17fc331800d0b9a 0xc82006c7e7001a)) (q (w 0x111e24c877b0496 0x2dc197825f0a91 0x2d42754483814e 0xcdc0f982028927) (w 0x1d5c2c74337863e 0x184c37144a98b0e 0x13ae43d852289bb 0x1612287c31b0afd))) (q (q (w 0x44006831b0c3e 0xd8c1ef86968a43 0x148403785848a87 0x14863f3800d0636) (w 0x1a1c36b83510455 0x1484287800c8457 0x14861ef843c8a1f 0xc6c1b0850f0fcd)) (q (w 0x614050400d801a 0x19c230847086c3 0x11c6147828b00c6 0x12f2006c00d0fcd) (w 0x143e07184bd890a 0xe641fd86110a29 0x19fc25d45498736 0xb7c211857102ce))))))) (q (q (q (q (q (q (w 0x15ce2ef839d072e 0x38e24380e306e5 0x1a7421c831b0b21 0xe641ce83fb0a2a) (w 0x15cc3374373801a 0x17438982c90b8e 0xc3c32b80e301f2 0x1a3c1f487150b22)) (q (w 0x9e41fd85170a2a 0xe6c1cc80f7073a 0x177c1b986730b8a 0x8f202ec303001a) (w 0xfec02e85150d16 0x17da02ec7e704f2 0xe741cb842302ee 0x3042a4862c81c7))) (q (q (w 0x3de2b886570172 0x3dc07cc30f0b21 0x1742e2805f00ca 0x113c1a140f7801a) (w 0xf5c18d824d0ce6 0xe641cb82b70b22 0xb2407c86570606 0x38c33780f70e26)) (q (w 0x145c347851d0a16 0x27c316805d07f6 0x7da006c7e7001a 0x22a02ec2f50172) (w 0xae43cf874301d6 0x27e05c85950afe 0x3a6074813f0bd5 0x16542bf879f0e86)))) (q (q (q (w 0x27e2c6809f083a 0x3ae1ca82b50809 0x31c2c7852d0b0d 0x15fc3a1874501d6) (w 0x17c04f40f78b2a 0x27e18d830d001a 0x178c07cc1650bc9 0x16540b28596847b)) (q (w 0xc3418d809f0b1a 0x18433c409f801a 0x14b431a4061827e 0x3940ae81a30cd2) (w 0x54c07580c70302 0x4fc3a280610e86 0x1dc42924343801a 0x521b9c0b90572))) (q (q (w 0x7d430986ab0da6 0x121e15a86d48873 0xd442a4c8310029 0xe442ee846f0752) (w 0x121c2ea827910fe 0x15ce00685e308a2 0x179a2c8c39110fd 0x11221a1c3430ae6)) (q (w 0x184375867b08a2 0x882030c13f0e0a 0x1fe4227841705ea 0x1842f185e70bca) (w 0x197a030c00d0686 0x3940ae81a30b56 0x88609f81530302 0x112c14282190741))))) (q (q (q (q (w 0x45c00f428587ee 0xf6a224c36f0687 0x20c2ed444b8a56 0xc0c03082210107) (w 0x3b408581a080c3 0x185c30d422182ba 0xc3c2ca452b827e 0xb41a982848b27)) (q (w 0x188c20d81a1034e 0x1d143a186eb01aa 0xc0c02f8287027e 0x342b9823c805b) (w 0x18401685e70106 0x186a016c05f013e 0x1f3a041c00d10f6 0x199c1ef835f10ce))) (q (q (w 0x5740ca8681087a 0x1d14382818101ca 0x1d0c063813f02a6 0x1ff407b409f80be) (w 0x59428840f784f2 0x343a180d501ee 0x117c2c6428580be 0x117c00245c18ab6)) (q (w 0x150404f82850a46 0x1a2c26c868709c2 0x1d0c06a868309a6 0x27e016805f0106) (w 0x3de02f800d01ed 0x177414f86d3046d 0x114c20083910c26 0x9e407b85e501d6)))) (q (q (q (w 0x3404f85e3005a 0x15fc12c886481ef 0x1a2c27088670baa 0xb407b85db0d06) (w 0x27e006809f0bc6 0x3940ae81a30c45 0x1d0c0a980d50302 0x6f41fb40f7827e)) (q (w 0x354311841b06a6 0x4fc3a280f70e86 0x178a142c05f01ef 0x109a1a9c00d06e6) (w 0x184c3bf43f78162 0x17542bf80b104b2 0x176c00685e310ce 0xb404f828506a6))) (q (q (w 0x17541d487a286a7 0x1b1c16f85dd090e 0x178c11e859108a2 0x1374270423d8abe) (w 0xb54059832b10ce 0xd4c2af823d0bb6 0x27c14285e30bce 0xb60068279005a)) (q (w 0x1d0c0b280e90f3d 0x13642a0843c813f 0x102c0ae8683032a 0x1c140c085fd01ca) (w 0x1412074c13f02a6 0x8f602f874301aa 0x173a142c3950801 0x5ac2ff423d847a)))))) (q (q (q (q (q (w 0xb411e4095812a 0x5ae18d8594805b 0x8f606386870ac9 0x9e422f82d50db1) (w 0x102c0bd87c086a7 0x72c02184788837 0x1ff4311404385ba 0x5740d185110b0a)) (q (w 0x1d0c0c080d501ca 0x4fc03583011082 0x67424d418184f2 0x27c2c280050a46) (w 0x20c0c0874301aa 0x114c336409f805a 0x100c1a9841b01e6 0x1410e8211042e))) (q (q (w 0x27c13c806f0102 0x27e0c08083005a 0x1bc03f82210c45 0x68203fc14f027e) (w 0x1eec24b8623019e 0x1fe09f815d00fe 0x219c16f87790985 0x1bc0a7c0050a22)) (q (w 0x3dc03f80e50306 0x20c0c0809f005a 0x6f42d2814e80ff 0x1fc3dd8623037e) (w 0x20c0c0809f027e 0x342fd407f805a 0x25418d80e88107 0x25609f81530b02)))) (q (q (q (w 0x25204fc71b0d05 0x1efa035c07f00d6 0x134c2f986d701d6 0xc6c3de868305aa) (w 0x9e43a280f70b02 0x1ac041857b0ac2 0x732035c02d00fe 0x11bc30983a906a2)) (q (w 0x1fe01383950baa 0x176c058825901b9 0x15fc43383730baa 0x3bc03f85dc812b) (w 0x42c2f2859b01da 0x68403fc18d021e 0x178c0ad80950bce 0x9d204ac06b001a))) (q (q (w 0x17542bf85db033a 0x178c13c886706e6 0x1752074c00d00d6 0xe541df85dd0872) (w 0x113420084130722 0x5740a1807f0322 0x1fe00685e304f2 0x3be2c880eb08dd)) (q (w 0x3de36b85db051e 0x1a0c3de84d305a6 0x1fc07281850bca 0x25407480610bce) (w 0x1ac2f1802d04f2 0x1fe03581c9001a 0xb4c2f2844d0d81 0x1b5c14780ef0bb6))))) (q (q (q (q (w 0x1a0c3de84d30592 0x1842f3809584f2 0x1ac2f1802d01d2 0x176a030c07f001a) (w 0x2542bf830f0ae6 0x12c204ac00d0bc6 0x179c04a85e50102 0x1ac2f1802d01d2)) (q (w 0x186030807f001a 0x17743e384c7046d 0x10042ea83910c26 0x176c2f2845301d6) (w 0x1fe13c83530836 0x5416a80f709a5 0x179c2ea82790ef2 0x219c00685e300fe))) (q (q (w 0x18400685e30abe 0x1ac2e7802d00d6 0xe4c009861a805b 0x13c0c180e50e8a) (w 0x4e33b86650c62 0x2202027c6a30fb9 0xc3c1fb4061816a 0x1b8203fc59500d7)) (q (w 0x1d5a04ac75704b2 0x402074c2790c1e 0x4d425040ef8eee 0x5443f780ee81ef) (w 0x3c407a81230306 0xb54059809481df 0xfcc2158368812b 0x35c077410f82ae)))) (q (q (q (w 0x9641d4835a81df 0x45411a83bc8247 0xfcc0ab836b06d2 0x40208ac0d70722) (w 0x54c0ab8141019e 0x94c0f7877e819f 0xeb410a41418616 0x53e3eb828a8287)) (q (w 0x53c38483df0f25 0xa2a0a8c3a90516 0xc7c06f4181899a 0x71c0a74191863a) (w 0x134c36b846c829f 0x71c13c80150a5a 0x51c1af41c986a2 0x1b5c34383e9051e))) (q (q (w 0x7241ef8548828f 0x72e1d48279038e 0xc8c35980b901a5 0x1c24299864c839b) (w 0x73210ac51b05be 0xea410a85750396 0x9d60068279005a 0x3433b82dd8cca)) (q (w 0x89c3cb84a886bf 0x2e40e743738646 0xdcc3d381cf8af2 0x52c3dc813d0512) (w 0xea410a832300be 0x1324294869d04f2 0x5dc3ee852f09e6 0xd141268810827b)))))))) (q (q (q (q (q (q (q (w 0x201411386830606 0x9e401682150646 0xa3c16481c7039e 0xae4191813d0ebe) (w 0x1a2c13c83a9042a 0x14bc26485290d3a 0x5dc3ee85310a16 0x2e40c4413d805a)) (q (w 0x102c1d482150af2 0xb413c82b9027a 0x67404f413d88a2 0x19ec2cb87df013f) (w 0x82c11f81f28313 0x7a411b41cf840e 0xc5c0f7812a868b 0x114409e81888257))) (q (q (w 0x1dc4260413d86be 0x1942b782b90172 0x9e43fe858e8313 0x4f433384510cd2) (w 0x704163413d86be 0xc5e21b8454858f 0xf3423880210f89 0xa240fc81fb04a2)) (q (w 0x7a40bb883d084a 0x1dd4269868f0dae 0x8613c801509ae 0x3b4025810b0141) (w 0xdd41df80e1034e 0x7a420483df06c6 0xf0c1e281868143 0x2b409a8755035a)))) (q (q (q (w 0x70400f80470aaa 0x84167828f0217 0x2841cf817d084a 0x1a4069833b066a) (w 0x142c28d85750172 0x129c36b868f09fe 0x36426d84d309ae 0x9e430d80150062)) (q (w 0x165401681770c32 0x2860068631001a 0x4b424084890359 0x31c00580f5019a) (w 0x129c23d814d0136 0x133c2ce846b075e 0x146c16f82150152 0xe4c0e6857500ca))) (q (q (w 0x165405081f5007a 0xb40bb835504f2 0x75c1b740a1801a 0x19e2066c39301b2) (w 0x19dc09e83170142 0xd0c06640a1801a 0x1e7a066c0d903ae 0x1d6441e417d8722)) (q (w 0xda40e083a7051e 0x5f409e418786d6 0x75c0e740a18142 0x4f601e83930c36) (w 0x19dc169827900fd 0x34050865b00ff 0x72c433862882fb 0x3120e6c655005a))))) (q (q (q (q (w 0x14a41ca82bb0d16 0xc432681c10b0e 0x16141d481510396 0xb413c806b0b1e) (w 0x5f405081cd05a6 0x546187880e818b 0x1e5a0e6c0b5108d 0x48424641fb816e)) (q (w 0x6c03481ba8243 0x18cc0fd85568037 0x1384197825904be 0x1a0c2bb868b00d2) (w 0x144418780b10ea2 0x1da20fdc2790b2e 0x9e412c81e9096e 0x19740fd802c842b))) (q (q (w 0x5f406281fb8142 0x4ec3468682818b 0x2fc230822d03c2 0x2fe168806300ce) (w 0xf7c1a78021030d 0x135c07084ff06ea 0x3640f4801501e2 0x9e404386b30a46)) (q (w 0xe44202802d001a 0x2840be80c50c1a 0x209c163864c8143 0x161426980d90d1e) (w 0xe444338587002a 0x9e40bb82d300d6 0xb40be80c50142 0x1582050c17d03f6)))) (q (q (q (w 0x1b5c28d83b50ee2 0x17fc18d868309a6 0xae422885050b02 0xb404185f304f2) (w 0x4ee06c80ec818b 0x3120bec1cb0059 0x28404140c58142 0x31435486768107)) (q (w 0x17b2062c0a1001a 0x17c05382590f2e 0x9e43de84270b62 0x3142fe863f05a6) (w 0x4a2041c0a10106 0x86c0f4867d07be 0x3161e0830d0143 0x19dc13c87fd0b29))) (q (q (w 0x5e40854129801a 0x1b5c347850b051e 0x135c16d82cf094e 0x543bc84db09a6) (w 0x5dc30c82790042 0x8600687a90aea 0xc74199804b0125 0x12e22284430342)) (q (w 0xf7c02583bf06c5 0x1dc427f80210812 0x15d426b80b900d2 0x199406c8603002a) (w 0x1654016827904ea 0x86006861b0062 0x1acc318813d05b9 0x196c33b80830042)))))) (q (q (q (q (q (w 0x17ec00681290cf2 0x3403f4021801a 0xb4c13c806a8097 0x17ec025802080ff) (w 0x72c2f64021801a 0x8404182928097 0x18a403f85868217 0x84041828502fa)) (q (w 0x2134187858e80ff 0x195416982850c56 0x84106827900fe 0xa14025407f8106) (w 0x42c016807f0bea 0x12e0418021041a 0x199a03fc2850bd9 0x42c32e820d042a))) (q (q (w 0x20c01082850c66 0x100a025c04b0043 0xa1431540838d66 0x7c40f780008217) (w 0x165418d809e8003 0x113c33c85fb013f 0x10dc22c4129801a 0x214443241798252)) (q (w 0x9642ca817d861e 0x4a432d81790da2 0x34318841d04f2 0x3404f41298096) (w 0x5e600685fb013f 0x10440f8811d0a1d 0x8dc37a83a50256 0x9e41a883c10456)))) (q (q (q (w 0x150426b84ff09a6 0xf6a08ec68309b2 0x11c1b0412b84be 0x155405b8719026e) (w 0x1384432824d04be 0x1ac34182c90d16 0x61e034830f04f2 0x165418787510aea)) (q (w 0xb40e5c2790c36 0x37a0f8c00d0096 0x7c432d41fb876e 0x5e43688679089e) (w 0x4a4006804b083a 0x5e60d583308253 0xd1c359814b0a59 0x1942ba82f50172))) (q (q (w 0xc0c094804b005a 0x5aa0d5c00d0cb6 0xbd40fb416b801a 0x19e42ca80a90aea) (w 0x3402580a702d6 0x1acc13041f18606 0xa340e382c90c62 0x12640d18477051e)) (q (w 0x56c07641a38cb6 0x7dc068861a83ef 0x4b409a8555006e 0x68c26784a7035a) (w 0x68402e857502ea 0x5ac33c8499032a 0x12c016827903e2 0x3432d83030252))))) (q (q (q (q (w 0x90c06f416b8356 0xbcc1a3834b05ce 0x68e32d86310d66 0x5ae006816b0bf5) (w 0x5ae0b5800d0b25 0xafc171814b0449 0x16540ce80ad0146 0x79422e84750056)) (q (w 0x1d5c0fc81ff03d6 0x11fc36b86870eea 0x1a0c26d84d309ae 0x186420e82790cf2) (w 0x934033806302d6 0xd1c35981c70692 0x15d405c804b05ea 0x4a432d802d00ca))) (q (q (w 0x15d4025805d001a 0x3432d802d00ca 0x9e429088608057 0x1a0c26c854109a6) (w 0x18c42ca819d038e 0x2e402f86790182 0x196c01680650aea 0x13430d40a3801a)) (q (w 0xc7406f80b905ea 0x15d401580a3063e 0x12c016805f00ca 0xae006865b02d6) (w 0x136006809f0cf1 0x65423b80970345 0x165402e85750152 0x13402581290932)))) (q (q (q (w 0x25e006816b0cb6 0x10c02880fb08f9 0x40c04b80bb0aaa 0x6540d081750152) (w 0x9e402e84990aea 0x16540948619005a 0x5ac015804d0096 0xbca021c00d0cb6)) (q (w 0x14632d86310d66 0x71c04bc84b051d 0x9e404b409f84f2 0x25c0e08336812f) (w 0x18c43598051007a 0xc7c18e80df013e 0x134094804b0086 0x340b5865b0056))) (q (q (w 0xaf2015c00d0bf6 0xc8c14380d30396 0xb403285750096 0x8c0fc4043801a) (w 0x96c026c0bf03fe 0x14613c81c70eae 0x14404bc1cb0c61 0x134c26b86d70eea)) (q (w 0x155402586190d06 0xb40328575016e 0x25a021c043001a 0x1512028c00d013e) (w 0x1440164097826a 0x342fd80430096 0x72015c02b02d6 0x88421740438292))))))) (q (q (q (q (q (w 0x6840ac815b0772 0x36418d86790932 0xc0c30d85950062 0x12c01581290cca) (w 0xf042204051801a 0xc740fd409f833a 0x105c02e842d063e 0xbd40f4809f0cf2)) (q (w 0x19404585750d66 0x176006865b00be 0x126204fc19d0de9 0x27c33c81a10322) (w 0x7041f583b70772 0x9e43de828f0592 0x13642a084d30dae 0x2e42ba40a38d06))) (q (q (w 0x1504051806500ba 0x1a0c26b84d909fe 0x186c2ca803101b2 0xb4028800d0cb6) (w 0x12c01586650252 0x17600685fb001a 0x40439b8119091d 0x102420c83b9043e)) (q (w 0x214c30c8431086a 0xc1c0b3817302d2 0x1654058801d033a 0x4a4025802d04f2) (w 0x14402e802b0cca 0xc409d40a3801a 0x104c072861b024e 0x111a05fc18d030a)))) (q (q (q (w 0x10c41dc82eb0342 0x2fe20b80bf085e 0x165405f87510ae9 0xb413c80a30cf2) (w 0xac33281290096 0x14402e8323001a 0x1632015c00d0bf6 0x114c226865f0636)) (q (w 0x1e02028c02b0096 0x219c2c68629033a 0x1074354865f04f2 0xac0258453089a) (w 0x11342d5405180a2 0x176028804b0056 0x9e443380c50b0d 0x7401580510147))) (q (q (w 0x2fe01680510292 0x96439382890099 0x158424187970bda 0x1a2c3ba84e1017e) (w 0x144015868309ae 0x19402f81b700ba 0x94c090404d805a 0x67c0b980a5087e)) (q (w 0x2c400e819d01ba 0xb440db802b0146 0x11fc02887bd0596 0x1a0c26c854109b6) (w 0x136026802d00ba 0x13443380c50bd9 0x136028802b04f2 0x97c09a844b0925))))) (q (q (q (q (w 0x166405888448147 0x219c31a825900ba 0x134028841d0d7a 0x136015804b089a) (w 0x1632028c3c10141 0x12c015831b02ca 0x9e4062827900a2 0xac006808280bb)) (q (w 0x42a050c05d009a 0xac0db820d023a 0x284186805d009a 0x1b5c343818080bb) (w 0x540e484d30812 0x2861a881c704f2 0x1a1c0a384090301 0x62432a40a58dae))) (q (q (w 0x1aaa05fc0a1041a 0x12cc27d8769079a 0x71c1a885c3014a 0x19a41a0865481a7) (w 0x7a405f80d3041a 0x13402e80bf84f2 0x34e016804b0056 0x83412c817d0b1d)) (q (w 0x34c072c2790142 0x134025802b005a 0x30c184800081a7 0x9e426984e3053e) (w 0xa2421340c3861e 0x18c03380c3014a 0x12c1a8802d04f2 0x18e058830f009a)))) (q (q (q (w 0x83c10983211069 0x18c41982c90c16 0x105c2c3830f0162 0xc8c08583950c6a) (w 0x6dc041820d0802 0x12c015800d04f2 0x12e069805d009a 0x17d402680a10059)) (q (w 0x1fc02684010722 0x126202ec011009a 0x18e20b84450496 0x17b202ec5f700b9) (w 0x1741c185b510ce 0x9e4186842680bb 0x20e1c0800c80ff 0x2862e483830055))) (w 0x52c3850019 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262470492369517728869279481860),(1,119860593524869),(2,10470064156),(6,66527433515093),(8,168),(9,74960079298638206489886792),(10,188022327492681),(13,574473094970082794891136639112),(14,4685909879624235917343),(16,76168562193723186725183573),(21,9150346227178059522133),(22,761165517469425716),(23,65289853509024612403519621),(33,4685909879623765975061),(34,15089778950056423038980),(37,6235476935654773530689),(38,9482387620504831451221),(39,1661896990164557884),(40,4685941420766358290505),(41,3910970977696532979718),(46,1139547600761561152),(48,12986944727637813633041),(49,1153061709319626942),(53,3579082729299630366751),(58,2535558722513623052041774440882196),(59,8117540287063193264261),(61,117110136447109),(63,4685909894469455093792),(65,8120885333),(70,2150128559605231334346751075393563),(71,3137895),(72,29319808824936074953621524),(73,8117549265122437005452),(74,30528955996470739517055005),(75,13577290084191100739601),(79,1720444882952658975),(80,9150125550795177500745),(81,4058752123909970599953),(82,66526292648009),(87,1585320401456848913),(95,348491185613146137678521248025742766841909),(96,1013420428419661972),(98,4685941422415625732169),(102,76170776149823840748372101),(103,846776247426293908),(109,8707908163811694452869),(110,38386973832971928358617119),(111,1117012568181407864),(113,208915598762037),(114,348491185613146131029170945194753408901173),(115,563016480653590596),(116,454914145738465353),(117,136904298799273),(119,9335097462316812542088),(121,1008926177124515936),(123,309515538592784015738666221585),(124,1121520014353989684),(127,103915929854108),(128,12483674284),(133,9445854487402173464648),(135,77682819007702241287372948),(137,9408979010355333554348),(138,9298280535363058737300),(139,16913375373),(141,1657381842846081063),(145,309516445619338758067348619332),(149,13577299091390355341329),(158,9150616503635351511160),(160,53332153065504),(161,309517956961044677848063229998),(167,267426484283635825972804730953),(168,12986944727638753157151),(176,12987070831177568362525),(178,16980582625),(182,1711436585125814331),(184,1711436584052023325),(188,106389051208812817572929585),(193,139100905971886),(195,2821381861122390908432426014877456946575187999),(200,9408956494009484279928),(201,4538335942979625869344),(204,1720444884026400827),(208,17114325164),(210,13245334270802590998593),(211,1148555359906676908),(212,940945655644529072869454159937),(215,1081411),(219,67),(220,1613956),(221,1630340),(222,1728644),(223,1859716),(229,42041865901982647431105100480372023349),(230,3984965147614998175761),(231,1044953874296242312),(232,11953940565911115702276),(238,12147925076),(239,576945348160505239364827390100),(240,119687567288493311217205314),(249,1687751),(258,981897982156111924),(260,120960574890117),(262,140754200338601),(264,1679492),(267,1695876),(269,4686022491057678901321),(270,1794180),(273,972894628238917765),(275,88517128732700),(281,37782658542159797328248864),(283,196821105025094),(284,1657381843852976176),(285,562167573797991605099480959979389916266540),(286,1878091761571397733),(311,12544240880419607224340),(313,123159329702032),(317,262468981064678267941168398340),(318,257520848017045989605989679112),(322,140754200109225),(329,17181909217),(339,17181909205),(352,9445881522749269852380),(382,1135030266232471708),(384,16980025501),(392,12101532534548837507140),(393,2576128491667288936085707345477676),(404,572010484829069344),(416,17114800353),(418,1612358492365709385),(425,38386973832974677137661972),(427,1148557008301703388),(429,267426484283635819374929559620),(433,13208364209916231737417),(435,210015244755038),(440,13208364209916433064009),(443,13577366643733887983633),(453,1724939137671037008),(464,16040706222),(465,14295670948),(472,107599010100150317097787465),(474,123705863176220),(477,130307430326444),(478,138554371571884),(484,66526292623430),(485,1612344197774909478),(488,1711436585125773371),(489,61147063979166359419557437301408235586),(490,15237479030928221741094),(510,139650124816510),(515,140754200363233),(521,1153061709319880876),(522,13577290084189959888913),(541,1144053405720756252),(548,623991905946860888497117528197),(557,972870438983205009),(559,106390158035979087915786269),(561,1026930674592751688),(562,38388006850642804872568861),(563,38388006954236043810496585),(564,15385147558010427047996),(565,11400650838089163833364),(569,391859901724917780),(573,3547421),(578,3252519),(579,1153058408905646249),(581,59243416400319521383055493),(582,262470492037476332793191841836),(584,14352044320389790793794),(586,1153061708313116795),(587,12617949348),(590,9298203974172413624516),(594,240188780329896536974230421536),(597,14315051745353585434628),(598,11990861078954968186946),(599,1603340847951945796),(600,140204713124056),(602,3449161),(604,3514697),(605,1081451),(606,10884056434532395089986),(607,1376388),(608,15301902436),(609,13422854216),(612,3449173),(616,25233924169),(618,38386604799000266108305439),(623,14228160596),(628,3514721),(629,123157450399840),(632,1711437685778645084),(633,3449189),(634,3481957),(636,4612235518061845119014),(638,3449191),(639,3481959),(640,98964167204894),(641,274854728576339464525260996652),(642,1081408),(645,3481969),(646,188022797295689),(648,16912515196),(649,1081430),(652,544988887534608416),(657,15033466976),(658,12080676916),(659,66526762426441),(661,1116992224732807288),(667,3137905),(668,1612349146718314534),(673,945894393560854487195747688510),(686,4686022493257373302864),(702,1860047126223577158),(705,9335065929974743187652),(706,1081374),(713,1116958684795887703),(719,62644331958884154706329068028169887814),(720,7707882691215480920226931841933372),(721,1026940575633997924),(723,161631296610313),(724,13134550210373355151433),(725,17046446175),(726,194070111248454),(727,940942028867007175288410308644),(731,1148557009039925461),(732,990910679573143700),(736,871577493258762288747283750942),(745,9335065929974743072916),(768,126035018141776923609833493),(771,9445872513899875238061),(773,9445872513899271258316),(777,900818887359651892),(781,16644079736),(783,99517144924293),(784,16711983305),(785,17046732926),(791,1603338648727093284),(797,114857251049340193007632444),(799,53332690001984),(806,14020088505352482988085),(812,8449514117048363720852),(832,1720444885033271358),(834,136904567357609),(835,3416421),(836,1607845547359404080),(837,3383639),(839,3416445),(840,3121505),(842,37783433354953239219109920),(844,1153061709319864540),(845,12544348973408069525524),(846,3383679),(847,3137917),(849,3121521),(850,37783433363966486458892368),(851,1148557009912430812),(852,1157562001754161216),(853,1612349146718314566),(854,8006697641899207491636),(855,119305065365576),(856,136903761068104),(857,119305065463880),(858,977380080823631924),(859,990910679573217461),(861,1157565308677881920),(863,14056855885013754445856),(865,136903760986196),(866,119860593524800),(867,810733703222796349),(869,1148557009912398040),(870,1855536379099480096),(871,1932097572764778528),(874,1153058408301666473),(875,3416405),(877,128101158518848),(878,8707894651363880632489),(879,1873550777474744352),(882,29319919527919614859722784),(886,1148557008301686972),(887,16711876713),(888,81919253839900),(889,977380083239551028),(890,210015244501054),(891,12147204133),(893,136903694819497),(894,1607844447579144240),(897,24093073512),(899,29319845709414273399390228),(900,3514709),(901,140204713124072),(902,88521222914112),(904,36573843403009611350540319),(906,3383655),(907,12987079838376689066064),(910,4686036011203080978492),(912,14020097521897922011165),(913,1711489362825265212),(914,972865490979455109),(917,210562785665106),(919,257520848017045989606124191776),(920,257520848017045989606123896840),(921,257520848090832965900962103304),(923,15053020599039849799746),(925,37783433305411993916112928),(926,37783433305410893599178784),(927,195720318328868),(931,2793801),(932,12544222866021097578525),(934,37782916796576829731733536),(937,563003285842878496),(938,13577299091388744867857),(939,12544240884268099321929),(941,114860497212360430753120276),(942,37783433282889047305846804),(944,940942028867007175288410374204),(946,32644834489262066062721056),(947,30528956027997586176131104),(949,9482747975546707083364),(950,29319587432472643843104788),(952,972870438983278725),(953,981901280825409620),(954,3481929),(957,1153061709319880894),(961,3579091736498281168928),(962,7674566190327676371077),(964,16712007893),(966,29319661241973535297241117),(968,37783433305411991298629661),(972,11806208975238779371537),(973,702630265642000437),(976,35893476405906340771916280954431701009),(980,4612235505416387600413),(981,1612349146718167110),(983,12544348967910376710164),(984,210015244730462),(986,140754200305877),(987,309516445619338755318233964597),(993,38388006841633956014825492),(994,4058752118411607195686),(1000,572025878931275814),(1001,3080313),(1004,188024743510103),(1005,972888031169323141),(1006,1711436586065633340),(1008,207264250781766),(1009,126035128867289459990429732),(1010,544992735825420370),(1012,37782510954696409709248544),(1013,972894631594852533),(1014,37783396443450693290033181),(1016,9445746397715736297553),(1017,14130498728526183006240),(1018,96718751334932020552007711),(1019,1153061709117513823),(1026,14093884498192089227295),(1027,9298059818841827450941),(1028,1153061709118423103),(1029,202317321011280),(1030,12752216230),(1033,1153058409375604949),(1034,1711437685778587708),(1035,1711436584052031547),(1036,196819158687817),(1037,210015244607582),(1040,1603340298196131908),(1042,119860593524822),(1043,15385147560759206117436),(1044,1878059875465732164),(1045,1148557009912430780),(1047,117110136283164),(1049,29319919527918515347783700),(1053,8154005873315648618528),(1054,14020088513050138124341),(1055,1585320401457348681),(1057,37782510954692559136620573),(1060,140204444491992),(1062,3579091739247999860809),(1063,436900846740512800),(1066,436896997509955615),(1068,1720444883153985567),(1069,33249297399069380650074144),(1073,136903493492905),(1074,12986944724889504325663),(1075,16711753897),(1076,1013428673347461256),(1077,959377232891216020),(1079,125906229543045),(1082,1121513419298078901),(1087,140204444549345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570439,get4 s2570439 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570439 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130a061c37b0cc9 0xdf42fa40d38006 0x17404185fa81f7 0x40e1d0877a80bb) (w 0x149208cc6890e7d 0x182a08ec0b70fb6 0x18c08141218462 0x40e0b1818e80c7)) (q (w 0x140a090c1210859 0x4fc43741278786 0x4ee1c485a88253 0x6920a3c1b504f5) (w 0xd4066414986f6 0x37605880dc819b 0x50a07ec0fd0225 0x6cc0004113872e))) (q (q (w 0x49e1cc81268003 0x24203ac06500e9 0xe0c10d409184fe 0x1461c180508287) (w 0xeea08cc37b0231 0xfd414d83650222 0xbe40a983ef0866 0x1e60c5807902ae)) (q (w 0xdc2088c4530f69 0xd4c2b3415786fe 0x56e05b808a82b3 0xdec0b1c62d0095) (w 0x42e02e810b050a 0x1dac339837b0099 0x42e20e810b089a 0xe4438586210c69)))) (q (q (q (w 0x5a6008810b8216 0x58e1bc839502c5 0x10fa0b5c4530801 0x138443283cf0e56) (w 0x24441982d10476 0x74058819d02e6 0x219c316804b0b0e 0x17418681b704f2)) (q (w 0x5f6359840482e7 0x5cc2ea86f30df5 0x174008816302fa 0x219c31a416982d2) (w 0x219c180815882e7 0x58c385817d02e6 0x566008816900ba 0x12a0b4c8210095))) (q (q (w 0x5a20b9c6730712 0x13d40b9870b06f2 0x9e40e3826f0996 0xe0c025416980ba) (w 0x1984025417d8ce6 0x1134385820d06f2 0x56402e816902fa 0xc3402841698022)) (q (w 0x31432b41818caa 0x9e41c1804b02ca 0x440ac816900ba 0x5660b9805c818b) (w 0x83408780890809 0x19a2044c0ef01ae 0xc6c04f40d782b2 0x441bd802a81df))))) (q (q (q (q (w 0x172087c0c50cd6 0xe0c31841598396 0x178c32d815902d3 0x31433580110056) (w 0xdec09e866482b3 0xac0ac8169056e 0x4f6062866b0022 0x10740fa80130b91)) (q (w 0x4e062810f027a 0x18c4050c66b0141 0x19a2009c0c50026 0x10ec31180950252) (w 0x9642b340958c6a 0x138422f85c110ca 0x16ac04a82a10d16 0x25602e830104f2))) (q (q (w 0x31602583790801 0x2fa087c8670021 0x1004085837901ca 0x5f431a40bf80ba) (w 0x4402e80bf089a 0x10c2c340bf821e 0x4c087805d0c52 0x3961c18043817e)) (q (w 0xc3412c838b1035 0x12c1cb83990cae 0x4402180e50217 0x1752021c0bf00ba) (w 0x43c021802d0706 0x6e2021c1650022 0x18a205fc65903ae 0x58c3858867012a)))) (q (q (q (w 0x25602e80430022 0x9e40c083890215 0x25404480d700ba 0x10e00880430e16) (w 0x9640f481c706b5 0xe5c1cd86570cc2 0x10c1bc83910096 0x10e02e8011012a)) (q (w 0x114c02e8163080d 0x10a044c0110086 0x20a427d409582d6 0xe643308157038e) (w 0x22404a83790096 0x1740218453041a 0x61c2ca40438022 0x178c03285750c36))) (q (q (w 0x196c008805d0026 0x33a02ec0430c62 0x2fc06140898306 0x4c02f863100ba) (w 0x10c33580110056 0x19ac008802b0706 0x3040b4405d8086 0x17403285750172)) (q (w 0x17c008866b0056 0x14ac02185e30026 0x10c008801300be 0x10e0af85dc8027) (w 0x1a62009c0830025 0x37a02ec4170c0e 0x82a02fc2e905ee 0x76c0dc409584ce)))))) (q (q (q (q (q (w 0x30637d85b2817f 0x572061c0710a45 0x8d414e40cf87ea 0x35e20b86990c16) (w 0x13ac2f9815f0bb5 0xab403980d681cb 0x6f42c1410b85de 0x40c07f8062827b)) (q (w 0xbbc376805d013a 0x50c1f08050813b 0x40e039829a80a3 0x50e1e181ef0d55) (w 0x14120acc3f106d9 0x5762f6886b00e2 0x17b40b1c2090a09 0x5ce0dc829c82d7))) (q (q (w 0xac401e83930415 0x1e42bf417d83a6 0x1e6059815f0ab6 0xbe403681e90b3d) (w 0x2ac1fd82590ac2 0x16040c0c5190162 0x1e628c818100f2 0x13a419582c902d6)) (q (w 0x130a0b5c3fb0a3e 0x5ac0af85d500f6 0x149203dc01100f2 0x1f920c0c20902be) (w 0xac40c086b704ee 0x1ee41d816b00f6 0x1b400280ab0b09 0x5ae053886b00e2)))) (q (q (q (w 0x5ac0ae80b10b0d 0x4403c807b014e 0x15fc039808880f3 0x7e400481d080f7) (w 0x4fc07e400983fa 0x16040af857f00f6 0x1e418783030022 0x17b203cc0790b56)) (q (w 0xc0de407b870a 0x1e61c080788007 0x42c090809d0699 0xbbc20b844f01ae) (w 0x27603c85f28113 0x17b42ff87030689 0xab41c085f50112 0xbbc0b140d7813a))) (q (q (w 0x39204ec09d01ae 0x161a03cc01100f2 0xff42f340d7868a 0x44156808902be) (w 0x3ba044c079013a 0x1cc28040e58d3a 0x39406b820902e6 0xab41fd85150e2a)) (q (w 0x1cc02140d785de 0xab4315820902e6 0x14418d858e8087 0x22417780d70086) (w 0x10e1c08079013a 0x22615680bf0ba5 0x22403880bf0279 0x1a742a14089855a))))) (q (q (q (q (w 0x1e204ec3c10e2a 0x17b2021c0430112 0x18b203cc30d00a2 0x1d2044c80b04b2) (w 0x5fc39d4075838e 0xb6411940bf85b2 0x55c064812681af 0x135c34384ff0e7e)) (q (w 0xf8420682a309a6 0x7a41d4842307a2 0x39629484ef0762 0x1074402869f0c75) (w 0x42e1c885bc81fb 0x175c090c0130bb1 0x10c00984de827b 0x58e34384ae82bb))) (q (q (w 0x1dca0b5c1c7095d 0x420c0c8250026 0x3b400841838726 0x6161c1831081db) (w 0xe62a380390ba9 0x54a0c3c00d0be1 0x5140b3817b0de2 0x137c06a85bc82a7)) (q (w 0x6260ee813f02aa 0x72028c30d00a1 0x5dc00e418b82ea 0x5862d68160803b) (w 0x44a0c7c0b70a99 0x1f6a0cfc40f081a 0x63c0d1c6250d5e 0x62c194825f0ad2)))) (q (q (q (w 0x20f206ec0b101ba 0x1a2c08982a107c2 0x13840cd81970d1e 0x97c19784a509c6) (w 0x1d4c0bb830f026a 0x64c3c8418f8162 0x153405b856905b2 0x2142588643031e)) (q (w 0x216058830f0c0a 0xb5c0d180010f05 0xa043c8873b0ad2 0xc3c003863d07c2) (w 0x9640d140018ea6 0xb64270856910ca 0x4150806b0d16 0x6058830f02ee))) (q (q (w 0x190c258884f0d5d 0x37432280850002 0x2c418783f90282 0x162431b81890bae) (w 0x1012000c5ef09be 0x431c82b90216 0x2161a08644800f 0x190c0bb800701fa)) (q (w 0x17bc000863902ca 0x6242eb86370b12 0xdfc1a880e48003 0x15f43fb82a4800f) (w 0x10c31c40dd8d16 0x10c09e40e58026 0x103409340fd8bb2 0xa7416484288217))))))) (q (q (q (q (q (q (w 0x120a0c1c106b2 0xbc414e400582fe 0x102c02783d88313 0x13e1d4837b0782) (w 0xde41c3849d0b45 0x65e36a8010831f 0xa520d1c38f0939 0xac406941a585e2)) (q (w 0x6ae1088217043a 0x804103803b04e1 0x6b603682fe8077 0x186c0d9c15f0d89) (w 0x6e401e8207072a 0x85c25f80d30376 0x12720dac21d0422 0x6ac0da41c98726))) (q (q (w 0x186c0c7802a8357 0x20940dc84bb037e 0x84410e818109be 0x12fc06982bb042e) (w 0x85c108821d0356 0x87404188248057 0x6ac26f8211042e 0xe5401e82068357)) (q (w 0x12fc01581ab01be 0x87406981bb0372 0x12a015c211042e 0x3ac01d40df86f6) (w 0x34c1ca81bb0372 0xee1088217043a 0xb40d1837b0981 0xec15784df0302)))) (q (q (q (w 0x34c41281b9037e 0xac1088217043a 0xb64417829a8077 0x1bdc21441818592) (w 0x13040d1c3a90fc6 0x145c347849d0357 0xaa407981bd0302 0x63c1fd802d09be)) (q (w 0x6fc0dc802b0a4a 0x186c412815d0a22 0x85c10e80d30076 0xe4c0d541b58422) (w 0x145c3478181036a 0x6f415483fb01e6 0xb426f851101a6 0xec30d815d031e))) (q (q (w 0x85c41281bf0372 0xac292821d0422 0x68e34781a28303 0x145c0d181c90b45) (w 0x60414a82c907f6 0x63c288802d09be 0x6fc01d861b02ba 0x34c41281bd0372)) (q (w 0x14941088217043a 0xe0c015c4bf0056 0x34e1c8849c8077 0x514016887509bd) (w 0x20940dc81bd0076 0x12fc10e8211042e 0x12ec02586c48077 0x8741088217104a))))) (q (q (q (q (w 0x57625f802b0706 0x60607982ab0b05 0x1c15581a50009 0xd14233871501e6) (w 0x6f40dc81af0782 0x8741088217104a 0x57426f803b0a4a 0xa62002c02b0712)) (q (w 0x6f40dc8295035a 0x874108815d09be 0x1431183410566 0x14440df80d30982) (w 0x8440dc815d09be 0x1e22682a6800b 0x137c00280510c46 0x84410b882502ba))) (q (q (w 0x140c0802b043a 0x84410b81b9043a 0x12fc0ae84df037a 0x84410b81b2800b) (w 0xee002861b043a 0x1612069c2ad0311 0x3cc12c8327061e 0xec29287eb055a)) (q (w 0x3426f81bd0372 0x134428f84e9071a 0x2094002861b0056 0xee10e8211042e) (w 0xb2408181b30a49 0xe3400684df0076 0x209401580050c36 0x6e410b8211037a)))) (q (q (q (w 0x1d1c0c24005843a 0x53a01dc2790516 0xa62079c3e107be 0x3cc210410380e2) (w 0x55406a851281e7 0x1d720a7c5d9027e 0x11ac0a683e307ce 0x5560098652829b)) (q (w 0x57631a85ab109d 0x13da0c0c1df0531 0x75408141858d9e 0x34e03680d28207) (w 0x1972042c0850c71 0x19ea0c4c4b11092 0xacc0c4865f0222 0xe442e54085810a))) (q (q (w 0x14f427e83450cce 0x67431984050dea 0x44415c80850636 0x22c00b81b8810b) (w 0x172a00bc0b901a6 0x214328418f8222 0xc8c2cb818f10ce 0x100a042c111050e)) (q (w 0xae419180850d52 0x83c10c82fe810b 0x9041178204831f 0x1bc414b41a3858a) (w 0x69614382c905b2 0x8120d5c3910b65 0x101a0d6c26904ca 0x6ac20241af8722)))))) (q (q (q (q (q (w 0x6443441ab8572 0x4b409a80f50a8e 0x31c08c40198062 0x16cc018801901e2) (w 0xdec0a4853901c2 0x21fc2f383c10752 0x173c0d585dd0572 0x179422983fe8033)) (q (w 0x5aa00cc2b90032 0x4208cc52f09e6 0xe542d940318062 0xd142ec40198032) (w 0x642ea85cf0292 0x179c07c81ab0bba 0x8da00cc5250682 0x5e40a0412d8292))) (q (q (w 0x173c39f83dd0592 0x1a3c28584e1053a 0x135c34581c10d0e 0x964151835b09a6) (w 0xdec1a882b303d2 0x5261d480190bb6 0x5242ea88670b65 0x22a0bcc5d904ee)) (q (w 0xf8405b81490072 0x10a421085470d8e 0x13d42848531012e 0x6940e084af0d0e) (w 0x176415981790532 0xea400c85db06f6 0x1c2f240398b9e 0x5aa003c5e5027a)))) (q (q (q (w 0x25e1bd8259030a 0x302090c1210bc9 0xfe42ea81210d5a 0x1c02885e68243) (w 0x176a003c5d90242 0x1772003c00701f2 0x218c2d940398072 0x486431801081f3)) (q (w 0x1a02079c11901e5 0x184c39841198fe6 0x151c05a85db0baa 0x176c2e782c9049a) (w 0x4f401b85b2827b 0x1c442bf413d804e 0x90c24a41498592 0xb943638205084a))) (q (q (w 0x68c164833d05e2 0x176400685d7045e 0xe041fd85170d1e 0x5e62e780fd0bca) (w 0x9340bc81490bb5 0xc4a0a4c3810bb2 0x1ec41d683db0262 0x6b41e081710a8e)) (q (w 0x176c17882e50abe 0x142c27881090e2e 0x1474347869d09d2 0xfec28b85150a3e) (w 0x5242f3840b0e3a 0xe042ec800d0bae 0x177c2e880fd0bca 0x178a084c2c9049a))))) (q (q (q (q (w 0xce419e81090806 0x56c13941318bb6 0x63c03682b3027a 0x86417d878906f2) (w 0x107411781310646 0x4f608485e3000e 0x1b409e86210071 0x8bc10c818f05f6)) (q (w 0x4c41918007083a 0xbf201cc1090bc6 0x9c415d811d01f2 0xc8c20e822f04da) (w 0x4242f180070262 0xaa01cc5d90072 0xae01c81f50412 0x4207cc35101cd))) (q (q (w 0xcc0de410982fa 0x4c601b8010823b 0xddc1d481630a11 0x105c160413d86fe) (w 0x2fe20580be8293 0x56e343868f0ec1 0x23e04f808f046d 0x18d42c384650acd)) (q (w 0x684406409f8bda 0x4c32741018202 0xe0c04e41638c82 0x15c0928054813b) (w 0xb4313405580b6 0x15e15c86250dde 0x9434e819900a5 0x96294812f0266)))) (q (q (q (w 0x205427c804f025a 0x5c08a88070c56 0x18b41e0805700e6 0x18cc20585ed0572) (w 0x17541a0863508a6 0x199a029c2930b76 0x135c0d784ff02ae 0x19bc1c18015009a)) (q (w 0x15e32183c104f2 0x19441a080850cf6 0x16e2e584870c66 0x172c319808500ad) (w 0x16c228867b0ca2 0x116a02bc5cb01d6 0x20c33b405b8176 0x456028863280e7))) (q (q (w 0x862e5866f0041 0x219c01083830c65 0x1944010c0730b96 0x49c1b140738c86) (w 0x49e24884aa824b 0xea412a86fd0761 0x5c60ec829c8267 0xb434283890bb9)) (q (w 0x3042ea85b30bb2 0x2cc0bd80d682f3 0xb24035857e81af 0x1bc414c829d04ee) (w 0xd441ad81c101ae 0x1e241c885dd0752 0x1c2d986130706 0x5e42eb85d90b9e)))))))) (q (q (q (q (q (q (q (w 0x175400c85db04b2 0x16b40a840078182 0xe0c0164019861e 0xacc2ec85d70b66) (w 0x1cba035c5d5000e 0x1b92060c24f03ce 0x216a06bc30504fe 0xaec0354151878a)) (q (w 0x20c2ec4007800e 0x1772035c0070bc6 0x142c2ea81a9019a 0x14fc29380110d1e) (w 0x1c4077831b0a76 0xe041e085250afe 0x3f42f2840b0bb2 0x1c2f1806b0bae))) (q (q (w 0x80c0f180188107 0x82401982c90072 0x149c2ea86b503aa 0x1764292857f061e) (w 0x1c2f1806b0bae 0xbbc1ab40198bb6 0x17740e080f88067 0xf4015817d0406)) (q (w 0x1c2f181e30c26 0xb8421440cd855a 0x3c2af86c7024e 0xea40e0873f01a6) (w 0xc542ee835101ce 0xac2bf817d0632 0x442e885df03ea 0x145c34786870bb2)))) (q (q (q (w 0xc0c01985e50fa6 0x175c04185e70032 0x3e00385e300d6 0x4402d80710a49) (w 0x1b1c391402b855a 0x7040cf80d3052a 0x7e41ee8239078a 0x175412e81350eaa)) (q (w 0x1a3c25c850b001e 0x1f4c28b851f0a3a 0x33415685d10702 0x1c2f180110bb2) (w 0x179c18180330bca 0x6401585470106 0x1f4a007c06b0bae 0x179400880cd0fc2))) (q (q (w 0x6400785d901fa 0x1ac2eb80070bc6 0x176413b83c8801f 0x1e00385e3001e) (w 0x8240ea80390405 0x78c309811d0a4a 0xab400785d9000e 0x173c00c806b0bae)) (q (w 0x3e08f85a6800f 0x1d5a00cc36f0c91 0x4bc246402b828e 0xe617681708067) (w 0x5fc3a483e10e79 0xb4c19884e30dae 0x1fe169807e80d7 0x42041c0e50c8d))))) (q (q (q (q (w 0x36400840cd8d0a 0x39602b865c81a7 0x15aa07cc0130c8d 0x22a07ec5690026) (w 0x1b415980b70262 0x1a1c34785ae825f 0x1a6c01041718752 0x1b5c01541798026)) (q (w 0xeac1e380290046 0x1d9442d827d09c6 0xe2412c80610ece 0x8e09a80b5038e) (w 0x5c2014c0f90c71 0x1a3c1d4815b0282 0x3e622681488057 0x51a0a0c0b30ed9))) (q (q (w 0x1a3c40a413b8276 0x189c06f85ec828f 0x1894316820d0c56 0x114424384511026) (w 0x189c025862481bf 0x18b41bc84510f6a 0xe542f680df072a 0xcd4342404b81be)) (q (w 0x1a7c40a40df841a 0x51c315415b86ce 0x18d41b380df0a76 0x15c07583030096) (w 0x118c1bc823c828f 0x101424b853b0c56 0x1bec31a836701be 0x1c0b383030096)))) (q (q (q (w 0x37e02b814702ee 0x18b431380c50c49 0x37c15a82ab066a 0x37e15a85ec818b) (w 0x31406f86fb0bd9 0x18940098626818b 0x121c06280df8222 0x1ac2062c0c508a6)) (q (w 0x89c1a341478646 0x1a9418d82c905be 0x102c1e083230aba 0x27e05c809e82cf) (w 0x27c02687f102cd 0x15c1bd84630c4e 0x18b4062835501be 0x18940a3804b0c6a))) (q (q (w 0x27e0a38684809b 0x13a026c04d0c56 0x4b441e87d1004a 0x102c1e085ed02ee) (w 0x27c042862b08c6 0x18b431a804d00a6 0x1fd2012c0eb0096 0xdec3db404b826a)) (q (w 0x1ebc010404d86a2 0xbe403b404f8026 0x1de08680da80a7 0x261d483ad0011) (w 0x35a042c3ed0531 0x1c401c409f859a 0x14d43ad4039855a 0x11ec04d40c5899e)))))) (q (q (q (q (q (w 0x1a062c2df018a 0x354003406f80de 0x35e09f800681ab 0x1a06dc61f000d) (w 0x51407f40df8252 0x3fe0a9800681d7 0x42003c3a3000d 0x4d408c410d804a)) (q (w 0x45c0ac4119833a 0x5a00fc01f0532 0x4c0104017855a 0x193c05280a08043) (w 0x29603780da8143 0xac31b40db8022 0xddc09e8509038e 0x16e1c1805b0a9e))) (q (q (w 0x1c42b580750c6d 0x5dc1a8805b00d2 0x59434286510c92 0x44012838301b6) (w 0x193c28985f10572 0xe0c1d480f2804b 0x1360e0804c80b7 0x1c632788670c4d)) (q (w 0x26202dc2d300b5 0x162c059808d0296 0xf141e1812f0ad6 0xddc1eb80c90a9e) (w 0x11ec279850b06ba 0x71429a852f0a62 0x182432587b70852 0xea40bb837f06a2)))) (q (q (q (w 0x17c402d863704b2 0x191c03886850c92 0x153a03ac64f004a 0x15ac097806d0f42) (w 0x16c31b807505b2 0x17c4012864702ee 0x1c4342864906fe 0x21642c540758c9e)) (q (w 0x191c3aa85070d3a 0x194c1e0807106fe 0x194425886850c92 0x17c4012864f00ea) (w 0x15ac0c5858a81b7 0x191c06d854f025e 0x12c432985f1004a 0x36e32780750ca2))) (q (q (w 0x3ce05b87710a25 0x153c051c5ab0145 0x45e16a856b01e6 0x3cc2b580650281) (w 0x71c08b80230a9e 0x9641e080db0c6e 0x1d432884b10ca6 0x192c342864906fe)) (q (w 0x17c432780250c8e 0xf4c329402380e2 0xb0c1f2870b1032 0x192404c87490722) (w 0x11ec36b87150a16 0x139c32881c70386 0x1c1c27684e309c2 0x9641c1833100d6))))) (q (q (q (q (w 0x5d405982d50c12 0x2c436f406b80ca 0x122c0e0858b104e 0xb4c01b851301b2) (w 0x1d4034851280eb 0x15ac0bb805b0c92 0x193c01186c300d6 0x191c03882590be2)) (q (w 0x2c4383405b804a 0x122c0e0858b00eb 0x36e01b851300d2 0x19242c581c700e9) (w 0x15ac06d851301b2 0x17c401186c300d6 0x1c4012864704b2 0x7b409d40758c9e))) (q (q (w 0x71c3b387570182 0x194c38583910c92 0x1b5c343869d10b2 0x2c419884e309c2) (w 0x192c03a80670b16 0x9642f880230d86 0x1c41c180250c8e 0x16e02d86510c9e)) (q (w 0x864109826d00a9 0x2dc03480470126 0x15ac02d82c90a26 0x94323803700d6) (w 0x1b0c03881f50be2 0x6201bc64f0046 0x1b5c23487570382 0x1841f083a709c6)))) (q (q (q (w 0x2d40bb873d0e9a 0x19241c880d904b6 0xf8427186d70eae 0x5dc169873d00c2) (w 0x104a00cc25b016a 0x194c226882b031a 0x216c1d383bf0782 0x11e09a80b5039a)) (q (w 0xe9c3248303012d 0x113435383910292 0xf04051405b8e16 0x11c164805b0ca6) (w 0x144c00c86510706 0x2d432780230d86 0xdc2a7825b0be2 0x66012864700e2))) (q (q (w 0x1b0c00c806b0ad5 0x17c401286470046 0x144a00cc0710c9e 0x16fc00c814f00de) (w 0x8c411f80028033 0x74c1c986dd040e 0x47414183f10562 0x12001c0110212)) (q (w 0xe15880030206 0x7ca011c15f0be1 0x6842224025831e 0xd601a8010806f) (w 0x1a2c38a87ab053d 0x11e18583c303de 0x16e318850d0c9d 0x23a030c11101f9))))))) (q (q (q (q (q (q (w 0x3ac21840678636 0x42031c41700c6 0xdfc0b5406981aa 0x1be0aa864480d7) (w 0x1052038c3f90031 0x3d4008407584ba 0x24e1c88010811f 0x1204bc31b02b5)) (q (w 0x1442bc40a38fb6 0xe5400840b58ace 0x5e03680168183 0x3560bf82d90851) (w 0x36608d84bd0b4d 0x168206dc0f10021 0x29400240eb83b6 0x2c42ad40a58022))) (q (q (w 0x37c00240f18166 0x3d61bd814281e7 0x3fa07ec7a90041 0xe2409940ff82ee) (w 0x4260d881268207 0x48a025c0ad0095 0x1fc01041178712 0x2b6056811880ff)) (q (w 0x1802019c1050065 0xd44074806b083e 0x18bc2398011005a 0x9e400a84d30d0e) (w 0xb60e3802106fe 0x42035c1390021 0x4dc00840d181a2 0x4601e801081d3)))) (q (q (q (w 0x17d42f680030bdd 0x4160af85fc807b 0x1d208cc2d30c99 0x142403a411b874e) (w 0x1a08ec02b0aa2 0x148c0af806980d2 0x48c090865a8247 0x3440d080ce8247)) (q (w 0x3a408040cf8302 0x38406780ed00d6 0x13ec04583cb017a 0x30c002802b0062) (w 0x19540c4817b0c8e 0x196c3c4809306f2 0x33e09186290ada 0x19a068c2230009))) (q (q (w 0xb432a406783d2 0x5dc08e40e9819a 0x33c0c4812f0752 0x163403480670cbe) (w 0x3a431c80c3000a 0xfe4066865506fe 0x20f2033c6290be6 0x1f140fc83df079a)) (q (w 0x112407081c106ea 0x7a406980df01b6 0x13fc3ba84d30d1e 0x141c1801509ae) (w 0x20401686550126 0xa431485f3010e 0xacc31c82790042 0x196a014c10f00ce))))) (q (q (q (q (w 0x3cc2f9802902be 0x31c0b840678caa 0x57c06b800701fe 0x341fd86390a2e) (w 0x19742f98067070e 0x1e014865b0106 0x361d980c906b9 0x17ba014c0310009)) (q (w 0xc61c0815f030e 0x292033c0070c8d 0x4d409540318062 0xadc05c80a280d3) (w 0x103417081088103 0xc3c057408381ea 0x24e0b78816810f 0xd40c180d3011d))) (q (q (w 0x23e0bb879a806b 0x3c42b080ab0b01 0xdbc03b83bc8147 0x18aa01ac183006a) (w 0x14433c4077819a 0x1a52055c6310c9e 0x94c36640af8326 0x1a4441f4047808e)) (q (w 0x193a061c2d90e42 0xf0c25640c78b26 0x261ee83db0012 0x1a3c34587d90849) (w 0x32641f84e309c2 0xbe4036805302e5 0x15d432086af00a7 0x740c5807f0cee)))) (q (q (q (w 0x17ec32785950162 0x7605581f50cf2 0x1a2c327830f00b5 0x18c412c886509c2) (w 0x16e32785fb0b2a 0x16203fc2090c35 0x9140d3806b0092 0x186c01782470492)) (q (w 0xac403f805f04c6 0x2f2024c4170022 0xac4068804900a6 0x9401740498022) (w 0xcb4126861b0412 0xb6406a853309d2 0x29c0638575017a 0xea400882b101a2))) (q (q (w 0xc8c00e80490cee 0x9602d80030cca 0x82416486bf0c99 0x2dc2aa861b04be) (w 0x12433b83a9004a 0xc8c00880d1014e 0xac406385fb003a 0x7602d80030cca)) (q (w 0x5dc16980b10fd1 0x19042ca80258042 0x193c2fd80c7003a 0x19e40ce809c803b) (w 0x46c2db402f8c9e 0x128c285802f02d2 0x16542fd8631093e 0x18a017c01d0cb6)))))) (q (q (q (q (q (w 0x12c0ca8679089e 0x5d4177802f0f32 0x17ec2ca85750152 0xbe00e865b0c82) (w 0x1f40ed80d3003d 0x196c15680d10c36 0x1f4015401f803a 0x19941bb85090093)) (q (w 0xbc33b8169003e 0x18c406880bb0aaa 0x17ec2ba8175055a 0xa400e865b0c82) (w 0xbe01480d0803f 0x1904156801f0172 0x18c200fc01d0cb6 0x165200fc01f0142))) (q (q (w 0x155409a80a709aa 0x12e15b80d10176 0x3da029c2ef00fd 0xb2419f80851012) (w 0xe410481d50322 0x14c33b861b00fa 0x5d42aa804b0cf2 0x19942fd80a70176)) (q (w 0xadc327800301a2 0x7c04085750022 0xd201cc01d0cb6 0x60c0eb80d3012a) (w 0x66c07a808c806b 0x19ac30c80f70082 0x9243c240418152 0x9ac10180bb00aa)))) (q (q (q (w 0x8a40e080410aaa 0x26c04c8291007e 0x14bc23d87150992 0xea432685350a52) (w 0x2a430d80350cca 0xb7c0bf85fb0b2a 0x58c13c802100ca 0x2042ba80390c82)) (q (w 0x193c00f82b70022 0x1cf200ec01d0cb6 0x152a00fc17f05b2 0x153c2ac855100a2) (w 0x15ac0618626806b 0x32431a40398ca6 0x2d40bf82d9017e 0x96400f403f8072))) (q (q (w 0xc34205856b0c4e 0xe632986510072 0xe4186803f0229 0x6402880068073) (w 0x2d403c818b0b0e 0x29c0ae8019000e 0x542020c019000e 0x103c0cf83ad0066)) (q (w 0x27c00f874d0616 0xe0c0ba803f05b2 0x17fc33d81e904b2 0x2d401c86730c6a) (w 0xfe02880188073 0x34401385ab0e65 0x7a412c83830566 0x6400e803f00de))))) (q (q (q (q (w 0xfe03c85fe804f 0x9c31a818b0b0d 0x6405a803f0166 0x2d401f80b30072) (w 0x10400c8007036e 0x4c1538000800f 0x740388007089a 0x8cc06685f4800f)) (q (w 0x17bc0bf82d90566 0x4e12c878d0bfa 0x1c00c88550b2d 0x12d42858008804f) (w 0x139427383ad0066 0x1d341ce840f0616 0x7c04f81610662 0x1e340ba802705b2))) (q (q (w 0x7a412c81b70026 0x7400380190706 0xc3c2ad40098146 0xf5428580d88027) (w 0x1ccc19784e109ce 0x7a412c809f008e 0x32416b80f10706 0x15c42b0808f0026)) (q (w 0x242b585770ac6 0xc3c2c34009800e 0x3540668462803f 0xcac35784e30d1e) (w 0x17b405982d91086 0x18cc2b3801f003a 0x19c00380090c4e 0x1b2c0908072800f)))) (q (q (q (w 0x4842f740098182 0xce0908000804f 0x64003801d0042 0x2c08380448073) (w 0x53412f82570e6e 0x1943c68091018a 0x65a005c2d902fe 0x14cc07140418576)) (q (w 0x1940bc800b0e12 0x1c00e81b70066 0x2e05180390032 0x400980250ab5) (w 0x1c00e85610242 0x1e033800b0ad6 0x39436d80970b01 0x743c4832302ca))) (q (q (w 0xae400c88490bfe 0xc8c0b280e502fe 0xd042ff400b803a 0x413c80650f86) (w 0x594072817f0016 0x1c191801d0032 0x4e08880008017 0x6419180e50042)) (q (w 0x4c40684033803a 0x2b42a980398176 0x116096858f0636 0x1f740b6810b0d55) (w 0x1a1c3478715001a 0x1d408185090a0e 0xea401c8559026a 0x2124022866906a2))))))))) (q (q (q (q (q (w 0x7a40db82ab019a 0x47c089400d8706 0xd8c1ba88190c9a 0x103420787150a66) (w 0x3f4262870907be 0x403282df009e 0x740f48383001a 0x43400c81b702ea)) (q (w 0x2c0038033003a 0x36016856e8017 0x74191806101c9 0x15e2016c00b000e) (w 0x334424856f025a 0x15842b581e90556 0x4842b34033803a 0x32019c01d0066))) (q (q (w 0x4342b482b9019a 0xb400e856b0066 0x17ca003c00b000e 0xa9a005c071007e) (w 0x9c00e800b0d76 0x17bc00e80710042 0x2e00e80710042 0xc0c17c80f90b31)) (q (w 0x360288855109e 0x141c1eb83bf006d 0x1a9c06e805d074e 0x2c42cc8417089a) (w 0xe0c0288259001a 0x3ba006c2f903d2 0x161c01a80690a6e 0x1e2405b83c106f2)))) (q (q (q (w 0xa4258808b0c6a 0x1c401086af00da 0x2c033801d000e 0x1c038800d0242) (w 0x360058067003a 0x26020800908ad 0x2c400488550c65 0x19c00682b30b2e)) (q (w 0x26005801d00e2 0x7403880210001 0x4c02b40098012 0x7403880210012) (w 0x38c35180888013 0xf2c00781fc8017 0x14bc38a84b502ae 0x7a4192864d0a52))) (q (q (w 0x72006c3a904b2 0x1b414e400f8566 0x3411982c90027 0x7040e281e1090a) (w 0x3342c78351022e 0x2c0f48177036e 0x7400785870706 0x64033830f0b02)) (q (w 0x213a005c009000e 0x9dc426400d8162 0x70414e82990592 0x3342fa8351022e) (w 0x862f681e900da 0x4a013c0cd0b1d 0x9c1a881170382 0x3406481e90592))))) (q (q (q (q (w 0x138c043400d82ee 0xdec097802b0a96 0x342c3806d00ee 0x1c00e802102ee) (w 0x2c03380090032 0x2e00e8121001e 0x2e0058017000d 0xb4c13c863f1099)) (q (w 0x19c00c85ed0bde 0x492006c00b0012 0x109404983af07be 0x135c34784ff0232) (w 0x70c1c1817709a6 0x213418282590076 0x9e400a82d304f2 0x161a007c1b70002))) (q (q (w 0x3c312801f004a 0x24006800b003a 0x2ba006c01900ce 0x22c2c080a7061e) (w 0x3342fa83a90036 0x1c06080110576 0x6400585ef05a6 0x34033801d0012)) (q (w 0x2c000801c801f 0x73c026858e8003 0xb4c15d8011019a 0x400e80090182) (w 0x26006800f00ce 0x4004830f0049 0x600780670032 0xae400280290e49)))) (q (q (q (w 0x7400380010172 0x149a002c15f0003 0x1e0008581061e 0x41fd80490a2d) (w 0x34c0754009805e 0x242fa850500fa 0xab4017870d011e 0x145c347800700ce)) (q (w 0x403d85ed07f6 0x40218105000a 0xb2403685b8800f 0xc3c3f6832b0ac2) (w 0x17f41fd851f09d2 0x34405380010086 0x32c04140098562 0x5c438a87dd0852))) (q (q (w 0x39c28b85150d1e 0xea41a8800107f6 0x19c38683b5011e 0xf406885810012) (w 0xa1c2fb85fd01f6 0xac40fa80010086 0x1400380110006 0xc01180008007)) (w 0x5280010062 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h51 h56 h58 h59 h64 h75 h76 h81 h91 h96 h115 h120 h122 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570439 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1865,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4079⟩,⟨(R u76 (R u75 Z595 75) 76),(R u57 Z2080 57),Z3491,(R u76 (R u75 Z595 75) 76)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2381,Z3791,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1532,(R u56 (R u51 Z2652 51) 56),(R (R Z3966 u79 79) u96 96),Z1532⟩⟩,⟨⟨(R u1 Z91 1),(R u37 Z1906 37),(R (R Z3179 u58 58) u64 64),Z4101⟩,⟨Z723,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3615,Z723⟩,⟨(R u21 Z1145 21),(R (R Z2430 u79 79) u107 107),Z3864,(R u21 Z1145 21)⟩,⟨(R u91 Z1592 91),(R u101 (R u85 Z2742 85) 101),Z3990,(R u91 Z1592 91)⟩⟩,⟨⟨Z261,(R u101 Z1986 101),(R Z3237 u59 59),Z4121⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z2290 37),Z3668,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u121 Z1268 121),Z2480,Z3885,(R u121 Z1268 121)⟩,⟨Z1712,(R u56 (R u51 Z2811 51) 56),(R Z4025 u20 20),Z1712⟩⟩,⟨⟨Z466,Z2042,Z3321,Z4142⟩,⟨Z936,Z2349,Z3758,Z936⟩,⟨Z1470,(R Z2567 u58 58),(R Z3946 u96 96),Z1470⟩,⟨Z1763,(R u57 Z2924 57),Z4045,Z1763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1869,Z3105,(R Z4083 u107 107)⟩,⟨(R u76 Z606 76),Z2135,Z3519,(R u76 Z606 76)⟩,⟨(R u21 Z1085 21),Z2386,Z3827,(R u21 Z1085 21)⟩,⟨Z1544,(R u56 Z2659 56),(R Z3970 u79 79),Z1544⟩⟩,⟨⟨Z154,(R u37 Z1912 37),(R (R Z3184 u58 58) u64 64),Z4105⟩,⟨Z780,Z2260,Z3620,Z780⟩,⟨(R u85 Z1168 85),(R Z2457 u44 44),Z3873,(R u85 Z1168 85)⟩,⟨(R u28 Z1617 28),(R u56 Z2764 56),Z3999,(R u28 Z1617 28)⟩⟩,⟨⟨Z285,(R u101 Z1997 101),(R Z3262 u123 123),(R Z4125 u107 107)⟩,⟨Z901,Z2329,Z3710,Z901⟩,⟨(R u28 Z1300 28),Z2485,(R Z3903 u96 96),(R u28 Z1300 28)⟩,⟨Z1727,(R u56 Z2815 56),(R Z4031 u20 20),Z1727⟩⟩,⟨⟨(R u76 Z496 76),Z2052,Z3331,Z4147⟩,⟨Z1019,Z2361,Z3762,Z1019⟩,⟨Z1501,(R Z2589 u122 122),Z3950,Z1501⟩,⟨(R u51 Z1773 51),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4065 u96 96),(R u51 Z1773 51)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u101 Z1890 101),(R u57 Z3117 57),Z4087⟩,⟨Z630,(R Z2142 u58 58),Z3559,Z630⟩,⟨(R u85 Z1109 85),Z2392,Z3835,(R u85 Z1109 85)⟩,⟨(R Z1548 u96 96),Z2688,(R Z3975 u79 79),(R Z1548 u96 96)⟩⟩,⟨⟨(R u76 Z181 76),(R u101 Z1934 101),(R Z3207 u122 122),Z4111⟩,⟨Z787,(R u76 Z2264 76),Z3652,Z787⟩,⟨(R u56 Z1192 56),(R (R Z2461 u44 44) u64 64),Z3877,(R u56 Z1192 56)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2770,Z4015,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z308,(R u56 Z2017 56),Z3296,(R Z4131 u107 107)⟩,⟨Z921,Z2340,Z3716,Z921⟩,⟨(R (R Z1336 u92 92) u122 122),(R u57 (R u51 Z2490 51) 57),Z3909,(R (R Z1336 u92 92) u122 122)⟩,⟨Z1737,(R u56 Z2869 56),Z4036,Z1737⟩⟩,⟨⟨(R u76 Z500 76),(R Z2061 u120 120),Z3339,Z4159⟩,⟨(R Z1039 u92 92),Z2368,Z3776,(R Z1039 u92 92)⟩,⟨Z1510,(R (R u51 Z2615 51) u59 59),Z3955,Z1510⟩,⟨(R u51 Z1785 51),(R u121 Z2942 121),(R (R Z4069 u96 96) u107 107),(R u51 Z1785 51)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1895 101),(R u121 Z3138 121),Z4097⟩,⟨Z694,(R Z2167 u122 122),Z3570,Z694⟩,⟨Z1129,Z2400,Z3860,Z1129⟩,⟨Z1557,(R u37 (R u21 Z2716 21) 37),(R Z3980 u79 79),Z1557⟩⟩,⟨⟨(R u76 Z185 76),(R u37 Z1960 37),(R (R Z3232 u59 59) u64 64),Z4115⟩,⟨(R u76 Z816 76),(R u76 Z2268 76),Z3658,(R u76 Z816 76)⟩,⟨Z1220,Z2472,Z3881,Z1220⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2797,(R Z4021 u20 20),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z402,(R u56 Z2028 56),(R (R Z3315 u96 96) u120 120),Z4136⟩,⟨Z925,Z2345,Z3722,Z925⟩,⟨(R u91 (R u75 Z1379 75) 91),Z2560,Z3917,(R u91 (R u75 Z1379 75) 91)⟩,⟨Z1756,(R (R u56 Z2881 56) u64 64),(R Z4040 u107 107),Z1756⟩⟩,⟨⟨Z504,(R u57 Z2067 57),Z3454,Z4166⟩,⟨(R u21 Z1057 21),Z2374,Z3784,(R u21 Z1057 21)⟩,⟨Z1515,Z2647,Z3960,Z1515⟩,⟨(R Z1839 u44 44),Z3052,(R Z4074 u96 96),(R Z1839 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1866,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4080⟩,⟨(R u76 (R u75 Z596 75) 76),(R u121 Z2096 121),Z3500,(R u76 (R u75 Z596 75) 76)⟩,⟨Z1076,Z2382,Z3816,Z1076⟩,⟨Z1533,(R u56 (R u51 Z2653 51) 56),(R Z3967 u79 79),Z1533⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1907 37),(R (R Z3180 u58 58) u64 64),Z4102⟩,⟨(R Z747 u11 11),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3617,(R Z747 u11 11)⟩,⟨(R u85 Z1156 85),Z2435,Z3866,(R u85 Z1156 85)⟩,⟨(R u91 Z1597 91),(R u101 (R u85 Z2745 85) 101),Z3993,(R u91 Z1597 91)⟩⟩,⟨⟨Z262,(R u101 Z1987 101),(R Z3258 u123 123),Z4122⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z2294 37),Z3670,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2482,Z3886,(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1723,(R u56 (R u51 Z2812 51) 56),(R Z4026 u20 20),Z1723⟩⟩,⟨⟨Z469,Z2044,Z3322,Z4143⟩,⟨(R (R Z957 u20 20) u27 27),Z2353,Z3759,(R (R Z957 u20 20) u27 27)⟩,⟨(R u85 Z1475 85),Z2583,Z3947,(R u85 Z1475 85)⟩,⟨Z1765,(R u57 Z2925 57),Z4047,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1870,(R u57 Z3106 57),(R Z4084 u107 107)⟩,⟨(R (R u76 Z617 76) u92 92),(R (R Z2138 u44 44) u58 58),Z3521,(R (R u76 Z617 76) u92 92)⟩,⟨(R u85 Z1104 85),Z2387,Z3829,(R u85 Z1104 85)⟩,⟨Z1545,Z2661,(R (R Z3971 u79 79) u107 107),Z1545⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u37 Z1913 37),Z3199,Z4106⟩,⟨Z781,Z2261,Z3632,Z781⟩,⟨(R u85 Z1170 85),(R (R Z2458 u44 44) u64 64),Z3874,(R u85 Z1170 85)⟩,⟨Z1620,(R u56 Z2765 56),Z4001,Z1620⟩⟩,⟨⟨Z290,(R u101 Z1998 101),(R Z3263 u123 123),(R Z4127 u107 107)⟩,⟨Z903,Z2330,Z3712,Z903⟩,⟨(R u28 Z1302 28),Z2486,Z3906,(R u28 Z1302 28)⟩,⟨Z1729,(R (R Z2855 u115 115) u120 120),(R Z4032 u20 20),Z1729⟩⟩,⟨⟨(R u76 Z497 76),Z2055,Z3333,Z4156⟩,⟨Z1031,Z2365,Z3763,Z1031⟩,⟨Z1503,(R Z2591 u122 122),(R Z3951 u107 107),Z1503⟩,⟨Z1774,(R u121 Z2939 121),(R Z4066 u96 96),Z1774⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1891 101),(R u57 Z3118 57),Z4088⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R (R Z2143 u44 44) u58 58),Z3560,(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u85 Z1110 85),Z2394,Z3854,(R u85 Z1110 85)⟩,⟨(R Z1550 u96 96),Z2689,(R Z3976 u79 79),(R Z1550 u96 96)⟩⟩,⟨⟨(R u76 Z182 76),(R u101 Z1936 101),(R Z3209 u122 122),Z4112⟩,⟨Z793,(R u76 Z2265 76),Z3653,Z793⟩,⟨(R u56 Z1197 56),Z2462,Z3878,(R u56 Z1197 56)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2771,(R Z4017 u20 20),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z309,(R u56 Z2019 56),Z3302,(R Z4132 u107 107)⟩,⟨Z922,Z2341,Z3718,Z922⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z2537 u81 81) u115 115),Z3910,(R (R Z1337 u92 92) u122 122)⟩,⟨Z1752,(R u56 Z2875 56),Z4037,Z1752⟩⟩,⟨⟨(R u76 Z501 76),(R Z2062 u120 120),Z3341,Z4160⟩,⟨(R Z1040 u92 92),Z2369,Z3778,(R Z1040 u92 92)⟩,⟨Z1511,(R (R u51 Z2616 51) u59 59),Z3956,Z1511⟩,⟨(R (R (R Z1817 u67 67) u107 107) u115 115),(R u121 Z2943 121),(R Z4070 u96 96),(R (R (R Z1817 u67 67) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1896 101),(R u121 Z3144 121),Z4098⟩,⟨Z697,(R Z2168 u122 122),Z3591,Z697⟩,⟨(R u21 Z1130 21),Z2401,Z3861,(R u21 Z1130 21)⟩,⟨Z1561,(R u37 (R u21 Z2719 21) 37),(R Z3981 u20 20),Z1561⟩⟩,⟨⟨Z186,(R u37 Z1970 37),(R (R Z3233 u59 59) u64 64),Z4116⟩,⟨(R u76 Z821 76),(R u76 Z2269 76),Z3661,(R u76 Z821 76)⟩,⟨(R u57 Z1242 57),Z2473,Z3882,(R u57 Z1242 57)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z2802 u120 120),(R Z4022 u20 20),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z405,Z2029,(R (R Z3316 u96 96) u120 120),Z4138⟩,⟨Z928,Z2346,Z3724,Z928⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z2562 u58 58),(R Z3940 u79 79),(R u91 (R u75 Z1384 75) 91)⟩,⟨Z1758,(R (R u56 Z2884 56) u64 64),Z4041,Z1758⟩⟩,⟨⟨Z505,(R u57 Z2070 57),Z3458,Z4167⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2376,Z3786,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1516,(R u56 (R u51 Z2648 51) 56),(R Z3961 u79 79),Z1516⟩,⟨(R Z1842 u44 44),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z4076 u96 96),(R Z1842 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z1867,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4081⟩,⟨(R u76 (R u75 Z598 75) 76),(R (R Z2112 u73 73) u107 107),Z3501,(R u76 (R u75 Z598 75) 76)⟩,⟨(R u21 Z1080 21),Z2383,Z3823,(R u21 Z1080 21)⟩,⟨Z1536,(R u51 Z2655 51),(R Z3968 u79 79),Z1536⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1910 37),(R (R Z3181 u58 58) u64 64),Z4103⟩,⟨(R Z749 u11 11),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3618,(R Z749 u11 11)⟩,⟨(R u85 Z1158 85),Z2439,Z3868,(R u85 Z1158 85)⟩,⟨Z1608,(R u101 (R u85 Z2746 85) 101),Z3995,Z1608⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1995 101),(R Z3259 u123 123),Z4123⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2304 101),Z3707,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1288,Z2483,(R Z3900 u20 20),Z1288⟩,⟨Z1724,(R u56 (R u51 Z2813 51) 56),(R Z4028 u20 20),Z1724⟩⟩,⟨⟨Z478,Z2046,Z3327,Z4145⟩,⟨(R u91 Z967 91),Z2356,Z3760,(R u91 Z967 91)⟩,⟨(R u85 Z1481 85),Z2586,Z3948,(R u85 Z1481 85)⟩,⟨Z1770,(R u57 Z2926 57),Z4048,Z1770⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57),Z4085⟩,⟨Z621,(R (R Z2140 u44 44) u58 58),Z3524,Z621⟩,⟨(R u85 Z1106 85),Z2388,Z3830,(R u85 Z1106 85)⟩,⟨Z1546,(R u56 Z2664 56),(R Z3972 u79 79),Z1546⟩⟩,⟨⟨(R u76 Z178 76),(R u101 Z1932 101),(R Z3205 u122 122),Z4108⟩,⟨Z785,(R u76 Z2262 76),Z3635,Z785⟩,⟨Z1182,(R Z2459 u64 64),Z3875,Z1182⟩,⟨(R Z1630 u64 64),(R u56 Z2767 56),Z4011,(R Z1630 u64 64)⟩⟩,⟨⟨Z291,Z2011,Z3291,(R Z4128 u107 107)⟩,⟨(R Z906 u20 20),Z2332,Z3713,(R Z906 u20 20)⟩,⟨(R Z1313 u58 58),Z2487,Z3907,(R Z1313 u58 58)⟩,⟨Z1734,(R u56 Z2862 56),(R Z4033 u20 20),Z1734⟩⟩,⟨⟨(R u76 Z498 76),(R Z2058 u120 120),Z3335,Z4157⟩,⟨(R Z1036 u92 92),Z2366,Z3764,(R Z1036 u92 92)⟩,⟨Z1504,(R Z2592 u122 122),Z3952,Z1504⟩,⟨(R u51 Z1775 51),(R u121 Z2940 121),(R Z4067 u96 96),(R u51 Z1775 51)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1892 101),Z3129,Z4093⟩,⟨Z671,(R Z2164 u122 122),Z3566,Z671⟩,⟨(R u85 Z1111 85),Z2395,Z3858,(R u85 Z1111 85)⟩,⟨Z1553,Z2693,(R Z3978 u79 79),Z1553⟩⟩,⟨⟨Z183,(R u101 Z1937 101),(R Z3210 u122 122),Z4113⟩,⟨Z797,Z2266,Z3654,Z797⟩,⟨(R u56 Z1202 56),Z2467,Z3879,(R u56 Z1202 56)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2778,(R (R Z4019 u20 20) u96 96),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),(R u56 Z2023 56),(R (R Z3312 u96 96) u120 120),Z4133⟩,⟨Z923,Z2342,Z3719,Z923⟩,⟨(R (R Z1338 u92 92) u122 122),Z2541,Z3915,(R (R Z1338 u92 92) u122 122)⟩,⟨Z1753,(R u56 Z2878 56),Z4038,Z1753⟩⟩,⟨⟨Z502,(R Z2063 u120 120),Z3351,Z4161⟩,⟨(R Z1041 u92 92),Z2371,Z3780,(R Z1041 u92 92)⟩,⟨Z1512,(R (R u51 Z2618 51) u59 59),Z3958,Z1512⟩,⟨Z1818,(R u121 Z2944 121),(R Z4071 u96 96),Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1898 101),Z3158,Z4099⟩,⟨Z709,(R Z2169 u122 122),Z3613,Z709⟩,⟨(R u21 Z1140 21),Z2411,Z3862,(R u21 Z1140 21)⟩,⟨Z1563,(R u37 (R u21 Z2720 21) 37),Z3983,Z1563⟩⟩,⟨⟨(R u76 Z187 76),(R u37 Z1972 37),(R (R Z3234 u59 59) u64 64),Z4118⟩,⟨(R (R Z827 u79 79) u96 96),(R Z2270 u107 107),Z3665,(R (R Z827 u79 79) u96 96)⟩,⟨(R Z1256 u27 27),Z2475,Z3883,(R Z1256 u27 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z2803 u120 120),(R Z4023 u20 20),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u1 Z414 1),(R u56 Z2030 56),Z3317,Z4139⟩,⟨Z929,Z2347,Z3746,Z929⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2563 u58 58),(R Z3943 u20 20),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z1760,(R (R u56 Z2885 56) u64 64),Z4042,Z1760⟩⟩,⟨⟨(R u76 (R u75 Z592 75) 76),(R u57 Z2074 57),Z3463,(R u76 (R u75 Z592 75) 76)⟩,⟨(R u85 Z1060 85),Z2378,Z3787,(R u85 Z1060 85)⟩,⟨Z1518,(R u51 Z2649 51),(R (R Z3963 u20 20) u79 79),Z1518⟩,⟨(R Z1843 u44 44),Z3095,(R Z4077 u96 96),(R Z1843 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z1868,(R (R Z3103 u92 92) u123 123),Z4082⟩,⟨(R u76 (R u75 Z600 75) 76),Z2117,Z3503,(R u76 (R u75 Z600 75) 76)⟩,⟨(R u21 Z1082 21),Z2385,Z3826,(R u21 Z1082 21)⟩,⟨Z1543,(R u56 Z2658 56),(R Z3969 u79 79),Z1543⟩⟩,⟨⟨Z141,(R u37 Z1911 37),(R Z3183 u58 58),(R Z4104 u107 107)⟩,⟨Z777,(R (R Z2196 u11 11) u59 59),Z3619,Z777⟩,⟨(R u85 Z1159 85),(R (R Z2456 u44 44) u64 64),Z3871,(R u85 Z1159 85)⟩,⟨(R u28 Z1612 28),Z2753,(R Z3997 u107 107),(R u28 Z1612 28)⟩⟩,⟨⟨Z284,(R u101 Z1996 101),(R Z3260 u123 123),(R Z4124 u107 107)⟩,⟨Z883,(R u101 Z2317 101),Z3708,Z883⟩,⟨Z1296,Z2484,Z3901,Z1296⟩,⟨Z1726,(R u56 Z2814 56),(R Z4029 u20 20),Z1726⟩⟩,⟨⟨Z479,Z2048,Z3328,Z4146⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2358,Z3761,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1500,(R Z2588 u122 122),Z3949,Z1500⟩,⟨(R u51 Z1771 51),(R u57 Z2928 57),Z4049,(R u51 Z1771 51)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 Z1889 101),(R u57 Z3112 57),Z4086⟩,⟨Z622,(R (R Z2141 u44 44) u58 58),Z3525,Z622⟩,⟨(R u85 Z1107 85),Z2389,Z3833,(R u85 Z1107 85)⟩,⟨(R Z1547 u96 96),Z2687,(R Z3973 u79 79),(R Z1547 u96 96)⟩⟩,⟨⟨Z180,(R u101 Z1933 101),(R Z3206 u122 122),Z4109⟩,⟨Z786,Z2263,Z3641,Z786⟩,⟨(R u56 Z1191 56),(R (R Z2460 u44 44) u64 64),Z3876,(R u56 Z1191 56)⟩,⟨Z1659,(R u56 Z2768 56),Z4013,Z1659⟩⟩,⟨⟨(R Z297 u69 69),Z2016,Z3293,(R Z4130 u107 107)⟩,⟨Z920,Z2335,Z3715,Z920⟩,⟨Z1331,Z2488,(R Z3908 u107 107),Z1331⟩,⟨Z1735,(R u56 Z2865 56),(R Z4035 u96 96),Z1735⟩⟩,⟨⟨(R u76 Z499 76),(R Z2060 u120 120),Z3337,Z4158⟩,⟨(R Z1037 u92 92),Z2367,Z3775,(R Z1037 u92 92)⟩,⟨Z1507,(R Z2593 u122 122),Z3953,Z1507⟩,⟨(R u51 Z1782 51),(R u121 Z2941 121),(R Z4068 u96 96),(R u51 Z1782 51)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1894 101),(R u121 Z3132 121),Z4094⟩,⟨Z678,(R Z2166 u122 122),Z3569,Z678⟩,⟨(R u85 Z1112 85),Z2399,Z3859,(R u85 Z1112 85)⟩,⟨Z1556,(R u37 (R u21 Z2710 21) 37),(R Z3979 u79 79),Z1556⟩⟩,⟨⟨(R u76 Z184 76),(R u101 Z1941 101),Z3211,(R Z4114 u107 107)⟩,⟨(R u76 Z814 76),(R u76 Z2267 76),Z3656,(R u76 Z814 76)⟩,⟨Z1214,Z2470,Z3880,Z1214⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2796,(R Z4020 u20 20),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z401,(R u56 Z2025 56),(R (R Z3314 u96 96) u120 120),Z4135⟩,⟨Z924,Z2343,Z3721,Z924⟩,⟨(R (R Z1340 u92 92) u122 122),Z2547,Z3916,(R (R Z1340 u92 92) u122 122)⟩,⟨Z1754,(R (R u56 Z2880 56) u64 64),Z4039,Z1754⟩⟩,⟨⟨Z503,Z2064,Z3380,Z4165⟩,⟨(R u21 Z1052 21),Z2372,Z3782,(R u21 Z1052 21)⟩,⟨Z1513,(R (R u51 Z2619 51) u59 59),Z3959,Z1513⟩,⟨Z1830,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4073 u96 96),Z1830⟩⟩⟩,⟨⟨⟨Z87,(R u101 (R Z1904 u69 69) 101),Z3166,Z4100⟩,⟨Z719,(R (R Z2191 u44 44) u59 59),Z3614,Z719⟩,⟨(R u21 Z1142 21),Z2416,Z3863,(R u21 Z1142 21)⟩,⟨Z1569,(R u101 (R u85 Z2736 85) 101),(R Z3987 u96 96),Z1569⟩⟩,⟨⟨Z247,(R u101 Z1985 101),(R (R Z3236 u59 59) u64 64),Z4119⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z2285 37),Z3666,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2477,Z3884,(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z2806,(R (R Z4024 u20 20) u107 107),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z459,(R u56 Z2031 56),Z3318,Z4140⟩,⟨(R Z932 u81 81),Z2348,Z3756,(R Z932 u81 81)⟩,⟨(R u28 Z1407 28),(R Z2565 u58 58),Z3944,(R u28 Z1407 28)⟩,⟨Z1761,(R u57 Z2923 57),Z4044,Z1761⟩⟩,⟨⟨(R u76 (R u75 Z593 75) 76),(R u57 Z2076 57),Z3467,(R u76 (R u75 Z593 75) 76)⟩,⟨(R u85 Z1066 85),Z2379,Z3789,(R u85 Z1066 85)⟩,⟨Z1519,(R u51 Z2650 51),(R Z3964 u79 79),Z1519⟩,⟨(R Z1844 u44 44),(R (R Z3099 u122 122) u123 123),(R Z4078 u96 96),(R Z1844 u44 44)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
