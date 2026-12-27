import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2610774 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532083) (lf 123709890978005) (lf 141303956250849)) (node (lf 1220629) (lf 17114325179) (lf 129757943185572) (lf 3178833)) (node (lf 1466531) (lf 1794253) (lf 16980484269) (lf 11275624488)) (node (lf 1417261) (lf 132506252353681) (lf 137454121795762) (lf 16643981379))) (node (node (lf 11074084997) (lf 846777897163456660) (lf 1826911) (lf 3211529)) (node (lf 18143619751945) (lf 565315) (lf 1071984270166999206) (lf 3342691)) (node (lf 11611185285) (lf 14832771277) (lf 132507192058063) (lf 1925155)) (node (lf 15906349229) (lf 50583239688212) (lf 8523833403) (lf 15435874390))) (node (node (lf 1677795333) (lf 4094124083) (lf 17114587355) (lf 3211559)) (node (lf 846764701211852940) (lf 14295801989) (lf 16712016103) (lf 10939924496)) (node (lf 22542605918217) (lf 7449862223) (lf 62129722695729) (lf 123156577386536)) (node (lf 16040452239) (lf 136904298930389) (lf 141304224653533) (lf 131956831289446))) (node (node (lf 11610988677) (lf 8389107757) (lf 141302345441489) (lf 3211583)) (node (lf 2214797329) (lf 4765294601) (lf 1958123) (lf 1335320)) (node (lf 8560118005452542083208) (lf 62128917192783) (lf 9445818464107209818288) (lf 131953475846196)) (node (lf 132503030849705) (lf 14698569883) (lf 141304358985967) (lf 139654620758136)))) (node (node (node (lf 9518817198302440767492) (lf 33538661720085) (lf 14832853205) (lf 1157564758855909600)) (node (lf 29138736029701) (lf 2089151) (lf 1892455) (lf 3277149)) (node (lf 24741763391493) (lf 1925327) (lf 69826572574823) (lf 1597475)) (node (lf 7315267629) (lf 5839167571) (lf 141303956054201) (lf 17046683715))) (node (node (lf 11074183301) (lf 1515687) (lf 69825498701911) (lf 3195163)) (node (lf 17593863929864) (lf 1614019) (lf 1908841) (lf 3309933)) (node (lf 25841275035655) (lf 15906480325) (lf 132507191861423) (lf 16107462768)) (node (lf 4228259887) (lf 121510599237829) (lf 17114816731) (lf 16643981398))) (node (node (lf 2751602697) (lf 12685107355) (lf 53332690051105) (lf 3326247)) (node (lf 990895282450497676) (lf 6912860231) (lf 136904835915945) (lf 13087408144)) (node (lf 468400752277372936) (lf 14966989007) (lf 4169459615997977296944) (lf 131952670539816)) (node (lf 62125695688745) (lf 1794139) (lf 1153060609606910140) (lf 16107044971))) (node (node (lf 11745239183) (lf 139100906021045) (lf 9445746397716005126304) (lf 3178821)) (node (lf 1297089471455625232) (lf 57179973926980) (lf 68727060930637) (lf 1597464)) (node (lf 483373) (lf 53331750395921) (lf 1007699) (lf 14227767363)) (node (lf 132503030833297) (lf 68725987057755) (lf 1153061709118423230) (lf 132503030833297)))) (node (node (node (lf 1089541) (lf 32988905898004) (lf 15101305045) (lf 3195139)) (node (lf 10182836929063844724740) (lf 4228259873) (lf 468430992672604198) (lf 3244383)) (node (lf 99517413531813) (lf 5436448837) (lf 69826572574767) (lf 14228414548)) (node (lf 7315365933) (lf 5839151123) (lf 140754200232120) (lf 126458065109076))) (node (node (lf 2617319431) (lf 1564839) (lf 12913153249393756520526) (lf 3293473)) (node (lf 1532059) (lf 1613893) (lf 8121032807) (lf 3285391)) (node (lf 10846892702916925472774) (lf 8707854109071898083468) (lf 140203773255855) (lf 16912769148)) (node (lf 7449600047) (lf 972894631594852500) (lf 2072701) (lf 15033262176))) (node (node (lf 11275411588) (lf 16845856923) (lf 53332622934048) (lf 3260715)) (node (lf 1826977) (lf 56630687948871) (lf 136905372803241) (lf 126453501706256)) (node (lf 128104984289447) (lf 16040714439) (lf 141303419363565) (lf 12080144436)) (node (lf 3288702993) (lf 6376087635) (lf 2089087) (lf 16912449643))) (node (node (lf 2951695242168969035784) (lf 16980091061) (lf 13060772241828601151522) (lf 3211591)) (node (lf 15100813457) (lf 57179973910536) (lf 13429788191944845393964) (lf 15435874328)) (node (lf 1417379) (lf 62128917192721) (lf 679987) (lf 15033172035)) (node (lf 1080961229026295952) (lf 68725987057741) (lf 141304359002353) (lf 1080961229026295952)))) (node (node (node (lf 4630683653) (lf 846777897163571364) (lf 139103053717709) (lf 3260675)) (node (lf 14295408773) (lf 34088887386144) (lf 128108608413863) (lf 3342687)) (node (lf 12148088997) (lf 7315497029) (lf 110620845065368920025317422) (lf 15033720928)) (node (lf 12684992677) (lf 51132995510293) (lf 8523849851) (lf 136353669906516))) (node (node (lf 22541666164743) (lf 16711622825) (lf 15101321435) (lf 3227941)) (node (lf 12684845197) (lf 11953868503918561476612) (lf 66528037642281) (lf 3187075)) (node (lf 15503532199) (lf 7449747535) (lf 9372022478413690945710) (lf 11274838056)) (node (lf 16040468655) (lf 51682885648454) (lf 68727664902204) (lf 138553498501216))) (node (node (lf 95117487743109) (lf 8389107771) (lf 123710025179345) (lf 3227955)) (node (lf 12819062927) (lf 13826056386) (lf 909419) (lf 136349106503696)) (node (lf 128105521160329) (lf 8781650092566125265038) (lf 141303419314353) (lf 123157382692916)) (node (lf 62125695639569) (lf 14967087323) (lf 69827176546398) (lf 136355548954736))) (node (node (lf 7674638256168252850316) (lf 8523341883) (lf 15906709669) (lf 3244363)) (node (lf 417827) (lf 745539) (lf 139104396091597) (lf 16643981336)) (node (lf 1532079) (lf 132505178595473) (lf 2056371) (lf 1925187)) (node (lf 3557187603) (lf 12839492374438441861204) (lf 141304358904033) (lf 3557187603))))) (node (node (node (node (lf 155653) (lf 1482805) (lf 139103322218715) (lf 1157564759124410608)) (node (lf 29138736029715) (lf 17114325179) (lf 127558517031076) (lf 3211601)) (node (lf 1859747) (lf 1925325) (lf 15906480301) (lf 12080021539)) (node (lf 3288703013) (lf 1080987069898670284) (lf 2039929) (lf 16644595832))) (node (node (lf 13221568645) (lf 12416606375) (lf 53332690034775) (lf 3244303)) (node (lf 2147688468) (lf 581699) (lf 1044962122311188646) (lf 3178861)) (node (lf 12148056197) (lf 15906513101) (lf 132507192058031) (lf 1335403)) (node (lf 15906218125) (lf 121510599237843) (lf 17114833147) (lf 876630))) (node (node (lf 2751537157) (lf 4228341811) (lf 17114587343) (lf 3227943)) (node (lf 990879889287708812) (lf 954875284410613892) (lf 15638257833) (lf 92368640737296)) (node (lf 216195324652584968) (lf 7449731087) (lf 62129722499121) (lf 126455112319016)) (node (lf 8781505959783715618958) (lf 15034163412) (lf 141304224653501) (lf 136354877866086))) (node (node (lf 13758472325) (lf 68723570810925) (lf 9445746397716005191888) (lf 3277119)) (node (lf 53328528744465) (lf 7047094343) (lf 1925347) (lf 11274616856)) (node (lf 8560118009301034123400) (lf 6510223437) (lf 9445818464106941382832) (lf 136351522422836)) (node (lf 132503030849681) (lf 9224371956933029675162) (lf 141304358985919) (lf 139654889193596)))) (node (node (node (lf 1335429) (lf 32988906012708) (lf 16980353243) (lf 1157563659344281824)) (node (lf 46730922074117) (lf 17114325167) (lf 61029808136231) (lf 3293533)) (node (lf 29139809902597) (lf 1794243) (lf 62129856897103) (lf 1335363)) (node (lf 4094009381) (lf 6107603027) (lf 136904835801273) (lf 17047249022))) (node (node (lf 13221666949) (lf 12819259559) (lf 69825498701903) (lf 3244315)) (node (lf 1269787) (lf 1630403) (lf 66528037642343) (lf 3342701)) (node (lf 56628003282983) (lf 13758931085) (lf 140203773452495) (lf 16643981347)) (node (lf 7449485359) (lf 119311307415701) (lf 17114816699) (lf 16912449622))) (node (node (lf 2751668233) (lf 16845873339) (lf 53332689952801) (lf 3162411)) (node (lf 990895282853150860) (lf 6912925767) (lf 16712081641) (lf 116557896908816)) (node (lf 468400752277356552) (lf 16040730831) (lf 508967238280806448) (lf 136350717116456)) (node (lf 7583703087) (lf 6376104027) (lf 1153060609606779068) (lf 16108052592))) (node (node (lf 13892722831) (lf 16980091067) (lf 9445746397715736690848) (lf 3227973)) (node (lf 1319057) (lf 43985163288584) (lf 68727060930605) (lf 14227767320)) (node (lf 483375) (lf 7584096337) (lf 1007667) (lf 14228676692)) (node (lf 132503030800529) (lf 68725718605909) (lf 1153061708313116862) (lf 132503030800529)))) (node (node (node (lf 1409359877) (lf 103915996995749) (lf 139103322218701) (lf 3219847)) (node (lf 10182981044251920580612) (lf 4094042145) (lf 495453140528185382) (lf 3277151)) (node (lf 95119098552453) (lf 6241787981) (lf 62129856700463) (lf 704547)) (node (lf 11879686309) (lf 14698586323) (lf 136904768684216) (lf 14227955796))) (node (node (lf 4764803079) (lf 104465954128038) (lf 12913288357932669026382) (lf 3326241)) (node (lf 1794203) (lf 5704884293) (lf 66527500754985) (lf 3309935)) (node (lf 10847144907794593103878) (lf 1695823) (lf 9372026984762366017742) (lf 17046683683)) (node (lf 11879702695) (lf 990909030104334484) (lf 68727732019261) (lf 15772418144))) (node (node (lf 11275468937) (lf 9224227824150620029082) (lf 53332622835744) (lf 3309867)) (node (lf 1269903) (lf 56630151012359) (lf 1117024664621465768) (lf 9664552976)) (node (lf 101716705222821) (lf 13893165199) (lf 132507192107217) (lf 13087703092)) (node (lf 7583703085) (lf 8255168603) (lf 69827243663455) (lf 16913358972))) (node (node (lf 6493974569610265067656) (lf 16980091053) (lf 1892579) (lf 3293511)) (node (lf 1335331) (lf 647245) (lf 16980517101) (lf 876568)) (node (lf 1532077) (lf 101553901350691461298487312) (lf 67076786634802) (lf 15033983072)) (node (lf 1080961228892078224) (lf 68725718556749) (lf 141304359002337) (lf 1080961228892078224)))) (node (node (node (lf 4630814725) (lf 846777897163571348) (lf 14832804045) (lf 3293443)) (node (lf 14295670933) (lf 4161142816) (lf 127008828350631) (lf 3162467)) (node (lf 11342749829) (lf 7315628109) (lf 110621361578709332567638062) (lf 15435874339)) (node (lf 11611185293) (lf 50583239802948) (lf 8389615707) (lf 138552693194836))) (node (node (lf 1677795335) (lf 136901614280873) (lf 140202833862863) (lf 3260709)) (node (lf 14832607387) (lf 14295867589) (lf 7584161833) (lf 3219847)) (node (lf 15503581351) (lf 6375989319) (lf 1974385) (lf 13087604776)) (node (lf 11745419407) (lf 6308946002) (lf 68727664771132) (lf 139653010145376))) (node (node (lf 112709673787525) (lf 68723570860085) (lf 123709890961617) (lf 3277107)) (node (lf 1564815) (lf 15436669122) (lf 876643) (lf 138548129792016)) (node (lf 6789194545579406164104) (lf 1712209) (lf 9445818464107210014928) (lf 126455917625396)) (node (lf 7583703057) (lf 14832853203) (lf 69827176546366) (lf 138554572243056))) (node (node (lf 7674638256168252850312) (lf 8523341871) (lf 15637979301) (lf 3260747)) (node (lf 811043) (lf 12175328519692063703106) (lf 139104396091565) (lf 16912449560)) (node (lf 1925295) (lf 132506252353741) (lf 1859795) (lf 1597547)) (node (lf 11289668610479358230546) (lf 12839492374438441861196) (lf 141304224751857) (lf 11289668610479358230546))))) (node (node (node (node (lf 155655) (lf 33538661834773) (lf 15101305051) (lf 1157564759124410592)) (node (lf 46730922074131) (lf 1564847) (lf 129757540286628) (lf 3178845)) (node (lf 1351717) (lf 1695939) (lf 9298240007368015970476) (lf 12080930868)) (node (lf 4094042157) (lf 1080978823360118928) (lf 141303956185305) (lf 16912449603))) (node (node (lf 11074117765) (lf 12819308711) (lf 69825498701915) (lf 3178773)) (node (lf 1677885448) (lf 680003) (lf 1071984270166769830) (lf 3195245)) (node (lf 6641602578041397330052) (lf 14027432077) (lf 140203907735759) (lf 1925283)) (node (lf 1433647) (lf 119311307530437) (lf 16980599003) (lf 1925206))) (node (node (lf 22541666230281) (lf 4501284810151336230938) (lf 1843297) (lf 3260711)) (node (lf 990895282853200020) (lf 1630279) (lf 136905372803303) (lf 98965710602256)) (node (lf 468400752277372964) (lf 4058707078566841466894) (lf 508967238281003088) (lf 11275165736)) (node (lf 1450033) (lf 16644776148) (lf 139104127525053) (lf 138553901154406))) (node (node (lf 13758734477) (lf 11658900734477227950124) (lf 8302034753247350751392) (lf 3326271)) (node (lf 6509830169) (lf 5436399625) (lf 2056427) (lf 12080021528)) (node (lf 8560118009301034107016) (lf 7583965261) (lf 9445818463007429755056) (lf 138550545711156)) (node (lf 97318390276241) (lf 1810525) (lf 1153061709118554334) (lf 97318390276241)))) (node (node (node (lf 1597573) (lf 32988906012692) (lf 123709890928845) (lf 3162371)) (node (lf 46732801155093) (lf 4228358193) (lf 495453140528414790) (lf 3342685)) (node (lf 10773096719422698307588) (lf 1053962173398220994) (lf 62129856897071) (lf 1597603)) (node (lf 3020201997) (lf 5704933395) (lf 140754200363224) (lf 14227783764))) (node (node (lf 13221798021) (lf 1564851) (lf 69825364451415) (lf 3277083)) (node (lf 155035032051730) (lf 1728707) (lf 7584161895) (lf 3211631)) (node (lf 56627600613383) (lf 15906611405) (lf 140203773452463) (lf 16644333688)) (node (lf 4228243495) (lf 990910679573217476) (lf 16846119099) (lf 17046683734))) (node (node (lf 79790579942186610048679940) (lf 16845889723) (lf 53332555735073) (lf 3195179)) (node (lf 1319055) (lf 5839052807) (lf 16175145129) (lf 9664380944)) (node (lf 97318121824421) (lf 14027448463) (lf 508967238012370992) (lf 138549740404776)) (node (lf 3288703017) (lf 6241869907) (lf 1139548160517701820) (lf 16643981419))) (node (node (lf 13892968591) (lf 12685058221) (lf 9445746396616225063072) (lf 3293509)) (node (lf 1843361) (lf 57179302821896) (lf 62129722466349) (lf 704536)) (node (lf 10994736881380318609442) (lf 6510223377) (lf 811091) (lf 704579)) (node (lf 797232803100295312) (lf 53332555767885) (lf 1148555359906676926) (lf 797232803100295312)))) (node (node (node (lf 4630585349) (lf 103916265447589) (lf 15101305037) (lf 3227907)) (node (lf 10182981059645083369476) (lf 4161241136) (lf 131407277777095) (lf 3293535)) (node (lf 11611218085) (lf 7315529805) (lf 69826438291535) (lf 1335382)) (node (lf 12685025453) (lf 119860996235458) (lf 1153058409375531192) (lf 15772319828))) (node (node (lf 4765048839) (lf 12416622761) (lf 12913288357382577635406) (lf 3178789)) (node (lf 14698373275) (lf 5167947781) (lf 7047274537) (lf 3342703)) (node (lf 11745435815) (lf 5436465223) (lf 8855513644349823500462) (lf 17046986878)) (node (lf 12819243183) (lf 990910679573102740) (lf 68726792364093) (lf 131956428636256))) (node (node (lf 1155085) (lf 1548349) (lf 53332488618016) (lf 3326251)) (node (lf 1564827) (lf 56630687883271) (lf 1925227) (lf 15771762704)) (node (lf 128104984289445) (lf 16040845519) (lf 132507192107185) (lf 116560312827956)) (node (lf 3288670225) (lf 6376087579) (lf 69827243532351) (lf 17046683755))) (node (node (lf 7674566190327676371080) (lf 1135011022429913260) (lf 15235326117) (lf 3162443)) (node (lf 303139) (lf 745549) (lf 16175177933) (lf 1925144)) (node (lf 1925293) (lf 132506252353743) (lf 2056419) (lf 15435874371)) (node (lf 1466419) (lf 105181121531399715726983244) (lf 141304358969585) (lf 1466419)))) (node (node (node (lf 9463472261) (lf 828761849185206420) (lf 16980353237) (lf 3326211)) (node (lf 117110136283269) (lf 4026925088) (lf 131407143297191) (lf 3228003)) (node (lf 99517413499013) (lf 3984911095072614285324) (lf 110621361574202983892762670) (lf 15436374118)) (node (lf 15906218149) (lf 50583239802900) (lf 8389615675) (lf 139652204838996))) (node (node (lf 2751537159) (lf 136351858458792) (lf 15101321423) (lf 3309861)) (node (lf 12684894357) (lf 117111747289221) (lf 8121032745) (lf 9663873040)) (node (lf 1035923583082487970) (lf 7449731143) (lf 62129856946257) (lf 116559507521576)) (node (lf 16040452263) (lf 5839142982) (lf 68726725247036) (lf 15435915366))) (node (node (lf 11611021453) (lf 4094074925) (lf 123709890961569) (lf 3309875)) (node (lf 999903581619568782) (lf 5436399685) (lf 1007723) (lf 139647641436176)) (node (lf 8560118009301034123428) (lf 6510223439) (lf 9445818464107210014896) (lf 12080472116)) (node (lf 91882494582086001678942224) (lf 16846135515) (lf 69827176415294) (lf 139654083887216))) (node (node (lf 7674638256168252833928) (lf 1432213954964701230) (lf 15906414757) (lf 3293515)) (node (lf 1351843) (lf 1695949) (lf 132507057627309) (lf 17046683672)) (node (lf 1532067) (lf 123709085556881) (lf 1859763) (lf 16107044931)) (node (lf 1482931) (lf 12839492372788973043788) (lf 141304224751841) (lf 1482931))))) (node (node (node (node (lf 548871) (lf 29140480991253) (lf 139103053766869) (lf 1157564759124345056)) (node (lf 46732801122323) (lf 17114325167) (lf 129757942939812) (lf 3244381)) (node (lf 29140078370853) (lf 1794255) (lf 1957999) (lf 548899)) (node (lf 3288702989) (lf 1728595) (lf 141303956185273) (lf 16913031292))) (node (node (lf 13221601413) (lf 1564857) (lf 53332690001999) (lf 3277077)) (node (lf 2147688456) (lf 811075) (lf 1071983720075411622) (lf 3244397)) (node (lf 1368103) (lf 14832738501) (lf 140203907735727) (lf 16107044899)) (node (lf 3288719399) (lf 117112149942421) (lf 16980598971) (lf 16107044950))) (node (node (lf 1677860873) (lf 12819341499) (lf 53332690051153) (lf 3309863)) (node (lf 990895282853200012) (lf 5839118407) (lf 132506789404841) (lf 9664225296)) (node (lf 468396903785332744) (lf 14027448519) (lf 508967238281003056) (lf 15771959336)) (node (lf 3288719401) (lf 16644833497) (lf 1153060609606910172) (lf 139653412798566))) (node (node (lf 1216014783430647814) (lf 12685107381) (lf 9445746397716005191840) (lf 3350935)) (node (lf 6509830161) (lf 7047012361) (lf 1941613) (lf 548888)) (node (lf 385069) (lf 62128917192781) (lf 1007715) (lf 139650057355316)) (node (lf 132503030833321) (lf 53332555817045) (lf 1153061709118554302) (lf 132503030833321)))) (node (node (node (lf 13020446852) (lf 29140413874196) (lf 139103322218709) (lf 3187075)) (node (lf 46732801122309) (lf 4228358177) (lf 495453140528414758) (lf 3211615)) (node (lf 10773132750418740527108) (lf 1679437) (lf 69826572574799) (lf 14227767331)) (node (lf 7315234853) (lf 6107619411) (lf 140754200363192) (lf 123159530176596))) (node (node (lf 7231862348606289805445) (lf 1466535) (lf 69825364418639) (lf 3178785)) (node (lf 155037179535378) (lf 1859779) (lf 62129454243881) (lf 3244399)) (node (lf 56628003266567) (lf 15906480269) (lf 131407143362735) (lf 16912449571)) (node (lf 7449468967) (lf 990910679573217428) (lf 9372081034554964132026) (lf 126458870415456))) (node (node (lf 92918464454789) (lf 12550824091) (lf 53332622934096) (lf 3244331)) (node (lf 1564833) (lf 6912794631) (lf 16712016041) (lf 123154966773776)) (node (lf 101716168335525) (lf 14966972615) (lf 508966138500743216) (lf 139649252048936)) (node (lf 62125695672361) (lf 8255152219) (lf 1153060608667254972) (lf 16644923512))) (node (node (lf 1771031555610981269512) (lf 139100905971885) (lf 1859683) (lf 3342661)) (node (lf 15100813457) (lf 57179973926920) (lf 13429734148749316948012) (lf 15033171992)) (node (lf 1433773) (lf 7583965201) (lf 811059) (lf 1597526)) (node (lf 1080961229026328744) (lf 68725987057749) (lf 141304359002361) (lf 1080961229026328744)))) (node (node (node (lf 2483200005) (lf 103915996881045) (lf 16980386013) (lf 3252619)) (node (lf 12147925125) (lf 4161241120) (lf 131407277777063) (lf 3318163)) (node (lf 99517145063557) (lf 6241755205) (lf 69826438291503) (lf 15033172003)) (node (lf 15906250925) (lf 1744981) (lf 2056315) (lf 131955623329876))) (node (node (lf 1122313) (lf 16711622837) (lf 140202833862875) (lf 3195173)) (node (lf 12684845205) (lf 5704818693) (lf 8121098345) (lf 3252619)) (node (lf 127005338443943) (lf 6376005711) (lf 9372026984762365821102) (lf 98967321215016)) (node (lf 11879702671) (lf 52232641470535) (lf 68727664902236) (lf 136354475212896))) (node (node (lf 9731940485) (lf 4094124085) (lf 123710025212121) (lf 3211569)) (node (lf 1826971) (lf 98531217821735768159698950) (lf 893035) (lf 131951059927056)) (node (lf 128105521225897) (lf 16040714383) (lf 141303419347121) (lf 12080300084)) (node (lf 7583703081) (lf 4501428942933745877018) (lf 69826438225983) (lf 17047576702))) (node (node (lf 7674638247921714299016) (lf 1564735) (lf 15906709701) (lf 3195211)) (node (lf 319523) (lf 876621) (lf 16175177901) (lf 16107044888)) (node (lf 1433763) (lf 123709085573265) (lf 2056403) (lf 15436636262)) (node (lf 3959857203) (lf 12839366271999406669900) (lf 141304358969569) (lf 3959857203)))) (node (node (node (lf 10000343173) (lf 846776247694688404) (lf 16980353229) (lf 3350935)) (node (lf 116560313360516) (lf 1597507) (lf 1071984270166999238) (lf 3309923)) (node (lf 12148121765) (lf 14027432133) (lf 140203907735783) (lf 876579)) (node (lf 12684992653) (lf 46734747664404) (lf 8523833435) (lf 15033172054))) (node (node (lf 22541666164741) (lf 4228358203) (lf 17114603743) (lf 3326245)) (node (lf 12684796045) (lf 13758931077) (lf 16175145191) (lf 9663963152)) (node (lf 1384489) (lf 5302181903) (lf 62129856946225) (lf 11274993704)) (node (lf 16040583343) (lf 6308945990) (lf 141304224768237) (lf 15772467302))) (node (node (lf 13758505101) (lf 8389107765) (lf 141302345474257) (lf 3277117)) (node (lf 1318945) (lf 7047012421) (lf 1941739) (lf 286744)) (node (lf 8560081976655523119240) (lf 7583965263) (lf 8892402629997261095088) (lf 15772057652)) (node (lf 97318524493969) (lf 14967070931) (lf 69826371108926) (lf 138555109113976))) (node (node (lf 3422724115) (lf 1564859) (lf 129757943185604) (lf 3342667)) (node (lf 1368227) (lf 1679555) (lf 16980484301) (lf 11274616867)) (node (lf 1053944579064430754) (lf 132505178579089) (lf 1728691) (lf 16107724912)) (node (lf 12550840499) (lf 12839492374438441812044) (lf 141304224686305) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17323f2c2cb0771 0x23405147e7883a 0x25c08b82208fd3 0x1fb62cc85dc8fd7) (w 0x3023f7c3890775 0xe6a3f8c1990336 0x17723f9c5b70ad2 0x23410647f58ad2)) (q (w 0x1fe616583be8fef 0x1fee19583270191 0x1ff601c803f0011 0x176a3ffc57d0941) (w 0x46410f48018a12 0x201627985c69007 0x11c05348078b4a 0x10f421c830c9013))) (q (q (w 0x20362b883ba9017 0x171c407c577075d 0x204e2d185c69023 0x191240ac3890739) (w 0x17bc40946458d62 0x1d8c3b28767102f 0x206e35d86769033 0x5fa40ec5a30b95)) (q (w 0x12ac2a6481f8516 0x208e279847e9043 0xee4412c5690bb1 0x20a62d185c8904f) (w 0x18a2415c5f31039 0x20b634786298d76 0x20be1f284e70b99 0x19f2418c4f30b9d)))) (q (q (q (w 0x5b417d86530d2e 0x1384293817e9067 0xcfc1a18826906b 0x5b430f8654867f) (w 0x195613885ca8687 0x3a413c41d075d 0x173a3c1c72d0f06 0xe7a41bc41f09f2)) (q (w 0x9c410d48398712 0xa06140817e9077 0x177241ec5ef0b1d 0x13cc2ad483f8b3e) (w 0x210e2d283e29083 0x5b2422c571073d 0x14242ef46538ca6 0x212620b8654908f))) (q (q (w 0x20ea425c7f50775 0x274007483b83fa 0x213e0eb829a909b 0x1ca428c4e70901) (w 0xf942dd485380ae 0x215e2cc85ba90ab 0x216618f832308fd 0x8dc372485b8706)) (q (w 0x217e12f885690bb 0x1bec430c25f0b75 0xbec40d86ac90c7 0xee2433c51910cb) (w 0x21ae37e88698852 0x21a2436c2b105d1 0x8942f5486f870e 0x21ce2d185e490e3))))) (q (q (q (q (w 0x185243ac0490d79 0x21de004864f0d6e 0xae243cc2b108fd 0xbec33a860f0cd2) (w 0x120c0ce850490f7 0x9bc0bf487d88fe 0x2206273854e90ff 0xf941d9488388fe)) (q (w 0x21fe134887e910b 0x75c24d84991105 0x1b8c25d886d0dc6 0x220e162836b0272) (w 0x114405580df01b9 0xbec1f4838f07ae 0x146435686130cee 0x1fb42ec827704f6))) (q (q (w 0x166421486e70de6 0x16e2309c3630157 0xfc4227488789ce 0x184c37d84290156) (w 0xb641a783530666 0x17ec37d86ed0556 0x163c24488830dee 0x16e2055c4990452)) (q (w 0xb0443e461384be 0x3fc155800f1107 0x222637a849b0932 0x872445c6b70cf1) (w 0x17d4444488d83fa 0x163c05586fd0bde 0xaac16c82fd0452 0xe2443440ab8932)))) (q (q (q (w 0x223e158839a9113 0x1bec1f786f510fa 0x222437e85f50dd6 0x224616286eb0712) (w 0xbf444885ef10d5 0xb14155838905b2 0x2ac375849b0932 0x224605983e290d7)) (q (w 0x1bb2449c4ff0901 0x9cc0bf486b90d6 0x464240489584d6 0x187630f861c912f) (w 0x16da30fc0810741 0x139c2db489990a2 0x86c04b800e9137 0x97c372885d03fa))) (q (q (w 0x8042c0485d84aa 0x21e643c839a913b 0x20ea44fc7eb001d 0x16642db48a1812e) (w 0x22961b5844e9147 0xb62453c1050905 0xf0c2c648a9869e 0x21ac24c84451157)) (q (w 0xac424140ab8156 0x22b61b5845290d7 0xa72457c1d70539 0x39422848b1838a) (w 0x22d615582d89167 0xc3245bc36b08a9 0x158c2ae834709fa 0x65c2ad48b98556)))))) (q (q (q (q (q (w 0x39414b41978ac6 0x21c245ec25f1177 0xaac2c782d9069e 0x5fa438c499093a) (w 0x97c14e48bf8b56 0x522461c0e51183 0x12c462c4bb03ae 0x4e4464c73f118f)) (q (w 0xdac17748cb8f4e 0x233e02588cd8976 0x13ac2dc48d1858a 0x235625d814891a7) (w 0x235e11484990b1d 0x236630b86150011 0x8442b581051131 0x12641f7825f041a))) (q (q (w 0x2266055808d0936 0x236e10785710739 0xb0a46ec0e50151 0x12042af802d063e) (w 0xd0c35a48df88fe 0x238e18c85b691c3 0x19d430786a309dd 0xa400748e585f6)) (q (w 0x8660fe821891cf 0xbba43bc87702d9 0x47c10c48e98096 0x23b611b888c91d7) (w 0x21aa46dc08d11b5 0x23446d83a1020a 0x236e2b5820c90d7 0x23be430825f011a)))) (q (q (q (w 0xfbc47748f18e6e 0x23d61b582e891e7 0xbb2327c64f02d9 0x19e417d48f78096) (w 0x9b4133817e91f3 0x23f62b485ba91f7 0x17d43ed48ff8736 0x17ec3ee49018bde)) (q (w 0x87a480c9010fc6 0x224232ac6550af2 0x86a481c5a90882 0x8402849058052) (w 0x24260ed829a920f 0x83a485c1990435 0x8dc10c490d811a 0x244628085cc921f))) (q (q (w 0x244e02580470d85 0xe7a48ac5010901 0x15ac2ee49178562 0x246e1f6839a9233) (w 0x1836307860d0011 0x86a307c23b113d 0x23ec44fc90f11ce 0x164a473c1fd046e)) (q (w 0x1ff4054491d8786 0xbec33c86170c2a 0x17ac46389008c2b 0xee443484210fc6) (w 0x1d3424e8127058a 0x1eac1c48139044a 0x1264222891d0156 0x23440a4617872e))))) (q (q (q (q (w 0x8dc44f467987de 0x139445f47fd83fa 0x17b41ef8394913f 0x664118889f0b02) (w 0x1ff41ce808111da 0x1ff61cb80ff03fa 0x1cda45fc3ef08a1 0x1ff43b0891f918e)) (q (w 0xaac2fa81390276 0xe2424d849d024e 0x4ec47347fd87de 0x1ff43eb876711cf) (w 0xb1443480ff0556 0x3e448647fd8712 0x11042f6492181ea 0x1ff633c87fc9247))) (q (q (w 0x1e9407f82ab11cd 0x235c3fe88990eae 0x239a30bc0ab0c2e 0x126443547fd81fe) (w 0x231c3a7486b8936 0x1852473c1391133 0x24340fc83b9084e 0x1d3c1cf82b1114e)) (q (w 0x1f5439987890272 0xfb42f7849b0932 0x3941c4886b07ce 0xe2443482c5011a) (w 0x17ec09388cb058a 0x1d8409c891e8c2b 0xb14434486b824e 0x229c44c8900914f)))) (q (q (q (w 0x3fc15582710c1e 0x185443585b1024e 0x2ac30b85ef0bf6 0x1e943fe460f8712) (w 0x17ec30a886b0c1e 0x183e05586170556 0x22aa30ac5a30bcd 0x126422283970c1e)) (q (w 0xe8c44a85ca8c1f 0x9e447043a38b02 0x17642ee81b10a32 0x169c0bf81810c2f) (w 0x1f7421483a30b2e 0xd1c2b187c90e4e 0xf0c16c83090666 0x126c22284890556))) (q (q (w 0x89430a82230b1a 0x12642c780ff0276 0x22405443a3893a 0x229e21488ac90d7) (w 0x226405588e181ca 0x185405581270746 0x127424c858f044a 0x7bc0c989148747)) (q (w 0xaac16c83471082 0x127424c813b0936 0x1e9a1d1c1390746 0x22d41a388c71082) (w 0x49c1d181390e7e 0xe8e24c80ab093a 0x232a420c8c90f4d 0x23262fd81270852))))))) (q (q (q (q (q (q (w 0x1602465c0e51159 0x5fc2d3820110de 0x185a437c13b01fe 0x21bc0c088690ad2) (w 0x210446587c90e4e 0xaac16c83090666 0x126c0938489058a 0x2ac1d188c90bf6)) (q (w 0x239c48048418272 0x16c405581271082 0x114a1d1c3a30bde 0x48c00748418852) (w 0x232621483be90df 0x23b2473c2c10905 0x3fc155884d10de 0xaac3ca87fc909b))) (q (q (w 0x23023fec84d0c1e 0xa242f6484d83ae 0x237a48fc42110df 0x97c44348df8556) (w 0x17d43ce8599124b 0x249c45888de924f 0x23443cb80e504be 0x2ac24d849d0932)) (q (w 0x1e6c46b87fd0eaa 0x1cf2458c60f0746 0x183e30788b10272 0x1e2458c1db0539) (w 0x15ac2dd48d180ba 0x53424048d7841a 0x237e0f48078829b 0x29a493c2c10769)))) (q (q (q (w 0x24ae07289298096 0xe8c09c874d0156 0x24be07280a2925b 0xb0400749318156) (w 0x15dc1f283b30556 0x20412f85970b76 0x24b430780ff1262 0x16041d2887c9263)) (q (w 0x17b4112822b0b26 0x3a115c4450c0e 0x3ac03c807b003a 0xa740ea86dd038a) (w 0x39412f80ff0e9e 0x83404083b2803b 0x714443855e9267 0x1664072825f053a))) (q (q (w 0x11141d18607003a 0x1274055834706a6 0x7649682ab0932 0x742fa89310455) (w 0xe8c24e849b0932 0xd3c17e83090c1e 0x1cfc214874e803b 0xe8e1c788688457)) (q (w 0x1cda307c42908a1 0x2ac072801d1252 0xa0c2f6401d8ffa 0x7609c801c8157) (w 0x126400e82290b1d 0x2cc062401d916a 0x94412785808ffb 0x94615588a8849f))))) (q (q (q (q (w 0x221e27582630b71 0x206e17d881b0d1d 0x92413a48a9886a 0x2ae2d580aa8493) (w 0x1152496c1d50539 0x48c10e493187de 0x24de11b858e926b 0x120c49cc1050421)) (q (w 0x13cc3f1825f122e 0x24ee3ce808d0ab6 0x12c49d88c50fb9 0xb643ce8389068e) (w 0x1d9c2c683c10f5a 0x1eec09c874f126e 0xaac09388710dfa 0x7424e849b0932))) (q (q (w 0x126e02588d485b3 0x180409388990fb9 0x4e416c801d0f76 0x120c1948480893b) (w 0x127624e86fc90e3 0x52244cc2b10769 0x231c3da48c58096 0x7409386ef0bea)) (q (w 0x235616c849d0bee 0x17dc46a81390e81 0xb6600e82d9093a 0xef424ec56d0919) (w 0x24ee1b782ee91ab 0x176249ec06900f5 0x18042c7493f8a12 0x11cc2514941898a)))) (q (q (q (w 0x32a4a2c4c11287 0x14b40bf494780ba 0x7f4482890e9293 0x252e260858e920b) (w 0x12124a6c43f0bd1 0x132c3b0494f8562 0x254e1a8853692a3 0x20ca4aac19b0195)) (q (w 0x12424abc5150a2e 0x11cc25049598ada 0x25762b3848c92b7 0x202a4afc5990bb1) (w 0x129a405c7530ebe 0xf941da4961858a 0x2596260859292c7 0x128a4b3c0690385))) (q (q (w 0x4ec1194969858a 0x25b620b85ca92d7 0x8824b7c0b104a5 0x3124b8c01f0042) (w 0x139c24249738162 0x25de27985c892eb 0x1e9a4bcc5c90fa5 0x14244af497b8596)) (q (w 0x187630e800892fb 0x25fe23984bf0945 0xef24c0c04905e1 0xb2c24949838596) (w 0xa061438280930b 0x179c4c3c1bd0465 0x15324c4c5a3050e 0x8724c5c36f0a12)))))) (q (q (q (q (q (w 0x14242a3490b9216 0x263e28385ec931b 0x26460eb81d50dad 0x1f24c9c24b0b01) (w 0x64c0f749958702 0x7f44c4887e932f 0x266e265858e9333 0x171a4cec473093d)) (q (w 0x16642ed499f88ee 0x17a4293889e9343 0x222c33549a38bd6 0x207c4d1488b85f6) (w 0x121240fc51f0156 0x269e2e389a58aea 0x227c0bf82830bd1 0x16be27285ae9353))) (q (q (w 0x14ca29cc4e10a71 0x138429a453389c2 0xe5615683948a6b 0x4f2161c2a90585) (w 0xaac16d413d81fe 0x14de270853685b7 0x492282c4df0a09 0x13844a9412581fa)) (q (w 0x13c626b84f092a7 0x4c2277c4d709dd 0x3dc099413181ee 0x7ee07c81fa8267) (w 0xb5a15cc2a10571 0x136428d42d78546 0x147626c851c8a37 0x11c228cc4d90a31)))) (q (q (q (w 0x3d4086447189b6 0x43e07a810e821b 0x22e2482c2371209 0x10bc19f48b982ea) (w 0x255e26c8956867f 0x262a42ec6e910b9 0x186c004498b895a 0x184630880088c37)) (q (w 0x5b2004c6190011 0x19340b646198c96 0x5b6328816c8c97 0x7ea326c65903f5) (w 0x19740fd46518cb6 0x196633a82fa83f7 0xbea32dc67705f5 0x19f417d465d8cf6))) (q (q (w 0xbee33f82fa8ceb 0x11c233bc69d08e1 0x1a7c238467b8d42 0x11c634d84708cfb) (w 0x196230cc6b90c31 0x1ae423846598d72 0x18de35d863688e3 0x184233fc6bb0d49)) (q (w 0x1aec32546118d76 0x196e35d865a8c97 0x190a31cc6b70c71 0x1adc33546438d6e) (w 0x193635b864c8cd7 0x18ea33bc6b70ced 0x1ac4004463b8d62 0x5b6358816c8013))))) (q (q (q (q (w 0x18c232ec6b10cb9 0x1a5c33646318d2e 0x19ce34b86728cdb 0x1a52345c6970d15) (w 0x1a5c30d46958d2e 0x19d634b86748c37 0x18fa332c6670cc9 0x199c324463f8cce)) (q (w 0x18ce33386328c93 0x3a182c305001d 0xaa400742ad855a 0x199e384800e8553) (w 0x3a34bc77b001d 0xaac007429f853e 0xabe157800e8557 0x3a17fc2ff001d))) (q (q (w 0x1cec007430b8616 0x1a763b5800e8d37 0x3a34fc787001d 0x1dfc00746a18f16) (w 0x1ac63b7800e8d4b 0x3a35bc777001d 0x1dcc00746b98dd2 0x1ba63a9800e8d77)) (q (w 0xc32007c6c9001d 0x3418646c98e1a 0xc3639286c8801b 0x1a5a333c0f30ccd) (w 0x1c2c14f46978e46 0xabe08182ae853f 0x19f233dc0fb0cf5 0x3ec238467d81f6)))) (q (q (q (w 0x19de07d867688e3 0x1a7234dc7010d35 0x1cc434f469d8e22 0x1a8639a86a08d3f) (w 0x1ac2352c7290d49 0x1c7435b46b18e2a 0x1ae637086b88d6f 0x1ba235dc7190d75)) (q (w 0x1b0400746c98e0a 0x1b06370885c801f 0xf942bd89750b79 0x21da374c3b50762) (w 0x42c384c1f903ee 0x1e0a386c211041a 0x128a392c7cf001a 0xdec2ad473b8272))) (q (q (w 0x6842e5475389ea 0x1dbe165875a8ed7 0x23623b9c51f0ab9 0xeec1df8391059a) (w 0x1d84284875a8eef 0x1dfe08b821c8ef7 0x4e4250478783fa 0x1e2e26684730a3e)) (q (w 0x22da42ec2b10765 0xdac17849ab81ca 0x2116422820c935b 0x21de095812d10ed) (w 0x20fa4d7c5a30bd1 0xd9c17d483f884a 0x20bc2a749b186c2 0x7fc4b7482f88aa)))))))) (q (q (q (q (q (q (q (w 0x141c21085e49367 0x26de2eb8452936b 0x26e626b84d90a8d 0x26ee07b80f50289) (w 0x26f633a86a909e1 0x26fe1f3842508a1 0x996132816d0cbd 0xeba004c0090c4d)) (q (w 0x197e20e86278136 0x1a824e0c32d0b95 0xe724e1c7d7001a 0x142424649c587ca) (w 0x135c26c8544938f 0x272e1a085449393 0x1f42442c0811109 0x273626b84dd0b72))) (q (q (w 0x16da4e7c081075d 0x16742dd49d189ba 0x6a40d585da93a7 0xa94150839a93ab) (w 0x27660fe821e93af 0x259a340c6590d01 0xa244d74967850a 0x90c326864e93b7)) (q (w 0x274626b89d093bb 0x277e07b80f5028d 0x274a4f0c1850b79 0x2404a49e384b2) (w 0xfc04580a88013 0x27961a0848c812b 0x17624f3c04b028d 0x17724f4c4dd09b2)))) (q (q (q (w 0x17624f5c2790b42 0x27b621584530672 0xbba4f7c279052d 0xb415449f186ba) (w 0x27d602580a893e7 0x27821b6c36d05e1 0x147c30549e18312 0x27ca4fbc5e90bda)) (q (w 0x19c03749f381fa 0x1be357851880cf 0x21ca4fcc5a10bb5 0xde403c49fb8a4a) (w 0x17c440e49fd80d6 0xc4418a87f293ff 0x280e2cd85ba9403 0x27ba502c51f0941))) (q (q (w 0x73432949ef84b2 0x9c44ec4a07838e 0x9ec14d4a098136 0x148c09d84a09417) (w 0x1e9400686b0941b 0x198e331827c941f 0xe6a508c5750bd9 0x169c2e64a138716)) (q (w 0x285e28385d8942b 0x1c9250cc05700f1 0x3ac03a4a1b906e 0x172250ec06b06f2) (w 0x6fc4d44a1f8b4e 0x522510c9af10e6 0x15d424f41298252 0xa2c4d14a238bca))))) (q (q (q (q (w 0x10ac2128674944b 0x10d61e58434944f 0x20ea514c5ef1051 0xf942284a2b8102) (w 0x28be1a885ec945b 0x36e06d80cf00e9 0xb5a1b4c36908a9 0x78c03c46718ce2)) (q (w 0x28ce130829c9463 0x28a251ac1bf0a69 0xf742d749c19382 0x28de02f80ca87bb) (w 0x28e627c84191025 0x28ee0f1806900f1 0x28f6293828b0bcd 0x86a4b5c28512d5))) (q (q (w 0x163251fc09b11f6 0xd2c29b4a418bea 0xdb6023836c9487 0x2792522c09b043d) (w 0x19b435449e58592 0xce419a848c948f 0xa8c15082e89493 0x7460e8829c9497)) (q (w 0x1282526c1350465 0x174416cc49f05b2 0x294612685ae949f 0x13cc2e645e38bc6) (w 0x29562fb859094a7 0xee252bc5ff0b8d 0x103c1da4a598842 0x2976273848694b7)))) (q (q (q (w 0x297e28582c90919 0x1f2530c4b10e85 0x25643f24a6380ba 0x299625b874892b3) (w 0x173423ec47d0765 0x299e10d85790afe 0x7624f801d0941 0x266a534c4730901)) (q (w 0xe243f24a6b8bea 0x1304239847e94db 0x1ca538c4e714df 0x261a539c0690366) (w 0x27449a4987837e 0x29de2fd899a94eb 0x29e626084730039 0x23e253dc08d0739))) (q (q (w 0xcfc1a24a7d8eee 0xd1628782c7067f 0xbba53fc2b10759 0x261c44f4a818596) (w 0x2a0e14085eb0bd2 0x4f2542c0971269 0x103c2e74a878366 0x2a2e023893a9513)) (q (w 0x30a475c26d11d5 0x1142068c0d101ae 0x22da06bc3e90846 0x278414e4a8d87e2) (w 0xf441ce49e184c2 0x2341cf43d18796 0x1602547c2a1054a 0x16642b94a9188e6)))))) (q (q (q (q (q (w 0x2a561f789d69527 0x23d254bc50714f1 0x23d615082a3096e 0x17fc54cc38108d1) (w 0x2a7628f85e49537 0x2a7e15282a310d1 0xa94550c2a30779 0x149421d85ea9547)) (q (w 0x2a9e25e82ec954b 0x492554c2a10546 0x12c5544aab833a 0x2ab621f85ea9553) (w 0x2abe29284430bd5 0x2122558c6390219 0xa2c4a64ab38b46 0x165255ac5fd0b46))) (q (q (w 0x37c0654595899e 0x25b62fe896c956f 0x123255cc5ef135d 0x13142c64abb8a0e) (w 0x2afe260858c957b 0x57a560c41508cd 0xb0a561c03703d6 0x13cc2404ac5906e)) (q (w 0x2b260768466958f 0x2b2e15282a30771 0x1632566c2150901 0x20464088a5b08ee) (w 0x28d62f28a350bd1 0x1f9a52dc0810419 0x14244d04acf89ce 0x2b4e21f846895a3)))) (q (q (q (w 0x2b5627983e50b8d 0x141250fc4f3143d 0x11cc2414ad78346 0xa8415182ec95b3) (w 0xd241a585ea95b7 0xa9c1528a9295bb 0xeb42bb85c695bf 0x234a570c31f0646)) (q (w 0x3b423248d384c2 0xdbc2a64ae3882a 0x6842824ae583b6 0x2ba6264859295cf) (w 0x141c575c1d70a99 0x2bbe54f877095db 0x1f2578c25f0415 0x20c2579c37f00be))) (q (q (w 0xd2c2ae4af584e2 0x10842294af78aca 0x14a6294855c95f3 0x5fa57dc3ef0735) (w 0x11fa488c87f1222 0x15ec555c4831556 0x2bfe09c816095fb 0xa72580c8810b99)) (q (w 0xa8c4e34b0381ce 0x17fc41849c7854e 0x13cc2f885c6960b 0x6bc28d4b078b46) (w 0x2c2e2fd858e9613 0x204a586c40f0759 0x2c462078b0f8be6 0x27ea585c4c51615))))) (q (q (q (q (w 0x66c09249fb8876 0x2c56258848c9627 0x223258bcaa30ed9 0x87a58cc2350232) (w 0x2aa43734b1b84e2 0x1e54006869c9553 0xa0e14189b2963b 0x78c0bf889f11f6)) (q (w 0x17c06149b383d2 0x7842ae4b1f882a 0x2c862e788950a46 0xbea591c3890779) (w 0x1292592c31b0796 0xf042c64b278a3e 0x2cae01681249653 0x1204596c47f0332))) (q (q (w 0x13cc41885c70aea 0x6bc0984b2f8bf6 0x1cea598c48d0922 0xc5c1744b3388e6) (w 0x2cd627483650b6e 0x8dc59bc09b0439 0x12b452f4b3983fa 0x5fc44a8a1494bf)) (q (w 0x21c047861c942b 0x2cf61f788fe9677 0x2cfe37a800d0d71 0x2446142827f1221) (w 0x2d062bb85f31299 0x2d0e25884b70f81 0x5fa5a2c2810c29 0x172c2e381a1048e)))) (q (q (q (w 0x1f2c3948894968f 0x1f2c00686a49693 0xa400f815a9697 0x1c26384820c82b7) (w 0x12125a6c2630b75 0x130c5994b4f8a06 0x2d460c785bc9667 0xd5e0e083570a69)) (q (w 0x2d461318b510415 0x1c6c5a9c2cb0921 0x3e45784b558982 0x10a43f74b5781ea) (w 0x2d5e5ab870296b3 0x199a5adcb190dfd 0x6540ad4b5d812e 0x2c6446386fe96bf))) (q (q (w 0x231e300872701ee 0x24dc2548b550e25 0x231e07d80f7118e 0x1c5a4efc04b13bd) (w 0x2d6c5ae88c71256 0xac424348c796ba 0x3ec07b8b5296ab 0x231e46386de96a7)) (q (w 0x3ec07b8509091d 0x2d6e1f2885681ef 0x1b7a3bfc09d0efd 0x26ea5b0c6ff13be) (w 0x2d7458c49bb83ae 0x2d8e21083ba96bb 0x4ec4ad4b658bda 0x2d7425e86fe92b7))))))) (q (q (q (q (q (q (w 0x1c6a463c8c70e56 0x20941dd4b6796a6 0x231c5ae8b60904b 0x26ee25c89ba918f) (w 0xb0a5aec57f0439 0x133c2c74b618246 0x2dae08f891496d3 0x17325b6c51f0c29)) (q (w 0xa741f284e704aa 0x39c5b7c4550a9e 0xba25b8c1db06e2 0x10842f54b738632) (w 0x133c2c94b758a0e 0x2de62fa858e96ef 0x2d9a5bdc3290585 0x163a5b3c4a90982))) (q (q (w 0x10a42ec4b7d8bee 0xfbc40a4b7f8b32 0x2e0e27785b89703 0x12841a8c3511169) (w 0x2d4e2588b52970b 0x1cea5abc8c716ad 0x2d4c38d4b87970a 0x2e2616283bc96a7)) (q (w 0x2cca5c5c51f149d 0x8e42c94b8d858a 0x231c4908702971f 0x223e1f2888e9243) (w 0x294a5c8c5ff1009 0x25da529c39b07ca 0x3e41074b938be2 0x2e56463870301ea)))) (q (q (q (w 0x2da2490c9210dbd 0xf0c5c74b698472 0x2e660408210972f 0x1c3c5cdc5fd1651) (w 0x2e765ab872f1242 0x9545cfc41d0b95 0x2e8e16588ce9743 0x13cc5d2c3a914dd)) (q (w 0x12d4393871b165e 0x1bfc46389df0976 0x163c2c686df0472 0x2d5c39789210e1e) (w 0x277e2bb83b28b1b 0x10a42fd88ad0e4d 0x1cbc2c685ef0e66 0x2e7438b80e516ae))) (q (q (w 0x2e7a2c6cb670dbe 0x77c49e4b678b46 0x2e7e20e8830973b 0x15ca5d3c34908d9) (w 0x3ec07c838f0b3e 0x2eae18983fc9753 0x199a459c4291165 0x2eb61c383b3004e)) (q (w 0x1cbc490870f083a 0x12ac07b4baf96ae 0x26ec37f8b330e36 0xb145d085ff0e4e) (w 0x2ebc2b983b90b2e 0x107407680cb01f6 0x2d5c39789210e1e 0x3d410582550102))))) (q (q (q (q (w 0x231c3818b9501f2 0x199a07bc58d0e56 0x76c333c6bf00ae 0x2e8414d85ff0e4e) (w 0x3b406585970baa 0x9545ca8081083a 0x3d446387030416 0x2eb42b945d581f2)) (q (w 0x3b406580fb0baa 0x1cbc490870f083a 0x82c12a808116ae 0x1c0c5ca80f901ea) (w 0x199a07dc0f7118e 0x3b406580fb01c2 0x82c12a88b30e2e 0x3e45ca8081083a))) (q (q (w 0x1c3c5ab872f01ea 0x1b7c46387031242 0xcd42b488688bab 0x1a1432c866793da) (w 0x3942298bab0626 0x1c7c38384291752 0x175436f892116ae 0x1c6c4ad817e9753)) (q (w 0x12ac283805d0162 0x152c06580c50952 0xa4c18d83130a9e 0x82c32c872704aa) (w 0xfe435f86851536 0x10b406f80e10102 0x3ec5ca8421085e 0xf945d4871701ee)))) (q (q (q (w 0x1c8407980f90baa 0x1cbc38f870701ea 0x231c381892116ae 0x3de2c6872b0dbe) (w 0x5fc07dc20112dd 0x4e426184a10a5a 0x1c84079828108e6 0x152e1ad845281e7)) (q (w 0x1bfc28080f316a5 0x172c2f887271376 0x82c12a87e7083a 0x3e407b87330b46) (w 0x1cbc490870f01ea 0x1c0c2c6872b16ae 0x13145c540f3918e 0x3ce079871281eb))) (q (q (w 0x15742b2834b0a71 0x3e620f85c681ef 0x107c2c6c02d0585 0x15d42e7848108fe) (w 0x165c2f445d592ee 0x1b7e21088ac8d7f 0x19da33ec2a70cf9 0xa9c33d4677854e)) (q (w 0x11c615384708cf7 0x1b9a37fc32f15ad 0x17c45b64703951e 0x1c3e11a87868e0f) (w 0x2c7a389c32115c1 0x135c592471781e2 0x1c7e2d189c08e37 0xd12390c4d71379)))))) (q (q (q (q (q (w 0x131c5904345885e 0x7c40b781f28e4f 0x7ce2f7871e83e3 0x280238fc4cb165d) (w 0x10a43f2472b87e6 0xd161af83448e5f 0x1cce1f383ed05f5 0x11f23c3c41715e9)) (q (w 0x172c2e786550aee 0x11f604d8271083a 0x21d2463c4bd14c1 0xe40a348758096) (w 0x17cc4394921825a 0x26ee2fc8a9892df 0x171a4dec2390b1d 0x13cc2ea49c1938a))) (q (q (w 0xca42e745d58bf6 0x164611b8590938b 0x1632500c04b0149 0x2a3e2408a61864e) (w 0x2a6616583910779 0x119a54dc4d11379 0x133c0ae4ad7878a 0x2c7e165848c95c3)) (q (w 0xee4174838710b9 0x2c962d185809643 0x10ca018c0310261 0x1f54597c65b0d1e) (w 0x238c1cd4b538f12 0x18940484b5787e6 0x43a5b6c0f30c1a 0x14b42f64b8b8306)))) (q (q (q (w 0x129c2708948972b 0x2e9e5d384669293 0x1732439c5ef10e5 0x10542344ba9882e) (w 0x6bc2a64bad86f6 0x6243904baf834e 0x200a5d8c5450a9a 0x9842dd480383fa)) (q (w 0x74607081d09767 0x2ed62cf842d0bb1 0x3cc216842f1065 0x1fde0fb87f6976f) (w 0x2ee61be83770019 0xeca5ddc5f313b5 0xc4c2284bbd8af6 0x3cc30b4bbf88a6))) (q (q (w 0x255e07989568c2f 0x21da386c0f30e19 0x3cc306487781e6 0x184607986108c1b) (w 0x236230ec0f30c39 0x3cc30d48d981e6 0x194e07986528c37 0x193a1a1c0f30685)) (q (w 0x3cc30c464f81e6 0x192e079864a8c33 0x1dda0b6c0f302d9 0x3cc419477781e6) (w 0x277607989dc9067 0x992503c0f3140d 0x3cc004426581e6 0x29f60798a7c8013))))) (q (q (q (q (w 0x2cea384c0f30e11 0xd6c2b240f381e6 0xd744194b3b838a 0x2f0e2678b8e9783) (w 0x1a225e2c5fb1535 0x2eae5d58bc78cba 0x1aba5e4c2cf0921 0xcf4166851911b2)) (q (w 0x12825e5c7e510d2 0x2f3623981390986 0x2f3e086861b0c79 0x190e32786430261) (w 0x1aea5e8c36b0a99 0xbea5e9c7b3001a 0x102c59f4bd58c3a 0xb1c1744bd7883e))) (q (q (w 0x13342ae4bd986ba 0x271619389c497b7 0x58e0b1802102b9 0x32a5eec5790b8d) (w 0xfda0d1c1a30342 0x2f3a5efc6590d0a 0x2f3e105820d002e 0x15125f0c121090d)) (q (w 0x2f8e28785d9066e 0x10bc5f2c2c70771 0x5b60b6866297cf 0x23e2331c2350431) (w 0x14625f4c4270846 0xa042f64beb8356 0x1dfe11a877e97db 0x25825f7c09d0765)))) (q (q (q (w 0x4e42534bf1824e 0x137c27285c897e7 0x11fc2c6848097eb 0x163627184df0606) (w 0x126a5fbc127094d 0x138c27088e917e2 0x2fe625f84a097e3 0x129a5fdc67711f1)) (q (w 0x4144a74bfd916a 0x137c0a582f1129f 0x2340524bff89c6 0x1224269858c9803) (w 0x301627588329807 0x8ca603c56f163d 0xb2c1744c09827a 0x11fc15887a51817))) (q (q (w 0x303627184df099e 0x52c176810516a9 0x12fc3df4b558096 0x30460258bfe981f) (w 0x129c609c2c5077d 0x52c4a782ec982b 0x12a427184df0096 0x1f9c3e9494f8e8e)) (q (w 0x306601582c2982f 0x137c1818221090a 0x2cac23f4c1b89c6 0x137c0ba8b2b8902) (w 0xe042ad4c1d89c6 0x296a60fc7b30c02 0xe1c2c04a5b8ae2 0x308e27184e51843))))))))) (q (q (q (q (q (q (q (q (w 0x309627084e3093d 0x309e27084e5123d 0xc2661283091169 0xc22612c41108d1) (w 0x5ec0ba81ef097e 0x138c26f88968613 0x30a604b82aa912f 0xc2618484e11799)) (q (w 0x2fce27184e117e5 0x2352615c567163d 0x14242558c2d8596 0x305a617c3090f7e) (w 0x137c272825504be 0x82c0fa8232982f 0x9dc240810502a6 0x71427184df052a))) (q (q (w 0x54c60b858c82a7 0x305e1c783b882a7 0x54c618c8970ebd 0x30ce07287e882a7) (w 0x20ca61ac25f0529 0x39414d4c378362 0x210642087a49873 0x1e9461dc4290ff1)) (q (w 0x138460f83090f7e 0x54c0f781ed09be 0x2d5260fc17b02ea 0x1efc16581c509be) (w 0x1efc25986f50612 0x8425aac7a50612 0x2d543e74c3d84be 0x2d560a98747183e)))) (q (q (q (w 0x52a60fc2611065 0x24ac3a34c3f8216 0x156a620c6f502a6 0x137c27083810bf2) (w 0x256616589589887 0x1f5c6218c410f65 0x54c0f681ef16aa 0x179a0a9c17b02ea)) (q (w 0x2d5614484e109ca 0x1bd2620c1c50535 0x1b7c2f64c4381ca 0x9dc3e584e109ca) (w 0x2d542ac8c431882 0x18e432746df82a6 0x166c1f585b696ab 0x310e21f85ec9883))) (q (q (w 0x311612a829504ee 0x138427282c11836 0x138c26f8485038a 0x139462282209837) (w 0xb0c04d81c509c2 0x137c18184851836 0x1394621430389c6 0xa5460dc27709c2)) (q (w 0x55c181875f04be 0x17cc0f787d302aa 0x7140bd81750ab2 0x55636f87b302a6) (w 0x1394181c2891299 0x138413b8aac988b 0x1ecc0aa8c44988f 0x132c0f741558dbe))))) (q (q (q (q (w 0x133c0a9817b02ea 0x13343a346df82a6 0x312e025814a9893 0x139412a825f12f1) (w 0x308c4c1497989be 0x308e3d283090f7e 0x1fe2617cc2f0f95 0xbb40a084930bae)) (q (w 0x41424282b10596 0x1d7c4bc820b052a 0x1d1c0f7855903fa 0x138c26f817b02ea) (w 0x1efc0a984a9038a 0x1e940aa87d70612 0x54c2668c2303ea 0x1f5c36f87cf185e))) (q (q (w 0x5320a0c7a502aa 0x50427184df02a2 0x12442b68982829b 0x54e09382cb02a3) (w 0x82a0aac3430d69 0x143441946df820a 0x308e104829c92f3 0x5040bd814d0279)) (q (w 0x8e460e41418612 0x16e20bdc937029b 0x5ec2c743098b32 0x17ec45387ca82f7) (w 0x1bd407285ef0fae 0x1e940bd85fd0f66 0x53611b814c985f 0xdac626c2cb11d1)))) (q (q (q (w 0x1d1c25786f50f4a 0x138452787bf112e 0x1ecc2fa87cb09c6 0x307244bc17b0bee) (w 0x225c1b584ad181a 0x138c2708a4f0f7e 0x17d43e585f70f66 0x10a42a5489782f6)) (q (w 0x181c3d280e50abe 0x137c27083c10f66 0x1bd4617817b0282 0x164c44b858d0fae) (w 0x15b458f414d829a 0x132c3e5417b8fca 0x10a4227454b829a 0x211244bc36b0b1b))) (q (q (w 0x133c3a34c0d811a 0x4140a54c2f829a 0x5342548c10989f 0x152c1b58c2f03ae) (w 0xa6612a8298985f 0x3112617cc2f0de9 0x12a46164c458bee 0x1f5c2a587bf0a12)) (q (w 0x130461787b3188a 0xa720a6c7a5029a 0x75c14a454b81ca 0x311600c8008985f) (w 0x113a628c0290249 0x98c43b4c5387d2 0x82c008808304b6 0x4140928147041e)))))) (q (q (q (q (q (w 0x1d1c3bc84d502ea 0x20c5ea4c558ebe 0x31660fb820a98af 0x10ac62dc5150bb1) (w 0xa5c13b85ec98bb 0x30c427084e504be 0x16c430284530842 0x1bd40a680e5088a)) (q (w 0x30c649487468c0b 0x13842af835b0c0a 0x3943e5814109be 0x13343e546058dea) (w 0x187433782b898bf 0x181462f8c3098c3 0x29a302c6f501ca 0x318e0238c5f81c2))) (q (q (w 0x13842af83810daa 0x284a632c14109be 0x13346324a1387d6 0x1b52632c7cb0f66) (w 0x317e025838118be 0x1bd2633c6190d45 0x73443b4c319862 0x51c0a5801103ee)) (q (w 0x1214082812518aa 0xb2c54c82ed0562 0x13540ba82030f4a 0x12f43bc84e309be) (w 0x1d1c025814d0f9e 0x414245814682eb 0xac414884851342 0x137c47482f117fe)))) (q (q (q (w 0x5343e784bd09c6 0x284c32d4bff8096 0xb7416483730d06 0x239262ac77909aa) (w 0x215c2dc851507d6 0xa440e682931342 0xac424281050296 0x13543958c5505da)) (q (w 0x16643bc84e309be 0x31560a687cf097a 0x10b4634cbdf10ad 0x52c5f383b90526) (w 0x12141d98105070e 0xb2c17682b10622 0x1e5404d84110f4a 0x5d43af8bff18aa))) (q (q (w 0x138c26a8c3101c2 0x5343e784bd0ef2 0x1ecc3eb87470096 0xdca0bac4df0dea) (w 0x5d460746818d02 0x31943a38c5f0abe 0x138430287b30bf2 0x1bd43e5814109be)) (q (w 0x1ecc1c086d482eb 0x24a4302c0e501c2 0x50426f84e10ac2 0x13840ba855d1892) (w 0x1bd43e5814109be 0xbc418b845482eb 0x24ac3d94bff86c6 0x1f4c37a87cb0bfe))))) (q (q (q (q (w 0x992607c74702ea 0x8fc0c5827b0412 0xa7414d80a90296 0x2fd2132c1d509aa) (w 0x9943eb8c470532 0xe0436a887503aa 0x12a43a381750fa6 0x303c2b086050aba)) (q (w 0x1f2c0a084df09c2 0x2b5422a42658dea 0xd6c30282650f66 0x13842728c0f0ac2) (w 0x1bd43e5814109be 0x1e92132c1750fa6 0xd6c42042998852 0x137c27084cd0abe))) (q (q (w 0x184432b46058282 0x1b560ee80410076 0x1f5c3d980e50c09 0x1f4c3e585f10bfe) (w 0x1f2c0ba826517b6 0x1bd40a084df09c2 0x5d613c89f88283 0x3074132c2711751)) (q (w 0x992302c4df09ca 0x134a132c4df09ca 0x49c302894f12c2 0x14ec27184e10936) (w 0x75c0a686f50f66 0x2fc2302c1410e8e 0x176414785b90a7a 0x1bd40eb85990fda)))) (q (q (q (w 0x5040a687cf0972 0x1bd40eb8bf08f97 0x5343e781410972 0x253e29e89a09083) (w 0xf9442b85b7051e 0x1084420835b08d2 0x50406f85990f96 0xd6c6128c028f97)) (q (w 0x142449f88210842 0x37c3e587bf1083 0x75c0a687cf0a76 0x1f2e2cc81410e8e) (w 0x27744b0c07f0145 0x30842b949dd89aa 0x210427184e50cf6 0xd0c07681fd13ba))) (q (q (w 0x27bc12f827b0ebe 0x234c3e5829d0536 0x18143e986030b32 0x174429d84d503ae) (w 0x5043a386f50f66 0x20ca271c14d0f9e 0x12c178460587a2 0x2106132875e8f97)) (q (w 0x1efa4eec1ad0291 0x1bd42a6850917e2 0x5343e781410972 0x138c0eb814106d6) (w 0x310a271c1410e8e 0x2b5627084e50512 0x138e2718ba98fae 0x1eca5edcc1b0fad))))))) (q (q (q (q (q (q (w 0xf2c2db44e389c6 0xdac6084bf18b36 0x5043a384b909c6 0x138e0a687cf0dea) (w 0x114422983e91361 0x300e1e383ae97eb 0x303e2ce825b0b71 0x5043a381d709c5)) (q (w 0x1efc1628bf289c7 0x2f343df47478772 0x306e2f98c469823 0x177c3fa85090e8d) (w 0x1d1e5d484e30282 0x209260ec5110c9d 0x13846088c218a12 0x1f5c618c4e30282))) (q (q (w 0x1e943e987471836 0x30c45ed47478f66 0x1fb45d44bdb8f66 0x1e943a387b317b6) (w 0x2ea60e982948e8f 0x2f6e2a681890a89 0x1bd260dc2b11071 0x1d1e3a381411196)) (q (w 0xfea465c08d1081 0x10bc344c65d0d12 0x1d1c3bc84d51863 0x13942f985e49887) (w 0xc5c6214c4789c2 0x1bd44658839102a 0x1ecc62387d7085a 0x232e3a384210fa6)))) (q (q (q (w 0xa445ef83130a99 0x310e0a0877909aa 0x2edc189831b0a89 0x9e4621829d03a6) (w 0x1de426a85d704f6 0x1d1c216842f0282 0x312616688d89887 0x15c40fc8089077a)) (q (w 0x20cc0c7820b0422 0x99418a875f11f2 0x1354148854d0a8e 0x95437a81410ef2) (w 0x139420784df0b9a 0x317e01d80a698ab 0x3196044808311b2 0x193c42087790146))) (q (q (w 0x9e462a829d03a6 0x50426a85d704f6 0x1f5c216842f0dea 0x9543a38421188e) (w 0x139420784df0b9a 0x7dc05782449083 0x20cc3168c558b42 0x18b63bc84d50cba)) (q (w 0x19761b282cd05dd 0x23643158c550c9d 0x284041862d0cba 0x5043bc84d50112) (w 0x9543a3842d085e 0x139420784df0b9a 0x18b637a82650ebe 0x8342b588011821))))) (q (q (q (q (w 0x72c132875f0c5a 0x210414b829503a6 0x1e5420785cd04aa 0x139462387d71196) (w 0x138c0a084df09c2 0x1ecc3e987470842 0x137e18b868884cb 0x1f5a132c2650f49)) (q (w 0x1d1c3d28429184e 0x19761f684548c5b 0x209a132c62d04c9 0x12dc132462d878e) (w 0x9960a0814d0f9e 0xb1416a8bf30f7d 0x2140458b230c3a 0x1efe27186f50ef2))) (q (q (w 0x1efc40a83e515ad 0x10bc2168b5705f6 0x2b543eb86030b32 0x108429d877909aa) (w 0x50413285b10e8e 0x1e941c48397029a 0x20458c47bf81be 0x1efc3d947d389c6)) (q (w 0x28c3e9875e9083 0x138a3e9c6f51082 0xc4c2a744e39632 0x1e5404d84e29083) (w 0x2f7a271c7d30ebe 0x10b442b85b909d2 0x2b543eb8599085e 0x1d1c3bc84d50f7e)))) (q (q (q (w 0x97c0a087a50f66 0x151226ac4e304ca 0x1d7e27485b70626 0x1de61328c4310ad) (w 0x2343bc85ed0fad 0x97c14b80a304ee 0x1d1c21084e109ca 0x138c13286f50f4a)) (q (w 0xa643a344d589aa 0x182c2f5429989aa 0x1f5c30585e489c7 0x14ec27084e50532) (w 0x11142d887470842 0x5340a0826509aa 0x9ec13c865284cb 0x99226aca270533))) (q (q (w 0x5343e78141096e 0x5361c48b568283 0xa540a581070531 0x249a132c1d50092) (w 0x159c24744e18132 0xda61f8836889cb 0x1bd60d681b1091d 0x23623a3c3ef0b75)) (q (w 0xe40524779811e 0xd0419b854c8f2b 0x1ece21f8bba8f4b 0xef23dfc33b0779) (w 0x21223e7c61d05aa 0xf3c2b947d38bfe 0x1f5e19e895e879f 0x26ea465c42f0772)))))) (q (q (q (q (q (w 0x17e42f54927887e 0x2b5628f843f0512 0x27e25abc2890e0d 0x193c14c842f17d6) (w 0x193c1f589e29777 0xfac5014bf391f2 0x5ac5f9874c9823 0x90c0fd416b82d2)) (q (w 0x52c0d381328487 0xcec32c4bf3828e 0xf441fd8b230d0a 0xe241ce839f062e) (w 0xe7422480a2984f 0xd40a34c438712 0x315628e8544988f 0x7ea1fdc68507f5))) (q (q (w 0x1762342c10f02d2 0x1e1a635c5cd0b2e 0x16745c147878bfe 0x196441986a31707) (w 0x16742dc4c6d87d6 0x5240b3813298df 0x4ce5f98b8b021e 0xfee32c8c6d07f5)) (q (w 0x2e0a638c5450f91 0xc4422a4b8384b2 0x176a639c7330736 0x4ca63ac5a10916) (w 0x184430d86410c7a 0x12c16582cd18ef 0x22c0428aa3077a 0x80c5008c798712)))) (q (q (q (w 0x51c5c5814898f7 0xef417080a49717 0x5aa63ec389073e 0x15cc3a781fb0f66) (w 0x19f417d83d3085a 0xb3430d861d11b2 0x1d1439c83890596 0x1fbc15982030676)) (q (w 0x5ae3a08389077a 0x5aa63fc1db0a9d 0x31ec63e80850116 0xbec166861c82d7) (w 0xef419d87450e72 0x48c34d4c818796 0xfcc3a6827113b2 0x2040b5839b1902))) (q (q (w 0x1fbc63e80850116 0xbea0b5cc7b0712 0x29c019861d18e6 0x1ce40b580e50846) (w 0x31f4042808b0e8a 0x1fbc1c483bd0676 0x1374309416b98f6 0x1ecc3b34c7389ae)) (q (w 0x15ca63dc7650eb2 0x23463c4c8183f2 0x320e0768ad698f3 0x53417d4c85872e) (w 0x321e216842f0b32 0x115263ccc7918f9 0x23463e4c8981ca 0x5ac63c87371917))))) (q (q (q (q (w 0x1bec2f98ab282d7 0x2ace37286ef0dfa 0x3236296828b0c29 0x2cfa647c6490265) (w 0x18d46474c91886e 0x51233dc4710cf6 0x324e0d68c8f821e 0xfac419825907f5)) (q (w 0x325612c8c6e87f7 0x190433f8b830c95 0x75c1fd82d117e6 0x52c0a381a7039a) (w 0xfee18b80150036 0x19fe15b82c717a9 0x52a5c1c1d71371 0x249a64bc013002e))) (q (q (w 0x136c2b9492781e2 0x9741084c9989ba 0x6240a54c9b820e 0x31de00c8c76993b) (w 0x327e17082cb17e5 0x32862d0823f0bb9 0x7240a481af0a91 0x12fc28f899c8a93)) (q (w 0xb1c1658bfa9947 0x273412f87d097f7 0x73c0e4864e994b 0xfcc1f588f8994f) (w 0x316612d8c589953 0x31de16582e118ed 0x2882655c3190b79 0x20142e387290a02)))) (q (q (q (w 0x276a510c1410b46 0x17c437b4cad8be2 0x24e44d34caf9442 0x2c142ff893984aa) (w 0x24e441849a789e6 0xb3433f493989e6 0x1084656467f8566 0x5ac3f786fb0dee)) (q (w 0x311a658c16b0dfa 0x1f42623c3bd0066 0x1a243d887c9134e 0xe7c1f282b1062e) (w 0x9941b94cb3873a 0xf462382ef0412 0x196c07986830cfe 0x21c1c482fb0cea))) (q (q (w 0xa5c0ea80e884cb 0x41c1048299052a 0x9961598264996b 0x17fc6414cb78dce) (w 0x32dc1cd83e50dde 0x10841cb85830de6 0x10a4216842f1966 0x5ac3738cb10fde)) (q (w 0x32de0b586f70712 0x2eea132c7d104c9 0x49c0a281c7039a 0x11cc25f84a3196a) (w 0x186c3e2862f0d6a 0xb2c306861d11b2 0xbc4174803d058a 0x1f6c3e884290dce)))))))) (q (q (q (q (q (q (q (w 0x9941cd86890626 0x23c0438cb70fa2 0x5ac37383891966 0x1fbc217842d0852) (w 0x111c34442659962 0x326c18b87210a9e 0x2e0c1ce839f07a2 0x153a317c1d70f4a)) (q (w 0xc6c4204bbb8632 0x1ecc37e48418d12 0x32c44ed87ba9963 0x2c4e0128b129967) (w 0x32cc37785f30df9 0xf2c4204cb38842 0x32cc37d48418f4a 0x26c45dd82fa9967))) (q (q (w 0x153c18c87209777 0x41c104829d0896 0x2e0c5dd80f3188e 0xe2431781d70f4a) (w 0x8246234bbb8846 0x1ccc22480f3053a 0x1e945c18bbb0736 0x2eee1c4862f03ae)) (q (w 0xc64390825d0529 0x1e94575854f0bae 0x32d46234cb783ae 0xbec33a863301e6) (w 0xe6c2168cb70622 0x18bc5dd88411966 0xe240eb8b830f4a 0x9943f7816b0dce)))) (q (q (q (w 0x40407f823284cb 0x2eee01e82ee8c5f 0x32ce17d87a509dd 0x183430e81c70d46) (w 0x8440858c9b0e1a 0x4a265ac20d03f2 0x19d4419803d140e 0x7dc2dc8cb50f7e)) (q (w 0x326c10689cd0ad6 0xf441f985b104be 0x4a61c486e7073a 0x18443208c9f0779) (w 0x23c1c48207188e 0x32a264fc6e7010e 0xe2462388d90f7e 0x32d63738087011e))) (q (q (w 0x81464f839b139a 0x4a41c485b1040e 0x16f418c8cb2840b 0x278c5038c1116a2) (w 0x1aac1c48c9904be 0x11cc28f8bf8993f 0x3cc30d8c9e97f3 0x814043808f0dce)) (q (w 0x2cba64fc1290732 0x32de3738cb38f7e 0x304465583891932 0x327c623820910ae) (w 0x4a41c482050732 0x32ae0b587ef04ca 0xf435488cd09dd 0x16f418c8675059a))))) (q (q (q (q (w 0x82465584270846 0xe6464f8c47020e 0x81464c81290dce 0xe240b587ef04ca) (w 0x3cc3df82fa993f 0xbb2655c6e70712 0x31b265cc2cd007a 0x31b61f981c703ae)) (q (w 0x31b414a82990865 0xfbc33a865b0d1e 0x1b9c3df83f30796 0x41c10483891932) (w 0x326464f839b196a 0x1fbc0b58129040a 0x4ca094c38904ca 0x4ce1de898305c2))) (q (q (w 0x1a3c2198c750779 0x19d43238bf30cb6 0xa5a102c1470dce 0x90c12082050892) (w 0xc00d801503f6 0x19d431e86470266 0xe7c18b83d10dce 0xe243df8389073a)) (q (w 0x7ee31e86848007 0x19d419d83371775 0x140008c4703f6 0xe7c1e883170006) (w 0x5ac3738389073a 0x1bca001c1290fde 0x2cba001c00302d6 0x7ee37387bf062e)))) (q (q (q (w 0x8163ac85ff0ec1 0x5ac3738c3103f5 0x1fbc1e880031932 0xe241ce839f062e) (w 0x7ee16683bc8007 0x32bc2d181d716dd 0xf9422384490dfa 0x10841c4839d0487)) (q (w 0x5ac00184290df6 0x191c09940038fde 0x31dc1de42658c7a 0x992323c6e70712) (w 0x6415981fb0cea 0xe6a132c6e70712 0x1a160eb82651082 0x9925b7c57508fd))) (q (q (w 0x10b42178bbb8de6 0xa740ea86bc9863 0x2c1406f80ef04aa 0xe5c2c186f715ae) (w 0x1bbc1c4839b07ca 0x17fc37b4c6d8842 0x2acc6188c6d0dde 0x30c45c186849863)) (q (w 0x10bc21686e70712 0x1fbc0b586fb1566 0x2eea342c0030252 0xe6a559c423084e) (w 0x10841c48ab30486 0xc34286fb0852 0xe09487ef02d6 0x11fa121c52d12dd)))))) (q (q (q (q (q (w 0x14040924685897e 0x2eee0eb854e9567 0x5fa342c4730d09 0x504441417f8282) (w 0x22560a088949107 0x21f247dc14111f5 0x50440f487d8282 0xa060a08280903f)) (q (w 0x26a243fc14110fd 0x5044cc49a98282 0x360a0800c9333 0x2a0a51fc141147d) (w 0x5044884a838282 0x2d1e0a08b469223 0x1c9a5a2c1411689 0x5044d947278282))) (q (q (w 0x28560a08a149367 0x2fb25dcc1411771 0x6ac28e41418282 0xa5f6c5450a9e) (w 0x1f42618c13f0b62 0x63c0874c6d93a2 0x15cc120865098eb 0x31d431a863b08e2)) (q (w 0x9941e98bf11822 0xe640018c7913a2 0x1efc62380050032 0xe2409f87ef0252) (w 0x15cc170867a8483 0xe24323807f077a 0x6409f812918f2 0x4a43f7826507a6)))) (q (q (q (w 0x1efc120813f18f2 0xe2463c86f30fde 0x1ca45fc871c8483 0x1962238c0ff0e6a) (w 0x24437986250f7e 0x637380050002 0xcec5fd8a93165d 0x1b9c5b683bd00fe)) (q (w 0x19043df865a800b 0x14009801717e6 0x1b22000c0010dce 0x31e41324005801a) (w 0x1fbc21184270252 0x4fc1f78c3118da 0x90203fc38915f6 0x2461c4839b1306))) (q (q (w 0x32ca120c33b165d 0x31e437382658712 0xfcc3f783cb00fe 0x24663c86f30122) (w 0x16640a689830001 0xe24094842d00fe 0x4fc3f78c790122 0xa72000cc790de6)) (q (w 0x31e465b407f81d2 0xfcc5c087ef07a2 0x2461c48001073a 0x7ec5c083fb0779) (w 0x1b9c000839d073e 0x4ca1fdc38918f2 0x244643863f0c92 0x1b9c09481fb07f6))))) (q (q (q (q (w 0x43f7839f18f2 0x31e4379813f0712 0x2682000c13f0006 0x1ada001c1af035a) (w 0x5ac3714091801a 0x29ec37e41298002 0x13dc24341338ece 0x20ca0b5c4cd022a)) (q (w 0xbd421943fb96a2 0x3434d463b85e6 0x1d6c04287ce8c8f 0xef2324c3890dca) (w 0x1bc2328c38905ba 0x32243c5867b9306 0x182c1c4839b0ca2 0x194622285830252))) (q (q (w 0x121a3c5c2350251 0x16ec273856b0dbe 0x15c01746df8b7a 0x82c5a88ab09527) (w 0x16ec18c856b17d2 0x1d3439b825f0b7a 0x2bee12f85bc9563 0x29c30e80330779)) (q (w 0x2db61c480e5010a 0x2045fccb190251 0x15ac1054c31902a 0x2db44318648988f) (w 0x53464486fa90c7 0x4e443182fb0622 0x17a42bc85970466 0xe6c00c89d70512)))) (q (q (q (w 0x30c455888150712 0x108c21384210002 0xe241cd801913ae 0x1b92431c651102a) (w 0xbea430c6fb10c2 0x275c6448b6d0622 0x20541c4839b0032 0x218c58c874e9563)) (q (w 0x205404080010f16 0xa2432886be90c7 0x2ac421086fd10c2 0x194643184270846) (w 0x1a7a35fc4c315b1 0x60c14a4863801a 0x194a56cc20b179e 0x1d62636c25704ba))) (q (q (w 0x32ca63bc6ef011a 0x31e61c489d70ca2 0x192464cc6990c75 0x2bec1de82c51666) (w 0x275c3288c790632 0x20541c4839b0032 0x1d6a00cc1291862 0xb1459986499306)) (q (w 0x218404683bd0712 0xe24094801907a6 0x16ea00ccc31102a 0x23ec3f543d3988e) (w 0x18bc11981350d3e 0x1bea328c1fd0512 0x30c43b2839d011a 0x2cfa00cc3890032))))))) (q (q (q (q (q (q (w 0x14b42958b470826 0x168c370896f135e 0x108c55849d78be6 0x13cc2434ab1884e) (w 0x13fc59f4c31899a 0x1e2c515839c98f3 0x17aa515c0190712 0x2343b04c9f8516)) (q (w 0xa2c5ca4caf8dee 0x32ce1458894972b 0x3ac22a83710d79 0x19459f437181be) (w 0x31405880b302fe 0x14ac44a8bd70196 0x19ec37085a3172a 0x17c42f68caf06e2))) (q (q (w 0x168c21089db0512 0x2ac41c488150102 0xdc644a881c80cb 0x2ac62f984170e0a) (w 0x2ac404686e106e1 0x105c2f989af050e 0x1084032881518ee 0x28ac0998a2b0032)) (q (w 0x22c5b640198712 0x4ce08c866280cb 0x19463288a2b84e2 0x1e2c00c83ef0252) (w 0x2db612c82969563 0x99235fc1190d7d 0x4d447d87eb053e 0xf2c144862f0466)))) (q (q (q (w 0x1e2c00c812907e6 0x1942558cab103fa 0x4a655881290f16 0xf2c1f783f3165d) (w 0x21060ed88408ca3 0x34c44a81df00e5 0x2ac602b80c30196 0xdc265ac06900e5)) (q (w 0xf2c59743718be6 0x1960328c42996f 0x6421387330dca 0x6265dc1290ea2) (w 0x32f61c487bf196e 0x641f98cbb0ea2 0x2ccc3b74cbf8252 0xa1c1b84cc1858a))) (q (q (w 0x330e2f985a30bd2 0x17a4143c287168d 0x32fc6618764998b 0x4a43828cbb0eb2) (w 0x4a600c83e50842 0x1dc41c487bf0ca1 0x5fa328c01907de 0x2ec265dc1e103ce)) (q (w 0x17c42f686f70a0e 0x1bec4ed82890b46 0x111c210808d197f 0x1c0c1e583ed084e) (w 0x32fa663c1290032 0x1c0c21384211886 0xf2c22383ed198e 0x309a621c1290032))))) (q (q (q (q (w 0x80c6218c770ee2 0x5fa328c6510252 0x31402e8c438162 0x99265fc8950196) (w 0xfcc32884450796 0x99609487030032 0x309a663ccb10df5 0x994663808d0e06)) (q (w 0x4a632884450252 0x5fa132c7b30e99 0x32f213fc28504fe 0x641f783f30f12) (w 0x19439946518252 0xc5c1cf4065884e 0x20ec3df80810d12 0x1e2400c83cb0712))) (q (q (w 0x1e2c09486510fc6 0x4a43c486fd00ca 0x194461347338032 0x4a400c878900ca) (w 0x1bf43998767011a 0x198a00cc7ef0252 0x6642e740658222 0x194604b86b88253)) (q (w 0x2b92399c76f0771 0x10dc63c478b8a0e 0x14342a647bf8876 0x22544b9817e984f) (w 0x1c9e279872692e7 0x5fa63cc57d0465 0x4430e4cbd84a6 0x23ec13f8a4c9993)))) (q (q (q (w 0x332e3018468949b 0x2fe40408c7d0ca1 0x31f628885da97f3 0x333659989531799) (w 0x1cdc1c48cc10779 0x1bda5fccbf90002 0xbc402685ff1082 0xc4c31084670df6)) (q (w 0x32ac30880ed07e6 0x234043808f18ee 0xe2438181fb073e 0x10845fc82030002) (w 0xf9400c842d0852 0xe6c1cb8583078a 0x63c105404d8712 0x176c29f82948c43))) (q (q (w 0x97c2dc88870532 0x2fac14a48418b32 0xdd42344beb8bb6 0xa52667c5ff1957) (w 0x10b426f4cd193aa 0x6421482a1085e 0x63c00d810c99a7 0x335612f85b90422)) (q (w 0x335266bc5110a8d 0xa84643863f0732 0x645fc804d0b32 0x29ec4304c878002) (w 0x16642d88203190e 0x21861c48bf90032 0x21864308cd30099 0xa841c4867f0779)))))) (q (q (q (q (q (w 0x2054043804d085a 0x1fbc5fc801910c2 0x13342798b6e8033 0x62c086404d900a) (w 0xba20c5c20f041a 0x2ccc3de43138626 0x1d1426d84d9163e 0xe245c480010032)) (q (w 0x1c14476872c8003 0x242c526401981fa 0x2b8233fc1fd0436 0x1840608861832a) (w 0x8cc13f80d50fe2 0x18043bd47f18d92 0x133c66089bd0926 0x49c09c8a4d8eb6))) (q (q (w 0x1d8c07680190fe2 0x29343b14a7b8002 0x19fc53d4b898002 0x2fe600080810032) (w 0x13245c2cb850945 0x1d8c1c48649190f 0x254c25046498002 0x334e26484a31282)) (q (w 0x192409381391711 0x6433f8bf90afa 0x1d62324c0010102 0x20400c86490cfe) (w 0x2da2324c4290002 0x133c5be4b898bfa 0x3356000876317f3 0x2c643b18bf90ecd)))) (q (q (q (w 0xf0c5bb4cd98002 0x121c37f802e96ef 0x1d8c1cb8b7699b7 0x6433f8cd90002) (w 0x204324867f8002 0x39437246498fde 0x33662f78b6896ef 0xa1413f88fb00c9)) (q (w 0x2c6404b878280cb 0x10844c74cdd8002 0x3941f7860e99bf 0x4d4032823299c3) (w 0x260a032c1fd11f6 0x334c38e8ce38712 0x3fc2e88ce10d76 0x1b8439881770206))) (q (q (w 0x4cc04b827100ca 0x4ca669ccdd1632 0xa24317406580ca 0x19666980650e6a) (w 0x2d7e1188b5f04fd 0x1fc2669c6011535 0x8b41188705019e 0x1fc60cc8860845b)) (q (w 0x194000822d0ec5 0x1d6c3b788d4845b 0x58a66ec77b10c3 0x337426487ff0372) (w 0x9d40bf8bc50d92 0x403287630e0a 0x8cc3f881638402 0x8b403280010ec6))))) (q (q (q (q (w 0x29ec5ac875899bb 0x19466e822f14f7 0x1fc466c827499bb 0x43b182330402) (w 0x336666e867e8fe3 0x1c141cb8b5f013d 0x6540ad809e96bf 0x2d7c119816302b7)) (q (w 0x58e0328cd9072e 0x26f40b285570c0d 0xa42678a4d090e 0x2254364801f0056) (w 0x58c09381350272 0x1c1400087630ba2 0xa020b1c06519b2 0x1c141cb87f102b6))) (q (q (w 0x1fc61ab80dc82b7 0x17d43f784210282 0x65444f8705137a 0x7c01484cf02ca) (w 0x4d409c82310d92 0x2dc0b1876702b6 0x43b18cd9017a 0x1d6205bc0650e0a)) (q (w 0x2184444877b19a6 0x321c00087630ede 0x56e2be80010ec6 0x58e032822d0466) (w 0x19fa116c5ef1039 0x29ec33f416382c6 0x58e0328163045e 0x31c118c3e51029)))) (q (q (q (w 0x354067809f00c2 0x1c140ad823304fe 0x192405b8163072e 0x2e043ac409f80ca) (w 0x17bc4ed40b799aa 0x2dc2108765019f 0x192404f87670fde 0x27e00080650ec6)) (q (w 0xe5c2c98a4d0785 0x2de0008763099e 0x1d9c2c98b7d0785 0x49c09c84cf016e) (w 0x1943b18397013e 0x13242c740658002 0x2de08a8914813f 0x19411c82350ec5))) (q (q (w 0x148c25040658002 0x58e202872482b7 0x11ac2338bad06ea 0xddc1be87248c93) (w 0x5fc44f82828cff 0x169421e8a1a8507 0x218621e8724903b 0x1f4c2ff881d15ad)) (q (w 0x207607687df04e2 0x1c92444c43d199d 0x13342404a1b8882 0x14040bf4a4d89e6) (w 0x2d7e46c8be894f7 0x2dea449c8930585 0x2dee24184810056 0x3012667c509163d)))))))))) (q (q (q (q (w 0xe241cd4c0589d2 0x105c40e4cd587de 0x153c19c8546903b 0x3376133821e99b3) (w 0x55e0ac815700f5 0x20e20acc26d043d 0x17b2672c689062e 0xb0c43e4ce78a62)) (q (w 0x33ae20b8ac899d3 0x58a512ca251351 0x10ec3924163882a 0x11cc5264ced886e) (w 0x286e2218a1a99df 0x125fccbf90f8d 0x9ec6684cf1880a 0x97c46d861299a3))) (q (q (w 0x33ce032808d11b7 0x297266bc1cb19ad 0x30343098cf58562 0x16643c1811b04be) (w 0x437c8065099a 0x43ef85d10c06 0xe244c187c299ef 0x33ee29588b499f3)) (q (w 0x1f8467c8b33179a 0x1a4267bc00119ee 0x4e4643469191b2 0x19ec67ec47319f3) (w 0x44640861c8cf7 0x2fec59982fb0d6e 0xef416282c7059a 0xfcc1c485991306)))) (q (q (q (w 0x2a8403288ef07d6 0x2fe233dc3890cf6 0x4144c1848108e6 0xe2467984e70422) (w 0x194046825f099e 0x19ee33d82390dfa 0x19ea550c01b1089 0x30b233dccf70bee)) (q (w 0x33f43e28bf98a12 0x180433d87db0fc6 0x1be233dccf70bee 0x43ef87b711e6) (w 0x2e5a5fdc67b00ca 0x32062678b97872e 0x20ca33dc67b17f6 0x13ba5fdc3f307d6))) (q (q (w 0x141c58f4c6798ce 0x33de1bd82c299e7 0x22c267fc0010df1 0x1f6436c88b181c2) (w 0x10e4392837b06fa 0xf142368467174e 0x23bc1f28d0181da 0x19412f8001072e)) (w 0x33fc3ef867b0f6e 0x19467f88f30002 0x681c0010fbe 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,69827377356839),(2,981897982156111924),(4,25389877416323669033009156),(6,119860593524869),(7,9664757776),(12,89620130758708),(14,9187550532977523703905),(24,1324083581899038729),(38,9445872508950931865769),(50,761165517469425716),(51,5476443726140886613743508215889926),(55,14610325770565971460142),(63,10625756965009499553808),(72,1035947774888738918),(74,382828510462550021),(79,1153058409308160169),(85,140203706269883),(91,1139538264241578153),(103,140204713124062),(104,122610311659660),(107,563003285842878496),(109,936853735585448072),(121,15089819494550180372486),(122,1148554810352263394),(123,633902075796053850299794063534),(124,1153060609606910157),(125,137451705696443),(134,1315075283132653572),(135,1315079681447600132),(146,810742502202318980),(148,9445872506202152607909),(152,1324083581899038726),(153,12617949353),(158,126455515512999),(160,9408965508355497230498),(166,563017029469773901),(168,468430991934406694),(169,91816201085015),(170,1652879341253935148),(171,70427603671345663134802062),(172,815249400700108948),(173,8892375605650314879142),(177,1117016417478754424),(181,132504305901737),(182,4649056922773817245740),(186,8523726907),(189,495453140528382039),(191,102266259734690),(197,10773137257317103992836),(203,9445818464106941382829),(209,1067474069577007252),(232,32988368936977),(248,131953274978448),(249,1148557009912176828),(253,5839142919),(258,9482765963555997745204),(268,103366442524836),(277,1144006670839177256),(278,1148557009912299708),(280,121501874036756),(288,311992929976338370547667230786),(289,9408979015306290380975),(292,1135011022027194523),(295,124258908332187),(296,1827015),(306,1148541611312906280),(319,12819202210),(320,140200551743650),(321,9408686253839297642658),(323,77380661434362018496241826),(332,1819524075560099884),(335,1081411),(340,13221773444),(341,13355991172),(342,14161297540),(343,1859716),(348,1459212463857246212),(353,116561924366468),(363,12027736550504854511622),(364,9187550532977523703934),(365,1884359),(381,15053020595190753755202),(383,13758644356),(385,140754603163873),(386,13892862084),(388,69827377856572),(389,14698168452),(390,119860593524899),(393,468425493705179204),(415,38387453479846891496267846),(417,1842030525603495980),(418,69826572378191),(424,1958087),(427,131957436235919),(436,563003284902903825),(438,468427692124086289),(440,9408979012007419560098),(458,14631469267),(465,572010485097619526),(487,441403896880578610),(488,52232909922324),(489,563000534983155748),(494,1144052860663341242),(509,170158797597617918186886011465999340421166),(538,12913288357382778961998),(568,89618654298214),(574,140754468642997),(589,508933148923707417),(590,495453140528291910),(618,314468810091802611547632033836),(623,307041169819187842248950194242),(624,120960776315013),(625,631425591512845717163984273598),(626,554003234286264358),(631,1639371844329504812),(632,1639378441399271468),(642,1135039063399170220),(652,13503521126143398363182),(653,13503584177088541343790),(654,13503584176538181550126),(660,77380144848956864486310063),(665,1144046262788341966),(666,1080995317645164718),(667,1144046262788145326),(668,1144045712428351662),(676,34156139369251540314693640),(677,53330340872217),(710,572010485164728400),(712,140754200232117),(714,1153058408301527209),(727,1144052860663316666),(746,9335174030110970511548),(753,1157563659545428159),(770,17614197983535865760865219207527497748),(774,1751936540138848260),(775,572010485164728352),(776,1769950938648330244),(777,68727664902197),(778,1153061709319880894),(779,314473646348532946167048814636),(780,1751958533056086060),(781,1823994134176776196),(782,1842008532686258180),(783,81919790981188),(784,490925348289396781),(787,990910679573217461),(788,3219739),(790,9335169517164219220116),(791,12752191651),(792,3318049),(793,3350817),(795,3219749),(796,3252517),(797,1576329145255452749),(799,3350821),(801,32038674249289998237229062),(802,3285287),(803,981897982156013608),(804,633900262407274883261633134712),(805,1769972931565568044),(806,1787960941393371154),(807,1783483730447679532),(808,12147925016),(809,1819512527466643500),(810,77380587498732848476881044),(812,14352044320389790793794),(813,14499618272979467206722),(814,436895898468458528),(815,1139529467276443829),(817,103366241099940),(818,3350847),(819,4685909891720273322016),(821,3252549),(822,3318085),(824,14462706768234515324934),(825,3318087),(826,14942340130748496445506),(827,26643054691),(828,4612122915425703338009),(829,77682781830419692210806869),(830,27112816739),(831,9150598490336890331256),(832,2271892347914856037619194541916176),(834,132506990731460),(836,307041169819187842248950251586),(837,3318109),(840,1580799754298769412),(842,3318111),(843,1081451),(845,11275370536),(846,14228160596),(847,16912515196),(848,17046732926),(850,16107208816),(856,1081430),(859,15436120166),(860,1081368),(861,15033466976),(863,127006747828393),(864,136897586765848),(868,12080676916),(874,18610530701354691351287750754771795977),(879,8560172024453847810101),(884,65289853454961072554352700),(890,468430992672546863),(895,138554573168781),(897,5704802357),(899,1148557009375518910),(900,2150098844208105591415719610859524),(902,2150098844208105591415721020260358),(903,99517144924293),(905,9445872495206566863053),(907,1013422626436186257),(909,15053034108739421585474),(911,9335174030110164943016),(912,37480722203628425615786028),(914,1117012568181407864),(915,77380587593332082768945314),(917,68725181653069),(919,572013784035156050),(921,8486312973522206081076),(925,1044962122311188649),(931,563017030140862524),(937,9445818464106941522125),(943,4612235519711716900941),(949,9445872513899875238061),(951,1035926876180766772),(953,77380661380311127192035504),(955,1787980734951604228),(956,119989023840511190087385094),(957,8855473082259450224692),(959,959366238378991749),(961,16644079736),(963,139104395993269),(965,131399223672849),(970,22541666254855),(978,508963938873499696),(985,17114833121),(991,9408979018604825272344),(997,468418346275381273),(999,123616465476733269268643844),(1001,1139548160853287093),(1003,572025878461669447),(1010,56631157776466),(1011,1139548160517644476),(1012,46732801212441),(1013,846777897163497605),(1014,69827377741886),(1015,6308946005),(1016,72544367756494956485935258),(1017,563009333223923780),(1018,69825297276990),(1019,382838957635182617),(1020,6912983127),(1021,923346238124015764),(1022,990912327162527892),(1023,1071984270166614182),(1024,572024230469492798),(1025,103366241099924),(1026,1153060609606951132),(1027,1153060609002799323),(1028,2147688465),(1029,1013432525396541492),(1030,6308945971),(1031,1130524467246309524),(1032,633901773859697305627943149716),(1033,1153061709319864540),(1034,50583374045204),(1035,1148557009912430812),(1036,71334740735372763992096820),(1037,12950091770787864870978),(1038,626472622171562596112331145336),(1039,77380661380308377741394082),(1040,4464621033075656753200),(1041,1139543212446990532),(1042,69826371108951),(1043,1139529467276443796),(1044,1153061709319864508),(1045,1148557008301686972),(1046,2875675),(1047,5132068656567198261872026636910624),(1048,1153060609002799292),(1049,262470492037476332793191841836),(1050,9408924976506190790818),(1051,1153060609002676412),(1052,47834460618772),(1053,139100570427540),(1054,1148557009912398008),(1055,69825498669118),(1056,14905541237437054664757),(1057,9335052421375286984858),(1058,382843355748802580),(1059,572019281996005438),(1060,1153060609606820021),(1061,69825297309758),(1062,563012079385387040),(1063,62126568054816),(1064,127558516768877),(1065,6493974569610265034885),(1066,121504424476732),(1067,69827377725500),(1068,127558517137613),(1069,8855482114753982767310),(1070,990909030103941189),(1071,69827377725493),(1072,9150598493086273863800),(1073,1135026966690889852),(1074,13540387581146570522690),(1075,2271904730338006202848682145497134),(1076,572010484829143110),(1077,238708374114467845),(1078,108308875313222),(1079,140204511707358),(1080,127558517104804),(1081,1148557009912447198),(1082,9664012297),(1083,2150190453584585897409895756611588),(1084,8707908162155446968402),(1085,262470492258846274375257702404),(1086,9298240004618700030148),(1087,1139514621721690274),(1088,1067415241073754160),(1089,76171182117836391251017861),(1090,959382182504931349),(1091,563017031214342189),(1092,9335137992517053178016),(1093,11990861078954968186946),(1094,101167217803412),(1095,121509256011858),(1096,1126021967399051474),(1097,76473118397805573772181636),(1098,139100905914530),(1099,572019281593335895),(1100,990910679572709445),(1101,130300517498972),(1102,137454121795771),(1103,1148555905367113890),(1104,139100570427525),(1105,69827377856604),(1106,62128917299292),(1107,572019281593294880),(1108,311992929939422362203222278210),(1109,1153058409375596756),(1110,62128917299232),(1111,62126433837088),(1112,62126433706001),(1113,572010485164728345),(1114,1687751),(1115,62128917282848),(1116,633898146676441616215547707565),(1117,53330475188249),(1118,563003283896442905),(1119,563003286044188704),(1120,68723033899040),(1121,563003283292422169),(1122,468400752277372953),(1123,126455112474729),(1124,69825498636358),(1125,572025877991931983),(1126,508960088904769544),(1127,508960088904769561),(1128,7674638263316085088398),(1129,68727664943149),(1130,495453140528324678),(1131,563000534983155732),(1132,1787965337157812228),(1133,68726724927508),(1134,53327991832584),(1135,72845455256526777146785932),(1136,572019281593294873),(1137,563017029805252677),(1138,277331515939624790701357154348),(1139,1044959372659425413),(1140,468418346409599001),(1141,12349513901),(1142,136901345706132),(1143,563000536660877337),(1144,54407860551667615931891737),(1145,563003285439946777),(1146,66528037576771),(1147,468412848717242393),(1148,14610298737421724516418),(1149,103915996954786),(1150,68725651431484),(1151,563000536661000252),(1152,1157562001888608368),(1153,140202498285778),(1154,136901815607429),(1155,11275640969),(1156,62126567981073),(1157,828761849185280148),(1158,382835108740366361),(1159,136901815607460),(1160,9335178522162974072994),(1161,92368640614409),(1162,1139538264241578148),(1163,108307600261140),(1164,69825297104947),(1165,436895898602676292),(1166,1121523865598197944),(1167,140204511707231),(1168,3837386660635610390535),(1169,1148555359906652350),(1170,130300517498933),(1171,1148550411231920273),(1172,2751725593),(1173,6509895705),(1174,32988100558865),(1175,6509764628),(1176,563003285440167968),(1177,66498779337643682792120370),(1178,828761849185075333),(1179,140754200363189),(1180,77380587593326033843429396),(1181,508963937195270152),(1182,7674638264415596716168),(1183,572024230469492830),(1184,1121528813870391480),(1185,127558852591782),(1186,136904701427878),(1187,8117414164280642797713),(1188,631419243840446821342454792354),(1189,140754200355000),(1190,1153061709118447806),(1191,4686036006805369921598),(1192,1121524412400402484),(1193,1144046262788087982),(1194,8117414164280978440340),(1195,314470321470415540720478142508),(1196,468430992404308006),(1197,130857454854319),(1198,554003234286264390),(1199,69827377872990),(1200,28039694196755),(1201,972894630654935133),(1202,136904701575352),(1203,1071953480082833553),(1204,1044962122310926407),(1205,127005942497455),(1206,1139548161390158012),(1207,1148557009174143198),(1208,846777897163235461),(1209,76472675441738631538278548),(1210,124257968619629),(1211,1153060609606951100),(1212,18777597050402363529304283675741339692),(1213,131948912369735),(1214,572025879736934494),(1215,132506654916774),(1216,468418346275381265),(1217,6912925778),(1218,495453140528324646),(1219,131403989008559),(1220,9445881522744840306863),(1221,572019281995628561),(1222,4685981960860727042096),(1223,1148555358832672879),(1224,131951059410985),(1225,1017928977191755954),(1226,72846082459336082153635976),(1227,1080961229026295973),(1228,77380661434328480975593634),(1229,140754200436920),(1230,130857454854342),(1231,9445872513899606802629),(1232,69827377872958),(1233,77380661380303427791585442),(1234,138004548583588),(1235,76473450434699698895233044),(1236,9445881505701738938530),(1237,62128917282841),(1238,508963939007627272),(1239,1153061709319749822),(1240,123314603042287727034376258),(1241,9408924944619749523601),(1242,1153061709117513823),(1243,4685972947612547407904),(1244,62129588469808),(1245,77077913344508114605703313),(1246,140754200363177),(1247,572010485097603104),(1248,77380587633867219133939732),(1249,1144034165945630846),(1250,1153060606586691772),(1251,572019282063188035),(1252,62129588469840),(1253,4169450606599095320655),(1254,16912310332),(1255,990910679573217301),(1256,8389484636),(1257,68725651243067),(1258,69827176046639),(1259,77078356093389130801299480),(1260,103366241058964),(1261,140754603188446),(1262,3837206520499544596488),(1263,1130524467044843668),(1264,68725651120160),(1265,8389361723),(1266,468430992672809039),(1267,468396903785332761),(1268,8523702366),(1269,8523595835),(1270,572024229395554336),(1271,69827377455136),(1272,468427692862652424),(1273,1613989),(1274,22542136057876),(1275,631425591586668718407550746814),(1276,69826370846779),(1277,9445881522748665897167),(1278,8892262985418631422092),(1279,1148557009375428796),(1280,2751668244),(1281,68725651497020),(1282,9408924972660920434854),(1283,1819512527466668073),(1284,139102516584612),(1285,69822209974304),(1286,1085495069049110703),(1287,119860593524822),(1288,1148548762098712766),(1289,68725584339012),(1290,9335115471767049961634),(1291,131400163344478),(1292,7674638256168252850309),(1293,1148554259388268664),(1294,1085481319381696648),(1295,1153060609002537147),(1296,9445881522747390787696),(1297,77380661366798129219485894),(1298,9445881516150320627874),(1299,122408425186410819356295234),(1300,1148557009912430780),(1301,16980025513),(1302,121502545199136),(1303,9408965499558397796542),(1304,72845455265533976401526924),(1305,68722698330144),(1306,77380661420845722727334094),(1307,8117490733720645304465),(1308,9445881522748665798861),(1309,8892267488468502978700),(1310,1153061709118578863),(1311,7859141737249454276770),(1312,1148554810352271576),(1313,1144046262788169902),(1314,959370086871089316),(1315,2990405),(1316,468430992672694351),(1317,6979977283),(1318,1139543212043870372),(1319,9408961004756541432034),(1320,1144052860663316671),(1321,76473782548133020070199364),(1322,1148554809278398648),(1323,9335178533710866424028),(1324,122601385640006),(1325,81919186796597),(1326,127556503502957),(1327,62129319985231),(1328,121510263562405),(1329,7674638263316085088392),(1330,1080956277666684968),(1331,626464158657640977000998150292),(1332,129757943226532),(1333,140204444623032),(1334,56631157776469),(1335,136905037242564),(1336,136904701411437),(1337,6457112614906776092808),(1338,959367887847833733),(1339,139104932995256),(1340,136905171460193),(1341,1139541010336301218),(1342,262471701406067351385574752260),(1343,990910679573217349),(1344,468430991934488584),(1345,77380661294714143345311906),(1346,101167217918085),(1347,126455716839591),(1348,9445872506202488479932),(1349,508963937195335697),(1350,563012082338471968),(1351,8707908162164105052357),(1352,137454457340082),(1353,7231862348606625349765),(1354,68725986992195),(1355,136904700715105),(1356,6912925715),(1357,140754200436905),(1358,9445881521099398504670),(1359,69825498636355),(1360,3136216737647807332357),(1361,712771),(1362,9445881516150522241214),(1363,544974042382540808),(1364,8120721449),(1365,8560307171481238175876),(1366,1153061708313141438),(1367,1153061708514320574),(1368,5131994374424251529034888687714437),(1369,9335119953376042066052),(1370,1148557009912340655),(1371,990895282047778849),(1372,1148557009912316094),(1373,1076417492459208774),(1374,1153058409979633880),(1375,140754200355032),(1376,9445746397715736666272),(1377,72846340682231216505757705),(1378,77380587593321635865133188),(1379,1139543212446990500),(1380,1153045214564942040),(1381,6308945987),(1382,8707908162161957347509),(1383,1139548158973935725),(1384,572025879736934462),(1385,9445881507354093682848),(1386,140203907670241),(1387,77380403053828803833528480),(1388,163426825749722230154764369926),(1389,6979870728),(1390,1153061706366836926),(1391,69827377520690),(1392,9187307307807158878372),(1393,1013431976446263501),(1394,62129789796369),(1395,1135039063399170237),(1396,1121523315305283753),(1397,508967238012370985),(1398,1076422440328495145),(1399,123153825849411),(1400,68723033915428),(1401,8892253978219376681096),(1402,1153060609002799285),(1403,9445818463007429746864),(1404,122602056712224),(1405,68726725247029),(1406,8560239617486827618436),(1407,8560329682881567031432),(1408,626473225859542464713911304240),(1409,53330340872209),(1410,1139543211977179324),(1411,140204713058524),(1412,13503584177088541343783),(1413,1139547611097522360),(1414,9335065929974743187652),(1415,1148557009039925468),(1416,1148557009039925461),(1417,98967322140813),(1418,544996034964373574),(1419,67),(1420,12148088980),(1421,1139510223473770644),(1422,981901280825409620),(1423,495453140528414807),(1424,544757998046166471821327204422),(1425,5839167558),(1426,1148557008368713906),(1427,9408924972660920205478),(1428,1153058409375604949),(1429,8707908162161353261224),(1430,71335183664430754255143077),(1431,311992929976338370547801489474),(1432,88859885128367218314510342),(1433,15503769769),(1434,4612235519711314026566),(1435,959367887847833764),(1436,136903493329060),(1437,9445818463007428714545),(1438,563003285440069692),(1439,119860593524760),(1440,1148557008301613246),(1441,131956831363177),(1442,9445881522748464136354),(1443,77380587633858430155210914),(1444,1139542659805069424),(1445,1080983771162443888),(1446,563017029805056045),(1447,1017926228882333860),(1448,563000534513369133),(1449,76771438557433324471173196),(1450,1319612968828518444),(1451,140204713058535),(1452,69825498636373),(1453,121504558719036),(1454,950360688592978068),(1455,2150175607069896720337864199553028),(1456,954875284410507429),(1457,14965989458),(1458,9408965508353349050450),(1459,1153061709319676092),(1460,17181909161),(1461,1139538264241643693),(1462,68723637968928),(1463,138004548878532),(1464,9335178463333262827537),(1465,490949539357368390),(1466,1153061705090981983),(1467,98962556485665),(1468,1148554810352271544),(1469,1044959372592316565),(1470,1148554809748234424),(1471,572025879535558743),(1472,563003285574426644),(1473,62129588469801),(1474,127558852821158),(1475,1044962122310951078),(1476,139104932864169),(1477,88255421988844984502124548),(1478,15503532103),(1479,136904768684201),(1480,1139548160853287132),(1481,1148557009979580604),(1482,1148555359436914863),(1483,1121523865597845589),(1484,81917643235364),(1485,1139547610493493461),(1486,7674633757517434462344),(1487,1153060609002741948),(1488,1153060609606721597),(1489,4169428084752130580505),(1490,9187541525227841986773),(1491,9445746396616225054880),(1492,62126568210477),(1493,2515281262251981731508037960171586),(1494,9445818456959444689056),(1495,508963937866604583),(1496,2515298598550982996049172416266306),(1497,68727664771117),(1498,69826371084375),(1499,2576128491667288936085707345477676),(1500,1013429776952729733),(1501,508966138500743209),(1502,1022438075987951764),(1503,53332622811168),(1504,2150175605558518084890695901233196),(1505,16711876777),(1506,139104932995241),(1507,12876304794493026664514),(1508,468430992672342023),(1509,172882053839365383047538598449724981919748),(1510,15973802153),(1511,163426221028544491710826299398),(1512,508967238012510256),(1513,1008926177124515936),(1514,262470492037476332790507159556),(1515,139103053660184),(1516,468427693399597124),(1517,508967238012370989),(1518,1153060608667254963),(1519,262472305979671137239970709570),(1520,1062977068563013765),(1521,4686022496006420889679),(1522,51682885648463),(1523,69824827506767),(1524,119687567288493311217205314),(1525,906210496653181138926179958844),(1526,906210194089666828644727259214),(1527,8117526774614708363397),(1528,68726725271643),(1529,88859885123832280323784710),(1530,1010196855158174857030877593632),(1531,1071983720075411495),(1532,572019282063188055),(1533,2535563671855448907461402672087084),(1534,1071983720075477158),(1535,468427692728123400),(1536,46732801155080),(1537,9150593987837043556500),(1538,2535581007852476998544656895000622),(1539,495453140528324659),(1540,8486358059002610696360),(1541,468430991934488644),(1542,382843355748802585),(1543,68726724976693),(1544,68725584339004),(1545,13355434071),(1546,8781690634855623934039),(1547,51683154124870),(1548,116561924366485),(1549,108307734503444),(1550,119688342123810798424244268),(1551,2535563670948496279326199804018734),(1552,572019281996005463),(1553,238717171012993045),(1554,9445746397715535364256),(1555,4169432591649823129647),(1556,109413554995349),(1557,554003234286264407),(1558,60480119693399),(1559,62126568210473),(1560,1139543210030604452),(1561,53332018634777),(1562,68723637919792),(1563,2251609936497372893390938420232236),(1564,53330475089945),(1565,69825901371479),(1566,68723033800724),(1567,3837161484502867968005),(1568,68726725238869),(1569,95669055668379),(1570,25389988159855548705161222),(1571,67623992074276),(1572,14647106646730057334788),(1573,468400752277356569),(1574,3837386685927330750489),(1575,743151116342337544),(1576,810742502202318997),(1577,563003286044237904),(1578,7423673909982550660257605707481134),(1579,17614096554156082120614521895129235460),(1580,68723436593188),(1581,572024229798330447),(1582,572024229798355023),(1583,2147688455),(1584,25390246427791075900964868),(1585,204817),(1586,14647012061239996260373),(1587,33853944816841031409844268),(1588,21104029996758301810114578389641216060),(1589,76473265944723366846775390),(1590,1819512527668027438),(1591,68726724984891),(1592,8854932610720404930640),(1593,8389484597),(1594,1315111018065862660),(1595,1008905279020638229),(1596,124807321944230),(1597,810717210481524788),(1598,572024230469156911),(1599,508966138500743185),(1600,136904231428181),(1601,9445849982156836405460),(1602,9445849982156836405333),(1603,1121523315976249510),(1604,53332488618009),(1605,47834460495897),(1606,1153061709319823535),(1607,722988416932649641539545645060),(1608,9408852910117402279960),(1609,5922721114836959459402475278508036),(1610,8389492795),(1611,468400752277233669),(1612,1837537923642941517),(1613,29140078370836),(1614,4021858607171692167176),(1615,1153061708313116847),(1616,69825297096763),(1617,140203907670214),(1618,16912310325),(1619,14610330271413866733609),(1620,119688268305299409180672066),(1621,77380144799411771899764896),(1622,140204713058526),(1623,1080962874132307989),(1624,139103321440280),(1625,1148557006019731618),(1626,6494042131851214160008),(1627,311992929976338372197068931138),(1628,468422194566078471),(1629,1085469776657326242),(1630,619027450555899340452879679642),(1631,76472675441733133845823633),(1632,810740847498289204),(1633,9408979012007554154658),(1634,77380661434362018630697122),(1635,123703514857496),(1636,1842045369547112454),(1637,5152356036069580386035517116514464),(1638,1144046262251012265),(1639,4685981958661636636759),(1640,69827176136751),(1641,136905372737705),(1642,563003285574426692),(1643,572019282331631663),(1644,508966138500735024),(1645,623994323909180582197724250245),(1646,842272648067317908),(1647,1148555356684542047),(1648,4686035998007800537113),(1649,6912925781),(1650,20605184107796781495978793921705164820),(1651,9408965499558397722799),(1652,76171182117836391183908996),(1653,1153060607929073880),(1654,9408956494009484279928),(1655,1139543212379414692),(1656,8302030241950336450612),(1657,1076417492459208791),(1658,127554355568709),(1659,8892344070006422151300),(1660,136904701657257),(1661,140203773452487),(1662,16711999657),(1663,1116949888031694872),(1664,633900261816956549400789221401),(1665,76171476981948816066011221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610774,get4 s2610774 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610774 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58c682c37b08d9 0x192421c843d0e4a 0x340c33d8b688c93 0x340e21f8ac88cf7) (w 0x2f52683c0b30185 0x1f0a684c2d505a2 0x167c49f4d0b8fca 0x137c1ce4d0d885a)) (q (w 0x343e21684df873e 0x17cc3f08d11885e 0x1e042d883890f6e 0x33fc000867b011a) (w 0x1fa40324d1380ca 0x344e6898cff01ca 0x1fba68ac1d30539 0xb841dc4d139a26))) (q (q (w 0x3941cf83890152 0x2d1a68bc389011a 0x105c1b842318462 0x346612a80ca86e3) (w 0x346e2d1872d1989 0x347621489db0fc1 0x9ac44a8cbb0a51 0x287c65d8af684d7)) (q (w 0x9ae26684f304d6 0x346c2e384ff1435 0xf143244a1f8b46 0xf14675464981da) (w 0x173c12a8d0095ef 0x10f421c872509fe 0x33fc689839715ee 0x43db867b082e)))) (q (q (q (w 0x34062108d1c99d7 0x19ec0008ceb1a2e 0x33ae0328cff1a26 0x10b4217877119c9) (w 0x17bc3dd820318ee 0x19ec2d88ceb0bfa 0x31dc1c4839d00ca 0x19ec2fe80650406)) (q (w 0x1bf2672c7ef19d6 0x19461984290bde 0x1fbc672867b19d6 0x1a261b286888cf7) (w 0x33aa672c1db1315 0x62a33dc67b16d2 0xa4c2a7418b8ade 0x344e55a837099ff))) (q (q (w 0xdc268dc8950b95 0x2ad655a8c770dc2 0x275c1218403168d 0x90e37085a3135e) (w 0x2f5c27d84431351 0x28f444a85cb0b92 0x1ca24ebc6e10b46 0x725ebc0fd149a)) (q (w 0x252c3d74d1d942e 0xd3c1a384689297 0x34862b7848c9a3f 0x168c2f38355135d) (w 0x349621087e49a47 0x349e3ad872f0eb1 0x14dc45a81bd1289 0x30060258c009a53))))) (q (q (q (q (w 0x1c922b1c5210ac5 0x2acc24143d987b2 0x40c5634ab388fe 0x1bda695c4a901fa) (w 0x33ba696c6e30972 0x20448b4cef8232 0xf942ba8878922f 0x21e6279883112ee)) (q (w 0x1ca2697c1f512d5 0x1c72695c4b91a56 0x102c2e54d31999a 0x147c29089c29a67) (w 0x34de27d817e9a6b 0x15d42d38a0d0b9e 0x78c49e4d398b96 0x222445a84a4927b))) (q (q (w 0x34ee44a80ed0276 0x173450a85751419 0x15760d9855c942b 0x1bf207dc0fb02fd) (w 0x17144e0808d13ae 0x149c5a245c58712 0x17162e285c68a4f 0x149e44a82730a4d)) (q (w 0x17a22aec1bd0ab9 0x2d14140852507b2 0x20a42e584fb09f2 0xf662f885a30e5a) (w 0x20a24e0c1930ac9 0x2a3c53748298a4e 0x20a2547c4cb08e6 0x2704240482989e6)))) (q (q (q (w 0x64c24049c19656 0x102c2e64d3d9656 0x9e44ab4d3f8b4a 0x20aa6a0c5dd0bb2) (w 0x28340bf4d43882e 0x34ea6a2c5750b4e 0x175269dc8950a46 0x105c45545d58996)) (q (w 0x1c7c1cb85fb0996 0x6640168ac49a8f 0x11cc595847f0902 0x1f92562c4f3097e) (w 0x1f0c3db83891a02 0x2b166a38397158a 0x107c2af850718d5 0x9cc01682c3063e))) (q (q (w 0x2cac23f84811a7a 0x13cc1cb84bf08e6 0x1f842148d0b0852 0xe243db8ac50be2) (w 0x105c418455f9a8e 0xac44d34ac58bfe 0x1be24d3c389073e 0x105c4d38d01811a)) (q (w 0x157e6a387630abe 0x34724d3c4bf14d1 0x2d12534c5750b2e 0x14d430a4d0b8a5a) (w 0x351e21089da9a3b 0x1f403a81b703dd 0x11407080a8836f 0x11042218b4a808b)))))) (q (q (q (q (q (w 0x169c53d4d4993b6 0x140444a8a2894f7 0x2ae41458d4b9352 0x140413f80fa9a9b) (w 0x13fc07c40fb8b9a 0x353e220864681f3 0x35462e385751655 0x1c326a9c4af1319)) (q (w 0xc543904d5584f6 0x356601c80a69aaf 0x1bdc6adc0e513e9 0x12ec5768a789abb) (w 0x32cc30a4d5f86d6 0x29b43e3871d1452 0x153c2a684e70a0e 0x12ec1b581d71abe))) (q (q (w 0x28a2659cd5d14db 0x29b46574d619102 0x35343ee4a6d9966 0x22aa659c4210e52) (w 0x35962228d638982 0x3592576caed10e5 0x233c37e4d65872e 0x108457687c70596)) (q (w 0x32cc6b2836b0976 0x22546994a6d94da 0x3e4295852d0c8e 0x32ce2d1870114f2) (w 0x1d0a6b2c1f71065 0x32ce1c48cb30fca 0x1d3c65984211a99 0x256a536ca6d0e02)))) (q (q (q (w 0x14044e1817f0a5e 0x173c2d285a709fe 0x105c44a87350b96 0x14bc45a4cb38e6a) (w 0x353609d895b128a 0x29b43dd84c11966 0x2a441618afc9967 0x359e26081010016)) (q (w 0xdc444a8d3317a5 0x14ac2d180f91ace 0x13042398a4f0a5a 0x32ce6598a6d072e) (w 0x22542e58a7b0b9d 0x32cc67187c694f7 0x2ae40df82309acf 0xb2c1dc842110e6))) (q (q (w 0xe242d187190f5e 0x348c68e41bf8f66 0x28d42988d4a8463 0x1ebc3f2842110e6) (w 0x34762d183890e32 0x2ad2648cd231921 0x359c0df8d1d011a 0x358a0dfca6d1966)) (q (w 0x356c3784a6d872e 0x2ad653683890e5e 0x1ebc659cd110fc9 0x1dc43d88a6d1a23) (w 0xe240df85b1156a 0x256c2978d28956b 0x224c5594d1d8982 0x29ea449c00b01fa))))) (q (q (q (q (w 0x11cc4498d299a9a 0x2ad420b83970982 0x35361588cb89a97 0x4a628081291229) (w 0x24561c489830f81 0x10b456d838909bd 0x16c402587ef085e 0x12ec0eb89b9088a)) (q (w 0x1b9c65986f089bf 0x12ec0eb89b909be 0x11141c485b1122a 0x32ce0cc848489bf) (w 0x6fc55a8d4b09bd 0x1ed439787c089bf 0xb34434472f8712 0xf9c1a282fb01e6))) (q (q (w 0x1b9c1c4889707da 0x12ec0eb89b9011a 0x225c67187ae912f 0x137c0df8a6d0e5e) (w 0x105c2608d288e5f 0x1cbc26f808d0dc2 0x11a41ad8aea9373 0x1f9421080ed156b)) (q (w 0x1bc425d84170a12 0x26e40468389195e 0x137e0df84df0e5e 0x105c397cd1d14f5) (w 0x29b438085d11373 0x1d0a0dfc1bf09be 0x137c0df8a6d99c6 0x49c4a287c6837f)))) (q (q (q (w 0x233c24d82c50596 0x16c448086fd03ae 0x137e2f785fd0f76 0x17f46578d5d0f69) (w 0xa6414a4d1d837e 0x352e25d8bd09a53 0x19d46944d5d83ae 0x143c33a8c6d1936)) (q (w 0xf9c6ae84d90a22 0x75c381881507da 0xa455b80a8902b 0x2acc2e185c1004a) (w 0xe7c1588a6f0906 0x1bbc23984c10096 0xe242fe84df102a 0x20543b887b11a22))) (q (q (w 0x137c2fe85b10712 0x205616283b88b87 0x34742e1889718ed 0x137e0df85fd09be) (w 0x1b8a2e1c1cb18d9 0x17bc3a7889791c2 0x1d240df85fd0e82 0x22546b041bf89be)) (q (w 0x75c53c852d0e0a 0x1ccc2108aec89bf 0x1cce1b587670976 0xdac3b384bb09bd) (w 0x137e1c487610e66 0x137c3ac87051a25 0x157c0df87370ece 0x1cce2838bd089bf))))))) (q (q (q (q (q (q (w 0x111469381d714f2 0x2ade1c487610976 0x26e2576c41714f5 0x1d642fe85d10e0a) (w 0x31de0df8737156e 0x1b1407784171569 0x1d6c3f284211316 0x1d642fe8c770ef6)) (q (w 0x12ec0eb84df156e 0xe240df87610e6e 0x14b44ad41bf8abe 0x286c295886e89bf) (w 0x168c205841f0e4a 0x107e28589788817 0x82a4bcc05f0661 0x105c50f4ab5820e))) (q (q (w 0x1be250fc7b70be6 0x1f8450f8ab79ab6 0xe5250fc1bf0e96 0x343c3f743e187c2) (w 0xe243c087cd0b62 0x287c55b87d9068a 0x157e2af81bf0e96 0x80444e83e104a5)) (q (w 0xf601e814884a7 0x6fc3b18d010abd 0x31de0838652943f 0x343e03681c117f9) (w 0x27ea3bfc1fd0efd 0x12e45c149fb8be6 0x2f5e0818bd69707 0xa0a4c6c4ab1319)))) (q (q (q (w 0x17c4293428391f6 0x301626b8c048a4f 0x20a2684c2a31a11 0x136420f48298be2) (w 0x6ee0dd8d0e883f 0x185a4ebc5f113ad 0x2c558461793d2 0x88420e8a669563)) (q (w 0x90a110c2710136 0x225407d42438be6 0x299e0758ab081f7 0x2284260883d0d41) (w 0xa24604483d846e 0x7f411b85ef1312 0x8dc328883a9313 0x228435d4ab1925e))) (q (q (w 0x11e42e748a1846e 0x24dc13884170432 0x2ac411b88a10bfa 0x49c4ac4479837e) (w 0x25661a3849e9143 0x10e1b2804317a9 0x1f02558cd570a99 0x34da5eac4bb096a)) (q (w 0x22542e585cf0b4e 0x169c05b817e9a1f 0x26f2688c0fb0aea 0x11c0544d138bfa) (w 0xf0a693c0e11a3b 0x133c1cb8b8f1a26 0x10e4430447988f2 0x137c2058d1090c3))))) (q (q (q (q (w 0xf62205c4a90e5a 0x1f6427985f10b8a 0x168c20587c3095a 0x1f3467587630fc2) (w 0xf642148d1687b3 0x1be42af87630f6e 0xd445e643d988f2 0x17fc324440b9666)) (q (w 0x102c3e184ad0fb2 0x157c675839707b2 0x20ca1ecc4790f9a 0x2dbc2e6455f868a) (w 0x1eda2e2c3e50562 0xf62324c479156e 0x11e4324874b1456 0x20762d8881c8c93))) (q (q (w 0x2072515c9f50e95 0x11e432483d9072e 0x2ade0c88546903b 0x12b443f896b0f85) (w 0x28ac67582350266 0xf640fe872d0f9a 0x11e437c881d0fb2 0x3ec03480dc903b)) (q (w 0x1c942d280b31222 0x1084232837706fa 0x38436c84170fde 0x1be41e2881d01be) (w 0x11e41ec872d072e 0x10c17643d98c92 0x1472021c4bb05d2 0x42c107415582aa)))) (q (q (q (w 0x20411b883a88f3 0x1f820dfc3d9037e 0x14760df87b716b2 0x287c2e8883d1311) (w 0x48c3c1451d8a3a 0x20413889d90c93 0x147628e8a1f07b2 0x1fbe221828b19cd)) (q (w 0x11cc260852b149d 0x20f625d814a903b 0x2626025891183ae 0x11a2599c0ed08d1) (w 0x21842344b6f86ee 0x192432a4b8f81da 0x23420b876304e2 0x14741ec80810df2))) (q (q (w 0x12c41e4655837e 0x1be413889d9020a 0x1d2c0eb83d90102 0x147432a85ff0fb2) (w 0x2af20dfca1f037e 0x32040df451d8bf6 0x20f625489bc8cab 0x17f40df808d00ca)) (q (w 0x19ea50fc3d90caa 0x17f450f86f3107a 0xd0a32ac1bf0caa 0x1d8a33dc1d30396) (w 0x2c6432a83d91a02 0x6fe0df83d90102 0xe721ecc88f1429 0x12a41c488390b8a)))))) (q (q (q (q (q (w 0x1eba2e2c1bf0002 0x1bc232ac7410966 0xf6241ec6e30966 0x269c5b5847f042a) (w 0x1ed21ecc4f308e6 0x1d22447c7410972 0x12f4463870107b2 0x42548389096e)) (q (w 0xf660df8583047a 0x1c0250ac4bd14c9 0x12f43a74a1f9a56 0x32060df800114cb) (w 0x21a4635833d0c2d 0x17342cb83890852 0x100c21c846698d7 0x34f43b98c8099cf))) (q (q (w 0x13cc0df80010952 0x3514529477388e6 0x11fc1588b6b10fe 0x33ae2398a0d09e6) (w 0x1dce64085f10ee5 0x21e443f855d02b5 0x29922aec4f308e6 0xe243b9855d0be2)) (q (w 0x6fc0008a1f0952 0x1dce0df8001118e 0x66463584bd0e81 0x269c244853b0302) (w 0x11fc158839b07ca 0x425484f308e6 0x1dce0df87730712 0x42548a1f19d5)))) (q (q (q (w 0x1dcc5958389037e 0x6fc00084a908e6 0x6fc00088c709e6 0xac41388a528ee7) (w 0x11cc59689a694a7 0x13cc25488c714cb 0x2cb42ae88c6965b 0xe243b985ff10f2)) (q (w 0x6fc0008a1f0952 0x15760df8001142a 0x1cec3b9c2c51645 0xeea43cc0010952) (w 0x11cc43c4a1f8852 0x30c243cc1bf0aba 0x9541588211020a 0x15741c485c5073e))) (q (q (w 0x12c43ad45c589e6 0x31ae25886f0965b 0x6fc00085c5011a 0x443c8b2d10f2) (w 0x15d452945c5837e 0xe2408c8a4d1862 0x1cd22aec5c50aba 0x171607f8103140a)) (q (w 0x2d0a502c00d055d 0x6fc2ae800110f2 0x5a412b8bce837f 0x21e621b8b4a8abb) (w 0x1e3c20b8d3b1a71 0x83e0fc820e94a7 0x1ed2618c299052d 0x32063ec87971736))))) (q (q (q (q (w 0x1d2c39e8b9b0e81 0x1c7c5d283c299d7 0xa725d2c51d09e6 0x2ca45474ba19742) (w 0x17ec279871f174a 0x1ecc4dc4a8f8982 0x11cc3c788930bfa 0x239c35d48938982)) (q (w 0x13042398c4b020a 0x6fc0eb88930976 0x2a3c64088931736 0x26e626081bf1ab6) (w 0x2c125d2c3931139 0x320625f84f314ca 0x340629788b50945 0x2bb4688c13b12b6))) (q (q (w 0x15fc4b54d1388e6 0x2641d989731a2f 0x34a639687830582 0x1c94695c37708c9) (w 0x32c15d83ab10c2 0x9cc02e8d3f090a 0x26240828d290a02 0x28ac06f80e10db2)) (q (w 0x1edc2078c810fb2 0x6fc3cc84731ab6 0x114a1d5c9b9047a 0x191a4c4c0e50456) (w 0x191a4dcc4070832 0x4a427f817f174a 0x20742f789b90b8e 0xdac4c485a309be)))) (q (q (q (w 0x13046758a8f0e92 0xeac3a587010e7a 0x1bda1d5c473037e 0x2e6c54786ef1abe) (w 0x1be437186eb0982 0xed21d5c1bf0756 0xb0447389898052 0x6ee0dd81c29457)) (q (w 0x2e963cb8b570f39 0x204a675cd470e9d 0x29f23b5c5a30ed6 0x1041ae82e50746) (w 0x34de33384528747 0x1daa68bcd170765 0x2a741408421145a 0x2e82516c5a30e0e))) (q (q (w 0x1b8c51686f703ae 0x168c0df86eb0dc2 0x1fd419e8c36945b 0xeec1df8825071e) (w 0x2e8621489eb177e 0x6c45b2838f1065 0xd8427385470a0e 0x9dc41787e706ce)) (q (w 0xa7414d825504ae 0x17c469686f703ae 0x2e8437e85a3145a 0x1bac37986e30dce) (w 0x34bc1064361837e 0x2640658255112a 0x1af435c841d00ae 0x326c1b080df01ce)))))))) (q (q (q (q (q (q (q (w 0x1b9437586e1047a 0xd860df85830dc6 0xd82516c13b02fd 0x282a1b0c3ab125e) (w 0x17c43dd4ba1838e 0x170c14d4c378bfe 0x22522e1c299052e 0x2640654d2d92d6)) (q (w 0x2ee403a4d2f80ae 0x30c69cc0b301a6 0x15c04c80371a77 0x103c361869b014a) (w 0x280439e874101c2 0x28c06f81bf06c2 0x13fc15d84849a7f 0x3a631880e89a8f))) (q (q (w 0x169c280896b02fd 0x1b8454485cb0af2 0x18c60df86eb081e 0xa541668d55198d) (w 0x320437b81d7077a 0x1b9c2d8820d0ae2 0x6fc375840f0de6 0x1b941b086ef1936)) (q (w 0x70a663cd3f0dc6 0x7c40bf852f0276 0x15c0318061167e 0x2cc05880d501a6) (w 0x1ae404c80c50196 0x3b4377840f0dc2 0x331c12a86310bfe 0x6fc3758583047a)))) (q (q (q (w 0xeac69f83610dde 0xd8626489bc81ab 0xeae2108b9501f5 0x1c9a0dac1b502fd) (w 0x17f41b04631883a 0x1c9e09c8b8686c3 0x13c03949bd88e6 0x13245cd4b8780ae)) (q (w 0x35620580d4972b 0xa62663c4410009 0x13c5334d3f83a6 0x11cc08d88e69aab) (w 0x141c60984a49ac3 0x10a450f85690bb2 0x304e21c8ad6894b 0xaac39d4d63963a))) (q (q (w 0x44c57f4d67855e 0x35a66b3822704fe 0x17cc1b8876b1a15 0x34e2685c40f06e3) (w 0xa7269cc05701da 0x31b269fc2971a7e 0x170e2e18d3f02ce 0x1efc5884d3f8c36)) (q (w 0xa4c58042438486 0x7dc10647bf84aa 0x9dc63c84a69603 0x20943fa82c50a0e) (w 0x2c726b5c3bb077e 0xdc43f04d6d86ee 0xdc62078b950e5a 0x97410881830539))))) (q (q (q (q (w 0x35be1e08abe972b 0x35ba6b8c36b1775 0x107468d4d6f8bfa 0x12dc2a24d1b991a) (w 0x165c50b8c149ae7 0x25ac5764a178aea 0x35d63e58c158e02 0xac4076846906b6)) (q (w 0x103c2bb85790766 0x35cc0d28b489aef 0x15cc2d085d30c9e 0x2fcc17b8207020e) (w 0x19a4320867d0572 0x1834308861b11b2 0x35d4474804b059a 0x6fc2bf8387182a))) (q (q (w 0x285404180890912 0x35d40808d1285ef 0xbdc1d982b108ee 0x35dc2e384e70b96) (w 0x11a41ad8081142a 0x2c5c207842101da 0x3b40b78d2885ef 0x103c17b872d15da)) (q (w 0x103c11e80d51902 0x225409d8d6a85ef 0xe1c1dd45738e02 0xac433ec3b30ba7) (w 0x11a41ad80810f96 0x285420780ed0ae6 0x103c0408d770b96 0xc341544573942a)))) (q (q (q (w 0x19f45a4c2c10576 0x15cc207843d0872 0x3b469445738102 0x1cb4576816f081e) (w 0x103c64045738ae6 0x2fce09d8d0e8cfb 0x25ac444857d17f9 0x148e291813b01da)) (q (w 0x8f417b867d0ae5 0x138435d42f781aa 0x19f620e8573878e 0x22405080391a7d) (w 0xbdc33e4bfd8106 0x3e458e42f78816 0x108421e8439142e 0x19f609c81bf15ee))) (q (q (w 0x49c6b5842115ad 0x75c25c8bfd0292 0x1e6407687930ed2 0x20dc5ee8d2c942f) (w 0x1e5c4448d6309f2 0x19f411e873d142e 0x1e3c388841701da 0xbde06a81bf05ee)) (q (w 0x131c33ec1390949 0x209c1c38a1e942f 0x2bde2228081078e 0x35ac5eec0ff17e5) (w 0x15fc6014bf38852 0xbdc57b80d4982b 0x285c11e8bf29903 0x23843cb845107ca)))))) (q (q (q (q (q (w 0xbdc2148c8101ca 0x226417842f7837e 0x1cea5f9c35b08c2 0xbbc15882c5177a) (w 0xac45de473b85e2 0x1874166872705da 0x320639d836505f6 0x170c053803b0c35)) (q (w 0x2e365c683be9a27 0x20943bb833d00dd 0xec69f406f877e 0x34043ff4d298142) (w 0x1ffe09d896b0afa 0x32c1d980610551 0x3ec44a89730aee 0xecc16082a880c3))) (q (q (w 0x186030896b0afe 0x9dc0a582090529 0x1c0431781d717fa 0x1824b9c70b0e46) (w 0x25cc394406181da 0x285420b808100c2 0x8f406a85d10c12 0x204030497385ee)) (q (w 0x8f44b9872d082e 0xbdc2e886090816 0xc542a3497381aa 0x9e42eb8bb715d6) (w 0x49c14a8d6b04f6 0x52c0a48209020e 0x1cf40eb84b917fa 0x1e643cb840b047a)))) (q (q (q (w 0x6fc4b987690f26 0x15ec393497381aa 0x1e3c26383c7104e 0x25ac07d4bfd837e) (w 0xf1c41385770afe 0x6fc3c7841d0e32 0x17fc5fe823d1a5b 0xbdc06a808112e6)) (q (w 0x22542a885cc92e7 0x15dc2bd815b0942 0x9ec5e5415b8c5a 0x29f41c78bb5107e) (w 0x174c413462d86ba 0x18b6214862c8ba7 0x1e4c0728453177e 0x182429d8af70ed2))) (q (q (w 0xbdc4b984450852 0x20c04485d1037e 0x15c34e42f781aa 0xf1c44c483f8196) (w 0x226602584bb135a 0x1824b9c31105d9 0x20457bc40b047a 0x1d54207870501aa)) (q (w 0x148a5e5c1bf05ee 0x148e6878631047a 0x10a407288ad0ec1 0xbdc5e5875905ee) (w 0x8f460a823297fb 0x343c5ee8631050a 0x2045e5841d17fa 0x6fc382875501aa))))) (q (q (q (q (w 0x103c57b4bcb85ee 0x285c495873695ef 0x2f2c5fe853b040a 0x6c43fa420585ee) (w 0x1be03788250776 0x10742d283931121 0x8cc0118d6885ef 0x1aec643857d177a)) (q (w 0x2e6c38c82390272 0x204264867d0992 0x1fd620e820501aa 0xd8409c84a50f1d) (w 0x81426481bf0fea 0x1cbe38c872e86c3 0xef23facc230295 0x209c1c3857b12d2))) (q (q (w 0x32fc09d87ff0b12 0x37c070872f0d9e 0x107438c804b014e 0x13042e880811ade) (w 0x81406a8d6f0e82 0xd841028a8f06c2 0x4ec20e80fa8b13 0x13042528a6901fe)) (q (w 0x18b4229472f8852 0x18b621489e917fe 0x16262c4872f0409 0x1cf449581bf1125) (w 0x1c44529472f837e 0x8a425247ff837e 0x1ffc10284c51616 0x162439785fb098a)))) (q (q (q (w 0x2c72102c361040a 0x12ec3e543619a66 0x1cbe47087588b13 0xa7414b8279140d) (w 0x30942108b8c8fff 0xdc425b873b06b6 0x323465f4825883a 0x209438c87bb0d9e)) (q (w 0x2d92412c41d0986 0x209c65f83870a5a 0x32041e489c29127 0x1e41af852f00be) (w 0x1a439d8bf312ce 0x1f5436e8cbf03be 0x17cc25b8adb0e6a 0xdc609c841d06e2))) (q (q (w 0x1b3c2d182891125 0xdc43048719078e 0xdc620e88250986 0x1cd239dc41d00c1) (w 0x29ea39dc73b0f66 0x1cec38c87bb191a 0x8f406a8081083a 0x17cc39a80608e77)) (q (w 0x8f439d8d2d083a 0x37c05080e106e2 0x20c04482050102 0x342c3a7406181aa) (w 0x29c025840b0e02 0xed41c98b4886e3 0x1dac1408d23104e 0xdc438c87bb078e))))))) (q (q (q (q (q (q (w 0x102c3a74371883a 0x1cee2f980a70096 0x14b42a28895159d 0x1d0409c84a70a0e) (w 0x29c16282e50096 0x209c1c3857b077a 0x1c641e385a3096e 0xdc439d86090f6e)) (q (w 0x354102808100c2 0x1f7468587b480c3 0x18610280610e52 0xf142f984171a05) (w 0x6fc030879d0f1e 0x168c68d4061840a 0x1cd420e852286e3 0x2c1c1028061186e))) (q (q (w 0x1eea291c061083a 0x30dc291871906e2 0x20da291c20500c2 0x10dc58e857b8a4e) (w 0x1e3c2d18a9d13f6 0x30dc29187110f3a 0x18610281bf00c2 0x22dc356871b17d9)) (q (w 0x284308861d0776 0xac44d68bd903f6 0xf1c41383b5070e 0x22404084b706d6) (w 0x148e20e84450106 0x148a39dc1270465 0x299c36b452391ea 0x29c3528037008e)))) (q (q (q (w 0x20944948748904b 0x1074244852301ca 0x35410280610102 0x209627087828a47) (w 0x107422283c70a46 0xa2c0e1452380c2 0x14b409b81df00d2 0x1fd2449c0eb197e)) (q (w 0x1e2c365496983ae 0xf94210889310de 0x1c4407289ab115a 0x31523c5c4b70b46) (w 0x1ab415c83190a92 0xb3430686110cd2 0x12c46787cb058e 0xdac25b878b0e7a))) (q (q (w 0x6fc3ce87690912 0x1e2e04180890102 0x1e5a4fdc0e5014d 0x6fc29187990f16) (w 0x148e03080d5040a 0x131c09c815b0c61 0x56e20e8b570e6a 0x11140ad892b0e9d)) (q (w 0x2d5c06a808100c2 0x14ec5d282050a46 0x18610281bf0a46 0x2ef4016802315fd) (w 0x132411c8cf90d42 0x12c072896882b7 0x56c3a785238976 0x20420e8d6f0f76))))) (q (q (q (q (w 0x18c454787dc8c63 0x204030841d02b6 0xdc20adc20501aa 0x110c43946318e32) (w 0x148c380478b8a56 0x3fc0818729190e 0x35bc2f7863106e2 0x13142e283708c63)) (q (w 0x8140ad85ef0c62 0xd820adc06101aa 0x32343c5889503e6 0x1e742f785a30e22) (w 0x18410281bf02b6 0x56e20c800480c3 0x28f45a384410886 0x1c142f88707153a))) (q (q (w 0x224c36241f38b46 0x12dc44c8b710e6e 0x1c1468587590b46 0x1d8c20e81f30ec2) (w 0x6fc3aa80d50102 0x7ce03082050ece 0x26a422084ff0009 0x1c142d888190ed6)) (q (w 0x101c0ad43618ece 0x1e2c646836102b7 0x7cc3b385ef0b06 0x6fc10280610eaa) (w 0x9c011807483e7 0x3540408af6840b 0x7cc0df86eb0dc2 0x17161c783ba86c3)))) (q (q (q (w 0xd843774631885a 0x1894049436183e6 0x3072049c6e70c1a 0xd942a7854d09da) (w 0x32fa276c8f9194e 0x174c375462581d6 0xf1c2148081037e 0xd840f980d5088a)) (q (w 0x19f21b0c1f30dfa 0x1bac6b786ef0992 0xb341df45d3837e 0x1c1e1c883ba8cfb) (w 0x12ec64b478b8126 0x10a433e878a9127 0x1bdc0df81d71126 0x35bc37785d30dc6))) (q (q (w 0xd8437e81bf0dd6 0x2a3a2e9c1f301aa 0xd861b085d3178a 0x6fc0f982430dd5) (w 0x1fbc5a4424386c2 0x209c1da86250726 0xf1c5b886bd083a 0x6fc37586e1096e)) (q (w 0x20437c86ef0b46 0x1bdc121836101aa 0xd840f989d703e6 0x17bc370837081ab) (w 0x6fc37580d506c2 0x76c36140d583e6 0x1ddc27641f383ae 0x2172121c3bb071e)))))) (q (q (q (q (q (w 0xe4c1d743718102 0x101c1c983ac89db 0x174e25f8a64880f 0x15b41dc467d89e6) (w 0x217620e8b06904f 0x1602449c0470db1 0x404081830d0726 0xa1e2d182869133)) (q (w 0x2d224b4c3a908fd 0x136402804d0b4a 0x201c5a4426b84d6 0x29e453785210752) (w 0x24e2403c51d09e6 0xeca49cc3b30102 0x2a724ebc48518a2 0x14a40bf4a17886e))) (q (q (w 0x15d42d380b71976 0x9aa05bc4cd09e6 0x2352135c40f17ae 0x15d4566452996ea) (w 0x201453b88310e3e 0x2c3251ec4cb09e6 0x21d40a54a538aee 0x299e2658b9a94cb)) (q (w 0x20461e0840f1021 0x101e2d2899f080d 0x2a242e5847714a5 0xc341564477881e) (w 0x13842bb80f9133f 0x294e2078b49161a 0x29a61e084771735 0x185a544c38f0fc9)))) (q (q (q (w 0x2a3e1c7859f0fca 0x8ac54ec7f90e85 0xbb402586fc959b 0x1582567c7c70596) (w 0x114c14e835b038a 0x2c2e1bc86bc95ef 0x29ea5a3c1e30d79 0x2c2c2b08b470dc2)) (q (w 0x141c57b80e501ce 0x2b3456784290bb2 0x24e41588b49118e 0x13cc58382030cfa) (w 0x20142d285970aee 0x1d9a566c83104aa 0x1cda567cb0715ea 0x259a57acacd08fa))) (q (q (w 0x1b1453d81e31142 0x17642838af701ce 0x1c1433e875b0966 0x954402859709e6) (w 0x2b3456784291062 0x20c620e847d15ea 0x1bba450c1e302fd 0xac416582ed0096)) (q (w 0x19f43d786551272 0x15dc41887410406 0x11f43ac4939900a 0x2e7c20e88311272) (w 0x20cc0d885469063 0x6540f749398e42 0xf1c4e789f494f7 0x327a4e7c6f70b06))))) (q (q (q (q (w 0x3e46a44acd8a62 0x2b3e41887dd0b46 0xa643338a8f0ce9 0x73414b8453177e) (w 0x1df412a8429053a 0x1bda333c7490f92 0x2b3c3338a8f81ca 0x33ac45646679062)) (q (w 0x95445788a70cce 0x141c30a48a78cce 0x107440984e70a8e 0xa5413b80e50dfa) (w 0x185612a81d70972 0x11f41b08c210de1 0x1b8c30a85d10852 0xd8633388a701ca))) (q (q (w 0x273a30acb670fb9 0x11441f285cb0aee 0xd8430a84290e92 0x18564188a8f1062) (w 0x5b2333cb670e9d 0x139c6b848a78362 0x199c20e89cf8b9e 0x20c450a861506c2)) (q (w 0x2a3e07286e28ccf 0x225c20e84b9139d 0xd861b086150cce 0x139c2a385071689) (w 0x223c38c88130ed6 0x20c43da87bb03ae 0x185620e83610e82 0x263427384d31aa1)))) (q (q (q (w 0x1ebc333c5830912 0x185423e827301aa 0x1d0441887b503ae 0x3543d7481386c2) (w 0x204e20e8812912f 0x1854273898d112d 0x80c3a087b503ae 0x173c3ac883106c2)) (q (w 0x204c1b0841d08fa 0xff65e383fc86c3 0x1f5201fc03f10d5 0x2e0c3e4461593d2) (w 0x20c62148d369027 0x146244bcafd0759 0x134a28cc5d90362 0x414242848708e6))) (q (q (w 0x153c0a582b109ce 0x7660ec80491302 0xbb24c0c60d0cd1 0x1f94165838714fe) (w 0x29fe29880fa939f 0x1d3c41885c51755 0x16c43a287490be2 0x2b2c2228361037e)) (q (w 0x16c41ae83fc8b8b 0x2b2c5df8453037e 0x138435c46158c2a 0xed427082a8959f) (w 0x1f9450f808108e2 0x287e22883e513ea 0x9c432f85770fcd 0xf1c50f8ace8cbf))))))))) (q (q (q (q (q (q (q (q (w 0xe3c1f284450b06 0x18562f884510c2a 0x17c12a89910539 0x2d2427f83310fce) (w 0xf2407d87ef1696 0x1f242d1835d1756 0x171430a86090e52 0xd842c181bf0b62)) (q (w 0xf945658bbf088a 0x22b4229835b08a2 0xf1c270869a81f7 0x17162228583083a) (w 0x17c421489290df9 0x185449486f68c2b 0x59c332827c8c2b 0xd9c11f89391362))) (q (q (w 0x9542d1882f1546 0x2e0c45786090536 0x171430a853b03ae 0x3ec21484270846) (w 0x11141b085830b62 0xf1c20e8ace81f7 0x3ec07284450b06 0x2eac1718c1681f7)) (q (w 0x20c42288453177e 0xf1c32f80d485c7 0x11142798583118e 0x3ee07d8a1501f6) (w 0x171626b84d918e1 0x95422a8b3b0539 0xae230ac97707ca 0x197e17782e9002a)))) (q (q (q (w 0x199632f866b17d1 0x24e622a82e9062e 0x43202ac0550195 0xc6c1fe4977802e) (w 0x20c30e4a1f8a8a 0x287c22a4acf8112 0x1b8429389fe943f 0x3543fc86f093ff)) (q (w 0x8d41104af58406 0x2bd437280fb15ef 0x24e6165893895eb 0xedc2464afd86d6) (w 0x2bf43784b0b8ada 0x1bcc37381bf01aa 0x10844ed85f10dee 0x2bd657a84290dfa))) (q (q (w 0x3ec57a877f0d71 0x2c843df8a5a95eb 0x296e1b582cb0fca 0x83410580170f15) (w 0x27fc52d86f68f17 0x1bc457a841d0b46 0x1e2a52dc6e501aa 0xefc42582d5051e)) (q (w 0x1bc452d86fd101a 0x2bd40df80d50dca 0x1ae40e28b868f17 0x1bdc28383571042) (w 0x1bf42d189ff10de 0x1bc421084290896 0x107457b80d50f16 0x2bd406f80e70d7a))))) (q (q (q (q (w 0x22b43e0478b81f6 0x1fe422883e5160e 0x20c316484b81aa 0x2b2c1d180a910d6) (w 0x1f1c4708bbf08a6 0x1fe43de875b1096 0xff21d1c0d50f16 0x287a316c423084e)) (q (w 0x1f3a425c423084e 0x1f3e05180890106 0x1f3c21189b11095 0x29fc5a549ff9616) (w 0x2c1c394886f05ee 0x16c41f2862d061e 0x168c1d18421037e 0x2c2c58484908c5b))) (q (q (w 0x1f3c2b683b714b7 0xede32d82fb0d5a 0x10a4316845506c6 0x1e2c1d18423084e) (w 0x1f3e65687c88c5b 0x1f3c3168cad0ef9 0x24e2316c3a30842 0x10a43c487d5037e)) (q (w 0x1e241db83630746 0x109c214862d0faa 0xede3c583a30846 0x27fc28385a3123d) (w 0x6fc3c583a3076e 0x136c58f462d8b62 0x2bf2316c62d09b2 0x18b421481bf0faa)))) (q (q (q (w 0x263a1dbc3b70746 0x1e24144848d0b46 0x212a316c2a3054e 0x17c4283876106d6) (w 0xa244ed85a30bda 0x18b41db87670eba 0x10a421081bf0b62 0xdac50f43b78746)) (q (w 0x17b42f885070f82 0x1f1c14489db0b46 0x108c1db87bd0eea 0xe8c2108429084e) (w 0x2bdc0df85b101aa 0xe8e3c580e501f6 0x2c1a1dbc0d50de1 0x18562d184f30c2a))) (q (q (w 0x1bda316cb430745 0xff23c5c6f10956 0x33bc06a47cf977e 0x247e25887c69097) (w 0x27a454f842905c5 0x39463542e38852 0x16c442e891f05c6 0x3ec42583a3037e)) (q (w 0x3ee07d840b0c5a 0x23da171c8891691 0x75461f43a38596 0x1a0c33583730572) (w 0xbbc188865b11f2 0x10bc216837385da 0x18b420e89ce8c5b 0xb2c37783c70096)))))) (q (q (q (q (q (w 0x1dc429d8583037e 0xd8461b87590f62 0xed2341c0fb0e82 0xbb4158809b083a) (w 0xb2c37783c70096 0x1a0c07d87410b06 0x1a0e07d87af0caa 0x15b41c78a4906e5)) (q (w 0x275a1b9c62d0fca 0x3b4444462d9966 0x15dc2d2862d1692 0x13cc5828b910aea) (w 0x17fc23e8683081e 0x3ec37746838d06 0xa2463c84829097 0x52c09382b1020a))) (q (q (w 0x12c24d83a3047a 0x18243a081d71096 0x3ec3d787b506c2 0x1a0c50a858309a6) (w 0xed42e084868c13 0xf1c0a582b1020a 0x212c025809b0746 0x1d043da81d70c12)) (q (w 0x285407d87af06c2 0xd862c1868309a6 0x2aca132c5b104c9 0x11bc09682fb1992) (w 0xd1458f849309b6 0x2a6447482b10622 0x2ed455482cb0746 0x3bc23446098a12)))) (q (q (q (w 0x2ed40c08d5690bb 0xd14333898d15d6 0x1bdc0eb8cb10a12 0x1b9c20785b10dc6) (w 0x142446a4667942a 0x1d2413288f78e9e 0xdcc3ee42658596 0xb2c0df87610f66)) (q (w 0x4b40858c6086e7 0x182424d814b18f6 0x23a4188837303ae 0x204c554804b0746) (w 0x16c41658a9904ca 0x160c26980fb037e 0x1a0c50a83610cce 0x23dc3a4426588fa))) (q (q (w 0x6c63046098596 0x126c0a58365025a 0x2a6402583a311d2 0x75c37e86678596) (w 0x23de55481bf0fba 0x27641d980250559 0x9c404d80ed0196 0xe8c47482b106e6)) (q (w 0x3ec39486f70096 0x2aa440982cb081e 0xdce50a85f30c12 0x1c84319819100fd) (w 0x2ed4575831505f6 0x14244c6866715ca 0x23dc1b981d7068a 0x16c430488131552))))) (q (q (q (q (w 0x17cc50a80fb037e 0x1fe1b0868304ca 0xa741ad80df15a5 0x20ac27382551776) (w 0x75c2078b110be6 0xdce03f86f084cb 0x18265dd8cf50f95 0x9e413d8bb70485)) (q (w 0x8240524243868a 0x42c0838243052a 0x75c3de87750eb6 0xd9450487430096) (w 0x12c0a581050c12 0x75c13287c706e6 0xd8403f87430f82 0x1a0c2c18a1509a6))) (q (q (w 0x17cc1438b4080ff 0x9962b786f48487 0x1ae21b0c3931205 0xb541df4373813a) (w 0x18ce4e3877c8c13 0x2352333caf70ec1 0x14ec13542d585aa 0x13fc64885e884d7)) (q (w 0xa042d18b110be6 0x1bf458885010dc2 0x17fc13546839096 0x9ac5fc86f684d7) (w 0x12c4341807f1096 0x10742c185728d07 0x10ec43c457381f6 0x2c442f98a2109fe)))) (q (q (q (w 0x1572409c40f0fba 0x1914018455d83ee 0x10cc1b2869305de 0x15b41c78491165e) (w 0x142c16587f91306 0x1f5461684338a1a 0x3ec40987b30f12 0x1fc09f857304d6)) (q (w 0x2b6412e86428c8b 0xdc4176455d8aba 0x12442ae803b014a 0x15c41c3856d0a2e) (w 0x1fe44c188d50bae 0x2fe43e48a990596 0x4fc3228633081e 0x1a0c03f857304d6))) (q (q (w 0xa9426c843286e3 0xa96165898311aa 0x3ec2d88af718f5 0x10cc5fc86668867) (w 0x1fc2b9826b06e2 0x1fc2b9826b1686 0x242219c6f106e3 0x240c2f584690696)) (q (w 0x90c21f828701da 0x2c4427f85f30e3a 0x3ec1b887af081e 0x344a121c3710f8e) (w 0x3092143c0890106 0x70c299834b087a 0x4d4142806903be 0x1576076826b15da))))))) (q (q (q (q (q (q (w 0x1a40ef8a190d6d 0x1b442ae8bf30c4a 0x20414380e10142 0x103c38e87bd0eea) (w 0x3b42e8826b0f82 0x70c1bb8532850f 0xa1403481df173a 0x34bc35b4533826a)) (q (w 0x1b4401b8533112a 0x1c741438d27014a 0x3b42e8826b081e 0x90c07d87af00fe) (w 0x1d6a121c3710866 0xdc403f824315ee 0x90c1358b428487 0x3ec03f83710f5e))) (q (q (w 0x3ee483807c80ff 0xeca121c1030e4d 0x35403f42878576 0x48c160848486e3) (w 0x14ce13883708867 0x15761b881230d71 0x12c0a581d70d49 0x414091869b0aba)) (q (w 0x14cc58289d9142a 0x26c2b98371081e 0xaa435f453386e2 0x14cc2618d6106e2) (w 0x14cc261824300fe 0x9e4419407f80fe 0x1f241b585c48487 0x14ce259848c86e3)))) (q (q (q (w 0x26722aec0e71259 0x130424f45738a42 0x136c26c8b148b8b 0x19162fd880689b7) (w 0x199e0eb84af0a8d 0x24a341cc050b71 0x24e37388d91952 0x1a4e3dc86010fb5)) (q (w 0x13ba403c43d1a55 0xcdc41348138632 0x7a40bf48279492 0x212e29088b49057) (w 0x2b2243cc4a10946 0x160c64148f78806 0x2b5a481c2f70806 0x6fc3ab493981de))) (q (q (w 0x6fc34e498f8eaa 0x2c38a899d80fe 0x240e21c8902938f 0x273e240819b1655) (w 0x28b24ebc4f30f4d 0x276e23984a701fe 0x27fe50781bf1639 0x302a1b0c40906c1)) (q (w 0x4c0514a09895a 0x7345194a1f814e 0x2eda516c0e51443 0x193a519c26104b2) (w 0x171253fc9e113c6 0x98c55a45c588e6 0x326c668870c956b 0x2efc1f482fa9593))))) (q (q (q (q (w 0x16644f684291166 0xd0c325866104fa 0xdbc0ec427d81ca 0xd0c35584f083b3) (w 0x2b662148c208cc3 0x2dfa57ac4c10905 0x301257bc01d0a0e 0xefa582c59d0b36)) (q (w 0x2ab24dac8d5136a 0x8dc0fe8233092e 0x24b2583c5f7126e 0x10b43f2492d81c2) (w 0x132457f4b09871e 0x249424344c98472 0x84410681050ad6 0x1fc3c74aff84be))) (q (q (w 0x40c2514b0b837e 0x1fc4c74b1581fe 0x180455e4b1f8eae 0x2aae2658aaa957b) (w 0x269a59dc4050619 0xdf457149a789e6 0x2cee20a8b3a9683 0xdac2a28cf505d1)) (q (w 0x3fc5c24b4781fa 0xf2c1dc4b4b8206 0xc5c1894b65871e 0x150e2a1865e8627) (w 0x10c25b3c31b17bd 0x16a444c481b9036 0x12145a482bb1133 0x1a6c0eb854709ce)))) (q (q (q (w 0x40c07e800b0986 0x147c29587290952 0x3f42404b758a0e 0x16e42738b838206) (w 0xb241744b878b32 0x13fc2424a499492 0x2e462d18b92971b 0x40c07e84f30909)) (q (w 0x1de604387789727 0x21c21c6c38d0739 0x10d2438c10301fa 0x2ec434783ef15fa) (w 0x1adc29a83330cb6 0x1514380831b0986 0x26ac45683cb15d6 0x1c8c38581770016))) (q (q (w 0x1b8407284a90a0e 0x141221ac72906d6 0x17b2347c48110e2 0x1cd42f5860b0b46) (w 0x9dc21085070bae 0x1c8c38588a895fb 0x14d42618b46973b 0x17b45ce83330676)) (q (w 0x5dc29d87350b46 0x39445683cb0842 0xc6c575870104ee 0x26ac1b584b70a8a) (w 0x2d1e005899d0dc2 0x1356391870b09a9 0x182c2f584351705 0xc6c26a8735168e)))))) (q (q (q (q (q (w 0x2f442a281d309ce 0x111429d827715fa 0x394456842106d6 0x1e0c25b86e11356) (w 0x272c41944358016 0x1c2c5b683f10b6a 0xf2c07282970e46 0x1b8461c81cb03a6)) (q (w 0x1cc44ce86b089ab 0x12dc45689ab09aa 0x1b84072836b0016 0x272e4c186b689ab) (w 0x108421480cf0e69 0x1354396800b0d62 0x1b84072836b08a6 0x3f40808b36819f))) (q (q (w 0x1cc445e86e095fb 0x2ce43824b37819e 0xfbc34e80fd166e 0x1cc437080e5116e) (w 0x1354396800b019e 0x13562608b4a819f 0x2cde06784350e3a 0x233c38082390c5d)) (q (w 0x10d413b86e10596 0x2c3588b37019e 0x3f40b8868e819f 0x291438244358206) (w 0xc1c18088988d1f 0xacc27487f29133 0x23458d87048fe7 0x2c6e07e81010102)))) (q (q (q (w 0x95412f890f0e09 0x2bf43824b3781fa 0xcac18f807c9673 0xc8c03e4b478586) (w 0x2d1c24285050dfe 0x22c40074b4781e2 0x7bc3708051168e 0x1c640bb8435099e)) (q (w 0x5c407e8103019e 0x1cc459b800b0a76 0x95412f868e83df 0x340a347c0fd0202) (w 0x17dc0f783c10822 0x119a59bc0cf0e32 0x18bc07785870822 0x308413b800f0842))) (q (q (w 0x1cd438a8ad11316 0x75c0f783c1166e 0x1cc421a84cf0d36 0x1adc06787190a76) (w 0x2e9a0f7c00b09aa 0x101c4088a53017a 0xf042fe8b9b08ee 0x1c640f78407881e)) (q (w 0x349c0074477819e 0x1c440df86b089ab 0x7be0f7800b08ee 0x2221ac4a90869) (w 0xe1c1c883b31a9a 0x2dd45218cca8013 0x1c741628b4b094e 0xeec4c183bd0842))))) (q (q (q (q (w 0x12c0528c970012 0x3fc11a869b03ae 0x80c38581770206 0x22c400780f10822) (w 0x26c10f825515fa 0x14ec21a80010d3a 0x1c544ce80fd0202 0x2c37081ef0f06)) (q (w 0xa92081c0cf0e32 0x55c5a586b71686 0x4fc1b0830d06ee 0x14ec317823d01a6) (w 0x32c02f80c50ba2 0x22c4007841101e2 0x5f40b8827504be 0x1b2437080cf0e32))) (q (q (w 0x1e0c4ce87310206 0x9020abc00b03de 0x16e41de83cb09d2 0x15ac2b8880d0b76) (w 0x97c2e887230e16 0x40c364899d0e62 0x33c00581ef0f06 0x2340ab869c82fb)) (q (w 0xa240be820d0102 0x267439886e104be 0x7bc3c181030d92 0x18c41fb41578016) (w 0x34c20bec68b011a 0x7ec564870117f2 0x15c429d8177086a 0x16e4274817d041a)))) (q (q (q (w 0x215c39188410b32 0x1c2c06781570e6a 0x267439886e104be 0x7bc3c181030d92) (w 0x347c45a40cf8016 0x1bfc68c85b88207 0x33c358415789ce 0xfac2dd40cf8016)) (q (w 0x5de2758b051066 0x1fca0f7c3e51355 0x22c30d41fb87e6 0x10441d64241810a) (w 0x127c0de8536854b 0x10d626081bd8946 0xaa4157853b10f9 0x161e35f869a88ef))) (q (q (w 0x1ada35fc08112c5 0xaa425684bb0b0e 0xbfc23b4587819e 0x88423bc4cf019e) (w 0x80c032869d0476 0xbfc1828a0f0b0e 0x302211dc0cf0616 0x16042f185af02f2)) (q (w 0x8dc0fe859114aa 0x25922c8c2af0912 0x2c342c886b7046e 0xaa4156823b0782) (w 0x276a2c8c0cf0616 0x28fc4858179130e 0xaac0fe82370136 0x2a0435b471d819e)))))))) (q (q (q (q (q (q (w 0x16445e9836b0e3a 0xc1450786b90096 0x161c067830b05fe 0x1ae22c8c23b0d36) (w 0x283c38ec2cb119e 0x33c18582ff060a 0x5e41268c088fe7 0x7f421f8a8292c7)) (q (w 0x258c2d785f711d6 0x1a6c35b87f317a6 0xc2c2c889ff0476 0x160411b830505fe) (w 0xabc06782ad03fa 0x8ec1448b068477 0xdac54b85448b23 0x2f4c2c884348fe7))) (q (q (w 0x14ec11d8a710fe6 0x161c15582a9055e 0x33c18282ff0616 0x12140cc89548477) (w 0x13044e544358346 0xaa4157853b10fa 0xc1450781bf0712 0x161e067830b05fe)) (q (w 0x16465e983c11619 0x17bc51a84210ff1 0x14ec56c86a10b46 0x8ec23b80d50d6e) (w 0xc2c17f8305141e 0xc2c23b8591019e 0xab417f83050552 0x11de2c3869d019e)))) (q (q (q (w 0xab415483c10549 0xa962c3869d019e 0x161e260871d0d6d 0xabc29d85b110fa) (w 0x283c1528bd30552 0xc1417f84770d36 0x2aca2c8c0cf0616 0x2f4c2c8869f0b0e)) (q (w 0x8ec23b869b054a 0xc1450782a9055e 0x8ee067830b05fe 0x2f4c1e381ef0759) (w 0x434e82ad0552 0xbfc1828a0f096e 0x8ec3c180cf0616 0x25d430942a58d72))) (q (q (w 0x834108856b020a 0x20404d86c904be 0xaa415784110766 0x12dc000869d055a) (w 0xc14507899d0d3e 0x1e0c067830b05fe 0xee211dc2a50476 0x113a152c38f17e2)) (q (w 0xef223bc36b0846 0x12fc57345878ad2 0x48c21989d90906 0x1f622c8c4730582) (w 0x143c4af471d8976 0x20c30847f38f4a 0x25562fb8d0291d7 0x85c10989350d41))))) (q (q (q (q (w 0x24143504213842a 0x258e0eb814a842f 0x1152488c9110fb9 0x272e1b1897587e2) (w 0x5bc0c9819d01ed 0x1d9c109821681ef 0x180448841938fc2 0x132c4b187dc8427)) (q (w 0x4141098b290952 0x1bf43a7804b0e9e 0x85e12f83d28427 0x24461f2841d0fc6) (w 0x20446e4963820a 0x294e29188dc9487 0x1d3c10987bb0096 0x262252ac7e10dfa))) (q (q (w 0x24b436e4989805a 0xe9c12f80cb01d6 0xeba1d3c6fd0e9e 0x1f8c44b83a71486) (w 0x29543ee871f0996 0x4940cc819b0096 0x1d3c10189631312 0x1f8410987bb0dfa)) (q (w 0x84c52187ba874f 0x225e3a786fd0096 0x148c3ee84cb01ed 0x2ef207bc04b11ba) (w 0x3dc2c2847f1222 0x67437e810514de 0xe8e25a83a28b0b 0x2cc69a49638dfa)))) (q (q (q (w 0x258c3e3801d1313 0x258e3dd85b10c0e 0x1eec4b18a531201 0x1f724b1c6fd0096) (w 0x7446e85231312 0xaec064896301ee 0xac41d4847b08ea 0x4940cc819b0b0a)) (q (w 0x1eb410987bb0406 0x1d3c37e804b112e 0x24b450e86dc8193 0xe4c23f84f5001a) (w 0xb0437e83b3177a 0x148c3ee89110996 0x12c3dd88dd04be 0x294c3ee40f78dfa))) (q (q (w 0x1f8c20e871f0096 0x324010802501ee 0x225c10987bb0406 0x3263a786fd020a) (w 0x3de03e834d00e5 0x66626584f508fd 0x3263f080c9074d 0xefa0cdc1d71869)) (q (w 0x46c3504213884e 0x3263ce81930192 0x64e3b381190e9d 0xd3620d84090019) (w 0xa721d3c40d1a09 0x2d4a1d4c1910312 0x20341de833b0796 0x414625447581ca)))))) (q (q (q (q (q (w 0x1d9c09186a088f7 0x13bc351861903ee 0xc543e545238faa 0x75c0e385230632) (w 0x148e06484bd08f6 0x148c2c2c1cd1895 0x148e0648105097a 0x5b223ac57108e9)) (q (w 0xea414e82970352 0x7dc1e9831b08ea 0x1d3c08c876704be 0x1f8c08287d50a46) (w 0x3243d6879d00fe 0x193c4b0864c88eb 0x11ea291c1c70526 0x1d3c291864d897a))) (q (q (w 0x9643b3809b1006 0x16e4309825504c2 0x1f8c3ea856b08ea 0x3243d6879d00fe) (w 0x12f423d874e88eb 0x45c350447b8e9e 0x2bc43b3847b022f 0x1fc3f1810508ea)) (q (w 0x11ee06487ad0f3a 0x64a291c4bd1895 0x1f8c082847515e2 0x3243d6879d00fe) (w 0x241c49e41939252 0x1a82406c1fd147e 0xe0440682151a5e 0x45c3a781d70fba)))) (q (q (q (w 0x3843dd86dd0822 0x1cd40c980df01ca 0x11d4578876708f6 0x1eb403f87e3020a) (w 0x32a064c79d0192 0x1bf208bc0c30492 0xc4415c40c98192 0xdd430084628327)) (q (w 0x11d61588afe8493 0xeba23dc47315e9 0xb04549480d8812 0x6140c18210912f) (w 0xb6623982d89223 0x1cae1f7872b08a9 0x25861bd837519e1 0x258e1be83770009))) (q (q (w 0x348a4c4c0650ea9 0x56e2f7815b0512 0xa0455c8d23198d 0x56c40c876b09fe) (w 0x17bc2e887050b06 0x56e3b2898f0eca 0x2b6440cc0d50eb5 0x56c3b38a770ec2)) (q (w 0x107451e4a1d8eca 0x1d9c56c87610bf6 0x20643b2898f02b6 0x206650e82390eca) (w 0x1d5a50ec3790009 0xdec00248199032 0x33943624a4386ea 0x108447b846312c6))))) (q (q (q (q (w 0x103c53387611842 0x1d9c3ab898f0782 0x1d643b285fd02b6 0x3543ab415b9032) (w 0x56e3b2815b0eb6 0x11a240ccabf0eb5 0x26243ab4a5396b6 0x27c3ad49898782)) (q (w 0xf841274a55895a 0x299e256875a849f 0x153a538c0b301b9 0x257a0e7c4bb039e) (w 0x40c2e24a818a0e 0x2a5e05880c09507 0x2ace5a484f50d09 0x2ae6020803b11b1))) (q (q (w 0x1d641f2835b08a9 0x328a564c75916ee 0x25843b04af5916a 0x1d524b0cac9096e) (w 0x2b263ab80010822 0x123f8c7f10bd9 0x10443ac4afd95ba 0x2b264b08ac8960f)) (q (w 0x102457ec28915f9 0xc8429d8ac90c16 0x43aa8b1f0b06 0x2872564c9610eae) (w 0x115407386c506c2 0x1d5419083e506b6 0x1d844b087570002 0x10045214a1d9592)))) (q (q (q (w 0x2c3450e8758961b 0x43aa8ac90ec2 0x2c1a50ec9610eae 0x1d5450e87670b1a) (w 0xd6c4b087570002 0x262c40c458d87ca 0x258c3b086c503b6 0x1d8c22d845f1486)) (q (w 0x1d6222dc4050b1a 0x117c1908afd080a 0xc863ac845b0ece 0xf941ad8c890dc9) (w 0x29742de43218642 0x117e335865e88b7 0x34ba2c6c76f0ead 0x15442e5481984aa))) (q (q (w 0x18c19845cb8b9a 0xadc00b839e8b9b 0xacc48d4017821e 0x146628c85dc9237) (w 0xd742ec833d05d1 0xcc16b49618856 0x119a16bc2e905e2 0x138250ec46b0642)) (q (w 0x2643644a438822 0x6c46508c1e94bb 0x2b262cc85dd12be 0x341a448c4091121) (w 0xafd8812 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,69827377356839),(2,981897982156111924),(4,2453371917007812693186480567926230207856549892),(6,119860593524869),(7,9664757776),(11,10773281390098171396133),(12,89620130758708),(14,9187550532977523703905),(24,1324083581899038729),(30,468400752277372935),(31,238713322386694149),(33,18777495598732707489532599266479063046),(34,22541666254865),(38,77380587593326034985533609),(42,990895282853150733),(48,9335092931772841107481),(50,761165517469425716),(51,5476443726140886613743508215889926),(55,38387527302855832113790980),(63,139102516093015),(72,1035947774888738918),(73,2535563671855190409825249164050436),(74,382828510462550021),(79,1153058409308160169),(85,140203706269883),(91,77380587638373575728373922),(100,139649050722388),(103,1335409),(104,122610311659660),(106,139103724535895),(107,563003285842878496),(109,936853735585448072),(116,1824010627857973264),(121,15089819494550180372486),(122,1148554810352263394),(123,7637744768020833730696),(124,140754468946125),(125,62870636630570120693031052),(129,1153045214430552224),(134,1315075283132653572),(135,1315079681447600132),(139,76170444013856571874508940),(146,810742502202318980),(148,9445872504003532390573),(152,1324083581899038726),(153,12617949353),(158,126455515512999),(160,9408965508355497230498),(166,563017029469773901),(168,468430991934406694),(169,91816201085015),(170,311994441502579288907440308268),(171,623994324093756107126853312634),(172,815249400700108948),(173,136901278269492),(177,1117016417478754424),(181,132504305901737),(182,4649056922773817245740),(186,8523726907),(187,170159961016954809447304348015367813546030),(189,495453140528382039),(190,8214690355266556165292223898001429),(191,102266259734690),(197,10773344424549230477316),(201,1459212464192790532),(203,9445818464106941382829),(204,1121528813534683332),(205,563012079989465129),(209,1067474069577007252),(218,860289795288826018),(219,594274089346039146732810502280),(221,71939609680750470910828710),(222,76775645027646455489872070),(223,16979255381),(231,508966136889843753),(232,32988368936977),(236,74962256009929256201429009),(247,121503618965529),(248,131953274978448),(249,92368641335345),(253,68727060734029),(258,7674732831760427630725),(263,29139474219027),(265,53332153065542),(267,68725651185700),(268,103366442524836),(272,139102516609205),(277,1144006670839177256),(278,1148557009912299708),(280,77380661434356521609183406),(285,1081457),(288,14942245541958624911366),(289,2576128490155799620174094440710188),(292,75264524615086170844102863),(295,124259042549915),(296,1827015),(297,9224389966931546308795),(306,468430990323638319),(309,1139543211977121961),(318,20771337609743961784381291635606388761),(319,12819202210),(320,140200551743650),(321,1148517422460141730),(323,990909030104408212),(332,1819524075560099884),(335,1081411),(338,563009333156831302),(340,13221773444),(341,13355991172),(342,14161297540),(343,1859716),(348,1459212463857246212),(353,116561924366468),(362,495453140528324615),(363,98531291680774055686422596),(364,1121527164670107774),(365,1884359),(369,626470505961059945455115870368),(379,139103120875733),(381,15053020595190753755202),(383,13758644356),(385,140754603163873),(386,13892862084),(388,69827377856572),(389,14698168452),(390,119860593524899),(393,57180846399558),(400,121510062096436),(415,38387453479846891496267846),(417,1842030525603495980),(418,69826572378191),(422,121510330744965),(424,1958087),(427,131957436235919),(432,17114554581),(436,563003284902903825),(438,468427692124086289),(440,131948576833633),(441,117110136283160),(454,50583239294995),(458,14631469267),(465,463918594938707993),(467,77380144799408472895103136),(468,7315234848),(469,77078356178960822121545823),(475,1139509668617052184),(487,441403896880578610),(488,52232909922324),(489,563000534983155748),(492,1139512421825306709),(494,1144052860663341242),(496,14228807835),(509,170158797597617918186886011465999340421166),(510,307041169708493863709275947074),(515,139104932864213),(517,1892521),(527,279808000370424893023302664236),(537,1062973771169046661),(538,8338919220998489505940),(557,8560172045896539406396),(559,14647183215071488213062),(568,89618654298214),(570,1044903837657636884),(571,508960090381574231),(572,238718270792957957),(573,136904701411492),(574,140754468642997),(589,508933148923707417),(590,495453140528291910),(594,8560329672983143260247),(612,1121523312151003272),(618,79173695774740),(621,66527634972742),(623,140203303690415),(624,120960776315013),(625,631425591512845717163984273598),(626,554003234286264358),(630,990912329042010260),(631,1639371844329504812),(632,1639378441399271468),(642,1135039063399170220),(652,110621398517234025747955790),(653,13503584177088541343790),(654,1139547611097522392),(657,544961945942655001),(659,1148557009375174818),(660,633902376145346312360340152390),(665,4464607518428148318249),(666,1080995317645164718),(667,1144046262788145326),(668,1144045712428351662),(673,802219301633189160023335944241),(676,34156139369251540314693640),(677,53330340872217),(686,53330340814865),(687,21103786607841244490623569241309560876),(689,77380144830941916288377008),(697,1085495069048955078),(701,9445881522748665733282),(706,468399103009914905),(707,8255103046),(708,508950742921715737),(710,126455917371444),(712,76170849990862574783201413),(714,1153058408301527209),(727,1144052860663316666),(737,14905541230839514701856),(738,136905171460294),(741,9335178533711067709628),(742,8707854109071898083461),(745,8892393620046341374120),(746,1139547611097366716),(753,1157563659545428159),(770,17614197983535865760865219207527497748),(772,56631157776391),(774,1751936540138848260),(775,572010485164728352),(776,1769950938648330244),(777,68727664902197),(778,77380661434357071498453024),(779,38387896282777701094899756),(780,1751958533056086060),(781,1823994134176776196),(782,1842008532686258180),(783,81919790981188),(784,490925348289396781),(786,9335043388883439091857),(787,990910679573217461),(788,3219739),(790,4787208281858330549579497157853352),(791,12752191651),(792,8523571287),(793,1080933736537448515),(795,3219749),(796,3252517),(797,1576329145255452749),(799,3350821),(801,32038674249289998237229062),(802,9335174030110903410785),(803,981897982156013608),(804,136351589900408),(805,1769972931565568044),(806,743160462191173657),(807,1783483730447679532),(808,12147925016),(809,1819512527466643500),(810,8486511172590022500448),(812,14352044320389790793794),(813,14499618272979467206722),(814,436895898468458528),(815,11953958580309893677126),(816,37480722275684918933962796),(817,103366241099940),(818,17614380554937997909390970015904743490),(819,508967238280994857),(821,3252549),(822,3318085),(824,14462706768234515324934),(825,3318087),(826,14942340130748496445506),(827,26643054691),(828,4612122915425703338009),(829,1842034377115516977),(830,9335137995813507465384),(831,9150598490336890331256),(832,2271892347914856037619194541916176),(833,2535603291981519605144082547425326),(834,132506990731460),(836,2515298597341762042045660530327618),(837,3318109),(839,117108928127037),(840,1580799754298769412),(841,9482761497890326970464),(842,3318111),(843,1081451),(845,11275370536),(846,14228160596),(847,16912515196),(848,17046732926),(850,16107208816),(856,1081430),(859,15436120166),(860,1081368),(861,15033466976),(863,972894630654484501),(864,136897586765848),(868,12080676916),(874,18610530701354691351287750754771795977),(879,8560172024453847810101),(884,65289853454961072554352700),(890,468430992672546863),(895,138554573168781),(897,5704802357),(899,6308945939),(900,2150098844208105591415719610859524),(902,2150098844208105591415721020260358),(903,99517144924293),(905,9445872495206566863053),(907,1013422626436186257),(909,15053034108739421585474),(910,1117024657037140009),(911,9335174030110164943016),(912,37480722203628425615786028),(914,1117012568181407864),(915,127558852821161),(917,563003285440143392),(919,67706487298305050144047129),(921,1076422440328634416),(925,104465954127911),(931,563017030140862524),(937,9445818464106941522125),(943,4612235519711716900941),(949,1153061709319733421),(951,1035926876180766772),(953,13355376725),(955,1787980734951604228),(956,14647097636781151133702),(957,8855473082259450224692),(959,117110136447109),(961,16644079736),(963,139104395993269),(965,1080990362527146008),(970,22541666254855),(978,508963938873499696),(985,17114833121),(991,626473225859204689792445423649),(997,468418346275381273),(999,20605184110272963916698432820180697120),(1001,1139548160853287093),(1003,572025878461669447),(1010,56631157776466),(1011,1139548160517644476),(1012,46732801212441),(1013,846777897163497605),(1014,69827377741886),(1015,140204511453359),(1016,631424986754742959875395158170),(1017,4686036006805034360880),(1018,31434026881047496004640776),(1019,382838957635182617),(1020,6912983127),(1021,923346238124015764),(1022,990912327162527892),(1023,14905541226988136898592),(1024,572024230469492798),(1025,103366241099924),(1026,1153060609606951132),(1027,8302025743848468381841),(1028,2147688465),(1029,1013432525396541492),(1030,986407079945846932),(1031,1130524467246309524),(1032,9445872513349314060436),(1033,1639371844329447468),(1034,109407715909714),(1035,1148557009912430812),(1036,8117526747123494723645),(1037,262472306053458114634320543810),(1038,140204444541135),(1039,77380661380308377741394082),(1040,4464621033075656753200),(1041,1139543212446990532),(1042,1117013668364198008),(1043,3837386685927398170694),(1044,140204713058466),(1045,8892168410377152118929),(1046,2875675),(1047,5132068656567198261872026636910624),(1048,572010484829118496),(1049,262470492037476332793191841836),(1050,9408924976506190790818),(1051,1153060609002676412),(1052,47834460618772),(1053,139100570427540),(1054,1035920281392979992),(1055,66498742345056558267899988),(1056,14905541237437054664757),(1057,9335052421375286984858),(1058,382843355748802580),(1059,572019281996005438),(1060,1153060609606820021),(1061,132507192058055),(1062,563012079385387040),(1063,62126568054816),(1064,127558516768877),(1065,6493974569610265034885),(1066,121504424476732),(1067,69827377725500),(1068,127558517137613),(1069,8855482114753982767310),(1070,9445746397716005126289),(1071,69827377725493),(1072,1117016417612955768),(1073,1135026966690889852),(1074,13540387581146570522690),(1075,2271904730338006202848682145497134),(1076,572010484829143110),(1077,238708374114467845),(1078,108308875313222),(1079,140204511707358),(1080,15570935971),(1081,1148557009912447198),(1082,9664012297),(1083,2150190453584585897409895756611588),(1084,1085495069049110694),(1085,262470492258846274375257702404),(1086,9298240004618700030148),(1087,1139514621721690274),(1088,1067415241073754160),(1089,76171182117836391251017861),(1090,959382182504931349),(1091,563017031214342189),(1092,9335137992517053178016),(1093,11990861078954968186946),(1094,101167217803412),(1095,8855446054064213532768),(1096,1126021967331893458),(1097,1116971880478351369),(1098,139100905914530),(1099,7859051647112750104709),(1100,140202431127715),(1101,130300517498972),(1102,137454121795771),(1103,1148555905367113890),(1104,8892168410377017901201),(1105,69827377856604),(1106,62128917299292),(1107,4649079464411789738028),(1108,311992929939422362203222278210),(1109,1153058409375596756),(1110,62128917299232),(1111,62126433837088),(1112,62126433706001),(1113,572010485164728345),(1114,1687751),(1115,62128917282848),(1116,633898146676441616215547707565),(1117,53330475188249),(1118,563003283896442905),(1119,563003286044188704),(1120,68723033899040),(1121,563003283292422169),(1122,468400752277372953),(1123,126455112474729),(1124,69825498636358),(1125,572025877991931983),(1126,508960088904769544),(1127,508960088904769561),(1128,7674638263316085088398),(1129,68727664943149),(1130,495453140528324678),(1131,563000534983155732),(1132,1787965337157812228),(1133,68726724927508),(1134,53327991832584),(1135,72845455256526777146785932),(1136,572019281593294873),(1137,563017029805252677),(1138,277331515939624790701357154348),(1139,1044959372659425413),(1140,468418346409599001),(1141,118779396986059571631013892),(1142,136901345706132),(1143,563000536660877337),(1144,54407860551667615931891737),(1145,563003285439946777),(1146,66528037576771),(1147,9445872500154973249752),(1148,14610298737421724516418),(1149,103915996954786),(1150,68725651431484),(1151,563000536661000252),(1152,1157562001888608368),(1153,1153060607929049209),(1154,136901815607429),(1155,11275640969),(1156,62126567981073),(1157,828761849185280148),(1158,382835108740366361),(1159,136901815607460),(1160,29140346839060),(1161,92368640614409),(1162,1080990361923018837),(1163,108311895253074),(1164,69825297104947),(1165,53332018872397),(1166,1121523865598197944),(1167,1144040757646008425),(1168,3837386660635610390535),(1169,1148555359906652350),(1170,130300517498933),(1171,1148550411231920273),(1172,2751725593),(1173,6509895705),(1174,32988100501521),(1175,6509764628),(1176,563003285440167968),(1177,66498779337643682792120370),(1178,828761849185075333),(1179,140754200363189),(1180,77380403053828803833528465),(1181,508963937195270152),(1182,8892267488468502978696),(1183,572024230469492830),(1184,1121528813870391480),(1185,127558852591782),(1186,136904701427878),(1187,8117414164280642797713),(1188,631419243840446821342454792354),(1189,9445854485204156858464),(1190,1153061709118447806),(1191,4686036006805369921598),(1192,1121524412400402484),(1193,1144046262788087982),(1194,1148554809278431448),(1195,314470321470415540720478142508),(1196,8781695141208057848015),(1197,130857454854319),(1198,554003234286264390),(1199,69827377872990),(1200,4686022491057880162372),(1201,8302016732799110881332),(1202,136904701575352),(1203,1071953480082833553),(1204,8707908162164105093333),(1205,127005942497455),(1206,1139548161390158012),(1207,1148557009174143198),(1208,846777897163235461),(1209,468418896635412488),(1210,563003285104599072),(1211,1315075283132653589),(1212,8707854109071898083473),(1213,131948912369735),(1214,572025879736934494),(1215,132506654916774),(1216,1463706163987136516),(1217,6912925778),(1218,495453140528324646),(1219,131403989008559),(1220,75263934283223921951834164),(1221,572019281995628561),(1222,4686017992406793510960),(1223,139102449467444),(1224,131951059410985),(1225,1017928977191755954),(1226,72846082459336082153635976),(1227,1080961229026295973),(1228,77380661434328480975593634),(1229,140754200436920),(1230,139097080275031),(1231,981900731069595780),(1232,69827377872958),(1233,77380661380303427791585442),(1234,138004548583588),(1235,139104396042404),(1236,9445881505701738938530),(1237,62128917282841),(1238,508963939007627272),(1239,1153061709319749822),(1240,123314603042287727034376258),(1241,9408924944619749523601),(1242,77380661420770947412713542),(1243,4685972947612547407904),(1244,9335047913926496157736),(1245,77077913344508114605703313),(1246,15571148969),(1247,572010485097603104),(1248,633898146602654644319360024744),(1249,1144034165945630846),(1250,1153060606586691772),(1251,16979878009),(1252,62129588469840),(1253,68725986926624),(1254,16912310332),(1255,8707908162161353228429),(1256,8389484636),(1257,68725651243067),(1258,69827176046639),(1259,139104126632022),(1260,103366241058964),(1261,1071983718196265132),(1262,3837206520499544596488),(1263,1130524467044843668),(1264,68725651120160),(1265,8389361723),(1266,468430992672809039),(1267,468396903785332761),(1268,8523702366),(1269,8523595835),(1270,572024229395554336),(1271,69827377455136),(1272,468427692862652424),(1273,1613989),(1274,22542136057876),(1275,631425591586668718407550746814),(1276,69826370846779),(1277,6509764616),(1278,8892262985418631422092),(1279,1139530566720929996),(1280,2751668244),(1281,68725651497020),(1282,124809201172684),(1283,1819512527466668073),(1284,508963388580823108),(1285,69822209974304),(1286,1085495069049110703),(1287,119860593524822),(1288,1148548762098712766),(1289,68725584339012),(1290,131952670613609),(1291,77380661420846272550281435),(1292,7674638256168252850309),(1293,1148554259388268664),(1294,77379554490087313092378676),(1295,2147688453),(1296,68722496970784),(1297,77380661366798129219485894),(1298,9445881516150320627874),(1299,122408425186410819356295234),(1300,1148557009912430780),(1301,8560307184677793996933),(1302,563003282755493913),(1303,9408965499558397796542),(1304,72845455265533976401526924),(1305,2576175536713622981926657091674158),(1306,77380661420845722727334094),(1307,8117490733720645304465),(1308,9445881522748665798861),(1309,8892267488468502978700),(1310,9445872513350387859624),(1311,7859141737249454276770),(1312,1148554810352271576),(1313,123709555384453),(1314,959370086871089316),(1315,2990405),(1316,468430992672677956),(1317,6979977283),(1318,1139543212043870372),(1319,9408961004756541432034),(1320,1144052860663316671),(1321,633893310382759229058416877628),(1322,633900562535598271388835455028),(1323,9335178533710866424028),(1324,122601385640006),(1325,498194322785074921205992951625526486351942),(1326,117110069174324),(1327,62129319985231),(1328,121510263562405),(1329,7674638263316085088392),(1330,648575524167557156),(1331,1035926877925875764),(1332,9445872513349314060476),(1333,140204444623032),(1334,1035920279111114792),(1335,136905037242564),(1336,999919526551486606),(1337,6457112614906776092808),(1338,959367887847833733),(1339,139104932995256),(1340,136905171460193),(1341,1080967826297438376),(1342,262471701406067351385574752260),(1343,14610384314611676856352),(1344,131400163369054),(1345,77380440005868694546383008),(1346,101167217918085),(1347,126455716839591),(1348,56631157809239),(1349,508963937195335697),(1350,563012082338471968),(1351,92365486620705),(1352,137454457340082),(1353,7231862348606625349765),(1354,68725986992195),(1355,846779545021481100),(1356,6912925715),(1357,140754200436905),(1358,1035920279580893224),(1359,69825498636355),(1360,3136216737647807332357),(1361,712771),(1362,9445881516150522241214),(1363,544974042382540808),(1364,8120721449),(1365,75264524619575474135564420),(1366,1153061708313141438),(1367,1153061708514320574),(1368,20605326119331164377463208779991875628),(1369,8892371094902989766861),(1370,562979093835259945),(1371,4169459613796068098093),(1372,1787965337627672585),(1373,1076417492459208774),(1374,1121528813870391512),(1375,140754200355032),(1376,9445746397715736666272),(1377,72846340682231216505757705),(1378,139104395993276),(1379,1139543212446990500),(1380,2576175536713586101950408737439805),(1381,6308945987),(1382,1153061707239252143),(1383,15089733919008555704326),(1384,572025879736934462),(1385,9445881507354093682848),(1386,140203907670241),(1387,77380403053828803833528480),(1388,572019281996030039),(1389,6979870728),(1390,1153061706366836926),(1391,69827377520690),(1392,9187307307807158878372),(1393,1013431976446263501),(1394,62129789796369),(1395,1135039063399170237),(1396,1121523315305283753),(1397,508967238012370985),(1398,1153060607928680610),(1399,123153825849411),(1400,68723033915428),(1401,8892253978219376681096),(1402,140203907670222),(1403,616564265785070670788873166935),(1404,122602056712224),(1405,68726725247029),(1406,986405427121127564),(1407,1044942874078519316),(1408,32989308690452),(1409,53330340872209),(1410,37783470270965980770877486),(1412,69825901322327),(1413,1139533859148005463),(1415,1148557009039925468),(1416,1148557009039925461),(1417,98967322140813),(1418,127558852591779),(1419,67),(1420,12148088980),(1421,1139500321626857493),(1422,981901280825409620),(1423,139100301500468),(1424,544757998046166471821327204422),(1425,5839167558),(1426,1148557008368713906),(1427,9408924972660920205478),(1428,1153058409375604949),(1429,8707908162161353261224),(1430,1035926878462746676),(1431,311992929976338370547801489474),(1432,88859885128367218314510342),(1433,1153045214564942032),(1434,4612235519711314026566),(1436,117110337724468),(1437,123709890871459),(1438,563003285440069692),(1439,119860593524760),(1440,1013431976446238865),(1441,131956831363177),(1442,9445881522748464136354),(1444,119861063303365),(1445,15571148963),(1446,563017029805056045),(1447,1017926228882333860),(1448,563000534513369133),(1449,76771438557433324471173196),(1450,1319612968828518444),(1451,140204713058535),(1452,69825498636373),(1454,950360688592978068),(1455,2150175607069896720337864199553028),(1456,954875284410507429),(1457,14965989458),(1458,51133398310982),(1459,269902968640626434002379194434),(1460,17181909161),(1461,1139538264241643693),(1463,77379554490089513927573649),(1464,9335178463333262827537),(1465,490949539357368390),(1468,1148554810352271544),(1469,1044959372592316565),(1470,1148554809748234424),(1471,572025879535558743),(1472,563003285574426644),(1473,15839592611),(1474,127558852821158),(1475,1044924732271468604),(1476,139104932864169),(1477,88255421988844984502124548),(1478,1139534964297597092),(1479,77380403053827703516528760),(1480,140204713058492),(1481,139104395755683),(1482,29140078297108),(1483,1121523865597845589),(1484,81917643235364),(1488,69822142816288),(1489,4169428084752130580505),(1491,9445746396616225054880),(1492,62126568210477),(1494,9445818456959444689056),(1495,508963937866604583),(1497,68727664771117),(1498,69826371084375),(1499,2576128491667288936085707345477676),(1500,1013429776952729733),(1501,508966138500743209),(1502,1022438075987951764),(1503,53332622811168),(1504,2150175605558518084890695901233196),(1505,16711876777),(1506,139104932995241),(1507,12876304794493026664514),(1508,468430992672342023),(1510,15973802153),(1511,163426221028544491710826299398),(1513,1008926177124515936),(1514,131956831232041),(1515,139099563647088),(1517,508967238012370989),(1519,262472305979671137239970709570),(1520,1062977068563013765),(1521,4686022496006420889679),(1522,51682885648463),(1523,69824827506767),(1524,119687567288493311217205314),(1525,906210496653181138926179958844),(1527,8117526774614708363397),(1528,68726725271643),(1530,1010196855158174857030877593632),(1531,1071983720075411495),(1532,572019282063188055),(1533,2535563671855448907461402672087084),(1535,468427692728123400),(1536,46732801286169),(1537,9150593987837043556500),(1538,309519165997544756919495245870),(1539,495453140528324659),(1540,8486358059002610696360),(1542,382843355748802585),(1543,68726724976693),(1544,68725584339004),(1545,77380403053827704254791840),(1548,116561924366485),(1549,108307734503444),(1552,572019281996005463),(1554,9445746397715535364256),(1555,4169432591649823129647),(1556,109413554995349),(1557,554003234286264407),(1559,62126568210473),(1560,14905541226988136923168),(1561,53332018634777),(1562,68723637919792),(1564,53330475089945),(1565,69825901371479),(1566,68723033800724),(1568,68726725238869),(1569,95669055668379),(1570,25389988159855548705161222),(1571,67623992074276),(1572,14647106646730057334788),(1573,468400752277356569),(1574,3837386685927330750489),(1575,743151116342337544),(1577,563003286044237904),(1579,17614096554156082120614521895129235460),(1580,68723436593188),(1581,572024229798330447),(1582,572024229798355023),(1583,2147688455),(1585,204817),(1586,14647012061239996260373),(1587,33853944816841031409844268),(1588,21104029996758301810114578389641216060),(1589,126451958226968),(1590,1819512527668027438),(1591,68726724984891),(1593,8389484597),(1594,1315111018065862660),(1595,122105418752059091603234853),(1596,124807321944230),(1598,572024230469156911),(1599,508966138500743185),(1602,9445849982156836405333),(1604,53332488618009),(1605,47834460495897),(1607,722988416932649641539545645060),(1609,5922721114836959459402475278508036),(1610,8389492795),(1611,468400752277233669),(1612,1837537923642941517),(1613,29140078370836),(1614,4021858607171692167176),(1617,140203907670214),(1618,16912310325),(1620,119688268305299409180672066),(1621,77380144799411771899764896),(1622,140204713058526),(1623,1080962874132307989),(1626,6494042131851214160008),(1627,311992929976338372197068931138),(1628,468422194566078471),(1630,619027450555899340452879679642),(1632,810740847498289204),(1633,9408979012007554154658),(1634,77380661434362018630697122),(1638,1144046262251012265),(1639,4685981958661636636759),(1640,69827176136751),(1641,136905372737705),(1642,563003285574426692),(1643,572019282331631663),(1644,508966138500735024),(1645,623994323909180582197724250245),(1646,842272648067317908),(1647,1148555356684542047),(1648,4686035998007800537113),(1649,6912925781),(1650,69826572509201),(1651,9445872500154771898528),(1652,76171182117836391183908996),(1654,9408956494009484279928),(1657,1076417492459208791),(1659,8892344070006422151300),(1660,136904701657257),(1661,140203773452487),(1662,16711999657),(1663,4169450606598088532001),(1664,8818588629355476672678),(1665,1153061707440685272),(1668,262474421489161483201370275844),(1669,9408979015306290307234),(1670,572019281995980887),(1672,127558852821167),(1674,62126433869856),(1675,69823583609511752160895124),(1678,17593863929873),(1680,495453140528185395),(1681,1153061709319626942),(1682,122602459422802),(1683,1677885457),(1684,21103786607833989681097576131319635972),(1687,8117526762517664243845),(1692,1013395138041413765),(1693,557139514502124644365111459973),(1694,8707908162161353302184),(1696,314473646016437503046470615084),(1697,140204712927420),(1698,76473819441645366543745186),(1699,1139534964834541732),(1701,508967237542346793),(1703,9408843893572164190248),(1705,4685981960860659482665),(1706,9335043386133720473733),(1708,22542136057863),(1709,53329065615380),(1710,62129789739049),(1711,1121523308392357929),(1714,2150158270771006118239079124811820),(1715,1044962118485688452),(1718,68010121088617062100770900),(1721,544997684701659216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610774 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c50c8a3b1055 0x2c1e0c2829a9057 0xbb2586c0e31011 0x28d259bc2ef0326) (w 0x2ae40534a358b52 0x28e62f88a38968f 0x5025adc5a31989 0xcac1614141906a)) (q (w 0x2244754027804e 0xcd619a8826906b 0x6d612381950369 0x91e469856b1569) (w 0x73430881090a45 0xb1c28c86170d5a 0x12c25e82ed1972 0x5242838bf68213))) (q (q (w 0x29230bc1d715d6 0x291c0c948279226 0x23ae00d818f1026 0xd3e45a834f145d) (w 0x16e15e805b0661 0xbd61ff82f507f1 0xfe63c2807f0ed1 0x47c24081a1043d)) (q (w 0x48c5bd89348343 0xaac18281bc87ff 0x28be0fe847307fe 0x87c0bf83951325) (w 0x22d45bd84f7060e 0x1ac24c9c1230902 0xf6611a869d07b2 0x3f406789a70e51)))) (q (q (q (w 0x1a845bf86ba948f 0x7f423983ff0d62 0x2dd625e800096db 0x8d45bf878f0e82) (w 0x1edc67086f896ef 0x20ca5bbcb770f32 0x109421582610e56 0x22fc13c827b0b76)) (q (w 0x1e7c07289a107de 0x1bb43d1878d0eda 0x1f82212c59916ee 0x1eb43a7879d16ea) (w 0x10965b68235084a 0x94a523ca470e61 0x28bc43f817f1a8a 0x2dac13f81fd12d6))) (q (q (w 0x344443f425388e6 0xf640918b7b043e 0x94e0fe847304a6 0x1e6c3d58b590f71) (w 0x109452382530fc6 0x1414134817e87b3 0x2dec15f81a1043e 0x48c4c984830902)) (q (w 0x127c4ad80ff0556 0x10960fe84730942 0xa041f0887f1979 0x94c59285a30a5a) (w 0x10940fe847316d6 0x21f45b0848084a7 0x16041ca83010a0a 0x94c0fe8473113e))))) (q (q (q (q (w 0x6824c9c4250a3e 0x7f4239811f16f6 0x24dc5ba87828343 0xaa40de847f0aa2) (w 0xc1434e86b10d36 0x10942398d670556 0x118a517c1a11326 0x160400683df07b6)) (q (w 0x92c29085510aa6 0x87c1ec83c50a0a 0x12045bd8237057e 0x28bc09183ff0906) (w 0x7f4239817f1326 0x68412984250a0e 0x68409d8d008343 0x2c520d0c42508e6))) (q (q (w 0x68438a87110ee6 0x120c47382a88343 0x128c1148a3e84a7 0x11cc50681fd1096) (w 0x94a1ecc1a11696 0x11cc24f82ab0246 0x1a921efc1a11696 0x109609183ff8476)) (q (w 0x2d2c239825384a6 0x6861ef83d90342 0x1ca21ecc04b154d 0xafc5c643df819e) (w 0x562352c123001a 0x2b9c2424159823e 0x19641c783bc8ee7 0x64c1b2835f0cd2)))) (q (q (q (w 0xf6429188e90036 0x20ec2d7419383ae 0xf7c0fe890b0502 0xe542c08c29049a) (w 0x11cc11988b5060e 0x12fc1ef849903fa 0x3bc03a424d8342 0x7c430580270046)) (q (w 0x2b9c0e185eb090a 0x92c13888fb0b5e 0xaac0918097043e 0xc1c17e825107be) (w 0x94645a834706a6 0xd1e10a82710ee5 0xc1c1ca82510b01 0x7f42398227116a))) (q (q (w 0x126424a84c30982 0x93612681a1097e 0xd1a128c1230555 0x22d417e82ab0582) (w 0x7f423982850466 0x12fc1ef8499049a 0x12fc1ef88fb0342 0x94452243478342)) (q (w 0x68425f83df03fa 0x87a126c347049a 0x2522128c11f04de 0xc1c29b43478b56) (w 0x7f40ac44958b5e 0xecc2c882a882b3 0xf7c2d783dd0602 0x12fc23981fd0b02)))))) (q (q (q (q (q (w 0x48c18243dd8342 0x5e41258537043e 0xf7c253834707ba 0x160412681a1097e) (w 0x87a1a3c47303fa 0x125c4ed824b084a 0x68425f8159068e 0x11cc0fe8581049a)) (q (w 0x283c20c83b2868f 0x276c0bf852f1692 0x16942d3825100fe 0x68425f83df068e) (w 0x11cc0fe8581049a 0x351c2978724868f 0x94432489db02fe 0x7f423985a50b4e))) (q (q (w 0x130412684bf07be 0x16443c142518342 0x5fc29685af0602 0x12fc12683df13b6) (w 0x87a1eec1a10982 0x5641ee824b0c92 0x684260834704a2 0x56623981fd0b02)) (q (w 0xf1c06880ed1849 0x1bfc20d8323076a 0xab2128c60315ce 0x85424282510d4a) (w 0x9461c98b4907be 0x94410f81230559 0x5fc29689870a5e 0x13040fe847313b6)))) (q (q (q (w 0x9340d084bf07be 0x47c5a7425182b2 0xab40918cdc8647 0xf7c0fe815904a2) (w 0xaec19181a1097e 0x27417f415988e6 0x68425f83df02b2 0x1404134825082b3)) (q (w 0x48c2198591043e 0x11cc0ac83ff013a 0x2760d084bf03fa 0x1e9a0acc09707fd) (w 0x12fc25487970002 0xffa128c09d0342 0x6da134c1fd126a 0x22bc06f86cd04da))) (q (q (w 0x121412a80270046 0x139c1ff8123043e 0x141c575854706b6 0x11cc1348229094e) (w 0x404e824d03fa 0x12a426081d903ae 0x6842618251097e 0x130c25480010e7e)) (q (w 0x70450c41b78342 0x87c47d83ff0372 0x49c082835b094e 0x312c30b80df0d96) (w 0x12c05381d90936 0x12a40fe84730dd6 0x93425f83df0982 0x130c04e873d03ae))))) (q (q (q (q (w 0x6de12881b70342 0x70639e80010e7d 0x2040008a010dd9 0x94450086ea84a3) (w 0x12a40db80810382 0x6de04e81a10986 0x15c0b180d11271 0x38407286d90f6e)) (q (w 0x14b43018783115e 0x95425388fb0a5e 0x11cc446821f0452 0x1f6412683df03fa) (w 0x1d2c37c809d097e 0x68426081b70986 0x68426081b70c92 0x204500874a849b))) (q (q (w 0x13040db86f9049a 0x1ea2126c1a10986 0x1304128c799037e 0x276126809d0342) (w 0x68637581bf0dd9 0x52204ec1b70139 0x1ed20dbc8751322 0x11fa126c74115d6)) (q (w 0x1c743a542699692 0x43ab4323942a 0x15721a3c7550ec6 0xcac53743dd84be) (w 0xf2c433432b865e 0x176c0d5853f0682 0x16c44e682950bba 0x215c2cc86130636)))) (q (q (q (w 0xc54419432f84be 0xa7414b85bd0352 0x269a20cc9e113c6 0x1096279868514c2) (w 0x16e45f5831b10c9 0x16ec1e5859910ae 0x26843f683410b32 0xb6626082d88867)) (q (w 0x11c224cc68f1175 0x2172238c0cf0962 0x3c44dd452f8702 0x3c1c08c248a6f) (w 0x37c07085f9087e 0x1a3c24c82970e32 0x11c438a80010e22 0x1ca437089c70e62))) (q (q (w 0x9dc2e8800b019e 0x114c1f48bc08933 0x17b22c8cbbf08a2 0x169e2cb85671576) (w 0x98414a81890b71 0x19d41a284ee8b57 0xc545b9464989b2 0x1922352c3131146)) (q (w 0x1aac4af83b9071e 0x19263298343176e 0x1c763f681b112bd 0x2f5a394c0b101b9) (w 0x2e4c1ef40cf819e 0x26e04d8a5c8ee7 0x29a2408c5fd1021 0x12fc2b9483b8bfa))))))) (q (q (q (q (q (q (w 0x21761c988908ae7 0x198205bc0cf016d 0x26444b40cf89ae 0x21962568cce8cc3) (w 0x1dda109c2c70425 0x12b45fc47779596 0x83e041820e9123 0x29fa41fc0eb107d)) (q (w 0x15042a1489793a2 0x150e4f48ac88a83 0x76220cc9d10831 0xe5c00441d9827e) (w 0x252625887c48013 0x264637d808d0ec9 0x12a40468c1b15fd 0xe6436f49938002))) (q (q (w 0x45a36fc25f0562 0x2cca4ddc6ff0346 0x328a4edc4050872 0x270e4e1800d0556) (w 0x28562fc85a9142d 0x46458c8917090d 0x9542738308922f 0x74248bc133122e)) (q (w 0x12641404a1784c2 0xdd41bd89c2945f 0x12a428f8a15032e 0x5c60b885f90ba2) (w 0x57c0b282250bd1 0x3401185a9086e 0x15941ba837b0586 0x79c27b816b022a)))) (q (q (q (w 0x17e42548171118e 0x5c61ba835882d7 0x5ac2e884710501 0x5ac4d18001072e) (w 0x1744238843f072e 0x2d0a0b5c5f90002 0x5ac2c18323137a 0xffa0b5c0010952)) (q (w 0x268e0598197801a 0x11cc19184a90e4d 0xc8e00085831686 0x1cda4dec4bd0e99) (w 0x13ba4e1c4bd013a 0x24c35588a3169a 0x1664047808701e6 0x20e416f8b228127))) (q (q (w 0x1c9c3a740f38002 0xb361668b2285bf 0x270a522c7270e89 0x3cc0468a478e4e) (w 0x297600084730952 0x5ac23984a905bd 0x291a16fc001097a 0x12a452280f30126)) (q (w 0x12f437384730a76 0x5341c488cb0002 0x297416682df0b32 0x1c9c4de40938646) (w 0x24c00084a908e6 0x31ac0004093837e 0x245c5968c8b0126 0x252446384a90712))))) (q (q (q (q (w 0x4049891f037e 0xf2c2dd409382d6 0xd8c32e40f38b36 0x105c13880ca829b) (w 0x10441e0895482d7 0xb7e1c08a30859b 0xc8e0df807f0f21 0x2e9c23384390121)) (q (w 0x1f0c2fe83c1082e 0x1e840df87910646 0x2f605e883a8cbb 0x17f4389865d1022) (w 0x1e4419187c30782 0x11b232ec7a1037e 0x105c2fe865d017a 0x1e4419187c30782))) (q (q (w 0x1f0c40887a1037e 0x1e840df83230f22 0x197619d87d6817b 0x1acc1c782b50ce9) (w 0xa8428c83bb00de 0xce419b895e8543 0xce65de8482856b 0x1cf228cc11b0582)) (q (w 0x124a359c74d00fe 0x1e6a3ebc1ad0362 0x1d3404f87c519c6 0xf042ca409f8f56) (w 0x34ea04fc74d013e 0x1f122cac0570132 0x1d341e08ae91122 0x17dc3f184450d26)))) (q (q (q (w 0x1f1204fc7ab013e 0x27c3cd8ce319fa 0x1d3411c87ab0e9a 0xcb61968a6e813f) (w 0x384234837d0db5 0x1034431469381be 0x260c3e248118802 0x1eac1c4815b013a)) (q (w 0x1f1241dc3c10f36 0xf043cd87ab19c6 0x218c20a86929197 0x1bec21f83030b52) (w 0x12c40e80a90bee 0x6f2349c6fb013e 0x11cc2608917916a 0x20ec04688cb0d26))) (q (q (w 0x1a4e1e0879b0df6 0x276c43184f51381 0x4fc34986010702 0x11cc2608203013e) (w 0x1282349c83b1196 0x2504290891f8452 0x21f410282c29283 0xbf41bb806b1282)) (q (w 0x1bec07086db0d26 0x232c23984c10782 0x27c02580a901be 0x1e6c41d86fb011a) (w 0x290c34f46938782 0x17dc18146938d26 0x8dc0fe8a849077 0x232c60087649197)))))) (q (q (q (q (q (w 0x27c349879b0d3e 0x4e443c409f8df6 0x27c04987de8d27 0x29c1738b2290f3) (w 0x1ee407287df0002 0x1fc2173c6fb10f2 0xb9a3f8c5a90166 0x8dc1cb891d0996)) (q (w 0x232e43c82e702b6 0x24762d484410bd1 0x1ee437d89911ab5 0x1d34465820310f2) (w 0xb2c46786fa9197 0x1d3417384c10f8a 0x21e43dc88cb0fb6 0x49c4a187c49323))) (q (q (w 0x233c24d82c50596 0x264446587db03ae 0x232e3a688790f72 0x1bea4c8c2370b25) (w 0xe40a448cb9196 0x133c17349bd825a 0x21e45cb4a319196 0xb9e51888cb05ce)) (q (w 0xcec43cc3cb07f9 0x232e04089f48677 0x6b402580170285 0x18f43298a071872) (w 0x1d744f08d590482 0xe241ce80e50ea2 0x263c3aa82e713c6 0x26c44ba40178eae)))) (q (q (q (w 0x2fd4213842305f6 0x1c76214871c8287 0x25d62278cdf0a99 0xbba4c7c56d14b5) (w 0x1abc32d8ab906c6 0x108c4c1898f0d5a 0x1d443ae8429084e 0x1b9454c82cb0962)) (q (w 0xbba4c7c2cb077e 0x1abc32d8ab912e6 0x287232dc51b0d5a 0xac41ec46ad887e) (w 0xe5c1f780168d5f 0x1ab606f86ac802f 0x25ce286812b091d 0x258a4d8c2c713e1))) (q (q (w 0xf04232809b09da 0xaf41da44ed8822 0xb343f6876693e3 0x1cda518c42102b6) (w 0xf045e1884f909e 0x38427686c49487 0x290a276ca311486 0x192276c4ed01be)) (q (w 0x1ab4427823914aa 0xacc1cd46ad8bee 0x98463e8a3317f6 0xd143f68c2f04b2) (w 0x56c3a8875d0b32 0x2f82427c7550712 0x26a4364858b040a 0x207403585311812))))) (q (q (q (q (w 0x151c20a84e7000a 0x17ac4b1850708d2 0x20ec14485790b52 0x37c07086c5087e) (w 0x4fc37287050536 0x1d9c35685f703ae 0x13b43aa84bb109e 0x33f453346ad8dca)) (q (w 0x1d54356873700ca 0x2622032c6e509da 0x33f43ad8bc3095a 0x273c07880fa89db) (w 0x1b141ad84811a7a 0x151c572854d09ce 0x3ee39b84bb03ae 0xb642e285d71029))) (q (q (w 0x11cc26080fb0a0e 0x1d541c484ed00ca 0x17dc55642d98782 0x3ea2e2c06504ee) (w 0xb64276853b0ef6 0x1d9c28385c48d5b 0x1ab627686ad01f6 0x308433384eb176d)) (q (w 0x1d7413d82790ef6 0x1d6c0ad853b0ea2 0x213e2ba883a902b 0x1dec40a84e90ccd) (w 0x19429d884f0ece 0x1d6c276873702b6 0x30142a3466785b2 0x9e41a28c21085a)))) (q (q (q (w 0x261c604481584f6 0x213c2bc883a909f 0x1d4440a87670b8a 0x1d6c25d806504ee) (w 0x13b439b81d705b2 0x199c356858b02b6 0x1dec2e287668ccf 0x14ec16c86670a0e)) (q (w 0x75c3a8881485b3 0x56c2768737095e 0x1d6c29d877b00ca 0x10fc0768a1c80cb) (w 0xb6403287670bee 0x3ec283891e80cb 0x1944b284c108e6 0x1d82032c2d909da))) (q (q (w 0x228207dc06519a6 0x250400242d983d2 0x180423984f513b6 0x1943b08381098a) (w 0x3ec30083811382 0x11cc0328761098a 0x7b42b1800489db 0x276c4e084f709ea)) (q (w 0x306406541ed88e6 0x154c34285d3139e 0x7b41bd83211506 0x11cc50684ed01da) (w 0x1d8430084c51652 0x23a20f6c0fb00ca 0x12d43b786e506b6 0x63403343218eb6)))))))) (q (q (q (q (q (q (q (w 0x52c0a4810f0256 0x90446c863d0c46 0x12c3a8808b010a 0x2a419984b5137a) (w 0x19e02589db000a 0x3b40338d251759 0xc841c4875b0c02 0x3840ea80650ec2)) (q (w 0x19e07d87370dca 0x17c51d85390ea5 0x180421f880b087a 0x3bc03287610642) (w 0x3ec39b80670d8a 0x15544838486831b 0x2864102817100ea 0x14364806b00ae))) (q (q (w 0x276c0c68bad05b6 0xc8403386c501de 0x1d843008b290eaa 0x7b407d873700ca) (w 0x1d5c03287610996 0x2904466876080cb 0x1d643ab88690ece 0xec2033c04b00ca)) (q (w 0x39403383871196 0x1d640ad80170eaa 0xb7422a406780ca 0x1d6415880e500ce) (w 0xdac4a8406780ca 0x1d64072806708aa 0x204054406780ca 0x19c1f283b501f7)))) (q (q (q (w 0x56c00b87550562 0x1943ac80e50096 0x5c5e18736802f 0x2f0c2c48736802f) (w 0x1943ac836b002e 0x28b441940178ec2 0x10a4072845306c6 0x1d443ae8869071e)) (q (w 0x1fb413c80e51742 0x141c53c875b18ba 0x16643ab842912be 0x5c2658a410ece) (w 0x1d640ad8bc30e6e 0x141c53c876f00ca 0x29043b3842912be 0x1d640ad80170996))) (q (q (w 0x5e372875700ca 0x1d8467c8d5f0e6d 0x19e032875901ea 0x2bda0c6c0650e5d) (w 0x1d9c0c68761098a 0x1b940ad875700ce 0x114a033c0650eb2 0x11cc033415b86ba)) (q (w 0x63662f861c80cf 0xf9404d85190d91 0xdac39b8c89099e 0x1d6446780650eb2) (w 0x33cc2f341ed80ca 0x12d416ec57508de 0x2d2400287370332 0xa24557891d16d2))))) (q (q (q (q (w 0x1b940f687610bea 0x194464875883db 0x1dbc1e181ed0ece 0x19c3ad8065002e) (w 0x13bc62040178eae 0xc22032c6ab05f6 0x9f41f485430752 0x27b43f68451177e)) (q (w 0x166407289ef0e3a 0x14f418440678852 0x1d443ae806683db 0x19e3b380d50eca) (w 0xefa13ec4bd11d1 0x10bc06a87650cba 0x11cc26387268643 0xa8408444c58ec2))) (q (q (w 0x237a084c4890e0e 0x2d9c18442a180ba 0x1b2440c84ed90ae 0x3b449480e10d8a) (w 0x1d443ae8109085a 0x1cdc04987550b32 0xc8426280d50eca 0x104400b87630eb2)) (q (w 0x1d8c3ac80930eaa 0x5d44194109802e 0x141c0d286a5176a 0x234c5e68ccd1982) (w 0x14ec2cc87510eba 0x3543b28345096e 0x1d8c3b380670212 0x10846124321802e)))) (q (q (q (w 0x185c283835b12be 0x23141628127094e 0x75c0c9860301da 0x24c3aa87510eba) (w 0x3543b284b70a76 0x12c00b87630ece 0x1d64190873708e6 0x1d5c3b380670212)) (q (w 0xfc42af84ee80cf 0xa3c42b830907d2 0x1c741a185910d56 0x42621489eb0fda) (w 0x17b2033c0670dc9 0xc862bb838714b2 0x165a48b4f0009 0x13160bf889f1139))) (q (q (w 0x102c00b89c30ec5 0x13dc35786848a33 0x256c1628321098a 0x1c1428f84bf1946) (w 0x1b94239873700ce 0x5c20587570ec6 0x15fc00284c48643 0x8cc1b0852d0a56)) (q (w 0xb140938105094e 0x1c140c988c50a46 0x11cc03387510eba 0x14641a38001047a) (w 0x1cdc190876103ae 0x1d8c372840b0eae 0x160338289002e 0xd1c00b8763165a)))))) (q (q (q (q (q (w 0x2eca033c017072e 0x1dbc3528bb717be 0x176c217827b165a 0x1d740ba895f176a) (w 0x1d942cc87570ea2 0x111400b8763163e 0x31a20c9c00500ce 0x1a943fc842d1466)) (q (w 0x1d443ae8b2d0ede 0x1d8c58f8765088a 0x145c0338757002e 0x64c002875b0a2a) (w 0x143fc875a8327 0xd1e3ab84290643 0x64e1a381930eb1 0x11521a3c33505f5))) (q (q (w 0x263c3ab440b8832 0x106600b8763115a 0xfc41778ab917d1 0x1d94253c9ab06d6) (w 0x1fc165898f1532 0x39425884190eae 0x1d443ae87590dca 0x143ad80170ec6)) (q (w 0x197a20cc0670eaa 0xbbc020803b1302 0x5c3b184b10ea2 0x1d7454c8cb7066a) (w 0x106422281930ea2 0x19c3ab82cb0626 0x1d6c00b87630962 0x1b2228cc6e5000a)))) (q (q (q (w 0xb2c2d385bb1032 0x38436282890eae 0x64c3b380670eaa 0x1d8c002875b0962) (w 0x108437280df002e 0x19c3aa84110a32 0x103c66145438832 0x159c52f8b048aa7)) (q (w 0xa742dd85bd0396 0x20cc1a18c988aab 0xd9420f455f8396 0x297c2af854f0a8e) (w 0x157e2b3859b0b66 0x1f5a2b1c75d02d9 0x27844f185630b1a 0x10842a987650a86))) (q (q (w 0x1d540c987670832 0x1d6c258870500ce 0x146400b8763000a 0x150433588968ac7) (w 0x13a42b1829b0396 0x1d742aa855f0b6e 0x27844f184450ea2 0x1c142a987650a86)) (q (w 0x5c3b1875b0962 0x1064210858d0a32 0x19c3aa81930ece 0x6ac2494555800a) (w 0xcdc597455f834e 0x1aac277865f17e2 0x19ac4f189e10686 0x1a6431d84b1112e))))) (q (q (q (q (w 0x11143a8875d0686 0x5c3b189e113c6 0x1f5c2af829a8ac7 0x1d8c25885630abf) (w 0x1d942a18555002e 0x14643ad87050aa6 0x1d9c20c84210b1a 0x1403387550326)) (q (w 0x260a002c7570642 0xc542db4017870e 0x1992033c3f1089e 0x13ac0e74193888e) (w 0xc8602082f0839f 0xd942748cff0b71 0x16e40c285468833 0x150e1838a348a33))) (q (q (w 0x283a2a9c43b1955 0x238a201c4030826 0x10ec5074413862e 0x16a42f44555886e) (w 0x37405c8a3a8ac7 0x1522bfc06901d6 0x204458807104aa 0x76c07080470152)) (q (w 0x1c620487fc80ab 0x1e6a2c4c09d0009 0xffa2c6c7ab05ce 0x6fc3cb45918132) (w 0x96c4e945b380fe 0x4f45438cb48b6f 0x1eb4049879c8b8b 0x283c0498b1c8c2f)))) (q (q (q (w 0x1e8404987908c47 0xc240c782108c77 0x43c7466784c6 0xc8c3d046998f3e) (w 0x1abe585879e8d5b 0xeba362c5990c25 0x28f2364c3931732 0xb467b4425884a)) (q (w 0x1c160448c568dcb 0x1fda212c6450849 0x31b43ff464584ae 0x224041861b1742) (w 0x1e1462f8d5b0e4f 0x3d43f180e50fa2 0x1d3404e800508e6 0x11cc26086fb0d26))) (q (q (w 0x140fa8af08d27 0xf0a397c105013a 0x1cde22282a90582 0x11ec27386c50191) (w 0x11cc07a873714de 0x2d2c04e800511e6 0x2dfc37e47378982 0x1cdc28380f50dda)) (q (w 0x1a4c2608473003a 0x1bac36482688e6f 0x97c10b83e507de 0x1204082809d000a) (w 0x3ec1d7421788e6 0x9a41c9804b0812 0x2dfc072878d0e7e 0x120410b88f30192))))))) (q (q (q (q (q (q (w 0x1cdc5e18abf0aa2 0x1407a85210d26 0x11cc00e8507013a 0x22bc3cb40fb8982) (w 0x1cfa10bc2c10e7a 0xb0419643af9abe 0x13042398a2b1106 0x8340418bce865b)) (q (w 0xcb619683fe8a43 0x23fa2a8cd5f0e99 0x357437146938dbe 0x1b7e07d83fe8d93) (w 0x1e5a282c5051655 0x154239bc7db11e6 0x97c58147519186 0x7cc3a886fb0d7a))) (q (q (w 0x274002847b0236 0x1b5a3a8c6df057e 0x1d443ed874907ba 0x274002847b0236) (w 0xf7636f80fb057e 0xf7403e80cd00ed 0x22d4251813b132e 0x216c23d811b0042)) (q (w 0x11cc17e832b057e 0x1b7c07d84450982 0x3361a5838280ef 0x85a15fc7370ded) (w 0x3942a8825f11e6 0x7428382bf0d92 0x27cc01184c91106 0x1304239807710fa)))) (q (q (q (w 0x27400286df01f6 0x1e9c67e83ae803b 0x1de04e801d01aa 0x1dc2fd8bc50849) (w 0x19f42ea401d803a 0x245a03bc09d178a 0x1304239887d05fa 0x85e046883881f7)) (q (w 0x259411483511289 0x3542fe879e8657 0x1604196839486a3 0xc1c28281730b5e) (w 0x293c11188b505fa 0xd4419584a1093e 0x13042398abf12ca 0x8bc2c0432b813a))) (q (q (w 0x14140b983950b5e 0xf0445a82fd060e 0x1304250849f013a 0x5cc2d7432d88e6) (w 0xc1c1d285051522 0x11cc45a80fb05fa 0x252c11183c30982 0xcac244832d0c0e)) (q (w 0x1304250849f013a 0x27c3dc432d88e6 0xe541178a90875f 0xc1c2828173092a) (w 0x128c0de813b05fa 0xf0404e84c108e6 0x2cac1948504845f 0x3ec117895302de))))) (q (q (q (q (w 0x8be04e84c108e6 0x2cac282832901f5 0x1304239895302de 0x1e3c1d2858082df) (w 0xac40b98217092a 0x88c17e887d0a0a 0x5bc25181bd0276 0x8bc37786071296)) (q (w 0x13042398489065a 0x5be04e80050656 0x1e3c15d888307fd 0x130423982b1042e) (w 0x151a0dec09d000a 0x6f453784e70976 0x1ed43a081d70a0e 0x88e40e88b4837b))) (q (q (w 0x5bc52781bd0ddd 0x158a0dec4c108e6 0x34674422f886e 0x12c25d8146860f) (w 0x1e5c65788388653 0xca410b873c865b 0x1b044574217800a 0x37c19682170dc6)) (q (w 0xc9c18f810508d2 0x140c23f84810562 0xf041ef85e9113e 0x8bc183843f0bee) (w 0x88c2518127044a 0x6f41e08b7d0bee 0x11cc0b7881d09be 0x741d7832b0982)))) (q (q (q (w 0x227c41d416f813a 0x21f407d850309be 0x1e3460682b114de 0x1bb43cf825f0782) (w 0x14260847302de 0xebc19583df013a 0x6fc3cf40fb803a 0x105c07680ca82df)) (q (w 0x303412a89c51832 0x6f63c682b1004e 0x12ec0de8c4f08f5 0x1e7c0eb83c10096) (w 0xd443d3873f0dda 0x1419580fb01aa 0x1da07dc01d013a 0x13cc28e8a3d12d2))) (q (q (w 0x1de26084730bf6 0x6f61e082c10d75 0x16640de892514dd 0x27400283c10f76) (w 0x1dc1d7847301ea 0x1436287ba837b 0x341a98572842f 0x117422b84050e52)) (q (w 0x89607681168447 0x5fc10b827f0446 0x13dc07e8b130052 0x11ec555819909ce) (w 0x283407a809d14de 0x1dc1d784730982 0x120437289c08053 0x3b404e8116842f)))))) (q (q (q (q (q (w 0x13d460c802700ee 0x274300821709ee 0x2a42111c4730982 0x302117c5ad07b6) (w 0x8bc1ca889d0496 0x804127822308ba 0x13dc27a817f1832 0x18040138b4b042e)) (q (w 0x11cc2608a0d013a 0xf843978580804f 0x20418087fb0b5e 0xb40b9839f0586) (w 0x139c2408b2b0ba6 0x13043cf83890c26 0x3d43dd878f0b32 0xac40de802708e6))) (q (q (w 0x1403b83af0052 0x24945954027813a 0xa604e800508e6 0x11fc240802d0d75) (w 0x1eec2cc802909ee 0x1dc1d7847301ea 0x3ec0138abd0982 0x8ea00eccfd003a)) (q (w 0x20c0c640279a5e 0x289c2e140298112 0x33619280cc80ef 0x173a07ac37d08d9) (w 0x9841a140fb882e 0x63647d821a82e7 0xbec014c0290145 0x114c5df83e906ba)))) (q (q (q (w 0x84c47c41bd88a2 0x632100c0831572 0x1014006418d8102 0x25c34e4217882a) (w 0x6fc33c82e68447 0x6fc5c082e6845f 0xc1e01b80a6849f 0xc96006834d13e1)) (q (w 0xfbc12f869311ad 0xca63088670864f 0x20320b7c16f0f1d 0x21e4229432b8726) (w 0xd462f78b5a865b 0xd4e034828b01b9 0xd4c060805d0505 0xf6e006899e874b))) (q (q (w 0xf7620a8405032d 0xe1207ac0f101e9 0xe164d180c300ae 0x15521f0c59f1035) (w 0x1c5440b8b5b09fe 0x23cc3c644258bfa 0x117646787da88af 0x119c5d38437032d)) (q (w 0x18842dc447b81ea 0x17f447b449584c6 0x130600e8a6c893f 0x8ca264c41501e9) (w 0x9fc48380570b8a 0x1c04476890b0d36 0x141607581fd003a 0x1ac53d83dd0195))))) (q (q (q (q (w 0x8c102807d00d2 0xae02b80eb0056 0x16ba102c4cb1651 0x10dc2a1424b8496) (w 0x13a432f451d803a 0x7456c87428a87 0x15842cb889a8aa3 0x110c6a745638bca)) (q (w 0xec62bb83b08b8b 0x174e02080890149 0x181e03d8a1900a1 0x1a6a223c4470cbd) (w 0x311c30946118132 0x97c04d462184be 0x1426589908ce3 0x141611b85048cf3))) (q (q (w 0x106c4c18387050d 0x56a143c01d0e86 0x1844143415b884e 0x106c15d83b4850f) (w 0xa1e143873e8c23 0x22c0428d090779 0x1b8c072839d01ae 0x743a1830f0e8a)) (q (w 0x1cf43a683ef0712 0x1cfa143c73f050e 0x97c46b424f849e 0xe7604080a28713) (w 0x16f233ec6e301ca 0x7454e469389d2 0x80405346c18842 0x1b161f882018146)))) (q (q (q (w 0x1b8c07280d708a2 0x2e546b2820c8d93 0x1b7e14b829d0352 0x1cfa372c3e908a1) (w 0xa437146c18d82 0xfc439c83e905f6 0xd8432383330e8a 0x1252397c3ef0e7a)) (q (w 0x8ac36447378ae2 0x1cfc3a287390e5e 0x29c28289128d93 0x2a6455c45058dc6) (w 0x1b2428280048e5f 0x14163a6867d050e 0x1412364cc951065 0x6d40394505951e))) (q (q (w 0x16a42f6475181ba 0x114414289870456 0x23c411b81fd031a 0x6363718701049e) (w 0x6360c6832b0e79 0xf0c1b0822b08a1 0x6362228647031a 0x1d22115c5f5155d)) (q (w 0x1d3c144822b1356 0xa1c0c686e30c1e 0x19f43608505151e 0x120c6c73f0e9a) (w 0xa2448e424f920a 0x14444ea854c850f 0x1f4403f87928a0b 0x16a60c7898c8a23))))))))) (q (q (q (q (q (q (q (q (w 0xa743098183188d 0x225233ec25d0752 0x2c7441b805f1476 0xe042ff888913b6) (w 0x1b0620b80ef0e22 0x35b23aac5fd0789 0x56441f475786fa 0x1b0420b800504e2)) (q (w 0x7c03487508eb3 0x25b402b8385112a 0x1694481879907fe 0xddc22c87571346) (w 0x3bc388837d08c2 0x11a222cc6c1082e 0x116407784170eaa 0x354610879088b3))) (q (q (w 0x108421f879d0f1a 0x1e5c3ac820308b2 0x27406a44598d82 0x1e743c68c210f22) (w 0x1b043cb8421087e 0x3544c18790813b 0x1e341c387590406 0x11943ab80b31086)) (q (w 0x3bc20b8459013a 0x104c1b282f0813b 0x9b613680048827 0x1208ec11d0009) (w 0x87400241118222 0x86e10d8004843b 0x1211bc2370009 0x1fac002421f843e)))) (q (q (q (w 0x25e04b800488b3 0x1211ac2350009 0x7fc00241fd83fa 0x99e133800483ff) (w 0x1208cc1190009 0x48c002411f823e 0x8f6101823c8247 0x9d2092c2030249)) (q (w 0x85400242758406 0x9c61388004842b 0x12137c26f0009 0x243c00242198432) (w 0x1b0647d800488c3 0x123a8c8ed0009 0x25c40024755926e 0x1d6e48580048eb3))) (q (q (w 0x123aec87f0009 0x24d400247619332 0x1d964ec80048ec7 0x123b3ca3f0009) (w 0x2a14002476f9092 0x1c7e101871e8ef7 0x123c2cb190009 0x26cc00247d1911a)) (q (w 0x1fde40180048fd7 0x123c3c7870009 0x1dfc002447d88fa 0x1fee5f780048eff) (w 0x12331c6630009 0x194400247d38fa6 0xa0e14180048ca3 0x12099c1330009))))) (q (q (q (q (w 0x80c03042218442 0xede10183b680c3 0x2aaa316c2030c59 0x80c06a47fd8406) (w 0x45e101811681ab 0x12129c2530009 0x564002437386e6 0x1ffe53a800482b3)) (q (w 0x12401c2031375 0x2d74002416b82d6 0x1c3e38780049017 0x892111c2230009) (w 0xe9400242038406 0x163138004844b 0xe961cf85711219 0x189e3cc801d0f21))) (q (q (w 0x20360478aa10421 0x12dc29d858303b1 0x20660838210902b 0x130c08285230e7d) (w 0xaec2398269090a 0x25f4273853f0f42 0x2076507830912be 0x1026204841b032d)) (q (w 0x214a23cc08908f1 0x6fc3d0483780d6 0x251c14146278c4e 0x261c29a48398d82) (w 0x7fc133821e8a6b 0x5ce12c817283ff 0x89611283530d81 0x99e2758b5518e9)))) (q (q (q (w 0x14da1a9c3f10d25 0x2d9a349c437080a 0x20fe42b830901e6 0x2eda421c0ed1759) (w 0x21262cc87ed0b56 0x98c0a281890611 0x6fc1734853820e 0x216e1c0860685cf)) (q (w 0x13ba43cc1071939 0x16ec309887d8636 0x75c2a5487f84be 0x22364f688329107) (w 0x95412f80fb0f55 0x226e1f78afa81f7 0x227645782551451 0x22862f78b450a02))) (q (q (w 0x230e1b5850915d5 0x303a465ca6b0f59 0x1c2243ec16910fa 0x41c085856f12e6) (w 0x309a384c211041a 0x103c35748cd8392 0xe4e1c983da91bf 0xf6e27b811f090d)) (q (w 0xed2471c2810bcd 0x14f44ae48e98136 0xee2476c5bd0b76 0x109c28582d1093a) (w 0x23c62c48742893b 0x10d41c382031306 0x1b0c5de83b300ae 0x1a6c63182c10132)))))) (q (q (q (q (q (w 0x23de39f80ed0822 0x152c3a0809317bd 0x1ce43a28d410312 0x16642dd83090636) (w 0x1aca47dc95f0a2a 0x28cc1df46b385ce 0x314058817f034a 0x4243a0841101da)) (q (w 0x1d1416584b10d4a 0x47c13087390e02 0x97c12a86710eca 0x1ce43a2883f0d66) (w 0x24c39e895f085e 0x4263598b7f0e82 0x98432188c70921 0xee42b6838f11f6))) (q (q (w 0x4242eb82cb0c12 0x12243a2827b04f2 0x1a9451941098d66 0x1d0404988c7107e) (w 0xb2c214842f0a2e 0x122408487ed1342 0x42635987390e8a 0x2a921dcc0f1100d)) (q (w 0x1fc47b46098bf2 0x219a338c73f0dc6 0x27ac1f4883311a6 0x1d1432e88b30212) (w 0x19c38e8b7f0e72 0x166433887410852 0xdac43348078d66 0x394084883108a6)))) (q (q (q (w 0x1c745bf87390e8a 0x1acc2cc842900ce 0x1d044038869071e 0x3940ad40678ce2) (w 0x1872084c6710e82 0x287c05380338066 0x2efc1f482fb077e 0x1ce43a2870708a2)) (q (w 0x19c43a080e50d66 0xf9460147078212 0x201e2bb85970b76 0x201c2f481410c15) (w 0x5e4091821f04aa 0x1acc2c187010506 0x1c1c144842100fe 0x7f4033874f0ce2))) (q (q (w 0x201e08e821e8283 0x7f40a0883184da 0x47e08f821e8283 0x28c04081410d35) (w 0x506338874101ca 0x5b444b871b18dd 0x20c0d488d90c3a 0x22f412f867d1182)) (q (w 0x1acc39c87450282 0x287c05187070212 0x19c07280a70076 0x27f2033c6710e82) (w 0x1b8a084c7eb00ae 0x27bc446406780ce 0xa741f883e90312 0x215c30980e519a2))))) (q (q (q (q (w 0x28da0a0c59904be 0x19c39f441b8836 0x10bc13d868280cf 0x24fc0ba85db1a1a) (w 0x14242cc873f0e72 0x19c3a5801d0e86 0xeb415882ea8ce3 0x1b8c48983930596)) (q (w 0x118c077835b06f6 0x743a1824908ce 0x1d2c30083c10e7e 0x1d24208824980ce) (w 0x5c00242eb8ce2 0x1d0c175825f0822 0x1d2c1e0873f003a 0xb343a7400580ce))) (q (q (w 0x16033874b000a 0x262c1a588730e9d 0x1c4c0f986c30c8e 0x119c231874901de) (w 0x17f4207849f0492 0x743a18005013e 0x16033874b0782 0x1d3a00bc5fb1479)) (q (w 0x63420e83510aa2 0x1cfc033874b0e02 0x1d220f9c0050e82 0x63420e81f3147a) (w 0x19c3a580050e82 0x17ec56c874883e7 0x10741a8874f03e6 0x1c040028741031a)))) (q (q (q (w 0x19c3a5801d0e86 0x3e42e240058e7e 0x30843a785a30bde 0x19c3a5801d0e86) (w 0x7ce39f80050842 0x26e41a483550ab5 0x1426584f3147a 0x1d2c0f987490bf6)) (q (w 0x8143a041f380ce 0x19c3a581f3031a 0x9244be87488493 0x14210801d0e86) (w 0x19c3a581f30e9a 0x1d04002843f0e9e 0x19c3a581f3031a 0x1d3c61087488493))) (q (q (w 0x1d0412485f70c02 0x1421081f3031a 0x1d2c00e87430e7e 0x63c2a3400580ce) (w 0x19e12e81d30416 0x1520c6c0350c85 0x2fec501405586de 0x23469341f39066)) (q (w 0x23423a8c0c8493 0x5dc18442eb84be 0x15c04b80ca82ef 0xd562ff84688693) (w 0x1512231c36b1ae5 0x4141d2446786be 0x23423f84810562 0x14145d784e4874b))))))) (q (q (q (q (q (q (w 0x2c1c14b44758a12 0x319c1a08174893f 0x69c272450591ca 0x122446341a793aa) (w 0xc9c47880050382 0x70404984a90e82 0x1439e873f05ce 0x1cf4260873e8383)) (q (w 0x1600281c10e96 0x26820e0c123043d 0xa6432984c18a2e 0x113c0e587a48aa3) (w 0x1964355835d09de 0x43431a863f0c32 0xf4c48d8afb0952 0x15a42cd859d064e))) (q (q (w 0xe24047825f0e8e 0x113c2b58b50889f 0x87a227c25f0e8e 0x9c42e745698c3e) (w 0x12f401e45c58bfe 0x173e21e8b6e807b 0x246392801d0121 0x256230fcb490c59)) (q (w 0x274365462d8696 0x191e1c983b2813b 0xa04298852b0461 0x13c3c14231968a) (w 0x213437d4671800a 0x16243c546838dee 0x5d413d8bb68d37 0x1424568897d0ebe)))) (q (q (q (w 0x1bc2359c59911a6 0x1a6c35986c38b12 0x1bf437986e70a76 0x71c14688488d37) (w 0x23ac176428d84b2 0x75443a814b05de 0xb2c1848785000a 0x1af42c486f10962)) (q (w 0x141468a648dc7 0x95410f87f7020a 0x7f437986e70dc6 0x1bc425882cb0d4a) (w 0x192415246e38b12 0xccc0a286750256 0x4140028b3f051a 0x1fdc038841b0aa2))) (q (q (w 0x95412c8261043e 0x1a940fe86f30dce 0x12c4075809b0596 0xde416c807a851b) (w 0x31459f80b100d6 0x3ac37080710836 0x141c5bf86ee818b 0x24f40f189670702)) (q (w 0xdc09380c50d82 0x19240c7814b028a 0x1b84373829504f2 0x3344075809b0de6) (w 0x14146a040c58b32 0x1e1400280c5039a 0xc2466883e516ca 0x26c371828d10ae))))) (q (q (q (q (w 0x1bdc2cc86f30dce 0x12c416586a5072e 0x117a062c5890de2 0xcfa146c8f90d02) (w 0xcfe15a8515085e 0x1d1a062c0c50df5 0x20f4377813304aa 0x31437580010126)) (q (w 0x1bec2cc869b0b12 0x1fc0d040c58dfa 0x97c062c6ed018a 0x16642e885bb08bf) (w 0x117e2e8845e8a0b 0x117c184831b11c9 0x16ac28a85050796 0x1bcc37387ed1342))) (q (q (w 0x31222fc59904ee 0x14162e886e7065e 0x14122a8cbcd0009 0x1b0a22fc27708be) (w 0x117c4d08509065e 0x1222fc2770dce 0x141612a81338266 0x9644f183991601)) (q (w 0xb4c690820a8b57 0x18e40478779021a 0x117c14486fc85a7 0x1c2443b8bc888bf) (w 0x15bc0fb81f90216 0x1a6e25a820d0422 0xbc417480130065 0x1e740df87ac8027)))) (q (q (q (w 0x128467d84a28067 0x9c412786b085d3 0x12042ba85c8849f 0x9c427984cb0bf6) (w 0x2f1420b80168b93 0x1e3420e871e8d87 0x1b8e09f86ed011a 0x1bb43618d5b0f3d)) (q (w 0x17262e486e38dc6 0x10742ea821514ed 0x4fc37180170b92 0x46608c8004802f) (w 0x17ec40280b70099 0x13620e8017000a 0x1b0c26885fb1155 0x5e0268017000a))) (q (q (w 0x12bc38a87331141 0x140eb801d0f42 0x1bb407280170f4e 0x1eb42848d5c809b) (w 0x1400e87a1009a 0x22ba026c0170f4e 0x140411840b784aa 0x1c54212889d0806)) (q (w 0x17f400280170f4e 0x1e82118c04d0f3e 0x3ec273801d1aa6 0x75c11887ad115e) (w 0x17f400280170f4e 0x8c6127804d0f3e 0x11a45388bb90d61 0x142212c28500d2)))))) (q (q (q (q (q (w 0xdf419880750056 0x10e40cb84ff00be 0x1c545768069084a 0x1b3420b85cf002e) (w 0x8c406f86ed01c2 0x5e026879f0bfa 0x348c48e80f9032d 0x1b32015c5ef0b46)) (q (w 0x107404c8d551012 0x39435887e90f1a 0x13612780170dda 0x5c0268b890f3d) (w 0x339c07a8196802f 0xf1435786cd174e 0x5c3d480e501c2 0xe5c29d81a101be))) (q (q (w 0x3e61b78c7e809b 0x682026c04d13ad 0x93e1cb8231811a 0xe2c66c836b0d11) (w 0xe841cf82930f7e 0x1e8c2d8824f108a 0x12dc2df84e70eda 0x5c3d4804d13ae)) (q (w 0x167c1e885dc849f 0x95c12e8cd91066 0xe2e66b8293051e 0x326c41983c90729) (w 0x11cc5e68581000a 0x151c4c685070d5a 0x7d466b876d0f46 0x1ea425b820d03ee)))) (q (q (q (w 0x181448c4395802e 0x2f8c1ca829103a6 0xe2c106856b03ee 0x1db43d187ad19ae) (w 0x5c3d484b7072e 0x3940d041d38566 0xe5c0e985f30f3e 0x139c02685bf13ae)) (q (w 0x1361cb8231049e 0x248c2f68443141d 0x11f42e7861e83a7 0x15dc2d280e10d9a) (w 0x9ac40286ed0aea 0x8c627985ff081e 0x283c1bd83c508d9 0x17fc40285a51112))) (q (q (w 0x10f4201424f802e 0x93a118c231049e 0xb8c4ef424f882e 0x1bb42d289f50102) (w 0x103c1358805000a 0xd52127c5ff049e 0x8c6127837b0462 0x16941188889141d)) (q (w 0x3b420b85ff100a 0x182c5664231958a 0x12127c1091072 0x3354173416582ca) (w 0x1fac531828284d7 0x12e400042b3927a 0x10bc15a8b2085c7 0xd562598000856b))))) (q (q (q (q (w 0x121c5c4ab0001 0x5840024395899e 0xe7e11f89f882c3 0x31f21e8c2310f4d) (w 0xc54067440384f6 0x12b425b87c2819f 0x8cc09a86c0884b 0x133e11a81fd0c5e)) (q (w 0xa0c02b802114e5 0x19443a8875b0d72 0xa240fe82370466 0x7f43bd86b88a03) (w 0x17261e383248b7f 0x17761b089670a62 0xd36221834d01a1 0x2b7410f802100e9))) (q (q (w 0x424127860b0176 0xd3411280d30b92 0x15c375807f06c2 0x1bb432886b90002) (w 0x1be42df8235107a 0x39c35e82890a02 0x1b8406f81fd088a 0x10441c387fa8177)) (q (w 0x8c04986eb1306 0x8942808d390df2 0x25c376843f0dc2 0xac43fd41098d72) (w 0x260c165838705da 0x1437c84b310ea 0x1ae4208877f059a 0x213c55642258dda)))) (q (q (q (w 0x1be411b85f70e1e 0x42411286eb0126 0xa2437881fd012e 0x1bbc06f86b90dda) (w 0x8a43bd40bb8176 0x138a084c6bb03fa 0x25c2ee87eb0372 0xa240fe8233046e)) (q (w 0xa0c36088068373 0x1e3c1a681b9044b 0x1edc35786550002 0x7f40848233046e) (w 0x15c04b82890e32 0x1162084c79f0d76 0xa240848235099e 0x198a084c6cf0d76))) (q (q (w 0x8cc09a82830222 0x7f411a84cf0c5e 0x14415941b98512 0x182449383811676) (w 0x6e4144800f07fe 0x210c48e800c849f 0xace21f85f90c12 0x11a418f87fb0789)) (q (w 0xb3600682171582 0x15dc16685310449 0x2c21f894d155a 0x25c0e04225812e) (w 0x2ee416d83588383 0x1b0403681c303e2 0x2c21f85e10382 0x1b0408e876480db)))))))) (q (q (q (q (q (q (w 0x2c03687ef0506 0xacc3f88225012e 0x94a036c0df087e 0x2b8c1e282bd177a) (w 0xba08ec0970016 0x4741be831f00a6 0x854031809709a6 0x3410b80630196)) (q (w 0x7f411b822900da 0xacc3f880970372 0x394084843f049e 0xa2406f80bb01c2) (w 0x4240fe824f0ef6 0x37c05d80e101ca 0x1b2a036c58900a7 0x2ee36686d90126))) (q (q (w 0x42635880930445 0x15c3ac8d390181 0x88c3b1869c8183 0x7f43bd411d83fa) (w 0x47608e80930d62 0x14463812713cd 0xa1408284cf0466 0x1d9c10e821b12d6)) (q (w 0x31408e809b1672 0x1b3a08ec06d03fa 0x1bba0dcc6bd01ca 0x1aea073c0e101ce) (w 0x31407281fd0ef6 0x8ca08ec06d023a 0x9fc360802114e6 0x1d6c10d821d00ae)))) (q (q (q (w 0x1b8432886b90383 0x25c0e041f183fa 0x7c407287190d76 0x37c0fe80e70372) (w 0xdf41ee83848383 0x15c50c82df06ee 0xffa0f8c069012e 0x4d40d981f110b6)) (q (w 0x7f4142823300d2 0x30604b80c08367 0x16044ff8a511811 0xc14157801d19a6) (w 0xc2c1ff82ad05fe 0x1d9c36080c10f06 0x14406d40c183fa 0x118405f8a9b1812))) (q (q (w 0x641c08601003a 0x2c07e83df0e5a 0x37c0fe81b30182 0x660e0811d00da) (w 0x16fc070877b001d 0x1be200cc1fd0032 0x6411b806d018a 0x1d9401283fe817f)) (q (w 0x306138815902d6 0x169427c847d13fd 0x1f4c2e285ff1112 0x30620b80df0182) (w 0x27f406c8163018d 0x1b0402e81e90542 0x3161c0828504fe 0x2182063c3490f05))))) (q (q (q (q (w 0x15fc03482df00be 0x20aa06cc3810d82 0x218403587830e52 0x31c1c0841502c6) (w 0x31636c80c501b2 0x1a72063c09b0211 0xaa415680930766 0x31e1a480c70d62)) (q (w 0x281412582ad0b01 0x7c421e843900be 0x78c2bf806905be 0x7f413686c104fe) (w 0x89c06e40d98702 0x2c441582aa81b7 0x188c035817101b6 0x26843f685070842))) (q (q (w 0x185c2cc85bb051e 0x101420a84110b1a 0xe0406c80c707ca 0x2fc07080c50182) (w 0x1b406f8019046e 0x3662c486d0818f 0x209c25e80091306 0x104404d800f0022)) (q (w 0x31c36680bb0d8e 0x1411b80df018a 0x2fc0708019046a 0x245b180da8023) (w 0x71405280b9192e 0x181c25e804b00ea 0x2c11a800500a2 0x1c4404d84110e16)))) (q (q (q (w 0x2611b872d0126 0xf245ef82c70569 0x12f40698717061a 0x1c8c38580050012) (w 0x1c4404d87650822 0x8d411b872d0126 0x2e403a400981fa 0x10f403580db00a2)) (q (w 0x16ec184831b0012 0x1c4404d868f0eca 0x3c2cc80930702 0x1cd439687310e2a) (w 0x37c008800b01fa 0x6411b823500da 0x30405f80e501c2 0x65c02f80d08013))) (q (q (w 0x173c04d846913b6 0x30430180df0822 0x2400c823700da 0xdf41c283fe8023) (w 0x104404d85cf0022 0x8dc004860301be 0x4603680c10032 0x3d203ac2371825)) (q (w 0xf7403a8197078a 0xf142354075846e 0x37c03a843d06ee 0x304004806d0c06) (w 0x460088019046e 0x9f4575848b01b1 0xa3c0f640758972 0x11a421087ed12be)))))) (q (q (q (q (w 0xf740db807506b6 0x30436d860301be 0x1b5c11a80050972 0x1b6403686dd0012) (w 0x8dc05f80e10022 0x253c45140758032 0x11a452983e5051e 0x36205cc0df06b6)) (q (w 0x10f405c8aeb0a12 0x1b7436d84b900ea 0x180c00886d90dae 0x8dc03680c10012) (w 0x38400c8235000a 0x16243d74009817e 0x1d63da85090023 0x206a05cc6af0f6d))) (q (q (w 0x9ec14780f3176e 0x13ac4d0895f0fe6 0x93418a80b90f72 0x1ec43b8807502ea) (w 0x1eec3da888f03ae 0x2411b87b700da 0x8d400280bf01ca 0x263400840758032)) (q (w 0x143da81d700ea 0x1edc03687bb046a 0x39400c82370012 0x2a043dc4075817e) (w 0x1b0413882d912ce 0x414093821f03fe 0x7f404d8523118a 0x1edc38c8235000a)))) (q (q (q (w 0x43cf40c1846e 0x6e40608698818b 0x1edc03687bb01c2 0x39400c82370012) (w 0x1ee2060c075017e 0xa443f680c78d5e 0x1edc03687bb0182 0x39400c82370012)) (q (w 0x8dc05c40c1817e 0x36c49e8c428173 0xde403580370542 0x1c40828bd30296) (w 0x95414987650836 0x10bc3c7883f0136 0x2e43dc879f0002 0x1406f80c10842))) (q (q (w 0x1dc407081b9046a 0x1b43dd87b10e32 0x6411b80090f6e 0x1b603a80bf01ca) (w 0x1edc03685890ca9 0x8d405f80e50012 0xca004c019046e 0x1334411401980fe)) (q (w 0x1d6347830880db 0xb2c1ec40b989ce 0x1e0c00286e10d6e 0xffc26584cd097e) (w 0x5fc2a90562 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,69827377356839),(2,1376296),(4,426017),(6,119860593524869),(7,9664757776),(8,123152148201524),(9,123616502338688522714783762),(11,16980582486),(12,1144053402029727831),(14,2040039),(19,8117526762517664243825),(20,1842008535035281433),(21,1148557009912463550),(24,1324083581899038729),(25,139654957006974),(30,544961945942671367),(31,238713322386694149),(33,18777495598732707489532599266479063046),(34,22541666254865),(38,76473302838155436353822753),(41,140203168006177),(42,990879886535237649),(45,71334740884036637108084869),(48,1139537705156648985),(50,8275532637153536919841301003255852),(51,4169459613795531243565),(54,1139543212044091561),(55,38387527302855832113790980),(56,986405429000274068),(58,959356339351429228),(59,2576145826152753955805151369797664),(63,139102516093015),(72,981897982155620454),(73,123703179010133),(74,382828510462550021),(75,10000310324),(77,14295408692),(78,1139534415010627600),(79,138555177050236),(85,140203706269883),(91,103911432462368),(92,1067470220614951037),(93,1117016416874266640),(94,139103657795686),(95,128106326163543),(98,1008872843964579925),(99,123153624801376),(100,139649050722388),(102,1080995317242536077),(103,4575283467173465800748),(106,139103723774005),(107,563003285842878496),(115,15032655889),(116,1824010627857973264),(121,68725852823612),(123,7637744768020833730696),(124,62129655578641),(125,9445795938952179851317),(129,1153045214430552224),(132,8301989678212776402996),(134,1315075283132653572),(135,1315079681447600132),(136,95119098552372),(139,76170443977821176980406325),(140,11073388584),(143,846774598091571252),(145,11074052148),(146,774711505958502453),(148,9445872504003532390573),(152,1324083581899038726),(153,12616892456),(158,126455515512999),(160,38388006936217794929664025),(161,1010196855158174857030407831584),(166,53332018831392),(168,468430991934406694),(169,91816201085015),(170,311994441502579288907440308268),(171,623994324093756107126853312634),(173,53332153065504),(176,8560118003803140194344),(177,1117016417478754424),(178,8560118009300698333224),(182,4649056922773817245740),(183,139103255036000),(185,1842040974185308206),(186,8523726907),(187,172884213875445632943427382281201384898606),(189,495453140528382039),(190,8214690355266556165292223898001429),(191,102266259734690),(197,10773344424549230477316),(198,32039153918680209994088487),(201,17614380554937998130765411898324729922),(204,1121528813534683332),(205,563012079989465129),(208,16980279320),(209,1067474069577007252),(211,4685968447862754123823),(218,105016045478050),(220,123154966257680),(221,71939609680750470910828710),(222,309517049934656581349977358361),(223,16979255381),(231,563012081197359145),(232,32988368936977),(233,9408965508354289418326),(236,9150665986599893147665),(247,121503618965529),(249,20771337580030681127386425495774412844),(253,68727060734029),(254,1466420),(256,2150175605558739445819580080193561),(257,76170628661441293259472949),(258,1153058409979584725),(263,29139474259987),(265,6510272591),(268,103366442385460),(271,846774597487591476),(272,139102516609076),(273,116558232453172),(277,1148554810352066750),(278,1148557009912299708),(279,436896998315434009),(280,139104395993174),(282,12416524340),(283,16711622708),(285,1081457),(286,136351858360373),(288,14942245541958624911366),(289,2576128490155799620174094440710188),(291,563012079385419817),(292,46732801155089),(293,1144052860663316669),(296,139104865648760),(306,468430990323638319),(307,2535581007852476854415173825634308),(308,8707908162163903733966),(309,53332153114692),(310,12684992564),(311,139100905906228),(312,16980090932),(314,1135011022429847605),(318,544979540074897433),(320,140200551743650),(321,1148513574035144756),(323,17181958363),(326,152464114761132892238154662332372349370384),(332,1819524075560099884),(335,1081411),(338,563009333156831302),(340,13221773444),(341,13355991172),(342,14161297540),(343,1859716),(348,1459212463857246212),(351,9298239993615932465205),(353,116561924366468),(361,4426847663431827150385531830443626593842954261),(362,495453140528324615),(363,98531291680774055686422596),(364,1085469776657268881),(366,77380661317235435050426455),(369,544997683157966889),(371,8322211925),(372,1148545463832297638),(373,1044903838731378713),(378,1567320846489067604),(379,139103120875733),(381,15053020595190753755202),(383,13758644356),(385,140754603163873),(386,13892862084),(387,9194176537),(388,69827377856572),(389,14698168452),(390,119860593524899),(393,57180846399558),(400,468418346275250181),(401,1139537157682937943),(402,8043753310768690528389),(403,1044903839536947253),(404,252565762797351157964002607108),(405,120411020501140),(406,20605184110272661353157096541172285472),(407,4686036000755170132021),(410,468430991934496847),(412,8560280159230396498068),(413,307041169782294350802862006338),(415,4686036001306335371334),(417,1842030525603495980),(418,69826572378191),(419,8275485593014081778220100504617026),(423,140204511387838),(424,9408979025201693687970),(425,563012082338471996),(426,544992185599828009),(427,131957436235919),(432,17114554581),(436,563003284902903825),(438,468427692124086289),(440,131948576833633),(441,117107988004888),(450,594277717488728213050944028805),(452,68725651185684),(453,544997684231725141),(454,50583239294995),(457,117112150016204),(458,16712015912),(462,9999482905),(463,69826370838587),(465,463918594938707993),(466,8707908162154976944153),(467,77380144799408472895103136),(468,7315234848),(469,77078356178960822121545823),(471,138555176222816),(472,1130522268021588116),(475,1139466786656657432),(476,1013430876934627473),(487,441403896880578610),(488,139103321325654),(489,563000534983155748),(492,544974042382540825),(493,1085495066699866164),(494,131956496638158),(495,1966243),(496,2576170584953502769928000296812610),(508,558512880086581315),(509,170158797597617918186886011465999340421166),(510,307041169708493863709275947074),(511,1966212),(513,69827176570927),(515,139104932864213),(516,131956228137166),(517,309514329667076999896671682592),(521,4612235519711314026504),(524,4612235519711314026529),(527,279808000370424893023302664236),(530,136354877808745),(537,314474553042897657137050665020),(538,8338919220998489505940),(547,802216581107332641890356527174),(551,309517049934647584596955668520),(555,7821982490538356940825),(557,8560172045896539406396),(558,76171181631376703397109785),(559,105011750051864),(560,136901815468084),(561,544997684701659233),(563,508967238281003087),(568,89618654371945),(570,4685981958661636489263),(571,508960090381574231),(572,238718270792998917),(573,633902377990565719615758139537),(574,140754468642868),(586,563017027187785773),(588,140200551669881),(589,508933148923707417),(590,4169432591650964299855),(591,4161118240),(594,8560329672983143260247),(595,170159960956102632503596892906615438778386),(608,572025879065509935),(610,9408857406568056324258),(612,1153045214162165905),(618,79173695774740),(621,66527634972742),(623,140203303690415),(624,120960776315013),(626,554003234286264358),(630,2576175536713659888930002244747324),(631,1639371844329504812),(632,1639378441399271468),(642,4094066728),(648,558512881428783188),(652,37783433377478385121165357),(653,13503584177088541343790),(654,9445881520549575532763),(656,163426221028544491710826356742),(657,544961945942655001),(659,1148557009375174818),(660,633902376145346312360340152390),(663,9445818456959444811921),(665,4464607518428148318249),(666,8855513642149189451954),(667,9408924968812025708689),(668,1144045712428351662),(672,97927160843884165482463281),(673,802222928558244485494326558790),(676,34156139369251540314693640),(677,53330340872217),(680,15973802024),(681,77380661380305079072579744),(682,1148541615004549206),(686,53330340814865),(687,468430990793367584),(689,5192928280801425454344666702913628),(692,56826081301418733940015156),(697,132506654990534),(701,9445881522748665733282),(706,468399103009914905),(707,8255103046),(708,1892404),(710,16913170556),(712,16107872405),(714,68010194880070014571970693),(723,77077212210552893074104390),(724,38387859393793699971702821),(725,562996687296487477),(727,1144052860663316666),(729,1139542655241158743),(731,68725651234869),(737,14905541230839514701856),(741,9335178533711067709628),(742,8707854109071898083461),(743,9445746396615620690065),(745,3556974597),(746,1139547611097366716),(753,1157563659545428159),(772,1148550411231813822),(774,1751936540138848260),(775,572010485164728352),(776,118761551667348),(777,68727664902197),(778,77380661434357071498453024),(779,1144038014638342265),(780,1751958533056086060),(781,1823994134176776196),(782,1842008532686258180),(784,68726724927524),(785,8302016734450123636857),(786,9335043388883439091857),(787,1139537163789992038),(788,3219739),(790,1044962122311278799),(792,8523571287),(793,1080933736537448515),(795,3219749),(796,3252517),(797,1035951623581409382),(799,3350821),(801,32038674249289998237229062),(802,46733204037657),(803,8117526772416222101652),(804,172884213794315995133209796394834230362156),(805,1769972931565568044),(806,743160462191173657),(807,1783483730447679532),(808,9999646744),(809,1819512527466643500),(812,14352044320389790793794),(813,1405099412452998472800808536914027672087240722),(814,69827377619015),(815,11953958580309893677126),(816,959356890315292805),(818,17614380554937997909390970015904743490),(819,572025875709927444),(821,3252549),(822,3318085),(824,1116972431375794216),(825,3318087),(826,14942340130748496445506),(827,26643054691),(828,136905372663860),(829,1842034377115516977),(830,68723033874464),(831,9150598490336890331256),(832,2271892347914856037619194541916176),(833,9298239906199992795160),(834,132506990731460),(837,3318109),(839,117108928127037),(840,1580799754298769412),(841,1148550411231912081),(842,3318111),(843,1081451),(844,1008922872884559968),(845,2292174759633242354063866572644372),(846,14228160596),(847,16912515196),(848,17046732926),(850,572025879132741702),(854,139103656943718),(855,139103254290528),(856,1081430),(857,314474553079791146386464628802),(859,15436120166),(860,1081368),(861,15033466976),(863,972894630654484501),(864,103915527094324),(866,20771337609745776058662519906999992345),(868,2535568627544799430176282276905004),(874,18610530701354691351287750754771795977),(879,2150158270771006118242927549612052),(882,563003286044237856),(884,65289853454961072554352700),(890,468430992672546863),(895,138554573168781),(897,5704802357),(898,2150158270771006118239077379776518),(902,2150098844208105591415721020260358),(909,15053034108739421585474),(910,572025878663061551),(912,37480722203628425615786028),(914,1117012568181407864),(915,2576128482901322207637952708911110),(916,999903583431557262),(917,563003285440143392),(919,14647178713120188342281),(923,563017029201076269),(925,104465954127911),(937,9445818464106941522125),(938,140754200363060),(939,8302016734450324480084),(942,1139514621251829812),(943,4612235519711716900941),(944,77380661434328480975437876),(949,1153061709319733421),(951,1153060609606819892),(953,16980148387),(955,218259367059460),(956,14647097636781151133702),(957,101167016222772),(961,16644079736),(962,11342610484),(963,139104395993140),(970,22541666254855),(978,508963938873499696),(985,17114833121),(997,468418346275381273),(999,20605184110272963916698432820180697120),(1000,101166076821556),(1003,468430990793498671),(1010,56631157776466),(1011,1139548160517644476),(1012,46732801212441),(1016,77077876473537965256589472),(1017,4686036006805034360880),(1018,31434026881047496004640776),(1020,6912983127),(1022,75264524619575473329963061),(1023,959367887646138420),(1024,572024230469492798),(1025,76171182140351087295758389),(1026,1153060609606951132),(1029,950360687451996212),(1030,46733271146501),(1031,1130524467246309524),(1032,9298172444576103121020),(1033,1639371844329447468),(1034,66528037117969),(1035,1148557009912430812),(1036,270245117720600596),(1037,262472306053458114634320543810),(1038,296761618828936966430797799447880119320601),(1039,77380661380308377741394082),(1040,4464621033075656753200),(1042,1117013668364198008),(1044,140204713058466),(1045,596749969941091719748711989381),(1046,2875675),(1047,5132068656567198261872026636910624),(1048,801735851360952372),(1049,262470492037476332793191841836),(1050,14499438108649850052614),(1051,7637744768020833697925),(1053,140204511797473),(1056,14905541237437054664757),(1057,1153054010859307213),(1058,382843355748802580),(1059,572019281996005438),(1061,132507192058055),(1062,563012079385387040),(1064,127558516768877),(1065,38388006927186405009727526),(1066,121504424476732),(1067,69827377725500),(1068,127558517137613),(1070,137453853434069),(1071,69827377725493),(1072,1117016417612955768),(1073,1135026966690889852),(1074,572019281996038231),(1076,572010484829143110),(1077,238708374114467845),(1078,108308875313222),(1079,140204511707358),(1080,15570935971),(1082,9664012297),(1084,4021858611570007154696),(1085,262470492258846274375257702404),(1086,13429792697192867651637),(1087,13429792702691700809772),(1088,1067415241073754160),(1089,508960088233680921),(1090,959382182504931349),(1091,563017031214342189),(1092,9335137992517053178016),(1093,11990861078954968186946),(1096,69826572509271),(1097,1116971880478351369),(1098,139100905914530),(1099,1783494178089844768),(1100,140202431127715),(1101,563009333559468085),(1103,1148555905367113890),(1105,69827377856604),(1106,62128917299292),(1107,4649079464411789738028),(1108,311992929939422362203222278210),(1110,62128917299232),(1111,62126433837088),(1112,62126433706001),(1113,572010485164728345),(1114,1687751),(1115,62128917282848),(1116,633898146676441616215547707565),(1117,53330475188249),(1118,563003283896442905),(1119,563003286044188704),(1120,68723033899040),(1121,4685981958661636628521),(1122,468400752277372953),(1124,69825498636358),(1125,1121528810715463766),(1126,4169432591649823121449),(1127,508960088904769561),(1128,7674638263316085088398),(1129,68727664943149),(1130,495453140528324678),(1131,563000534983155732),(1132,1787965337157812228),(1133,68726724927508),(1134,53327991832584),(1135,1139532216054784096),(1136,572019281593294873),(1137,9445881521099196694690),(1138,277331515939624790701357154348),(1139,1044959372659425413),(1140,990910679573102644),(1142,309519165813135870675143671868),(1143,563000536660877337),(1145,563003285439946777),(1146,66528037576771),(1148,14610298737421724516418),(1150,68725651431484),(1151,563000536661000252),(1152,1157562001888608368),(1153,1153060607929049209),(1156,62126567981073),(1160,29140346839060),(1162,1080990361923018837),(1166,140754602909886),(1168,3837386660635610390535),(1171,1148550411231920273),(1173,6509895705),(1174,32988100501521),(1175,6509764628),(1176,563003285440167968),(1177,66498779337643682792120370),(1180,77380403053828803833528465),(1181,508963937195270152),(1183,572024230469492830),(1185,127558852591782),(1188,1135033558257049705),(1194,1148554809278431448),(1195,314470321470415540720478142508),(1199,69827377872990),(1200,4686022491057880162372),(1207,1148557009174143198),(1210,5172633476378964512527236532404272),(1211,1315075283132653589),(1212,8707854109071898083473),(1213,131948912369735),(1214,572025879736934494),(1215,132506654916774),(1217,6912925778),(1218,495453140528324646),(1221,572019281995628561),(1225,4612231001816760229913),(1226,72846082459336082153635976),(1229,140754200436920),(1230,139097080275031),(1232,69827377872958),(1234,138004548583588),(1235,139104396042404),(1237,62128917282841),(1238,508963939007627272),(1239,1153061709319749822),(1240,468427693399597064),(1242,77380661420770947412713542),(1243,4685972947612547407904),(1247,572010485097603104),(1251,16979878009),(1252,62129588469840),(1253,68725986926624),(1254,16912310332),(1256,8389484636),(1258,69827176046639),(1262,3837206520499544596488),(1263,1130524467044843668),(1265,8389361723),(1266,468430992672809039),(1268,8523702366),(1269,8523595835),(1271,69827377455136),(1273,1613989),(1274,22542136057876),(1275,631425591586668718407550746814),(1277,6509764616),(1279,1139530566720929996),(1280,2751668244),(1283,1819512527466668073),(1284,508963388580823108),(1285,69822209974304),(1286,1085495069049110703),(1288,1148548762098712766),(1289,68725584339012),(1290,1148550411634614491),(1291,68722496839697),(1293,1148554259388268664),(1296,68722496970784),(1297,77380661366798129219485894),(1298,9445881516150320627874),(1303,140200551743609),(1308,1148557009375371469),(1309,8892267488468502978700),(1316,468430992672677956),(1317,6979977283),(1318,1139543212043870372),(1323,9335178533710866424028),(1327,62129319985231),(1342,262471701406067351385574752260),(1348,56631157809239),(1349,508963937195335697),(1350,563012082338471968),(1353,7231862348606625349765),(1354,68725986992195),(1355,846779545021481100),(1356,6912925715),(1359,69825498636355),(1361,712771),(1364,8120721449),(1366,1153061708313141438),(1368,20605326119331164377463208779991875628),(1369,8892371094902989766861),(1370,562979093835259945),(1371,4169459613796068098093),(1372,1787965337627672585),(1373,1076417492459208774),(1377,72846340682231216505757705),(1379,1139543212446990500),(1383,15089733919008555704326),(1384,572025879736934462),(1385,9445881507354093682848),(1386,140203907670241),(1387,77380403053828803833528480),(1388,572019281996030039),(1389,6979870728),(1390,1153061706366836926),(1391,69827377520690),(1392,9187307307807158878372),(1394,62129789796369),(1397,508967238012370985),(1399,123153825849411),(1401,8892253978219376681096),(1402,140203907670222),(1404,122602056712224),(1405,68726725247029),(1406,986405427121127564),(1407,1044942874078519316),(1408,32989308690452),(1410,37783470270965980770877486),(1412,69825901322327),(1413,1139533859148005463),(1414,6509764625),(1415,1148557009039925468),(1416,1148557009039925461),(1419,67),(1421,1139500321626857493),(1424,544757998046166471821327204422),(1427,9408924972660920205478),(1428,1153058409375604949),(1431,311992929976338370547801489474),(1432,88859885128367218314510342),(1434,4612235519711314026566),(1435,11953958580309222031364),(1436,117110337724468),(1438,563003285440069692),(1439,119860593524760),(1440,1013431976446238865),(1441,131956831363177),(1443,1787965338097491986),(1444,119861063303365),(1449,76771438557433324471173196),(1451,140204713058535),(1453,9445881522747390787746),(1455,2150175607069896720337864199553028),(1458,51133398310982),(1460,17181909161),(1464,9335178463333262827537),(1466,66526292647977),(1468,1148554810352271544),(1470,1148554809748234424),(1471,572025879535558743),(1473,15839592611),(1474,127558852821158),(1475,1044924732271468604),(1477,88255421988844984502124548),(1479,77380403053827703516528760),(1480,140204713058492),(1488,69822142816288),(1489,4169428084752130580505),(1492,62126568210477),(1494,9445818456959444689056),(1498,69826371084375),(1501,508966138500743209),(1502,1022438075987951764),(1507,12876304794493026664514),(1514,131956831232041),(1517,508967238012370989),(1519,262472305979671137239970709570),(1522,51682885648463),(1523,69824827506767),(1524,119687567288493311217205314),(1532,572019282063188055),(1533,2535563671855448907461402672087084),(1535,468427692728123400),(1536,46732801286169),(1538,309519165997544756919495245870),(1539,495453140528324659),(1543,68726724976693),(1544,68725584339004),(1552,572019281996005463),(1554,9445746397715535364256),(1557,554003234286264407),(1559,62126568210473),(1560,14905541226988136923168),(1561,53332018634777),(1562,68723637919792),(1564,53330475089945),(1565,69825901371479),(1566,68723033800724),(1570,25389988159855548705161222),(1572,14647106646730057334788),(1574,3837386685927330750489),(1577,563003286044237904),(1580,68723436593188),(1581,572024229798330447),(1582,572024229798355023),(1583,2147688455),(1585,204817),(1586,14647012061239996260373),(1587,33853944816841031409844268),(1590,1819512527668027438),(1591,68726724984891),(1593,8389484597),(1595,122105418752059091603234853),(1596,124807321944230),(1598,572024230469156911),(1602,9445849982156836405333),(1605,47834460495897),(1607,722988416932649641539545645060),(1609,5922721114836959459402475278508036),(1610,8389492795),(1611,468400752277233669),(1613,29140078370836),(1617,140203907670214),(1618,16912310325),(1620,119688268305299409180672066),(1622,140204713058526),(1626,6494042131851214160008),(1628,468422194566078471),(1640,69827176136751),(1645,623994323909180582197724250245),(1649,6912925781),(1650,69826572509201),(1654,9408956494009484279928),(1665,1153061707440685272),(1669,9408979015306290307234),(1670,572019281995980887),(1674,62126433869856),(1675,69823583609511752160895124),(1678,17593863929873),(1681,1153061709319626942),(1683,1677885457),(1684,21103786607833989681097576131319635972),(1687,8117526762517664243845),(1697,140204712927420),(1701,508967237542346793),(1705,4685981960860659482665),(1708,22542136057863),(1709,53329065615380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610774 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b1c5c180b90d3d 0x27cc15783ff0996 0x2fc5c340b98552 0xaa44ce869f0d1e) (w 0x2fc05c872c817f 0x81205cc2a90d62 0x226418640bf8bf2 0x2fc3c184990c12)) (q (w 0xffc15d80b90e6a 0x21c416140b98552 0x1cb41ff84cb0183 0x1ac405c869d0126) (w 0x2b0c17640b98552 0xb1400783d9000a 0xabc1ff84a306da 0xaa407f89f30562))) (q (q (w 0x1a7a068c0b90d76 0xabc4f98ac700ea 0xaa45c184e707fe 0x155c57040758952) (w 0x228a069cb690472 0x1d434e83ef10a2 0x2b1c34f80b90d76 0xffc15789f30952)) (q (w 0x366154847100eb 0x30625480c10551 0x1a3c14b82770455 0x30444c8b4901ca) (w 0x1cd437080d90e5a 0x12a4563869f00ea 0xaa44f982af07fe 0x34a03ac0b90d76)))) (q (q (q (w 0x132c24082a901fe 0x3064f982af07fe 0xac4069c3a30d61 0xaa400e86b70dc2) (w 0x1d52060c0c1000a 0x9542b440d98996 0x1b8206dc3ef167a 0xfbc06d83a1011a)) (q (w 0x2c6c6ad40db8202 0x1cc452686e1000a 0x1aec4f982af07fe 0x36c34e82a90172) (w 0x1aec4f982b10d3a 0x34206dc2a90172 0x1e0c03a83ff097e 0x1a3c15440d18182))) (q (q (w 0x113405340dd81b6 0xbec47c80131572 0x16f452483f107d2 0x20c06e85b90ace) (w 0x1b8406886b709ce 0xac405c86bb00ea 0x4e1548697053e 0x152c50387850009)) (q (w 0xfa42b38a490cea 0x16f463785b907e2 0x139c009821f04aa 0x34435b80810202) (w 0x2e435d80750dc2 0xa7c15889f30552 0x34c00240138d2e 0x4c5c184cd01a7))))) (q (q (q (q (w 0xffc37080d10d6e 0x27d2009c2a90562 0xbc206ec7cb089a 0x57c01b80a9089a) (w 0x37400284cd03d6 0x1a3c2de40dd81fe 0x34c266848109ce 0x34400786b701ba)) (q (w 0xac415783ff06da 0xaa406d807513e6 0x4c37080b90d76 0x271c39840138552) (w 0x3043c182a90026 0x1d634f87730027 0x1fc39285fb08f9 0x1d417f83050616))) (q (q (w 0x1ff205cc69f07fe 0x1fc39280b900da 0xc1400982af07fe 0x1a7c03a82ff0616) (w 0xb9c1fc406d8d62 0x30617385108173 0x1472068c09b0445 0x1ab431340d38bee)) (q (w 0x37607381b881b7 0xc92073c5f90aa5 0xbf455940f58132 0x47607785ce8203) (w 0x20aa0aac4d902a9 0x135c63341598016 0x5c625788cc82d7 0x23920cbc01d13ed)))) (q (q (q (w 0x3ac01341b389ae 0x6de078847a804f 0x99a0d3c1ab034d 0x11043f841ab89ae) (w 0x7062cc8cd08373 0x15020f1c2d1067d 0x16c40ab41ed89d2 0x7c6268800482af)) (q (w 0x120f2c1e50009 0x44c00241e783ce 0x44608880048227 0x120ffc4cd0009) (w 0x131c00242158986 0x86e11c8004842f 0x120f5c1eb0009 0x77c00241e183c2))) (q (q (w 0x13e027800483bf 0x1210ec2350009 0x4dc0024135826a 0x4e609c8004826f) (w 0x1208ac1150009 0x53c002411b8236 0x5760ae8004829f 0x4f2002c15f0009)) (q (w 0x4fc092413d827e 0x57e09f84d2824b 0x8f2028c13f00a1 0x14ec0ec413f827e) (w 0x88e26c865a83b3 0x1b4182830b13fd 0x89634f807505fe 0xc22113c8a30d41)))))) (q (q (q (q (q (w 0x120a114c26310f2 0x41431042358232 0x4e4251423989ce 0x120c0ce8124847b) (w 0x7fc241419d88fe 0x7c40a7858e849b 0x23720a7c78307fe 0xecc47c80811572)) (q (w 0x2dfc1f283f10a2a 0x35c08c820f0c1e 0x1aec350820f81ca 0x1ac40a786010bea) (w 0x4c1128697053e 0xc2c04882ad020a 0x1e0c07e82ff060a 0x83c358409187fe))) (q (q (w 0x17d435b8b3f0d42 0xffc34b829f003a 0xab408282250026 0x3f4182830b05fe) (w 0xf941e9414f8d76 0x41400983c7075a 0x3f4112825f055a 0xf4c4428210841f)) (q (w 0xf942b58932849f 0x121427385bd0b72 0x8d2127c24f020a 0x328c113425383fe) (w 0x676265819c844f 0x1352133c1ff05d5 0x1ae41ff846d0702 0x9fe00983b50102)))) (q (q (q (w 0xa1635081c102d5 0x7dc076827f0bf2 0x834108818f0636 0xed4040838911b6) (w 0xffc11d825f0822 0xa1213fc2250026 0xc6c00781f7124e 0x349c1068211031e)) (q (w 0x8ec12f838911b6 0x3e35c822507fe 0x1f9407f897f0d6d 0xffc1278387055a) (w 0x89412f82af0026 0x40c23484210d62 0xdec1c9824e81ff 0xabc00983ff06ea))) (q (q (w 0x30c2081c22504be 0x21fa127c0e1142e 0x11fa142c6a90b32 0x63c0c4852303fe) (w 0x139c18d817d050a 0x17e435088570612 0x97c076810301fe 0x4c1ff823b001e)) (q (w 0x1ae42228225055e 0x1ac413f83c10f06 0x6741ff400f8822 0x93207fc2af0026) (w 0x3fc0f8858f029e 0x3c157801307fe 0x4c1ff819d0436 0x21f444b40ff855e))))) (q (q (q (q (w 0x20c30d88d9140e 0x356401f86ab0e1a 0x934081c25f0052 0x83c45e867d0352) (w 0xa7c07280ff1182 0xffc112823b0d2e 0x3c35d82af0026 0x86c4cd400f8d72)) (q (w 0x23cc35d80ff8c02 0x3c34e83ff044a 0x8bc35d414f8d72 0x1a7435886b90126) (w 0x6740a7400f801e 0x4c1ff800f0f06 0x36606c800f855e 0x19e20a7c3ff0c02))) (q (q (w 0xe5c00783ff0786 0x3641ff414f829e 0x118409e809081b3 0x16bc125823302f2) (w 0xab418585810bc6 0x8dc06c85f51672 0xffc0a7869d03fa 0x1ae411285b1055e)) (q (w 0x2460078783003a 0x115419b80f30815 0x1adc155822681b3 0x11fc25980fd09ce) (w 0x4c1ff82530906 0x4254800f055e 0x24404986bb07de 0x29a07ec2250d62)))) (q (q (q (w 0x94c09ec04b0012 0xffc00982af001e 0x3c44ca414f8d72 0x62602b81eb02f3) (w 0x7ac09c82170009 0x794027807c800b 0x13c34f419d80b2 0x30a107c0ef00fa)) (q (w 0x1034036801f0162 0x1a40bf80ef0b1a 0x16b41f1406d8e62 0x218c2008439016a) (w 0x1cc40bf806d0726 0x1b603580690b1a 0x2ef424285030c8d 0x16340108023003e))) (q (q (w 0x83c036805100fa 0x3bc03c806b00fa 0x3bc03c806b1022 0x25c418406d8b1a) (w 0xe3430d40798af2 0x7840bf40b58482 0x17c42bd41e183ce 0x13d415d8486841f)) (q (w 0x120c11c8234844b 0x20457f422788fe 0x1ab44a48269177a 0x89408084f50232) (w 0x103415d830105fa 0x8d625e84b10952 0x1fc23982270fb5 0x12f411a87a70f82))))))) (q (q (q (q (q (q (w 0x12a415d84b1096e 0x8d645a823c844f 0x40423987d90976 0x89c254830105fa) (w 0x20461e42398782 0x2ef411dca570fbe 0x41408c82690aea 0x12d43ec822509ea)) (q (w 0x89c11c87c3084a 0xaec18082fd0952 0x24ea112c3c1081a 0x19fc113c6d91126) (w 0x1f0c16582268473 0x8400f8338847b 0x103415d89788043 0x2644ef424b86fa))) (q (q (w 0x1f8421f886f0f06 0x1f0c2a38d530a0e 0x13d43ec81d70fb2 0xaec112824b09ce) (w 0x1ea2125c3c1081a 0x18c048423d847a 0x1f641bd84f50662 0x1be4112824b047a)) (q (w 0x18e1e0840d0576 0x2ef4082823b0231 0x7fc13484870aea 0xaec18082fd09ea) (w 0x24603183c1081a 0xb2c37c805f044d 0x1f643d487c3044a 0x8e419883c10122)))) (q (q (q (w 0x1f0c16580910fb2 0x103415d87a90df2 0x89e18083c1044a 0x202a11cc50b08cd) (w 0x46404d83b3043a 0x197a11dc59b0c26 0x187447c866f06be 0x106020803b1572)) (q (w 0x2bec12a809b0195 0x1b645ef80f10b7a 0xe5c22280f90472 0x1f7c11d87810f9a) (w 0x139c27f86ff0782 0x1f0c112830f044e 0xf0404887d900c6 0x8d2031c40d0576))) (q (q (w 0x18c10a847305fa 0x18442687de8123 0x1ea404885890df2 0xc0403181010fb2) (w 0x2643c140918782 0xdf402f83311006 0xc0408080e10db2 0x1be4030809101be)) (q (w 0xf0420682bb0f52 0x186031858900c6 0x121200fc01f00a1 0x161c1588157177a) (w 0xe5c06482cb0746 0x1bec03f86ea80c7 0x32e06a83228123 0x7dc62c89770419))))) (q (q (q (q (w 0x18dc325822584b6 0x8d612e8ba8844f 0x48616081210dd1 0x239a0b2c1eb02c9) (w 0x8ee10a84730236 0x1a0211ec3950b1d 0x2ac46a9424b8622 0x94e28484b5049b)) (q (w 0x2c02134c1190fa1 0x5542a2427f84b6 0x1e945f24155839e 0x23f457d85bb160a) (w 0x8544a141cf84be 0x2640b742858272 0x121c2e08bbc853f 0xe5447382c10b1e))) (q (q (w 0x1aec0b7829f0236 0xa860f88b78853f 0x57611981b502b9 0x13020b2c04f02c9) (w 0x86c14f41b584f6 0x1d60058074853f 0x1592016c02d0249 0x4960ff84f703ce)) (q (w 0x1582006c00d029d 0x29f2154c37b09fa 0x1f942b8838f08f2 0xab621d800c8557) (w 0x71403d80cd00e5 0x1ce28383571042 0x1e32066c1110431 0xc4c1fe41119866)))) (q (q (q (w 0x26ac16584230433 0x16cc05c849d115a 0x3942d88111037e 0x4460d086ad06e2) (w 0x160c3058b430d5e 0x87413780cc855f 0x4d43ae8132819b 0x7f40668a2f0466)) (q (w 0x160c30582af043a 0x18e40c540cd87be 0x20cc3278a5f05a6 0xfbc227418b883e) (w 0xabe3b0813284df 0x41f788b70f4d 0x4465a181108567 0x9be3b6826f0f19))) (q (q (w 0xad63fc8a99094d 0x1da437587910596 0xafc2c6826f0002 0x1a645a183710222) (w 0xf7c15741119686 0x19ec17d42af843a 0x54609381508577 0x1e443c681530465)) (q (w 0x1a645a182b30512 0x7f4157858d0012 0x2d0c0668111043a 0x114428280d8819b) (w 0x18e435340d987de 0x7fc30a4111821a 0x1d441441538be2 0x163203ac0cd0b62)))))) (q (q (q (q (q (w 0x1d40008ca504de 0x1db407280d884df 0x1d413786ed0b1a 0x12c43d040758002) (w 0x366254832705ce 0x4cc0ae81350d81 0x12a410e81fd0267 0x3642e884710232)) (q (w 0xf341e7407580ea 0x35c0d986c881b3 0x19f44e5815b0abe 0x102a0aec4b10596) (w 0x5cc335817b088e 0x35c17d88f90446 0x56c3cd855f1396 0x1e341658a9902a6))) (q (q (w 0x1e4425886eb01ca 0x174403a87930ed2 0x31a03ac0cd0a76 0x464099415384ce) (w 0x7f410e871903fe 0x1d43c786ef02a6 0x105c0db4075819a 0x163412480bb0be6)) (q (w 0x24c2c183c50dda 0x1bd40c540cd80ea 0x236c10684eb0ade 0x46612f8c1104fe) (w 0xd7c0e585130a99 0x43431a86590c32 0x191446d8211031e 0x1f0437881fb011a)))) (q (q (q (w 0x43612f8c110e06 0x30d411a81cb0315 0x7ec04686450232 0x304408687a70dda) (w 0x334639825f101a 0x2d0c38180750126 0x17cc2d1876e819b 0x42208cc58d021b)) (q (w 0x8740fe82690ef6 0x1d5a066c0cd00ea 0x16ec1f284650372 0x10fc14480ef0b4e) (w 0xf1436587b30f36 0x2d0c2c186eb1162 0x1e5c3c8878d0596 0x97c6a1879a81df))) (q (q (w 0x8ca077c0ef04aa 0x7f414b827702a2 0x1e44165821d0012 0x3343c6807501de) (w 0x33407785051686 0x8c42c640cd80ea 0x426088887e81df 0x17e4304891d0019)) (q (w 0x4ce035800c8223 0x188a0a8c5250ac5 0x340c235840506ea 0x10fc2fc80ed1086) (w 0x1d40668583078a 0x16740848c5880eb 0x5ac46d40cd82da 0x224066415384fe))))) (q (q (q (q (w 0x195c0ee836902a6 0x152c14b81a9044e 0x33612f80e50cfa 0x5b20c5c8290b19) (w 0x6de13f820d04ca 0x1204158857d0ad1 0x3f20fdc4e7090e 0x12ac3d340fd8016)) (q (w 0x116a113c1bf0d5a 0x1e7a11ac8ff0562 0x7ea132c7af0716 0x110400641fb84aa) (w 0x3f607e871084cf 0x4e4239821505d1 0x22b41f283aa84df 0x16343d385a31356))) (q (q (w 0x3f407288f305ce 0x1d61378074855f 0x238c2aa81e70551 0x4e425085750bca) (w 0x79e2fc82170a3e 0x1f2154c4b70ded 0x1f6075805d03ca 0x72c31f82250685)) (q (w 0x3942a581430cfa 0x78445c422584be 0x10fc055881f1446 0x17e450a82170a3e) (w 0x1a40ef81c283c3 0x1a629681370516 0xf209bc42114f9 0x1de464d41c3825a)))) (q (q (q (w 0xf9c1f6872111f2 0x70c2a789750a16 0xa240eb836b1a96 0x1e8c3d0876d044e) (w 0x1e9c03a85b10b46 0x70e0df879f037e 0x66c3d086f502d9 0x1e9a113c4b905c6)) (q (w 0x167411387c106aa 0x16ec08384dd0ace 0x16341f7825f07a6 0x70e0e180750ba2) (w 0x70e0e182650f69 0x3ea113c2770335 0x9dc2a38c2f09ce 0x75c4b789af0a0e))) (q (q (w 0x6dc0cd40fb8be6 0x326c3d9858d04be 0x1e8c2e886ed011a 0x24c3d3863b0966) (w 0xabc0e1c0750386 0x1d417186ed0f3e 0xa2e27f8b0e84cb 0x2694119849710dd)) (q (w 0xac40fa810515fe 0x83410884e704ee 0x97c46d8c35108a 0x23421f80fb0b1a) (w 0x9940eb86ed027e 0x1d42c184b905c6 0x2dd43d340fb8386 0x47a07dc07501f6)))))))) (q (q (q (q (q (q (q (w 0xe643e5411f84da 0x1e7c1b589ab1ab6 0x1bb403a84b905c6 0x18f20e1c07505c6) (w 0x16d401c810f016a 0x6b42a38149028a 0x75c130816d0362 0x1bb404a8119047e)) (q (w 0x12e42e888af0536 0x240eb87a30eda 0x70c07d807505c6 0xbbc19e8aea8073) (w 0x1f0205ac04b06be 0x1e9c00084b30b12 0xe603a80fb0072 0x3ee12a836b105d))) (q (q (w 0x13c208cc257114d 0x6c40b8854706ce 0x1e6c355816d0196 0x2304014825d04ae) (w 0x75c61c80e50a96 0x1bac25c87690f26 0x1d43cb878d0f1e 0x5520a2c0390ba2)) (q (w 0x3ec2a541558a92 0x39425c879b0b46 0x1e5c03a81d70dd6 0x324a07dc0390f1e) (w 0x98431f8173192e 0x3942a581430146 0x3ec25c81d71872 0x1e343c781450dd6)))) (q (q (q (w 0x1d43c987690f2e 0x1e6c3d980fb8072 0xe437541438072 0xee41c28464828b) (w 0x9fc1f283ff0102 0x6b45a0816d039e 0x12e42c188c5078a 0x66c46080df048e)) (q (w 0x230407086cb087e 0x50c3b487930ba2 0x1d43cb878d01f6 0x215207dc039028a) (w 0x75c07d41458b2e 0x3ee03a80390f2e 0x69414180d1023d 0xa6c130825902da))) (q (q (w 0x17440eb8009115e 0x1e5c0a1879301fa 0x3ec01c81fd00ea 0x34617386ec8073) (w 0x152c12a8b910b19 0xb9c068879f0072 0x6b401e860c81a3 0x41c409816d0d46)) (q (w 0xe6c1e985ab1136 0x21c47986e711fa 0x97c1f788d7011e 0xc9a01ec0010f46) (w 0x14ec2e8803d0952 0xf606880750072 0xf43cf89930ddd 0x18fc647403d81a2))))) (q (q (q (q (w 0xcdc0b68065035a 0x24c445f82610e56 0x1e8c2a580e5012a 0x1bb41f789e3152a) (w 0xe429d85d10002 0xac41ed408780ea 0x5b40d2828304d6 0x3f42e887a10f7a)) (q (w 0x1d425984a90072 0x98412c80870b12 0xf40688009053a 0x3142598010810f) (w 0x4603a803d010e 0xfbc59e88130b79 0x21e4218110807b 0xe42fc8277087e))) (q (q (w 0x30e437640118022 0x97c004408f818e 0xa6c14a808f018b 0xa52047c0010022) (w 0x3ba062c29b018a 0x31404780390002 0x4603a84bd0022 0x1cac22a835d00c9)) (q (w 0xd0c351803d0526 0x2a541f789e30c32 0xe407e818a807b 0x1e7c0e381cd007a) (w 0x14ec03a80010f46 0x1d425e80110072 0x24c0778038807b 0x5440064065807a)))) (q (q (q (w 0x71456b8bad07ca 0x3c41c080650bf2 0x7542c180bb0d26 0xf401c801100ea) (w 0xe2008c03d087e 0x71c081403d995a 0x1bac072854b1442 0x1e4c01c853b04be)) (q (w 0x1e3c01e879b0ed2 0x27d201ec01100ea 0x35641d18a99188a 0xf4029c0530dd6) (w 0x1d43c687910ed2 0x83c133403d8022 0x1e6c2f880fd1a46 0x19614480390022))) (q (q (w 0x574047c0e50dd5 0x1da43c980390a76 0x1e3401e80650f22 0x1da402980110f1e) (w 0x1d4008878d0f22 0x71c08186ea807b 0x1e4c29d867d1182 0xf45ab879b0ed2)) (q (w 0x23c00880750072 0x6ea008c0110f1e 0x1314506813b0ab2 0x28442bb814f00f2) (w 0x44144886f0bd6 0xe401e851f01fa 0xf42218af48023 0x21a008c0110072)))))) (q (q (q (q (q (w 0x4401ec5f90512 0x46008843f0072 0x14e02589b10555 0xffa032c0470da9) (w 0x19b432f4075809e 0x1ce075807280f3 0x7ac579804f001d 0x2e005814e801f)) (q (w 0x1982043c075106d 0x38c68e408f8236 0x3165ef83fa8177 0x303a068c32d08a9) (w 0x220a071c1690366 0x1fd44fa40ef84be 0x4e459340fb8096 0x118c18d807681fb))) (q (q (w 0x2bcc099807a8207 0xde4006407b81d6 0x4460f58af300f6 0x47e57588a70335) (w 0x145416485670a65 0xae44b0413398ba 0x1aa408581b30cda 0x5a4607887d18b2)) (q (w 0x4ee1f483f10b32 0xdc088c0eb0221 0x50e69380a90db2 0x1bc20a8c8590019) (w 0x854240415d895a 0x62e10d823c82e3 0x11fa0d2c21b0541 0x20142ba8ac7005a)))) (q (q (q (w 0xb62fd84cb09e6 0x164a0d8c0bd0f5d 0x156a0ddc3950436 0x17c27a8a3b0a72) (w 0x4220e1c0eb06fe 0x1e9440d4109856e 0x320e6c4af12fa 0x4a20e7c37706fa)) (q (w 0x13ec2e384cb0aea 0x326c43f4129805a 0x17e4421800c83ab 0x32d2073c0ed01ce) (w 0x98c40c41df83be 0xb241678704841f 0x6e00d82b88467 0xc8211fc23b029d))) (q (q (w 0x2c0bf4259856e 0x986005889e82ff 0xa02131c00b1129 0x2c29342658016) (w 0x9ae0058d0a84cf 0x2d6a136c00b0c49 0x2c51242818016 0xa4e00582d88507)) (q (w 0x79a14dc00b06a1 0x2c0f041e78016 0x98c54b817e8017 0x69c0a441e183be) (w 0x4b424942a18256 0xace1ca8326855f 0x1f1215cc8ef0f21 0x1f12161c7c710be))))) (q (q (q (q (w 0x2f7a166c79111e6 0x2f1c1fa42d18c62 0x308418983cb085e 0x1f343c08ad90596) (w 0x1f0c21287a905ce 0x1f843d487df01aa 0xf2c6428bde85a7 0x30843db83130842)) (q (w 0x1f0c2128ad90596 0x1ea41f287cd0f02 0xb6e18d861285b3 0x19d45ef80e50b85) (w 0xb6e2cc82da85bf 0x121421a8025022d 0x16441ff88030582 0x3b4174c473004b))) (q (q (w 0xb6c16f83e90f6e 0xf943e687810f32 0x16c430182d90df2 0xb663ec87e105a6) (w 0x1b6449c84c910c1 0x23cc1e288b10f6e 0x180c1f282d9072e 0xb4c37c825f0b62)) (q (w 0x10bc4af42d98fb2 0x1f6416982d90a1e 0x2a4a169c7a90fc2 0x1e0c2c882c10236) (w 0x262c36c82d980ea 0x94428481750576 0x1f0c3ec8c21085e 0x1f843d487df01aa)))) (q (q (q (w 0x354a15dc7810f9a 0x12c0eb825310f2 0x3084212842f0f02 0x1f7c06a87c30df2) (w 0x1f843ec82bb0f52 0xd9457582d88577 0x94421285090576 0x3543e18ce50db2)) (q (w 0x1ea43ec87e10fbe 0x1f7c06a87c31a1a 0xaee3d487e10fb2 0x97c2cc82d30b75) (w 0x2fa215dc7e10576 0x1022169c449168e 0x1cbc17742d98a56 0xb7e2c8880e85b7))) (q (q (w 0xbfe21082890bd2 0x114a180cacf0145 0x23cc3cc83e505fe 0xbfe07287d906d6) (w 0x139c0b8c47302e1 0xbfc45b4305820a 0x39415d87d9078e 0x3543ef84450c16)) (q (w 0xbfe3e186f90f52 0x114c21184270431 0xe5c07287cd0f02 0xb2c1b58489084a) (w 0x8663ec89ab0f52 0xbbc17d803b0601 0xb2c07280d70426 0xdac10c8a8d0427))))))) (q (q (q (q (q (q (w 0x3943d487cd0f02 0x86624487d9084a 0xbfc10c822f0f31 0x234210cc6f90f52) (w 0xa2c6764195832a 0x1edc2f9840f0502 0xba2140c2bb0432 0x92174c0ed0822)) (q (w 0x1e0c04c82c1177a 0xa043db841101da 0x300414242818432 0xa240dc42ff916a) (w 0x1b6433f837705fe 0x1f641e288b108ca 0xaec21f83e504be 0xb9c37c88ef01da))) (q (q (w 0x1edc3d482810f32 0xdd45c741b98432 0x1074412421985fa 0x183a140c7df04a2) (w 0x4a15dc0e50d8a 0x149443783b10582 0x4e1b086110e4a 0x1be407281430371)) (q (w 0x184450d80128287 0xbf633881108027 0xd840a180810025 0x1e6406b82bb0fc2) (w 0x1f343c0828111e6 0x1edc07283c70372 0xd3a009c7a90df2 0x2c9c0a1c4a10aea)))) (q (q (q (w 0xa0628f81390512 0xd8c17d8acf13e9 0x10a462f84531612 0x1eda15dc0e502b6) (w 0x4e00986f91256 0xbfe43082f70e49 0x86417f8061074d 0x9442ff840f01da)) (q (w 0x18600981b90fbe 0x39e208836101cd 0x1c42d6819f04e9 0xbf4038c85d15fa) (w 0x1be4040808d0f32 0x1734392419f8372 0x68c06180230166 0x5e40b1801f00a2))) (q (q (w 0x7a4468805d00d6 0x67c0078860803f 0x20c30d824f0db2 0x1e0462f80a90112) (w 0x97c2d881b90f9a 0x1be4030801301da 0x1e0c33881888047 0x8440c7810880bb)) (q (w 0x18612f88db108a 0x8c070805d0db1 0x8e00986f90372 0x1f8401ec43f0079) (w 0x8e00981b90046 0x2ce62f87270151 0x7e1c080ed003d 0x23406184110f31))))) (q (q (q (q (w 0x5fc05880a50102 0x1e0c00f80571476 0x2cc07086d90702 0x6e43e6878101da) (w 0x7e01180130df2 0x1f84009803d0371 0x12c02e401f803e 0x4c37c801f1126)) (q (w 0x142c44540138372 0x7e2a7854d0a86 0xe0a011c41d04d9 0x44c07b802f057a) (w 0xbe0f2819d00b2 0x1b3a02cc2c50509 0x1b5c36886dd15b2 0x17bc4da405d8d9a))) (q (q (w 0x12b416580b18b46 0x30e2fb823c8167 0x75c2848d0d0499 0xd1468684ec81ef) (w 0x10b46028d528213 0x2b4413d8279068a 0x1eaa089c1d71842 0x2be414d4017802e)) (q (w 0x741b588e10f8e 0x1f1420e86f101ca 0xa7a0b1c01d0f5e 0x9b20bcc16315b2) (w 0x58402e81350b22 0xbbc20e8037008e 0xb9c00e80c9072a 0x12b4165821b02f2)))) (q (q (q (w 0xdac009801702c6 0x4c00b81630166 0x1dac132802a80bb 0x5e402e87bb0bde) (w 0x1760098017083a 0x26402b802f022d 0x1b6c075869f0167 0xb2c1778037008e)) (q (w 0xdac00b8163095a 0x7bc009805d075e 0x176009805d075e 0x108420e829b0df9) (w 0x5c0b18ad90ff2 0x1bec02e86ef0026 0x2dc116405d80ba 0x7407288e10f8e))) (q (q (w 0x4c00b8ba3083a 0x2e8c3e240b780ba 0x4c00b801d016e 0x2c43dd40b780ba) (w 0x1ebc25782cb1122 0x4c1d78017003a 0xae144802a8163 0x2c602e80b70161)) (q (w 0x4c05bc01d0de1 0x1bf44408816826b 0x4d42578ad906d6 0x75c0098017083a) (w 0x1bec05886ef00ba 0xf0c0dd405d8162 0x2e8c009805d0163 0x1e6c00e80db0f1e)))))) (q (q (q (q (q (w 0x4c00b82e700ba 0xb9c02e879b0342 0x8f202ec013002e 0x25ec10d88c91202) (w 0x5c3da801d0f82 0xaea0b1c01300ba 0x743e087c90efa 0x5e401587dc82f3)) (q (w 0x1743ed87b502c6 0x17437b8013002e 0xac203809e8057 0xa2c156405d8026) (w 0x224401980d30536 0x7422281b1082e 0x1743cb802b013e 0xae009801705ce))) (q (q (w 0x46c160802119b5 0x23c35840218132 0x97c45886cd00ea 0x23c0a740338056) (w 0x22c4368805d80ea 0xac12f8013003a 0x31cc5258212813f 0xac256836b151a)) (q (w 0xce019809f01ca 0x3ac0a780750165 0x8204fc02b0b62 0x2cbc199814f0812) (w 0xe5407987b10ee2 0x1ebc3cf88910b62 0xac12f8013003a 0x21c0a740218066)))) (q (q (q (w 0x1b3c1b080eb001a 0xc3c14e81c503b6 0x97c44887bb0042 0xcc3d7879f0056) (w 0x5fa010c013003a 0x21e03581df0e52 0x102404c802f00ae 0x1eec144809f029e)) (q (w 0x37c06e889100ea 0x743d784210042 0x86019879f0026 0x46c160830719b5) (w 0x16c40a78099072a 0x21a059c0130056 0x26401780570886 0x27c0a780750812))) (q (q (w 0x2cc06f80dd0512 0x1ebc0108c210f76 0xcc3cf8013003a 0x11c04786d68043) (w 0x1ed40a789fb006e 0x3bc01540218042 0x13a45dd402f8042 0x42459783650067)) (q (w 0x97c0eb80f30f4a 0x12bc3d88771072e 0x3132043c01d0f5e 0x2f7c476409f895e) (w 0x27c1af83651512 0xe5c165808704be 0x1ebc25787b10ee2 0xac017879f003a))))) (q (q (q (q (w 0x1ed2017c0210026 0x86010802f1256 0x97c1a982cb0cc9 0xe5c017c6e706d6) (w 0x4c05b8c73095a 0xac01086ed0dde 0x19a424e8658810f 0x1bcc373809f8cbe)) (q (w 0xfc41b58c530596 0x740ae86f1114a 0x1bbc3768087072e 0x21e01080130056) (w 0x1992059c4e1029d 0xce165836b0066 0xfc4165836b003d 0x1b9c0198c53114a))) (q (q (w 0x1bb437981d706d6 0xac009801d17aa 0x1bda00fc013016e 0x13b2010c021010e) (w 0x2ca019c42f085a 0x4c01083c10822 0x21e22b879e8043 0x4a059c2cd0f5d)) (q (w 0x1c32077c0210162 0x1e5424d820f0256 0x1dc43d8878f011a 0x2cc0778ba303ae) (w 0x16c4009801d010e 0x3be015825f0042 0x4c00e82b30f21 0x3bc377802b0042)))) (q (q (q (w 0xbe256802e8257 0x229462983f1013d 0xb2c25686e7005e 0xac6398ce306d6) (w 0x4ac07786ed0dde 0x1bb4671801e805f 0x3bc377802f026a 0x16c415f87b4803f)) (q (w 0x7e00f80210056 0x17ac2bc8add0a69 0x10fc181828908d2 0x124a017c01d0bee) (w 0x5840938509095a 0xbbc01b86b10236 0x27e256835f0592 0xfcc04f881b12f9))) (q (q (w 0x2df43d688ef07d6 0x7c22283950436 0x1e843d1876d0056 0x1e343768013003a) (w 0x22443ce409f8042 0x1e4410d839516fa 0x7c0108013003a 0x15bc43240ef813e)) (q (w 0x46e046825f041a 0x3be04f8c8b01dd 0x27c0778891016d 0x30c37e409f8026) (w 0x4c00f80ef0436 0xfac0e6409f813e 0x1e3404688d707e6 0x843b687a30f42))))))))) (q (q (q (q (q (q (q (q (w 0x7c015825f088a 0x4c00e809f03ae 0x3be60087908187 0x46c3c987690211) (w 0x111401080c301de 0x27c015801f04be 0x2b4a061c013003a 0x1b34077c1cf01e2)) (q (w 0x9242fb80d307ca 0x4c3c687ad11de 0x30c00f802b0042 0x34c07786d08213) (w 0x1f1c12483e50bee 0x3be00e87910572 0x10fc41d814508d1 0x34c36581cf01da))) (q (q (w 0x338c3ce892d0bee 0x84061810901de 0x27c015801f04be 0x44c09a80c38026) (w 0x1bb4373809f0056 0xd2c0a840ef8186 0x2ab42c584690aea 0x17dc017843f1076)) (q (w 0xa242cb885501a6 0x89c56e402f9076 0xbc4aa846b07ba 0x1bf42fb80ed087e) (w 0x4c06180ef04be 0x7e015809f003e 0xae046859900c1 0x843cb801d1229)))) (q (q (q (w 0x7e009801f0f4e 0x13c02b8afd0221 0x93c36680eb0043 0xfc41f486750d62) (w 0x166462e825f003e 0x5c3c6892f0102 0x1e8c009801d0f42 0x5c12f88570eda)) (q (w 0x1804594402f8026 0x7c0f8802f0f3e 0x1eb2017c78d0026 0x4c00f802f034a) (w 0x1804102402f9256 0x1e34017879f00c3 0x32017c01f0026 0x14bc08e84390386))) (q (q (w 0x9241f286cd013f 0x180400e85d111de 0xe5c2658017010e 0x30e00f8013005e) (w 0x7c061803d0f59 0x5c0178397010e 0x13c0a7402f8026 0x21e0c58012809f)) (q (w 0x741d78c3b0f89 0xbc00f80870bf6 0x1b9436240c38026 0x1ef43d784290c1e) (w 0x30c61d801d0eea 0x4c043801f0c02 0x23c35d40c3805e 0x29c01b80470d9e))))) (q (q (q (q (w 0x7c04386010186 0x21c30080b10026 0x82023c013003e 0x37405886bb0132) (w 0x180402380e501be 0x8600f8013010e 0x3240b28b0d0db9 0x24043dd86a111e6)) (q (w 0x180410d80210a76 0x4c0f880870bea 0x2d240cc4021803e 0x10740944047801a) (w 0x4c010801f0bf6 0xfc41f48200810f 0x39404387c50586 0x743de87750ba2))) (q (q (w 0x1eba04cc02f0026 0x7c00e809900c2 0x9cc01640998026 0x2a7c4f482ba805b) (w 0x9e40b540b18852 0xce01987f88187 0x21c1d780d384be 0x26405883970026)) (q (w 0x1dc2043c02f0042 0x376009801f00c2 0x37404380610f61 0x4c010801f0162) (w 0x2ca043c099005e 0x4c00e80b101b6 0x11140438021005e 0x4c20b802c8133)))) (q (q (q (w 0x8400f85d5003e 0x21c04c878f0026 0xb4069858c805b 0x743c887930ed2) (w 0xbc04c80870026 0x1b44300809e805b 0x4c00e80b30996 0x6fc04385d1003e)) (q (w 0x97c46b83e5008a 0xbc01682e7011a 0xbc0168ce30042 0x1162178c5a805b) (w 0x1eba043c92b0041 0x743e38791017e 0x21c0168013003e 0x1e7403087ba8133))) (q (q (w 0x11bc55d85e6813f 0xa1c11580470aea 0x27c25a85f50512 0x8404c82cb005a) (w 0x4c043801f005e 0x2660d784908043 0x7c016803d013d 0x21c010878f0026)) (q (w 0x1f1c01e87ae8043 0xb400f8013003a 0x8401782e711e6 0xb4671802e805b) (w 0x4c05b80218042 0xb461d86fc805b 0x121a017c0210dda 0x45427b835b10da)))))) (q (q (q (q (q (w 0xba043c2cb024a 0x27e009801f034a 0xa1c11582dd008d 0x17d401086ed0512) (w 0xbc25a801f0026 0x84375802d013e 0x1bbc030801e805b 0xb601680130042)) (q (w 0xb601680210dd5 0x7c00984cb064d 0xb401086ed05ce 0xbc07f86ee805f) (w 0x11e00f80130042 0x11c29d859903a9 0xfac33a86a9003e 0x4c00e86f1008a))) (q (q (w 0xfcc37986e70b32 0xb401086ed05ce 0xe6465c877880c3 0x1bcc3738ca900c2) (w 0x1bc40228047096a 0xb9c2cc8013003a 0x215c01086ed005a 0x1bb401682e704be)) (q (w 0xf437e40138042 0xbc377801f0026 0xd459b40138042 0x7e0c28ab6803b) (w 0x86287842b0bb1 0x10ac339831705ad 0x238445685c300ee 0x4c47a836b1356)))) (q (q (q (w 0x16cc3d3402d81ca 0x504022c7db005f 0x4c1b8802d0efa 0x4e425287a6805b) (w 0xb425484b71686 0x3543d6402d8026 0x8943d640478fc6 0x1f1c3ea8789008e)) (q (w 0xbba016c02d0fba 0x22b2023c2cf0076 0x4c28489ab0206 0x18cc0a0804501ca) (w 0x11600984b106e2 0x4c3f180190f59 0x325433781ec8033 0x6a40b68acf0466))) (q (q (w 0x22f446083530146 0x6412f867d11e6 0x3944d588ad0796 0x1f743c4836b008e) (w 0xb42588371008a 0x1abc00940198026 0x8542398b84805b 0x11600c87af0272)) (q (w 0x3cc3af808d07ed 0x215c2cc897d0146 0x1a2c01687b904be 0x4c25b87b10b86) (w 0x4a016c7b50a12 0x1fcc2184061818e 0x210407982910d2a 0x97c56886b312fa))))) (q (q (q (q (w 0x12dc022802d00c2 0x1ed43dd87b10ee2 0x1bb200cc0130032 0x84121402d81aa) (w 0xfc41f481c1110e 0x97c42b8599065e 0x1b9c378802d0df6 0x1bf437786f30dee)) (q (w 0x1bb2016c0190043 0x1bbc37e802d15b2 0xcea00cc0190dee 0x22b445b8bff011a) (w 0x12c55484bd13ea 0x4a016c013119e 0x5043ed402f805e 0x3ec0eb87dd005e))) (q (q (w 0x12f41b88aa901ca 0xb2017c0130032 0x2aa40a0402d81ca 0xbc06340458026) (w 0x740a340618026 0x194c104866d0c36 0x2aa425e85b70b76 0x277463e401d8026)) (q (w 0x97c0bb40778392 0x2aa4046827f016a 0x12c2cc80770826 0x7204fc013097a) (w 0x2804044808305a2 0x2aa404f879f068a 0x1dc3d88413110e 0x12f402587b50b32)))) (q (q (q (w 0xbc3dd80610026 0x230c010802f8032 0x6425e86ef0dfa 0x6601786f70026) (w 0x1b3403485910045 0x168c03f86ad16e2 0x860098039096e 0x56c06880590625)) (q (w 0xdac47a84b7116e 0x1f143d580e50026 0x6401c83970042 0x8600984b706e2) (w 0xd8419980f50d61 0xe411285d11152 0x23d42c18019078e 0x22b44e584b706e2))) (q (q (w 0x8400988b707d2 0x8e16f81968043 0x332010c0e50041 0x1f6c00c87c90ba2) (w 0x4c01087a70196 0xbe35687c48043 0x3944fa86bf116d 0xe4030c9ad0562)) (q (w 0x12c2c18019078e 0x1a60098021097a 0x35640de808316bd 0x2aa401f89f51396) (w 0x2ce07280b18026 0x1a43d380cb0fb6 0x4c01084bd06e2 0x127418980d08043))))))) (q (q (q (q (q (q (w 0xdac47a84b10596 0x21ba034c013116e 0x1b3403a848900e6 0x1a43d585a316e2) (w 0xe41cb88ad0842 0x12c41b583710032 0x1a607280130042 0x1a43d3807f0fb5)) (q (w 0x1a600980190072 0x2f6c2b785b50a41 0x22a42858a5f0472 0x272c45688b707d2) (w 0x12c41b5804706e2 0x1e9c3b680e50026 0x12c447a82b4808f 0x2cda039c2cb0026))) (q (q (w 0x23e4335872f10d6 0x12c44e5815b01ae 0x1df407282cb0026 0x1744034804700e6) (w 0xdc400c8039072e 0x11e00980210962 0x1172016c02d0f4d 0xe4016807f0596)) (q (w 0xb600984b106e2 0x12c402580610f4d 0x112c02940618026 0xb2c058827d06c6) (w 0x11c554802d00c2 0xe401084b106e2 0x4c2c18019078e 0xb61c78b2e8043)))) (q (q (q (w 0x8e2f582d90045 0x8c22180f5029d 0x182c1b082890047 0x1abc2c183c70072) (w 0x843d780130032 0xb1c1af827c808f 0xb2c29487f880a7 0x12dc2c1860b0512)) (q (w 0x643cf86af008e 0x8601080130f6a 0x174c4c1838f10f5 0xe8c029827d06ca) (w 0xd8422f8022808f 0x1fc2c183c70c16 0x1bb401c83970122 0x8437880130032))) (q (q (w 0x1861f484768047 0x56177801510f5 0x282400a85871669 0x184011849d0596) (w 0x1bbc376836b0122 0x1b9c15486f70de6 0x6401c83970042 0xec19440158026)) (q (w 0x174c05180a70106 0x15c358401986be 0x20413681df0043 0x15436680750146) (w 0x782011c40f01da 0x1f4358859100ae 0x18603a82f7039e 0x17c03e859103c1))))) (q (q (q (q (w 0x10f421c800d039e 0x384366807500c2 0x8e3d5802301be 0x13423982150749) (w 0x8c3c684170fd2 0x8e00a87a10f56 0x3ec0708c010139 0x13600984b703ae)) (q (w 0x16441608d1704c5 0x103c36686b1004e 0x3ec07080bd009a 0x12dc2c181d7027e) (w 0x1eac00980150046 0x197438d895e8047 0x19b40f6853f0686 0x23044f781c110ae))) (q (q (w 0x221c12f88410c26 0x1db41cb804d8b32 0x47440e405f8f5a 0xfdc1f283c901e6) (w 0x180c42b86cd0d16 0x97c07088410832 0xe5c3d6859900be 0x4c25b84450b06)) (q (w 0x1c0c3b4405f8b62 0x1ce3f4804c80d3 0x54011805f00d2 0x1e7410a82ea8163) (w 0x17c05880b58f8e 0x1e32058c0150046 0xa4413c87f303e6 0x97c19784190382)))) (q (q (q (w 0x1a425b8599110e 0x4c00a802300be 0x8c02f80b50162 0x81c06c405f802a) (w 0x2cdc01a83f7028e 0x19ac33b88d90d16 0x2aa425b864f0ca6 0x74041804b0026)) (q (w 0x12dc0258413110e 0x1f2a00ec0830026 0x121415883d90032 0x3164607810509ce) (w 0x27d4046801d08e6 0x4c55484b7007e 0x22400e40198f42 0xb04358401d9402))) (q (q (w 0x31640828473090a 0x28040408157003a 0x6404f878d01be 0x12c2cc84b700ee) (w 0x1e3420880130f42 0x111402f87ad013e 0x16c46528023002a 0xf8442340198046)) (q (w 0x9ec201835f06ca 0x84200ec4b708ea 0x8e00989110b52 0x740518c650c9d) (w 0x4c22284b70c66 0xd400f8d14806b 0x4c25b801502ea 0x123a01ac0190a12)))))) (q (q (q (q (q (w 0x200201fc48d031a 0x15bc2b3820d051e 0x4c25b8175007e 0xb3c59b405f8a12) (w 0x28404fc61b00d3 0x17c04680890106 0x5d425b86530cda 0x18202fc5090026)) (q (w 0x23449f878d0842 0x7c03380230ad6 0x1eac07086cd00be 0x18cc00a8445003a) (w 0x642848013096e 0x8a01ac03501be 0xd43d64023803e 0x221c0da805e806b))) (q (q (w 0x12dc31980730b32 0x6401a87ad0026 0x17e16782ae806b 0x148a011c5090045) (w 0x186c0eb817518ee 0x7450080890106 0x142402f8aa9088a 0x543d68013096e)) (q (w 0x1a6a00cc0350032 0x6200ec20f04be 0x9ac3d540198f46 0x17e11d86b0806b) (w 0x1d403e8021022d 0x8602a86cd039e 0xe401a85b105d1 0x1e8400a80190026)))) (q (q (q (w 0x1563d987aa806b 0x30d40e5853f007d 0x834275856f036e 0x174425b825f11b6) (w 0x4c02a827f0f46 0x1e8c00a8055003a 0x7601a80190eda 0x10fc17b81cf1849)) (q (w 0x3e436680f10be6 0x12dc3d58b1109ce 0x204010403f8026 0xd8401f85b10822) (w 0x8607680130072 0x4140938c790901 0x4fc0eb85230936 0x840af82891006))) (q (q (w 0x204244858301da 0x7401f85b10822 0x640098039006a 0x8ec34f4019802a) (w 0x32c017801d8b1a 0x8650080130032 0xd630b807f0fc5 0x100c1cf80f70c85)) (q (w 0xb542b78567041a 0xd144328023130a 0x2e401080350a12 0x6425b80150182) (w 0x14f417840218026 0xfdc17c8bb51572 0x19b4345864f0036 0x12dc00088410382))))) (q (q (q (q (w 0x13ac0098c7304be 0x5c43e3401b89d2 0x139c0fc81050036 0x236c1c4820d0422) (w 0x280413f844504be 0x21945a987e48037 0x2d942b7857114be 0x236c1c4820d09d2)) (q (w 0x8400d82cb04be 0x6e00c8015088a 0xd6c1b281371849 0x20c0448d288043) (w 0x7418c8bba8047 0x18c401082f110f6 0x163407686030046 0x42c180cb005e))) (q (q (w 0x30400d8089096e 0x5401a83450172 0xd45fc80130032 0x4c25b8019002a) (w 0x23e462482ec803b 0x4209802190f6 0x215a011c013096e 0x2104026841902fa)) (q (w 0x12dc551800104be 0x1b4a01ac5990026 0xdbc1f28255004e 0x27243c989d1139a) (w 0x12dc2d88001006a 0x13a40aa40358026 0x8c010859d06ca 0x14c02584b70002)))) (q (q (q (w 0x3cc1dd403f8026 0x5c401fc03f071e 0x22c436e80f11006 0x3243e3841104be) (w 0x111401a87d50c2e 0x2240408001002a 0x2a8c00e85b10106 0x4c25b80190036)) (q (w 0x1a940208022806b 0x42cc83451612 0x4c16584db096e 0x1d404786a08047) (w 0x2a2c01186dd0c2e 0x18c00984b70596 0x185c36e841101e2 0xd41658a8b0046))) (q (q (w 0x224041801d1546 0x6400a801b0102 0x1a7a00dc013096e 0x3b420880750b2a) (w 0x1fc00a8d270db6 0x4c00c801b0072 0x97408c401d9402 0x3844588ae51212)) (q (w 0x1a7a011c013096e 0x1f408b803580ae 0x10441b081cf00ea 0x9bc017404181e2) (w 0xb0434f404d8026 0x75c2918105090a 0x104404084731006 0x13440a86db01e2)))))))) (q (q (q (q (q (w 0x6400e807f005e 0x54009801b0072 0xe403f8040809b 0x2a2c36d80470026) (w 0x74040804d0596 0x400a80c10172 0x6c01c807f096e 0x84200ec0130032)) (q (w 0xe2020c8db060a 0x9a023c01300ba 0x8c36840278822 0x4c6398039047e) (w 0x7400d80470ba2 0x148c104803e8047 0x20c04480131552 0x8c6398a0103ae))) (q (q (w 0x7400c801b0ba2 0x142c59a8bde8037 0x23542c380f311fa 0x12dc00087f91306) (w 0x8e00982cb09b6 0x312013c255004d 0x142c2868b3504b6 0x161c0118571071e)) (q (w 0x12dc000898311aa 0x111400982cb09b6 0x7400c8015162e 0x1043e040198036) (w 0x4c2d987db04be 0x47445a82848037 0xc6c0be824f0dae 0x174442b83090c06)))) (q (q (q (w 0x97c3e084450b06 0x1f2420885b30fb6 0x4c3d380930f2e 0x7413787dc803b) (w 0x1e9c00a87c10036 0xc6c0be401b8032 0x215c11483090532 0x65200ec25f065e)) (q (w 0x15c006820300d6 0x73c0a7805b1a5e 0x200c00e87dd06c2 0x104436b8a010102) (w 0x12c12f892d01da 0x1f6c3cb801b097a 0x11143d385b30126 0x1f243be8013002a))) (q (q (w 0x643d3401b8032 0x20cc3eb89a0803b 0x2c24352866712ae 0x9fc16584b103c6) (w 0x1cbc01040238026 0x1a9401188f90112 0xb2c25881e31612 0xb6a01cc0131532)) (q (w 0xfdc5ef8687066a 0x184c2dd831b16ca 0x97c144843f0b4e 0xb2c3ed80390fba) (w 0x111400e85b30126 0x643e4877d002a 0x66009801b0962 0x164324401b8dda))))) (q (q (q (q (w 0x70413c88d309d2 0x1b9c19785990612 0x97c37b86f10de6 0x6400d83b70df6) (w 0x7413786fc803b 0x1aca00ec0190de2 0x24415486f30dce 0x6400e86f70716)) (q (w 0x301a01cc01b0026 0xfe13f820d083e 0x1b9c597850b11a9 0x14f459040418596) (w 0x204020c04102f6 0x16ec1f28b65007e 0x169c4438613166a 0x111422f825f087e))) (q (q (w 0xaa437986e7002a 0xe2c04886eb0596 0x6c009801d0dee 0x7600c80390dfa) (w 0xefa01cc0e91081 0x52417283bd005a 0x5b41af8365035a 0x66c12386e7023e)) (q (w 0xf94012402d83ae 0x76401c802d0b6e 0x160c34180df08e6 0x1bcc37b82a9088a) (w 0xedc37d86f1003a 0x5400d80930dd6 0x242012c0190026 0x1bdc009801b0716)))) (q (q (q (w 0x102016c0250032 0x16e404083e516ca 0x2cd4013869b0b76 0x111421f85a7110e) (w 0x76435e82cb002a 0x117c2c1838b0dd6 0xb400d8bf90dfa 0x1bdc379801d004a)) (q (w 0x6437380130552 0x6600887ac802b 0xdc002401b8026 0x7605d80a90dba) (w 0xa12012c1e70f59 0x4c01785511096 0xb144bf4027802a 0xac40a383d9024e))) (w 0x13cc4d38685020a 0x9c00a804b097a 0xb63d587a10026 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,69827377356839),(2,8892371065211611840552),(4,426017),(5,1148550411634614312),(6,14631420108),(7,8892253969422276272168),(8,17114497145),(9,983093),(10,1966133),(11,16711123030),(12,116556689252438),(13,116556688965685),(14,42207877498863427774734309982061404180),(15,508967238012215341),(16,144297005364055403700624823658506560274436),(17,314474552821523209207316652052),(18,8892371098745441009704),(19,68176566460456),(20,1842008535035281433),(21,38388006963232794751598617),(22,558502434658754585),(23,126452159684710),(24,1324083581899038729),(25,2576175536713918170370281612787772),(26,138548197040252),(30,17114734817),(33,18777495598732707489532599266479063046),(34,38388006936217794057150489),(39,9731907624),(40,9194995753),(47,127007887900712),(50,2271793298505211346592743012057097),(52,97926828775469236382392324),(54,76170628607400296552956028),(55,38387527302855832113790980),(56,76170517976495792168534069),(59,38387896287282397079478280),(60,14942331120250841038918),(61,8892312542607792283784),(63,139102516093015),(67,633898146454814912274412265512),(72,558512880086581272),(73,123703179010133),(74,382828510462550021),(75,10000310324),(76,4095645615356193062959),(77,14295408692),(78,1139534415010627600),(79,8215178106060255165714967904190468),(85,140203706269883),(89,37782843009597784302362649),(96,68177841971287),(97,38387527334371132289957932),(100,139649050722388),(101,1139477233024032821),(102,311998672964326893837600751641),(103,4575283467173465800748),(107,563003285842878496),(113,309518863065059534166198542389),(115,1148550411231936725),(126,9408924972660920205352),(128,1085494518420775117),(134,140204712927284),(135,1315079681447600132),(139,76170443977821176980406325),(144,65289853351369484025176124),(145,11074052148),(152,1324083581899038726),(153,4686017986908496977961),(156,15503515688),(157,172884213855158275206949467531050299596841),(158,3489996825),(159,136351857418281),(160,38388006936217794929664025),(161,77077802695573816133271718),(166,53332018831392),(167,132),(169,37783064275932384474791956),(172,72845455315073572302602373),(173,53332153065504),(181,4132561606655657492524),(183,139103255036000),(185,1842040974185308206),(186,8523726907),(189,495453140528382039),(190,8214690355266556165292223898001429),(201,17614380554937998130765411898324729922),(211,572014334193311791),(213,309519165997400627436425879556),(217,33853944744784538091667500),(218,69827377815599),(224,69827377463343),(232,32988368936977),(233,9408965508354289418326),(241,572025879065714767),(245,132503030603816),(253,70123748560647611488903220),(254,1466420),(255,16175145000),(267,132506789404712),(270,12415565864),(271,846774597487591476),(272,139102516609076),(273,171520924371698959144977180292695021789202),(276,38388006927186405009727496),(279,436896998315434009),(280,139104395993174),(281,2150190460838805019495259122638869),(282,8560027909265772159036),(283,16711622708),(285,127007888285736),(287,15503892520),(288,14942245541958624911366),(293,2271892347914856037619194072154128),(297,21104009731681974328596775695320186921),(300,468421095859625989),(304,140204578291884),(307,140204713058493),(308,101165002293288),(312,16980090932),(318,544979540074897433),(320,1148550411701772328),(321,1153061708514443436),(326,152464114761132892238154662332372349370384),(329,132503634845841),(332,1819524075560099884),(336,4685941425711475925000),(338,563009333156831302),(341,17614360265098335838291605338993270809),(361,2150175607070118130811845394767890),(369,544997683157966889),(371,8322211925),(378,1567320846489067604),(381,15053020595190753755202),(388,69827377856572),(393,57180846399558),(405,120411020501140),(407,4686036000755170132021),(410,468430991934496847),(417,1842030525603495980),(418,69826572378191),(419,8275485593014081778220100504617026),(423,140204511387838),(426,544992185599828009),(432,17114554581),(441,117107988004888),(462,9999482905),(465,463918594938707993),(468,7315234848),(475,1139466786656657432),(488,139103321325654),(492,544974042382540825),(517,309514329667076999896671682592),(537,314474553042897657137050665020),(559,105011750051864),(586,563017027187785773),(591,4161118240),(594,8560329672983143260247),(621,66527634972742),(623,140203303690415),(626,554003234286264358),(630,2576175536713659888930002244747324),(631,1639371844329504812),(652,37783433377478385121165357),(653,13503584177088541343790),(667,9408924968812025708689),(677,53330340872217),(686,53330340814865),(687,468430990793367584),(697,132506654990534),(706,468399103009914905),(708,1892404),(710,16913170556),(731,68725651234869),(741,9335178533711067709628),(745,3556974597),(772,1148550411231813822),(776,118761551667348),(777,68727664902197),(779,1144038014638342265),(781,1823994134176776196),(782,1842008532686258180),(788,3219739),(790,1044962122311278799),(792,8523571287),(796,3252517),(797,1035951623581409382),(799,3350821),(801,32038674249289998237229062),(805,1769972931565568044),(806,743160462191173657),(807,1783483730447679532),(808,9999646744),(809,1819512527466643500),(815,11953958580309893677126),(819,572025875709927444),(822,3318085),(826,14942340130748496445506),(830,68723033874464),(832,2271892347914856037619194541916176),(840,1580799754298769412),(847,16912515196),(850,572025879132741702),(856,1081430),(857,314474553079791146386464628802),(861,15033466976),(879,2150158270771006118242927549612052),(910,572025878663061551),(923,563017029201076269),(925,104465954127911),(937,9445818464106941522125),(955,218259367059460),(957,101167016222772),(961,16644079736),(963,139104395993140),(999,20605184110272963916698432820180697120),(1003,468430990793498671),(1011,1139548160517644476),(1020,6912983127),(1023,959367887646138420),(1031,1130524467246309524),(1040,4464621033075656753200),(1046,2875675),(1049,262470492037476332793191841836),(1050,14499438108649850052614),(1065,38388006927186405009727526),(1067,69827377725500),(1076,572010484829143110),(1082,9664012297),(1086,13429792697192867651637),(1092,9335137992517053178016),(1105,69827377856604),(1111,62126433837088),(1113,572010485164728345),(1117,53330475188249),(1125,1121528810715463766),(1130,495453140528324678),(1132,1787965337157812228),(1135,1139532216054784096),(1139,1044959372659425413),(1140,990910679573102644),(1145,563003285439946777),(1148,14610298737421724516418),(1150,68725651431484),(1153,1153060607929049209),(1168,3837386660635610390535),(1173,6509895705),(1175,6509764628),(1217,6912925778),(1229,140754200436920),(1238,508963939007627272),(1243,4685972947612547407904),(1247,572010485097603104),(1253,68725986926624),(1258,69827176046639),(1266,468430992672809039),(1269,8523595835),(1271,69827377455136),(1274,22542136057876),(1280,2751668244),(1285,69822209974304),(1289,68725584339012),(1291,68722496839697),(1296,68722496970784),(1308,1148557009375371469),(1356,6912925715),(1361,712771),(1364,8120721449),(1370,562979093835259945),(1372,1787965337627672585),(1383,15089733919008555704326),(1386,140203907670241),(1389,6979870728),(1391,69827377520690),(1399,123153825849411),(1402,140203907670222),(1412,69825901322327),(1413,1139533859148005463),(1419,67),(1432,88859885128367218314510342),(1439,119860593524760),(1458,51133398310982),(1477,88255421988844984502124548),(1488,69822142816288),(1523,69824827506767),(1533,2535563671855448907461402672087084),(1538,309519165997544756919495245870),(1543,68726724976693),(1552,572019281996005463),(1557,554003234286264407),(1564,53330475089945),(1565,69825901371479),(1583,2147688455),(1585,204817),(1590,1819512527668027438),(1593,8389484597),(1610,8389492795),(1617,140203907670214),(1683,1677885457),(1705,4685981960860659482665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2610774 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x49c0a3810b00dd 0x12f429d84bf094a 0x10a4009804b1552 0xe62e9806e806f) (w 0xde0098037005d 0xb1413e831107b1 0x84080800d0ae6 0x20c210842f00e2)) (q (w 0x29431880390102 0x2aa425e853b0ba6 0xb9c07680130096 0xdc3dc858d0182) (w 0xbc01380cb002a 0x9a010c013005a 0x2b543dc40279256 0xbc01087e3004e))) (q (q (w 0x4c00a802d0196 0x275400181488043 0x199c0b540038b32 0x1664309831b0382) (w 0x1e82013c25f10ae 0x14ec015878d00be 0x30a016c021002a 0xcbc017c8570636)) (q (w 0x8a4001825f0c26 0xb425e8aa90096 0x842cc80150a76 0x199c0a940038026) (w 0x97c42b831b0382 0x1aea016c5990c26 0x5043d7878f0476 0x14ec0158aef18e6)))) (q (q (q (w 0x18c45f384ec806f 0x5f414c84950ae2 0x31cc1978279004e 0x184c12f88570636) (w 0x111458b80278b32 0xde29d802b006e 0x2aa40228001004d 0xc6398037097a)) (q (w 0x8400980150a76 0x23cc02f878c8007 0x1e84012879f0f42 0x2b54495879e804b) (w 0x5401287a10f5a 0x3f2012c0030042 0xb4c3bb40278286 0x102c47c80890106))) (q (q (w 0x56c4e586df006f 0x1dd43d780e501ae 0x7201ccc7304be 0x3240ad89cb006e) (w 0x1eec11780e501ae 0xe4639825f0f12 0x5401c82170502 0x7601280030042)) (q (w 0x1f1c31d843f01cd 0x13c00240378026 0x1463186dc800b 0x7401b80930192) (w 0x540098003004a 0x5400e80370016 0xdc01c40058006 0x7663980b28017))))) (q (q (q (q (w 0x137c0908261069d 0xa240a78ca3097e 0x541e387bb0f1e 0xde009858304be) (w 0x11cc25f88e7029d 0xdc56a86170192 0x2804040800b003a 0x9400284bd0002)) (q (w 0x4c00a80210006 0x69c13d8c388007 0x1eac118879e800b 0x29a005c015125e) (w 0x394041854b00ca 0x7600984b1000a 0x19b430d8ab900d1 0x95c63680218c9e))) (q (q (w 0x22404687a3003a 0x4c25880050106 0x123c17289b6803b 0x20d432081311662) (w 0x29c00984b10076 0x152c0c1820b0ade 0x39400e825d093e 0x1db400984b1000a)) (q (w 0x76336809e800b 0xa7413d829900ca 0x2ba012c4b1052e 0x27ac2d0824507aa) (w 0x195c314864b03ee 0x69c01bc29503ba 0x28400e8299052a 0x4c258802501c2)))) (q (q (q (w 0xe60418089011a 0x8625880210ca5 0x12c401081a71415 0x1a44218403b8026) (w 0x167c27289e5025e 0x145c2ef85db0ace 0x284147801d18da 0x12c401c82570076)) (q (w 0x22404680130f46 0xea01cc0050106 0xf5c119403b84ae 0xb8417285d7063a) (w 0xc459880ad091e 0x190431580a705ea 0x2b3c41a88d90d1a 0x22404680130962))) (q (q (w 0x15bc2b88c5f0106 0x60c0c3820b0ad6 0x1e8c24f829d0752 0xc612e816702d2) (w 0x240c00788890019 0x1b343c688df0bfe 0x1eac01880df0f3e 0x4c01c825d03a2)) (q (w 0xc0058005011a 0x163b680150a76 0x2e0da89ef0041 0x28401b801d0531) (w 0x6d4258800b01c2 0x20c044825f0056 0x53a005c013005a 0x37c366811700ae)))))) (q (q (q (q (q (w 0x2c0c0867d142e 0x97c42b83e50b62 0x1e8c002802d0102 0x2e00a853b0006) (w 0x2840fb867d0c85 0xa9c56d8adf0922 0xb400582a3000e 0x14ec3d18005036a)) (q (w 0x4c00184b1002a 0x1eb401e879e800b 0x10742e581d2800f 0x168c51c828904ce) (w 0x2e3d5801b0f5a 0x2c00387a30199 0x1600a853b000a 0x1f3a005cb0b0f71))) (q (q (w 0x10a407288b302b6 0x6e03f809c801f 0x7ac1c0803500d9 0x3c005801b0db6) (w 0x12c400080231a4e 0x4c16584db1612 0x4c01d80248017 0x6e2b88982801f)) (q (w 0x97414e81830416 0x40448a99001e 0x4c16584db0962 0xbbc217824a801f) (w 0x38405087f905da 0x2c240058c3b001e 0xb2c26d84b10a76 0x264111400b8026)))) (q (q (q (w 0x23542b6838f0682 0xb2c25887f91306 0x2c007c0131532 0x540028aa30a76) (w 0x2e50080058006 0x2aa4258801d0ca5 0x224046804b0026 0x20b4057401d8106)) (q (w 0x91428a83d50862 0x9e42d081751176 0x8612b81f713d6 0x8400e81070b09) (w 0x4c25882a10f46 0x1a00ec0830096 0x54005801d1256 0xa2003c0050006))) (q (q (w 0x10a417d868101c2 0xc44155853b1612 0x9f419a8aa90746 0x4c16584db0962) (w 0x145548007001e 0x5429d80130006 0x160e0802e8007 0x1baa003c0030dd9)) (q (w 0x12943778093047e 0x5437882170272 0x2e00980070006 0x85c09c845f004d) (w 0x1bec00586fd0a3e 0x4c3788007076e 0x64a005c003002a 0x1fe44c188fd0626))))) (q (q (q (q (w 0x4c25880010596 0x24412f86f30dce 0x12c400380030002 0x1d4a007c0130016) (w 0x10dc0bd800d0a0e 0x7fc04382830842 0x21a2006c6090bf2 0xca00ec5990e6e)) (q (w 0x97c00984b10002 0x1bf422f800c8043 0x24400786ef0042 0x2c25880070002) (w 0x1bcc37380150026 0x4ec2db400b8006 0xc22006c013097a 0x1ea002c433000a))) (q (q (w 0x2ac0ac829300a2 0x12fc221862d00d6 0x1af40758af508e6 0x97c375855d06c2) (w 0x2c25e80010122 0x5428f80070026 0x1bba007c0030de2 0x1bc400a800f15aa)) (q (w 0x7d439d400f8006 0x1424a827710a6 0x3c37e85990866 0x14ec2c1825f027e) (w 0x24437986e7002a 0x12f400380030002 0x194a002c0130016 0x12f4000871d001a)))) (q (q (q (w 0xa84419400d8026 0x1a9414680e30092 0x19d40068013097a 0x458481e30d4a) (w 0x361658013097a 0x5ac32f82a5068d 0x19bc16580130002 0xcd403c400f8686)) (q (w 0x2d9443e81b30d52 0x42db8c0f0626 0x861658013097a 0x8a400e80490519) (w 0x2c240f186a5001a 0xb2c00984bd0002 0x71c3eb8294801b 0x16ec28d8c2a803b))) (q (q (w 0xd0c17983130d6a 0x4c25e8021001e 0x2ad2006c00d0596 0x97c00e800d0036) (w 0x404880050596 0x1bcc00584bd000e 0x5429d80030dce 0x443ce40018026)) (q (w 0x413887e68007 0x7f43ff869e800b 0x4f410e40078002 0x1e00086fb000e) (w 0x2e003807f0dd9 0x9a404080090145 0x2e000800b043a 0x20420e880f0009))))))) (q (q (q (q (q (w 0x1bb400580e513ea 0xf1c00384f300fe 0x23a2002c4450b06 0x12c4d682b1083a) (w 0x12e42228583078e 0x1bb400580050f4e 0x16000800700fe 0x26c138864d043d)) (q (w 0xf440eb81fd0002 0x2c37680050f3e 0x16000800700fe 0x7f410e87ff0f05) (w 0x3600280010017 0x34002892b0df1 0x3c3c387b6801f 0x4600080050fbe))) (q (q (w 0x151c1298191115d 0x1f0c6108509085a 0x75c3c085890012 0x1ea400084bb068a) (w 0x1400680110fb2 0x3408687e0801b 0x143ef800f0f6e 0x8dc11040058002)) (q (w 0x1600380050002 0x410e837304d1 0x325445784ee800f 0xbec41986a902e6) (w 0x28842af80d70cea 0x2cfc00483331396 0x1404d86110656 0x1bc416586f3097a)))) (q (q (q (w 0x42c486e7000e 0x3637686ef078e 0x2c2435289ef1065 0x3e165855f03c6) (w 0x21d437b85370df9 0x28841768043001e 0x10441d980090562 0x1bcc25e86e70136)) (q (w 0x124409680010596 0xe1c2b6838f0722 0x260c46a84210682 0x12f437882cb0ff2) (w 0x1c0028589001a 0x9a2002c0010dda 0x1e000821d0136 0x1a006c0010279))) (q (q (w 0x160008005027a 0x1400540078df2 0x4003813d0002 0x7f43ff814e800b) (w 0x160008005046e 0x411a81fb1145 0x2e000821e800f 0x43a007c00103f9)) (q (w 0x409140118002 0x56000877a8027 0x194200dc0011715 0x42c4401d8002) (w 0x8e00082368043 0x6aa012c001012d 0x400440278002 0xa6000821c8013))))) (q (q (q (q (w 0x6a000c00104d1 0x21431f861d025a 0x301428c401b8116 0xe84509835f17f6) (w 0xae15b808b04b2 0x1ea2001c0030f31 0xac01340198032 0x52c03b81751aa6)) (q (w 0x75c284804b0976 0x1437540278b32 0xa400e80008057 0xa41ce8000803b) (w 0x53a000c01d0012 0x33a00ac00f002a 0x5d44108d53003e 0x75c00488af1742))) (q (q (w 0x762848001095e 0x4cc0a6801b05f5 0x4259804b13ea 0x248412089f48037) (w 0x4c012800a803f 0x8c46587a68017 0x5bc4df801a804b 0x1e8c004858d07a2)) (q (w 0x1bb401087a10eda 0x1400c87a90f1a 0x18e4008801e8037 0x28844f7864f0ca6) (w 0x12cc5d080950036 0x1e3400487a90032 0x1e843b687a3000a 0x4600086ed0042)))) (q (q (q (w 0xfbc3588013000d 0x266c26586010f3e 0x440118017004a 0x1e002878d0f4e) (w 0x8437883550df1 0x34003802b0002 0x3c00540078002 0x3601180148017)) (q (w 0x9c00e4007800e 0x1db43d087a90032 0x14376878d0f46 0x3e00080070042) (w 0x1c25786b30039 0x1e443cc80030002 0x8400287930ed2 0x9540054003801e))) (q (w 0xc1718783115e 0x1c0048001001e 0x1a 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h36 h44 h58 h59 h64 h75 h78 h79 h91 h96 h100 h114 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610774 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 (R u91 Z1274 91) 121),Z2356,Z3307⟩,⟨Z459,(R u91 Z1592 91),(R (R u114 Z2589 114) u122 122),Z3689⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R u114 Z2797 114),Z3982⟩,⟨Z1076,Z2057,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4097⟩⟩,⟨⟨(R u65 Z64 65),(R Z1340 u122 122),Z2382,Z3352⟩,⟨Z576,(R u37 (R u1 Z1666 1) 37),(R Z2642 u123 123),Z3774⟩,⟨(R u114 Z928 114),(R u101 Z1933 101),Z2838,Z4006⟩,⟨(R u85 Z1111 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3118 57),(R Z4126 u107 107)⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1452 21),(R u79 Z2424 79),Z3500⟩,⟨(R u78 Z718 78),(R u114 Z1758 114),(R u114 Z2675 114),Z3899⟩,⟨Z992,(R u37 Z1972 37),Z2872,Z4025⟩,⟨(R u85 Z1171 85),Z2261,Z3198,Z4150⟩⟩,⟨⟨(R u78 Z290 78),(R u32 Z1515 32),Z2478,Z3608⟩,⟨(R u32 Z794 32),(R u36 Z1822 36),(R u101 (R u85 Z2742 85) 101),(R Z3921 u76 76)⟩,⟨Z1039,Z2019,Z2909,Z4046⟩,⟨Z1215,(R u101 Z2320 101),Z3239,Z4166⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1305,(R u78 Z2362 78),(R Z3315 u96 96)⟩,⟨Z473,(R u91 (R u79 Z1598 79) 91),Z2594,Z3746⟩,⟨Z895,(R u101 Z1896 101),Z2811,Z3990⟩,⟨(R u21 Z1080 21),(R u57 Z2067 57),Z3097,Z4101⟩⟩,⟨⟨(R u65 Z69 65),(R u91 (R u75 Z1375 75) 91),Z2388,Z3443⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2647,Z3816⟩,⟨Z942,(R u101 Z1937 101),Z2842,Z4010⟩,⟨(R u21 Z1131 21),Z2154,(R u121 Z3143 121),(R Z4130 u107 107)⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1481 85),Z2439,Z3506⟩,⟨(R u78 Z722 78),(R u36 Z1771 36),Z2682,Z3905⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1986 101),(R Z2882 u184 184),Z4030⟩,⟨Z1189,Z2276,(R Z3206 u122 122),Z4154⟩⟩,⟨⟨(R u79 Z334 79),Z1533,Z2485,Z3632⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2767,(R Z3927 u76 76)⟩,⟨(R u21 Z1046 21),Z2026,(R u57 Z2924 57),Z4081⟩,⟨Z1224,Z2332,(R Z3260 u123 123),Z1224⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2368 78),Z3319⟩,⟨(R Z480 u14 14),(R u32 Z1614 32),(R (R Z2618 u59 59) u179 179),Z3753⟩,⟨Z920,(R u37 Z1906 37),Z2815,Z3996⟩,⟨(R u21 Z1085 21),(R u57 Z2080 57),(R (R Z3101 u122 122) u123 123),Z4117⟩⟩,⟨⟨(R u1 Z91 1),(R u91 (R u75 Z1384 75) 91),(R Z2404 u15 15),Z3473⟩,⟨(R u79 (R u78 Z647 78) 79),Z1712,(R u36 Z2655 36),Z3823⟩,⟨(R Z957 u27 27),Z1957,Z2852,Z4014⟩,⟨(R u21 Z1144 21),(R Z2167 u122 122),Z3158,Z4135⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R u85 Z1493 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u79 (R u75 Z757 75) 79),Z1782,Z2691,Z3911⟩,⟨Z1022,(R u101 Z1996 101),Z2887,Z4036⟩,⟨(R u32 Z1196 32),(R u37 Z2287 37),Z3211,Z4158⟩⟩,⟨⟨(R Z379 u136 136),(R u78 Z1545 78),(R Z2511 u50 50),Z3644⟩,⟨(R u78 Z818 78),(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2778 u50 50),(R Z3933 u76 76)⟩,⟨(R u85 Z1061 85),Z2031,(R u57 Z2928 57),Z4085⟩,⟨(R Z1233 u96 96),Z2343,Z3292,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1336 u122 122),Z2372,Z3323⟩,⟨(R u78 Z503 78),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2630,Z3757⟩,⟨(R u114 Z924 114),(R u37 Z1911 37),Z2829,Z4000⟩,⟨(R u85 Z1107 85),Z2135,(R u57 Z3106 57),Z4121⟩⟩,⟨⟨Z149,(R u91 Z1429 91),(R u79 Z2412 79),Z3491⟩,⟨(R u78 Z705 78),(R Z1737 u50 50),Z2665,Z3866⟩,⟨(R u91 Z971 91),(R u37 Z1961 37),Z2858,Z4020⟩,⟨(R u85 Z1159 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4139⟩⟩,⟨⟨Z285,(R u32 Z1504 32),Z2466,Z3557⟩,⟨(R u79 Z764 79),(R (R (R Z1813 u67 67) u100 100) u107 107),(R u37 (R u21 Z2716 21) 37),Z3915⟩,⟨Z1035,Z2009,Z2903,Z4041⟩,⟨Z1201,(R u101 Z2304 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4162⟩⟩,⟨⟨Z403,(R u32 Z1557 32),(R u114 Z2580 114),Z3665⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1882 37),Z2793,(R Z3937 u76 76)⟩,⟨(R u85 Z1066 85),Z2047,(R u121 Z2941 121),Z4092⟩,⟨(R u57 Z1245 57),(R Z2352 u14 14),Z3298,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1288,Z2358,(R Z3312 u96 96)⟩,⟨Z462,(R u79 Z1595 79),(R (R u114 Z2591 114) u122 122),Z3690⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),(R u114 Z2798 114),Z3983⟩,⟨(R u21 Z1077 21),(R Z2058 u100 100),Z3052,Z4098⟩⟩,⟨⟨(R u65 Z65 65),(R u91 Z1369 91),Z2383,Z3385⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),(R Z2644 u123 123),Z3810⟩,⟨(R u114 Z929 114),(R u101 Z1934 101),Z2839,Z4007⟩,⟨(R u85 Z1112 85),Z2144,(R u121 Z3132 121),(R Z4127 u107 107)⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1458 21),(R u79 Z2428 79),Z3501⟩,⟨(R u78 Z719 78),(R Z1760 u100 100),(R u114 Z2677 114),Z3900⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1974 37),Z2875,Z4027⟩,⟨Z1180,(R (R (R Z2271 u76 76) u100 100) u107 107),Z3199,Z4151⟩⟩,⟨⟨(R u78 Z291 78),Z1518,Z2482,Z3610⟩,⟨Z795,(R u36 Z1824 36),(R u101 (R u85 Z2745 85) 101),(R Z3922 u76 76)⟩,⟨Z1040,(R u36 Z2022 36),Z2910,Z4047⟩,⟨Z1218,Z2325,Z3241,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2365 78),(R Z3316 u96 96)⟩,⟨Z474,(R u79 Z1599 79),Z2613,Z3747⟩,⟨Z897,(R u101 Z1898 101),Z2812,Z3991⟩,⟨(R u21 Z1081 21),(R u57 Z2070 57),Z3098,Z4102⟩⟩,⟨⟨(R u65 Z70 65),(R u91 Z1378 91),Z2390,Z3445⟩,⟨Z618,(R u101 (R u65 Z1698 65) 101),Z2652,Z3817⟩,⟨Z943,(R u101 Z1938 101),Z2849,Z4011⟩,⟨(R u21 Z1133 21),Z2158,(R u121 Z3144 121),(R Z4131 u107 107)⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1482 85),Z2444,Z3517⟩,⟨(R u78 Z723 78),(R u36 Z1773 36),(R u114 Z2684 114),Z3907⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1987 101),(R (R Z2883 u64 64) u184 184),Z4031⟩,⟨(R u32 Z1191 32),(R u37 Z2278 37),(R Z3207 u122 122),Z4155⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1536 78),Z2486,Z3635⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2768,(R Z3929 u76 76)⟩,⟨(R u21 Z1050 21),(R u36 Z2028 36),(R u57 Z2925 57),Z4082⟩,⟨Z1227,Z2335,(R Z3262 u123 123),Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1319,Z2369,Z3320⟩,⟨(R Z481 u14 14),(R u32 Z1620 32),(R (R Z2619 u59 59) u179 179),Z3754⟩,⟨Z921,(R u37 Z1907 37),Z2816,(R Z3997 u107 107)⟩,⟨(R u85 Z1103 85),(R u121 Z2096 121),(R (R Z3102 u122 122) u123 123),Z4118⟩⟩,⟨⟨(R u1 Z92 1),(R (R u91 Z1389 91) u123 123),(R Z2406 u15 15),Z3475⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1723 36),Z2656,Z3824⟩,⟨(R Z962 u27 27),Z1958,Z2853,Z4015⟩,⟨(R u85 Z1156 85),(R Z2168 u122 122),Z3167,Z4136⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),Z1496,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u79 (R u75 Z761 75) 79),Z1784,(R Z2698 u100 100),Z3912⟩,⟨Z1026,(R u101 Z1997 101),Z2888,Z4037⟩,⟨(R u32 Z1197 32),(R u37 Z2290 37),Z3225,Z4159⟩⟩,⟨⟨Z400,(R u78 Z1546 78),(R u121 (R u114 Z2516 114) 121),Z3649⟩,⟨Z830,(R u37 Z1873 37),(R u114 Z2790 114),(R Z3934 u76 76)⟩,⟨(R u85 Z1062 85),Z2035,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4086⟩,⟨(R Z1234 u96 96),Z2346,Z3293,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1337 u122 122),(R u78 Z2373 78),Z3325⟩,⟨(R u78 Z504 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2636,Z3765⟩,⟨(R u114 Z925 114),(R u37 Z1913 37),Z2830,Z4003⟩,⟨(R u85 Z1108 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3111 57),Z4122⟩⟩,⟨⟨(R u36 Z150 36),Z1435,Z2416,Z3493⟩,⟨(R u78 Z707 78),(R u114 Z1755 114),(R u36 Z2666 36),Z3868⟩,⟨(R u91 Z980 91),(R u37 Z1969 37),Z2859,Z4021⟩,⟨(R u85 Z1167 85),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4140⟩⟩,⟨⟨Z286,Z1507,Z2472,Z3559⟩,⟨(R u79 (R u75 Z767 75) 79),(R (R (R Z1815 u67 67) u100 100) u107 107),(R u37 (R u21 Z2719 21) 37),Z3916⟩,⟨Z1036,Z2011,Z2906,Z4043⟩,⟨(R u32 Z1202 32),(R u101 Z2307 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4163⟩⟩,⟨⟨Z404,(R u32 Z1562 32),(R u114 Z2583 114),Z3666⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),Z2794,(R Z3938 u76 76)⟩,⟨(R u85 Z1068 85),Z2051,(R u121 Z2942 121),Z4093⟩,⟨(R Z1256 u27 27),(R Z2353 u14 14),Z3301,(R Z1256 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1294,(R u78 Z2359 78),(R Z3313 u96 96)⟩,⟨Z463,(R u91 (R u79 Z1596 79) 91),(R (R u114 Z2592 114) u122 122),Z3742⟩,⟨Z883,(R u101 Z1894 101),Z2803,Z3984⟩,⟨(R u21 Z1078 21),(R Z2060 u100 100),Z3095,Z4099⟩⟩,⟨⟨(R u65 Z67 65),(R u91 Z1372 91),Z2385,Z3412⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z3811⟩,⟨Z930,(R u101 Z1935 101),Z2840,Z4008⟩,⟨Z1129,Z2145,(R u121 Z3137 121),(R Z4128 u107 107)⟩⟩,⟨⟨Z158,(R Z1470 u157 157),Z2435,Z3503⟩,⟨(R u78 Z720 78),Z1765,Z2678,Z3901⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1983 u167 167),(R (R Z2880 u64 64) u184 184),Z4028⟩,⟨Z1182,(R (R (R Z2273 u76 76) u100 100) u107 107),Z3204,Z4152⟩⟩,⟨⟨(R u78 Z293 78),(R Z1525 u14 14),Z2483,Z3612⟩,⟨(R u32 Z796 32),(R u36 Z1825 36),(R u101 (R u85 Z2746 85) 101),(R Z3923 u76 76)⟩,⟨Z1041,(R u36 Z2023 36),Z2911,Z4048⟩,⟨Z1220,Z2329,(R Z3258 u123 123),Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2366,Z3317⟩,⟨Z475,(R u32 Z1608 32),(R (R Z2615 u59 59) u179 179),Z3749⟩,⟨(R Z906 u50 50),(R u101 (R Z1904 u69 69) 101),Z2813,Z3992⟩,⟨(R u21 Z1082 21),(R u57 Z2074 57),(R (R Z3099 u122 122) u123 123),(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z71 65),(R u91 (R u75 Z1379 75) 91),Z2394,Z3446⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 (R u65 Z1703 65) 101),(R u36 Z2653 36),Z3820⟩,⟨Z946,(R u101 Z1939 101),Z2850,Z4012⟩,⟨(R u21 Z1140 21),(R Z2164 u122 122),(R u121 Z3150 121),(R Z4132 u107 107)⟩⟩,⟨⟨Z162,(R u85 Z1488 85),Z2450,Z3519⟩,⟨(R u79 (R u75 Z755 75) 79),(R u36 Z1774 36),(R u114 Z2686 114),(R Z3908 u107 107)⟩,⟨Z1016,(R u101 Z1988 101),(R (R Z2884 u64 64) u184 184),Z4032⟩,⟨(R u32 Z1193 32),(R u37 Z2281 37),(R Z3209 u122 122),Z4156⟩⟩,⟨⟨(R u79 Z346 79),(R u78 Z1543 78),Z2487,Z3639⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2769,(R (R Z3930 u76 76) u107 107)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2029 36),(R u57 Z2926 57),(R Z4083 u107 107)⟩,⟨(R Z1229 u96 96),Z2340,(R Z3263 u123 123),(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1325,(R u78 Z2370 78),Z3321⟩,⟨(R Z484 u14 14),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2626,Z3755⟩,⟨(R u114 Z922 114),(R u37 Z1908 37),Z2823,(R Z3998 u107 107)⟩,⟨(R u85 Z1104 85),(R (R Z2112 u73 73) u107 107),(R Z3103 u123 123),Z4119⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1422 91),(R Z2408 u15 15),Z3488⟩,⟨(R u79 Z660 79),(R u36 Z1725 36),(R u36 Z2657 36),Z3825⟩,⟨(R u91 Z967 91),(R u37 Z1959 37),Z2855,Z4016⟩,⟨(R u85 Z1157 85),(R Z2169 u122 122),Z3178,Z4137⟩⟩,⟨⟨Z247,Z1500,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u79 (R u75 Z762 75) 79),Z1785,Z2700,Z3913⟩,⟨Z1028,(R u101 Z1998 101),Z2889,Z4039⟩,⟨(R u32 Z1199 32),(R u37 Z2291 37),Z3227,Z4160⟩⟩,⟨⟨Z401,(R Z1548 u96 96),(R u114 Z2577 114),Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1875 37),(R u114 Z2791 114),(R Z3935 u76 76)⟩,⟨(R u85 Z1064 85),Z2045,(R u121 Z2939 121),Z4089⟩,⟨Z1235,Z2350,Z3295,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1338 u122 122),(R u78 Z2374 78),Z3327⟩,⟨Z505,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2639,Z3769⟩,⟨Z926,(R Z1931 u166 166),Z2832,Z4004⟩,⟨(R u85 Z1109 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3112 57),Z4123⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1446 u76 76) u96 96),(R u79 Z2417 79),Z3495⟩,⟨(R u78 Z709 78),Z1756,(R u36 Z2667 36),(R Z3895 u76 76)⟩,⟨(R Z985 u67 67),(R u37 Z1970 37),Z2862,Z4023⟩,⟨(R u85 Z1168 85),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4148⟩⟩,⟨⟨(R u78 Z287 78),(R u32 Z1511 32),Z2474,Z3560⟩,⟨(R u79 Z774 79),(R u36 Z1819 36),(R u37 (R u21 Z2720 21) 37),Z3917⟩,⟨Z1037,(R u36 Z2016 36),Z2907,Z4044⟩,⟨Z1205,(R u101 Z2310 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4164⟩⟩,⟨⟨Z405,(R (R Z1579 u15 15) u27 27),(R u114 Z2586 114),Z3668⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),Z2795,(R Z3939 u76 76)⟩,⟨(R u85 Z1069 85),Z2052,(R u121 Z2943 121),Z4095⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z2354 u14 14),Z3302,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1296,Z2361,(R Z3314 u96 96)⟩,⟨Z469,(R u91 Z1597 91),(R (R u114 Z2593 114) u122 122),Z3745⟩,⟨Z894,(R u101 Z1895 101),Z2806,Z3989⟩,⟨(R u21 Z1079 21),Z2064,Z3096,Z4100⟩⟩,⟨⟨(R u65 Z68 65),(R u91 (R u75 Z1373 75) 91),Z2387,Z3417⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),(R Z2646 u123 123),Z3813⟩,⟨Z936,(R u101 Z1936 101),Z2841,Z4009⟩,⟨(R u21 Z1130 21),Z2152,(R u121 Z3138 121),(R Z4129 u107 107)⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1475 85),Z2437,Z3505⟩,⟨(R u78 Z721 78),(R u36 Z1770 36),Z2680,Z3904⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1985 101),(R (R Z2881 u64 64) u184 184),Z4029⟩,⟨(R u32 Z1187 32),(R (R (R Z2274 u76 76) u100 100) u107 107),(R Z3205 u122 122),Z4153⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u78 Z1532 78),Z2484,Z3613⟩,⟨(R u32 Z797 32),(R u36 Z1828 36),Z2753,(R Z3926 u76 76)⟩,⟨(R u21 Z1044 21),Z2025,(R u57 Z2923 57),Z4049⟩,⟨Z1221,Z2330,(R Z3259 u123 123),Z1221⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2367,Z3318⟩,⟨Z479,(R u32 Z1609 32),(R (R Z2616 u59 59) u179 179),Z3752⟩,⟨(R Z908 u50 50),Z1905,Z2814,Z3995⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),(R (R Z3100 u122 122) u123 123),Z4115⟩⟩,⟨⟨Z87,(R u91 (R u75 Z1381 75) 91),Z2399,Z3469⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R u65 Z1704 65) 101),Z2654,Z3821⟩,⟨Z955,(R u101 Z1941 101),Z2851,Z4013⟩,⟨(R u21 Z1142 21),(R Z2166 u122 122),Z3155,Z4134⟩⟩,⟨⟨Z179,(R u85 Z1490 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u79 (R u75 Z756 75) 79),(R u36 Z1775 36),(R u114 Z2688 114),Z3909⟩,⟨Z1017,(R u101 Z1995 101),(R (R Z2885 u64 64) u184 184),Z4033⟩,⟨Z1195,(R u37 Z2284 37),(R Z3210 u122 122),Z4157⟩⟩,⟨⟨(R Z374 u136 136),Z1544,Z2488,Z3641⟩,⟨(R u79 Z812 79),(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z2776 u50 50),(R Z3931 u76 76)⟩,⟨(R u85 Z1060 85),(R u36 Z2030 36),(R u57 Z2927 57),(R Z4084 u107 107)⟩,⟨(R Z1230 u96 96),Z2341,Z3291,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1331,(R u78 Z2371 78),Z3322⟩,⟨(R u78 Z502 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2627,Z3756⟩,⟨Z923,(R u37 Z1910 37),Z2824,Z3999⟩,⟨(R u85 Z1106 85),Z2117,Z3105,Z4120⟩⟩,⟨⟨Z141,(R u91 Z1424 91),Z2411,Z3489⟩,⟨(R u78 Z703 78),(R u36 Z1727 36),(R u36 Z2664 36),Z3854⟩,⟨Z969,(R u37 Z1960 37),Z2856,Z4017⟩,⟨(R u85 Z1158 85),Z2181,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4138⟩⟩,⟨⟨(R u78 Z284 78),(R u32 Z1501 32),Z2462,Z3546⟩,⟨(R u79 (R u75 Z763 75) 79),Z1791,(R u37 (R u21 Z2710 21) 37),Z3914⟩,⟨Z1033,(R u101 Z2000 101),Z2900,(R Z4040 u107 107)⟩,⟨(R u32 Z1200 32),(R Z2299 u173 173),Z3231,Z4161⟩⟩,⟨⟨Z402,Z1553,(R u114 Z2579 114),Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1876 37),(R u114 Z2792 114),(R Z3936 u76 76)⟩,⟨(R u85 Z1065 85),Z2046,(R u121 Z2940 121),Z4090⟩,⟨(R u57 Z1242 57),(R Z2351 u14 14),Z3296,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1339 u122 122),(R u78 Z2375 78),Z3328⟩,⟨(R (R Z509 u73 73) u76 76),Z1659,(R Z2641 u123 123),Z3773⟩,⟨(R u114 Z927 114),(R u101 Z1932 101),Z2837,Z4005⟩,⟨(R u85 Z1110 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3117 57),(R Z4124 u107 107)⟩⟩,⟨⟨Z155,(R u21 Z1449 21),(R u79 Z2418 79),Z3496⟩,⟨(R u78 Z714 78),(R u114 Z1757 114),(R u114 Z2674 114),Z3898⟩,⟨Z989,(R u37 Z1971 37),Z2863,(R Z4024 u107 107)⟩,⟨(R u85 Z1170 85),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3186,Z4149⟩⟩,⟨⟨(R u78 Z288 78),(R u32 Z1513 32),Z2475,Z3602⟩,⟨Z777,(R u36 Z1821 36),(R u101 (R u85 Z2736 85) 101),(R Z3920 u76 76)⟩,⟨Z1038,(R u36 Z2017 36),Z2908,Z4045⟩,⟨Z1214,(R u101 Z2313 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4165⟩⟩,⟨⟨(R u1 Z414 1),(R u91 (R u79 Z1591 79) 91),(R (R u114 Z2588 114) u122 122),Z3670⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R u114 Z2796 114),Z3981⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2053,(R u121 Z2944 121),Z4096⟩,⟨(R u121 Z1268 121),(R Z2355 u14 14),Z3304,(R u121 Z1268 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
