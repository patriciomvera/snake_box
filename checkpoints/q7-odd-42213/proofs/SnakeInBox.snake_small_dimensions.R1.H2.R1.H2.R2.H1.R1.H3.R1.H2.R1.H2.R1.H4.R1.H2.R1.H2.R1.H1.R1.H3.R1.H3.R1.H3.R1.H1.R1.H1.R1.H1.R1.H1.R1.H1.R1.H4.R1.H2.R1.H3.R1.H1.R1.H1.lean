import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s2722680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771861020) (lf 57349) (lf 57349)) (lf 15906218149) (lf 6375989319) (lf 1728691)) (node (node (lf 24740957921293) (lf 12080472116) (lf 24740957921293) (lf 24740957921293)) (lf 1387141674136125476) (lf 1540282755446259734) (lf 1157564758855778496)) (node (node (lf 5838659603) (lf 125358553464916) (lf 5838659603) (lf 5838659603)) (lf 864795044787683484) (lf 8634112179769926238370) (lf 3506487)) (node (lf 125906229469349) (lf 125907840344261) (lf 1080994218401956012) (lf 3178861))) (node (node (node (lf 873787397950718084) (lf 1638435) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745419407) (lf 62128917192783) (lf 25233924200)) (node (node (lf 44533509398537) (lf 131953610063926) (lf 44533509398537) (lf 44533509398537)) (lf 34638307581975) (lf 9224371956933029675162) (lf 3547567)) (node (node (lf 153933104447496) (lf 126458870415456) (lf 153933104447496) (lf 153933104447496)) (lf 8523341883) (lf 1099008066820014244) (lf 3211591)) (node (lf 127005338443943) (lf 12027664488512300269574) (lf 140203907735727) (lf 3408249))) (node (node (node (lf 11074183301) (lf 16107044899) (lf 11074183301) (lf 11074183301)) (lf 132503030849705) (lf 132505178546321) (lf 1144052309766652090)) (node (node (lf 12013723795) (lf 1638467) (lf 12013723795) (lf 12013723795)) (lf 4228341811) (lf 69825498701903) (lf 3522845)) (node (node (lf 8117288054694580748428) (lf 139653412798566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356260913) (lf 1071983720075411622) (lf 3424597)) (node (lf 92919873962120) (lf 745549) (lf 132507192107217) (lf 3383707))) (node (node (node (lf 13355835527) (lf 15436415078) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 186922681647124) (lf 9445881521099734106334)) (node (node (lf 46732801122309) (lf 16643981379) (lf 46732801122309) (lf 46732801122309)) (lf 4362575925) (lf 139652943790286) (lf 3440943)) (node (lf 319523) (lf 1153027620096835744) (lf 1925347) (lf 3490145)) (node (lf 1925307) (lf 7315497029) (lf 679987) (lf 131951059927056)))) (node (node (node (node (lf 548871) (lf 1376291) (lf 548871) (lf 548871)) (lf 3288719399) (lf 7449731087) (lf 16712114357)) (node (node (lf 95118293082253) (lf 139650057355316) (lf 95118293082253) (lf 95118293082253)) (lf 1387141674136010772) (lf 16711950537) (lf 3187075)) (node (node (lf 3691175943) (lf 131955623329876) (lf 3691175943) (lf 3691175943)) (lf 1564735) (lf 57731139018789) (lf 3350935)) (node (lf 125906229436549) (lf 125907571875973) (lf 62129856897103) (lf 3285391))) (node (node (node (lf 2483101701) (lf 704547) (lf 2483101701) (lf 2483101701)) (lf 1450033) (lf 62127843418129) (lf 25233924200)) (node (node (lf 7674638256168252850316) (lf 13087801408) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396149973036613654) (lf 123709890928797) (lf 3227913)) (node (node (lf 6107144219) (lf 136354475212896) (lf 6107144219) (lf 6107144219)) (lf 8523341871) (lf 61029808365639) (lf 3162443)) (node (lf 127005875364007) (lf 127007083520135) (lf 131407143362735) (lf 3506553))) (node (node (node (lf 1105927) (lf 17046683683) (lf 1105927) (lf 1105927)) (lf 97318390276241) (lf 1728595) (lf 25502367804)) (node (node (lf 1946329107) (lf 704579) (lf 1946329107) (lf 1946329107)) (lf 12685107355) (lf 6376087639) (lf 3227941)) (node (node (lf 8117414157133615890572) (lf 16644923512) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 175926223028272) (lf 62129454243941) (lf 3359063)) (node (lf 368675) (lf 1794253) (lf 132507057660081) (lf 3506559))) (node (node (node (lf 1122313) (lf 16644374648) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 14832804051) (lf 9445881518900173848766)) (node (node (lf 117110136283283) (lf 14228717652) (lf 117110136283283) (lf 117110136283283)) (lf 4094074925) (lf 23623114846) (lf 3309873)) (node (lf 1368227) (lf 680003) (lf 62129722662989) (lf 3375461)) (node (lf 4094042157) (lf 15906513101) (lf 2007267) (lf 10940022812)))) (node (node (node (node (lf 1204357) (lf 12214255651) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 16040730831) (lf 1117027413064843444)) (node (node (lf 918828892453732493) (lf 13423263798) (lf 918828892453732493) (lf 918828892453732493)) (lf 846776247694688404) (lf 16644833480) (lf 3260675)) (node (node (lf 5838921751) (lf 15301640278) (lf 5838921751) (lf 5838921751)) (lf 35738356211759) (lf 13134550210374361710628) (lf 3473729)) (node (lf 1368103) (lf 7822338331541218279556) (lf 69826438291535) (lf 3441009))) (node (node (node (lf 4630683653) (lf 15301640227) (lf 4630683653) (lf 4630683653)) (lf 35737416605713) (lf 132505178595529) (lf 1040507)) (node (node (lf 1543675923) (lf 123158187999296) (lf 1543675923) (lf 1543675923)) (lf 1107989974220161190) (lf 1008927827197264028) (lf 3277077)) (node (node (lf 119859250946194) (lf 15772450916) (lf 119859250946194) (lf 119859250946194)) (lf 140200686117047) (lf 13208364209916567371814) (lf 3293515)) (node (lf 8486285992611741450374) (lf 13490512069) (lf 1974385) (lf 3375485))) (node (node (node (lf 2617434119) (lf 12886278208) (lf 2617434119) (lf 2617434119)) (lf 132503030833297) (lf 6107619411) (lf 1720444884832075870)) (node (node (lf 46732801122323) (lf 15301640259) (lf 46732801122323) (lf 46732801122323)) (lf 9224227824150620029082) (lf 8523604055) (lf 3211559)) (node (node (lf 106113677893777) (lf 139654083887216) (lf 106113677893777) (lf 106113677893777)) (lf 141300197744817) (lf 1621361844068098150) (lf 3490135)) (node (lf 1433773) (lf 1925327) (lf 1085498367919390896) (lf 100065222246416))) (node (node (node (lf 92918464454791) (lf 12080144436) (lf 92918464454791) (lf 92918464454791)) (lf 12550840499) (lf 14832803989) (lf 141304358969537)) (node (node (lf 117110136283269) (lf 15436677222) (lf 117110136283269) (lf 117110136283269)) (lf 106115557187765) (lf 17248821469) (lf 3375413)) (node (lf 55528894341157) (lf 1728707) (lf 7315693645) (lf 3506533)) (node (lf 7315234853) (lf 15906611405) (lf 2023651) (lf 105563585773596)))) (node (node (node (node (lf 1335431) (lf 548899) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 16040845519) (lf 17114783975)) (node (node (lf 113811198713999) (lf 125356540198966) (lf 113811198713999) (lf 113811198713999)) (lf 9002857884217955877012) (lf 12765696389844703002650) (lf 3350935)) (node (node (lf 12215050374) (lf 16107044950) (lf 12215050374) (lf 12215050374)) (lf 69823350956079) (lf 1099008066820260004) (lf 3178821)) (node (lf 10846928735012479320070) (lf 1630279) (lf 140203907735783) (lf 3391859))) (node (node (node (lf 11074084997) (lf 876579) (lf 11074084997) (lf 11074084997)) (lf 11216124835161333678124) (lf 132505178579145) (lf 8523833403)) (node (node (lf 10134659219) (lf 15772155968) (lf 10134659219) (lf 10134659219)) (lf 9076653868811560468630) (lf 6510338139) (lf 3490073)) (node (node (lf 1279055281468375052) (lf 15435915366) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 864796144299327662) (lf 131407143297191) (lf 3211601)) (node (lf 97318121808009) (lf 13490512009) (lf 13577312605488510795824) (lf 3473789))) (node (node (node (lf 10134560903) (lf 14228455508) (lf 10134560903) (lf 10134560903)) (lf 7084346957107568115856) (lf 14698569875) (lf 14093884496544365527102)) (node (node (lf 3556941829) (lf 1597547) (lf 3556941829) (lf 3556941829)) (lf 4362575931) (lf 1144037465621479630) (lf 3195179)) (node (lf 123156108116112) (lf 1153027620231151792) (lf 876643) (lf 3375457)) (node (lf 1433763) (lf 1679437) (lf 1007699) (lf 9664380944))) (node (node (node (lf 110512261111941) (lf 12080300084) (lf 110512261111941) (lf 110512261111941)) (lf 12550824083) (lf 52232641372183) (lf 141303956250849)) (node (node (lf 954862087519248516) (lf 16644636792) (lf 954862087519248516) (lf 954862087519248516)) (lf 106115557138589) (lf 1859683) (lf 3522869)) (node (lf 99517413531813) (lf 55531042021381) (lf 132507057823949) (lf 3424615)) (node (lf 12685025453) (lf 1695823) (lf 2056403) (lf 10469687324))))) (node (node (node (node (node (lf 155653) (lf 131951865233436) (lf 155653) (lf 155653)) (lf 15906349229) (lf 7449731143) (lf 9224480056518695862450)) (node (node (lf 42333143965709) (lf 15772057652) (lf 42333143965709) (lf 42333143965709)) (lf 1387141674136125460) (lf 15101239497) (lf 1157564758318907584)) (node (node (lf 188423) (lf 126458065109076) (lf 188423) (lf 188423)) (lf 864795044787617948) (lf 1876069) (lf 3522871)) (node (lf 125905424130181) (lf 112713432342661) (lf 1067481769849749676) (lf 3309933))) (node (node (node (lf 1089541) (lf 1638563) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 53331750412305) (lf 25233924200)) (node (node (lf 10035389090457605750792) (lf 136351656640566) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1396149973036711974) (lf 123709890977949) (lf 3383707)) (node (node (lf 18790662152) (lf 15033262176) (lf 18790662152) (lf 18790662152)) (lf 4228309039) (lf 1892455) (lf 3227975)) (node (lf 100616656707719) (lf 12027736546106338197510) (lf 132507191861423) (lf 3424633))) (node (node (node (lf 13221666949) (lf 16107462768) (lf 13221666949) (lf 13221666949)) (lf 106114751783057) (lf 132506252353681) (lf 8255283261)) (node (node (lf 14161207443) (lf 1638595) (lf 14161207443) (lf 14161207443)) (lf 8254906427) (lf 6510338127) (lf 3522847)) (node (node (lf 8117414157133615939732) (lf 16107044971) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1441187619047702576) (lf 1108012517094375590) (lf 3473749)) (node (lf 96768366002312) (lf 12175328519692063703106) (lf 141303419363505) (lf 3408255))) (node (node (node (lf 11208417415) (lf 1376363) (lf 11208417415) (lf 11208417415)) (lf 3691421747) (lf 1531270608053633044) (lf 9445881521099734106302)) (node (node (lf 83418980840616371454885892) (lf 16644595832) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35738221912093) (lf 1843297) (lf 3457327)) (node (lf 417827) (lf 1597507) (lf 2056427) (lf 3514795)) (node (lf 1053944579064430754) (lf 7315496973) (lf 1666398938913718322) (lf 136349106503696)))) (node (node (node (node (lf 548883) (lf 1376419) (lf 548883) (lf 548883)) (lf 4228259887) (lf 100949364644900102929432590) (lf 16443547861)) (node (node (lf 112710479126669) (lf 105565330604086) (lf 112710479126669) (lf 112710479126669)) (lf 99517816152213) (lf 15034122440) (lf 3195139)) (node (node (lf 5838659591) (lf 136353669906516) (lf 5838659591) (lf 5838659591)) (lf 35738356244535) (lf 59930162274341) (lf 3375425)) (node (lf 6641602578041397330052) (lf 125908377247941) (lf 62129856897071) (lf 3342703))) (node (node (node (lf 4630585349) (lf 1335382) (lf 4630585349) (lf 4630585349)) (lf 35737416622097) (lf 62128917192721) (lf 17249018101)) (node (node (lf 7674638256168252850312) (lf 13423345728) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 105015642742935) (lf 123709890863261) (lf 3326221)) (node (node (lf 10404369013426366930962) (lf 139653010145376) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115691405495) (lf 56631493189671) (lf 3195211)) (node (lf 127005338427527) (lf 127007486173319) (lf 8855513644349823500462) (lf 3539321))) (node (node (node (lf 1543577607) (lf 17046986878) (lf 1543577607) (lf 1543577607)) (lf 132503030833321) (lf 5839167571) (lf 208915397443644)) (node (node (lf 3556941843) (lf 1597526) (lf 3556941843) (lf 3556941843)) (lf 16845873339) (lf 8523604059) (lf 3309861)) (node (node (lf 6375858199) (lf 17046683755) (lf 6375858199) (lf 6375858199)) (lf 175926223011888) (lf 66527500755045) (lf 3408215)) (node (lf 876591) (lf 1925325) (lf 141303419117745) (lf 3539327))) (node (node (node (lf 1140924423) (lf 17047027838) (lf 1140924423) (lf 1140924423)) (lf 3691405331) (lf 14295916693) (lf 9408965512754617893054)) (node (node (lf 99516339626117) (lf 1638486) (lf 99516339626117) (lf 99516339626117)) (lf 4094074909) (lf 193520556818512) (lf 3326257)) (node (lf 1466531) (lf 811075) (lf 62129722662957) (lf 3391845)) (node (lf 7315267629) (lf 14832738501) (lf 2007251) (lf 11275567132)))) (node (node (node (node (lf 1335429) (lf 12215148598) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 14966972615) (lf 17114800375)) (node (node (lf 918828892453707908) (lf 116560447045686) (lf 918828892453707908) (lf 918828892453707908)) (lf 1098981675319574692) (lf 6376087635) (lf 3293443)) (node (node (lf 47832446984199) (lf 15435874390) (lf 47832446984199) (lf 47832446984199)) (lf 4362592311) (lf 13134568226422339960868) (lf 3506497)) (node (lf 30239724199943) (lf 8412634141899923931268) (lf 69826438291503) (lf 3457393))) (node (node (node (lf 4630814725) (lf 15302156388) (lf 4630814725) (lf 4630814725)) (lf 62126769446957) (lf 114912858284177) (lf 1007707)) (node (node (lf 3422724115) (lf 125357211287616) (lf 3422724115) (lf 3422724115)) (lf 1107989974220161174) (lf 1826911) (lf 3375385)) (node (node (lf 1286173) (lf 131956697071716) (lf 1286173) (lf 1286173)) (lf 140200686117039) (lf 13208337187768711561254) (lf 3342667)) (node (lf 8486322024707295297670) (lf 110514274869385) (lf 62129856946257) (lf 3391869))) (node (node (node (lf 4764917767) (lf 1376323) (lf 4764917767) (lf 4764917767)) (lf 106114751733905) (lf 5839151123) (lf 1720444884832075838)) (node (node (lf 1946329093) (lf 15302418532) (lf 1946329093) (lf 1946329093)) (lf 1548349) (lf 8523604047) (lf 3227943)) (node (node (lf 123705863938193) (lf 139654620758136) (lf 123705863938193) (lf 123705863938193)) (lf 141300197744801) (lf 1925227) (lf 3539287)) (node (lf 1417379) (lf 1794243) (lf 1153054011731607728) (lf 13087408144))) (node (node (node (lf 110510650499207) (lf 13087703092) (lf 110510650499207) (lf 110510650499207)) (lf 12148170899) (lf 14295802005) (lf 141304358904033)) (node (node (lf 810733704834072708) (lf 1638507) (lf 810733704834072708) (lf 810733704834072708)) (lf 106115557187741) (lf 15101206689) (lf 3391797)) (node (lf 55528894275589) (lf 1859779) (lf 7315693613) (lf 3539301)) (node (lf 7315365933) (lf 14832738445) (lf 2023635) (lf 13087506460)))) (node (node (node (node (lf 1597575) (lf 1597475) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 16040714383) (lf 17114783927)) (node (node (lf 113261375774854) (lf 126456051843126) (lf 113261375774854) (lf 113261375774854)) (lf 1098981675319459988) (lf 14967087323) (lf 3416479)) (node (node (lf 153933104447496) (lf 16643981398) (lf 153933104447496) (lf 153933104447496)) (lf 8523358271) (lf 1062975421309026468) (lf 3227973)) (node (lf 10847144907794593103878) (lf 56630687948871) (lf 132507192058063) (lf 3506547))) (node (node (node (lf 13221568645) (lf 1925155) (lf 13221568645) (lf 13221568645)) (lf 11216124826914795126800) (lf 132506252353741) (lf 17114816731)) (node (node (lf 10403094675) (lf 131954281152576) (lf 10403094675) (lf 10403094675)) (lf 4228358203) (lf 53332690001999) (lf 3522841)) (node (node (lf 103914654638229) (lf 15772467302) (lf 103914654638229) (lf 103914654638229)) (lf 1144019871287689390) (lf 135805189808295) (lf 3293521)) (node (lf 792726454291169416) (lf 13490495625) (lf 13577312605488242360368) (lf 3506557))) (node (node (node (lf 11208302727) (lf 1376342) (lf 11208302727) (lf 11208302727)) (lf 8855301943827497320616) (lf 981901281160872082) (lf 141304358887615)) (node (node (lf 5704425477) (lf 1925315) (lf 5704425477) (lf 5704425477)) (lf 4094124085) (lf 123160269373646) (lf 3244331)) (node (lf 123158188531856) (lf 1153027620231151776) (lf 1007723) (lf 3408225)) (node (lf 1532079) (lf 5436448837) (lf 1007667) (lf 123154966773776))) (node (node (node (lf 110512261177481) (lf 123157382692916) (lf 110512261177481) (lf 110512261177481)) (lf 1482805) (lf 1540282755446358086) (lf 141303956250817)) (node (node (lf 1237015) (lf 17047289982) (lf 1237015) (lf 1237015)) (lf 106115557073053) (lf 6913040483) (lf 3359031)) (node (lf 95119098552453) (lf 11953868503918561476612) (lf 132507057823917) (lf 3457383)) (node (lf 15906250925) (lf 5436465223) (lf 2056371) (lf 123155772080156))))) (node (node (node (node (node (lf 286725) (lf 136349911810076) (lf 286725) (lf 286725)) (lf 15906218125) (lf 5302181903) (lf 16712114405)) (node (node (lf 9887797121270329483268) (lf 131953475846196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1387137825643986964) (lf 16711950549) (lf 1157561459784024256)) (node (node (lf 450583) (lf 14227955796) (lf 450583) (lf 450583)) (lf 851282596235411612) (lf 55531981545509) (lf 3178813)) (node (lf 125906229502117) (lf 125908377215173) (lf 1957999) (lf 3342701))) (node (node (node (lf 872488965) (lf 14227767331) (lf 872488965) (lf 872488965)) (lf 16040583343) (lf 62128917192781) (lf 3080313)) (node (node (lf 97316510998665) (lf 139650191573046) (lf 97316510998665) (lf 97316510998665)) (lf 1396149973036711958) (lf 121510733455517) (lf 3178761)) (node (node (lf 18790645768) (lf 15772418144) (lf 18790645768) (lf 18790645768)) (lf 69823216672815) (lf 61029942616103) (lf 3293511)) (node (lf 127005875314855) (lf 127007486189767) (lf 140203773452495) (lf 3449251))) (node (node (node (lf 13221798021) (lf 16643981347) (lf 13221798021) (lf 13221798021)) (lf 132504104607919) (lf 8855446076609906966728) (lf 25502367852)) (node (node (lf 14161240211) (lf 14227767363) (lf 14161240211) (lf 14161240211)) (lf 12819341499) (lf 8523620447) (lf 3178789)) (node (node (lf 8117414157133615939724) (lf 16108052592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 175926223028284) (lf 1108016365720617126) (lf 3490133)) (node (lf 96768365985928) (lf 1695949) (lf 141303419347153) (lf 3441023))) (node (node (node (lf 13355901063) (lf 1925288) (lf 13355901063) (lf 13355901063)) (lf 3959857203) (lf 1531270608053633044) (lf 9445881521099733975230)) (node (node (lf 99516339626131) (lf 17046683715) (lf 99516339626131) (lf 99516339626131)) (lf 4362575917) (lf 193520556818512) (lf 3178801)) (node (lf 811043) (lf 565315) (lf 1941613) (lf 3539297)) (node (lf 1417261) (lf 14027432133) (lf 2023669) (lf 139647641436176)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080021539) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719375) (lf 14027448519) (lf 16443547829)) (node (node (lf 112711552966797) (lf 12214362166) (lf 112711552966797) (lf 112711552966797)) (lf 103915996881045) (lf 16644833492) (lf 3227907)) (node (node (lf 5838921751) (lf 139652204838996) (lf 5838921751) (lf 5838921751)) (lf 4362592315) (lf 13134568226422340206660) (lf 3408193)) (node (lf 8412490009117514285188) (lf 125907840311429) (lf 69826572574799) (lf 3375473))) (node (node (node (lf 2483134469) (lf 15033172003) (lf 2483134469) (lf 2483134469)) (lf 62126769446959) (lf 12396644407632502292496) (lf 140754200477940)) (node (node (lf 7674638256168252833928) (lf 116561118134336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 135801968320663) (lf 121510330736797) (lf 3522833)) (node (node (lf 102814874558611) (lf 126459138850916) (lf 102814874558611) (lf 102814874558611)) (lf 140200686117051) (lf 61029808136231) (lf 3244363)) (node (lf 127005875298439) (lf 927851487757353094) (lf 9372026984762365821102) (lf 3187075))) (node (node (node (lf 2617319431) (lf 12080971828) (lf 2617319431) (lf 2617319431)) (lf 106114751766673) (lf 6107603027) (lf 25502253116)) (node (node (lf 5704425491) (lf 15033172035) (lf 5704425491) (lf 5704425491)) (lf 12819325083) (lf 69825364418639) (lf 3326245)) (node (node (lf 1288063580033433614) (lf 17047576702) (lf 1288063580033433614) (lf 1288063580033433614)) (lf 106115691421873) (lf 66528037642343) (lf 3424599)) (node (lf 876603) (lf 1695939) (lf 1153054011731837136) (lf 10939924496))) (node (node (node (lf 1140924421) (lf 100067638165556) (lf 1140924421) (lf 1140924421)) (lf 92484965266054652776169490) (lf 117112149942421) (lf 141304358969585)) (node (node (lf 117108525670533) (lf 15034024032) (lf 117108525670533) (lf 117108525670533)) (lf 4094009373) (lf 23623114832) (lf 3227955)) (node (lf 1859747) (lf 1614019) (lf 7584194637) (lf 3424613)) (node (lf 4094009381) (lf 15906480325) (lf 2007219) (lf 98966515908636)))) (node (node (node (node (lf 1597573) (lf 12885426211) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 16040714439) (lf 16712130791)) (node (node (lf 1171471) (lf 12214517814) (lf 1171471) (lf 1171471)) (lf 1098981675319574676) (lf 8255168603) (lf 3318163)) (node (node (lf 10134634630) (lf 876630) (lf 10134634630) (lf 10134634630)) (lf 69823350956087) (lf 130307497681061) (lf 3522881)) (node (lf 56628540203047) (lf 8412670170696942895236) (lf 110620845065368920025317422) (lf 3482023))) (node (node (node (lf 9463472261) (lf 15435874339) (lf 9463472261) (lf 9463472261)) (lf 62126769446929) (lf 132506252353743) (lf 1007675)) (node (node (lf 5570207763) (lf 126456722931776) (lf 5570207763) (lf 5570207763)) (lf 1107986125593821334) (lf 53332690034775) (lf 3408153)) (node (node (lf 10478020865789331144716) (lf 136354743648356) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 140200551866551) (lf 13208364209916567142438) (lf 3359055)) (node (lf 97318121824421) (lf 14027399367) (lf 13577312605488510992464) (lf 3416479))) (node (node (node (lf 4765048839) (lf 1597608) (lf 4765048839) (lf 4765048839)) (lf 132504104607913) (lf 14698586323) (lf 1720444884831944766)) (node (node (lf 3557007381) (lf 15436636262) (lf 3557007381) (lf 3557007381)) (lf 35738222026805) (lf 140202833862875) (lf 3309863)) (node (lf 123708011454621) (lf 106115557105825) (lf 893035) (lf 3391835)) (node (lf 1532077) (lf 1925339) (lf 1153054011597390000) (lf 13422952464))) (node (node (node (lf 110512261111943) (lf 13423247412) (lf 110512261111943) (lf 110512261111943)) (lf 12550856883) (lf 9003002017000365523092) (lf 141304358904001)) (node (node (lf 954848892909928580) (lf 1925320) (lf 954848892909928580) (lf 954848892909928580)) (lf 103916399665309) (lf 17248821409) (lf 3424565)) (node (lf 10773132750418740527108) (lf 1613893) (lf 7315497005) (lf 3359079)) (node (lf 7315234829) (lf 15906480269) (lf 2023603) (lf 13423050780)))) (node (node (node (node (lf 1335443) (lf 1335363) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 8781650092566125265038) (lf 16577781943)) (node (node (lf 1187857) (lf 12214689846) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 14832853147) (lf 3449251)) (node (node (lf 153933104447496) (lf 17046683734) (lf 153933104447496) (lf 153933104447496)) (lf 4228341815) (lf 1099004218327990436) (lf 3293509)) (node (lf 100617059377319) (lf 47834057990151) (lf 132507192058031) (lf 3252619))) (node (node (node (lf 11074117765) (lf 1335403) (lf 11074117765) (lf 11074117765)) (lf 106114751783081) (lf 132506252353737) (lf 17114816699)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (lf 4094124083) (lf 69825498701911) (lf 3277083)) (node (node (lf 121508719730829) (lf 131956831289446) (lf 121508719730829) (lf 121508719730829)) (lf 1144019321196298414) (lf 1108016365720846534) (lf 3375445)) (node (lf 96768366002340) (lf 14027399305) (lf 13577312604388730732592) (lf 3539325))) (node (node (node (lf 13355786375) (lf 15033761888) (lf 13355786375) (lf 13355786375)) (lf 8855234388183685070992) (lf 1744981) (lf 140204578824383)) (node (node (lf 5704687637) (lf 16107044931) (lf 5704687637) (lf 5704687637)) (lf 4094124061) (lf 139653010940122) (lf 3309867)) (node (lf 1335331) (lf 9445602264933595480224) (lf 1941739) (lf 3440993)) (node (lf 1925295) (lf 7315529805) (lf 811091) (lf 125353990062096))) (node (node (node (lf 900799099506311300) (lf 125356405981236) (lf 900799099506311300) (lf 900799099506311300)) (lf 33538661720085) (lf 1540282755446358038) (lf 141303956119745)) (node (node (lf 188435) (lf 14227783764) (lf 188435) (lf 188435)) (lf 103915996946589) (lf 106993846205060452603936802) (lf 3408183)) (node (lf 125905692598437) (lf 11953940561512599404548) (lf 132507057627309) (lf 3539303)) (node (lf 12684992677) (lf 6376005711) (lf 1859795) (lf 125354795368476))))) (node (node (node (node (node (lf 155655) (lf 139648446742556) (lf 155655) (lf 155655)) (lf 1433647) (lf 7449862223) (lf 16712114389)) (node (node (lf 86321394720901) (lf 136351522422836) (lf 86321394720901) (lf 86321394720901)) (lf 11363464594523139899412) (lf 16711852233) (lf 3162371)) (node (node (lf 712727) (lf 15772319828) (lf 712727) (lf 712727)) (lf 864795044384964764) (lf 59930430971973) (lf 3309885)) (node (lf 125905692565637) (lf 117111478853765) (lf 69826572574823) (lf 3211631))) (node (node (node (lf 1409359877) (lf 14228414548) (lf 1409359877) (lf 1409359877)) (lf 8781505959783715618958) (lf 53331750395921) (lf 25233924200)) (node (node (lf 7674638247921714299016) (lf 12885450816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146124410372118) (lf 123709890928845) (lf 3211529)) (node (node (lf 1946378259) (lf 131956428636256) (lf 1946378259) (lf 1946378259)) (lf 8523341879) (lf 57731273252903) (lf 3342663)) (node (lf 127004935774343) (lf 113812943986823) (lf 140203773452463) (lf 3473785))) (node (node (node (lf 7231862348606289805445) (lf 16644333688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751766697) (lf 8855446076609906966672) (lf 208915397443644)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (lf 12685107379) (lf 69825364451415) (lf 3195173)) (node (node (lf 8117414155484147122316) (lf 16643981419) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1441187619047702576) (lf 9076870067985174806694) (lf 3539285)) (node (lf 385069) (lf 1679555) (lf 141303419347121) (lf 3473791))) (node (node (node (lf 13356032135) (lf 16107503728) (lf 13356032135) (lf 13356032135)) (lf 3557187603) (lf 186922681532436) (lf 9445881521099197104318)) (node (node (lf 117108525670547) (lf 17047249022) (lf 117108525670547) (lf 117108525670547)) (lf 4362575901) (lf 193520556818512) (lf 3211569)) (node (lf 1351843) (lf 581699) (lf 7584194661) (lf 3228003)) (node (lf 3288703013) (lf 14832771277) (lf 2056437) (lf 10469269532)))) (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 14966989007) (lf 16443416757)) (node (node (lf 918828891648401540) (lf 13087719478) (lf 918828891648401540) (lf 918828891648401540)) (lf 134702322458773) (lf 16644735176) (lf 3252619)) (node (node (lf 47832446984211) (lf 15033172054) (lf 47832446984211) (lf 47832446984211)) (lf 69823350956091) (lf 13134568226422340206628) (lf 3440961)) (node (lf 8412526040113556504708) (lf 125908377182341) (lf 69826572574767) (lf 3408241))) (node (node (node (lf 2483200005) (lf 15033720928) (lf 2483200005) (lf 2483200005)) (lf 62125695688721) (lf 12396716465226540220432) (lf 2056315)) (node (node (lf 1204243) (lf 12885606464) (lf 1204243) (lf 1204243)) (lf 855784546461073558) (lf 1008927827197329612) (lf 3358995)) (node (node (lf 120407060603027) (lf 15301697636) (lf 120407060603027) (lf 120407060603027)) (lf 106115691372719) (lf 13208364209916567371846) (lf 3260747)) (node (lf 6715398561535624495238) (lf 1035941177349128326) (lf 9372022478413690945710) (lf 3219847))) (node (node (node (lf 4764803079) (lf 12215189558) (lf 4764803079) (lf 4764803079)) (lf 132504104607917) (lf 5704933395) (lf 2089087)) (node (node (lf 29139004465171) (lf 15033983072) (lf 29139004465171) (lf 29139004465171)) (lf 16845889723) (lf 6376054863) (lf 3162407)) (node (node (lf 1288081174635397134) (lf 136355548954736) (lf 1288081174635397134) (lf 1288081174635397134)) (lf 106115691421857) (lf 66528037642341) (lf 3473751)) (node (lf 10994736881380318609442) (lf 1794255) (lf 1153054011731837104) (lf 11275468816))) (node (node (node (lf 1188959098322862084) (lf 105565196386356) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12282405043) (lf 14832804037) (lf 141304358969569)) (node (node (lf 117110136348821) (lf 15302459492) (lf 117110136348821) (lf 117110136348821)) (lf 95507501207548606221221916) (lf 15101321377) (lf 3277107)) (node (lf 1351717) (lf 1630403) (lf 7584194605) (lf 3457381)) (node (lf 3020201997) (lf 13758931085) (lf 2056439) (lf 100066027552796)))) (node (node (node (node (lf 1204359) (lf 12886237248) (lf 1204359) (lf 1204359)) (lf 91277957943850287122137102) (lf 13893165199) (lf 16712130743)) (node (node (lf 3154255887) (lf 123157516910646) (lf 3154255887) (lf 3154255887)) (lf 1098977826827436180) (lf 6376087579) (lf 3326211)) (node (node (lf 12215050386) (lf 1925206) (lf 12215050386) (lf 12215050386)) (lf 4362592303) (lf 1099008066820260036) (lf 3547567)) (node (lf 56628540137479) (lf 8412670172895966150788) (lf 110621361578709332567638062) (lf 3359091))) (node (node (node (lf 10000343173) (lf 15436374118) (lf 10000343173) (lf 10000343173)) (lf 11215908654132681342992) (lf 123709085556937) (lf 8523833435)) (node (node (lf 82814444134824463330082835) (lf 12885778496) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1107989974220062870) (lf 69825498701915) (lf 3424537)) (node (node (lf 1279055281468424212) (lf 139653278580836) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 140200551833775) (lf 127008828350631) (lf 3178833)) (node (lf 97318121824393) (lf 114912455614601) (lf 13577312605488510992432) (lf 3441021))) (node (node (node (lf 9597689991) (lf 1638568) (lf 9597689991) (lf 9597689991)) (lf 132503030800529) (lf 14295916691) (lf 1720444884026638398)) (node (node (lf 5704491029) (lf 1925187) (lf 5704491029) (lf 5704491029)) (lf 35738222026781) (lf 140202833862863) (lf 3162411)) (node (lf 123708011454609) (lf 869299194305052832) (lf 909419) (lf 3318163)) (node (lf 1925293) (lf 1053962173398220994) (lf 1007715) (lf 116557896908816))) (node (node (node (lf 110510650499205) (lf 116560312827956) (lf 110510650499205) (lf 110510650499205)) (lf 12282388627) (lf 52232641470535) (lf 141304358772929)) (node (node (lf 954862087519248530) (lf 16107765872) (lf 954862087519248530) (lf 954862087519248530)) (lf 106115557138605) (lf 9445746397716005126304) (lf 3506485)) (node (lf 10773348923200854310916) (lf 55531042086981) (lf 110016382146554406048989228) (lf 3408231)) (node (lf 11879686309) (lf 8707854109071898083468) (lf 2056419) (lf 116558702215196)))) (node (node (node (node (lf 1597587) (lf 1597603) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 1712209) (lf 2039929)) (node (node (lf 44531361882121) (lf 15772074038) (lf 44531361882121) (lf 44531361882121)) (lf 34638307680295) (lf 14967070875) (lf 3514795)) (node (node (lf 18790662164) (lf 125359358771296) (lf 18790662164) (lf 18790662164)) (lf 69823216705591) (lf 9003074083391570215076) (lf 3342661)) (node (lf 96218610196615) (lf 56630687883271) (lf 140203907735759) (lf 3375481))) (node (node (node (lf 13221601413) (lf 1925283) (lf 13221601413) (lf 13221601413)) (lf 97318524493969) (lf 123709085524113) (lf 16846119099)) (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 8254890043) (lf 6510338135) (lf 3440925)) (node (node (lf 6936696433977169445004) (lf 136354877866086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1581121) (lf 1108016365720846502) (lf 3391829)) (node (lf 792726454291169416) (lf 936859236700815496) (lf 141303419363565) (lf 3359103))) (node (node (node (lf 11208351879) (lf 15302197348) (lf 11208351879) (lf 11208351879)) (lf 8855301943827497320592) (lf 186922681647172) (lf 140203773386943)) (node (node (lf 46732801187861) (lf 16107724912) (lf 46732801187861) (lf 46732801187861)) (lf 35738221977645) (lf 139653010940110) (lf 3326251)) (node (lf 303139) (lf 1153027620231053472) (lf 1958123) (lf 3473761)) (node (lf 1532067) (lf 5436448781) (lf 811059) (lf 15771762704))) (node (node (node (lf 15944059559941) (lf 126455917625396) (lf 15944059559941) (lf 15944059559941)) (lf 11363464594523139899412) (lf 1540278906820018198) (lf 141303419248833)) (node (node (lf 3691175955) (lf 123159530176596) (lf 3691175955) (lf 3691175955)) (lf 864795044787683500) (lf 15504023779) (lf 3424567)) (node (lf 99517145063557) (lf 117111747322053) (lf 130307497500845) (lf 3211625)) (node (lf 11611185293) (lf 7449747535) (lf 1859763) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ea4aac3130689 0x22824abc39b0976 0xf0a4acc89b0a9a 0x13b42748425096a) (w 0xabc2fa82b692b7 0x1adc3d2875c855f 0xa442f6829a856f 0x257613782b28523)) (q (w 0x257e075817f0521 0xc9c4b0c6310ca9 0x2596225847c92c7 0x259e0fe81ff027d) (w 0x25a632285d908bd 0x25ae196833303c5 0x1daa4b6c5d90ca9 0x1d24240496f8f6a))) (q (q (w 0x48c4b8c6b30d46 0x183c1cb4973897e 0x12fc24049758c1a 0x98c06e828292ef) (w 0x25ee3e0874892f3 0x1acc4bec7c10df5 0x98c08f82a512ff 0x258a4c1c0dd1303)) (q (w 0x1ed43d94985898a 0x19144c4c75b130f 0x26362b8898b89d2 0x146e28d85e90a41) (w 0x1a1c34486c502ed 0x17fc29f4521801a 0x43408f498f8bea 0x264e2c386529323)))) (q (q (q (w 0x5040a482c90261 0x265e4bd86b2932b 0x176c152499988fa 0x1f14380899b8caa) (w 0x1d343a8869d0d3e 0x267e2f0847c933b 0x4444d0c2630549 0x269622584609347)) (q (w 0x1ec44d3c7c10f7d 0x134432486551353 0x44423f49ab8c62 0x11f24d7c44b135b) (w 0x112c08884d1133a 0x26ce2f282949363 0x19144dac9870f1d 0x35414149b78b6a))) (q (q (w 0x25de08389769373 0x21da4ddc4fb0a5d 0x26f64438875090e 0x26fe45584871159) (w 0x1f043cf49c1917a 0x271631289c38f7e 0x271e3a487c10e79 0x4e437a87a50d7d)) (q (w 0x1e5c2f1427f84fe 0x1ed438647978d46 0x272e3d7872a9393 0x1efc4e6c7c10eb1) (w 0x27463d286f4939f 0x13aa2ddc54d0b75 0x1d3a4e9c69f0ec2 0x1bc24eac77b0f2a))))) (q (q (q (q (w 0x1ed439f49d792fa 0xa124edc75b13b3 0x18924eec69b0de6 0x1d744efc69d0f46) (w 0x27364e6874893c3 0x278e34d875b09d9 0x1cfa4f2c6fb0545 0x1d8c3b049e393c6)) (q (w 0x1bca4f3c7130ec3 0x18c432849e99392 0x27b63dd864893d7 0x1afc4f7c7a50e81) (w 0x194235fc13908ca 0x27ce23d89f18bb2 0x18924f2c6a313c9 0x27de34d89f58f42))) (q (q (w 0x27ee23189f98e7e 0x24c40f149fd8896 0x27fe0b381790302 0x18c4500c3150ca9) (w 0x28163e0870a9407 0xd24503c9df0e1d 0x282e2a5891e9413 0x1c2a506c70b0691)) (q (w 0xd241518a0f92fa 0x284e0bc81e29423 0x243250ac24703c5 0x285e413890712d6) (w 0xa144fbc9f70de5 0x9541b04a1984c6 0x287613182849437 0x247250fc3090691)))) (q (q (q (w 0x1f043c64a218c26 0x289650783489447 0x1cc2513c2550b9d 0x73c1e186dd0eae) (w 0x157c2d081e29453 0x23e430488749457 0x28be304884c945b 0x3a4518c2730529)) (q (w 0x28d607480209467 0x1026202840913e5 0xa424f9c25506b1 0x1a6436f4a3782f2) (w 0x1ed43d046df839e 0x186c1594a398de6 0x11ea51ec3311477 0x161c32b4a3f92da))) (q (q (w 0x290e2f682b49483 0x78a522c26f0529 0x1ed43794a4783ee 0x211c47180209493) (w 0x292e3b186f691c7 0x1e543a14a4d8e8a 0x29462318a4f8ede 0x9dc0104a538a22)) (q (w 0x69430e854494ab 0x29660ce82ae94af 0x1efa52dc33503c5 0x15244db4a05940a) (w 0x297631885670b0e 0x1d124f1c9e308cd 0x9540e24a5f8ec6 0x59c0b481c094c3)))))) (q (q (q (q (q (w 0x29963d287a294c7 0x29a63118a678e1e 0x27643d04a6b8692 0x1dd63e0877494db) (w 0xad2537c6370ca9 0xad2538c5f30c02 0x17842314a738c36 0x29de36e81ce94eb)) (q (w 0x194c511ca230f7d 0x29ee0d381c294f3 0xad253ec4150b5d 0x69430e83a914aa) (w 0x116409784a094ab 0x91c0bc81c4825f 0x29fe12a835e8943 0x173a540c96d08f9))) (q (q (w 0x70a541c1c50402 0xe944754a8584aa 0x2a265078344950f 0x2a2e35186fb054d) (w 0x1eda546c2830de2 0x1e943db49d193a2 0x28d60788a34951f 0x216a548c5670c99)) (q (w 0x26a43234a93834a 0x2a5e18a82a2952b 0x243254cc70b0689 0xa8a54dc8ad0ce2) (w 0x1eca54ec3151512 0x2a7e1a289c99392 0x1602550c1a510b1 0xe1428e4aa387da)))) (q (q (q (w 0x18fe31f8602954b 0x1e1a553c5e10505 0x28fa3c3c3c31396 0x1a7434f87c50ea2) (w 0x12f415186ff0e02 0x1e943a649cb862a 0x11ec555c7c51553 0x176c2f08a01155b)) (q (w 0xd224e5c4bd1396 0x1e9437f4aaf8636 0x195415186ff8f8a 0x2ace3ce868c9563) (w 0x261255ac00d0db6 0x8042c04ab78f7e 0x71255cc5170a3a 0x2aee2c081fb0402))) (q (q (w 0x1cb255bc6a3156d 0x2ace1e1800d1566 0x2af635187b10c89 0x13b455fc9890c91) (w 0x284e50982969583 0xa02561c38f1571 0x1e743964ac584c6 0x2b262eb850e958f)) (q (w 0x11ea565c26f052d 0x9c40f14acd897a 0x2b4618a8348959f 0xa8a569c2d30529) (w 0x88404d4ad584c6 0x8864e786548137 0x2a8a34bc6990d2d 0x71428e81fb0b8e))))) (q (q (q (q (w 0x143234cc1810a32 0x1cfc3b5845f0bba 0x2adc3d8476b8d36 0x2b5e07280209547) (w 0x145a56cc2750c05 0x25ec3d84adb86ea 0x2b7e3b1875095bb 0x3945184ae18e02)) (q (w 0x2b8e4af80211463 0x13a2572c27503c5 0x2ba63518ae78eb2 0x2bb623d8aeb8e92) (w 0x18c43224aef8896 0x2bce18a8ad495e3 0x18b257ac0df08c1 0x18543164af78c12))) (q (q (w 0x2bee318864895f3 0x18c426283271561 0x2bfe4c484ec95fb 0xd12580c32b06b5) (w 0xaa2581c4e913ce 0x11ec3a8869f0e02 0xe6443c844b021a 0x182443683090966)) (q (w 0x2c160c886150c5a 0x1a8c37d830915a9 0x25dc44a4b078e7a 0x1cf43518749160e) (w 0x91c1dc81c4960f 0xb840b788af12d6 0x1a8c3788979050a 0x245c44a82a30df6)))) (q (q (q (w 0x2c1c23085e10896 0x104c1cc836f075a 0x6bc58280dd0612 0x19c0c88169043e) (w 0x22642b388a0960b 0x198c31d84da960f 0x138c30a8413160a 0x2a7c3244b058a72)) (q (w 0x1a8c37d8ad49613 0x15f41eb4b0b8f62 0xdbc2e985cf081a 0x19842f3862c961b) (w 0x2c1629c8615160a 0x13a2587c0dd1349 0x7ec2e64abf957e 0x2bac4bb4b118ba6))) (q (q (w 0x1984259885b1627 0x2c140d2862d0bce 0x2c1629c86150732 0x2c5647e86070c59) (w 0x268c550caa11125 0x25dc3a8869f0e02 0x181c33188770612 0x18b430a85e70c12)) (q (w 0x14e430a8399162a 0x17345888582962b 0x2c165828b14962f 0x191a58ac63d03c5) (w 0xb841a58b199392 0x98c1708a9c9637 0x2c760d0885a953b 0x120458fcae1054d))))))) (q (q (q (q (q (q (w 0x12f4590c10d04c6 0x2c9624388569647 0x25ca593c56f0c8d 0x8a41a54973820e) (w 0x2cae4c386b49653 0x1aea596c0c7028d 0x98c57e46bb8d42 0x6440d28893165f)) (q (w 0x2cce21584ea9663 0x182443b8b3110b1 0x243430a862d0c0e 0x2c1430a862d0c0e) (w 0x118422588949663 0x2cde5138b06966b 0x22142e683b51459 0x2a8c32285650ace))) (q (q (w 0x21b429c861f0c62 0x1fb2551c609034a 0x2a8c44447ed81ae 0x2a8e30a862d0c12) (w 0x21f459cc6050c59 0x1eda551caa30c2a 0x19142338b3b93de 0x146428e856506ea)) (q (w 0x19242ec8460967b 0x1a7c3db8745167f 0x2d0637a86f70d3a 0x2d0e45f82e112f2) (w 0x19243dd8a5f1669 0x18c406e82e1153a 0x1b6c48a81ce953b 0x424006868d0d1e)))) (q (q (q (w 0x2cd458582a7064a 0xba416d815f0066 0x112c2278283050a 0x119c23083650bc2) (w 0x1a7437d86f50e82 0x3743d887b70d46 0x1a3c346800c966b 0x1a3e0c88b2e8d1b)) (q (w 0x15943478b371115 0x18c454e8b350c8a 0x2a760d285390322 0x15942b38a2712a1) (w 0xd641698978944f 0x2c2c34e83090dea 0xc244f246f58f6e 0xb4c23083590e7a))) (q (q (w 0x1bd4322864d0bb2 0x24dc513826301ba 0x1adc4c8891c8deb 0x10ac276875d0d3a) (w 0x94c12a87e512a2 0x37429c81910dea 0x2a8c54e81a5114a 0x2be4302861515ee)) (q (w 0x181454e88a51686 0x2bdc55180dd15f2 0x118237ac615034a 0x1edc2f0869d0e82) (w 0x27965a086490506 0x21aa513c6050a2d 0x2a765988b050dea 0x15942b38a271221))))) (q (q (q (q (w 0x11844e38acc9547 0x17842304b0b8896 0x2c2c42d4b37850a 0x1bd41cc80dd153a) (w 0x160a54ecb051662 0x2d0e2e785d307d2 0x1bd430a8a2f0c59 0x1bd654e8b051662)) (q (w 0x23da54ecaa31231 0x2792551c8ef0ace 0x1e2a582c0dd05c2 0x15942e84b318dbe) (w 0x13b4322841f168b 0x19125a3c7590f62 0x31c5694b4987c2 0x8a41a44ad38c12))) (q (q (w 0x2d1e3858b471697 0x5a40d48ae50565 0x2d3e06e886c969b 0xa4a5a8c0c708cd) (w 0xb3c3014b5384de 0x1c0e350870296ab 0x257c5abc2730041 0x6840f14b59852a)) (q (w 0x159c33d888496b7 0x21425aec87d10de 0x217c2b388670cf6 0x2d8606e8a1c96bf) (w 0x1912350c6a10df1 0x73a37cc567166a 0x15943224ab5956a 0x2d8e0c28b52966b)))) (q (q (q (w 0x176c5b2cb410505 0x2c1417080dd16cf 0x19c4428884d160b 0x1b6c0e74b6990d6) (w 0xa8c184866a8db7 0x1edc32285db0c5e 0x1d04351869d0df6 0x2cec23047418e7a)) (q (w 0x19125b6c64516d7 0x1ec45b7c4610bb2 0x17845b64b718e7a 0x175c2864b738bb6) (w 0x1cb639683c296eb 0x78a5bbc2f103c5 0x2d645bcc2fd05ea 0xa540bf8b5696b3))) (q (q (w 0x2de43f8429b8536 0x27243264b579172 0x17ec1658a1296f7 0x17643244a138ac6) (w 0x1cfc3d98b7d88be 0x1e543c94b7f8d36 0x13b42de875f0f27 0xc24259866a9703)) (q (w 0x2e1657b88889707 0x1ad25c3c24903c5 0xa125c4c6f30f6a 0x35c3fa4b8b94ea) (w 0x2e3e0208294971b 0xa125c8c1fd0529 0xc9c4c14b9381ba 0x289454b4b95820a)))))) (q (q (q (q (q (w 0x3743f64a25862a 0x2e5e2ed8a008fdb 0x118a5ccc42b0fa9 0x4141544b9b86ea) (w 0x2e7e2ed8654973b 0x1ad24bfc97f0245 0x1a1c0064ba193b2 0x31c14a46878d12)) (q (w 0xa540208ad68d13 0x2b5e1378b7916a6 0x1bc25d1c0c30c05 0x265c23f4ba592f6) (w 0x265e225810d1322 0x98c5d3cb1f08fd 0xcc43314ba9821a 0x3745858b689757))) (q (q (w 0x12f45774b698c12 0x2eb607d848095df 0x6941cc8b69145d 0x1be2517c1a510b6) (w 0x19ec48e89190c62 0x244458288af0ce2 0x1814304819110f2 0x19c445246f9945e)) (q (w 0x2c145d48b0b1116 0x2222585c44b01ba 0x159c4e588850cda 0xa9c2ed864516ba) (w 0x1a8c34f87b10e02 0x43423f87490ea2 0x112c585886d10fa 0x18243028a2f0df2)))) (q (q (q (w 0x257237cc1910732 0x2c4a4e5c0fb0612 0x158c58a4a2f897e 0x11845d0811e9617) (w 0x2c565d084609627 0x2e4a517c399145d 0x2a4a5aec15f02c6 0x2cbc44a4b69945e)) (q (w 0x22bc338891d16d2 0x1bd45178191160a 0x2a745b98afc965f 0x644338867b123a) (w 0x2a5c4be8b4695fb 0x138c48e8683062a 0x4141534a97915e 0x2dc435186fb168f))) (q (q (w 0x2a5e54b866d153a 0x1d045b4c4b309d1 0x19b434d8a9d0eb6 0x18c4230891d0e7e) (w 0x1c3456847418bb2 0x19b434d8229123a 0x159454e873f0ba2 0x2a5c2f08b7308c2)) (q (w 0xed457e88af0e82 0x138c30a848b0762 0x117429b85390322 0x28bc44a86f5145e) (w 0x2b5a1daca2f1526 0x6ba3a0c1690352 0x2c74549c16916b2 0x31c06b87f90e82))))) (q (q (q (q (w 0x245c5978879076a 0x19c1b786f9145e 0x69443543b58dea 0x1ade3d286b68df3) (w 0x28be08f87418e1e 0xaa254bc27505a1 0x2bac5664a9d8626 0x112c5894ad7897a)) (q (w 0x16541878b3095fb 0x2c763288655042a 0x2cbe351874912ed 0xa9a598c48711f9) (w 0x272c4b64b5984c6 0x1d243df8acd0902 0x12fc48e47bf897a 0x11d401d80209397))) (q (q (w 0xa5c0e2860104e6 0x28d414d817903f2 0x5fc22b8020975f 0x2b3c51a82970c06) (w 0xf4454984b1175e 0x121c1d683c5079e 0x6940d0829b1426 0x28d430485370c2a)) (q (w 0xa6e1b7816900ce 0x19ac2248ad710d5 0x78c16582c50c06 0x9bc565829503fa) (w 0x5a430a8399035e 0x182429b853900ce 0x28045af4a9390ca 0x1a743d887c50c8e)))) (q (q (q (w 0x1d243a681890d46 0x2b340108631097a 0x19ac224845710d6 0x18241cc836f0c06) (w 0x1a7c3808a9c9403 0x21444bb810d0ea2 0xa5c50086410ce2 0xdbc51a86090732)) (q (w 0x1d46169884f10ca 0x1d3434e87c51309 0x19ac43584bd0902 0xf3c1cc87510bf6) (w 0x4341b783ad0826 0x120234ec85b109e 0x21ac25e874d95d6 0x1a7414a85fb0cd6))) (q (q (w 0x87c0d4884f021a 0xeb42098a9303b6 0x64430a839910b6 0x28d430485370a72) (w 0x121c1b7816900ce 0x1a76271829b0dea 0x11fc3a8c5e1054d 0x28d61c7851c9403)) (q (w 0x1bee37d87491401 0x1d061a587410245 0x2c22549c10d0df5 0x2cc2567c631062a) (w 0x1c2c35188e91526 0x2c261da81910732 0x13b427483fd12b5 0x43437d86a30eb2)))))))) (q (q (q (q (q (q (q (w 0x1a7e34f87ba92b7 0x256c598cb3111d1 0x73c36e86950e62 0xd14119822d0616) (w 0x19b44848b090696 0x6944498acf121a 0x6441cc82e710b2 0x1bd448288c5104a)) (q (w 0x2b8a34ac3b50d3a 0x18240b481a116f2 0x1a543fb88590dbb 0x1a74483806706de) (w 0x68442c4695876a 0x1efa4adc69d076a 0x12f430a839915d2 0x1a7437a86951536))) (q (q (w 0x1ecc32247bf876a 0x2ba62b38ae38d36 0x2c261da869d1661 0x24043a485671579) (w 0xee408686990902 0x1efc2458893035e 0x24244ad8b09097a 0x22b454d867b0c62)) (q (w 0x1a7448386f50d2a 0x5a427183990c12 0x1a561da853700ce 0x240434ec6050a31) (w 0xa042b2856702de 0x1bc43d889090c8e 0x2a6c351866d05c2 0x2c8c2ec86fb121a)))) (q (q (q (w 0x1d261318ba9021a 0x2a823dfc0d90249 0x14dc0c883990e92 0xed437a869510ee) (w 0x1bd65448ad48a6f 0xed61da853711f9 0xeb229bc3a51121 0xdbc29b8749890e)) (q (w 0x1d2229bc3b500ce 0x14da3a4c06706de 0x12fc275468f8d1e 0xa0c2ed864892b7) (w 0x1a6e34d86f30f66 0x1bd2379c36f0759 0x2a4c54346f585c2 0xe6432487b10d46))) (q (q (w 0x1bd4184866b0c5e 0xb8429c81910c2a 0x8a45a246f58826 0x1c2c3d8834b0c8e) (w 0x4342ec86fb0d46 0x1bd448e86831752 0x138c1cc8749081a 0x1a3c1da85390322)) (q (w 0xa0a29bc2e10a6e 0x1a8e08f86b91496 0xed43a483a51155 0xe9447d45378a6e) (w 0x14dc33883b50e92 0x273427545378d1e 0x2c941da468f8902 0x21aa37ac537034a))))) (q (q (q (q (w 0x180a37dc85b097a 0x21323d9c45704ee 0x21d237ac6950dea 0x1a5437a81a50a6e) (w 0x181c30a862d074a 0x121c03386f3076a 0xc9c4d843b5876a 0xbac06f8b648a6f)) (q (w 0x1bd61758abe8d2b 0x191a4d8c5670c89 0xbfa4e6c56f05d2 0x2b8423f42c98592) (w 0x292e17b8b7685ff 0x116a543c1fd0605 0x7541834a898186 0x18c437a43018602))) (q (q (w 0x194451185b6860f 0x2a86244885c9527 0xa0a55ec44b1751 0x283c1544ae193ae) (w 0x69442e4b098692 0x2c8c59088969647 0xeb4244890f10f6 0x182433084b30826)) (q (w 0x18540c8862d0bce 0x14e4033836f0732 0x2af448643ad876a 0x2e141cc8485123a) (w 0xeb40c8892b114a 0xeb437c8615076a 0x1be6244892a875b 0x146255ec8fb076a)))) (q (q (q (w 0x2c8e28e8b2187da 0x117a4cbc0d7132d 0x1d2447f4b319676 0xd2a3a4c3b501ba) (w 0xb9c1a54a2f945e 0x98c3a48a8c96bf 0x19c4458819105c2 0xed442e81a5112e)) (q (w 0x1d261d68abd0cde 0x1b7447f89970ff5 0x4343a4887b0536 0x2494033836f0732) (w 0xed442e81a5112e 0xe941d68abd0cde 0x2af4337890f11da 0x195214dc3b5075a))) (q (q (w 0x173a1d6c4d10636 0x2e7236ec5d307d2 0x25fe082874992fe 0x180a4cbca790b6d) (w 0xf542b088db1512 0x6408a4a798ac6 0x17742974a89803a 0x90c5254a8d88fe)) (q (w 0x1fba55ec35f06b6 0x35c4d24b6581ae 0xd84126896a96ef 0x161c3284b8586b6) (w 0x2ea63d287c4973b 0x2ebe30a86790c59 0x2ec60e881d50675 0x2ece30a84ff0a85)))))) (q (q (q (q (q (w 0x2ed6008800f0229 0x9725dbc5a703c5 0xd7c1ad821d03f2 0x2eee547876c9773) (w 0x3ac5a982c50605 0x2e3c5a94bbd8082 0x271c2304b8f84de 0xbec0f149c792ca)) (q (w 0xdd428f4bbf85e6 0x2c5658a811c9783 0x18c45b5cb6b0c91 0x2f164ea847e9787) (w 0xd825e1c0d71785 0x19c15a4bc782aa 0x5bc1484bc980ca 0x2e402088e29797))) (q (q (w 0x2f36137829516a6 0x5225e7c4150b59 0x164c5144bd183fe 0x17742994bd38b22) (w 0x2f5e27f853e97ab 0x6c23c8c7a50f21 0x180453882b3043e 0x2f6e0c8853097b3)) (q (w 0xd7a5eec4d112c5 0xcbc5df4bdf848a 0x2c025f0c35f06c2 0x93c12281e3177e) (w 0x2cec3254b0197c2 0x1db2232c46517c7 0x293c286476d8f4a 0x2f960948136949f)))) (q (q (q (w 0x1dea5d4cba90ef1 0xbac4d5477b8f2a 0x2fa62b3864697cf 0x1dba5f5c3990a8d) (w 0xb14543476f8f2a 0xd7a543c297052a 0x3ec1594bed8432 0x93c0f14bef8612)) (q (w 0xd6c1b0832b065e 0x6441cc854297e3 0x2fd60d482b097e7 0x1ed43db873f16f9) (w 0x1cfe3d187a10f4a 0x1e8a5bec44908fd 0x2fde3248a8f951e 0x2fee3188bf98c42))) (q (q (w 0x1e7a5eacbd508fd 0x270c3104bfd92f6 0x18845fe847c9387 0x78a600c44b17ff) (w 0xcc41584c038656 0x270c4b04c058c36 0xdc01c8290980f 0x29b653684609813)) (q (w 0x161c4814c0b8c42 0x13446034c0d9212 0x240c2258912981f 0x291e10d8a469823) (w 0x1882609c05d0a85 0x2cec3224c1597fa 0x17fc1494b3b88be 0x17fc14b4c178bd2))))) (q (q (q (q (w 0x10f42e94c198bd2 0x1a5e34b800c9837 0xd6a60ec6190a7d 0x292a60fc2d30612) (w 0x2fb41584c21848a 0x17945d54bed865e 0x6b415a4c238bce 0xd7c1978a4a984b)) (q (w 0xb1419d4c2786c2 0x26ae18d89aa9853 0xc0a52dc33714b5 0x62414b4c2b83b6) (w 0x88c1584c2d8c1a 0x257410f82b4985f 0x13ec2984c3184de 0x2fd630e8bf49867))) (q (q (w 0x30a261ac61d12b9 0xa5a614c95d1862 0x1e443d14b919722 0x1e8e3d086208f23) (w 0x180a5e5c2d31795 0xb9c4d54c378596 0x1c5638b87149873 0x257261dc3090561)) (q (w 0x13ec2994c3d94b6 0xeb4555847c987f 0x31063188aab89a2 0xa52621c1f704b5) (w 0x30f2614c26f1852 0x186c4ae4c3d8c36 0x2c2c3314c458662 0x31262258bc2988f)))) (q (q (q (w 0x45a625c0bd0c05 0x3d208bc119002e 0x313600b8119801e 0x195a627c0630561) (w 0x1e943bc4c519752 0x7440ed83048ef3 0x1e962fd8662860b 0x271a629c4ff0a79)) (q (w 0x1a7c32649c78896 0x1c5c361469f8e8a 0x1d1654a89608d87 0x28221d6c6310759) (w 0xb9c3f74a958636 0x19942d08b0a98ab 0xb9c3ff4c578cd2 0x316e17387f498b3))) (q (q (w 0xdf41e18ac70e35 0x31762b3856d158f 0x2fc262fc7150691 0xd82610cc271842) (w 0x19a2613c2f7049e 0x2582333c6670bde 0x17c04d466989a2 0x26e2b1864080bf)) (q (w 0xeba2d7c55f0b5d 0x157c2d543af86de 0x14061b985008b57 0xe5a22dc37108b5) (w 0xdb44ba439786da 0xe461b683908c83 0xe521c9c36d0725 0x5a40d7439586da))))))) (q (q (q (q (q (q (w 0x6ce0b481b2835f 0x16b20d8c1690361 0x15742c045ad8abe 0x160e2ae85828b03) (w 0x62a0c6c1670319 0x59c0c7418b82ce 0x25d62af8a7c831f 0x257253ec60916a5)) (q (w 0x18245654c618c2e 0x318e30b8af69597 0x2f3a523c167148d 0x15542bb4bcf8abe) (w 0x26ce2fa89b28aef 0x66a0ccc1610331 0x58c136419b82c2 0xdf61b2837c84db))) (q (q (w 0xe8a1d0c3670741 0x57c0ba43a386ce 0x165e2ab859682eb 0x16521bdc36506f5) (w 0x156427e45958aae 0x5de0af817689fb 0x2d5a53dc07514f5 0x182c5524b57902e)) (q (w 0x28d63058a34954b 0x2a0a632c1111539 0x18745a64a838496 0x2c360eb8b0c969b) (w 0x2aea509c5e71425 0x17cc5ec4abb8aba 0x29561b78a5497b3 0x2b0a204c4cd0811)))) (q (q (q (w 0x155462e4ac38c16 0x2f4e2ab8bd298bb 0x148234cc6090d31 0x1a4c006452182be) (w 0x1a2e345800c8d27 0x2da006c6910019 0x1b5c0e740b78d5e 0x73e36c81ce8d23)) (q (w 0x85a357c6e3042d 0x1bb413642178dc2 0x9b6377826c8daf 0xf0a36cc7290785) (w 0x1cbc1e146e18e56 0x1bb639883c28dc7 0x102a1e1c7330785 0x1d5424c440b8e6a))) (q (q (w 0x13f63b384fc8933 0x178a377c7990bc5 0x1f0405b45e38f36 0x102e3e0840a816f) (w 0x1bba24cc7b50931 0x1e5435746ef8f6a 0x1ae63b186b88d5f 0x1ab2360c7170d81)) (q (w 0x1eb436746ad8e2e 0x1a463d686908d9f 0x1b1a36cc7ad0db1 0x1ebc34546c78f5e) (w 0x73e3d781ce8d17 0x1aa2370c7af0dc1 0x1e7436446a98f3a 0x1b4e3ce86d28d93))))) (q (q (q (q (w 0x1c8a38bc79d0e35 0x1e7436b471b8f3a 0x13f63ce84fc8daf 0x1b8a006c7890019) (w 0x1d5c38e46e38f12 0x1c8e3ab87248e3b 0x1a4a392c7570e75 0x1d5c37646938eae)) (q (w 0x1b3638486cc8ddb 0x1baa355c7090d55 0x236c01046eb8e12 0xf361e680208e13) (w 0x821b8c3710041 0x206c010436d86da 0x1cae46c80208e53 0x821b1c3630041))) (q (q (w 0xdcc010436f86de 0xf1e1e3802086e7 0x821e9c3d30041 0x234c010472f90aa) (w 0x1cce46180208e63 0x8239ac8c70041 0x239c010473b9152 0x1d5e46f80208eab)) (q (w 0x823b1c8cb0041 0x23540104767911e 0x1e5646780208f13 0x823ccc8730041) (w 0x1fcc010479b8fa6 0x7e00f83d68043 0xf5a3cec81f07ad 0x6c1eb4015802a)))) (q (q (q (w 0xf5e41f879c8037 0x1402384c83f0e11 0x574394450182da 0x1cae41e872a8e53) (w 0xdca1b1c81d06c5 0x18245c7437382da 0x13f60b284fc8f3b 0x1cc2397c80b0e5d)) (q (w 0x208c39947319066 0x1cd641387348e67 0x1d5239dc8170e75 0x210c3ab47559096) (w 0x1d8e41587628eaf 0x1e223b3c8130ecd 0x20bc3ca4789906e 0x1e6640787988f2b))) (q (q (w 0x823cdc7cd0f35 0x2d3415740218fd2 0x1ebe1b28c5c8f5b 0x147a3dac5df0509) (w 0xd2a3e0c64d0aca 0xc6c53547cd94d2 0x99c1328ab48fa7 0x6c00f88e28fe7)) (q (w 0xa9240dc949002a 0x2156189881f8222 0x694439c61d0a85 0x22a638182a4911f) (w 0x2a1c15848c38f96 0x232e10d825e918f 0x18c45ee8ae30f85 0xc0c14a48cf8ace)))))) (q (q (q (q (q (w 0x234e2fd863d1722 0x98c3118a390505 0x604139829691ab 0x236e52d8a3a91b3) (w 0x189446fca670689 0x237e46f862291cf 0x15540f583e11451 0x173a533c50f0a22)) (q (w 0x13243764a698b32 0x98c42a4a6b899e 0x2e3e0bf8296969b 0x2f76442854f10f9) (w 0x317649b854f12a1 0x319e44c854f1141 0x234a634c54f11dd 0x153c49e48d38bce))) (q (q (w 0x68c1b84c6b8a96 0xc4c4484c6d94e2 0x99c09380b698df 0x98c57089a2816f) (w 0xb9c503895495c3 0x18843c885bc98e3 0x15ec0d08b0a8f23 0x166453486630a7e)) (q (w 0x14fa639c4ff0c32 0x1dbc2874c75834a 0x90c1268c0298ef 0xa4a126c36106b6) (w 0x1c641bd4c038082 0x143c2eb864498f3 0x2aca63dc96f130e 0x278a63ec44f089a)))) (q (q (q (w 0x2e8423349e381ae 0xa440b7851098ff 0x119c22f80c70bba 0x276453a82829903) (w 0x2d9c4f24c839492 0x2d9e07f868c93cb 0x29ba642c30906ad 0x10941e14a6f896e)) (q (w 0x39439a4c878842 0x322e25c84e89913 0x119a646c2691569 0x273c2744c8f87c2) (w 0x29be25b8a6f1923 0x3fc649c26b0549 0x325e25b84e8992b 0x326606680fd023d))) (q (q (w 0x27644d3896d08c1 0x326e274875b0eb2 0x118464ec5e10549 0x1ad435989d912fa) (w 0x1ac264fc105023e 0x131432b4ca1801a 0x3243494ca3864e 0x329e2c3852e994b)) (q (w 0x5400d801f0e75 0x32ae2ed82a29953 0x1de04380770159 0x1952043c42509d9) (w 0x143c4184cad8642 0x2d9a0afc15f02ca 0x4141524b678212 0x1c0c4d3899a995f))))) (q (q (q (q (w 0x2fa24cdc7650eb2 0x1c141774cb18c62 0x32ce15f86910e0b 0x321a65ac56718f5) (w 0x4dc27484ed092e 0x1b64382449781ae 0x19142ad8cb2996f 0x156c3224cb38c9a)) (q (w 0x32ee31a86489973 0x1a408d42dd85ba 0x82c1078652997b 0xda41b2845e997f) (w 0x8246558cbe9983 0x1b6439b4cab8416 0x1a5c38f4737885e 0x330e1b2803106f6))) (q (q (w 0xb0616086d70db5 0xcc41ac82f718ad 0x177c2994cc58cea 0x82c10482a8998f) (w 0x32e62aa8cb89993 0x1daa665c1e90c99 0x32ea3b5c57106ee 0x2dd43224ccd85b2)) (q (w 0x38a667c57107b6 0x14c2994ca19942 0x83c1048c3299a3 0x33563b787a699a7) (w 0x335e27d86270a1e 0x1184233837718f9 0x101c2974cd99982 0x334266ec40119b7)))) (q (q (q (w 0x1aec3d5405180a2 0x337e313812319a3 0x1432670c5990ba5 0xcc41ac4ce389f6) (w 0x156c2ab865099cb 0xc3c31c865499cf 0x33ae668862899d3 0xefa676c4fb00a1)) (q (w 0xffc3284cef8882 0xd12678c4c109d6 0x2dd43234cf3861e 0x33de022836c99eb) (w 0xd1267cc4fb0f2d 0x53267dc2d9061a 0x1cc20a6c20b041a 0x83600a801f0036))) (q (q (w 0x47a665c1eb1995 0xfbc1cb4cfd8d72 0x33de0b38cf699ff 0xd22654c8b91951) (w 0x18e43294d01862e 0x34163bd87a69a07 0x341e1ed83dd12d1 0x342637687830aed)) (q (w 0x2ad22cac78b0b29 0xadc091478b85ca 0x33ce16c8cf2956b 0x342e2ce81a90a7d) (w 0xcc4662824f18ad 0x1d8a662c6750c36 0x245c00f80150036 0x33344e48cf29a1b))))))))) (q (q (q (q (q (q (q (q (w 0x34461698afa9a1f 0x28a2689c5f70cd5 0x113422f4ce999d2 0x1adc38783449a2b) (w 0x269c5cb82a49a2f 0x25ac62b4b9792fa 0x25ac6234d198cea 0x311e33a824f048a)) (q (w 0x183c17c80ef1489 0x19145dd850c9a37 0x1b7268ec57107b6 0x19d42cc8c470b32) (w 0x10c421c881a9a3f 0x261637f89849a43 0x258254fca9f15f5 0xff42744c919922))) (q (q (w 0x34962ce85449a47 0x1314693c631157d 0x1df6381877c9a53 0x1bb258ccb190689) (w 0x1cb2695c4c1096e 0x326a696c4c1096e 0xc4c4bf4d2f81ae 0x34c621384ec92ff)) (q (w 0x34ce127824503c5 0x34d62b186611299 0x34de0b581670525 0xa5a69ac55f1a69) (w 0xadc2754d398bf6 0x3bc07880209a77 0x34fe17c82909a7b 0x1fa63f482f91a6d)))) (q (q (q (w 0x251400f801b0ead 0x350e64384ec9a83 0x3516385897d0549 0x19126a3c0e906dd) (w 0x2dec1a54d498c66 0x352e1728b7b8ade 0x2e5a69ec0e91a79 0x88c0d74b97862a)) (q (w 0x14026a6c5430a7a 0x2e5c50645018ac2 0xb4c3264a0d862a 0x13a44ed8460972f) (w 0x300e601829493b7 0x19426a7c5851865 0x2c5a4e7c4e9139e 0x2de414a4d518b3e))) (q (q (w 0x10442d64d5381de 0x355e16982909aab 0x1182680c22b1a01 0x27842744d5981ae) (w 0x27864f084ec9ab7 0x23126aeccd30691 0x1b240ba4d5f9982 0x41418982a49ac3)) (q (w 0x337666e84ea9ac7 0x1e0a6b2c0550741 0x1c762bb837d0e3a 0x359e23081f30062) (w 0x17643b88a5f08bd 0xf6c2b88d1d0a1a 0x15c41bb89688ee3 0x13b26b4c98713b2))))) (q (q (q (q (w 0x6541514d239a46 0x65c1534d6b8622 0x1b6c3498b671adb 0xfec2974d6f94ee) (w 0x337666e8d7187fe 0x1a40c882290385 0x67419b82b09ae7 0x2cee2b88b3a9aeb)) (q (w 0xac26bbc4c309d5 0x15943264d79833a 0x35f60f881749af7 0x2a726bfc5990a79) (w 0x36c2334a9d820a 0x17645fc4d8186f2 0x360e532862097f3 0x3616274875d8eba))) (q (q (w 0x14f46c3c29b0a7d 0x191a6c4c6130c9e 0x104c3794d8b85c2 0x152c3114d8d80ca) (w 0x2ac01a80929b1f 0x18c44db40358152 0x18c454940938b0e 0x261c5f44a938b0e)) (q (w 0x104c1d74d918f86 0x159c31889969b27 0x36562258c0a932f 0x1192612c61d1849) (w 0x2942232c5d70bba 0x1194325850d0bb2 0x29464b787a288cb 0x365e56f87c90ca5)))) (q (q (q (w 0x311e30c8599188d 0x304a6ccc5650a35 0x15e42ea4c1380b6 0x1d644bd847c9b37) (w 0x367e2ec847c9b3b 0x219a6cecd9d09d1 0xc1a6d0c85f0a9e 0x10ac2de4da3898a)) (q (w 0x21635580849b4b 0x1aae11a842b1701 0x369e613896b06b5 0x35ea6d4c4bf12c9) (w 0x1d742764dab85a6 0x36b65dd864c8ebb 0x2afc6d7c5d91b39 0x36ce60c851c9b63))) (q (q (w 0xdf26dac41f077d 0x19321bec6870e32 0x2e440c64aff95fe 0x1534433418d852e) (w 0x14626dcc8611b6f 0x14fa6ddc57b030a 0x18b26dec53d076a 0x13fc5134dbf8cda)) (q (w 0x30be1128c2e944f 0x31826e0c1ad1765 0x313e1378617189e 0x6c26e1c4190b55) (w 0x8842744dc580c6 0x185427f8dbc8443 0x372606e84609b8f 0x102a6e5c58d0ca1)))))) (q (q (q (q (q (w 0x181c24544098812 0x2754299440b8c5a 0x2e7451185b49b9b 0x259442c4a238b0e) (w 0x19946178b0a9b9f 0x31ea6e8ca5b0cce 0x37561488dd382de 0x1884547ca8f0c89)) (q (w 0x1dd45464dd78c62 0xcac5234a8d92f6 0x376e10c81b09bb3 0x377656f87c912c1) (w 0x17526eccdd916a5 0x2ea43294ddf887a 0x293e52784629753 0x30b26f0c4b312c9))) (q (q (w 0x15242874de381d6 0x11446ce4de589f6 0x332c1a54de7896a 0x27143294de985ca) (w 0x6546464deb8c62 0x323615482a5192a 0x1892249c49308c1 0xd9c4d68bfd97fa)) (q (w 0x27e422f4ded86d2 0xda406e89fa9bdf 0x27646af49fb86ca 0x357e22e86250f42) (w 0x18946f8c97d0f3d 0x13fc3014df3854a 0x98c1414df58c0a 0x33f667e86f69bef)))) (q (q (q (w 0x47a63fcc7f023d 0x47a6fcc1050d76 0xc4c1a44dfb81aa 0x37fe06b84669bfb) (w 0x380625e83151339 0x330439e897b1359 0x26b2701c36906ce 0xa0a702c36906ce)) (q (w 0x16843334a4d949a 0x1ea426289d29c0f 0x382625f8d9c93a7 0x1e7c3124e0b8222) (w 0x1e7c4bd89ae9c1b 0x383e6f688c8935f 0x1432708c1051bf5 0x2a7a66ac62319aa))) (q (q (w 0x2ff423f4a9f85ce 0x38561d2853c9c27 0xa4270bc6190b4a 0x16643304e198302) (w 0x1eac3124e1b8c32 0xda41b3847e9c3b 0x388626b86669c3f 0x183446c4e238b3e)) (q (w 0x38963d4862491b3 0x1e8e31886ef0f45 0x6f2713c2010315 0x383c4464e2984aa) (w 0x41418482a49c1f 0x38b636481769c57 0x358a717c1510155 0x22a43a94e318e06))))) (q (q (q (q (w 0x38ce27f8aa49153 0x13a271ac3850a35 0xc4c082899b9336 0x38e61318cae9c6f) (w 0x383c47084871181 0x38ee3048c029c1f 0xb846a2cd450689 0x38fe30482949c7b)) (q (w 0x2322720c6051b7d 0x223470788c51c06 0x383e1938e38911b 0x55427b4e438e06) (w 0x391e2bf818a9c8b 0x2e72724c3850a2d 0x2adc3cf4e4b8c62 0x176c6f94ab78c4a))) (q (q (w 0x393e13186ee9c9b 0x3892728c5871bd5 0x394e0918e258d72 0x215272ac2f91c31) (w 0x395e31287ab0e06 0x37e63138df90f55 0x39660de821f06bd 0x1602503ca070695)) (q (w 0x13fc28e4e5b840a 0x397e18a83429cbb 0x103e20784110ccd 0x1e8e1b583690f45) (w 0x1602593c2e5164d 0x5bc0e24e618406 0x399621885d29cc7 0x13aa733c2631371)))) (q (q (q (w 0x5bc28d4e698966 0x39b625f84e89cd7 0x145a737c5c90389 0x17ac2fe851d1c4e) (w 0x39ce17083449ce3 0x11fa73ac1a50381 0xc241a14c15982a 0xda41b38c149cef)) (q (w 0x165e1098596982b 0xd0a73cc1a50569 0xa5a73dc3090452 0x39fe1378e7d8c1a) (w 0x329e1b58367194d 0x25ec740c10708fd 0xd9c1b486250f3e 0x60473f4e839192))) (q (q (w 0x4b609682d09cff 0x2642742c4730a39 0x10d46a84e8781ba 0xa9a6a8c673078a) (w 0x7c39a4e89933e 0x3a2e483801b002a 0xa4a746c21d0b59 0x2852747c18104e2)) (q (w 0x9040e14a15847a 0x18741584e918342 0x384e2258e129d27 0x2b6274ac6190a79) (w 0x18642a24ad98c3a 0xc945144e978b32 0x18c44c54e99863e 0x116022818a9d37))))))) (q (q (q (q (q (q (w 0x14bc29982130331 0x3a7e27f888e9d3b 0x22ba66ac56719a9 0xa5a750c9c10896) (w 0x3a8e303826f01de 0xa92752c631139d 0x25ec4be810d133e 0x251400a8d409d4f)) (q (w 0xa9438187469a83 0x3aa6225810d08c2 0x3aae02080370375 0x19223f9c7f30505) (w 0x1922756c63105d6 0x38b436d4eaf85d2 0xa040f8864c9d63 0x3ace4c38a4905d2))) (q (q (w 0x25925f6c5fb17d9 0x112c25e85e315be 0x30a275ac16502c6 0x367275bc6170c12) (w 0x25b275cc4bf0896 0xc6c5fe847d138a 0x33ac08f4ebb89a2 0x3ad63188eb49d7b)) (q (w 0x48c06380fb1d6d 0x121c4104eb7824a 0x3b061738abe9d7f 0x3ad675a8ebf1049) (w 0x13a275fc1a50561 0xc246484ec38ec2 0x12f475a80fb18c2 0x3b161cc84809d6b)))) (q (q (q (w 0x1404625c2cf1895 0x68c0d281e30e52 0x9bc41d815d02f2 0x2022763c6170c12) (w 0x296c17e829302f2 0x20a42258c411092 0x3ac4128729189e 0x9bc41d815d01de)) (q (w 0x3b2605c80fb0c12 0x3ec68bcd17023d 0x3b243f382e7018e 0x3aaa765cc4f0612) (w 0x2ef61558bbd03f2 0x13b404e83df0109 0x210412f8139092e 0x276433686c10eb6))) (q (q (w 0x3ad423088490e8e 0x1224414882d0896 0x18b40e281f91042 0x145de82b1033a) (w 0x9bc41c88190392 0x31c19f86170c12 0xdc020879d05ce 0x3b2c39480f1104a)) (q (w 0x202476487e70172 0x2162448820800b 0x3ada0e4cbc50a65 0x1c3c0e186b700d2) (w 0xb1452d8345148e 0x20ec0ae82b10612 0xb4c19f861704de 0x20662808ba2892f))))) (q (q (q (q (w 0x6740d287291426 0x39fc0bf849700c6 0xa5430b815d1012 0x1456586091722) (w 0x37640e1400584de 0x1ca4627805900c6 0x20ec3ce82950172 0x35e224bc60904de)) (q (w 0x125c5258839865e 0x57400288151012 0x1630b826f1076 0x31c22581071629) (w 0x292c630826f150e 0x146188b790c12 0x20a40ae883b0c2e 0x3a441281c500d2))) (q (q (w 0xb140f181fd03f2 0x292c6308b79150e 0x18240ae8c311076 0x125e30b826f000a) (w 0x1ca45dec0370389 0x2a1c15a81a3092e 0x1824525826f16f2 0xb140f181fd03f2)) (q (w 0x14618815d18c2 0x125e404883b0c2e 0xa4c40481811d8d 0xad424b879d052a) (w 0x9bc0028c611862 0x143a002c6170c12 0x3c45c744978ace 0x68c3944b8f8c1e)))) (q (q (q (w 0x37661848a08978b 0x2d52682cd050a61 0x5e40c081e30a02 0xa3e41d815d051e) (w 0xcac4248a9f1029 0x239a54fc309066a 0x303c41448e785ce 0x239c40a8c451092)) (q (w 0xc2430688310a96 0x239e00288450fce 0x303e3128cd10249 0x7e40e28cd180d2) (w 0x2a7c0f188e70526 0x2f407287e7051e 0x30c4063883b02ba 0xad40d2883512ba))) (q (q (w 0xa3e002884504de 0x78c0fc88e71805 0xdc3f381c5153e 0xa3c394817f01d6) (w 0x25740d181a5106a 0x20ec0ae82b51862 0xdc0e0428f84de 0x389408f48e782fe)) (q (w 0xa3c755c0fb153f 0xa3e0638005108a 0x21042c38d050c41 0x20c440a854b04aa) (w 0x7040e181811d76 0xab4473872900b2 0x5940b080fb0172 0x187441a861b1092)))))) (q (q (q (q (q (w 0x14422828f1052 0x20b425e84ea8e53 0x9542e8841f087a 0x20842c285871082) (w 0x1d840af85310aca 0x1e7c3d4896f0eea 0x5940b086210f42 0x6040afc8310a96)) (q (w 0x186c4248005108a 0xa3c30e88351052 0x21061978a589063 0x57441882931496) (w 0xa3c2f2826f1076 0x41c75d47298e52 0x20a439488151063 0x2114147861b1092))) (q (q (w 0x206408a428f800a 0x209403181a50c1e 0xc2406b8a3b0562 0x1c5435d8345023e) (w 0x2de43f386250f56 0x20ec0ae82d31426 0x41c1478e7f04de 0x211441888490c36)) (q (w 0x2fc08a4729800a 0xac416881a30fcf 0x5e461e8a5b03c6 0x1ca414a82910bce) (w 0xa3c137883b02ba 0x211441888490c36 0x212430d8d75000a 0x14422826f1062)))) (q (q (q (w 0x2fc5e247299052 0xcac168895d0562 0x179c0bf817903c6 0x292c14a82910bca) (w 0xa3c137883b02ba 0x21220aec729102a 0x3014414883502be 0x574197819d1d26)) (q (w 0xa3c73f8729102a 0x16002884504de 0x2ffa0aec4b308f9 0x2f5a0afc66b0966) (w 0x14404428f8352 0x1ca64f8847c800b 0xa9a404c601052d 0x2c7c23e4815821a))) (q (q (w 0x20d60bc81bc9033 0x14c241dc21d131d 0x12cc333484998a2 0x2c7e37f865293e3) (w 0x2cf25e2c3ed0721 0x19bc3164bd7818e 0x112c3774bff8c26 0x20520b2c16502c6)) (q (w 0x1942628c16302c2 0x35d63188d05897a 0x314275ac67115ed 0x121c41281650dfa) (w 0x59641480051022 0x13b41ba80691b69 0x1d841cc845f0246 0x1c045d389d90d72))))) (q (q (q (q (w 0x5840868c510dfa 0x59441285d902c6 0x144088821090e 0x216042882d1052) (w 0x20520b2c1a11a49 0x314631287ab0e06 0x14408816302c2 0x164148085108a)) (q (w 0x21633a85991685 0x58630682f11d1d 0x309c525896b17bd 0xcc453f41639b4e) (w 0x29fe20a86f29023 0xe1423a4bdf8a7e 0x1d847364d258c16 0x18946dac7a91b4f))) (q (q (w 0x20b6241882d1d6f 0x2112732c59f1cc9 0x2094410882d090e 0x20960bd81c49043) (w 0x3622416c3e90a2d 0x9d415848458b32 0x1bdc52f84609d77 0x1440680dd0896)) (q (w 0x2084002880d16ba 0x20361698358800b 0xd12410c9f70501 0x12f427449f78636) (w 0xa3e30e828e96bb 0x166431685e91b11 0x144144ec78cda 0x175420885ae800b)))) (q (q (q (w 0x10fc03b44118b9e 0xdac27e407782a6 0x13f61fa8e5a86d7 0x3b1a414c6131d69) (w 0x152c61f4e5b8c32 0x3ad62a58c32987f 0x36f2676c54b19d9 0x18546fa4dbd8c2a)) (q (w 0x3a3e3068e8e9beb 0x335a05bc0cf016d 0xf446a840cf8a96 0x347e30c8d1e99af) (w 0x58a6a8c60f1aa5 0x8f472c41638cea 0x33562a78cd49aa7 0x37426a5c2331a95))) (q (q (w 0x4407c4dd18c36 0xf3c26f40f781ee 0x17c42a240f989ba 0x184c72044dd8a82) (w 0x15061e58d1e89bf 0x1516434807b0fc5 0x347e434807511c5 0xfae1f583ef0289)) (q (w 0x329600280d31949 0xdf2720c1730509 0x185c316437d800a 0x3b1e08689c69cb3) (w 0x3a22392c7250f05 0x11fa764c97d12f6 0x35ba765c4530202 0xa9c15281950576)))))))) (q (q (q (q (q (q (q (w 0x10f42474ecd800a 0x17845b54ecf89ee 0x8645c34ed18bb6 0x60474781c1038a) (w 0x3a3e0868120970f 0x662106c9310419 0x2c46614ed3809a 0x3b5600281250246)) (q (w 0x2aca76bc10108f9 0x259423d81010736 0x15a42864ab3800a 0x351e0788d468ad3) (w 0x3b666a383b108e9 0xa9a76dc37d08bd 0x117a76ec10f04d6 0x3b7e4c389d91692))) (q (q (w 0x117c32480310f15 0x144c389d908c2 0x11c1f980908f17 0x13144e5409188de) (w 0x11be63488f687e7 0x2a024e5c5a709b9 0x3b8608884d1064e 0x159c564cac917d1)) (q (w 0x36b66d68de49dc7 0x18642a3855f176d 0x3b9621588f6976f 0x6c00a801f0f35) (w 0x12ac27b47df8fbe 0x17646e54ee78876 0x3ba60d28c049b97 0x19425fbcbf70c49)))) (q (q (q (w 0x1ca2775c637098e 0x11f2776c10709a2 0x194a777c1070992 0x1c9c1d14ef19c9a) (w 0x13c06d86971de7 0x1464c8123023e 0x1e7c35d897b135a 0x41c22586270f56)) (q (w 0x131c2668a289deb 0x17f423a4ef7800a 0x41c0914ef98bd2 0x2c760028b1c9df7) (w 0x299a5e9c00517a5 0x143434a67800a 0x36002800c8d0f 0x31f2345c0050d15))) (q (q (w 0x1434b4c7d800a 0x1a36002868c8d2f 0x29da349c0050d25 0x1436f4a77800a) (w 0x1b6e00286da8dbf 0x73a348c0050d21 0x1466c41cf800a 0x32ce0028cb299b3)) (q (w 0x28a2674c00519d1 0x141604a29800a 0x32860028ca08583 0x2d9a661c0051985) (w 0x146b74b67800a 0x32360028c8c9adf 0x1fca74cc0051d31 0x1475847f3800a))))) (q (q (q (q (w 0x3ac624d84da800b 0x226a77ec1a30385 0x1b540cd4eff8c2a 0x152c44d4f018d26) (w 0x27a41404f039132 0x2444719891293d3 0x13144b04f0591d6 0x1a4c53b4f078636)) (q (w 0x1cdc1188a289e13 0x3c2e4c782b48463 0xd12786c4ff18e9 0x3c1c787c7cb0e2a) (w 0x7dc2e84f078636 0x15244244f118402 0x1a92424c4fb0b0e 0x2292789c06f0d0e))) (q (q (w 0x3c5672c862d0c26 0x66636d86d30331 0x276a78bc4bd1935 0x12f432b4f19896a) (w 0x184c30a89409e37 0x5400d87949e3b 0xf0a78fc925003e 0x2efc5e34f218d2e)) (q (w 0xc9458f8ad4978f 0x6f2791c1950b26 0x1fda792c1c30072 0x3ca606e8f2781aa) (w 0x3cae10282030291 0x13745adc16916b5 0xa0c01785209e5b 0x61c28d45218502)))) (q (q (q (w 0x19441fe85b4830f 0x1e4c3cf89a70b1a 0x41c4e34f2f8f4e 0x12ec25a872c9e63) (w 0x2b960ce8ae49e67 0x3cd630b82af0566 0x2b961578ae511b5 0x39e279bca5b0cd5)) (q (w 0x3c423a4e798c3a 0x41c23e4f398c1e 0x122447a4f3b89a2 0x15842af8dbc9e7b) (w 0x3d0679e89249e7f 0x6942a34f3f9e7e 0x1a844ec8b369e87 0x219259bc7ab0f42))) (q (q (w 0x3d1e4a28f4584aa 0x10f42e64f498a9e 0x3c327a5c55d0abe 0x182c7244f4d8c3a) (w 0x2582724c5610aba 0xcc44a68f4f87e6 0x268c44f4f518612 0x1e7c38189a71ea2)) (q (w 0x3d4618486210f56 0x146a02ec05d0de5 0x14fc29e81b50762 0x3d4e2b0855d0abe) (w 0x145c0da83b109b9 0x157c7a985e50a32 0x23d443285610aba 0x36527a9cf491262)))))) (q (q (q (q (q (w 0x2494241890701ba 0x25247a989171ea2 0x187463a4f519e7e 0x3d467a888f498eb) (w 0x227a7aac6691299 0xa4c5a98261103e 0x18742358602903f 0x15842b1826f148a)) (q (w 0x120c47a4f578c1e 0x8342ef84969eb3 0x207c72482a502de 0x183c48b8491021a) (w 0x1e844b787ab0e06 0xf441ea89490c42 0x27fc28c44978796 0x3d6424b481f9262))) (q (q (w 0x220c7ab889f0612 0xd347a289451ea2 0x125e79f89491ea6 0x157c29f80670a79) (w 0x2f43844f458ac2 0x158c60182950c06 0x157c29f4f538ac2 0x26bc48b4f578ac2)) (q (w 0x157c29e83990c42 0x8347a489070ac2 0x125c7a28f530c1a 0xf547a88883069a) (w 0x3cfc4a483d10796 0x3d5c0d28864869b 0xe8a1a6c34d113e 0xcf224bc72d0e36)))) (q (q (q (w 0x7741a6861d0c32 0x4346f9434d83c2 0x984137889f122e 0x25247a88883069a) (w 0x300a1a6c3091e7e 0x194a4d7c5e50bea 0x15347a34df397a6 0x3d2631889929e7f)) (q (w 0x15bc2874f519e8e 0x704646816f13fe 0x2514091806900da 0x65c12982550fbe) (w 0x220c2ef88650322 0x25bc71c8caf0552 0x1eac3d087030d76 0xcc444f81050c4e))) (q (q (w 0x235c2a981e103ba 0xf2c1e883d50612 0x3d42646c34d1276 0x2534310879f134e) (w 0xd3449d8309191a 0x265e2c38996991b 0xd3449d8f3f1919 0x181c4c18906991b)) (q (w 0xc24414862d1106 0x32344a4861306a2 0x2534198889f020a 0x24ec1848229132e) (w 0x3d1a7a8cf47069a 0xd3449d8f510a92 0x161c58f89a29e8f 0x220c4a689170c62))))) (q (q (q (q (w 0x18b444f89ff0c26 0x95472c89450a32 0x15842ae81e103ba 0xd441a6893b0612) (w 0x25247a389310c0a 0x4821a6c865191a 0x12f47524b1f81ba 0x28a27a3c917191b)) (q (w 0x184c3314f518ade 0x37141594f578ce2 0x121c47a4dc58562 0x120429685b69eb3) (w 0x1e9c4bd8ec90f26 0x1e427adc6270f3e 0x8a433b8f1f0856 0xf541e882530fbe))) (q (q (w 0x3d5c4a48f3f0796 0x159c2b1855f069a 0x1e464328255128a 0x245c44f810d1eb5) (w 0x198c333861b0966 0x251411485670f22 0x252479f886504aa 0x158c2af834d1eae)) (q (w 0x3d6e72488f48f23 0x4447aecc01120e 0x186c2598917113e 0x252449886630cce) (w 0x3d7e2b1855f1eae 0x19dc78f842b0eb9 0xf4412987df1ebe 0x9544a283cb07aa)))) (q (q (q (w 0x3d5c4a48f3f10ca 0x1e442b1855f069a 0x12247a38f1e869b 0xf541e883cb11ea) (w 0x3bb448b47918b0e 0x18843cf897b134e 0x3cfc3c889490b0e 0xd344a687911292)) (q (w 0xd364328255128a 0x1bca3c8c76109d9 0xf442af853d1e8a 0xd3449d86150ac2) (w 0x36f424489248fbf 0x24ec2b0855f0fbe 0x269c77047df869a 0x18943cf8f3f92f6))) (q (q (w 0x3d5e30c86629e8f 0x3b227afc39909b9 0x4342404f61821a 0x3bce34b8ef29ec7) (w 0x2eb615c83991759 0x28027b2c0430721 0x1eac3cf870312f6 0xe6444f810d0c4a)) (q (w 0x14fc29e8191034a 0x3d9e2af8561122e 0x227c30c8f3f1299 0x25244328f670c3a) (w 0xd3449d89170fbe 0xd363ef89491c1a 0x11628c80450a2d 0x11f21b5c36b0ddd))))))) (q (q (q (q (q (q (w 0x183c48347df821e 0x158c224844b0c06 0x4345064e0d8ac2 0x38042404a0d897a) (w 0xff47904f3f897a 0x7840ee881e9ed3 0x31d240fc5610aba 0x282263ac5610abe)) (q (w 0x253463a889f062a 0x15842af8dbd1292 0xd3445c89250452 0x2e7c1514f6b90ca) (w 0x1eac3cf8703134e 0x37643354b9f8c4a 0x36f44a48f6b0c32 0x15842af8563124a))) (q (q (w 0x3dae1a688b90452 0x200407580e50e11 0xd0c16982e70522 0x158c30c866b0612) (w 0xd3445c82290abe 0x3db643281b5034e 0x8a47b68ad11299 0x1eac38a834d1172)) (q (w 0x3dbe64e89ac9edb 0x25ec3d58703021a 0x3b8448b4f718f3e 0x3db429f8619129a) (w 0x269c4bd85610abe 0xb841a14ee18f3e 0xd3445c82291edb 0x18643354f738e2a)))) (q (q (q (w 0x158c1848315129a 0x3dcc4414f758abe 0x3dd43128ee10f56 0x1bca770c34d1172) (w 0x3d1429e8f738912 0x157c77089490c2a 0x3b867b5856107a2 0x21947708c75113d)) (q (w 0x25ec4d38a3e9dc3 0x252418a86250f3e 0x28fe30c8615129a 0x3d0a5cfc315173d) (w 0x3d0e2b0855f0c3a 0x25227a2c55f09b9 0x3a5430a894d173e 0x227c7a281910a7a))) (q (q (w 0x22e42b0855f1e86 0x3b842598865069a 0x2e7c7b989489e87 0xf541e8864f09b2) (w 0x136663a889f0966 0x136414d8f671291 0x3b841d481910a76 0x22e44328f4311ea)) (q (w 0x28fc29f429b869a 0x31d448b889f0536 0x3b842598f430732 0x22e42b0855f10ca) (w 0x2d2c45c429b869a 0x13663d58715069a 0x136229dc0fb1d79 0x13661a688b90636))))) (q (q (q (q (w 0xb4c0868689023d 0x2d2e189889e947f 0x189426c894d0c36 0x8a41a4834d1172) (w 0x22e431287ab0e2a 0x37464144d9869a 0x172c2de8944973f 0x22e2770c229083e)) (q (w 0x13b27a1c34d05c2 0x15742af85cd083e 0x8a47a1834a9e8b 0x22e431287ab0e2a) (w 0x15ac0cc4f43869a 0x3dd654889449ed7 0x198c33584db0ce6 0xf541e8855f0ac6))) (q (q (w 0x18843d0898709b2 0x39dc14d893b0a96 0x1c541a688b90452 0x24ec2a586210f56) (w 0x39ec45c43d18536 0x9bc15844db869a 0x136c72f889f1cef 0x1eac38a83d1129a)) (q (w 0x22e4114854b0c42 0x136414d893b069a 0x207a1e8cf431106 0x22e226dc9310c1a) (w 0x57a40fc34d075a 0x158c44f83390222 0xd340f081dd0abe 0x253414d893b0a96)))) (q (q (q (w 0x57c6ec82b082bf 0x8a42f68e0d103e 0x269c441834d1172 0x24ec2a586210f3e) (w 0x11ac53c415f8536 0x9bc52282b50c06 0x28fa19cc5610ac6 0x152c31087ab0d76)) (q (w 0x207e14d893b09b6 0x215251fc02f02e9 0xce444f881f04c2 0x245c1e882d302be) (w 0x1c0c26c834d1172 0x136c2a586210f56 0xa6c49d8f431106 0x7b40f9850e82bf))) (q (q (w 0x152c7ad89308673 0x1c4c3b08b6887a3 0x220c18482e10686 0x158c57b86630cc2) (w 0x22e430982290abe 0x85451444d9869a 0x16dc66684b5103f 0x1e3c3dc834909d2)) (q (w 0x32d43b7870d0eb6 0x245c0e0816f0a1e 0x1dc421088f500f6 0x13ec2a485671702) (w 0x2c144418d4b09b6 0x24ec11488d70aa6 0x97c4a288b90536 0x7741a684d90cda)))))) (q (q (q (q (q (w 0x25247ac890703ae 0x37479844d982be 0x220c25989170ee3 0x121457b8661120e) (w 0x158c26c89250cde 0x57c4a486130abe 0x9bc53c82b489b3 0x25223c7c6170c12)) (q (w 0x245a53cc15f1e7a 0xd3445c8229141a 0xc2464d4dd9924a 0x271c07d82af1c1b) (w 0x1e3c25e888301ba 0x227c4838925122e 0x13644a68a791bb2 0x25247ac815f1292))) (q (q (w 0x15244cb415f82be 0x1e3e2f682b089b3 0x220a4cbc60b0a31 0x27f428c80dd0c82) (w 0x15741e58907072e 0xae21e5c3750ac2 0x173253cc30901f6 0x15742af84430ce6)) (q (w 0xe7c0898bd48887 0x57e0af886497ab 0x37660ba86c90db5 0x10b439c8d490dc1) (w 0x14342de83db1ae2 0x25bc4c387750f26 0x154c3d0879f0f4e 0x24ec27d822911ae)))) (q (q (q (w 0x2592216c5670536 0x17d41494739820e 0x6dc0d84e5f8bca 0x98440a41b180b6) (w 0x183c5a98293113e 0x1f3416982e11106 0x6d40c88229122e 0x22e431087ab0e06)) (q (w 0x57c43283d1069a 0x146a0dbc29b1276 0xf2c48b43d1836a 0x23d40da83d10712) (w 0x15742a588651262 0x6dc0af829b1276 0xdd41708b9e902b 0x2e7e26d83d11106))) (q (q (w 0x257273dc2e1140d 0x227c72f80c70a76 0xc2418a88830522 0x281c1a48f4305a6) (w 0x6d43d587150452 0x22e440a862102be 0x123a29dc865069a 0x3cc60db88158c3e)) (q (w 0x6d41e883890795 0xf2e0db815f0aba 0xf2c12c844304b5 0x25341a681dd03ae) (w 0x96679889170a76 0x10b212dc6731e95 0x96c4a2825f013a 0x964498854b0c4e))))) (q (q (q (q (w 0x24ec0ee81d71e62 0x249429d894d0536 0x5bc1404259869a 0xf2e26d886484b7) (w 0x18943d08b9f10c9 0x241c0af855d0a06 0x10b61a688b9036e 0x16f47708f451289)) (q (w 0x1e4c3d487610452 0x24c42a586210f4e 0x96414d893b085a 0x162c5144443883e) (w 0xefc20f875c8a77 0x6c4288837511ea 0x1e844b784fb03ba 0x1e7c3ba8c3f0732))) (q (q (w 0x24c412c854b0c42 0x64414d893b085a 0x110c1df425982be 0x7740d883750a16) (w 0x1e7c3ba8c3f0732 0x10b4498854b0c42 0x57c0c8829b1276 0x27640db89071902)) (q (w 0x152c31087a112de 0xa6c49d842d1262 0x23d47a1888304b2 0x6c41698a068363) (w 0x6c61a688b90452 0x2f438480eb0605 0x9bc53e8acb0c06 0x158c0eb81b30c2e)))) (q (q (q (w 0xd342b081e103ba 0x252430481b50536 0x28ba0dbc15f0362 0xd3445c8229020a) (w 0x57c0db81a3113e 0x284212cc2d3018e 0x68c44f81910452 0x9841a688b9036e)) (q (w 0x6d412c86090526 0xc4c0d8894902be 0x68c44f834d1172 0x3dd212cc15f036e) (w 0x2534386866d130e 0x22e41148a250696 0x227c26d8191069a 0xa4416981b70346))) (q (q (w 0xa5c2fa8af704c2 0x57c30481b504b2 0x241a0afc1b11292 0x2c1445c41b7960a) (w 0x57c441834d04b3 0xa6e7ac890682bf 0x21940d8894902be 0x15842ae869c82bf)) (q (w 0xd3631886468363 0x1f1455489650535 0x161c25e810d1aea 0x10b6309894d122e) (w 0xb4c4be8e2b06b1 0x159c06e89e516e2 0x181c1318931120e 0x2bdc31688830c0a)))))))))) (q (q (q (q (q (w 0x15846de893b085a 0x157c0af85cf128a 0x220a221cf410aba 0x6de3048607036e) (w 0x36f449d842d0c5a 0x57c2e789450ac2 0x110c45c855d0abe 0x844514442d9e82)) (q (w 0x14c42128d711e92 0x269c22682e905b6 0x13ec2c380930eea 0x2dc45b689e50a92) (w 0x15842a98dbd1276 0x1814498856711ae 0x15740af85cf128a 0x157c611894d0c62))) (q (q (w 0x241c631888301ba 0x227c30b862d0c0e 0x220c12c8f41085a 0x18b4303890718c6) (w 0x24e216889f0c2e 0x24ec12cc5871919 0x157c33e89251b7a 0x253433d89450ac2)) (q (w 0x10b648b80930ce2 0x38044cf88c30cad 0x110e25e810d062a 0x6f234ec2331451) (w 0xb847834a1182de 0xa940588520944b 0x2fa40cb82630506 0x18c41708af3164e)))) (q (q (q (w 0x261c3e586a10e06 0x2c618a8f490f86 0x1eec3b08e6d122d 0x19b44a285670c9a) (w 0xf2c049866f124a 0x31c6ea86fc945f 0x2bce0868ea9054a 0x1a26130868916e5)) (q (w 0x112c5798b831b39 0x245c2af8563021a 0x19bc49286130d12 0x15242b38a2f05a6) (w 0x24ec049866d128a 0xa6c2b0855f1b12 0x3d64072845a8d13 0x227c1378603052a))) (q (q (w 0x15841ea85630d12 0xb9c40082d30c26 0xf2c21688b9145e 0xa6e582829a87ab) (w 0x10b445c83d51106 0x1a265378df287ab 0x227c1378c4f1ea5 0xb4c3448309062a)) (q (w 0x35a44d38afb1bd2 0x1d6c3ac8715130e 0x174420f84ed0eca 0x36f4341893b1a1e) (w 0x15842ae855f09c6 0x22e4049815f11ae 0x241c4a68631085a 0xf2c7a083d51eb2))))) (q (q (q (w 0x10b414d88b88797 0x2ac214dc3cb1106 0x380479f899f0a5a 0x43418a8443097a) (w 0x2194508850e8797 0x57c27d85670a92 0x18c44c987c312de 0x21940c081b08887)) (q (w 0x110c05889311106 0x1f2c38182a90322 0x249433c89451326 0x245c18a810d0796) (w 0x185430b893b113e 0xf544a686310536 0x10b445c809311ae 0x24e21688b9036e))) (w 0x161c3188d910ca5 0x163 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32040223829836485148057604),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(26,515044718053547161499015979150),(34,73753182891143742128226472),(40,13208337187768711176199),(46,113263121064073),(47,13825794191),(59,8301940153461960220805),(66,631422266450292404973601161388),(67,193521630584909),(72,4482939936853616213817596201468037),(73,2040043),(77,139654822838458),(88,4685981958111746310204),(91,15237379929192538488851),(103,544994935452770340),(123,116560313417877),(124,17047486687),(139,1491095),(140,954848892909928583),(150,75564874335441879278264467),(151,9224371956933029240979),(166,1288056434617171990),(174,1540353673946349590),(175,1925297),(176,1031430430090764457),(177,77077913385024565716205728),(178,9076883578782177681577),(186,1315079681447600132),(187,1315106069726666756),(195,1062975419295572101),(197,810742502202318980),(198,73752887527039391577047172),(199,1026919682631049348),(204,32038674285319895036256262),(205,1324114368627269638),(215,819750800968704134),(217,1035927981531652230),(228,257522661627167870579594543126),(231,1769972931565568044),(262,1026940575633997924),(267,126941269622481847775969294),(272,572024229395677246),(280,152464114477142015958780054190553332850734),(294,633896029395852146353091379345),(300,572019281996030039),(301,1387199398966370354),(310,14757656497436332810258),(319,18135842874291025357209612),(327,1071983720276615343),(328,103366241058964),(343,104465886920854),(347,2892057),(352,262462330902642123870004674578),(356,864795044384964763),(366,25501851677),(383,1400667318371532822),(384,105565801316508),(386,103915929854108),(387,572010485298667549),(412,13134550210374361653293),(422,208915732987964),(433,80273342496835),(437,126045163959114853190877234),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(445,1459212463857246212),(446,30225949706249592599789572),(456,954875284611965060),(457,1026932878649892996),(458,1026937276696404100),(459,1026937276964839556),(464,1468220762757849094),(465,1468229558850871302),(470,210015244443713),(471,126457663250566),(474,1121523314164293729),(481,15053020595190753755202),(483,923326993851793540),(485,38387896242242555199627319),(486,932334193106534532),(488,8707894634869595381927),(489,986377388634980484),(491,119860593524899),(501,7564052382712339865754),(505,17046446175),(516,68629144009654251201440942259461283910),(517,1153058410315120840),(519,1153061706366836926),(520,77380624486822979638263982),(557,119860996235410),(562,940867074691396281538810707988),(567,1080989268317249641),(585,1531276106215890964),(587,262474119257666047147430658054),(588,15385134048311459332122),(592,869294245496037512),(620,4685981958111746310192),(621,129204764352612),(622,130857387475110),(623,140204444623077),(638,16108069005),(640,15436906723),(653,129757741613220),(656,6247229765882061438279230744051718),(667,69824827531319),(669,18777597050402363529304283675741339692),(672,9408924972109419520162),(674,1117003217701371920),(692,107598567378292548068548676),(699,13429734148748914294828),(704,131957301805228),(705,130307430383788),(714,15053047628335000698926),(715,13503584177088541343783),(725,1080995317645164718),(726,1144046262788145326),(727,1144045712428351662),(733,111225640025578959729721392),(753,1927607717301207090),(799,74357940935341590908985522),(800,1103494072113733764),(819,1153061708313116862),(820,210015244443710),(835,1751936540138848260),(837,1769950938648330244),(838,1787965337157812228),(839,3579091736498750930966),(840,1751958533056086060),(841,1823994134176776196),(842,46732801359901),(843,1842008532686258180),(844,636376444459064147031975338120),(845,229252201357332),(846,18777495598732707710884520403124232238),(847,22885007420),(848,3547445),(849,270245118055989268),(852,3252489),(853,4169450606599229415441),(854,3547409),(855,128452426897000134244352014),(859,3449113),(860,3514649),(861,3547417),(863,25692699239116720285319180),(864,3547421),(865,3547423),(867,3219749),(868,3252517),(870,3350821),(871,3186983),(873,3252519),(875,14646976032994075500562),(876,14352044320389790793794),(877,1783483730447679532),(878,1153054011731583152),(879,1842030525603495980),(880,14499618272979467206722),(881,14794766178158820032578),(885,3350833),(886,14942340130748496445506),(887,1878068121400131634),(889,113263121064070),(890,549492487161815069),(892,1144051208039678048),(893,139649251811423),(895,3137847),(897,3547447),(898,117268165960611931365933084),(900,129202415255684),(906,3547457),(907,3252549),(909,3252551),(910,33853944789819434383802372),(913,3318087),(914,2990417),(916,115465033918161135642271766),(917,80273342496875),(918,14610298737421724516418),(919,92368775725188),(920,1026900988382969956),(921,109960961769604),(922,954843394345042004),(923,277330608654923736974124138512),(924,188022797295701),(925,864771401797632064),(927,207263646646332),(928,292766964349321224),(930,4686022493256701952060),(932,279253416017051656),(934,436900846740488214),(936,1396161517908705302),(938,1143994578694602878),(939,1080944183911415920),(942,66527433597008),(944,3514721),(945,80273342496854),(947,819735405523927094),(949,1878058225996832845),(950,3449189),(951,3481957),(952,51682885673013),(954,3383655),(956,3449191),(957,3481959),(958,2941239),(963,13540387581146570522690),(964,1035908187637710950),(965,567611260901206969603140772922492585132038),(967,1108020211259728038),(968,28790497360),(969,3481969),(970,1008886589873487968),(971,1860053722890649650),(972,810728206269186100),(973,657604719426961424),(974,1121499673590669445),(977,572023680109404210),(978,9445881518900173586611),(982,8634116662475879710870),(983,4169455102501000355844),(985,75566940623001156706558099),(986,1387163114612752404),(991,153935184723973),(992,114856955905946314494738492),(998,544992733879042096),(1001,572023680109387824),(1007,12617996332616565317651),(1011,10403111046),(1012,1098984424098521116),(1014,98966516178965),(1017,51177427936563469212387987540404125700),(1028,1098994319703179412),(1030,1153027620231053373),(1032,77380661380287484403196064),(1034,14228717689),(1036,28412966863738020437475350),(1037,1117012568181407864),(1039,2251609936497372893390938420232236),(1040,544968543817842724),(1042,792728653515522181),(1044,140204444229813),(1046,9003042556543770403012),(1048,69827109249089),(1050,815248301188522150),(1052,9076667379610442653865),(1053,1040429932092973222),(1056,869295345141883030),(1058,1148554810352263394),(1060,38387564200851427920691238),(1066,1396163717603188786),(1081,1040455772025577638),(1094,1491011),(1095,1040455772025577641),(1108,1544768760739938326),(1121,1724912745834758166),(1123,4990076935272673854947752901050516),(1125,8855301951524280041616),(1127,572019281861730359),(1129,9408969986663605567636),(1130,4464580473187998277652),(1132,1031423831812767891),(1133,77077654900915705845399702),(1135,544992733879058492),(1137,1116972980930379896),(1139,815244452427899013),(1194,175926223011895),(1195,12618036870511105556559),(1196,8855473083358559150134),(1197,193520556761168),(1198,1107989974220185750),(1199,846776247090651269),(1200,210015244501054),(1201,210015244501047),(1202,1540282755446382614),(1203,6383316631413488566420),(1204,1711554782625964100),(1205,9408893426020367302818),(1206,1720444882952806462),(1207,3416421),(1208,1265563178176659478),(1209,53332152991752),(1210,1144045712428294318),(1211,188022998622278),(1212,1387155418501275701),(1213,3383639),(1214,3383607),(1215,35737819201544),(1216,279253417023684628),(1217,382840056878374934),(1218,170982581739575),(1219,3416445),(1220,3121505),(1221,67077457846366),(1222,549494686386733133),(1223,130857387319462),(1224,153937466810388),(1225,14093884496544566927422),(1226,66498963579883003948712076),(1227,1062975421309165732),(1228,1265563178176757782),(1229,4685909895567288754198),(1230,12655038443398636167190),(1231,1540282755446104086),(1232,1396149973036736534),(1233,1396163717401862197),(1234,186922815889428),(1235,3383679),(1236,3137917),(1237,69824827367484),(1238,1540278906820018231),(1239,135802303979653),(1240,208915397484645),(1241,135802303979668),(1242,3121521),(1243,4501514521223411597392),(1244,1387141674136125469),(1245,13208364209916567396422),(1246,98964100251700),(1247,136902083248192),(1248,105561170018368),(1249,25703686248),(1250,3137657),(1251,423386199433068564),(1252,3121473),(1253,1148544911861473446),(1254,1711434936193818669),(1255,572024230268117086),(1256,3121461),(1257,207266465456208),(1258,2941271),(1259,2548021),(1260,3416405),(1261,436900846606368788),(1262,1878030185027371028),(1263,3448953),(1264,8120967248),(1265,436895898468384797),(1266,46733271146516),(1267,2892097),(1268,1445688469291941924),(1269,210015244632158),(1270,28723593276),(1271,3449173),(1272,1153061708312854623),(1273,9445818439365111021737),(1274,3407993),(1275,175930383802428),(1276,2793593),(1277,66526158282805),(1278,544983389372448788),(1279,6863004042621361627236),(1280,103374594950228148538884118),(1281,1720444882952658999),(1282,3137857),(1283,66524816048176),(1284,66524816064560),(1285,8412724170455587283040),(1286,4685909891719199383600),(1287,2629943),(1288,96768366002213),(1289,75867068865325044331724948),(1290,8633945523490613698722),(1291,7822288786995836600404),(1292,544965795038658580),(1293,9445818439364976648352),(1294,1387138925356941332),(1295,175934678769712),(1296,136905774579798),(1297,314473646385435442613838397520),(1298,69825498456117),(1299,1121526065091354820),(1300,262470492037476332793191841836),(1301,9408924976506190790818),(1302,134703597158452),(1304,1098981675319402643),(1305,1098995419684708499),(1306,1031448573777313925),(1307,846776247359185044),(1308,3088693),(1309,1148522370866495638),(1310,1148524020133937302),(1311,1315079681447600149),(1312,14093884491596093440062),(1313,1108020210789826710),(1314,1098981675453816980),(1315,1053947328648847525),(1316,3416373),(1317,8633945525140149616802),(1318,1535760461839351828),(1319,267426484283635822124312592404),(1320,23958855784),(1321,257522057164249056065618214932),(1322,571989054014909715107240132740),(1323,1071983718196240553),(1324,855784546259771542),(1325,9408893424920318804130),(1326,572019281996062800),(1327,3514709),(1328,1085473624411111560),(1329,11342733448),(1330,3449209),(1331,484579372508127609298420768501293839138852),(1332,9445881516151260635312),(1333,14942340133497879494722),(1334,207263646760980),(1335,69825498669118),(1336,116010759012502),(1337,1148518522240155798),(1338,1531270607113969684),(1339,1819512527466643500),(1340,9076622340864583655447),(1341,1040442026653720711),(1342,1121499673590669476),(1343,131405062922374),(1344,115465033918152339079282710),(1345,9445818464102981640328),(1346,1085473624411127944),(1347,73751559406503730701631636),(1348,1335447),(1349,1860016886029533206),(1350,124825649627337670324174870),(1351,25301041260),(1352,208914793406524),(1353,38387564223371075929227312),(1354,69827109068848),(1355,9224227824150620070042),(1356,226503757905980),(1357,9482747966750613733440),(1358,170428664832038),(1359,8120352788),(1360,136902687916128),(1361,131956697792621),(1362,1031448573777617060),(1363,1387154318989631508),(1364,3449175),(1365,4686022481711024578582),(1366,1724930340168548422),(1367,175930383802416),(1369,3813571725788028250200155760373684982306095108),(1370,23689609224),(1371,69827109330999),(1372,73753330487615982296203460),(1373,1080994216388403336),(1374,633896029395861152452834492561),(1375,67076719624252),(1376,67076719509564),(1377,72544183284552820330168453),(1378,1387141674270367780),(1379,262473514794756239832709087236),(1380,940942028424285317519381069860),(1381,1121496924677243028),(1382,12618144956902162448454),(1383,69823350931511),(1384,1441221704109449264),(1385,1121495824963444757),(1386,1396149973036736550),(1387,572010484829143110),(1388,75566866777478066511241399),(1389,1099008066820259909),(1390,3121495),(1391,3514711),(1392,3210012724991399206932),(1393,27985395820),(1394,631420149206578397316054794390),(1395,27649646686),(1396,229256362598501),(1397,23019135070),(1398,436900846740586566),(1399,572010484829167686),(1400,25502408812),(1402,1531270608053510173),(1403,140754200477877),(1404,140754200461543),(1405,25502408764),(1406,47834460241940),(1407,59380138115132),(1408,633898146528692003996467200157),(1409,436900845264027708),(1410,5704785973),(1411,1080989267109191734),(1412,2398355982998929981462),(1413,1148555905367113890),(1414,77380144857956366622785709),(1415,186922815889461),(1416,1153054011731607725),(1417,46734747287572),(1418,382851049779789832),(1419,77380144857965164662227148),(1420,549498532529684540),(1421,549498532529610800),(1422,63473212966840620113051787592276123692),(1423,1261054628464869384),(1424,9003042556543501901988),(1425,1099004218328064164),(1426,16711852200),(1427,1711434936193916973),(1428,175933739245628),(1429,3121433),(1430,8117414155484147056661),(1431,227055661408326),(1432,209462670016580),(1433,1585329197751713809),(1434,25503309946),(1435,1697903792319922196),(1436,140754200477925),(1437,4501460464282242752580),(1438,73752924623181822558904340),(1439,1711554781082255380),(1440,169880251236372),(1441,77380144857965164661964972),(1442,1085498366040080493),(1443,170427993702438),(1444,208915397189701),(1445,129204830609471),(1446,1396163717603188789),(1447,819754093932625941),(1448,186926976639044),(1449,1098981675453816996),(1450,74357940935336641831592114),(1451,7084401004151520624668),(1452,1396146124611698710),(1453,8634116660276118233255),(1454,193522570109015),(1455,175926222913565),(1456,1387155418165714980),(1457,9003042535651304448173),(1458,819740899793092629),(1459,1787965339640979460),(1460,23624147041),(1461,549485889286799380),(1462,549498533872025620),(1463,1711554782625964052),(1464,226506643775508),(1465,59379332571156),(1466,13134635782615975370820),(1467,186922815889437),(1468,8633927506343123763357),(1469,508942496047693869),(1470,1540347076876484630),(1471,229253879201852),(1472,4169450606599229538352),(1474,633902377769060657947357741201),(1475,579425156325521922339992903816),(1476,2531609),(1477,102770058244436240212721684),(1478,109961632456725),(1479,959366238378991749),(1480,1098977826827509908),(1481,1387155418031472676),(1482,69824693067829),(1483,25502916716),(1484,900799097895395409),(1485,1531332180906229780),(1486,14093884496544566927454),(1488,2793753),(1489,75566940623001154357485715),(1490,2810165),(1491,26297162157928486757777430),(1492,1616862093402554430),(1493,77380661420849021798850743),(1494,6937193211099269804917620864696407),(1495,1121530463808970977),(1496,139650863194285),(1497,1121523316177813670),(1498,1237125),(1499,631419243840446821342454792354),(1500,633897844481704544924962390160),(1501,3121509),(1502,792726454156828805),(1503,8633945525139679756445),(1504,9003074083391569952837),(1505,572003887423651869),(1506,1067469673342738564),(1507,633896030576466281221154160797),(1508,1107994922022486151),(1509,99515734925349),(1510,614092010897345138692159750264),(1511,1144046262788087982),(1512,66497856833789775383339156),(1513,314470321470415540720478142508),(1514,886468435123296013547863326727),(1515,73752924623181824371146837),(1516,69521019978091384634785926),(1517,13208620918393929523298),(1518,8855464075059792781364),(1519,74357461319985228361810054),(1520,633896029395829624506663829661),(1521,187474920702012),(1522,1279072325979054100),(1523,572004985593045021),(1524,1711434936194211900),(1525,9076870067985174544455),(1526,77380513828852892863684768),(1527,1107986125592977431),(1528,633898146528692006746655572128),(1529,1108012517093335079),(1530,1040435979809603759),(1531,8188272700),(1532,66527433482300),(1533,69827109388348),(1534,2809977),(1535,140204444647649),(1536,4464580491881843695638),(1537,1098981675319574661),(1538,1148524020133937318),(1539,572023680109625406),(1540,103366240837765),(1541,544992735221399572),(1542,8855473099851636269140),(1543,8120336392),(1544,126458065109075),(1545,1108012517093875847),(1546,544992735355494422),(1547,124807187701924),(1548,124806717800596),(1549,9445818464106471563440),(1550,1148548762367180966),(1551,1153027618216861757),(1552,633898146528692003997742284960),(1553,9445881518350417797303),(1554,1040432131183132807),(1555,9445818439364506919072),(1556,628947897897755379059177734292),(1557,864795044049420444),(1558,1031423832416747653),(1559,1108016912255041711),(1560,1107986125795221654),(1561,13208364209916567396390),(1562,1040435979809628310),(1563,74357940935336641697374386),(1564,69824827367453),(1565,1107986125593821247),(1566,77077654900917355112841366),(1567,13208413748962578186278),(1568,572004986935320598),(1569,8855301943827497287845),(1570,1148524020133961878),(1571,77077913385045457242562722),(1572,572004987136606237),(1573,609140252142192199291855085715),(1574,116558702747783),(1575,1121500773102297223),(1576,544983387359035430),(1577,1108016365720871110),(1578,819740898450972726),(1579,633902378211998707192077582498),(1580,1035913683047817277),(1581,109961632292925),(1582,9372026978707803414633),(1583,238048629997616),(1584,1121500773102297238),(1585,140754199961781),(1586,1396163717603188774),(1587,8855464076159304409142),(1588,1026930674324349033),(1589,1080990362527146085),(1590,63777589254200074196631684),(1591,109963377123391),(1592,66524816007197),(1593,5192928280801167231442936556495010),(1594,129208119910569),(1595,15680218908594258329636),(1596,1747442840008957956),(1597,1878060425221546020),(1598,262468981064678267941168398340),(1599,46733807763476),(1601,15384967400829514850324),(1602,869298093987987519),(1603,123314603042287727034376258),(1604,64079746868077093224218708),(1605,23623114843),(1607,1531283802394566676),(1608,69825498693694),(1609,1396149973036482579),(1610,170428463505427),(1611,193522570109019),(1612,18791178259),(1613,4685909895568832315412),(1614,1396161518378606614),(1615,46733405380628),(1616,207993875794555023565875363844),(1617,1720444884026662967),(1618,1823994134915096582),(1619,13208440776058102145091),(1620,981897982156210240),(1621,14094708658021262041135),(1622,1720444884831944763),(1623,170428463505458),(1624,1711437684973281340),(1625,114851937648368659401637916),(1626,1878063174000615460),(1627,144294678971646624732480153884450944811036),(1628,3113067),(1629,25501859899),(1630,153940821983252),(1631,1720444884831576111),(1632,22817710147),(1633,3099395315889445421062),(1634,77077913330981370322133154),(1635,13208337187766832357414),(1636,1396146124343336982),(1637,25501769773),(1638,25501900859),(1639,14021128834667986427981),(1640,9194905620),(1641,13208337187768912715823),(1642,544997684097597508),(1643,1148550411433287887),(1644,841831266974903526344485814276),(1645,108202698242201286787850310),(1646,108211847831768195333365839),(1647,66527432982536),(1648,9445881516150924902576),(1649,13134568226422474448964),(1650,9445881489759759950000),(1651,210015244607582),(1652,519972560299795235629690440237428496515116),(1653,18858582120),(1654,13208413748962577801223),(1655,8892235975917911023752),(1656,14094897809210108289103),(1657,175930383802427),(1658,114861087431616193937047612),(1659,108312969494662),(1660,15237560100670256332850),(1661,21475369019),(1662,20736819220),(1663,1026937276494618756),(1664,175926222905361),(1665,1720444884026376251),(1666,14093884496544365551703),(1667,1711554781082427469),(1668,2271899778577775274351287710793772),(1669,9076883578784056795311),(1670,119860593524822),(1672,25502916735),(1673,9408947493957323702462),(1674,186923084324932),(1675,292768064666255380),(1676,631423777865834847792350462114),(1677,959372835784401053),(1678,4501473983878291660877),(1679,9150490364358582894712),(1680,9150670547930928717944),(1681,23623114831),(1682,8449599694789079015572),(1683,69825498693692),(1684,8523620412),(1685,122408425186410819356295234),(1686,119688342092277903713206338),(1687,4685909895568832315421),(1688,193520556679185),(1689,8892384591956164354210),(1690,1153056760309465214),(1691,134153036538019),(1692,1130537659036631188),(1693,154487894032464),(1694,959366236432547868),(1695,869294244891959444),(1696,1080983771162443888),(1697,123323420617485105863802946),(1698,2398355985748178911254),(1699,7859209291242790887558),(1700,25502253147),(1701,7583834157),(1702,74357461319984127709347974),(1703,13208945174268498190374),(1704,70730019575680607756501149),(1705,9445602256685983105184),(1706,1144046262788169902),(1707,99516809379901),(1708,186922681647133),(1709,8120967262),(1710,886461786031288140784655122479),(1711,8120868931),(1712,1787957642321502212),(1713,170428664832050),(1714,1468220762757849127),(1715,6896296596757286185488083166208061),(1716,229254953082957),(1717,11437445232199360462895),(1718,11437445226701466550279),(1719,421967749342159459622661963987299036446724),(1720,13208337187768711651407),(1721,92912021200905),(1722,1720444884026662999),(1723,193520556703823),(1724,9076653868811560542377),(1725,25503309884),(1726,1315111018065862660),(1727,9408947495606859612358),(1728,186923755413509),(1729,28253823080),(1730,66527433597022),(1731,75264709141078651300274302),(1732,1148554810150936802),(1733,1711434935858372661),(1734,122608969900183),(1735,206716307038309),(1737,126458804101254),(1738,544992735355641876),(1739,1544804499364626494),(1740,125907236061293),(1741,9445818459157528420528),(1742,436900846740586518),(1743,1540298698834763798),(1744,1080989266169765993),(1745,69825498357789),(1746,111225344855152483302244369),(1747,28790497367),(1748,1540284404713824278),(1749,25503310013),(1750,4169450606049741996068),(1751,553996086789464086),(1752,436900846740406294),(1753,9003042540049216602260),(1754,25300836439),(1755,1080956277666685031),(1756,1080990365681393769),(1757,9003096601389706944685),(1758,1121527164602957921),(1759,1148554810687914225),(1760,9187519006128649724039),(1761,1080995317645303982),(1762,74357424264358147099312296),(1763,1121527164602982497),(1764,186922681647157),(1765,14093884491595489370191),(1766,12654934865557425012774),(1767,12618527801903621529622),(1768,633902377769191259588846256290),(1769,1878091761571397733),(1771,69827109421160),(1772,32038674276312695781498884),(1773,1035925232349929606),(1774,188574767759422),(1775,9445818463006959935664),(1776,1540353673946374166),(1777,1031423832416821381),(1778,13134590746619634556964),(1779,53332421566486),(1780,208928684646445),(1781,69827109437502),(1782,66526292500535),(1783,66526158405700),(1784,3088695),(1786,9224493560170953719986),(1787,1387141674270367764),(1788,66527433252884),(1789,153935184896022),(1790,175926222970928),(1791,186922681532445),(1792,103670074941846170930438166),(1793,47834460610615),(1794,188022327369783),(1795,9445881516150320775343),(1796,53332153090070),(1797,53332153090103),(1798,7047228246642347646996),(1799,170432825581621),(1800,153935319310365),(1801,544983389372465174),(1802,9076870067985174880457),(1803,1148544913740783817),(1804,1031427680908943508),(1805,9445881521099398504670),(1806,3539065),(1807,188022327369750),(1808,9445881514501254799550),(1809,9445881516150522241214),(1810,2302073),(1811,1067452079008948356),(1812,1085473624411127972),(1813,170437120548914),(1814,1787984030600568836),(1815,62871263855893024783581320),(1816,238048629940274),(1817,1040457422299799716),(1818,1062975420436652196),(1819,572010485298765879),(1820,170428463505461),(1821,1121499673456427141),(1822,2398355982999265624086),(1823,1121499673456427156),(1824,11363649242107861958661),(1825,238052790689845),(1826,77379554490089513994952861),(1827,71637304344289428509073540),(1828,129207985938633),(1829,1720444884228038750),(1830,554009278781251606),(1831,15385134050509878386741),(1832,572023680713678910),(1833,8120352776),(1834,8449478080004202143892),(1835,544983388030165042),(1836,140754200461495),(1837,140204444623079),(1838,1099005318040944804),(1839,135802303979684),(1840,131957301805245),(1841,96768365756453),(1842,9445881516149314232496),(1843,1387141674270367773),(1844,193529012559952),(1845,129757741613093),(1846,23623114839),(1847,8892398111549998530696),(1848,8449559153044570308740),(1849,175926223028277),(1850,1040432130579267720),(1851,1107989974220185766),(1852,1040432131183288470),(1853,66524815990832),(1854,1031423832416878740),(1855,1031424932129874068),(1856,188022327492678),(1857,991299),(1858,9003042556544038502549),(1859,1261055730124251189),(1860,103374594981762691779313686),(1861,981901280825409620),(1862,1144046262788145329),(1863,1261055728110698504),(1864,1085494515534733448),(1865,1040435979809603750),(1866,1148548762367180998),(1867,1148550411634393254),(1868,2576128490155799620174094440783916),(1869,69826236915806),(1870,886453928013460644046087569414),(1871,1040457421293019305),(1872,105561170010176),(1873,9187437916045448609949),(1874,69826371133534),(1875,1860038328989499447),(1877,10134429716),(1878,208915732537373),(1879,208915396993069),(1880,123160269398222),(1881,229251731570733),(1882,13208413752811003355174),(1883,8120967255),(1884,53332153114646),(1885,1107989974488637606),(1886,66527432982548),(1887,9076838520244908998825),(1888,549492487161913373),(1889,28790497374),(1890,1540340480276619286),(1891,423386199433338900),(1892,15237433991081509568534),(1893,188022327394323),(1894,421967749342159460529356328697169929453572),(1895,633900262407274883261901996192),(1896,46733271130132),(1897,1324087980348203017),(1898,10330555025432120459270),(1899,1540282755446358035),(1900,4949452701291341583086985149694086),(1901,6896266878942124295345860362944516),(1902,1396163716931960851),(1903,1878068120527716429),(1905,114861087454134192073834532),(1906,1080973868241920017),(1907,77380144799411770892746909),(1908,9408879915220948369577),(1909,1720444884026613847),(1910,1720563082667606103),(1911,188022595969106),(1912,115457101791187840623108118),(1913,30830486412040401280090116),(1914,299612925341899657822939398199),(1915,2576128491667288936085707345477676),(1916,1022438075987951764),(1917,18791194632),(1918,824255500174557319),(1919,1121532109115932726),(1920,30830043577577798159613956),(1921,8486529194685113376822),(1922,959356887429316694),(1924,262463237744553761983627837444),(1925,9076870067982288863382),(1926,9076870067985376010409),(1927,210560839303228),(1928,1085498366040055973),(1929,2435051291319650533380),(1930,1153058410180100150),(1931,4685909891720541618196),(1932,3579078225700204462100),(1933,14093884489946423287870),(1934,136905774579814),(1935,1008926177124515936),(1936,262470492037476332790507159556),(1937,4686022490505305563183),(1938,96768366002309),(1939,954848888547090453),(1940,116558701961237),(1941,8744747577974843482260),(1942,71939720383737310022566057),(1943,113945944521174806136946767),(1945,119687567288493311217205314),(1946,616564868735153834017265303702),(1947,5172633493308538258687149508755618),(1948,8117526774614708363397),(1949,188025011888210),(1955,69827109249079),(1956,1720444884228038718),(1958,1071983720276615337),(1959,1720514704155877438),(1960,2292182188181057955849465059819566),(1962,1720514711403552830),(1963,9445881521099197178046),(1966,71032841056137958814048278),(1967,130857387212871),(1968,1860038328989442086),(1969,1540282755446259767),(1970,954875284611965077),(1971,1108014716452937849),(1972,2150170653798360943369593620054020),(1973,2292182188181463694134998152306694),(1974,1441187619047645232),(1975,103374594950228149008785430),(1976,1697904892972613687),(1977,1121520016099434630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722680,get4 s2722680 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722680 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fa42db83411325 0x1dec4c3878d0f8e 0x161c2b387770eea 0x267c46141b18c62) (w 0x434501899d036f 0x28141a1429b862a 0x186c5d543419e92 0x13aa1eac55f0ac6)) (q (w 0xc244d1442d93e2 0x3640658d6e8887 0x1dde5b386da8d13 0x3d8a3c6c0410315) (w 0x274c31247c7897a 0x14446be850c9187 0x264e13282808a1b 0x274e26085910ca1))) (q (q (w 0x1e024f8c6cb02e9 0x27844a447818d22 0x107c21e89250126 0x57c2ae855f0ba2) (w 0x340a4a2c94511ea 0x42c34b430f861e 0xb6c3234a038202 0x31d449d4a058c6a)) (q (w 0x251404989490a9a 0x9c6504a2f90ca 0xb84173804f08a6 0x120423e8ebd1563) (w 0x28bc77d81070696 0x1eac35d871511ae 0x18943cf897b0e72 0x2bce5a580931292)))) (q (q (q (w 0x2d2e22980270d19 0x120423e8ebd009e 0x3bec67d81070db6 0x1c5446b8553145e) (w 0x1e7c4bd87ab0d76 0x8cc04989490c4a 0x2d9e5798945045a 0x47c36d80551695)) (q (w 0x3a24240847d0246 0x2d9c44f810d0616 0x154c5798233045a 0x1eac35d870311ae) (w 0x2514312879f12f6 0x47a579c0931292 0xd14240847d1562 0x2bcc39c8efb020e))) (q (q (w 0x1e7c38a86bb12f6 0x252446b86250f56 0x19dc1ea4ab18126 0x24ec725894d07ab) (w 0x18843cf89a718ea 0x25144928865145e 0x2ac445c80931292 0x2e7426e893a9563)) (q (w 0x17640c889450abe 0x7a40198ecc95e7 0x2fa466a850f0b6e 0x3d7429689310ace) (w 0x25345db893b0a9a 0x17642ee845315e6 0x11f44cf81910732 0x269c76487930902))))) (q (q (q (q (w 0x1c0c4b7898712f6 0x1eac3d0879f0f4e 0x2ac444f810d0c4a 0x154c0f0883f03ae) (w 0x25244a288d70ac2 0x147a0ebc9170126 0x20fe49889ff0c1a 0x2ac617282330685)) (q (w 0x1ea2579c37513f9 0x36140eb4b4b9d86 0x3b1a0ebc0931292 0x241c48b8b6781ba) (w 0x23d444f88831c92 0x153c51784db1262 0x21944a280931292 0x28be26881d783ae))) (q (q (w 0x28a25c1c4d11299 0x1345004b9f845a 0x2ede0868bab809e 0xf0a63ac4bf03ad) (w 0xc247aa4c819a92 0x32361b083570cee 0x20fa681c0550d2d 0x352468a856706ea)) (q (w 0x15842ae81e103ba 0x2bc241fc94510ca 0x35f64a28d0f8ace 0x33ec1a48ab1173d) (w 0x186c3358309099e 0x157c2b18d7d129a 0x75c25988d70aa6 0x261c41f87ab0e2a)))) (q (q (q (w 0x39fc498876b13b2 0x1e844418865018e 0x24c4a489450c52 0xbe40aa8c8c9563) (w 0x269c0af8ab11172 0x24c4a486290f3e 0x2ac606b88011106 0x393410a8ccb14ed)) (q (w 0x3b7c2da85bd0c6a 0x1a343968d070ada 0x48c2008bb70d26 0x2ac444f810d135a) (w 0x235c2a980cd01b6 0x1eac35d870303ae 0x1e9c3c9879f12f6 0x261c441883f0896))) (q (q (w 0x251431487a113b2 0x47a41fc0931292 0x249441f8ab1820e 0x245c31487ab0d76) (w 0x3b8a41fc0931292 0xa5c169893102de 0x21941378a451cfe 0x2e7e4c3896f128a)) (q (w 0x1912646c1cf0da1 0xc241a24d7d8ada 0xb9c0d182af1b23 0x47c400870901f6) (w 0x2e3c06380ef01d2 0x1e84432826f173e 0x18a43d586bb0e2a 0x1c2630780931292)))))) (q (q (q (q (q (w 0xd1464a82e71941 0x48c0138bb70626 0x1c2444f810d023e 0x1aec381871511ae) (w 0x18a43cf897b0f56 0x220c48380931292 0x2e7c0638ab08e13 0x18a43d586bb0f42)) (q (w 0x200630780931292 0x39341698be913fd 0x17d41848295052e 0x253433b8d350cce) (w 0x43408f80c7145e 0x1c2445c8801113e 0x220c41f89070c1e 0x21940f081dd0abe))) (q (q (w 0x1aec49281d70966 0x18a43d089870f56 0x24c4a48945122e 0x7861ea8b8283bb) (w 0xf563d089871af9 0x131c1ea89cd1d31 0x235c2a98631099a 0x1e844c3894503ae)) (q (w 0x154e3d587031346 0x1c260498bfb1291 0x1c244a6861b0cd5 0x158c17083450612) (w 0x1c540eb84b30abe 0x24c4a486290f56 0x78445c456383ba 0x245c49281d70ac6)))) (q (q (q (w 0xb8412d81ba83c3 0x1a433386771172 0x48c184894d0322 0x4344d18553054e) (w 0x7740f0889f04c6 0x1eac38186bb0d42 0x57c2af89170c52 0x25240eb84b310ca)) (q (w 0x66a0afc9250126 0x31d40af41d7991a 0x179456d415f922e 0x241c06e8f6713fa) (w 0x23d44418e49122e 0x153c49d893109b6 0x15842ae815f0a9a 0x24c4a4894510ca))) (q (q (w 0x57e2258ede8127 0x146a0eec3090cd1 0x64415441e18766 0xece2eb853084b7) (w 0x215226dc587173a 0x25ec25f8111133e 0x157625a83c28aa7 0x14c22afc19717a9)) (q (w 0x3af22b0c211042a 0xb9c3244563820e 0x1a5c1cf847e8e13 0x15b42de48019406) (w 0xddc22f483f9a0e 0x734136879690cb 0xe6c66d41cd8ab6 0x100c4f5426d9566))))) (q (q (q (q (w 0x1cb2441c4cd08f6 0x3434681cd04da 0x7363ba897b0896 0x9b61df843d0919) (w 0xf0a44fc63317ed 0x41c23f839b1dde 0x2764225880110ca 0x189c3cf897b0f42)) (q (w 0x191a432c86310a6 0x13c77d48b98ae6 0x11fc2008ef311af 0x112c432810712ca) (w 0x1e7c4bd87ab0d76 0x214c06680db0c4e 0x31143f848658ac6 0x374247ac8070fde))) (q (q (w 0x23d44038a890cee 0xa4417c82f70ff6 0x3002483c09304de 0x27644d24917820e) (w 0x191a498c7a1124b 0xc54329493b8c6a 0x25265448cc4928b 0x1fbc47a88071006)) (q (w 0xac1be48f5867e 0x13fc30c8d4c929b 0xe7c263886110d6 0x214c1be8ac70092) (w 0x10041cc885f10c6 0x219c11a85bc90c7 0xf6c1f0826d00de 0x1a2c4a688570d4e)))) (q (q (q (w 0xdd477d8069009e 0x2194429845d0c3e 0x1e9c3c987ab0d76 0xe646ca80cd01b6) (w 0x1e7c4bd810708fe 0x117c428844b0c4e 0x112c31387a113b2 0x27fe1ed875c929b)) (q (w 0x11fc06680db10c5 0x25ec08389650896 0xbe452286270f3e 0x219442f860d018e) (w 0x365406b87eb129a 0x112c3d089d908be 0x2bc443548638c4e 0x218427f8d4d0c32))) (q (q (w 0x21861cc8049073e 0x16f431a81e905dd 0x9b4433815f0c9a 0x1a4c383812300d2) (w 0xf6c1f0885710c2 0x9ec22e861f06ea 0x261c3d586bb10a6 0x36c3d387930f42)) (q (w 0x112c23f8399019a 0x189c3cf897b020e 0x31c17c8a45067e 0x2534432885f0c1a) (w 0x218c6ca80d70fd6 0x1e844ec844b08be 0x186c4a042ef8c4e 0xa22383c2b50c3a))))))) (q (q (q (q (q (q (w 0x213242fc2df02e2 0x1e844ec844b1b92 0x22e2177c2ef0c4e 0x19cc767486185ca) (w 0x219616c893a90c7 0x78a45cc1ad0a85 0xad4195832f02d2 0x1e5a49dc0930566)) (q (w 0x32b24a6c55b0ab2 0x186c15c46398c72 0xcc440b8a5a9407 0xb6c4c94a2f8126) (w 0xc3418b86da9327 0x2b6e2ed86449567 0x2e0e0b581690561 0x14fa5cfc5991ead))) (q (q (w 0x2f5630c84ff0b32 0x300630d83310cc9 0x145a63ac10f1925 0x24c4b54c8d89fe) (w 0x78e04981e292d7 0x1eb2561c0931585 0x24c34c47ad8126 0x2d0e0498b428d33)) (q (w 0x2ae25bcc09316f1 0x24c5254ab98126 0x2efe0498bbe9497 0x2f8258bc093162d) (w 0x24c6104be18126 0x291e0498a469843 0x2fc252dc09314b5 0x24c61e4bf18126)))) (q (q (q (w 0x2af60498abc987b 0x5246dc09311b5 0x24c12640158126 0x2e160498b84849b) (w 0x7a00dc0930035 0x24c68c401f8126 0x32b60498d509927 0x58a66dc0931a65)) (q (w 0x24c62341638126 0x2c060498b00988f 0x285268cc0931ba1 0x24c5c34a158126) (w 0x2160498084970f 0x2f1a699c0931e69 0x24c79b4bc78126 0x35460498f2c9a6b))) (q (q (w 0x2b925adc09316b5 0x9a43cb40938126 0x35f614f879695cb 0x212c4218bd5106d) (w 0x2b926e8c1691066 0x33144934ae58c6a 0xbe45224dd5912e 0x392633f8c209be7)) (q (w 0x29da726c0150f31 0x30143b34e898622 0x2f2e5e5864c9d53 0x37544954ec398f6) (w 0x3756417887b1162 0xf0a382c6910e09 0x330406683771002 0x112c6c0846108be))))) (q (q (q (q (w 0x20dc662893c9d8f 0x3ba2662c89b116a 0x5bc69f4ecd84de 0x19dc33a89269dbf) (w 0xbdc2f38b529dc3 0x9bc68c8c0102f2 0x3b0e4c38ec29dc7 0x3c1e45088431dc5)) (q (w 0xefc25083ed0b05 0x3cb612a843d0baa 0x286a4a4c9491889 0x2242798c2f902aa) (w 0x25ec23f83991e5a 0x118458a873d00d2 0x252479888f501ae 0x112c6ea8ee11e0e))) (q (q (w 0x3b1a4a4c10704f6 0x1e843cf89d912f6 0x225c76686211242 0x31145448ee29bab) (w 0x31ec76f87ee9d9b 0x36543d080c701ae 0x19dc7668b070c42 0x140c4a485b11baa)) (q (w 0x3b1c77a494985de 0x1e843cf89d912f6 0xa426eace030c4e 0x380e06380d716ae) (w 0x174c0de858517b5 0x1dd427d88ab087a 0x2f6e22584610e7a 0x2f6c66281a51d2d)))) (q (q (q (w 0x1cf44bd847f0732 0x5e41258e0308c2 0x22ec3398d1903a2 0x222c13788170896) (w 0x29ac0f689f097b7 0x261c3b58c7b0c9a 0x18846ca87a101b6 0x229c4588bdb0ace)) (q (w 0x12cc0838dd51292 0x133c25f827b05de 0xe6423f49498992 0x1cf447d897b1e5a) (w 0x35c58a846100d2 0x254433f8f3111ea 0x5bc48348f58896 0x1e8406380d718f6))) (q (q (w 0x23d42b386211b2a 0x22fc0838dd5114a 0x133c26489491256 0xbbc28184b3097e) (w 0x241e13e864c91eb 0x302a4a4c1691809 0x29ae43789f181ba 0x2efa4f8c9f11111)) (q (w 0x199411e85fb1292 0xcc433b835f06b6 0x21b443d81550c36 0x36544a4c0dd0fda) (w 0x12fc26784c91baa 0xbbc47a8a6b13e2 0x1e8247ac4b30896 0x2f6e2b386211d86)))))) (q (q (q (q (q (w 0xd84662c2f712d5 0x25ac1ad4dd586be 0x375411e82471496 0x261c4838c7a9bab) (w 0x35c17c8802920f 0x380e06389331c32 0x3b0e0c0860d1b65 0x35c48f8e550ff5)) (q (w 0x18d43824e55818e 0x19342da8ccb041e 0x1ebc1ed883f02be 0x330401880d7158e) (w 0x27644c3879308be 0x112c31087a10f4e 0x17d4649483f84f6 0x386414b87e905ee))) (q (q (w 0x35c3fe81810c1a 0x19dc41f8e031e62 0x31c25984cf0992 0x201a41fc2ef1caa) (w 0x24dc06b8e1905f2 0xbbc47a883f018e 0x168460d483f897e 0x380e0348b149997)) (q (w 0x365272ac19d1495 0xf847a8483f907e 0x192432682070c6a 0x3932763c2d3177e) (w 0x21d4732801f0036 0x9547678ee70946 0x55433b84b308ba 0xb4c44f8ec69c9b)))) (q (q (q (w 0xd84123896a9d8f 0x22147638ecd86b6 0x117c4d684011c9a 0x1e7c4ec898712f6) (w 0x189c33b81550f42 0x374438887b101e 0x187c25f87ed1292 0x20fc4f882ef0966)) (q (w 0x15ec28c483f8896 0x20fc6ca487182fa 0x59c73e8832907f 0x15ec28d494982d6) (w 0x354c52549f182fa 0xb4c3e04d538302 0x183470c87c19832 0x5a47544e198302))) (q (q (w 0x740b580130032 0x1f063e082909c9b 0xdd43e04e7d8c1a 0x27644c387c188be) (w 0x60406386270f42 0x112c535860d10a2 0x365447a883f1166 0x25ac50a835e907f)) (q (w 0xd6c1958a1491eb 0xb843264a6b86c2 0x11fa763c86d1d53 0x226276fc697009e) (w 0x176c1404e199c32 0x41c76f8efa9dc7 0x3b7e1e1844b019a 0x117c01884cf111a))))) (q (q (q (q (w 0x1eac35d87a113b2 0x112c310879f12f6 0x11fa77ac4c91b2a 0x4446328c751a06) (w 0x133c26483c30626 0x57c2ed88549a07 0x261c0638e1910ab 0x276422f837706ea)) (q (w 0x21544274e198896 0x1c0c41f8ef51c32 0x365431087a10f56 0xf8442a8ec69c33) (w 0x261c3d587031dea 0x18843d089d908be 0x2156225883f1c32 0x1aec70cc4cf1dbd))) (q (q (w 0x33043cf897b0f56 0x1e844ec845f0062 0x3b1e6ca844b0c42 0x19cc2c285b51265) (w 0xa440bc8d191a6a 0x1934317861b05a6 0x57c4a48937123e 0x3b1c1bb83db07c2)) (q (w 0x12fc25982ef1cfe 0x1e4c4c38d95018e 0x1e844ec845f0f4e 0x2154137844b0c42) (w 0x37443d49498992 0x1aec1bb8e189dbf 0x33043cf897b0f56 0x1e844ec845f0062)))) (q (q (q (w 0x38662258d950c42 0x1b6c3528d0100dd 0xe7c34686871df6 0x3341cc8e9f10fe) (w 0x193443e82e51d02 0x386476383e11d52 0x1eac35d871510aa 0x3334660879f12f6)) (q (w 0x276422f8031130e 0x365422586210f42 0x13241778949107e 0x20fe771864885df) (w 0x21560b58167052d 0x2212288c4fb0a21 0x37443e494981ba 0x10cc1d283be90fb))) (q (q (w 0x19dc0aa8dd48867 0x36560c08e5c9983 0x19dc6ea4e198c1a 0x2d5c52d8d789d03) (w 0x205c30d826f05fa 0x3b1e0bc81c096af 0x3bd60b48a890569 0xcdc52d8b79146d)) (q (w 0xbcc17d88f4946f 0x21ea47ac6771d9a 0x1ac0914ecd897e 0x90412581e29e0f) (w 0x3cd60838dfa9e5b 0xcc430d8b8311e9 0x23d60aa88f49e6f 0x3cf6306818116a5)))))))) (q (q (q (q (q (q (q (w 0xa444d981791275 0x24e52d80929e7f 0x5400f801b0041 0x21bc40788f48043) (w 0xbbc48b4f4190f6 0x5a4539881285df 0x334c1a34a7382d6 0x36ce0c08db2868f)) (q (w 0x12627a1c3e9077d 0x17fc28c44998c66 0x287e1148a1e9e8b 0x78a7a5c0590375) (w 0x9bc73c4f538656 0x39e42ff888e9eab 0x3d6e108819a9eb3 0xbba7aecedd18ea))) (q (q (w 0x223c3c442ef89a2 0x3d9e0d28e929ec7 0x70a177c2ef122d 0x19fc79849179e5a) (w 0x58450a81c49e63 0x68c5424f758302 0x3d4e1978f529eef 0x3de606680db0d2d)) (q (w 0x194a7b1c3731ec5 0x2f3c7864f7b8b1e 0x245a786c61d1d3e 0x3d6473c83b904ea) (w 0x7c41404917834a 0x3dfe33f8b009efb 0x20da2c7c58f0b6d 0x6f27c0c16b1cf2)))) (q (q (q (w 0x3d627c1cf25031e 0x10c42d74a5594aa 0x3e1e0f681769f0b 0x156c4c385550c89) (w 0xbbe17786210f42 0x29ac5f0823d177d 0x2bd41758be294d7 0x231e13788c697c7)) (q (w 0x59c4078acb108d 0x2f7e5ef85429f13 0x20127c5cbcf0a7d 0x2fc1684f8d81ae) (w 0x179c0bc88e303c6 0x2de4522829112be 0x2574158819d0346 0x9bc4a9861b146e))) (q (q (w 0xac419b88fa946f 0xa542448b79033a 0x9bc51b86170c12 0x2f242a14f8f85de) (w 0x3e4e24488749f23 0x3e5e1778f95910e 0x3e527ccc60517fd 0x3e561778f891f1e)) (q (w 0xac419b83f31255 0x182414a8b79033a 0x3e6e1378a370c2e 0x16aa7cec375077d) (w 0x180c335845b079e 0x11e27e80469f3f 0x3e6c7664fa18a36 0x3e6e1778f891f2a))))) (q (q (q (q (w 0xac40dd81f914b5 0xbbc7c64fa38c36 0x180c06187549f4b 0x694165850117fe) (w 0x231c1818c61189e 0xa5430b8e7f150e 0x5fc13786091722 0xcfc0638fa51596)) (q (w 0x3e9e25f89289f4b 0x3e7a7d4c0d7100d 0x30bc0d285011746 0x346469a88c70cda) (w 0x3ea44698c3d14b6 0x3e9c30b86091722 0x11741378e7f1f4a 0x12cc19f80c705de))) (q (q (w 0x3b367cb8ecc9747 0x3e242688f9b1746 0x31025d1c2ef018e 0x3e7e2258f97820e) (w 0x3ec7d2c44b1881 0x3eae06b87fa9f4f 0x24aa5aec76116b9 0x3ec19b8f8f1b3a)) (q (w 0x2de40ce8c310562 0x28dc30b8609052a 0x3e3e13782ef0896 0x140430180c306e1) (w 0x313c15881a51f5b 0x3ea44698c3d14b6 0x18245658b9102fe 0x39fc7c78f8d0c2e)))) (q (q (q (w 0xcfc06382ef04de 0x3e560638f949f5f 0x13a43ac897b0e71 0x3ebc7ca887b0e73) (w 0x31c7c48ba31f3e 0x3e7c7d787ed05de 0xbbc0638f891746 0x78c09681149747)) (q (w 0xc24158819d0346 0x259456f87c912c2 0x179c0bc893b01f6 0xbe452282911366) (w 0x22f47c6812d84de 0x19527cac4d1018e 0x25941848adf0f92 0x67431880fb0562))) (q (q (w 0x193c17c8b791852 0x30a27d7c26f052a 0x3ec61378b911276 0x25943a589871a21) (w 0x182414a8fb101f6 0x9bc2688f950c2e 0x344632780c71f12 0x3e560aa867d14d5)) (q (w 0x854382c1f30e09 0x27ac32486450576 0x1f247d9c63112c2 0x3e5443d8b5d0f76) (w 0x1fb4437813309a2 0x31c7c48d11110e 0x31c51b8f8c90df 0xbe45ab88be9a23)))))) (q (q (q (q (q (w 0x35c3f84b578266 0x3ed641c8a4a9f2b 0x182414a8b571f2a 0x31c1378d110c2e) (w 0x1ce625f87389a23 0x34443f688891e82 0x31c7c48ba310de 0xb9c5b5486f85de)) (q (w 0x3b1c52d48898c62 0x68c15a82b100b2 0x28dc07280eb11c6 0x254c30d884704de) (w 0x7325d1c2ef1f3e 0x49c1f18025073e 0x4dc09c847f0c9a 0x1324360897b0f76))) (q (q (w 0x271c3a3873d14be 0x7362258461162a 0x238414e893f09f6 0x3ec1778e7f126a) (w 0x5e47018fa287c7 0xf8c0d28e9314b6 0x211c137844b01f6 0x732688c2d305de)) (q (w 0x3d5449f84fb020e 0x238414e82d31a22 0x34461778e7f126a 0x30f452d8ebf07c5) (w 0x3444148817905ce 0x201430d884704de 0x2ed407a43e385de 0x3afe22e8d118172)))) (q (q (q (w 0x73452f85d713d9 0x238422582d308c2 0x732763c10705de 0x3cf449a84fb05ce) (w 0x3d5449f81071d8e 0x2e8c40283e31d7e 0xbbc4708f9f12a6 0x4520e6c86f053a)) (q (w 0x674158821b1e96 0xf8e30b826f16f2 0xcec636837316a9 0x68c7d880e501d6) (w 0x318461882b502d2 0xcfc137864f1f4e 0x2d560e686090c2e 0xbbc7c48f9b1f1d))) (q (q (w 0x39414683e29747 0x70c2e5868287c7 0xdd424483bf1e2a 0x172e27d8a5311f6) (w 0x1a0c529c48911f5 0x3c540e184dd0b86 0x296c49b85cb1282 0x313c0d18bc900b2)) (q (w 0x3cf40b78179022a 0xa7422583e314fa 0x394304861704de 0x5e461e45cb9512) (w 0x68c5bc875514fa 0x172c61882b502d2 0x2d545d180e501d6 0x185c19f826f10de))))) (q (q (q (q (w 0xcfc5434a89839a 0x734544860904de 0x6945098fac96ab 0x313c1588a13833a) (w 0x2b2c14a817f16aa 0x182430b826f1cfe 0x2a2422e8d11039a 0x77c19d8b8296ab)) (q (w 0x185c19f8b5503b2 0x1fd219dc64f039a 0x222478b87fb0912 0xcec63083090896) (w 0xcee54481cd10de 0x284c30b8609118d 0x182414a8e7f0c2e 0x231e565817f04de))) (q (q (w 0x1641628a470385 0xa544638c4f0346 0x9bc1778f891596 0x117407a48c78c12) (w 0x231e75f88c69427 0x2d560e68a89067e 0x2ec208cc0b90231 0xeec2454ba3867e)) (q (w 0x30f67cc851b038a 0x180c317844b16d5 0x2f45d18c3d0a02 0x182430b826f08ba) (w 0x1cf43178cf896d7 0x147c301820d1da2 0xf341b6878908c2 0x31b41b983d3078e)))) (q (q (q (w 0xad40d181690896 0x7e41018b6b177a 0xb4c14682c503c6 0xad40b48a871eaa) (w 0x182463086171862 0x1d52146c26f067e 0x140404981e31896 0x1e7453e8f3d02f2)) (q (w 0x5a40d18a87051a 0x3d546308c31056a 0x1824544833b16aa 0x21bc19f81cd0c2e) (w 0x134409641cd84de 0xac2096c847146e 0x77613785e503ba 0x136c6f283291ed5))) (q (q (w 0x3d4c749893f1482 0x774149816f02f2 0x1f2431c8a85129e 0x1d3c56f896f0ef6) (w 0x254c26889650e96 0x1240d18059180a 0x3ec09680e511c6 0x257c423826f053a)) (q (w 0xbbc17c8f3d126a 0x7761378f3e825b 0x397c146c1791ea5 0x238c0d182b5055e) (w 0x257c09681dd01ca 0xbbc42388bd05f2 0x13447d7412d84de 0x9bc7c4829516ae))))))) (q (q (q (q (q (q (w 0x259219dc6090c2e 0xc2426dc4d11bba 0x1d3e07d873b189e 0x1dee7a98c4f0229) (w 0x172a3a7c1790e9e 0x29f40bc874f0ef6 0xf8e07580e507c6 0x1cea2e5c7e9102d)) (q (w 0x2de40d18a7d051a 0xf8c6308c31056a 0xcec07280eb0b96 0x4cc09686170c12) (w 0x734137886f05de 0x18c46028952825b 0xb4c5258649033a 0x772146c84704de))) (q (q (w 0x78c47182d1017e 0x3d4c158819d0346 0x26cc2f3817902fe 0x1eec1468a450522) (w 0x211c137846114be 0x4645da88e283bb 0x22f40ee845d0172 0x296208cc44b05de)) (q (w 0xa3617b8a4b1ea6 0xc2439e89a70cd1 0x112c2f2895d08c2 0x238a19dcc4512a6) (w 0x78c0d182d10176 0x3d4c2f78a59055e 0x300c5a981791276 0x77408c828d0676)))) (q (q (q (w 0xbbc2258847117a 0x122445540bb84de 0x77646380ba8233 0x2e445258f531af1) (w 0x182430b826f1c7e 0xcee1378fb4851b 0x2e419d879d1425 0x2ec30b81dd051a)) (q (w 0x4c07a885483bb 0x182422e81dd003a 0x39b445841dd8176 0x27643ad88ab0912) (w 0xa3605d844b08c2 0xcec49d817914f9 0x77415a8169051a 0x73409680bb0c2e))) (q (q (w 0x21ea05dc86f04de 0x3b344e3412d9f26 0x77602e81c2839b 0x10540f1824b122e) (w 0x263c4478225179e 0xad413a85ff055e 0x41c0e6428d8c2e 0x1a4a05dc0bb10de)) (q (w 0x13e459e41cd8046 0x1d6c73643e38bae 0x22222e5c46113b2 0x1eec7d945ef8896) (w 0x118439e8a5f134e 0x1dee1d783be8e9f 0x36723f4c9b517d1 0x70a437c44b097a))))) (q (q (q (q (w 0x231e11482350a8a 0x206a48bc59d0a7d 0x39468f49b58946 0x284e4af82910382) (w 0xbbc51bc5371145 0xbbc47c4a418176 0x16841208b429513 0x335c4da4b558ce6)) (q (w 0x218e33988631dce 0x118c5abcba11321 0x1dac6814b6b8896 0x36c4be897b1d4e) (w 0x255468b870b0e1a 0x1dae189810d0896 0x65404b86af0e21 0x28a411485851a02))) (q (q (w 0x15942b88ddf0b9a 0x9b2357c43d0626 0x2dac68f806706ea 0x284c06380e50366) (w 0x257c451845d0522 0x65c036868c84db 0x319463a8efb0db6 0x1c5438186bb1a02)) (q (w 0x9b40b7850f0ee6 0x223449f84fb0d5e 0x9b617788a30626 0x166470d8b111615) (w 0x218c0a987e304da 0x117425984cf0992 0x211c66088bd0a06 0x9b621e867305de)))) (q (q (q (w 0xd2477d8d7318c9 0x1d4c38586b30e06 0xc4c08689651d4e 0x9b40e88b548d5f) (w 0x22f428188a30d5e 0x9b617788471982 0x1dca357c0c7193d 0x64428788c718be)) (q (w 0xc4c6b18c650bbe 0x1c4463d86fc8e23 0xa42388c56705de 0x253c388816f0d5e) (w 0xb4c16c82e504da 0x22f454483130ed6 0x211c451888d1982 0xbbc52089530176))) (q (q (w 0x1abe0888da884db 0x24a2388cdcd1359 0x228c225826d1c16 0x1182136c2ef0176) (w 0x112c7c6886396ae 0x9b405d88a305de 0x38044b2426d85de 0x14dc4a948c7897a)) (q (w 0x290649286fc9427 0x261c5bf83751cf9 0x255468b870d018e 0x228c0c082d30626) (w 0xa440638b129513 0x24d40c0844b1512 0xbbc451811105de 0x2d560888eb89513)))))) (q (q (q (q (q (w 0x2a2613680bb1511 0xbbc4238cc11425 0x2c540348f749427 0x112c5098f8d16af) (w 0x284e1778935108e 0x228c5098eb91251 0x2a2445e826d0176 0x2ec451811105de)) (q (w 0x5441ab426d85de 0x2a265ba89b09427 0x2dae29b80bb1121 0x38225bac23f0385) (w 0x269c7a44ba181f6 0x2f1428c4ba38f62 0x300e3468f32977b 0x23ea618c2d30ed5))) (q (q (w 0x9b45b5860917fe 0x21be086886e96d7 0x2dae22e8b6b0915 0x3bca2c7ccbf0b1d) (w 0x79c2db4c3d80aa 0x14640218bc49897 0x17d414b80438a3a 0x12245b54bc58be2)) (q (w 0x30c414a4c5f84da 0x81c0f14c31818e 0x26c45ae87ba98db 0x33e631888991142) (w 0x269c3c5831912c1 0x1d64085810105b2 0x13a46ce8abf0eb6 0x1e2e25e86310896)))) (q (q (q (w 0x31c5b282f91365 0x85416087969a03 0x1cf408085731d4a 0x11844e38b6d1a5e) (w 0x226c27d8d010e9e 0x222c33d8af715f2 0x18c425e8cf90f16 0x22342258899112e)) (q (w 0x5e40f1474f8c12 0x1e5e14a829104e2 0x14dc3a74cf996f2 0x1d3e62f826d0176) (w 0x29dc3ca80490d25 0xb4c16c82e512be 0x33461882730ed6 0x31c67c820701b6))) (q (q (w 0x20a44588fab105e 0x2bf23b5c6091256 0x225c48f876b021a 0x21c2ae476b911a) (w 0x1d6c4ab880109d2 0x68465a889b0e96 0x8fc0e281c302de 0x2d9406680db19f2)) (q (w 0x204c446844b018e 0x3ccc1728d608abb 0x13a4043864d06f2 0x1d6c3dd8a4f0a1e) (w 0x276452f85d70ede 0x15742308b6d0e86 0x222c35587d100f6 0x19b433888a1160e))))) (q (q (q (q (w 0x112c44c8f15114a 0x1d3c3b58609111a 0x2ec1368b6b18be 0x293e5db81228abb) (w 0x1d3c3b58b550ab9 0x157613680bb18be 0x12ec210839b0d1d 0x22d433889408e9f)) (q (w 0x2d5625f89c68ed7 0x3982463c10d118d 0x1a62618c5190702 0x36cc60c86998776) (w 0x317e57b86090302 0x182427f86991b29 0x162c0ca85309a03 0x34462b68f509a07))) (q (q (w 0x182414b85f518bd 0x218c44b4c5f8302 0x14c2697c0c70896 0xb4c0c8864d0b66) (w 0x1f4403d8b870382 0x3404276889b0856 0x22843ba875b0f76 0x137c39e89d914be)) (q (w 0x229478a83e308c2 0x223422588130f16 0x122462f8d2f018e 0x112c43186090302) (w 0x2d5a3c5cc5f018e 0x225c41788b1021a 0x13a25c3c0c70896 0x22944ec84bd0eb6)))) (q (q (q (w 0x112c445882908c2 0x122462f8b87018e 0x212c5ab88be9a5f 0x305c34c851c96af) (w 0x340c688864d05a6 0x12d43ba8ae50f76 0x271c39e8a5f0976 0x34041f188b508c2)) (q (w 0x137c4148af71176 0x4344378b570c26 0x31c3c58b871a5e 0x2234225848918be) (w 0x9b45b586090176 0xdb2136c55d0302 0xf8e42a8db311b2 0x7dc5ef800f031d))) (q (q (w 0x17a42f281c10386 0x128c255801e8abb 0x21be13688748f17 0x21bc1778489110d) (w 0x3ae443d486f84da 0x9b4436810d10de 0x84c32940bb8176 0x48401584628427)) (q (w 0x21b62cf881a84db 0x3c02437c22d0691 0xe4455c48d9809a 0x2dae0aa8a6a96af) (w 0x2bda5c3c1a311c5 0x26d262fc181178a 0xe0428d49b58956 0x135c40d4d018af2))))))))) (q (q (q (q (q (q (q (q (w 0x182462f4d2f89aa 0x35863098dbe98bf 0x35ce1f980c7138d 0x2efc17d85a11685) (w 0x105479681dc9af3 0x39e47ac8275131e 0x122447b41dd834a 0x36a62c284dc9b2b)) (q (w 0x24da6d9c1a50519 0x16943794dbf9f3e 0x60c1c4851a9b9b 0x397e4cf82829bbb) (w 0x60c1c480471bb9 0x37760d28bde808f 0x320a73ecf9f11f5 0x17c428e4eb98066))) (q (q (w 0x100461e4ebf8bca 0x112c23f8965054e 0x2bec56e8964987b 0x196c4c74add897a) (w 0x3b1e0d28e79055e 0x30ca6d3cda70f75 0x5bc6f24ba99752 0x3b9e5e4836e9d9b)) (q (w 0xa9a78bc2190365 0x13444e34f2d8322 0x3d0608380dd1e7f 0x3212231c50508c5) (w 0x1e042bb450585a6 0x35d42d98b6c8f03 0x1d6c272844b0c62 0x118439e89d9134e)))) (q (q (q (w 0x13b2642c4bd0896 0x112c2e54f4b8856 0x28541a88eba8b97 0x3d663468ab29ea3) (w 0x2bf27b5c4390ba9 0x3e3e0838f8981ba 0x185c6ee4f938176 0x3e567cb88aa9bbb)) (q (w 0x39627cdc4891121 0x304c2ae4fa38c0a 0x17a430b81a51bba 0x22c22aecfa315f2) (w 0x396c45245cb8b96 0x6746e14c139136 0x179c6028c011846 0x5a40de4dc38bda))) (q (q (w 0x10d42d74fa782ce 0x223c1dc81c29f5b 0x3ba46e14faf834a 0x23ba6e1ce590bda) (w 0x3e6c44b4ee98912 0xe7c1cd8f209f67 0x3ede0cb8f089f6b 0xaba6d4c3991b51)) (q (w 0x6947a68f0d044a 0x22a645489649f73 0x1a9a7ddc4d112a5 0x8d46d24fbd8d8e) (w 0x3a261858e889b4b 0x63a7dfc07b0389 0x1acc08f4fc1976a 0x2be430b889a9f87))))) (q (q (q (q (w 0x29fc6a64fc58c5a 0x3f1e05c82b494ff 0x3f261cc81911765 0x22a27e5c1071e7d) (w 0x36f2454c4d1064e 0x166c26e4fcd8b0a 0x3f460fe818a9f9f 0x22a27e9c59b0ba5)) (q (w 0x3f5613188a98222 0x3f5e1c481890a39 0x70a7ecc2751d25 0x247a531ca63142a) (w 0x14fa7edc9270a9e 0x60c72e4fdd8b4e 0x2ff44b24fdf8712 0x3f863ad84e497fb))) (q (q (w 0x2e6a7f1c21d0b55 0x3e2c2a14b9b818e 0x3c9402c807c9fcb 0x5400d87329fcf) (w 0x4345fe4fe9803e 0x3fae12a8fa697fb 0x3e1e5b08f8712f1 0x3e0a727ce4f1101)) (q (w 0x2e241444f83833a 0x24cc2a6892c9fdb 0x3f3e1d28fce9fdf 0x142664185090511) (w 0x18640f18b5b1fb9 0x320e2188fd296b7 0x3852785c61d1e15 0x8642e74e158b36)))) (q (q (q (w 0x6446d44fd38446 0x3fc635d8ab09fbb 0x16142c38dc71135 0x29fe0078a7e9fe7) (w 0x1aca7fac1fd0a3d 0x169c1474ff79d4e 0x14ee2c4853a9ff3 0x10ca7fdc26f171d)) (q (w 0x55479b443380f6 0x3f5e3068fd69e6f 0x31f2685c61d1a15 0x11447774c7d86d2) (w 0xdf61b2837c9ddf 0x34d20d8c5490361 0xd9c7794d358c36 0x3bd60b58ef49de7))) (q (q (w 0x20427bfc1551efd 0x215467c48118cea 0x11e03c804699f3 0x2cca6e1c6711b85) (w 0x34dc3cb4ffd898a 0x3b663078ed88f2f 0x125a563c365158d 0x17945e2449786ce)) (q (w 0xf8e30683e2978b 0x3ed2688c5551a21 0x155c29d436786ce 0x24623880908a77) (w 0x158a78cc4511e31 0x1c7ae4fb581aa 0x35e633a8d789ebb 0x3b6a58ecce71639)))))) (q (q (q (q (q (w 0x381461e4edb98fa 0x381606b8fca987b 0x2f6a704c1071c11 0x15247c94bdb8a9e) (w 0x10c42d185d29fff 0x40061dd851a8b47 0x14ca801c3a7077d 0x2a2c359477d8efa)) (q (w 0x40167ef8a549517 0x43438885df174d 0x13fc2d28d888e23 0x2aae0838aaa9b13) (w 0xd24803cea70e15 0x25ec35b8a4ea013 0x402e385870f12fa 0x4036119822d0dbd))) (q (q (w 0x403e2f885ff0565 0x404649b854b1281 0x195a505ca0b1241 0x17fc2c282b90612) (w 0xe6407d854309ba 0x25ec4d38acd08fa 0x3bca809c4bd0c3a 0x26b409184bb176e)) (q (w 0x33406d8bfd021a 0x1eac35d87030896 0x4056312879f12f6 0x40541ed854b06f9) (w 0x26b409184ed009e 0x1aec17780cd021a 0x1d843cf897b0f56 0x118422f80310f52)))) (q (q (q (w 0x112c31287a113b2 0x406622589daa02f 0x152c3fe501b897a 0x20cc2a58836a03b) (w 0x23bc2a588f0a03f 0x212c2cc8c1ca043 0x354260ec16902da 0x76c2ce8e9100ba)) (q (w 0x7c00a83729aa3 0x31ac7f74e918036 0x1ff42a7880298d7 0x17fc13a8b5a9fdf) (w 0x2d6e0d28a5b1d26 0x408e421854f1065 0x3c3272bc2631cad 0x153443f4f0d844a))) (q (q (w 0x405c493487f910a 0x153480a8920910b 0x47a442c2ef110a 0x33f414249999332) (w 0x99e133810119fb 0x405622981011331 0x1fca4b8c971023d 0x1fce42f828902e6)) (q (w 0x217e4ad8ff10ec9 0x49215bc2b7023d 0x1a5c6434ceb99d6 0x5ac0b482b49fe3) (w 0x409e2018ef2a04b 0x1a4240fc403103d 0x10047795029842a 0x7c40f385bca057))))) (q (q (q (q (w 0x3b1c7c0828c8b7b 0x223a146c1a50a46 0x63a6eecddd00ca 0x3e060de8f250402) (w 0x1ca2816c21b03c5 0x13744bd89a70b0a 0x1a3c27583990eb2 0x263c5d6502f897a)) (q (w 0x1944184858509ba 0x12f480985d912da 0x2eb64d3897b0c3a 0x404e1b9836f111d) (w 0x78a786cf0d1e99 0xb8c53b503183fa 0x9d415c42d785ae 0x99414142e394b6))) (q (q (w 0x151c2ff8e92a067 0x25b41cc85850612 0x269c23e84810e52 0x11ea2a3c61d12f6) (w 0x195c4b6858517d6 0x16147af8f7088f7 0x4344d38ef10c4a 0x96e086897d04b6)) (q (w 0x73a4b6c4531e01 0x3c043688453129a 0x2edc0f682bb0336 0x3a3c6fb82110052) (w 0x1a844bd89a3054e 0x1eac3cf87030d76 0x22341318a190c4a 0x1ca20cdc10d053a)))) (q (q (q (w 0x2fae3e38ec91fba 0x3b2423e832512d9 0xa74446897b1d4e 0x79c1a5496d821a) (w 0x2faa778c2df0512 0x12f4086897b134e 0x1c0c3e5865497d7 0x3f7602a84809ebf)) (q (w 0x3d7281ac113054e 0x3d7636d86930da6 0xf5c00d801f06d9 0x2eb281bc38f0716) (w 0x1941575039834a 0x3b247ee896ca077 0x39624b6c97b021a 0x4bc00f428d851a))) (q (q (w 0x2df61cc8b7c9fbb 0x48a81ec2111e01 0x45415c4d3b9a76 0x4106228847ca07f) (w 0x114c3ef5043898e 0x1f3e11a87ce8fbf 0x1652465cbb11195 0x15945e045958dbe)) (q (w 0x47c5c48df69783 0x43406a86a2a08b 0x25ec72f46a384c6 0x47c35a86b31492) (w 0x411e08380d51cbf 0x41262f986010561 0x6740ac807b0385 0x41360bc8292a097))))))) (q (q (q (q (q (q (w 0xcf22a9c97d0aa5 0x180a19ec1d103aa 0x1784566504f88aa 0x3bfe30b8efea0a3) (w 0x3f0a7f6cfed0249 0x17743be4fc39d92 0x150a3becba7054e 0x17843be4f2d9e5a)) (q (w 0x134482347118e22 0x147c3c684748efb 0x414e26a8e1a8f1b 0x41124ccc4d11331) (w 0x1c0c2215055821a 0x397e0838e5e8887 0x4343885057818e 0x416605c80f28e23))) (q (q (w 0x2ac282dc3d706e1 0x3dba7fbc3131fee 0x13744be897b0732 0x1d2409181910d66) (w 0x12cc240505d821a 0x26740db8a80a0bf 0xc9c4cec111036f 0x41863ac8e6c9503)) (q (w 0xe1c79c45538aa6 0x418e0d68e92870f 0x3a22832cd37101d 0x419e1a583450466) (w 0x28ee13080fb1475 0x41a62c4839b1375 0x41ae3cd82530375 0x195a836c5871dd5)))) (q (q (q (w 0xc4443746578652 0x21be376906705ae 0x419a837c04d0d19 0x11e4796506785ae) (w 0x21c43744798732 0x364065869690df 0x41c639186d49e5b 0x144a839c385077d)) (q (w 0x2a12289c0290056 0xf9428b4fd39fa6 0x22ca1f2c44507d2 0x200a222c8b50a96) (w 0x3f6283ac7ff0a9a 0x1e327ecca630656 0x329416b478d9fea 0x3fd62688a8085af))) (q (q (w 0x120280ac0cb2029 0x3b5a83bc10b073e 0x32948334ed788a6 0x329c46e4ca5823e) (w 0x2a341508534994f 0xc5412d42a18eea 0x69430e8e7684b7 0x8ec34886e48a6b)) (q (w 0xf2c7008d9e8dcb 0x78a1e5c4bd021a 0x18f4685853d161a 0x311c7ab85f70c76) (w 0x2c3619886750b32 0x362a6cfcbbf06b1 0x3c5273bc7a1130e 0x290e0d28ec71486))))) (q (q (q (q (w 0x30b2763cd8b116d 0x277c3db4f5781e2 0x2206763888093bf 0x47a763c67f1c89) (w 0x6d41ac50678296 0x41ee06e811ea0f3 0x367e0ce82551b3d 0x193283ec5651b15)) (q (w 0x2f24379507f930e 0x420629f85430b36 0x2ea619281951751 0x14fc29e8067035d) (w 0x420e1788cda835f 0x293606f8a4d15e9 0x42162f285f11571 0x1a5a843ca5119c5))) (q (q (w 0x42261e180fd0206 0x1e3a845c0670571 0x1354600478f8bca 0x26660838998a11b) (w 0x423e792807d0385 0x1ad45248a110511 0xca47bd4a11823e 0x4940158466a123)) (q (w 0x27643b286bb01b6 0xbac35150938eb6 0x399e1758e668d47 0x42560918027023d) (w 0x1c460cb839f0e21 0x425e17282d91ded 0x1adc64a90950d2d 0x4266385870f12fa)))) (q (q (q (w 0x1d6409180a109d5 0x426e0868ea70d66 0xaa484a906f0245 0x1d9438186bb192a) (w 0x426c25d83c31a62 0xb6411586db0dbe 0x379c1a2834905ca 0x134790506f821a)) (q (w 0x12ec84a81231a62 0x1adc3b08c950552 0x1c3c389897d1d4e 0x4346f3906f0e16) (w 0x37a466686da9e43 0x110412880aca0df 0x4940258cd884a3 0x314a66ccd81023e))) (q (q (w 0x306451a4c538c2a 0xac63e4d818312 0x49423384610096 0x13c2994c7d823e) (w 0x14ce6768123009a 0x33b6115822d0e6d 0x28243128df11991 0x9a40268f089be3)) (q (w 0xa9415490950246 0x1c0c64a86bb1be2 0x32aa84dc6250f56 0x294467a49c5938a) (w 0x22ba528cd830f6e 0x19ec6104cf585de 0x1eb41128f0a9b07 0x336a84ec1d10352)))))) (q (q (q (q (q (w 0x427e6e2835f04ea 0x23fc850c48911d1 0x5545df835aa147 0x429e05c8114a14b) (w 0x2aea2aecc630ab9 0x41f428d50a98076 0xa24141816f0bb6 0x193c521507d85c2)) (q (w 0x2082521c61d1b66 0x292c3cb482185c2 0x42b62c185d0a157 0xa5c1628a470d06) (w 0x25ec2408879052a 0x2ec41f984e90eb2 0x296c5c88874948f 0x291e6e38e93148e))) (q (q (w 0xe64523860715f1 0x74206848501f6 0xf1420a83b50182 0x2e424380650de6) (w 0x150a1dac33f0c0e 0xf5a523c16902da 0xbe407a43d78946 0x4c00e872ea15f)) (q (w 0x12ac1eb50b18032 0x18c44e1865287af 0x5a400c8bde9387 0x59c4cb4bdf82da) (w 0x2a94411499782da 0x203a859c16d02ce 0x34043ab50b590aa 0x742a6901f1046)))) (q (q (q (w 0x148c0b380190026 0x3442278460a16f 0x148c859901ea173 0x5b40b38aa4a177) (w 0x42fe4e88eaca17b 0x2c8e0b681671645 0x1602734c7611cd1 0x59c0e985191646)) (q (w 0x1bac11b4b2382da 0x203c69e8298846f 0x328e4d38ca28dd7 0x35962988d650a5d) (w 0x18a4860d07f0f41 0x7400988e30a9e 0x203c6ab85670032 0x1e826abc0c702ce))) (q (q (w 0x159c6ab8629120e 0x7400988e30a9e 0x20046404d578032 0x25ec692844912ae) (w 0x1e7c1ec83f1130e 0x18942b285810f42 0xe1441587890a3e 0x32c39a8e330c16)) (q (w 0x740e980dd01b2 0x5b40b380190026 0x2006063883d103a 0x2004407860d1645) (w 0x208c2d88d571066 0x6400e801311c6 0x27644c38b6e9003 0x146a41ec6250f42))))) (q (q (q (q (w 0x1e844ec846706ea 0x209c41e856502ce 0x238c40088332166 0x189400c801d0026) (w 0x6400e801311c6 0x3c4c08087629067 0x49402585131b4a 0x1aec4b78793023e)) (q (w 0x18a43d587a10f4e 0x20cc2a78567103a 0x7400988e31002 0x59c835481d8032) (w 0x6400e801302d2 0x1a440e88172162 0x18a43d487611e96 0x4c47188330a9e))) (q (q (w 0x1aec0928019003a 0x20cc2a786290f56 0x7400988e31002 0xbe471f48018032) (w 0x18245cb8292903b 0x2c8a419c16702d6 0x175c63b4b6f8c0a 0x4c00e876298ef)) (q (w 0x159c3984c818032 0x4c00e85b116de 0x26425b7c8010032 0xa5c41980c71656) (w 0x59c0b586091902 0x112c0868b149067 0x1a4413882b01ba 0x59c40581c1090e)))) (q (q (q (w 0x2dbc419879902d2 0x208c00c8013003a 0x185c77a48339002 0x7441987671657) (w 0x200640080190026 0x20ba419cba51359 0x4c39988010912 0xc0a5b7c01d0032)) (q (w 0x74c832829701de 0x203c0ef816702d6 0x18c43f485b683a7 0x77e2b385490b0e) (w 0xb4c17082e70dd5 0x1bae0b3801902d6 0x158a3f4cb232045 0x59c0b58297018e))) (q (q (w 0x16c430787e91056 0x640098b6f11c6 0x18343f44b23803a 0x2c8c39a4ba5a046) (w 0x2dbc4718ba505de 0x16c400c801d0026 0x6400e80130ec6 0x2e962b28af09647)) (q (w 0xd2a5fccbf91815 0x25543b34c0b846a 0x4c00e801905c2 0x5ac6c8903e9903) (w 0x1c541708c810c36 0x1e6439d86250f56 0x4c5b788e31646 0x320600c801d02d2)))))))) (q (q (q (q (q (q (q (w 0x1cec64088311095 0x740098b6f11c6 0x3e2c5234c818032 0x15343f488370bca) (w 0x7640b681690b62 0x740098b6f11c6 0x120c41147e98032 0x1fa417787351aaf)) (q (w 0x2dbc4718801105e 0x1fa600c801d0026 0x20ba6d2c4830e65 0x66a400c8011aae) (w 0xbbc2a68e4d01ba 0x32043f48801104e 0x2c8c3cc8b6f11c6 0x1d8c00e80130032))) (q (q (w 0x1fa600c801d0026 0x321a400ce430f55 0x98c71e4b239a92 0x15342a1878896df) (w 0x32063f4836f06e6 0x355e06680db0d25 0x150c29e82230b59 0x9bc5258e3e9c7b)) (q (w 0xac483c8b529c7f 0x1e82721c26f0676 0x2ba6310863115d2 0x832726c4890e65) (w 0x3e2e2d8854f1572 0x153c7c5860d0419 0x40fe3028ab8a047 0x11845b68c770e85)))) (q (q (q (w 0xdcc3058ab898ef 0xefc0348ceaa0cb 0x107c42f4447888e 0x16c4223807b077e) (w 0x3c7c397836f06da 0xf1c1e68d0d0a9e 0xf347f487e907a6 0x238c3f483d3078e)) (q (w 0x1e844c38a90888f 0x111a835c54f0c4e 0x1e8465a906b04fa 0x120c471854f0c4e) (w 0xf341e98fe9090e 0x419439887e9078e 0x1fa41e3836d0b62 0x1d9c1318c50888f))) (q (q (w 0x15346408f630322 0x40fc84288e31f26 0x1cac1b985b1041a 0x1cd4397836f06da) (w 0xf1c1e984471a1a 0x3e2a106c7e9079a 0xdcc4718f930c22 0x1cd4686836d0e56)) (q (w 0x1fa41e683c707a6 0x370c74387668c23 0x18c43a387550d76 0x2c145b684611952) (w 0x140c2b3861101ba 0x1cbc13d85b1041a 0x111c39a8d0d0896 0x1fa41e683c707a6))))) (q (q (q (q (w 0x35c67c8020841b 0x4340d08b13018e 0x3d8c30a87670a86 0x40fc39885490f12) (w 0x121c39a844b0176 0x1cac1b985b10c12 0x3fa4686836f06da 0x1fa41e383cd07a6)) (q (w 0x1b12010c20d0f32 0x5d415285b52052 0xefc019810d083e 0x175c5a98cd50ece) (w 0x5bc16982bf03da 0x31ec32689b115b6 0x16c455c87310ace 0x1eac381860f06de))) (q (q (w 0x1e9c3c987a1130e 0x3c7c7a5879b00f6 0x1cac05d87350906 0x408c31087a90ec2) (w 0xdcc1b6820d0f32 0x3fa401088e31a1a 0x1fa41e383cd07a6 0x7f45e840218e5e)) (q (w 0x2fda106cf2b0a3e 0x176423f43d38bb6 0x147e31d904e888f 0xb140e883330605) (w 0x18460d181ba8b6b 0x30123ccc82d1571 0x20b61378c4500c6 0xd1a5e8c0cb0d15)))) (q (q (q (w 0x1eac38a84fb0ac2 0x32821a3c79f0eea 0xa744468c751346 0x299c0f38dd898a3) (w 0xd1c50388df0586 0x25bc27d80030016 0x37621a3c6270f42 0x357215fc2bf0006)) (q (w 0x143a2b0c4fb0ac2 0xce42b082bf0c86 0x1bbc4a68495068e 0x13ec75e80cb0166) (w 0x1e844b787ab0e2a 0x2ce313879f0eea 0xc0ba8fbd00dd 0x1de410b4003800e))) (q (q (w 0x350400a8020800f 0x112c4198978842f 0xd1e06e8e5e857f 0xa1e5a08ed1050d) (w 0x12565248987107d 0x112c3bcc2eb1499 0x20fe24388fa9067 0x20ee14a883b0f2d)) (q (w 0x254c41fc83f1219 0x7dc1008410949b 0x19ec59c441183a2 0x2d0624a875a94cf) (w 0x4345628b890245 0x320630b8a669713 0x2efa6a0c5790a2d 0x111c32242438486)))))) (q (q (q (q (q (w 0x1bc4350897b0f7a 0x376654581229abb 0x1ee414085db17d1 0x37943b9876f0d42) (w 0x32c78047738ace 0x3af61748d6e8f73 0x3d8e25684a50029 0x3e2e0f981eb140d)) (q (w 0x23ec2418eb71255 0x13fc4394fbd923a 0x2e405f813e9fd3 0x3541758288827f) (w 0x189424a87a0a047 0x24347de8a4ca053 0x3ef61f984e8949b 0xefa661c3e11985))) (q (q (w 0x125a039c3a900e6 0x15bc326503f8802 0x98c410504f85da 0x42c783823aa0cb) (w 0x29dc0e786930dce 0x3c1e1a583450416 0x3ef2835c2e10929 0xb240a450798ec2)) (q (w 0x181472e41418282 0x1a844c3907c8593 0x314a83ec7ab0f42 0x361e27f8f1d1b0e) (w 0x2782842c67319c1 0x15f47b550b19a0e 0xf141e784b08afb 0x349e25e8d269ed7)))) (q (q (q (w 0x273a861c54f0c51 0x2fcc24050c59b5e 0x2fce086897b1ec2 0x13621a0c3150681) (w 0x191a0efc1df183e 0xd7c16983091746 0x159c0ef822906c2 0x176c6a241df8c62)) (q (w 0x2ee433144d99632 0x2ee675390609747 0x2e72830c22503c5 0x1c6c3708d2d0c6e) (w 0x3c07946378e42 0x174c101906081e7 0x16ba38dc2c50baa 0x42a2696c5cd048a))) (q (q (w 0x60c28c851d07da 0x42a625e89c6a0c3 0x431e2b3854919c5 0x3f8e3318fe306b1) (w 0x276a864cbbf06b9 0x1752865c98b0bb2 0x18dc6b24d2d9a5a 0x21e231bc775134e)) (q (w 0x349a4dec9bd0e72 0x12f44ce50cd85a6 0x221c4de812c933b 0x26f63028af8825b) (w 0x90e5f082430499 0x52e6f5814b13d5 0x3232126c4391b35 0x60c55250cf8af2))))) (q (q (q (q (w 0x434e3188bf6a1a3 0x324a86ac9f916ed 0x1b447ad50d78c36 0x386a86cc2a7054a) (w 0x15ec6464e1b8cea 0x43760fb8b5aa1b7 0x279e7a589e71815 0x2b1a028c0511ad9)) (q (w 0x13142754d6d8062 0x43867ce845ea1bf 0x337a0ccc0550331 0x19d42d750e380d6) (w 0x41ca872c5d10baa 0x11d2873c075074e 0x182c1c2845701ce 0x43ae26284e8a1d3))) (q (q (w 0x50a079c01701e5 0x7a484d4143977e 0x28ae5158d34a1db 0x1a8406f8aa715e9) (w 0x2a9e3ad89d90eca 0x16b2166c2cd2059 0x14cc7844af5844a 0xe42669c4fb19a6)) (q (w 0x2f4201fc03f07de 0x16439a4bd181b2 0x2402877c0b9006e 0x7e48164d8f9b1e) (w 0x239c565502d858a 0x242a473c17f034a 0x43bc73a4a95952a 0x209c0de902d0522)))) (q (q (q (w 0x2b2e7aa81a50a6a 0x355403983c5072d 0x170c47488cb0b5a 0x2e439a8bc909ba) (w 0x9bc3048af90f2e 0x5fc7aa861d034a 0x5e452d8f530302 0x14d4816821b1596)) (q (w 0x24341148a95104e 0x5e47a988ad14b6 0x86e29a88271596 0x1efc06c80291431) (w 0x21e406a87f8952b 0xf1420690ac9597 0x32b412081651aa2 0x18542438dbd0bfe))) (q (q (w 0xdee015837a9aa3 0x3d6607e81031eb1 0x3f607e81030d19 0x42b618b830d0d21) (w 0x22e630e83a91171 0xae231fc4590c7d 0x18740d4828f044a 0x43ce1628a44a1e3)) (q (w 0x2f487980c31869 0x2e461a50f38c1a 0x180c16582cf148a 0x9bc27f861d21e6) (w 0xb9c3fb4c358c1a 0x80c5a950f3915a 0x6a40f181850a32 0x30d400e860d09fe))))))) (q (q (q (q (q (w 0x43d41378fc6a1eb 0x80c14c4fc78c3a 0x43de30681850a32 0x3f1c87b8c2f03c5) (w 0x7461a90f50a7e 0x30d613784ff0c3a 0x6247eb80431859 0x116c61b4c2d8c1a)) (q (w 0x15ec1e7829903c6 0x3f5c28c86f30086 0x30de306800f0312 0x3f1e47d8c390fe9) (w 0x43dc2c050f59156 0x147428c8043071a 0xdbc0c48fd7186e 0x14f41478169035a))) (q (q (w 0x9bc27f861d0a7e 0x3e42147cc350c1a 0x9bc27f861d035a 0x3e46809872e986f) (w 0x13fc6168c35186e 0x29e47094c2d84de 0xe6463188471bd6 0x209c52385190b7e)) (q (w 0x1fa44218dd11056 0x1614616816702d2 0x18742918503051e 0xa3e306826f09fe) (w 0x36ea523d0bd17bd 0x350400d4a798c1a 0xb3c3018455206e 0x14e437980650572)))) (q (q (q (w 0x29e40f1860d04de 0xa3c52384ff1a16 0xdb2167c59b0c3a 0x1cba29cc51d146a) (w 0x6b429c81891d3e 0x183461a82cf0a86 0x18741478a4709fe 0xdbc0c48538859f)) (q (w 0x13fc29f853d035a 0xa3c5238c350c1a 0x843ab459b8c3a 0x183429c81890e5f) (w 0x43dc236851c8a73 0x197452d8603030a 0x19487882b9179e 0x13fc29c81ad10e6))) (q (q (w 0x291c61a860d04de 0x11b62cd861d051e 0xb3c45c8fd71f21 0xa3c523859b08da) (w 0xa3e61a84ff0c3a 0x16b2167c7e91085 0x2d8a236c09b079e 0x166e3068f531496)) (q (w 0x147e2d2851f0035 0x9bc5c888db1851 0x394075872e8cbb 0x1cbc0d68fe88eaf) (w 0x1a5406f8ed090e7 0x291e52d8eba81bf 0x78a5b1d0370a2d 0x39747fc817d05c6))))) (q (q (q (w 0x13cc1fb42e38c3a 0x3cc3c6808d028a 0x296c23a81310afe 0x2f241578a7104ea) (w 0x182c81b84a705c6 0xa3c27f861d091e 0x6b400d83a900ca 0x216434a87ea811b)) (q (w 0x23433789bc81e7 0x2363978873059e 0x40dc1648e27144d 0x12442458605051a) (w 0x1941d4828f011a 0x4c63978873011b 0x1cba0a2c60b16c5 0x391c164408d811a))) (w 0x51627f9037028a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1918659562391637983241),(2,32040223829836485148057604),(3,108505150873358752861700110),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496881),(26,515044718053547161499015979150),(31,116561655931021),(33,73752924623208216073109653),(34,73753182891143742128226472),(35,8855468590207513821317),(40,886458763716739102561779728391),(46,113263121064073),(47,13825794191),(57,8523332621290379026567),(59,8301940153461960220805),(66,77077913371533009093001388),(67,193521630584909),(70,42374010715946587046437488984683856004),(72,547233879010451197975512285317),(73,9408663730893022838934),(77,139654822838458),(88,4685981958111746310204),(89,20106683061891809326378490376329805843),(91,15237379929192538488851),(93,6235476935654773530676),(103,544994935452770340),(111,46733271146525),(121,954855490448695346),(123,116560313417877),(124,17047486687),(126,218257487486980),(139,1491095),(140,136904298725440),(150,12080578612),(151,9224371956933029240979),(152,5172608729973948614067075218030724),(159,6936696433976968110220),(160,544751652366511396798814388364),(161,544751954376560335575319789716),(162,41376907172466382389112919395623305348),(165,1720444884764966935),(166,1288056434617171990),(174,1540353673946349590),(175,1878068120661958733),(176,1031430430090764457),(177,9408924951217087725728),(178,9076883578782177681577),(186,1315079681447600132),(187,1315106069726666756),(195,1062975419295572101),(197,810742502202318980),(198,73752887527039391577047172),(199,1026919682631049348),(204,32039153918684608174850087),(205,4464571480832150511636),(215,74357719596934550942761128),(216,13245334264205454123073),(217,1035927981531652230),(219,4685896380920115945494),(228,257522661627167870579594543126),(230,1824030971037630470),(231,1769972931565568044),(233,1098995419952996404),(235,32040297616812779986280454),(238,72846303928364003719659670),(239,77378373619194486019907685),(240,8707894637619850805385),(241,102266259734690),(262,4949474988141426546028659145416852),(265,14093884496541143916583),(267,8855419053362740609158),(269,69823288326490337179934804),(272,572024229395677246),(280,152464114477142015958780054190553332850734),(283,15089724909611687182352),(289,77378373722796522057474193),(294,9445818459157327061168),(296,72845197002109745213046920),(300,572019281996030039),(301,124830113842996195069796407),(307,391842307055452179),(310,102769025226775806978719749),(319,18135842874291025357209612),(323,382838957232390164),(326,9187577554022310420630),(327,127008962437301),(328,103366241058964),(333,572008835561562167),(336,1022571721747150195295640870967),(343,104465886920854),(347,23689609236),(351,3210116313280722427957),(352,262462330902642123870004674578),(356,1121523316177797284),(358,860284847150874779),(359,1966243),(363,262463238002875734110222065670),(366,25501851677),(375,66527433515093),(383,1400667318371532822),(384,105565801316508),(386,103915929854108),(387,572010485298667549),(391,1720444884026400827),(412,13134550210374361653293),(413,74356059200793093166407842),(414,139650796011693),(416,38387564200831634429632560),(419,423386199433379893),(422,208915732987964),(433,80273342496835),(435,262474421489161483201370275844),(437,126045163959114853190877234),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(445,1459212463857246217),(446,3689691126247949647876),(451,8117526774615043907717),(456,954875284611965060),(457,1026932878649892996),(458,1026937276696404100),(459,1026937276964839556),(464,1468220762757849094),(465,1468229558850871302),(470,210015244443713),(471,126457663250566),(473,13208422760010325221414),(474,41376907132846557627285206816784916532),(481,15053020595190753755202),(483,923326993851793540),(485,4685936918815998222391),(486,932334193106534532),(488,8707894634869595381927),(489,8120664115),(490,207266130042957),(491,1013431426018992285),(497,8449424030210194456708),(498,604187283170069174335345115336),(501,7564052382712339865754),(505,17046446175),(516,68629144009654251201440942259461283910),(517,1153058410315120840),(519,1153061706366836926),(520,9445877012551230136485),(534,106394918007601866279231568),(537,8523328117690751852689),(545,1950163647850799157),(546,8486529200182671515712),(547,1540298698364862486),(557,119860996235410),(561,102762421355449467036540948),(562,940867074691396281538810707988),(566,9372076524908358090926),(567,1080989268317249641),(572,6288156113455150677474847945580594),(573,63477573991950504935607605853692813374),(585,1531276106215890964),(586,229252201357348),(587,32040297760945562395926534),(588,1878052727767580698),(592,869294245496037512),(620,3984789487985929674774),(621,572004987136622614),(622,130857387475110),(623,140204444623077),(638,16108069005),(640,15436906723),(642,869291495843684413),(644,1032535083926388641486963384340),(646,881501563393400308432514744324),(648,13134550211474074664996),(649,13134568226422339477509),(653,129757741613220),(655,42374132442593672772134381995492262023),(656,6247229765882061438279230744051718),(665,886449697400285797700588027911),(666,1040435979809628329),(667,69824827531319),(668,594280438199043157025853948038),(669,279808000370424893023302664236),(672,9408924972109419520162),(674,1117003217701371920),(675,1022608294668062850242652594198),(681,53332152950839),(686,9445854489053521961129),(687,108211478896886720403791879),(688,108210667240147478123126831),(689,66527433515028),(692,107598567378292548068548676),(699,13429734148748914294828),(702,9445818445962918887597),(704,131957301805228),(705,130307430383788),(711,945897415875457571913424764975),(714,277332120402588641210264829996),(715,13503584177088541343783),(717,69218124476438118428688546),(721,9445818447062430515375),(725,1080995317645164718),(726,1144046262788145326),(727,1144045712428351662),(730,1148522921024938140),(733,111225640025578959729721392),(734,13577312602188096577573),(741,8265006083984794845204),(753,1927607717301207090),(759,4685864854623413837844),(776,6752301057431852613767),(795,37726427264749947154101270990001396369246539841602),(796,210015244501051),(799,74357940935341589365407891),(800,1103494072113733764),(811,1720444884026638383),(814,609140250887777570182977994900),(819,1153061708313116862),(820,210015244443710),(835,1751936540138848260),(836,421967749342159459622661977500297076244501),(837,1769950938648330244),(838,1787965337157812228),(839,3579091736498750930966),(840,1751958533056086060),(841,1823994134176776196),(843,1842008532686258180),(844,636376444274583181753176203433),(845,229252201357332),(846,18777495598732707710884520403124232238),(847,22885007420),(848,3547445),(849,47832447229981),(852,3252489),(853,4169450606599229415441),(854,3547409),(855,1540284404713824311),(859,3449113),(860,3514649),(861,3547417),(863,25692699239116720285319180),(864,3547421),(865,3547423),(867,3219749),(868,3252517),(870,3350821),(871,3186983),(873,3252519),(875,14646976032994075500562),(876,14352044320389790793794),(877,1783483730447679532),(878,1153054011731583152),(879,1842030525603495980),(880,14499618272979467206722),(881,14794766178158820032578),(882,33853833920188962826453008),(885,1098995418006036541),(886,14942340130748496445506),(887,1878068121400131634),(889,113263121064070),(890,549492487161815069),(892,1144051208039678048),(893,139649251811423),(895,3137847),(897,3547447),(898,269902967459890680502558244892),(899,6752310062980900307046),(900,208915397091357),(904,468430991934283783),(906,3547457),(907,3252549),(909,77380144722833533723607202),(910,33853944789819434383802372),(913,3318087),(914,2990417),(916,115465033918161135642271766),(917,80273342496875),(918,14610298737421724516418),(919,131951194325124),(920,1026900988382969956),(921,109960961769604),(922,954843394345042004),(923,277330608654923736974124138512),(924,6510272597),(925,864771401797632064),(927,207263646646332),(928,292766964349321224),(930,4686022493256701952060),(932,279253416017051656),(934,436900846740488214),(935,4169428084752130891798),(936,1396161517908705302),(938,1143994578694602878),(939,1080963426908545158),(942,66527433597008),(944,3514721),(945,80273342496854),(947,819735405523927094),(949,9482747976646218530880),(950,3449189),(951,3481957),(952,51682885673013),(953,4169428086949341995044),(954,3383655),(955,262463237744594295481530769412),(956,382851051860410397),(957,69520909401227878030442630),(958,572004985458827293),(960,277331515939669825596911108140),(963,13540387581146570522690),(964,1035908187637710950),(965,1013431426018943123),(967,134702926586022),(968,28790497360),(969,3481969),(970,1008886589873487968),(971,9002857884217687482516),(972,9003092097790079803588),(973,657604719426961424),(974,1121499673590669445),(977,572023680109404210),(978,9445881518900173586611),(982,1040435979809554582),(983,4169455102501000355844),(985,75566940623001156706558099),(986,1387163114612752404),(988,252559717245803276298761584644),(991,153935184723973),(992,7708157522367273240206727965220946),(995,12618144956902162350135),(998,544992733879042096),(999,756683909819277361),(1001,572023680109387824),(1007,1540282755446136851),(1011,10403111046),(1012,1335409),(1014,98966516178965),(1017,51177428023221085793878941840464576518),(1024,207266465112117),(1028,1098994319703179412),(1030,1153027620231053373),(1032,9408924951217222000800),(1034,14228717689),(1036,28412966863738020437475350),(1037,1117012568181407864),(1038,9187347842953188188308),(1039,2251609936497299083896645445173292),(1040,544971292596912164),(1042,792728653515522181),(1044,140204444229813),(1046,1148524020133961863),(1048,69827109249089),(1049,391859900382593053),(1050,815248301188522150),(1052,9076667379610442653865),(1053,604184561574139339551079186580),(1054,66527701934100),(1055,139654687866964),(1056,869295345141883030),(1058,1148554810352263394),(1060,38387564200851427920691238),(1066,134152566628500),(1071,53332153073684),(1072,1711434935388610605),(1073,391859902328791060),(1074,208914457567291),(1078,77078171670992086292332664),(1079,479170744036687511012086748975743252226077),(1080,9003096601389706879145),(1086,1026919677798555669),(1087,8855473082259047522356),(1088,14020390286111949029483),(1089,14094852773211485651023),(1090,594280740356296701540376698901),(1092,4685855845774891655188),(1094,1491011),(1095,1040455772025577641),(1103,8120918076),(1108,572004987136565298),(1116,1040455772226904199),(1121,69827109331024),(1123,4685909891720541642807),(1125,9372026958920956649616),(1127,572019281861730359),(1129,9408969986663605567636),(1130,4464580473187998277652),(1131,153937466941447),(1132,30830043577577798159638532),(1133,9408663734191759048854),(1135,544992733879058492),(1137,1116972980930379896),(1139,9187518980838741319813),(1146,9408852893622244491421),(1155,15385071003414905135125),(1163,9076883578784056729766),(1170,229254013558804),(1176,207263781003284),(1181,9076667379610442629270),(1186,14093884496544365289527),(1188,1080962874132307989),(1190,227056332455986),(1194,175926223011895),(1195,12618036870511105556559),(1196,8855473083358559150134),(1197,193520556761168),(1198,1107989974220185750),(1199,846776247090651269),(1200,210015244501054),(1201,210015244501047),(1202,1540282755446382614),(1203,6383316631413488566420),(1204,1711554782625964100),(1205,1148524020670759074),(1206,124826276807624029391740932),(1207,3416421),(1208,423386198426435604),(1209,53332152991752),(1210,1144045712428294318),(1211,188022998622278),(1212,1387155418501275701),(1213,3383639),(1214,3383607),(1215,35737819201544),(1216,279253417023684628),(1217,382840056878374934),(1218,170982581739575),(1219,3416445),(1220,3121505),(1221,67077457846366),(1222,549494686386733133),(1223,130857387319462),(1224,153937466810388),(1225,169328750534692),(1226,66498963579883003948712076),(1227,129757741752483),(1228,69824827506708),(1229,4685909895567288754198),(1230,572010484828979255),(1231,1540282755446104086),(1232,1396149973036736534),(1233,1396163717401862197),(1234,186922815889428),(1235,3383679),(1236,3137917),(1237,69824827367484),(1238,1540278906820018231),(1239,135802303979653),(1240,208915397484645),(1241,135802303979668),(1242,9150598491985956544632),(1243,4501514521223411597392),(1244,1387141674136125469),(1245,13208364209916567396422),(1246,140754200355045),(1247,136902083248192),(1248,105561170018368),(1249,572023680512360510),(1250,11437553349376742924335),(1251,423386199433068564),(1252,3121473),(1253,1148544911861473446),(1254,1711434936193818669),(1255,572024230268117086),(1256,3121461),(1257,14093884496543895789647),(1258,2941271),(1259,2548021),(1260,3416405),(1261,436900846606368788),(1262,1878030185027371028),(1263,3121273),(1264,8120967248),(1265,436895898468384797),(1266,46733271146516),(1267,508960088569380881),(1268,1445688469291941924),(1269,210015244632158),(1270,28723593276),(1271,3449173),(1272,1085493417432424617),(1273,9445818439365111021737),(1274,3407993),(1275,175930383802428),(1276,2793593),(1277,66526158282805),(1278,544983389372448788),(1279,544992736026665029),(1280,103374594950228148538884118),(1281,9408695262138332397718),(1282,208914457518133),(1283,66524816048176),(1284,66524816064560),(1285,8486529217774857560160),(1286,4685909891719199383600),(1287,2629943),(1288,53198971810171124564803604),(1289,7121298999746992775313),(1290,869296994543542434),(1291,7822288786995836600404),(1292,544965795038658580),(1293,9445818439364976648352),(1294,1387138925356941332),(1295,175934679687233),(1296,136905774579798),(1297,314473646385435442613838397520),(1298,69825498456117),(1299,1121526065091354820),(1300,262470492037476332793191841836),(1301,631424986791600399434116333730),(1302,134703597158452),(1303,1148522920622260288),(1304,1098981675319402643),(1305,1098995419684708499),(1306,1031448573777313925),(1307,9150404785519161172053),(1308,3088693),(1309,1148522370865455127),(1310,1148524020133937302),(1311,1315079681447600149),(1312,170979897286676),(1313,75264155491024371352518710),(1314,1098981675453816980),(1315,77078097640790622163222690),(1316,3416373),(1317,869298644079460514),(1318,17046683732),(1319,103374595819432222470094855),(1320,4464598511778850701372),(1321,139654688678014),(1322,69822882498114117493244036),(1323,1071983718196240553),(1324,855784546259771542),(1325,1148522920622260386),(1326,572019281996062800),(1327,3514709),(1328,1085473624411111560),(1329,869296994006646920),(1330,3449209),(1331,1121531563320582337),(1332,9445881516151260635312),(1333,77378373722800370482413725),(1334,207263646760980),(1335,69825498669118),(1337,140198672515126),(1338,1531270607113969684),(1339,1819512527466643500),(1340,1085493419445756077),(1341,1040442026653720711),(1342,1121499673590669476),(1343,609138741169542754876534358149),(1344,69825297309751),(1345,9445818464102981640328),(1346,1085473624411127944),(1347,73751559406503730701631636),(1348,114861087454136391298752580),(1349,1265541735216627734),(1350,124825649627337670324174870),(1351,25301041260),(1352,208914793406524),(1353,38387564223371075929227312),(1354,1261074419808641029),(1355,9224227824150620070042),(1356,226503757905980),(1357,9482747966750613733440),(1358,170428664832038),(1359,8120352788),(1360,136902687916128),(1361,131956697792621),(1362,1031448573777617060),(1363,1589817401732931613),(1364,3449175),(1365,572024228724490305),(1366,1724930340168548422),(1367,175930383802416),(1368,18791194644),(1369,1783483730917580844),(1370,23689609224),(1371,69827109330999),(1372,9003092097790079762628),(1373,1080994216388403336),(1374,77378373754332164943773841),(1375,67076719624252),(1376,67076719509564),(1377,8855468603954362417285),(1378,1387141674270367780),(1379,32040223973969267557703684),(1380,940942028424285317519381069860),(1381,98966516187157),(1382,12618144956902162448454),(1383,69823350931511),(1384,1441221704109449264),(1385,1121495824963444757),(1386,1396149973036736550),(1387,572010484829143110),(1388,75566866777478066511241399),(1389,25502253107),(1390,4685909891720541601814),(1391,3514711),(1392,3210012724991399206932),(1393,27985395820),(1394,1860040527677186103),(1395,27649646686),(1396,572023680713687141),(1397,23019135070),(1398,436900846740586566),(1399,572010484829167686),(1400,25502408812),(1401,887275652884635668),(1402,1144046262788145343),(1403,140754200477877),(1404,140754200461543),(1405,25502408764),(1406,47834460241940),(1407,59380138115132),(1408,77380144655275139454468253),(1409,436900845264027708),(1410,5704785973),(1411,1080989267109191734),(1412,2398355982998929981462),(1413,1148555905367113890),(1414,77078097884011391729721506),(1415,186922815889461),(1416,1153054011731607725),(1417,46734747287572),(1418,382851049779789832),(1419,9445818464106672947404),(1420,549498532529684540),(1421,549498532529610800),(1422,7748194942241286616875219410231340),(1423,1261054628464869384),(1424,9003042556543501901988),(1425,1010273924179184301788023627842),(1426,16711852200),(1427,1711434936193916973),(1428,175933739245628),(1429,16711606435),(1430,8117414155484147056661),(1431,227055661408326),(1432,209462670016580),(1433,1585329197751713809),(1434,25503309946),(1435,1697903792319922196),(1436,140754200477925),(1437,4501460464282242752580),(1438,73752924623181822558904340),(1439,1711554781082255380),(1440,194067829268516),(1441,9445818464106672685228),(1442,1085498366040080493),(1443,170427993702438),(1444,208915397189701),(1445,25300836446),(1446,1396163717603188789),(1447,819754093932625941),(1448,186926976639044),(1449,1098981675453816996),(1450,436896998315180052),(1451,604187283170069167737939755140),(1452,1396146124611698710),(1453,9408879909722651959458),(1454,235853767778391),(1455,175926222913565),(1456,1387155418165714980),(1458,819740899793092629),(1459,423386199433338933),(1460,23624147041),(1461,77379554359464781218594973),(1462,549498533872025620),(1463,292768064330965014),(1464,226506643775508),(1465,59379332571156),(1466,788222854663643272),(1467,186922815889437),(1468,851279847053607069),(1469,508942496047693869),(1470,1540347084392816662),(1471,229253879201852),(1472,4169450606599229538352),(1473,135252682399907),(1474,77380661164111952100982929),(1475,74960153085638142573183096),(1476,3210003715043231039496),(1477,102770058244436240212721684),(1478,109961632456725),(1479,959366238378991749),(1480,1098977826827509908),(1481,1387155418031472676),(1482,69824693067829),(1483,25502916716),(1484,900799097895395409),(1485,1531332185201221714),(1486,14093884496544566927454),(1487,9445881521099398504638),(1488,83019638169682),(1489,42540468498610616544782824195403022480),(1490,25503309951),(1491,26297162157928486757777430),(1492,314473646274736963223181254703),(1493,103374594950219899986845703),(1494,124830114095222515898785879),(1495,1121530463808970977),(1496,139650863194285),(1497,1121523316177813670),(1498,1237125),(1499,12618969110134265028615),(1500,436900846740422711),(1501,3121509),(1502,604183958513321706073128992900),(1503,869298643609600157),(1504,9003042556540749717573),(1505,572003887423651869),(1506,9113723013288842141860),(1507,77379554359460933263442077),(1509,1711467374136098853),(1510,614092010897345138692159750264),(1511,1144046262788087982),(1512,1769950940997263366),(1513,314470321470415540720478142508),(1514,1148550411634647206),(1515,73752924623181824371146837),(1516,69521019978091384634785926),(1517,815232904535613541),(1518,8855464075059792781364),(1519,135255434002595),(1520,77378373722804218773110941),(1521,4501491989479634149405),(1522,1279072325979054100),(1523,572004985593045021),(1524,1711434936194211900),(1525,15238051006223510855735),(1526,77380513828852892863684768),(1527,1107986125592977431),(1528,77380144655277889642840224),(1529,124830667713750492433276983),(1530,1040435979809603759),(1531,8188272700),(1532,544992735221219348),(1533,69827109388348),(1534,544987237797503031),(1535,140204444647649),(1536,9445881521098123124919),(1537,2150175607069896720337864199553028),(1538,1148524020133937318),(1539,572023680109625406),(1540,103366240837765),(1541,1441214007528095761),(1542,8855473099851636269140),(1543,8120336392),(1544,126458065109075),(1545,9187564016281567674422),(1546,544992735355494422),(1547,124807187701924),(1548,124806717800596),(1549,9445818464106471563440),(1550,132506654630014),(1551,1153027618216861757),(1552,77380144655275140729553056),(1553,9445881518350417797303),(1554,1040432131183132807),(1555,9445818439364506919072),(1557,864795044049420444),(1559,1108016912255041711),(1560,604187283170069161690155950244),(1561,13208364209916567396390),(1564,69824827367453),(1565,1107986125593821247),(1566,56830784619348350871457587738250985476),(1567,13208413748962578186278),(1568,572004986935320598),(1569,8855301943827497287845),(1570,1148524020133961878),(1571,9408924972108614082722),(1572,572004987136606237),(1573,111225344864161882049978405),(1574,116558702747783),(1575,1121500773102297223),(1576,6287762404088583343477207077011460),(1577,1121527164602982598),(1578,819740898450972726),(1579,633902378211998707192077582498),(1580,1035913683047817277),(1581,109961632292925),(1582,9372026978707803414633),(1583,77380439965325850861543593),(1584,1121500773102297238),(1585,140754199961781),(1586,1396163717603188774),(1587,8855464076159304409142),(1588,1026930674324349033),(1589,1080990369707925609),(1590,102266125434927),(1591,109963377123391),(1592,66524816007197),(1593,5192928280801167231442936556495010),(1594,1396163717401862163),(1595,32644834507272616415625236),(1596,1747442840008957956),(1597,1878060425221546020),(1598,102769025321353052179496980),(1599,46733807763476),(1600,1121528813735911607),(1601,9445818460256972906672),(1602,4685981954812272091156),(1603,123314603042287727034376258),(1604,64079746868077093224218708),(1605,23623114843),(1606,1099008066954502340),(1607,1531283802394566676),(1608,69825498693694),(1609,77078097884006443927306402),(1610,170428463505427),(1611,193522570109019),(1612,18791178259),(1613,4685909895568832315412),(1614,1396161518378606614),(1615,46733405380628),(1616,207993875794555023565875363844),(1617,1860056472475148343),(1618,435607954930828453739312737378324975894534),(1619,13208949690512576405571),(1620,981897982156210240),(1621,14094708658021262041135),(1622,7859128224801036189853),(1623,170428463505458),(1624,1711437684973281340),(1625,114851937648368659401637916),(1626,1878063174000615460),(1627,144294678971646624732480153884450944811036),(1628,3113067),(1629,25501859899),(1630,153940821983252),(1631,1720444884831576111),(1632,77077322904560024413290653),(1633,4021768548371941965830),(1634,9408708777335999340706),(1635,13208337187766832357414),(1636,1396146124343336982),(1637,77380661380305077797257391),(1638,25501900859),(1639,14021128834667986427981),(1640,9194905620),(1641,32704221404321027052351274539852977925915907604484),(1642,544997684097597508),(1643,1148550411433287887),(1644,102769025321361848742297620),(1645,1085473625552068770),(1646,108211847831768195333365839),(1647,66527432982536),(1648,9445881516150924902576),(1649,13134568226422474448964),(1650,9445881489759759950000),(1651,210015244607582),(1652,519972560299795235629690440237428496515116),(1653,66527432966152),(1654,2150158271677774314969489882882095),(1655,8892235975917911023752),(1656,14094897809210108289103),(1657,175930383802427),(1658,864757655888633920),(1659,108312969494662),(1660,9002826355171669549204),(1661,21475369019),(1662,238718270457430036),(1663,1026937276494618756),(1664,1085493418036633764),(1665,108203030288100962167349295),(1666,14093884496544365551703),(1667,1711554781082427469),(1668,2271899778577775274351287710793772),(1669,1085494518957400239),(1670,119860593524822),(1671,208915733028965),(1672,34156176199688194714189870),(1673,9408947493957323702462),(1674,186923084324932),(1675,292768064666255380),(1676,77380661294713593589498018),(1677,959372835784401053),(1678,4501473983878291660877),(1679,9150490364358582894712),(1680,9150670547930928717944),(1681,23623114831),(1682,8449599694789079015572),(1683,69825498636348),(1684,8523620412),(1685,122408425186410819356295234),(1686,633902075796053849198806286529),(1687,9408956494009484279928),(1688,193520556679185),(1689,75262642858011976906588310),(1690,77078245444448234050519202),(1691,134153036538019),(1692,1130537659036631188),(1693,436900846270332936),(1694,959366236432547868),(1695,869294244891959444),(1696,9003096601389707141316),(1697,123323420617485105863802946),(1698,2398355985748178911254),(1699,7859209291242790887558),(1700,25502253147),(1701,7583834157),(1702,74357461319984127709347974),(1703,13208945174268498190374),(1704,2776770848967993041584706265346428186362355809),(1705,633894518238582130567208517792),(1706,1144046262788169902),(1707,1824004582758588422),(1708,186922681647133),(1709,8120967262),(1710,1391671664324427798),(1711,8120868931),(1712,140204444647665),(1713,170428664832050),(1714,886463599641382996314285588558),(1715,6896296596757286185488083166208061),(1716,229254953082957),(1717,11437445232199360462895),(1718,32040223973969267557703701),(1719,421967749342159459622661963987299036446724),(1720,13208337187768711651407),(1721,9371617079121083539478),(1722,1720444884026662999),(1723,193520556703823),(1724,631422266228760317861628756125),(1725,25503309884),(1726,124826092322162295106363431),(1727,9408947495606859612358),(1728,1031441424804118661),(1729,75264524470949539673817248),(1730,66527433597022),(1731,9187550532427632853094),(1732,1148554809681158351),(1733,1711434935858372661),(1734,122608969900183),(1735,13872978480700976848980),(1736,175934678769724),(1737,126458804101254),(1738,136905305628784),(1739,1544804499364626494),(1740,125907236061293),(1741,9445818459157528420528),(1742,436900846740586518),(1743,5192893603971444565228516766138525),(1744,1080989266169765993),(1745,69825498357789),(1746,1013427023945711748),(1747,25569271895),(1748,127004733988935),(1749,25503310013),(1750,4169450606049741996068),(1751,553996086789464086),(1752,436900846740406294),(1753,76775977064509790529798294),(1754,25300836439),(1755,1080956277666685031),(1756,1080990365681393769),(1758,1121527164602957921),(1759,9371972865140913250369),(1760,9187519006128649724039),(1761,9408961005853435420841),(1762,74357424264358147099312296),(1763,1121527164602982497),(1764,186922681647157),(1765,14093884491595489370191),(1766,9408915964909829283974),(1767,12618527801903621529622),(1768,734156016010969188),(1769,1878091761571397733),(1770,77380661164108104280064160),(1771,69827109421160),(1772,247725469846388744),(1773,1035925232349929606),(1774,75264155684696199169122455),(1775,9445818463006959935664),(1776,1540353673946374166),(1777,1031423832416821381),(1778,13134590746619634556964),(1779,53332421566486),(1780,208928684646445),(1781,69827109437502),(1782,66526292500535),(1783,66526158405700),(1784,4464404833902042406934),(1785,9002880403315805626516),(1786,9224493560170953719986),(1787,1387141674270367764),(1788,66527433252884),(1789,153935184896022),(1790,175926222970928),(1791,186922681532445),(1792,103670074941846170930438166),(1793,617039883697045524),(1794,69824827531293),(1795,9445881516150320775343),(1796,6510272594),(1797,53332153090103),(1798,7047228246642347646996),(1799,170432825581621),(1800,153935319310365),(1801,544983389372465174),(1802,9076883578784056991945),(1803,1148544913740783817),(1804,1040457421158785193),(1805,9408965510005369061569),(1806,3539065),(1807,188022327369750),(1808,9445881514501254799550),(1809,9445881516150522241214),(1810,2302073),(1812,1085473624411127972),(1813,170437120548914),(1814,1787984030600568836),(1815,62871263855893024783581320),(1816,238048629940274),(1817,1040457422299799716),(1818,1062975420436652196),(1819,572010485298765879),(1820,170428463505461),(1821,1121499673456427141),(1822,76775866424604137023455430),(1823,75262753538481367301767316),(1824,11363649242107861958661),(1825,5192905998785752331115124904763554),(1826,77379554490089513994952861),(1828,72846082535909922618753184),(1829,1720444884228038750),(1830,1121520012072370308),(1831,126037158072189611890327607),(1832,572023680713678910),(1833,8120352776),(1834,58337644489923968843964578),(1835,544983388030165045),(1836,140754200461495),(1837,140204444623079),(1839,423386197755600916),(1840,131957301805245),(1841,96768365756453),(1842,9445881516149314232496),(1843,169328482099229),(1844,235860210229328),(1845,129757741613093),(1846,23623114839),(1847,8892398111549998530696),(1848,8449559153044570308740),(1849,175926223028277),(1850,1040432130579267720),(1851,1697924136976261173),(1852,1040432131183288470),(1853,66524815990832),(1854,1144024262354051137),(1855,1031424932129874068),(1856,77077322904560024413290656),(1857,991299),(1858,9003042556544038502549),(1859,1261055730124251189),(1860,14905446628856175190060),(1861,981901280825409620),(1862,1144046262788145329),(1863,1261055728110698504),(1864,124809201172684),(1865,1040435979809603750),(1866,1148548762367180998),(1867,1148550411634393254),(1868,2576128490155799620174094440783916),(1869,69826236915806),(1870,886453928013460644046087569414),(1871,1040457421293019305),(1872,105561170010176),(1873,9187437916045448609949),(1874,69826371133534),(1875,1860038328989499447),(1876,208914457567285),(1877,10134429716),(1878,208915732537373),(1879,208915396993069),(1880,123160269398222),(1881,229251731570733),(1882,13208413752811003355174),(1883,8120967255),(1884,126033652911562739270451205),(1886,3456759802610970300657393923559915562748493828),(1887,135805055565988),(1888,549492487161913373),(1889,1031432078955454612),(1890,1540340480276619286),(1891,72846082666534654589804701),(1892,15237433991081509568534),(1893,188022327394323),(1894,13134824936549372452965),(1895,633900262407274883261901996192),(1897,1324087980348203017),(1898,10330555025432120459270),(1899,188022797295635),(1900,544758000333999643855835906182),(1901,56494340003890612084253989675800248324),(1902,1396163716931960851),(1903,1008905279020638229),(1904,1157565304919687264),(1905,1387176309222187044),(1906,1080973868241920017),(1907,74356280534697629862477956),(1908,136904500322404),(1909,1720444884026613847),(1910,1720563082667606103),(1911,22951977047),(1912,11807303351597028188180),(1913,3763487110841554223108),(1914,16510279843),(1915,2576128491667288936085707345477676),(1916,1022438075987951764),(1917,18791194632),(1918,824255500174557319),(1919,136905774383158),(1920,30830043577577798159613956),(1921,8486529194685113376822),(1922,959356887429316694),(1923,3568500366627193245553119710929085336419188740),(1924,262463237744553761983627837444),(1925,1071983717189468310),(1926,76775645023141754001875113),(1927,210560839303228),(1928,1085498366040055973),(1929,2435051291319650533380),(1930,1153058410180100150),(1931,1035927981732978822),(1932,436899197473169428),(1933,14093884489946423287870),(1934,136905774579814),(1935,1008926177124515936),(1936,262472607989657015175258497041),(1937,4686022490505305563183),(1938,96768366002309),(1939,954848888547090453),(1940,116558701961237),(1941,8744747577974843482260),(1942,1842008535035191302),(1943,113945944521174806136946767),(1944,8892344059559182409885),(1945,119687567288493311217205314),(1946,153937466794013),(1947,9408852893623184072861),(1948,8117526774614708363397),(1949,188025011888210),(1950,1031427681043259561),(1951,572004987136294932),(1952,69824827531317),(1953,8744680039376146169992),(1954,1099008066819874980),(1955,69827109249079),(1956,1720444884228038718),(1957,193521630584849),(1958,1071983720276615337),(1959,1720514704155877438),(1960,636375536251859229494211821730),(1961,869299743725289634),(1962,1040432131384615062),(1963,1031441424804364421),(1964,32038969482774016138862596),(1965,1324114369768120326),(1966,4516322870451773115206901572833039801252888580),(1967,1400689311288639550),(1968,1860038328989442086),(1969,995412629462950021),(1970,954875284611965077),(1971,1040435979809603753),(1972,2150170653798360943369593620054020),(1973,123160135065756),(1974,1441187619047645232),(1975,103374594950228149008785430),(1976,1697904892972613687),(1977,1121520016099434630),(1978,8449478080004202184840),(1979,8892199938872742838407),(1980,1842018981268070406),(1981,14093884496544566591535),(1982,11363685274753373192237),(1983,8892344059559316570269),(1984,8744783610621226983590),(1985,68915524037109542349537449),(1986,76775681952659249403863214),(1987,93098061459272188503171076),(1988,47834460495894),(1989,66527768879149),(1990,1116978477548609557),(1991,5839167541),(1993,761166618121920597),(1994,900825487113904210),(1995,69824827506753),(1996,140204444524769),(1997,136904298643510),(1998,936859236700323909),(1999,69824827531329),(2000,72543998668459206308331653),(2001,140754200338615),(2002,572004987136647190),(2003,11812544675),(2004,1144000075715485717),(2005,1008892084881104917),(2006,76775681952659250477670574),(2007,8523413686082799534249),(2008,76775866442592144233513108),(2009,136901412257846),(2010,544992735355379741),(2011,17614360195764928077432756408097587204),(2012,76775645023141753464889494),(2013,1144050652847792215),(2014,23624400993),(2015,905320293467455633),(2016,1026919682631049367),(2017,3468379729264097017876),(2018,1153058410179903542),(2019,1144024266984579137),(2020,1121523316176773159),(2021,69824827531284),(2022,1121523315975774305),(2023,1085494517682479270),(2024,851279296895164548),(2025,77380144848935421862027400),(2026,572004987136565301),(2027,1031448572972146821),(2028,8523265057398552051848),(2029,8855464099249048592480),(2030,75566055071188231870718099),(2031,9003051565391755419781),(2032,228704928907344),(2033,42540468498610616544949466179386720444),(2034,76775866424604137023193254),(2035,60452784995845011122815113),(2037,132504104542371),(2038,270245117116448776),(2039,8855464061865653248028),(2040,2292174757820739162940198124306436),(2041,616563357282479176532825481270),(2042,8523538487),(2043,423386198091161620),(2044,1148544913941913775),(2045,959367338091946117),(2046,1585336895406874641),(2047,51081285320316933118812245),(2048,1062975419631042697),(2049,7674777890300112208007),(2050,604184563086862428886344679574),(2051,1445707163271413815),(2052,3468379734763266039856),(2053,1445703312832905223),(2054,15089945617330784911409),(2055,124807321936022),(2056,9371981942711529709673),(2057,69822218352273219801628804),(2058,51682885410835),(2059,544988887064944695),(2060,436900846740611092),(2061,572010484829167636),(2062,8412417925680926089244),(2063,1035953269560516713),(2064,1035953272043544681),(2065,169328347742237),(2066,135252212474006),(2067,4095636590559383044100),(2068,66524480446500),(2069,3763563672035219521540),(2070,105016045478050),(2071,69821590973787791239544854),(2072,851282595832701090),(2073,1387141674538803220),(2074,103374594981762691779411975),(2076,124830114095224165166227543),(2077,896320791733649543),(2078,30830043654138991824912388),(2079,32040297783470157602545670),(2080,1540282755714834454),(2081,1540300897656692758),(2082,270246217768943636),(2083,423386197755600925),(2084,116011228913830),(2085,554657892874587059001559883932),(2086,9002857884217955950761),(2087,208914792947741),(2088,12618144956902162350131),(2089,77380661420846272550281435),(2090,391846156621488148),(2091,671088027363672117),(2092,810733704968315012),(2093,65894242622850078675615876),(2094,8781690558432586162184),(2095,1540353673946251286),(2096,9003092097790079475845),(2097,1040435979809603719),(2098,544971292731154468),(2099,153938003746836),(2100,108203030288100962368938063),(2101,229252536901668),(2102,14093884491596093415511),(2103,14611532850165340184622),(2104,2679079),(2105,8449568166842304348296),(2106,8855473069064907989020),(2107,1540287703718486023),(2108,28791783521),(2109,153937332576278),(2110,13909876463648171794452),(2111,27985281084),(2112,609139345632452562191188902054),(2113,8892199942172083364002),(2114,9408924972110761820336),(2115,4464598511778985189444),(2116,32039854985043497655132164),(2117,74356280566225577106915463),(2118,77380661420837475651690679),(2119,7379490355938111651974),(2120,1720444884832100399),(2121,23690125317),(2122,18790662149),(2123,2576128491667288936085707815362606),(2124,123624508162562818603925510),(2125,299613528476544799992709480470),(2126,127005875363990),(2127,348490022376541597985392620583243331420320),(2128,136904298889300),(2129,136903425523796),(2130,77379554359468629844836509),(2131,10134659206),(2132,4685909891720541290516),(2133,73751596254952032952402068),(2134,1751958533525987372),(2135,64080189734067643522105476),(2136,14021056786419528933453),(2137,15369674915),(2138,134151358545972),(2139,923327541929648231),(2140,186922681409555),(2141,959356338948612199),(2142,125908377215139),(2143,169883069751325),(2144,25300926524),(2145,206716307120229),(2146,4685968444013859758102),(2147,1603343596663906372),(2148,633883637795466583818462560413),(2149,486442092378890260),(2150,103912372445271),(2151,9003096602489420095684),(2152,8449626716386238996613),(2153,8523817020),(2154,66526292647965),(2155,77077913330981370322059426),(2156,118486167762956760960385030),(2157,9003096602489420021933),(2158,77077544220450713630974114),(2159,193522570109008),(2160,102766369418110528903618642),(2161,544992730993008647),(2162,596758434045349691514223460526),(2163,69218862422775455957721223),(2164,8449599694788474675347),(2165,23623360609),(2166,2454434025279855001543575337312278),(2167,954846144130785364),(2169,954868684588482621),(2170,1144024269401063511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722680 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8e1fa83ef144d 0x26e5e781db0135 0x1f241a18f7b212d 0x1d2c56f871502be) (w 0x436a0edc6310ea6 0x28a21f7c60b070a 0xd14326820b07ba 0xfde6f48ccd0696)) (q (w 0x2eaa247c2bb0e09 0x1e7c4bd87ab0e06 0xe8c8388f5a89e7 0x1c164c38afa8d2b) (w 0x62414a82730041 0x202a3c6c2910c1a 0x210c0b481671c52 0x3074421480b8fd2))) (q (q (w 0x202c4b548438fd2 0x21ce307880e9017 0x29c646f8e730dd6 0x21ca5b1cd91102d) (w 0x2d8c375c6eb05c2 0x42ec31387ab0e2a 0x193c4218837102e 0xa645cd851c906f)) (q (w 0xbbc225901f0c1a 0x1d8c0b6816702d6 0x7416982e1101e 0x1e844ec80190026) (w 0x364432788430c4a 0x205c31287ab0e2a 0x26ea0b3c837104e 0x31420b6cc3f0b2e)))) (q (q (q (w 0x2644154909500aa 0x1aec381810d1ee2 0x3d6c15345978f56 0x7ac323480f854a) (w 0x27aa1a1c2e50686 0xaa241bc961042a 0xbfe225810d05fe 0xb3a3f4c7e91ba1)) (q (w 0x148c6c348739fd6 0x28ce3078a3296c7 0x36025cdc2f72099 0x18ec8464bab81e2) (w 0x166e197859a9793 0x290a586c61b1619 0x40b438d4a43853a 0x37e17580de8e37))) (q (q (w 0x1a52247c555091d 0x155c2ca469580aa 0x30760e88f828b2b 0x99a32ec8550cb9) (w 0x4347e142678196 0x30b61888df09853 0x2ee20e5c1cb19d9 0x35c57e4bb9897e)) (q (w 0x30de30e9080986b 0x41ba0e5c1cb0461 0x152c29942319972 0x284606a8a108a67) (w 0x334a1fbccb907ed 0x285441a4c3f8a96 0x69429a832b1ea6 0x3e744fe483590e6))))) (q (q (q (q (w 0x31c07a88f51aaa 0x1cbc03a82cf08ba 0x26cc2f4854281eb 0x8f417880f51076) (w 0x69c53d8a6309ba 0x1d47ba8c6b0752 0x3d616782ef0e5e 0xc247f7815506ad)) (q (w 0x1c0c4ec82a916ee 0x43417787ab0f42 0x292c14881b50c4a 0x319c16781910342) (w 0xd5e1778c6b106a 0x33047f780d71625 0x14dc62e483b859e 0x20d4633810d1076))) (q (q (w 0xbbc22583e318d6 0x3fba1f1c0f5002e 0x2dda41dc2ef21aa 0x41d474786b513b2) (w 0x6f442081a112b2 0x2e6c50a81e300d2 0x18340c081611eea 0x31c05c80e51076)) (q (w 0xbbc07a827307c6 0x1d5c1ab40f5859e 0x1e40e08f751076 0xb3c07a800f02fe) (w 0xd5e536862481eb 0x20ee06383e38896 0x156c2ac8e4f1139 0x3bcc0278e528ab3)))) (q (q (q (w 0x2ff44d684011367 0x112c06d80cd021a 0x25ec17789490a9a 0x24945a786250f3e) (w 0x304749492581ea 0x69478688b906de 0xb3c27f8e9f1f72 0x30406e887e8183)) (q (w 0x3cdc2a7887d008e 0x249423087ed1292 0x276417780f51076 0x26ca023c9f50896) (w 0x24c420080db019a 0x4343128e1317fa 0x11c1778db7109e 0x213406e83568183))) (q (q (w 0x36846dc80c1051e 0x11e177844b008e 0x189406e8af320f9 0x98441d82948183) (w 0x18642d3847916f2 0x96c1cc886b1d2a 0xa3c4278bfd135a 0x1fac060884d0c1a)) (q (w 0x1c0c167844b16ee 0x25ec3d089d90f56 0x36e427f86250f3e 0x30617788511b42) (w 0x3d627e8f2b0281 0xf8a023c0470181 0x3d5463340c181ba 0x96e63580fb021a)))))) (q (q (q (q (q (w 0x36c06688d71de5 0x384c4b2840107c6 0x31ac5ee852304b6 0x25ec3d586bb05de) (w 0x30402386250f3e 0xd5e225845e84b7 0xf8e31287a113b2 0x3bcc27ec04f0245)) (q (w 0x1aec49880db019a 0x25ec4b284010f56 0x384c29186250f3e 0x112c06387c09077) (w 0x18943d0898713b2 0x21fc23081810c1a 0x276422582ef1076 0x30402386250f42))) (q (q (w 0x3f7c397404784b6 0x41c023425b84ee 0x1f067a98f66808f 0x117c2308cb91ad9) (w 0x21362aa88809077 0x345243ec381219d 0xf0444f8d491ace 0x1e844c389d90896)) (q (w 0x18ec82943c18c4a 0xb9484d487f8ce6 0x394c03490e09103 0xe64023843d0896) (w 0x11e08389f91c26 0x2c4a44fc0c708c1 0x296c62b48d7820e 0x59c52d49258c36)))) (q (q (q (w 0x141c68a41679016 0x27641778d490782 0xf0631287a1130e 0x33e24a4c5851dd9) (w 0x187444781650bd2 0x2c2c10c853e82cb 0x20524d9c6190bee 0x39124fac45d008e)) (q (w 0x6045de49f98cee 0x27f627f860d1c32 0xba41a681f11589 0x1e844c387ab0d42) (w 0x2bce6888af094db 0x19225dec1d11855 0x4247bc4bdd8c66 0x3672615c1250246))) (q (q (w 0x79c2874c51821a 0x31767a982b098af 0x22f445689f5115d 0x334e33f8a1a9983) (w 0x14724dcc2eb1371 0xaec1524ced8712 0x3c3c4a242bd857a 0x2e3457e4cf9862a)) (q (w 0x359e81f847c95fb 0x30f26b6c10d135a 0x1ce44764c3d8a4e 0x208c47a8afc9b03) (w 0x361e14e8c6e95fb 0x22ac57e88a911f5 0xa9442b8d811b0e 0x2e344cc48a9821a))))) (q (q (q (q (w 0x23bc2a488f71e62 0x19f457c8c5f11e2 0x2ffc47d844b08ba 0x26b24ccc9f511f2) (w 0x149629385251b2e 0x76c0af8cc90d39 0x133418a810d0e96 0x2dca0edc29b098e)) (q (w 0x125c779856d01b6 0x23dc0ed89ad00aa 0x131c29288f1175e 0xc5414d82a9099a) (w 0x2ffc47d89991156 0x112c46088f30176 0x9ac13485db021a 0x27d451688f910ea))) (q (q (w 0x27aa0edc8a904c6 0x18921ffc3ff07fa 0x21c40f1452594da 0x21c68078a590d3b) (w 0x1a762ff82750d39 0x21c6159827510e1 0x32da454c2531f7d 0x191415e81f30ada)) (q (w 0x307c14141f38c92 0x38f215ec263054a 0xb0c37749998de6 0x1a1c13480b5192a) (w 0x7c428686c50d22 0x13ec2888ce3005e 0x28540de40b592de 0x1ca2161c18102c2)))) (q (q (q (w 0x19ec72c4a2d8a5a 0x209603c882494b3 0x29b60d28faf186d 0x298c20a8faf00b9) (w 0x9d44c7888f142a 0x63a02ec1a50bfe 0x30147148f250822 0x149c34a4a6384aa)) (q (w 0x43c76e8c751c26 0x60c0e2410f85de 0x31cc2bd880a8a4f 0x29a612a867514d2) (w 0x35341e2800f16ad 0x50a5b9c4ff1c7a 0xf141e785a9095e 0xe7c08981c88287))) (q (q (w 0x2e8c5f6825c8227 0xcc41af835b03f2 0xfc0be81408393 0x181407a8a270a32) (w 0x12c27940f589fe 0x97633a8ce08283 0x145a257c4a51a49 0x34e2279c3811e86)) (q (w 0x17ac4044ba38bce 0x20262a590868bd7 0xa5c169816f1b59 0x3f625f6c567052a) (w 0x12d46a14c1f834a 0xfd42c14c7389d2 0xce41a64cb7840a 0x33264c3896f0ae6))))))) (q (q (q (q (q (q (w 0x20da5a5c4bd1695 0x120c43a4ce1897a 0x31e636c8c7890eb 0x2c8a69ccd49092d) (w 0x18d44d84b238ace 0x350e2b38d491452 0x35126a6c4bd0535 0x31ca6c0c2d904d2)) (q (w 0x1c4c0c987612132 0x43411683491612 0x4b630f812c8327 0x3dba6c3c10d2015) (w 0x29da6c8c97d12f6 0x176c7184d979aae 0x36b6274898b0eca 0x18c418d84c50441))) (q (q (w 0x36e67658ca09b6f 0x1e141e185771a91 0x36ee24786488f0b 0x21da58ec8611639) (w 0x1a7243ac9f510ea 0xec0c3469d8bda 0x9240fd81e100fa 0x2d6c0be81bd1cea)) (q (w 0x61e0d28e9f00ca 0x2f220f0c06b0d19 0x2c2c56c48778cee 0xecc3224ad983c6) (w 0x28242bb8209041e 0x37a451483170ac2 0x83e376878319f6 0xb9c18bc3f709d9)))) (q (q (q (w 0x1eac38a820e8767 0x1e7c3ba87a1130e 0x41c240420f8c52 0x1e0e84a836687ef) (w 0x12fc4bb81071dae 0x210434e82b29ba3 0x149e03c85269be3 0x19dc47a82430391)) (q (w 0x192450a880c8393 0xcc4600862f0c7a 0x221c75b887a8487 0x2202406c879025a) (w 0x6ca43dc955020a 0x6f40e2888180b6 0x21e247ac24b02fa 0x2034096888710ea))) (q (q (w 0x20362c28dea825b 0xd7a43ac0d71005 0x21e633d835b2106 0x2474443c3f31921) (w 0x9546a98b4292ab 0x58c0964a1585ee 0x166427f81ae9aa7 0x292c0964e278c32)) (q (w 0x5860b0812c9c63 0x18943d5871510f5 0x4b45658df69c8b 0xb4c4158a4b177e) (w 0x391e07f8d6e9597 0x29e2727c03118f1 0x18ec3324a7989fe 0x3a141484e5d8c32))))) (q (q (q (q (w 0x78a742c60f182e 0x121c1c942cb8596 0x3512747c60708ea 0x380670084bd133e) (w 0x2db44ec85b31fc1 0x3a0c47045b388c2 0x39e40c38f0c9d2b 0x236274fc1a51d26)) (q (w 0x234c0964ebb8646 0x3b465df815891a7 0x37cc43a4f0d86b2 0x24244a890a9018e) (w 0x41c41489271232 0x121c77a8d831232 0x37ce30b86090912 0x37cc47b88231b05))) (q (q (w 0x2d0c1128a4a9b07 0x215c12a8c5f19a6 0x21e433d8c270916 0x121444388ec984f) (w 0x58c47d8309184e 0x285450d4c2790f2 0x1f2432c885d0b0a 0x1344318896515be)) (q (w 0x221c48788ff0222 0x31c40e8fa88cb3 0x243408884bf138e 0x58c32c891d1256) (w 0x2bdc2fa88790612 0x1ce444946598cf6 0x196444b8895103b 0x19666138489090e)))) (q (q (q (w 0x34dc42a8487215d 0x196400e80131046 0x375443346598c12 0x42a44a888558ce2) (w 0x21d608682cf10ea 0x123a42ac2cf10a9 0x6dc322864919c2 0x12f45ae87bb0f92)) (q (w 0x4cc42a89510c62 0x249c48c810d10ea 0x2156096833f0912 0x242243ac52d0f8d) (w 0x228442a8879890e 0x4b46c1865911ee 0xaf608682bc8cb3 0x370c4018ead12a1))) (q (q (w 0xb3c15e88a114d6 0x1c0c35087bb10ce 0x112c230874714be 0x121c48c890901ba) (w 0x37480c891890ab 0x254426284871212 0x365449388550ce2 0x40c242ac65911ee)) (q (w 0xef45428a61043e 0xd7c1b082c50e36 0x221e33d825510e6 0x23f444a8b951239) (w 0x1d163188744942b 0x28543a28347142d 0x8941f985cf0aca 0xc247a9896b03c6)))))) (q (q (q (q (q (w 0x216a50bc2d3058a 0x2a9c2734a1b897e 0x1fda553c8fd0ff2 0x286c5538347208e) (w 0x1c6c20f8a1705f6 0x221c1af836105a6 0x224a17dc67b090e 0x2b7c6e743478ee2)) (q (w 0xfcc1a389a30e02 0xcac1968a15020e 0x3744f2432b8612 0x1fdc25e8306865b) (w 0x216a183c32d11fa 0x37dc37b8a5f134a 0x396c6e2884f01ba 0x216443582450c26))) (q (q (w 0xb4c17982c7060e 0xbec66d832b06b6 0xb1e33d8487110e 0x1a8415e8b2b1025) (w 0x3744d287470e06 0x121c16388271056 0x3af44bc42bd8cf6 0x1ad43598a4912fa)) (q (w 0xc8c18e844f06f2 0x327c5898c7f20f6 0xb1e06e8263020a 0xaf642a82bd0cb1) (w 0x9541b082d313c9 0x181c47480dd0cf6 0x267447542f390ae 0xc1e15e885685f7)))) (q (q (q (w 0xd7c47d830905f5 0x19ec18382551ac2 0x21541798a591122 0x427a15ec659057a) (w 0x2c3419882f3860a 0x184c33d8b0117e2 0xc1e4438aa085f7 0x23ac42b810d15f9)) (q (w 0xc1c47488ed11f6 0xd1e24288ec8657 0x121c42a82bd0656 0xcae42a82bd0656) (w 0xbca1adc487068d 0x2fc440883311cb6 0x23ec44886131602 0xbea179c67b1046))) (q (q (w 0x184c44383311706 0xcac17986f91f66 0xaf442a865904f6 0x215415e830685e7) (w 0x23a47ea88ea85f7 0x23b41798659090a 0x173a183c2bd05f6 0x9542ae85d51f5a)) (q (w 0x112c5f1856510ae 0xc14474863111d6 0x2c045f884850fea 0x208c47683071122) (w 0xaf4179864f05f6 0x196413d88550cf6 0x23ac7a088fa857b 0x23a42f384ef1802))))) (q (q (q (q (w 0x102c33d8e590c0e 0xbac6fb88910c2e 0x6ca179c0d50cf6 0x1ae4708421f843e) (w 0x353c2e742fb8dee 0x176432585650a0e 0x298c23384610322 0x181c53688e911e2)) (q (w 0x224472c85e90bda 0x297c3de82eb05f6 0x1bc437b86a10eea 0x95413d850305e6) (w 0x26e2179c0d50cf6 0x3e8c448826305f6 0xbce33d82f311de 0xfcc4488a8111f5))) (q (q (w 0x181c72c8d6111d6 0x1fd40aa88ed0916 0x383a179c67b05e6 0xbcc42b42fb930a) (w 0x112c46b42f3857a 0x21647c7885a860b 0x1ad42f089dc860f 0xcae06e907b1626)) (q (w 0xc1a205cbd30b29 0x23f2183c2f3090e 0x40622aec895172a 0x3ecc44984bd01ba) (w 0x29822aec55d1fea 0x1d4c20886bb197a 0x13446cf89651ea6 0x37480d87fb020e)))) (q (q (q (w 0x17b4531864f10e6 0x320433d827b1cb2 0x47406c83668c97 0x2aa4057806912ee) (w 0x1f1439a8a610d76 0x19a441284110f96 0x379c4c683091ea6 0x1fdc08384bd1b3e)) (q (w 0x240448288ff1206 0x121c12a84890c96 0x68c318864f10e6 0x9ec72c85ed14c6) (w 0x2552325cc810cf6 0x243c3fc8d9f0612 0x193c43984890c96 0x9ec72c85ed14c6))) (q (q (w 0x173a325cc810cf6 0x160a32cc5d51f0a 0x10e41de85c11506 0x104445481588df3) (w 0x174c2d783c50b06 0x192c09986590df2 0x3074327867b0912 0x192e640827b04aa)) (q (w 0x396432585e91f5d 0x19ec24382550aba 0x1d40c78a608abb 0xef47e9464b801e) (w 0x1dc612a85d50cb2 0xbcc183855d0579 0x1a4083811c8abb 0xf142c1841114c2)))))))) (q (q (q (q (q (q (q (w 0x196437c85d30b5e 0x17b43028c1d14da 0x3a1c78a88a50bd2 0x3744d287470d76) (w 0x95413d891d121a 0x3392208c67b090e 0x1ec03a81b31da2 0xfb41df46598912)) (q (w 0x324c2c1864b1b26 0x88c32c8a610402 0x95437c8f810ba6 0x137c309867b10e6) (w 0x25ac786464b9cb6 0x2d547d946598882 0x41c18480dd1306 0x3d843ac84e68df3))) (q (q (w 0x1be447f8893097e 0x23f4163891289cf 0x139c44a89151222 0x7f46728359111a) (w 0x2a1453081910cb2 0x173c20f83bd0b42 0x137c72d864b0baa 0x121c439855d0822)) (q (w 0xbcc183848904aa 0xbce13d867b057a 0xb6c10a80531e11 0x344070822105d2) (w 0x18c46938ea51b3a 0x112c25e901b15ae 0x406c5698d2680a7 0xc1e2c28b4281a3)))) (q (q (q (w 0x104614a80c71e7d 0x104417c8c350ff5 0x182424480d1020e 0x34633d8af70bea) (w 0x262c2b2877110b1 0x18c406888ff097a 0x182457c88290912 0x201a068c67b090e)) (q (w 0xa52208c10d186a 0x43420882f91ae6 0x344486892b114a 0x318c4148489090e) (w 0x19ec57b85f50c12 0x36742ec822081a3 0x3440964411897a 0xb4c4f9885681a3))) (q (q (w 0x18c41108309157e 0x121447684bd0cf6 0x5545c68fca89cf 0x139e27388e90916) (w 0x3442738d6111f5 0xaf4179812d0c12 0x15941f98e9a81a3 0x243c48e885b0ee2)) (q (w 0x34447584891052 0xbcc096860915f2 0x1ce448440d18cf6 0x12244938487057b) (w 0x34448c80d111ee 0x139e85f902285e7 0x24222aec8010c49 0x40d2325c0470906))))) (q (q (q (q (w 0x246232ccf01097e 0x1bfc4b1464b8c96 0xf8438e46f99c1e 0xcc285871c8dff) (w 0x276450c883d08ce 0x3eda38ec6250f42 0x98c4d082a70422 0x20063818c9c8ee3)) (q (w 0x23dc179864b129d 0x249c75b89188c97 0x192e179894f0c96 0xac1ed81091ed1) (w 0x13b4092844f089a 0x11846ff84e9023e 0x27643d586bb01ae 0x18943d487610f42))) (q (q (w 0x21566918cd8889f 0x221e79e8e550585 0xbe452583552095 0x26e417583d286ab) (w 0x235e13b872e87a7 0x25566d0883518d5 0xf4e3128a3907a5 0x1fb609687ed1e4d)) (q (w 0x21622bec24f0af9 0x1dea4b1c85b13ea 0xf140078079183e 0x120c21e89630706) (w 0x2f2471180148707 0x4b23bdc67f0662 0x37459b49859812 0x24744fa890c93bb)))) (q (q (q (w 0x2094293858293cb 0x258c33f82551bbe 0xe0e32583830906 0x28562b283751cd5) (w 0x11e41380471055 0x285e3fc89f50fed 0x258c12a8ba51bbd 0x18943d089870cfe)) (q (w 0x27d47454a1b93ca 0x2f247118a619a1a 0x298e33f8a1b0662 0x2a0602d8059055d) (w 0x298e325848314c5 0x2a0e48989f51205 0x2a0c2be87c112c5 0x2a8633f82770906))) (q (q (w 0x307c553c48312c5 0x2b4c2418a8295a7 0xf1e55083c700b2 0xfb42be89251a59) (w 0x19fc27783bf078a 0x2a144b14aa1887a 0x286a569c06300b2 0x2a844b18a1b9022)) (q (w 0x2a8629183c5075e 0x299408e80d71b1d 0xd343de87b70d76 0xd6486b82d313ca) (w 0x285c2b28f5309de 0x366c50d8ddf0afa 0x1a44b1825516d6 0x19fc1e38ad31542)))))) (q (q (q (q (q (w 0x11c24180fb087a 0x24c2d743c78906 0x29544208c1b0afa 0x258c1e2867f04aa) (w 0x298c24183c7008e 0x23ea1c1c64b0706 0x390c169861b17f6 0x183c5cd8f5313e6)) (q (w 0x40847da812d04de 0x1fd442b82551b36 0x10ec411867f02aa 0x13844088856878f) (w 0x19fc1e384e189ee 0x10ec1e483c511d6 0x19fc27043c7894e 0x129c21d83c9078a))) (q (q (w 0x307c0d28fe6894f 0x215c12a81dd09c3 0x208c1e384a702ae 0x215a1e3c64b0706) (w 0x1df20eec82303ba 0x215c7fd812d05d6 0x5543fa877b11f6 0x28f447d44a791d6)) (q (w 0xbac810877d0d3a 0x13de42088231f6a 0x2e6c5258f5313e5 0x13dc096826f0c1e) (w 0x2fea27bc8231082 0xab447d82c32042 0xd6472182d30c36 0x9bc3078b9b1ea6)))) (q (q (q (w 0x7a161c2551046 0x23ec3998bc91c46 0x28443be81a30556 0x13dc161812d05d6) (w 0x41c33f885704aa 0x77412a84e08587 0x1fd425382c310ae 0x776475815502ae)) (q (w 0x3cd43fa8b6b10ad 0x1aec411864b0cfe 0x4b447586250f56 0x19fc1e381dd1842) (w 0x7761c188230c96 0x77447489f511d5 0x1d8487542c38706 0x281451443838f52))) (q (q (w 0x129e68d812c878f 0xa221c1c3830c49 0x2da412141f183e2 0x43ac47d42438cea) (w 0x1ea44c387610486 0x208c42b86250f42 0x90e16188ed0c96 0xf7421787250aed)) (q (w 0xc841948a28885f 0x13de03a8f7689c3 0x2fea2bbcb4b0c41 0x2172282cc070a0a) (w 0x20d4505457d8676 0x183c47f82ef10ba 0x15f451947258c1a 0x20bc62e80630f2a))))) (q (q (q (q (w 0x2e3c42e406384de 0x18e137848d00c6 0x1d414880b90f29 0x93c2508179104a) (w 0x1c9414a424f85ee 0x123613780b9121e 0x18e031824f10b9 0x1e5402c8a8510b9)) (q (w 0x93e15689af091a 0x221c1aa8a0b0a09 0xbc466d84d110ba 0x243c127812d105e) (w 0x18e09680630c3a 0x20bc525884110b9 0x1e5427b885c849f 0x221c50542ad9466))) (q (q (w 0xab447f82ef10ba 0xab6417861d121e 0x24ec5cd8725121d 0xab41aac85d04de) (w 0x26bc1aa42ad849e 0xe0c031824f055a 0x90c161864b05e6 0x311c6ed4063825a)) (q (w 0x15f4127c35913e6 0xcc4770882d180a 0x9bc417892b0c36 0x56422085d2855b) (w 0x336c17c867502c6 0x5a4525822305e2 0x5a4525819d10d6 0x24741f98db082c7)))) (q (q (q (w 0x212c7a982af01f6 0xb4c17b8163180a 0x24720b1c2ad04de 0x123652683558e72) (w 0xab227bc2ef1239 0xab632582c3091a 0x20b46028b83049d 0xab430d83310cea)) (q (w 0xb0c325806302c6 0x18e096826f0486 0x243c0b1c3f31ab5 0x93e12283588487) (w 0x33c28883e106f5 0x36f404d8df4819f 0x122c44b8e3d08d6 0x222c59c867d0ce2))) (q (q (w 0xa2414282e104c2 0xf2427f8615018e 0x121c2398ab9078a 0x60409689a51126) (w 0x13fc30280c702de 0x269444942ad912a 0x276415682c908e6 0x34143e587c30d42)) (q (w 0x225c45286311fe6 0x299c33e86711142 0x26f444a8615018e 0x7142e38aba855b) (w 0x11cc1f680430776 0x13fc30282c90a32 0xa1c44943e1937a 0x2242246c12d018e))))))) (q (q (q (q (q (q (w 0xb842468505890e 0x4b40b782ad1116 0x16b2156c3e10302 0x16021f0c67b0ce2) (w 0x181416485190716 0x362a246c18b09fe 0x1122becf6d1392 0x16041c885190312)) (q (w 0x6ac37983c51572 0x6bc29f853d03a2 0x37c3f7418989fe 0xab44fe812d01ea) (w 0x19f427a84f120c2 0x224c24484ff0c0a 0x26f44278897090a 0x3d433c8b3881eb))) (q (q (w 0x4b207ac615112e 0x14640c081ab960a 0x181433d85bf1116 0x26f427f80f51b7a) (w 0x386434c89fc835f 0x35d445242ad89fe 0x222c39e8671134e 0x2d3c44a8b05134a)) (q (w 0x6bc83082ad025a 0x16143028893137a 0x141427f80f51b7a 0x1a7453640f5909e) (w 0x342c7d185c31f4e 0x40ec6e041af89fe 0x289452645bf835a 0x4b458284ff108a)))) (q (q (q (w 0x18fc00f4699851e 0x269c6ba88fc8c7f 0xe3e1c788588d3b 0x148614180cb0a41) (w 0x214c2908b2f0de1 0xa32392c2e10a06 0x51400f477b9bba 0x1ecc236863b1b12)) (q (w 0x74427f86050c2a 0x516147848d03aa 0xf2428f82610e49 0x216c1cc8bcf0262) (w 0x1cbc0248dc10756 0x12340e881e5028a 0x181430a877b0916 0x36f4271828f025a))) (q (q (w 0x37d2098c69909fe 0x34ca0f2c63b08b2 0x296c56c818b0186 0xe0451382c90afe) (w 0x36247fc81e5003e 0x9dc14784ff0c0a 0xeae2c0804483cb 0x396222ccb4109d1)) (q (w 0xcfc27186990d06 0x22e439781e50c0a 0x1a6416784ff0262 0x79658289088263) (w 0x2c6c1a585db13d1 0x5bc2b287cf05c2 0xa3c09682c90306 0x219c098838d144e))))) (q (q (q (q (w 0x1a641c682c90306 0x17c053448d8262 0x150c0d48c43091a 0xb240c180390de6) (w 0xf14171838d07ca 0x138c27f86050c2a 0x4c40078699067e 0x39d4582838e80bf)) (q (w 0x17c55c8cf70076 0x4434c860509fe 0xa3c0968131001e 0x17e7fc8ad88077) (w 0x121c7ef81ab10b1 0xa3c30281310076 0x13fc302877a8077 0xee01d80f4814f))) (q (q (w 0x13fc6de81af10a1 0x4c607a8c810076 0x6ae24380a710a1 0x18143bd81872009) (w 0x35d445f885109fe 0x22b4587873d134e 0x1614147812d0356 0x22bc16784ff1b7a)) (q (w 0x61e01d80f50262 0x370456181450799 0x13fc1f08bcf078a 0x5164de8671059e) (w 0x8945d985bf0de5 0x121c0a281a90b52 0x6ae19588fc828b 0x6ac42c8d5d1725)))) (q (q (q (w 0xfb41cc82c902de 0x2ecc13080fb0aca 0x30bc84e80450756 0x181430a81d10352) (w 0x36f40a2828f025a 0x269c6ba41ab89fe 0x1d6434e8a9a8657 0x50c3f684e913b6)) (q (w 0x2f4159835307e6 0x180c22480c3018a 0x122c1c483cd04ee 0x138c14786050c2a) (w 0x36f44de86710b0a 0x2ae40ea846d09fe 0x2f3c1e28dc10756 0x18140a281ab07c2))) (q (q (w 0xec27f8dbd051e 0x26f43388131059e 0x3a7a01dc18701ea 0x266202ec2cf00ba) (w 0x8040c583c5001e 0x185451382c91572 0xea05ec4ff0c0a 0x3d4098818700ba)) (q (w 0x26f433e885c8077 0x30e2ed8d8a80bb 0x1fc4062c2e11355 0x13c442c899501be) (w 0xfc00889bd09ea 0xf141e783911eca 0x12142448f73017a 0x2d8c29e828f025a)))))) (q (q (q (q (q (w 0x13fc30a853f035a 0x3dca02ec05d10ba 0x26540794131882a 0x9844de84f509e2) (w 0x44236845b1bea 0xeac5ab8f6503aa 0x38f40d483c5079e 0x13fc30286150a86)) (q (w 0xa3c05e803f025a 0xeaa008c489090a 0x2f3c0e8804507da 0x181424480bd0022) (w 0x17442e828f09fe 0xfe26a8e5c8023 0x18140088bff10b9 0x4642d80f50076))) (q (q (w 0x22b44578e050fe1 0x21743028bae808b 0x96a008c03b0022 0xb3c0538e9f1172) (w 0x3d40088f4d035e 0x39d2008c60509fe 0x10541dc8e8d21ba 0x1854447853f1f5e)) (q (w 0x3d9a01dc1a5059e 0x10ca02ec5ff1762 0x17412f8bb5072e 0xf140d282cf1ea2) (w 0x30bc7b3865b0b5a 0x1f04341405d8bfe 0x1fb408e40a7859e 0xfcc27487650d76)))) (q (q (q (w 0x24ac5f387fa817b 0x4fc09680bd121e 0x7fc0fe817906a6 0x1a41b980a71762) (w 0x3c940de81c314f6 0x121c0d2865b00ba 0x3ec72c84890c2a 0x17fc7b38309051a)) (q (w 0x2d6c053405d8076 0xee473a81c303ee 0xec2ff805d14ae 0x6941678e590912) (w 0x1742f4803a80bb 0x17b46ee8e788077 0x17fc3bd405d8bd2 0x185432d80a78562))) (q (q (w 0x29a05ece59034a 0x2442053c1a50c2a 0x39f447540f39b7e 0x1a0c242821b1156) (w 0x18540d282cf1ea2 0xec02e8e59017a 0x4fc87a40f58022 0x39d402c80a52026)) (q (w 0x2ed44658bb1031e 0x40b430a81a51ea2 0x396427a80a7059e 0x17fc73c803b00ba) (w 0x159c318857c814b 0xc240528919123a 0xec02e8229014e 0x3cc48040a5825a))))) (q (q (q (q (w 0x22ac052c485014a 0x18547a8868301ea 0x223c72c81a5059e 0x2f40538225179e) (w 0x3ce008803b00ba 0x2ec40ff83530151 0x63c162879681eb 0x404c05c80f503c6)) (q (w 0x6f40e1805900fa 0x69416780f31e4a 0x2bd420d8d551cb2 0x2f3c44785ff1cf2) (w 0x17405e80a7044a 0x1a0a05ec0110076 0x39641678f51014a 0x18540d2803b00ba))) (q (q (w 0x45405c8a451156 0x18540d28e591ea2 0x17405382cf205a 0x23ea052c0650076) (w 0x22ac47488eb1f4a 0xd4054813d1d1e 0xd427a8682806b 0x3d43e0818f052a)) (q (w 0x6f4847836f0172 0x69416780a51e4a 0x3ec2fe80a71cb2 0x1bcc20b840d078a) (w 0xd6032803b00ba 0x39d40de824900f9 0x125435a407d834a 0x22ac0b782e10246)))) (q (q (q (w 0x1f40fb81c300d2 0x2e44096803b034a 0x34d45da836f0172 0x17dc07d80351b86) (w 0x3c2c4c78d8d00ca 0x17405e8a570a7e 0x4430a81a50076 0x6844e54035859e)) (q (w 0x17628288928077 0x2be203ec7391129 0x1f402e40a58ce2 0xd47cd8035112e) (w 0x18cc25a898a806b 0x29e17286de80fb 0xa0a054c48910ad 0xd405440bd8186))) (q (q (w 0x3ce0aa81c88187 0x2fd207acb790529 0x1a5c639413d865e 0x50e5928858827f) (w 0x37439e85b30655 0x18c425e844b161e 0x61e01a8b24828b 0x216c0c3873910b1)) (q (w 0x261c5644187806a 0x21720d4c56712de 0xd601a80c3030e 0x24ac17089ab121d) (w 0x29b2061c0351cb6 0x296412a85e90bda 0xd442e80c31162 0x170c53640c3912e))))))))) (q (q (q (q (q (q (q (q (w 0x3b9a0c3c1a50a7e 0x40b452b8a450172 0x3d5429a826f0b86 0x1f1455484808357) (w 0x5941d684d10732 0xdcc05c8a87121e 0x61c0d581c300b2 0x14d44738f5501f6)) (q (w 0x1824137882f034a 0x22c472d892b0c2a 0x4b442e8c630cf6 0x30e01a88970186) (w 0x61e25584a30029 0x21ac0d28489186d 0x2be42f485ed108a 0x148c60980350cf2))) (q (q (w 0x38143f541ad806a 0x23a47d288511efe 0x2f7c42d80fb0912 0x2ebc24485e91bba) (w 0xd424281ad022e 0x215a08bc6150186 0x45c24490251486 0x30a08bc0c30c2a)) (q (w 0x30e08b88910912 0x2c7208bc59d1aa1 0x25ec4d387bb1106 0x112c22f873d14be) (w 0x409a0d6c4bd0c62 0xde475281010216 0x112c57781ad1b3a 0x222c44884871126)))) (q (q (q (w 0x4b2080c4bd05e6 0x2c1433681ad95ee 0x18542918101114a 0xbcc44580111132) (w 0x225406180350b62 0x39d2080c5051126 0x39e41dc824b1f82 0x17b42a18a6d186e)) (q (w 0x18540d28e590bd2 0xd40808c630022 0x7562d880d0835f 0x21640ea8b0510a1) (w 0x6bc0808c63025a 0x6be57c80350c0e 0x3bc32e8bb50319 0x138c245418d84de))) (q (q (w 0x22b210dc0c303fb 0x22bc06182258e72 0x92601a81af0cf6 0x92212dc4030b29) (w 0x6bc33d88ab090e 0x117410d4249806a 0xed40b28a868437 0x70c02c901301d2)) (q (w 0x3d5441588e90356 0x182413788e70a6a 0x19ec0618615025a 0x4040d28035035e) (w 0x86c12480c3144a 0x2894124421b90b6 0x45a146c0c304bf 0x6347518cad02f2))))) (q (q (q (q (w 0x30c27180110916 0x9bc5ef81af0cf6 0xd430a86090202 0x12f41248ec10fea) (w 0x4b4318821b0186 0xfcc7604117851a 0x18c4124866d0186 0x32220c6c035035e)) (q (w 0x326c10dc7f701d6 0x309437d8309018e 0x4094521895d0cba 0x9bc336867b0186) (w 0xd40d78615031a 0x92608b8101090e 0x42a43b180eb0ff1 0xace07d80c70172))) (q (q (w 0xb4c57d90790f75 0x3832162c26f052a 0x31c159906307e6 0x3d2159c26f058a) (w 0x9bc6278bf50436 0x47207ac7f7104e 0x1ac4000804f01c6 0x12041fd86e3092e)) (q (w 0x1f143598aa91dae 0xaac4b08bad205e 0x26346f380f50612 0x24144628901097a) (w 0x92407d82b311fa 0x9ec2438631031a 0x40406180110a46 0x45c01a81af0cda)))) (q (q (q (w 0x44146812c8023 0x182412f812c8023 0x2934008c0c30022 0x38e01a81af0cda) (w 0x429c1dc81651f51 0xfcc53d81c32032 0x24746d988e70356 0x1174582848b025a)) (q (w 0x18ac43581a501c6 0x19b40088843117e 0x138c08081af0cf6 0x4630a80350186) (w 0x23ec24487391255 0x121c4864035923a 0x160a01ac0350187 0x3a414c40e38406))) (q (q (w 0xd447d40f584e6 0x40625a9040806b 0x159c4b789871511 0x4b40778d3e822f) (w 0xe2c7308e8482cb 0x182427f85190592 0x6ae61a87f0831b 0x6be30f87391381)) (q (w 0x31cc36f83110325 0x23da0c9c29d111a 0xaf472d8249890e 0x2dea146ce5b04bf) (w 0x8ce172828d0466 0x3c4a146c30b1b01 0xa744468f2118ea 0x1aec0918bb7212a)))))) (q (q (q (q (q (w 0x1d644bd87650e06 0xace086828d0326 0xacc1888f5d1d11 0x25ec0919095176e) (w 0x1d943ac87030d76 0xa3414e888d0326 0xc4c0084193821a 0x121c39c89048567)) (q (w 0x44291819311e6 0x6bc72d825f0466 0x84446c4193806a 0xa9c09190951d96) (w 0x25ec5f989a308f2 0x1d943ac87030d76 0x17a409682631cda 0x4340c980a51052))) (q (q (w 0xd414e888d0c2a 0xab20c9c0110a46 0x6be31584ff20c2 0xf1a119c2290b71) (w 0x3b145d9425f939a 0xaf629b8034855b 0xb1672d8db70069 0x882195c5a51c41)) (q (w 0x2af21a9c4c5064e 0x3f321c6cb85198a 0x2c84164438f89f2 0x261c5e58cb48593) (w 0x2fac57343918ace 0x1e2c1b743ab897a 0x35c5b64187830e 0xf1e1738cf8876b)))) (q (q (q (w 0x22ba1f0c01520b5 0xf1e31887f9078e 0xf9645782e70ff1 0x128c10bc01b042d) (w 0x85a1f9c4ab0f16 0x29fc5ab4217803e 0x48a1fdc4ff0312 0x3f244d64403820a)) (q (w 0x1f143818aa90552 0x43418a89450f96 0x20043e5440d8022 0x43418a8945081a) (w 0x18245d7440d8022 0xb2220bc48b025a 0x103402242c989fe 0x37d41458995078e))) (q (q (w 0xb2400b809b08b6 0x4c42c283c905c6 0x18c45b9818907f6 0x13d42788035035e) (w 0x122c20b89bd17fe 0x1824008829d0c2a 0x18c42064045825a 0x18540d78af68137)) (q (w 0x4c6244885d025a 0x14fc1cc819105fd 0xc5404d858518a6 0x243c0988845006a) (w 0x11424488ff1162 0x11627f80110c2a 0x1dfc37083771675 0x133426385b10aa2))))) (q (q (q (q (w 0x193c318829b0d06 0x26e225829d111a 0x4c61bb8b311361 0x125c77980db0925) (w 0x27bc64a82a900aa 0x1ec43db87031b22 0x4c44d8810d0f7a 0x248c29184cf0896)) (q (w 0x31c7fb4131924e 0xa941698261052a 0x1d4c3d8870317d2 0x4b409889651d4e) (w 0x100a098c927021a 0x2b7c4d68d6d009e 0x1bf43808d690d72 0x4c42ed8633054a))) (q (q (w 0x112c08689230a46 0x26c01a8e5b0626 0x247c42e80bb15ee 0x187c49188b1121e) (w 0x182400886150a46 0x215a04dc045025a 0x25943a9870303b6 0x218451440bb821a)) (q (w 0x133426388651ef6 0x35a43e58631062a 0x1bf43818035130e 0x2a8c42b81db17fe) (w 0x182414e888d11ee 0x122405d88f3025a 0x4b43048baf0022 0x3ba424488eb0232)))) (q (q (q (w 0x11685180450136 0x11204dc48711d9 0x20a415e404586b6 0x114008809b11fe) (w 0x2be205dc90f025a 0x11405d867d0c12 0x3fd401a4045825a 0x4c677287e08177)) (q (w 0x6ba0c4c01b07c1 0x4b457b8181031a 0x21e447b418d8c2a 0x121c6a688ea835f) (w 0x23f2145c0450022 0xd4145829b9a9a 0x6bc02280111cb6 0x6be30f82f31382))) (q (q (w 0x6bc00888c70325 0xb1448c41af808a 0x64a0d7c045035e 0x22bc022828b8756) (w 0x6be00882f3035e 0xc7c192858d1a21 0x379c208898b139e 0x4340c984bd0c62)) (q (w 0x6bc008829d111a 0xd4c00842bd808a 0x23aa162c0450c62 0x7f402242c9890e) (w 0x1f62171c2bd0592 0xec21583b916ea 0xb4c5bc8aff0342 0x327a01dc5b1059e))))))) (q (q (q (q (q (q (w 0x8743cb80c70626 0x69c53d83a909ba 0xec4af8a310e5e 0x23f445789110ace) (w 0xb24022801105c6 0x6bc2d8818d057a 0x18241628035014a 0x27bc63e403b825a)) (q (w 0x1edc21284210d76 0x159c3268aff0f7a 0x24443fc83e501ae 0x29401d88fd122a) (w 0x18240c682c5006a 0x1140d785b1025a 0xaf442d82bd0592 0x33406d8eda8077))) (q (q (w 0x63616488fc808b 0x18fa0d7cb950069 0x2c1447e421d84f2 0x84402681d684f3) (w 0x1c0c35d89a10242 0x2e9c17482db0ea6 0x37422582bf08fe 0x243c49188ff021a)) (q (w 0x40ac23e42bd84c6 0x2dc405289c0857f 0x18c432182e1006a 0x25f45e886ef15c2) (w 0x13e415287210dfa 0x150c34a83a30bd2 0x11fc23e83990802 0x223430a85230c3e)))) (q (q (q (w 0x64401d8263053a 0x75a01ac011021a 0xa146fb817105b6 0x203c10886d117a2) (w 0x1d4c38186a11346 0xa744468523006a 0x44086803b04c6 0x35d41c786ee83af)) (q (w 0x2b7c3e481930c62 0x148c15e89ad0e96 0xec243848904c6 0x15643a542bd8022) (w 0xaf402a803503ae 0xec13d8011053a 0x5bc45487d8806b 0x1d6c0ebcb611e96))) (q (q (w 0x1d1c4ec82f30d42 0x2c1406e8461115e 0x4448788fd10b6 0xaf601d84870912) (w 0x64a162c9d91b91 0x1bf416288ff097a 0x43401a82a71032 0x4401d8263057a)) (q (w 0x75a01ac4870912 0x1ef43dd86a10ec2 0x2c1445782f31362 0x4448788fd10b6) (w 0x176424384890076 0xa2c47f41d7806a 0x4401a81d70896 0xab201ac4870912))))) (q (q (q (q (w 0x1c0c55482a70322 0x12f46ba87cb0f8a 0x24046e381930b0a 0x122401d826311fe) (w 0x440868035090e 0x6ba0c9c03b1f1e 0x2c1430288af014a 0xec0c988fd1222)) (q (w 0xd601a84870022 0x358a052c2b709d9 0x25f4008803b04c6 0xacc01d8e730e16) (w 0x64e0c88e968077 0x2dba0d7c03511d5 0xab608281d78626 0xace32389d11bed))) (q (q (w 0x23b4008828b035d 0xbac159428b806a 0x2bf405d42b381aa 0xec455848511d2) (w 0x215c00881af021a 0x2b82008c28b006a 0x191a01ac0d505d6 0x142201dc2e91efa)) (q (w 0x37455886b51492 0x23ac4778f9305c2 0x3e6447988e91156 0x12142d882f30912) (w 0x19bc3098af7025a 0x23bc7ff88ea8177 0x4447888f31f46 0x23dc337848511d2)))) (q (q (q (w 0x2bf445540bb8176 0x23a44758b05021a 0x4b405d8891090a 0x1224337861315ee) (w 0x392c4d48cb08177 0x16c41798f94835f 0x121447488eb0896 0x23a2145c0bb11f6)) (q (w 0x76a15bc8fb1f3e 0x224409680dd1482 0x19f44778fa318be 0x23ac47482b71156) (w 0x1fd20edc0bb090a 0x159c0ef83b502aa 0xadc455867d03b6 0x112c318828b11ee))) (q (q (w 0x23c424288eb11d2 0x2ee05d88fb0022 0x109431b41db8912 0x15244d889b70f62) (w 0x18c427d85870ace 0x4b20efc63113a6 0xe34096428b85f2 0x3541759044856f)) (q (w 0x2a439c885c857b 0xbdc14940a98286 0x2a442d4143830a 0x18c426289ce8153) (w 0x26a468742c58b0e 0x17644e741df83be 0x12f408690c485c7 0xd4e75b885a85f3)))))) (q (q (q (q (q (w 0x130c39b81e10e59 0x13a42768c8b1932 0x41409190b1212a 0x261c4ec87ab0d76) (w 0x18943d487610f42 0x2a475b886883c3 0x1914283883a86b7 0x112c4c389d902be)) (q (w 0x176c61e82a6871b 0x43c7098031071a 0x1c0c1778357134a 0x25ec3d089d90f56) (w 0x722087c6250f3e 0x65c6cb41c98c36 0x2a9c42b438d832a 0x119a1c7c0a910d2))) (q (q (w 0xd4c43443a38a16 0x120c42e40a98152 0x275c73340a98152 0x118c5c943539c72) (w 0x1eac35085df0bba 0xeae06e87a113b2 0xee62b58c4b0a1d 0x39121e3c5851689)) (q (w 0x3bc09643c98626 0xf862b98c5681df 0x1ad21fdcbed0259 0x4b2200c2e10d36) (w 0x15b457f440398c2 0x9cc096440d884a 0x105e3198abe84e7 0x3b8a20dc79d0259)))) (q (q (q (w 0x3e2c1a58d8b03ce 0x1ef459f443385be 0x1b0409c445b8e8e 0xbf4096446388b6) (w 0x5e60bc812c85fb 0x4b2149c2930259 0x25740964297852e 0xa5614a812c88db)) (q (w 0x4b2178c2f10259 0xa6409642f785ee 0xa46148812c8533 0x4b223cc6410259) (w 0x39409640eb81d6 0x3a6074812c81cb 0x4b2078c0f10259 0x183c096448d8c12))) (q (q (w 0x128e306812c892b 0x4b20bfc17f0259 0x9c4096426f84de 0xbd617a812c84e3) (w 0x4b20c0c1810259 0x9ec0c54185830a 0x63e13d818e8317 0x4b2180c27b0601)) (q (w 0x2d4c09644a18942 0x13c653e812c8957 0x4b227acb790259 0x311409644f998c6) (w 0x141e5c8812c8a0b 0x4b2284ca870259 0x305c096450b979a 0x14d660c812c8a3f))))) (q (q (q (q (w 0x4b22a8ca450259 0x34f40964559995a 0x15f6627812c8ad7 0x4b22bfce3b0259) (w 0x9ec73845839bc6 0x169673f812c8b3b 0x4b22d6ced90259 0x20a409645b39a8e)) (q (w 0x3de13d80f68b73 0x4b22dfcffb0259 0x2f6c09645c39e72 0x17a67d8812c8bbf) (w 0x4b2304c27b1dbd 0x3dd4096433b8676 0x183e761812c8c1b 0x4b230acf3d0259))) (q (q (w 0x3924096462b9d02 0x18de798812c8c67 0x4b231fcbc50259 0x3f5c09646419462) (w 0x19765d5812c8c87 0x4162337d0ab0259 0x9ec7e8469984f6 0x1ac671f812c8d3b)) (q (w 0x4b2371ca330259 0x166c09646fb905a 0x9ee13d884c8b37 0x4b229cc5390259) (w 0x1e3409647258eae 0x1dee7ab812c8eaf 0x4b2147c28f0259 0x17ac096477d9746)))) (q (q (q (w 0x1dfe443812c8bd7 0x4b23c5c9550259 0x3d4096478d9d0a 0xe1e1c3812c81eb) (w 0x4b210dc21b0259 0xe44096479794f2 0x4b60a1812c8723 0x50e1bc8a751c81)) (q (w 0x1e7601580291715 0x22543e0c105153d 0x4448147cf9236 0x4440eb47e19216) (w 0x246c51b895283af 0x1fb606b87ce8fd7 0xb0a400c4ff19d9 0x2fe45fa89130a9a))) (q (q (w 0x20ac169834f1c62 0x187c3f6826f01ae 0x55450b88fd01be 0x24442b382c2869f) (w 0x35c41e885b0c2a 0x23f406f861f0fda 0xd3e1a78155142e 0x1dfc488878b15d1)) (q (w 0x97a3bfc9191056 0x159c7978d490b1e 0x269c3d089870c62 0x97e3d387930f3e) (w 0x134e26984cb09c1 0x97e2a78d6904bd 0x23f444a80dd0f81 0x246426581f289c3)))))))) (q (q (q (q (q (q (w 0x17846ac8a170c6e 0x194c4b082a5080e 0x22544648915067e 0x261c4ec87ab0e06) (w 0x18943cf89a70f42 0x18ac4f2863111fa 0xc9c415834f09c2 0x138431589e5112a)) (q (w 0x2254082882b069e 0x3ae414441f390b6 0x1eac35087a101c2 0x7cc79b885a89c3) (w 0x163e47e80df142e 0x1a844ec879d0f7d 0x18ae3d587a10d76 0x18de31288fd01c2))) (q (q (w 0x19fc329ca6b10b5 0x7cc1a7882b1232 0x1e7647e80df142e 0x119c230844d0f5d) (w 0x52a3d7c0dd15e2 0x18943cf89a70b1a 0x1ebc47e414b8f3a 0x1e844c389d90c6e)) (q (w 0x27940a5879d0c4a 0x1eac35d811f0b1e 0x52e47e80dd0c4a 0x216a2c6c0d7153d) (w 0x216a2c7c5b10efe 0x163c4f246378c2a 0x163e0f9814b0a0a 0x27923bfc54f15d1)))) (q (q (q (w 0x163450b877f0392 0x7cc2d888fd1056 0x7262c780fb069e 0x163450b828b0c6d) (w 0x163c07d81c91222 0x52e0f988fd0296 0x18cc06f8653142d 0x7cc0a589190cfe)) (q (w 0x52e41588fd069e 0x88c33741c983ba 0x31c24a8c1b150a 0x47c6fd88eb00d2) (w 0x95433f882b0246 0x5543fc81051c4a 0x72444a89190296 0xccc57d891c83bb))) (q (q (w 0x1e8435089871596 0xd8416986250f56 0x225433f81dd06be 0x216c48c82550392) (w 0x129425682168393 0x27604e854483bb 0x28a20f9c2d30531 0xddc08b434f999e)) (q (w 0x159c4c38d491452 0x163e61785aa8b1b 0x16ae13882f50531 0x1472319ca0f1539) (w 0xb6405346378a6a 0xba40b88772814f 0x126c1f3881a8ca7 0x338c5dd846487cf))))) (q (q (q (q (w 0x19be2ec8ec088cb 0x2f652489870179 0x23f23b9c64b1175 0x24141e4479d9fea) (w 0x17942fa82968f5f 0x20f4647871c8bcb 0x261c6a145f593b2 0x1efe50b88048e3b)) (q (w 0x33923e0c3811a81 0x23a3f6c2550cea 0x60428d403d807a 0x93e33a824e811f) (w 0x204648d81db10b5 0x38a41ac81791015 0x209612a86751c62 0x287428880cb1985))) (q (q (w 0x13ec2a58b930a1e 0x1014051482984c6 0x1c9c11c8d651ae2 0x2bc34986970dd2) (w 0x1ec03a87d90ec6 0x5cc0df806900f2 0x2094414816f02e2 0x6440ca819711d6)) (q (w 0x25bc3ba8eb51376 0x1e843cf86a10d5a 0x152c27d86230f56 0x95444a88c91056) (w 0x244c2d08585115e 0x3492051c9190b32 0x31c68684a508aa 0x23ac54f88fd049a)))) (q (q (q (w 0x554082890f03c2 0x2b2c1ae89b90ff2 0x245438186a11c56 0x98c48c86751192) (w 0x78a057ce1d112a 0x2444057816111ea 0x167c2cc85a10146 0x246445782551056)) (q (w 0x202c3b0842c8147 0x15ec20f890f0f52 0x173c2e981c90c4a 0x2be48c867504aa) (w 0x202c33384b31b09 0x31c3e741618cea 0x5840bc82f70522 0x246430f81c9121e))) (q (q (w 0x186428f853c82c3 0x23ac10183b702f2 0x174c5a184a11226 0x24440b0854b0b9e) (w 0x246433a8255015e 0x174c20f84ea815f 0x1d8471586670966 0x18943d587a90e06)) (q (w 0x72448780af04c6 0x22bc33a82550146 0x28e42d88951232 0x2efc057c3d30ff1) (w 0x1e9441c41619056 0x1fb419d81610b42 0x28c198861b10b6 0x246445786751056)))))) (q (q (q (q (q (w 0x28c068891a8147 0x191a051c919115e 0x1a6a068c2830bb6 0x277c578416185d6) (w 0x149c34c8df082e7 0xe144f890bd1ea6 0x21f41d7423984aa 0x10c487343b7878a)) (q (w 0x115c0c4859d06e2 0x2252202c385217a 0x12ba216c107020a 0x107c46144af81de) (w 0x199e75b80a28b3b 0x16c431287a120d6 0x2934054818102de 0x146a2cec45d0b3a))) (q (q (w 0x2a41de859d1cde 0x11540c4459d870a 0x68c44b418988ae 0x149c0b787951432) (w 0x22c412a8a85038a 0x12943fd469ba0fa 0x1ab606380d51a4a 0x3c7c1de83850d36)) (q (w 0x10c40c4859d0c4a 0x23a393c4830872 0xe1439381811cde 0x12bc3fd4727877a) (w 0x120c2ce885c895f 0x12940738d248f9f 0x95473190228fdb 0xe14356907d1162)))) (q (q (q (w 0x20963d586a10906 0x6040478dab01e9 0x18943d08987104a 0x1fec1de83850c16) (w 0x3c7c3e787270fda 0x10e421881890b3a 0x1d434d459d8906 0x1fb469280ed0f2a)) (q (w 0xe1431286ad094a 0x3664323469b8906 0x26e481185db02de 0x261c34d87fb05d6) (w 0x18943d587a10d42 0x2d7a323c483070a 0x19c45881c30452 0x1e5403a83bf0c1a))) (q (q (w 0x42f469285c301d2 0x193234dc483070a 0x261c34d847103e6 0x18943d587a10e2a) (w 0x23c2b2859d0c16 0x60455285ff070a 0x120c32384af0c8e 0xe14077860e83e7)) (q (w 0xf3403a9002895f 0x34942e180e9079b 0x340478f84af1ed6 0x16741c290bd0302) (w 0x174a257c1f30906 0x170e45882550cea 0x18943d089871d52 0x15940b9892b0b3e))))) (q (q (q (w 0xe14680851b1e3e 0x120c25781f30b3a 0x1e8483585c28c1f 0x12bc2ce859f0c4a) (w 0x170e307816f0906 0x5cc2b289490ba1 0x25ec4d388b104aa 0x18943d0879f20d6)) (q (w 0x120c257890f1256 0x170c307859d02de 0x95433a824c8b87 0x1a6e17090288c8f) (w 0x25ec4d38ef70e51 0x1e7c18f810d0a4a 0x20e43128deb112e 0x43944958585040e))) (q (w 0x22c412a86470ba2 0x15e42f885ff0d36 0x3c7c1ec87c110fa 0x12bc307816f0b86) (w 0x23342ce860b03e6 0x7ce241890f1246 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1918659562391637983241),(2,32040223829836485148057604),(3,108505150873358752861700110),(6,1805979735667294212),(8,2040039),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496881),(26,391847256133115933),(29,14020912671778255814701),(30,918828893057712269),(31,9445881510652964200638),(33,73752924623208216073109653),(34,6896281738756178232941160849121286),(35,1013426477881122937),(40,886458763716739102561779728391),(41,38387305919405101037404213),(46,136901412159542),(47,5172618633494262933140270453457058),(49,869295341517537332),(57,8523332621290379026567),(59,8301940153461960220805),(62,59380138205271),(66,77077913371533009093001388),(67,193521630584909),(70,42374010715946587046437488984683856004),(71,1062975419295539252),(72,547233879010451197975512285317),(73,9408663730893022838934),(77,136904231788640),(78,1117003218238382200),(81,140195249438784),(82,53331682836500),(83,1842030526073380910),(84,14295834792),(87,85770027843637),(88,4685981958111746310204),(89,20106683061891809326378490376329805843),(90,38093843182739435180031860022050821613761566253062),(91,15237379929192538488851),(93,136904298791081),(94,15385070981971676930068),(96,66526292647989),(97,1144051208039678036),(98,69824827367477),(103,7221340040619295027379512805720073),(104,14020912664082144206868),(111,5704687645),(113,130307430383805),(114,86321663205428),(116,117107988783156),(117,86321663090740),(119,117108525670452),(120,117107988668468),(121,631423777828900811304695251101),(122,9002970478055991173172),(123,116558702747701),(124,17047486687),(126,218257487486980),(128,1540284404982276118),(135,36573326849135702314508310),(137,257522661627167870578587910151),(139,1878063174000615492),(140,136904298725440),(150,9003042538399747907636),(151,9224371956933029240979),(152,8855337954478413062225),(158,1040437629077045423),(159,7139687986974379765158985110437892),(160,1697904891965546503),(161,102770058316503180099354629),(162,4685981954812272091189),(165,1013426477343907926),(166,1288056434617171990),(174,1540353673946349590),(175,1878068120661958733),(176,229251731398676),(177,17046642785),(178,959372834509135924),(179,1148522920622260345),(182,60819442221795472521859221434713882694),(185,8523817068),(186,1315079681447600132),(187,1315106069726666756),(188,95119098552372),(191,92919806599220),(192,125905424130100),(194,125905692565556),(195,68010231742054406217244806),(196,117112150016204),(197,774711505958502453),(198,16710811732),(199,1026915284114505781),(201,1148550411634393127),(204,32039153918684608174850087),(205,4464571480832150511636),(212,15385093521413042044964),(213,7084252333680798203926),(214,140754200477748),(215,4685981958111746572348),(216,13245334264205454123073),(217,1035927981531652230),(219,4685896380920115945494),(228,1013416027151532118),(229,18611342099260499994968268333807779889),(230,1824030971037630470),(231,1769972931565568044),(233,1098995419952996404),(234,16712081601),(235,47833118335029),(237,16711950505),(238,1080985420899664029),(239,314470926044064373018454573122),(240,36574138591449935994437687),(241,102266259734690),(242,1080980466318188597),(248,11363685274753373151252),(249,596756317797985071855907577952),(254,14228717665),(262,4949474988141426546028659145416852),(263,20106845328597185765002808552726216769),(265,14093884496541143916583),(267,131956026753228),(269,7822090597270244720668),(270,74357940935334443680751763),(271,1035932929870848134),(272,572024229395677246),(274,954868680629084224),(280,1783634381123362862),(281,13577600837514064396368),(283,15089724909611687182352),(284,334877896688775691087243643080797364330549),(289,139653010104406),(292,136905305530480),(294,9445818459157327061168),(295,9408924951217691918511),(296,72845197002109745213046920),(300,572019281996030039),(301,33854018585800178959499308),(302,9408924972109620846768),(303,69293656063182660708832301237662138421),(307,47832312872979),(310,102769025226775806978719749),(311,12282388532),(312,12550823988),(313,12013690932),(316,116554004439093),(317,1711473419705212981),(319,18135842874291025357209612),(323,382838957232390164),(325,106115556941876),(326,35738087776278),(327,127008962437172),(328,103365100077108),(329,1098981675118133300),(330,1098981675118002228),(331,1098976176620339252),(332,9002857882567748780084),(333,7821991497737477562423),(336,1022571721747150195295640870967),(342,4362526773),(343,104465886920854),(345,549498531858522141),(347,77380661164097658315481140),(350,30240126771222),(351,6936836650514047664979981656702980),(352,262462330902642123870004674578),(353,1013416031312355440),(354,69826572509281),(355,32040334703977153335582773),(356,16711852118),(357,1130507421997170850),(358,860284847150874779),(359,1966243),(363,262463238002875734110222065670),(366,25501851677),(369,572017632325910611),(375,66527433515093),(376,106115557187636),(377,16711688304),(378,103916399468596),(379,106115557072948),(380,572017632325853239),(381,69825498374197),(382,103915459944500),(383,3210116313280856645670),(384,105565801119797),(386,5839167508),(387,9445818458605624852591),(391,1720444884026400827),(395,7708187255892936311700969948192828),(405,9445881510652964102334),(406,5704745013),(412,13134550210374361653293),(413,74356059200793092361044020),(414,139650796011693),(416,38387564200831634429632560),(417,14020966714974589665325),(419,136903493484640),(422,208915732987964),(423,4237626167425694378103765162255707272630353964),(425,34088551882781),(426,139646433239125),(427,186922815889476),(429,11275083863),(433,80273342496835),(435,262474421489161483201370275844),(437,126045163959114853190877234),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(445,1459212463857246217),(446,3689691126247949647876),(449,8523817057),(451,8117526774615043514420),(454,2150190459327278751542655389589525),(455,1843368),(456,15385251152348003999796),(457,1026932878649892996),(458,1026937276696404100),(459,1026937276964839556),(464,1468220762757849094),(465,12544276918012920242196),(469,1697912591500353589),(470,210015244443713),(471,126457663250566),(473,7708187255892936311700969948192797),(474,549498533872025629),(475,73753367358572935761158278),(476,911231467481445198121057140781),(480,544997133670604885),(481,15053020595190753755202),(483,1085481871217647725),(484,544993833457819703),(485,4685936918815998222391),(486,515045625670357167495636467844),(488,8707894634869595381927),(489,8120606749),(490,207266130042957),(491,1013431426018992285),(496,13134550210374361554989),(497,66526292648004),(498,105563585953853),(499,9150589484786903531640),(501,7564052382712339865754),(503,8892371100950303678637),(505,1080987620459790493),(507,188022797295686),(509,73751042703977494428295220),(511,210015244394575),(512,154485746212884),(513,1121500773102043188),(514,4888627756912361708681566700470325),(516,68629144009654251201440942259461283910),(517,21103766337811040899765554716277588012),(518,62128917159996),(519,1153061706366836926),(520,572010484828979222),(523,53332622925884),(525,1121499673590276148),(534,1490967),(535,33853944789822183766851600),(537,114859760166772155756224557),(545,1950163647850799157),(546,8486529200182671515712),(547,1540298698364862486),(551,36573917189982056488558621),(556,436900844928409636),(557,237500216344596),(561,382838955621646348),(562,267426484357436309217093320724),(566,1107989974219931700),(567,1080989268317249641),(572,1103494072113332276),(573,63477573991950504935607605853692813374),(582,16712114228),(583,32945590051500394952376348),(585,1531276106215890964),(586,16443416628),(587,32040297760945562395926534),(588,1878052727767580698),(592,869289847180820532),(593,16443547700),(595,959372835784204340),(597,1098981675453677620),(617,38387305910391853193617452),(620,3984789487985929674774),(621,572004987136622614),(622,130857387475110),(623,140204444623077),(624,1697903792789823493),(627,69822545428509),(632,1121499673590530100),(633,73752924623204367849799816),(634,851275997957562420),(635,1143983582705680469),(636,140754199961652),(638,153936392798215),(640,15436906723),(642,1148524020133707828),(643,1098976177224319028),(644,73751559406502079957729332),(645,614092010897345122198344368180),(646,881501563393400308432514744324),(648,13134550211474074664996),(649,13134568226422339477509),(653,129757741613220),(655,124807187562548),(656,762601289780525077914945159174),(659,1031434827398979717),(665,108209191577182775024566279),(666,124805576818740),(667,69824827531319),(668,594280438199043146579419643956),(669,279808000370424893023302664236),(672,9408924972109419520162),(674,1117003217701371920),(675,1022608294668062850242652594198),(680,1098981675453546548),(681,53332152950839),(684,7859114711802325475380),(686,69827108986933),(687,108211478896886720403791879),(688,108210667240147478123126831),(689,66527433515028),(692,107598567378292548068548676),(693,959348643239198748),(699,572023680109650007),(702,1121500773101920308),(703,1121499673254731828),(704,131957301805228),(705,1031422181739896884),(710,567609765519758759037375278585479487143980),(711,74357793419941843433873586),(714,33854018585804027250196524),(715,13909236890928232718364),(717,8449478085502699847732),(718,8892362084954687479929),(721,9445818447062430515375),(722,1031424931324395572),(725,9002853371271070253108),(726,544758000333999643854560608308),(727,1144045712428351662),(729,7859209280796557885492),(730,1148522921024938140),(732,140204444229684),(733,111225640025578959729721392),(734,13577312602188096577573),(735,959367337286344756),(741,8265006083984794845204),(751,666599272888442932),(753,1927607717301207090),(754,135800693096500),(756,76775866442592142153121844),(757,116009483796532),(759,4685864854623413837844),(762,1032478566902504000517797412884),(772,1008859098793811989),(774,8449478073406662443060),(776,6752301057431852613767),(778,1031427681043161140),(789,1697903792319791109),(793,176475978784806),(795,9003042540048075620404),(796,210015244501051),(799,9113723013288842002484),(800,1098981673708707892),(801,1031448572971753524),(803,77077913362513165991551145),(805,16107708528),(809,508963389520125997),(811,1720444884026638383),(812,3813849396033343076308050141737610706688294916),(814,125908376657972),(819,1148484432949944384),(820,210015244443710),(823,436900846472011805),(835,1751936540138848260),(836,421967749342159459622661977500297076244501),(837,1769950938648330244),(838,1787965337157812228),(839,3579091736498750930966),(840,1751958533056086060),(841,1823994134176776196),(842,459410047710519335),(843,1842008532686258180),(844,702644564997996597),(845,66524815990820),(846,851272699623800885),(847,22885007420),(848,3547445),(849,47832447229981),(852,3252489),(853,4169450606599229415441),(855,1540284404713824311),(856,75262753538477518205648948),(859,3449113),(860,3514649),(861,3547417),(863,25692699239116720285319180),(864,3547421),(865,3547423),(867,3219749),(868,3252517),(870,3350821),(871,3186983),(873,3252519),(875,14646976032994075500562),(876,14352044320389790793794),(877,1783483730447679532),(878,1153054011731583152),(879,1842030525603495980),(880,14499618272979467206722),(881,117110606028852),(882,33853833920188962826453008),(885,117108927635517),(886,14942340130748496445506),(887,1878068121400131634),(889,113263121064070),(890,549492487161815069),(892,69825297047605),(893,1148524020133584948),(895,4132561619850535206916),(897,3547447),(898,27985436732),(899,6752310062980900307046),(900,208915397091357),(904,468430991934283783),(906,3547457),(907,3252549),(909,9445818447611515347106),(910,8458044611211885876141250253799468),(913,3318087),(914,1080950232232017972),(916,115465033918161135642271766),(917,80273342496875),(918,14610298737421724516418),(919,131951194325124),(920,1026900988382969956),(921,109960961769604),(922,954843394345042004),(923,277330608654923736974124138512),(924,6510272597),(925,864771401797632064),(927,207263646646332),(928,292766964349321224),(930,572016532612694076),(932,279253416017051656),(934,436900846740488214),(935,4169428084752130891798),(936,1396161517908705302),(938,1143994578694602878),(939,8449455543861774262324),(942,66527433597008),(944,3514721),(945,80273342496854),(947,819735405523927094),(949,9482747976646218530880),(950,3449189),(951,3481957),(952,421967749342159459622661977496996930535428),(953,16107044928),(954,3383655),(955,262463237744594295481530769412),(956,382851051860410397),(957,1031441424602669108),(958,137999716352052),(959,69827109462117),(960,277331515939669825596911108140),(961,5679337163443956880188431730393106),(962,8276163986573572531335493967167532),(963,13540387581146570522690),(964,1035908187637710950),(965,72543961761470703555387444),(966,1031441425274011700),(967,134702926586022),(968,28790497360),(969,3481969),(970,1008886589873487968),(971,1085494519158644788),(972,9003092097790079803588),(973,657604719426961424),(974,116556756058167),(977,572023680109404210),(978,9445881518900173586611),(982,1040435979809554582),(983,7821964468991679799351),(985,75566940623001156706558099),(986,1387163114612752404),(988,252559717245803276298761584644),(991,1117016416874364956),(992,9003096601389707141321),(995,12618144956902162350135),(998,544992733879042096),(1001,572023680109387824),(1007,1540282755446136851),(1008,116556286443604),(1011,10403111046),(1012,89618654216292),(1013,1144050657008746581),(1017,51177428023221085793878941840464576518),(1024,9003051565391755378821),(1028,544994935452770372),(1029,140200686117036),(1030,131400163336254),(1031,93702598165046504173256710),(1032,15100477526),(1034,14228717689),(1036,28412966863738020437475350),(1037,1117012568181407864),(1038,954863183070945334),(1039,2251609936497299083896645445173292),(1040,544971292596912164),(1048,69827109249089),(1049,391859900382593053),(1051,210015244501039),(1054,66527701934100),(1055,139654687866964),(1057,15503483006),(1060,38387564200851427920691238),(1066,871612556682229075378531115028),(1071,53332153073684),(1072,1711434935388610605),(1073,391859902328791060),(1074,208914457567291),(1078,77078171670992086292332664),(1079,479170744036687511012086748975743252226077),(1080,4990076950083712286216887196729494),(1081,12953395363),(1082,846789374361613980964590379047),(1083,1148541614736023735),(1085,96718530158654020435558455),(1086,9003096602489420095689),(1087,1148550411634614491),(1088,1035927981531652233),(1089,14094852773211485651023),(1090,594280740356296701540376698901),(1092,4685855845774891655188),(1094,1491011),(1103,186926976639058),(1116,1040455772226904199),(1123,4685909891720541642807),(1127,572019281861730359),(1129,9408969986661927780404),(1130,4464580473187998277652),(1131,1080964527896445060),(1133,9408663734191759048854),(1135,544992733879058492),(1137,1116972980930379896),(1155,15385071003414905135125),(1163,9076883578784056729766),(1170,77380661380303427321823394),(1176,207263781003284),(1186,14093884496544365289527),(1190,227056332455986),(1195,12618036870511105556559),(1196,8855473083358559150134),(1197,193520556761168),(1200,210015244501054),(1202,1540282755446382614),(1203,6383316631413488566420),(1204,1711554782625964100),(1205,1148524020670759074),(1206,124826276807624029391740932),(1207,3416421),(1208,423386198426435604),(1209,53332152991752),(1210,1144045712428294318),(1211,188022998622278),(1212,1387155418501275701),(1213,3383639),(1214,3383607),(1215,35737819201544),(1216,279253417023684628),(1217,382840056878374934),(1218,103363288014900),(1219,3416445),(1220,3121505),(1221,67077457846366),(1222,549494686386733133),(1223,130857387319462),(1224,153937466810388),(1225,169328750534692),(1226,66498963579883003948712076),(1227,129757741752483),(1229,4685909895567288754198),(1230,572010484828979255),(1231,1540282755446104086),(1232,1396149973036736534),(1233,1396163717401862197),(1234,186922815889428),(1235,3383679),(1237,69824827367484),(1238,1540278906820018231),(1240,208915397484645),(1241,77078282337941328869294242),(1242,9150598491985956544632),(1244,169328347856925),(1247,136902083248192),(1248,105561170018368),(1249,572023680512360510),(1250,11437553349376742924335),(1251,423386199433068564),(1254,1711434936193818669),(1255,572024230268117086),(1256,3121461),(1258,2941271),(1260,3416405),(1261,436900846606368788),(1262,207263646523428),(1264,8120967248),(1265,436895898468384797),(1266,1144038014638342265),(1267,508960088569380881),(1269,210015244632158),(1270,28723593276),(1271,3449173),(1272,1085493417432424617),(1274,123703179010133),(1275,175930383802428),(1276,77077323035185856701276317),(1277,66526158282805),(1279,544992736026665029),(1280,103374594950228148538884118),(1281,9408695262138332397718),(1282,208914457518133),(1283,66524816048176),(1284,66524816064560),(1285,8486529217774857560160),(1286,4685909891719199383600),(1289,7121298999746992775313),(1290,125901396811813),(1291,1013426474860879900),(1292,544965795038658580),(1294,1387138925356941332),(1295,175934679687233),(1296,136905774579798),(1297,314473646385435442613838397520),(1298,69825498456117),(1300,262470492037476332793191841836),(1301,631424986791600399434116333730),(1302,7748727257969004527485739950465046),(1303,1148522920622260288),(1306,1031448573777313925),(1308,3088693),(1309,1148522370865455127),(1311,1315079681447600149),(1312,170979897286676),(1315,77078097640790622163222690),(1318,17046683732),(1319,103374595819432222470094855),(1320,4464598511778850701372),(1321,139654688678014),(1325,1148522920622260386),(1326,572019281996062800),(1327,3514709),(1328,8302016734450123636857),(1332,77077913371533558848757922),(1335,69825498669118),(1336,96721924616299000940208190),(1337,140198672515126),(1339,1819512527466643500),(1344,104465886683271),(1345,1035951623581409382),(1346,1085473624411127944),(1349,1265541735216627734),(1350,124825649627337670324174870),(1351,25301041260),(1352,208914793406524),(1353,38387564223371075929227312),(1354,1261074419808641029),(1355,9224227824150620070042),(1356,226503757905980),(1357,9482747966750613733440),(1358,170428664832038),(1359,8120352788),(1361,131956697792621),(1362,1031448573777617060),(1364,3449175),(1365,572024228724490305),(1366,1724930340168548422),(1367,175930383802416),(1368,18791194644),(1369,1783483730917580844),(1370,23689609224),(1371,69827109330999),(1372,9003092097790079762628),(1373,1080994216388403336),(1375,67076719624252),(1376,67076719509564),(1378,1387141674270367780),(1379,32040223973969267557703684),(1382,12618144956902162448454),(1383,69823350931511),(1384,1441221704109449264),(1386,1396149973036736550),(1388,5172618633494152180603390147264674),(1389,25502253107),(1390,4685909891720541601814),(1391,3514711),(1393,27985395820),(1394,1860040527677186103),(1395,27649646686),(1397,23019135070),(1398,436900846740586566),(1399,572010484829167686),(1401,940872817421031300909836484654),(1405,25502408764),(1407,59380138115132),(1409,436900845264027708),(1410,5704785973),(1411,1080989267109191734),(1412,2398355982998929981462),(1413,1148555905367113890),(1414,9408924972108614131874),(1415,186922815889461),(1416,1153054011731607725),(1417,46734747287572),(1418,382851049779789832),(1419,9445818464106672947404),(1420,549498532529684540),(1423,1261054628464869384),(1425,1010273924179175291839989817410),(1427,1711434936193916973),(1428,175933739245628),(1430,8117414155484147056661),(1433,1585329197751713809),(1434,25503309946),(1436,140754200477925),(1438,73752924623181822558904340),(1439,1711554781082255380),(1442,1085498366040080493),(1443,170427993702438),(1444,208915397189701),(1445,207266465456215),(1446,1396163717603188789),(1448,186926976639044),(1452,1396146124611698710),(1454,235853767778391),(1456,1387155418165714980),(1458,819740899793092629),(1459,423386199433338933),(1460,23624147041),(1462,549498533872025620),(1464,226506643775508),(1467,186922815889437),(1470,1540347084392816662),(1471,229253879201852),(1472,4169450606599229538352),(1475,74960153085638142573183096),(1476,3210003715043231039496),(1478,109961632456725),(1481,1387155418031472676),(1483,25502916716),(1484,900799097895395409),(1486,14093884496544566927454),(1487,9445881521099398504638),(1488,83019638169682),(1492,314473646274736963223181254703),(1498,1237125),(1499,12618969110134265028615),(1500,53332152926263),(1502,105565801275548),(1503,869298643609600157),(1504,9003042556540749717573),(1505,572003887423651869),(1507,77379554359460933263442077),(1512,1769950940997263366),(1513,314470321470415540720478142508),(1514,1148550411634647206),(1515,73752924623181824371146837),(1516,69521019978091384634785926),(1518,25502113852),(1520,77378373722804218773110941),(1521,4501491989479634149405),(1522,1279072325979054100),(1525,15238051006223510855735),(1527,1107986125592977431),(1530,1040435979809603759),(1531,8188272700),(1532,544992735221219348),(1533,69827109388348),(1534,544987237797503031),(1535,140204444647649),(1536,9445881521098123124919),(1537,2150175607069896720337864199553028),(1538,1148524020133937318),(1539,572023680109625406),(1541,1441214007528095761),(1542,8855473099851636269140),(1543,8120336392),(1544,126458065109075),(1546,544992735355494422),(1549,9445818464106471563440),(1553,9445881518350417797303),(1556,423386197419933716),(1557,15090697706923750776840),(1558,544971292731105302),(1559,1108016912255041711),(1560,604187283170069161690155950244),(1561,13208364209916567396390),(1562,47834460299286),(1564,69824827367453),(1565,1107986125593821247),(1567,3992214526894656620124988110064459950260895748),(1568,572004986935320598),(1571,9408924972108614082722),(1572,572004987136606237),(1574,116558702747783),(1576,436900846740586551),(1578,819740898450972726),(1580,1035913683047817277),(1581,109961632292925),(1586,1396163717603188774),(1587,8855464076159304409142),(1588,1026930674324349033),(1589,1080990369707925609),(1590,102266125434927),(1591,109963377123391),(1592,66524816007197),(1593,123323420617485105863778370),(1595,32644834507272616415625236),(1596,262470492258846274375257702404),(1597,1878060425221546020),(1598,102769025321353052179496980),(1601,9445818460256972906672),(1602,4685981954812272091156),(1603,123314603042287727034376258),(1605,23623114843),(1606,1099008066954502340),(1608,69825498693694),(1609,77078097884006443927306402),(1610,170428463505427),(1611,193522570109019),(1612,18791178259),(1615,46733405380628),(1616,207993875794555023565875363844),(1617,1860056472475148343),(1618,435607954930828453739312737378324975894534),(1619,13208949690512576405571),(1620,981897982156210240),(1621,14094708658021262041135),(1623,170428463505458),(1624,1711437684973281340),(1625,114851937648368659401637916),(1626,1878063174000615460),(1627,15906668685),(1628,3113067),(1629,25501859899),(1631,1720444884831576111),(1632,1117016416874659904),(1635,13208337187766832357414),(1636,15385156571807825543213),(1637,77380661380305077797257391),(1638,25501900859),(1640,9194905620),(1642,544997684097597508),(1643,1148550411433287887),(1644,102769025321361848742297620),(1646,108211847831768195333365839),(1647,66527432982536),(1649,13134568226422474448964),(1651,210015244607582),(1652,519972560299795235629690440237428496515116),(1653,66527432966152),(1655,8892235975917911023752),(1656,14094897809210108289103),(1657,175930383802427),(1658,864757655888633920),(1659,108312969494662),(1661,21475369019),(1662,238718270457430036),(1663,1026937276494618756),(1664,1085493418036633764),(1665,108203030288100962167349295),(1667,1711554781082427469),(1668,2271899778577775274351287710793772),(1671,208915733028965),(1672,34156176199688194714189870),(1673,9408947493957323702462),(1674,186923084324932),(1675,292768064666255380),(1676,77380661294713593589498018),(1678,4501473983878291660877),(1679,9150490364358582894712),(1680,9150670547930928717944),(1682,8449599694789079015572),(1683,69825498636348),(1684,8523620412),(1685,122408425186410819356295234),(1687,9408956494009484279928),(1688,193520556679185),(1690,77078245444448234050519202),(1692,940867074765187757585522548742),(1693,436900846270332936),(1698,2398355985748178911254),(1700,25502253147),(1701,7583834157),(1702,572010484829003831),(1705,9408924951215812640820),(1707,1824004582758588422),(1709,8120967262),(1711,8120868931),(1712,140204444647665),(1715,56826647007790112698964401252586405894),(1716,229254953082957),(1717,11437445232199360462895),(1719,421967749342159459622661963987299036446724),(1723,193520556703823),(1724,631422266228760317861628756125),(1725,25503309884),(1726,124826092322162295106363431),(1727,9408947495606859612358),(1731,176477455179783),(1733,1711434935858372661),(1735,13872978480700976848980),(1736,15237402456538739040278),(1737,126458804101254),(1742,436900846740586518),(1745,69825498357789),(1746,1013427023945711748),(1747,25569271895),(1748,127004733988935),(1749,25503310013),(1750,486442092378726455),(1751,553996086789464086),(1752,436900846740406294),(1754,25300836439),(1755,8523620417),(1756,56826261597435756498956197736313044996),(1757,940871306116065728196103225372),(1762,74357424264358147099312296),(1764,186922681647157),(1765,14093884491595489370191),(1766,9408915964909829283974),(1768,846835615589746799793628962892),(1769,1878091761571397733),(1771,69827109421160),(1772,247725469846388744),(1775,9445818463006959935664),(1776,1540353673946374166),(1778,13134590746619634556964),(1779,53332421566486),(1780,208928684646445),(1781,69827109437502),(1782,66526292500535),(1783,66526158405700),(1787,1387141674270367764),(1788,66527433252884),(1790,175926222970928),(1791,186922681532445),(1792,314466089639638481471992684566),(1793,617039883697045524),(1794,69824827531293),(1795,9445881516150320775343),(1796,6510272594),(1797,53332153090103),(1799,170432825581621),(1801,544983389372465174),(1802,9076883578784056991945),(1803,1148544913740783817),(1805,9408965510005369061569),(1806,3539065),(1807,188022327369750),(1809,9445881516150522241214),(1811,77077913371533558110601384),(1812,1085473624411127972),(1814,1787984030600568836),(1815,62871263855893024783581320),(1816,869298643609600052),(1817,1040457422299799716),(1818,1062975420436652196),(1819,572010485298765879),(1827,421967749342159459622661963987299036487684),(1829,1720444884228038750),(1830,1121520012072370308),(1831,262470492258846274375257702421),(1832,572023680713678910),(1833,8120352776),(1835,544983388030165045),(1839,423386197755600916),(1840,131957301805245),(1842,9445881516149314232496),(1843,169328482099229),(1844,235860210229328),(1846,23623114839),(1849,175926223028277),(1851,1697924136976261173),(1853,66524815990832),(1857,991299),(1860,14905446628856175190060),(1864,124809201172684),(1865,1040435979809603750),(1866,2031683),(1867,1148550411634393254),(1868,2576128490155799620174094440783916),(1869,69826236915806),(1870,886453928013460644046087569414),(1872,105561170010176),(1874,69826371133534),(1875,1860038328989499447),(1876,208914457567285),(1877,10134429716),(1879,208915396993069),(1880,123160269398222),(1881,229251731570733),(1882,13208413752811003355174),(1883,8120967255),(1885,252559717614778690169397649412),(1887,135805055565988),(1888,549492487161913373),(1891,72846082666534654589804701),(1892,15237433991081509568534),(1893,188022327394323),(1894,13134824936549372452965),(1895,633900262407274883261901996192),(1897,1324087980348203017),(1898,10330555025432120459270),(1899,188022797295635),(1902,1396163716931960851),(1904,1157565304919687264),(1907,74356280534697629862477956),(1909,1720444884026613847),(1910,1720563082667606103),(1911,22951977047),(1912,11807303351597028188180),(1915,2576128491667288936085707345477676),(1916,1022438075987951764),(1917,18791194632),(1918,824255500174557319),(1919,136905774383158),(1920,30830043577577798159613956),(1921,8486529194685113376822),(1922,959356887429316694),(1923,3568500366627193245553119710929085336419188740),(1925,1071983717189468310),(1928,1085498366040055973),(1929,2435051291319650533380),(1931,1035927981732978822),(1932,436899197473169428),(1933,14093884489946423287870),(1934,136905774579814),(1935,1008926177124515936),(1937,4686022490505305563183),(1940,116558701961237),(1942,1842008535035191302),(1945,119687567288493311217205314),(1946,153937466794013),(1949,188025011888210),(1954,1099008066819874980),(1955,69827109249079),(1956,1720444884228038718),(1957,193521630584849),(1959,1720514704155877438),(1961,869299743725289634),(1964,32038969482774016138862596),(1967,1400689311288639550),(1968,1860038328989442086),(1969,995412629462950021),(1976,1697904892972613687),(1980,1842018981268070406),(1983,8892344059559316570269),(1987,93098061459272188503171076),(1988,47834460495894),(1990,1116978477548609557),(1991,5839167541),(1993,761166618121920597),(1995,69824827506753),(1996,140204444524769),(1999,69824827531329),(2000,72543998668459206308331653),(2001,140754200338615),(2004,1144000075715485717),(2005,1008892084881104917),(2009,136901412257846),(2013,1144050652847792215),(2014,23624400993),(2018,1153058410179903542),(2019,1144024266984579137),(2023,1085494517682479270),(2026,572004987136565301),(2029,8855464099249048592480),(2030,75566055071188231870718099),(2033,42540468498610616544949466179386720444),(2034,76775866424604137023193254),(2038,270245117116448776),(2040,2292174757820739162940198124306436),(2042,8523538487),(2044,1148544913941913775),(2046,1585336895406874641),(2048,1062975419631042697),(2051,1445707163271413815),(2052,3468379734763266039856),(2054,15089945617330784911409),(2055,124807321936022),(2056,9371981942711529709673),(2058,51682885410835),(2059,544988887064944695),(2060,436900846740611092),(2061,572010484829167636),(2062,8412417925680926089244),(2063,1035953269560516713),(2064,1035953272043544681),(2070,105016045478050),(2073,1387141674538803220),(2074,103374594981762691779411975),(2076,124830114095224165166227543),(2078,30830043654138991824912388),(2081,1540300897656692758),(2082,270246217768943636),(2084,116011228913830),(2087,208914792947741),(2088,12618144956902162350131),(2090,391846156621488148),(2091,671088027363672117),(2094,8781690558432586162184),(2095,1540353673946251286),(2098,544971292731154468),(2099,153938003746836),(2100,108203030288100962368938063),(2101,229252536901668),(2102,14093884491596093415511),(2105,8449568166842304348296),(2106,8855473069064907989020),(2107,1540287703718486023),(2109,153937332576278),(2110,13909876463648171794452),(2111,27985281084),(2114,9408924972110761820336),(2116,32039854985043497655132164),(2117,74356280566225577106915463),(2120,1720444884832100399),(2121,23690125317),(2122,18790662149),(2125,299613528476544799992709480470),(2128,136904298889300),(2129,136903425523796),(2130,77379554359468629844836509),(2131,10134659206),(2134,1751958533525987372),(2136,14021056786419528933453),(2137,15369674915),(2138,134151358545972),(2139,923327541929648231),(2140,186922681409555),(2141,959356338948612199),(2142,125908377215139),(2144,25300926524),(2145,206716307120229),(2147,1603343596663906372),(2148,633883637795466583818462560413),(2149,486442092378890260),(2150,103912372445271),(2152,8449626716386238996613),(2153,8523817020),(2155,77077913330981370322059426),(2156,118486167762956760960385030),(2159,193522570109008),(2161,544992730993008647),(2164,8449599694788474675347),(2166,2454434025279855001543575337312278),(2167,954846144130785364),(2169,954868684588482621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722680 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0486884050301 0x7cc2fe8455154a 0x16415c41f38c16 0x217215cc3bf00b6) (w 0x422a0f9c48303e6 0x61428d44af80ca 0x2adc0f945258af6 0x1f1c516896c8b87)) (q (w 0x25ec25e810d1ec2 0x17c4689460f934e 0x24741e480a28d5b 0xa7444685b1122a) (w 0x170e0f98eb70b86 0x2a5a202c4550809 0x127486b8a2b0602 0x296c31d84a50936))) (q (q (w 0x261c6bd851a8603 0x273c1e3898a88ab 0x58c0f943c78c62 0x7cc2d8866702c7) (w 0x25d41df449d867e 0x17542e681b90482 0x1a6c44541b98d02 0xf461e882b08ccf)) (q (w 0xff439b806b1805 0x2784091909509d2 0x12b4057810104ce 0x3ec2cf8e9107b2) (w 0xc041e8900f0ba2 0x32e40dc866714b6 0x1aec4c3897b0ec2 0x1eac3d0879f0f52)))) (q (q (q (w 0x17c42ff816f0c4a 0x42f428b8c8d0a36 0x167424185b10c16 0x3a541c289f10b86) (w 0x6e6243849d03e6 0x32a21e8c62f0c89 0xb843f843d98d36 0x3541e683d9094a)) (q (w 0x180c1308281050a 0x145430590bd0f66 0x261c1e887ab0d42 0x5bc33386250f42) (w 0x15e40c185c308d2 0x167424e81b90aca 0x5cc52643cd870a 0x117433383cd0c36))) (q (q (w 0x6e42b2849d0b86 0x2da469a43cd82de 0x17dc1808e910b3e 0x18943d487611f7a) (w 0xf44754888a87a3 0xf343d08aa5130e 0x6e42b285790c4a 0xe1485e89f1093a)) (q (w 0x28a0dcc5c303e6 0x3aa443585b11cda 0x261c3d4876102e6 0x146c2b286250f42) (w 0xf360dc81f3070a 0x145c3128565151d 0x104c33586ad0c5e 0x186c1808015082a))))) (q (q (q (q (w 0xefc1db816314b6 0x42f40c5800f0072 0xf342ce83850c16 0x196c6e241638372) (w 0xc2478d8242876f 0x269c1db8a4d1b8a 0x17c42ff86250f3e 0x3c4428b85d50b0a)) (q (w 0x7441f7857b03ee 0xe14305845d02c6 0xf340f9859d0906 0x3adc44a41638372) (w 0x170c0f981630373 0x1d84736885a82c7 0x58c23885a50f52 0x170c0dc862503e6))) (q (q (w 0x170c0dc416383e6 0x167c356424383e6 0xedc2ea43cd9b26 0x146c2ff81f71e22) (w 0x27c41f7857b0a2e 0x16741c2860b03a2 0xae21dbc2430c36 0x1841df42b9895e)) (q (w 0x9040ce8075044e 0x2a940f1818b0b42 0xe1415c85ff04ea 0xedc52d861b0b3a) (w 0x62a030c243217a 0x296c30d860b10e2 0x429c12190bd076e 0xf341d7422780c2)))) (q (q (q (w 0x89c8078aa4875f 0xedc52d8061214e 0xefa030c243217a 0x10401b8aa5075e) (w 0x16741c28061001e 0x90c85e83b714b6 0xdc27f805e806f 0x90c30590bd076e)) (q (w 0x4144142403788d6 0x1eac3cf86a112f6 0x2bc1cc805f8c4a 0x89e66883be80c3) (w 0x31c2ce80e700c2 0x117401b8a4d02de 0x186552838503e6 0x42f4030836f044d))) (q (q (w 0x1041c280c70b3a 0x2a144574061954a 0x189402f87a120d6 0x68c03a83bf0732) (w 0x29342bd818b00c2 0x2a9428b816f0082 0x16741c2860b08ba 0xdc063824303e6)) (q (w 0xae41848f4e80bf 0x167405780e70ec6 0x1042ff85f10486 0x2934312879f134e) (w 0xe1401b81f308ba 0x3ec807404180be 0x12f432a899f0612 0x269c14285db0082)))))) (q (q (q (q (q (w 0x1eac3cf86a112f6 0x17c06382430c4a 0x117401b8a4d02de 0x5cc403404183e6) (w 0x2be076806187a6 0xc247a98f4f117d 0xdcc0738060844f 0x2bc83e82270572)) (q (w 0x15ec312879f134e 0x17fc020851b0aca 0x31c01b805f0be2 0x7cc2ce8385217a) (w 0x2b3442d40378486 0x2934312879f12f6 0xe646c984151a6a 0x38540078039077e))) (q (q (w 0x62420281830af6 0x1f042f985f90892 0x3be46928aa50a2e 0x182c85e845d006e) (w 0x58c0f9859d070a 0x203420e40378486 0xefc52680f900ae 0xae41d3830914b6)) (q (w 0x17cc22b818906e2 0x3be469287c10c86 0x120c30590bd08ba 0xe1429281630b3a) (w 0x106121803704de 0xc2452d8f4f1499 0x29342b2817280af 0x17e2f8861b0a2e)))) (q (q (q (w 0x15c02f8eab08d9 0x1174312879f134e 0xe14292860b217a 0xdc0f98041018e) (w 0x36dc4e040378486 0xae452d8f5312a6 0x120c494845d217a 0xdc1c28ebf0a4a)) (q (w 0x10655285ff090e 0x120c49483091771 0xdc243891b1146 0x17e03a860c80af) (w 0x41fc35a406190d2 0x1e3406382d3023e 0x146c2b2860b0c6e 0x246c02088a3021a))) (q (q (w 0x1061c28487006e 0x16942df80e911c5 0xb4c6d3864c815f 0xa5a07cc8e301ea) (w 0x89e2ff81f381d2 0x104113865d11c5 0x2a9424380370c16 0xe1c7b180908083)) (q (w 0x198469389528123 0x3a41698ef907ce 0x89e2fb88e301ea 0x254c6a680611179) (w 0x228c11380570cc6 0x246c75f860b217a 0x146c2e285c10bee 0x120c24380371252))))) (q (q (q (q (w 0x110421883bd0122 0x149455285fd0082 0x18444344057870a 0x1724048805701f2) (w 0x1042208431077a 0x2a9428d85fd0aca 0x246c24189290c16 0xe142928487006e)) (q (w 0x15e0c088688083 0x10601b84870082 0x1862b28da71d51 0x324c331849b10d9) (w 0x262a048c96b0cea 0x254c31880f9897a 0x15ec03088bd0122 0x2a9428d85f70aca))) (q (q (w 0xe1485e8ebf1a02 0xdc48d84831252 0x732048c041090e 0x62c4bd907704ce) (w 0x1d6410a859514ee 0x273c16d82e904aa 0x349c1e384e90442 0x5bc4a388e10b62)) (q (w 0xfe469084bd0c62 0x7dc1e3418b9036 0x12942568d210316 0x18c425e86f5100a) (w 0xd4451418b92a6 0x199460088050612 0x17dc69083e7094a 0x145c2ea8e650be2)))) (q (q (q (w 0xe14305857b03ee 0x104048818b0cea 0xdc24189291236 0x1a8c4514035890e) (w 0x7362528301100a 0x7de258864710d1 0x206c732825510d1 0xd40e681f7095a)) (q (w 0x24a485e818b0cea 0xdc020891b0906 0x116201ac091090e 0xd44e082e1097e) (w 0x24a422e809102de 0x121c01b891b0906 0x12fc48d40358082 0x121c01b89290123))) (q (q (w 0x1f040c4418b8906 0xe143058d251df2 0x2ed45ec41cd806a 0x3854202800f21a2) (w 0x3be40e685f30f82 0x42f40c590571a4a 0xd448d83850c16 0x270402082e1090e)) (q (w 0x3cca0c5c03708ba 0x1d8434684eb1a62 0x3fb437b806b00da 0x1f8c0e680c70512) (w 0x238420f84410862 0x270413382e1128e 0x246c241892908ba 0x7360208487006e))))))) (q (q (q (q (q (q (w 0x34941df897b16f9 0x2b1406380690de2 0x228c08690451712 0x121c01a891b070a) (w 0x11744e0804105c2 0x5bc0c581cd006e 0x139c04989528317 0xd7c09d88050d32)) (q (w 0x33f2049cf5306b2 0x24c451810d04c6 0x9342028d25018e 0xd40b7891b217a) (w 0x27c40208487006e 0x62c12a8183070a 0x238c68f8efc8127 0x4ec7fa88a28277))) (q (q (w 0x12f437a880521d2 0x24c33a89530c62 0x120c494818304aa 0xd40c580411236) (w 0xdc4348487006e 0xdc4344093890e 0x1844e0413b890e 0x246c241892908ba)) (q (w 0x146c24380370082 0x2e1a030c3850126 0x8e4158852721d2 0xdc24390bd1ea6) (w 0x3be42ff8ebf0082 0x146c2bd8035154a 0x4ec12a83850126 0x47c0c88a8a8317)))) (q (q (q (w 0x43a40768d1f037e 0x98c82a82eb100a 0x9540c588a3021a 0xdc48d804100c2) (w 0x2a9477c80c7090e 0x4ec01a83850126 0xde2418928806b 0x1064bd89a70e51)) (q (w 0x246c0838ab51cd9 0x347a030c4a91252 0x1a4030409381da 0x4ee215885e80c3) (w 0x62e03090e90125 0x2654106803d1549 0x184874818b1df2 0xf1404e83850c16))) (q (q (w 0x1a74145403d879e 0xfd4471814900ea 0x62455285170072 0xe143058d251df2) (w 0xd401e81dd21d2 0xf40ee90e90126 0x279c2a24039806a 0x120c49488bd05c2)) (q (w 0xa5201ec035129e 0xe14305808f1cc2 0x39841484061806a 0x18603088688127) (w 0x3bc8748273095a 0x17fc030409d807a 0xe1430584ad1572 0x18601e80ef006a))))) (q (q (q (q (w 0x18477c86431a3d 0xf40778385013a 0x41c25f8d3a807b 0x253c21580691236) (w 0x24a40a887e3006a 0xe601e803902aa 0x201406a813b0a89 0xe601a894f0072)) (q (w 0x228c169810d0e81 0x2bc11a8d1f01ea 0x151403a80790302 0xd44a7860b10d2) (w 0xf601c88bd00d2 0x60447180e90c6d 0xf4054805f00f2 0xe1430590bd0072))) (q (q (w 0x166c15740399236 0xe601c8036807b 0xe485e860d10d1 0x11ac02b85ea80bf) (w 0x1c4c3b2886e80c3 0x201435c86bb096a 0x31c077811f12e2 0x4343a780611a4a)) (q (w 0xd44a7894711c2 0x24a448d805f117a 0x15c75f405f8906 0x17c451826f1dce) (w 0x5c00783a9127e 0x5e1cc8385217a 0x16b477c84570a71 0xe1485e80170b66)))) (q (q (q (w 0xfa455d4017806a 0x21a401a8385011e 0x5c01c8385077e 0x23c1f88aba802f) (w 0xd41c2801710d2 0x12fc6d840178072 0x3bbc6e84057820e 0x19142ec8e0880bf)) (q (w 0x176457640618ada 0x15941cc84bf1316 0x13fc55c851709e6 0xd401c83850c16) (w 0x4fa047c0371236 0x27635c8761212a 0x25c434780271fe1 0x2a625f810712e6))) (q (q (w 0x27656f90770139 0x23c49f839f0e99 0x246c01b84bf020e 0x217c20f9072815f) (w 0x2a4346839901b2 0x1eec030872d015e 0xe44a388e1013a 0x1d3c6f384bf002e)) (q (w 0x246c01a894f020e 0x4054047893f006e 0x246c01b84bf002e 0x13a44c480608073) (w 0x12f43944061897e 0x102047c9a712f6 0x388a054c4bd0b0e 0x61414c40af8ce6)))))) (q (q (q (q (q (w 0x4ee5e0846681eb 0x2b1a09fc5db1d65 0x117c23083db01b6 0x119c1ed8c7c8293) (w 0x6265a88298830b 0x50a0c5c0c70531 0x12ec08740e181c2 0x1e7c4bd810d12ca)) (q (w 0xd6c42e410f8c4a 0x218a0a1c85b071e 0xd620e6c44b01ae 0x8f40a141f7867a) (w 0x2ee05d8856841b 0x268a0e4c1c91235 0x84c56a4215863a 0x84e192897d134e))) (q (q (w 0xf5418783191ded 0x269c2c38f491c96 0x1e844c38b270f3e 0x16940a142218c62) (w 0x16442668408844f 0x8e64d3897b07fe 0x21220bec17d0285 0x18540a1423d8322)) (q (w 0x6960d281428487 0x3fe07f81090d0d 0x2d6458f804d101d 0x3e1c36286cf01fe) (w 0x99e29b891a81ff 0xc0629f8dcd0a85 0x1c0c35d86a101fd 0x2a3a187c6250f56)))) (q (q (q (w 0xcf66f786250bb2 0xd6e4ec898712d1 0x22521c3c1cd0ff5 0xe3e44b889313ea) (w 0x276a187c263061d 0x429c20142e385c6 0x1cfc31243a78afa 0x1eac38a8316875f)) (q (w 0x1ea43b087a1130e 0x5fe0bf8142862f 0x50a0e2c1c50285 0x69c0a1417982f2) (w 0x6060c08142834f 0x91633f824506c1 0xb42098cb990261 0x6ec0a142d184e2))) (q (q (w 0x50a111c2230377 0x17ec14a41a18342 0x5e440543b78bce 0xf1e25f88fe877b) (w 0x24d21e6c7eb1215 0x133c23e43cf8072 0xcee19d814287a3 0x3d2a1ecc54d05dd)) (q (w 0x3e4c0a143e78eb6 0x76e0ed814287df 0xfc633e86711255 0x19321fac01111e1) (w 0x7040a143ff85d6 0x101654281428383 0xc24250806920b9 0x102619888971016))))) (q (q (q (q (w 0xd4c6148b2d0ff5 0xe6474b8191121e 0x26843808adf0902 0x44418481430812) (w 0x32dc1988897121e 0x16642e7850301c6 0x386c24f8eb10966 0x19d46418f1f0c76)) (q (w 0x20bc4768541188e 0x247c5348e2681c7 0x20bc199833101c6 0x9742078f1e81c7) (w 0x18ec4178c470dba 0x166430c80e30cc6 0xc2c3bb40e38cea 0x64450043538622))) (q (q (w 0x43429e853f0732 0xaa41cc81928813 0x102435683091ee2 0x1c0c30c8599021a) (w 0x64e3cf897b0f56 0x10263318a1f0db9 0x2fe2207c4070b29 0x3d7c4d0441381ae)) (q (w 0x10760088912882b 0x20220d1c1a30285 0xe3a218c5711692 0x1462224c88d0f5e) (w 0xdfc399445788f2 0xdfc241839286ff 0x211a1bfc36d2166 0xdfc39a89f503b6)))) (q (q (q (w 0x6b21bfc36d0ec6 0x17342d78613160a 0x205c008872f03b2 0x7661b6802105e6) (w 0x7643368db70ea9 0xdb401082f3102e 0x10e439a837f0f2a 0xfb41e2872f072a)) (q (w 0x37423341d9872e 0xe56415836c8727 0x238c39a837507c5 0x33a20ecc39503b2) (w 0x18c425e8cf1192e 0x50c439836c872b 0x4345018812878b 0xf8e0b4816b01f6))) (q (q (w 0xf8c7298069037d 0x82c2b883951096 0x2944184822903d6 0x205c3758a71140e) (w 0x1c544d38761078a 0x18843d5879f0f52 0x33dc1ba83630e56 0x764398836d02d2)) (q (w 0x50c3b1837f0f2a 0x7ae2438732837f 0x6fc423839583b2 0x121c41141bf86da) (w 0xf16421901f108e 0x1e7c5f590391025 0x238c80f81430c4a 0x1d8c0df83c5072a)))))))) (q (q (q (q (q (q (q (w 0xdfc3ca836d03b2 0x1bac714873a837f 0x18943d08987069a 0x1cbc67b81690286) (w 0x6fc1b689970aca 0x18c418a8b1883b3 0x3e8c2e381bc869b 0x1bac1a6837f9026)) (q (w 0x211c0a18873102e 0x5a44cb856503b2 0x1cbc67b81bf06da 0x31c06e829683b3) (w 0xdb40b58605167a 0x33dc0df87350c62 0x374251434d86e6 0x15944ec851908ce))) (q (q (w 0x238c31281730f42 0xdd40ec8735069a 0x7661b98cf7037e 0x119c2b280dd08ad) (w 0x18943d089d906b6 0xdd485d90b70e6a 0x140c3f4837319ee 0xd361b681d9037e)) (q (w 0x1cbc0ec84df1095 0x6fc1b6834d108e 0x21cc0eb881683b3 0x5a41bf836d0ec6) (w 0x6fc302851906da 0x50c67b83730e5e 0x181423990b482d3 0x5a60b481bf06da)))) (q (q (q (w 0x5a439a83ef0ec5 0x62a0b4c1d90e56 0x27645bf846705a6 0x18843d089d90726) (w 0x27641c9416b82d6 0x5ac31084a30f42 0x76467b83750e6a 0xdb40df816911c6)) (q (w 0x5a61b681bf2166 0x86a0b5c0110ed5 0x1524834418b8ad6 0x74e24a81d2837f) (w 0x61a0ebc55b04f5 0x128c096418787ae 0x766199824e825b 0x18da10dc5550f01))) (q (q (w 0x164c5d4424f8946 0x44e0cb811284f7 0x31e21a6c5551a11 0xc54700436d86ca) (w 0xd961b28e4e86ff 0xc0205ec2e10179 0x152c0b643018c32 0x8e61cd823882db)) (q (w 0x14ca1c9c9f51109 0x29cc46d439589f6 0xeda1e2c26f053a 0x17ec2f385070596) (w 0x91e12381428597 0x50a125c24b0285 0x94c0a1417b82f6 0x95612a814284a7))))) (q (q (q (q (w 0x50a12bc2570285 0x9040a141b5836a 0x8fe11f81428483 0x50a03dc07b0285) (w 0x1d40a1407180e2 0x6760ce814280eb 0x50a0cfc19f0285 0x1e40a141838306)) (q (w 0x6f60de814280f3 0x27da0a1c1c30285 0xc540828aaf21da 0x282487683448387) (w 0x1eac38a81c287af 0x60428e43e38c4a 0x6942a143ef8946 0x115e03d8cee8873))) (q (q (w 0x208431285db1ced 0x117e0f588e288b3 0xd3a234c6191afd 0x11a43c4854b0ac2) (w 0x11d424881630e62 0x12ec25a83b30316 0x33346f484e909da 0x25bc4c387750ec2)) (q (w 0x1e843cf87a90e2a 0x1cac1b186250f56 0x11741b783730e5e 0x1e540b48371092a) (w 0x3adc3b1416391c6 0xac21a7c8e30f2a 0x10e21b8c61b0f4a 0xdbc29e43b38c3a)))) (q (q (q (w 0xdcc39785991086 0xbcc39d44398eaa 0x2efa234c021160a 0x1a34118446b833a) (w 0x1fcc06c80cb0463 0x11b6739820b05c2 0xd3a21cc6190871 0x1cd20f5cda503d6)) (q (w 0x1d8a1a7c1eb08d2 0x7ae0f587350182 0x7ae0f5834f11c5 0x349c06382d30529) (w 0x9bc6b087552036 0x1e5439781eb091a 0x35843aa434f9c9a 0x1cec1a787670796))) (q (q (w 0x84726879505e6 0x1e240f5848d0e5e 0x117c39a434f8022 0xd3e3b188e3069e) (w 0xc5a22fccbf0dc9 0xff43d0898717ba 0xc5e3d4876109da 0x8c61ca85610461)) (q (w 0x7ac1b9816907dd 0x10e621c875488d3 0x1e2431287a916ba 0x1e5423487310a96) (w 0x1d8c1a782ef13ea 0xd3c7a3876288d3 0xecc0e9836e88e3 0xdbe238876700c6)))))) (q (q (q (q (q (w 0x842a587890872 0x1cd41a781eb06e6 0x841b7447188d2 0x1cd41a781eb06e6) (w 0x14321b7c43908d2 0xa4675447386da 0x11e61a781eb147e 0x11e428880cf1da9)) (q (w 0x1b2c38c84730002 0x1cac1b186ed0db2 0x1eac35d846903d6 0x10c427d8cc912de) (w 0x8e43d089870c62 0x189c3cf836f0f12 0x61a7876308e2 0x258476b810d0581))) (q (q (w 0x131c377859308fa 0x332400084511dd6 0x1e840f5872b0c62 0x1e2427d89a712f6) (w 0x11c4313879f06de 0x1d8a000c34f0ec6 0x11ce3cf897b1dde 0x9ac4d684310f05)) (q (w 0x1aec39585db0bc2 0x25ec3d089870f56 0x1e7c1b7878908e6 0x4341a784710c4e) (w 0xd9405a44798ec6 0x1e6c3ca89911a62 0xe641cd84570906 0x7ac0b4872b06c6)))) (q (q (q (w 0x1aec3d084690e6a 0x1cbc39987a90ec2 0x25ec3ba855f08e6 0x43423c82a7032a) (w 0xdbc3c487ab0e06 0x1d8c23886270f3e 0x1e1c0b64457869e 0x111c24084070862)) (q (w 0xd8c0868457151a 0x1e844c380210e56 0x4239877512f6 0x189c3cf836f0f12) (w 0x5b61a7876308e2 0x1cec0e9848302c5 0x1d540b6876700c6 0x7ac01087330002))) (q (q (w 0x1cd43b1834f0c3e 0x7ac1f7873108d2 0xa12000c16906e6 0x8606c81210052) (w 0x704749817b1ea5 0x20147c68be48243 0x9fc2f086be82c7 0x96014802b004a)) (q (w 0xae4a380111271 0xf0c353842700dd 0x36c0268f790d16 0x92c12081e2809b) (w 0x5b62108d7682d3 0x5ee0c183891f41 0x23aa0e9c1a51809 0x1943d642418906))))) (q (q (q (q (w 0x9fe1d98f530de6 0x1ec4142c97b1ddd 0x26b42958b5886c7 0x1e721b7c5dd021a) (w 0x19dc47d437393ea 0xe247fa88908713 0x17fc23d438991d6 0x3ec15782b50612)) (q (w 0x25ec30e81a50a8e 0xbc0bb4431934e 0x9944c98283005f 0x99636381cf05b6) (w 0x3b607680e70001 0x137222bc33106bd 0x28d2238c3a9034e 0x482239c4ff0306))) (q (q (w 0x8340c781e304ea 0x6940a181c1048e 0x71478b81c08243 0xabc0ce81e288f3) (w 0x9d646d8a5b04ea 0x50a23dc24b0389 0xc450e449b834a 0xb6c819449d8066)) (q (w 0x1dd466382808943 0x189c3d5879f0d42 0x16640d28f0a8503 0x12be30d8a468953) (w 0x5e41a78a5b0af9 0x17bc3fd434f82fe 0xac481681bc8963 0x15cc0b8850e89bb)))) (q (q (q (w 0x249c01a88ec89cf 0x2484505854d09e7 0xcc412a83588a0f 0x144606e8df88a1b) (w 0x145603a81a30809 0x71228bc59908e1 0x67c02d81e302f2 0x149e0bc81bc8a4b)) (q (w 0xdc62d0819d06e1 0x14ae1ac83bd0521 0x17520d0c1a1122d 0x26ca299c57b0496) (w 0x14e62cc90851622 0x85a15bc157056d 0x432201fc32b007e 0x14940de453d82aa))) (q (q (w 0x6c00a80008a4b 0x6e21a8015803e 0x21fc12a825d0dba 0x640f5401f8b32) (w 0x7120f5c01d0026 0x23aa100c1fb0402 0x33d4456443585de 0x224c17788948a8f)) (q (w 0x15ae80683c28aab 0xa74446831310f5 0x15ee7788e468af3 0x33406d82310dfd) (w 0x2b6a2c9cd151a92 0x8ac10482a3085e 0x1e1436f83110692 0x42c46f484ed07fa))))))) (q (q (q (q (q (q (w 0x1eac38187151ab6 0x357c3d4876113b2 0x1e844c38cb9199a 0xc5c27442098c4a) (w 0x1d8446290f30457 0x175c02842a38f52 0x20f450a8466885f 0x276406e859593ba)) (q (w 0x1c542bc459b8f42 0x167e314859d8f56 0x1eac38a88f30af1 0x6440de45a58c4a) (w 0x98c75985f48b5b 0x6ea2d7c6250f42 0x12741be45b38322 0x16c42d7437d80a2))) (q (q (w 0xa4081806e8b7f 0x1a846758289153e 0xa02081c6230f56 0x337c0bb8ed3009e) (w 0x36434980fd187e 0x1b2436981030196 0xc345598a770d52 0x1e7c3ba87ab0d76)) (q (w 0x3a72081c20b0c46 0xa601483a10f6a 0x1a32140cc0b0205 0x40c7ac8289a1c6) (w 0x86c05e41039566 0x5dc22c430d8942 0x33ec559821b0d92 0x1e844c386a10866)))) (q (q (q (w 0x36431287ab0e2a 0x1b9c11d8d31061a 0x281c1a2820b04ca 0x1a8421987a90ec2) (w 0x1eac38a87a1130e 0x256a0bbc2e10c4a 0x255c0188ac71a0e 0x25ec3b08357134a)) (q (w 0x1e7c3d489d9130e 0x22dc1e086250f42 0x22c42a6854b0896 0x22d46608547115e) (w 0x22b210dc61f160a 0x36d431142658546 0x237c06581028547 0x2ac42198e7b212a))) (q (q (w 0x1a8435d8715020e 0x188c3d089870f56 0x23f4462890505c2 0x231448283c91206) (w 0x13a2081c21b115a 0x1ea43b088ff078e 0x12ba186c8fd0c4a 0x9346808169036a)) (q (w 0x249405784d514c2 0x10f4339853302ce 0x2bc72b8892815f 0x152c4848901061a) (w 0x240c47e81030a9a 0x20540f5821b115a 0xe541d08e9c8207 0x31c63e41b589f6))))) (q (q (q (q (w 0x346416981790522 0x93617384128437 0x37a40c28593041d 0x1d7427483fd1a0e) (w 0x8c606d8230841f 0x1e844c389d919b2 0x1dd43d586bb0e2a 0x11ea1abc6210f3e)) (q (w 0x3ec1e283a182f2 0xf166758a9f00d2 0x15a2209c9230af1 0x86c18b437786ee) (w 0x13b427484210966 0x187c13780870d0a 0x232448a882b0206 0x1aec1778547121e))) (q (q (w 0x1d843d089d90f56 0x86e2d886210f52 0x159c22cc0c71079 0x24542cf447b8722) (w 0x151c10d855505de 0x261c3ba8761041e 0x1ea438a86bb13b2 0x18843d587a10f3e)) (q (w 0x244c48a88c9121e 0x622107c2ef0a8e 0x146c28c83750bfe 0x15b432641898946) (w 0x13d210dcbdd0e5a 0x60412184dd033a 0xee453b44d584de 0x1e4c1ab86930b12)))) (q (q (q (w 0x1aec1ca84fb0f4e 0x1c543cf87750ac2 0x261c2b388650f56 0x1e844b790c706f2) (w 0x13544888c990c46 0x1aec46489150c36 0xd5e17786230f56 0xe041dd82010b01)) (q (w 0x128c0c083ef0a32 0x15a62bc85548773 0x11c1268a1706ae 0x188c3d58715122a) (w 0x334118424d85de 0x11c05783c51222 0x1eac35d87151192 0x1e7c3ba87a1130e))) (q (q (w 0x24542b482ef0c46 0xbbc31187ab0e2a 0x151c489824d1232 0x40c40a82ef041e) (w 0x83e1048412808f 0x74009801908d1 0x93603481c48463 0x31c50381250452)) (q (w 0x604121822705a6 0xd5e31287ab0d76 0x104e4ec8987167d 0x11a649090171225) (w 0x153448c83931261 0xe4e4ac862508d2 0xe4c234c61b09a9 0x11521c9cc6b0462)))))) (q (q (q (q (q (w 0x18941d787a106ea 0x6041c9907505ce 0xe4e023810318d6 0x43a1d7c54b1221) (w 0xebc48944558782 0xebe5058f0308aa 0xf0427483fd0291 0x225c44a84ed0896)) (q (w 0x1d8410783c1913a 0x1e843d4871513b2 0xebc28186250f56 0x68c3f3420f8b62) (w 0x9d451582b105a2 0xedc148817902ce 0xff41698185018e 0x13a427684b3062e))) (q (q (w 0x27644c387611972 0x1eac3d087a90d76 0x135450586251abe 0x40c107861b04de) (w 0x59e1c98231008e 0x8244878fab1261 0x1ea44ec87610782 0x16c428186250f42)) (q (w 0x3162104c5b1075e 0x13a418b82e7203a 0x18946af87a90ec2 0x59c10483571416) (w 0x59e02381030726 0x8c423484551115 0x112c705888a8413 0xf7c04f8736841f)))) (q (q (q (w 0x2c5425d875b09da 0x271c78c841308c6 0x89c08382d3018e 0x8243f8820f0486) (w 0x22c4222854d0896 0x229c45b88b5115e 0x27e023810302ce 0x244405783c9071d)) (q (w 0x23242a6854b1232 0x27d46608a83122a 0x11c118809f09c6 0x2402023c8150c3e) (w 0x11a4449409f8bbe 0x15947a28298815f 0x8a41a585b705a6 0x3b2c0c8852d0376))) (q (q (w 0x31c65080691dba 0x1c544c890950246 0x1e4c3d586bb0e06 0x43425181810f4e) (w 0x1e7c4bd87750abe 0x209c057854d0c52 0x2be0998909118a 0x328422980b31dad)) (q (w 0x25ec0838563212a 0x1aec3cf8775072a 0x6fc059c6290f56 0x1e7c3ba80af1202) (w 0x22b408181330c52 0x24242a688fd118a 0x363a057c0471206 0x59e48085672182))))) (q (q (q (q (w 0x826155902d0375 0x32940e383112135 0x71e2a6810d0abe 0x224c879835702cd) (w 0x1aec4bd8775038e 0x18a43d5879f0e2a 0x24242a680af0fee 0x231448288ad0206)) (q (w 0x2be02388fd1206 0x19e0e0806708f1 0x32840b485b31db9 0x9c38181330b56) (w 0x99406380690282 0x189454f8e530f56 0x231441381810946 0x27fc1b24167821a))) (q (q (w 0x1d8405a810119ba 0x504381897b0eea 0x1eac3d0879f0f52 0x2a7c729854b09f6) (w 0x59c4808d8f185a 0x4344628905115a 0x2d422488ac816b 0x36e205ac8fd1126)) (q (w 0x41c05990950736 0x25ec2a588c50266 0x1dd43d586bb072a 0x240447e8d8f0f3e) (w 0x237c1f08ab28167 0x34c16b868d0f9a 0x158405987f70192 0x1aec4b78775072a)))) (q (q (q (w 0x1e843cf83c50e2a 0x363c2a584fb0f56 0x2bc05a83571202 0x22b448288c51206) (w 0x1652023c103008e 0x85a057c7a113b2 0xb3c31d8b0b0132 0x15342cd86208133)) (q (w 0xc3a059c0470c96 0x226c31280dd0c56 0x2ce281888d0166 0x41ec0b68c8b2111) (w 0x1ea43b087ab0d76 0x22641d580e106ee 0x1a84446889d112e 0x1e844b789d90f56))) (q (q (w 0x31ac28840b58c52 0x192c0598c6b016a 0xf6448740b3808e 0x27d40a540b59242) (w 0x2ce02380b301a7 0x6640be84af18d9 0x14c4297851b0322 0x2d24322853b0aca)) (q (w 0xdd42ec85dd089a 0x119c23082db05d2 0x261c4ec829d0826 0x18843cf87750f42) (w 0x40e1298a1281c3 0x1ec081846b0285 0x10ac4f0416784a6 0xb3c06e80e08333))))))))) (q (q (q (q (q (q (q (q (w 0x11c32589fb0166 0x2ce1778913122a 0x19342ec827d08c1 0x27644d88567196a) (w 0x1e840598911130e 0x11c32582ef0c42 0x153406089128167 0x2ce023864b0166)) (q (w 0x386129807b0389 0x19141c885d9113d 0x261c4ec8b071132 0x5e44058102841f) (w 0x31c1c882910fba 0xa2c7a5820f1bf2 0x18843d487610f42 0x113c23d87fc84cb))) (q (q (w 0x192c132820f1972 0x261c44680470166 0x1e42132c6210f42 0x18843ec87a90856) (w 0x1ce4489427d85de 0x604070827d0a9a 0x11c32580b50166 0xcec121427d902a)) (q (w 0x34c13e42998c36 0x99405a427d808e 0x9f4635864b01a6 0x7b432640b5808e) (w 0x16242b38cb50e3a 0xac40c88eb50b16 0x2d430d833104de 0x25bc4c3877506ee)))) (q (q (q (w 0x24443d0879f09f6 0x188446489151226 0x2cc13e8c6b05de 0x224a059c0470c96) (w 0x2cc481854d1bf2 0x148205ac0470c96 0x1a843818bf7085e 0x3acc3cf87750f56)) (q (w 0x7b613186230f42 0x7b416d81050ee1 0x3acc05a80d90196 0x98c28188c5120a) (w 0x188c3d587030f42 0x2cc481854d1126 0x2a7a05ac0470c96 0xa22132c2831476))) (q (q (w 0x32c0b6872d01fa 0x189c3d4876101b2 0x59c0cc87d684fb 0x192c05982cf0662) (w 0x2cc47f8815008e 0xa0e1e987f68333 0x2d605980b50332 0x5541af820d2149)) (q (w 0x128417480048333 0x35ba002c8d51432 0x32c0f68eb305b6 0xa9c0108211000a) (w 0x1a8447e810d1346 0x1eac3d087030d76 0x231448282630c46 0x140c32589030a9a))))) (q (q (q (q (w 0x52a002c0b3008e 0x186c0798f290ac6 0x2d400281ed9126 0x2cc481854d059e) (w 0x2782002c0470c96 0xcc0b6836d084a 0x159c66a8de51a92 0x261c4b784fb120a)) (q (w 0x18843d487610f42 0x23fc481864b0a9a 0x2cc0028901008e 0x23f483387de816b) (w 0x340c6b780cb192a 0x25ec3ba849d140a 0x1c0c35d86a1130e 0x20243d587a10f3e))) (q (q (w 0x241413186230ca6 0x240c27d854d118a 0x2cc00289010ace 0x2d40f680470c96) (w 0x2cc481854d059e 0x38c2002c0470c96 0x11e414881c1033e 0x31c034809f0302)) (q (w 0x23f4086899119be 0x224c31187ab0d76 0x192c481854d059e 0x2d60598047000a) (w 0x3524019808706d9 0x16242b38cd51bca 0x261c3ba87611d6a 0x1e843cf87a912de)))) (q (q (q (w 0x30140c889051b1e 0x7b648084fb04de 0x2c2c68c84d71fc5 0x23fc33b8359048e) (w 0xa64602819d03da 0x186c198826f0676 0x2cc4818005016a 0x1602382cf0c96)) (q (w 0x3742cd88551131 0x1e844ec87ab0d76 0x227431287a90ec2 0x1d40d940b3912e) (w 0x9540ec81c5037a 0x2cc06e85be816b 0x28e413240b3800a 0x143416980dd0c4a))) (q (q (w 0x1433a80b30662 0x2ce02380d3008e 0x14f43fb41b3861a 0x1a844d18e670612) (w 0x168431287ab0e06 0x6cc21e85d311fa 0x19d412a88151126 0x2cc0f58047000a)) (q (w 0xdc45df82828367 0x2cc0d983310a1a 0x11c002867503d6 0xd641de80b48167) (w 0x16c4031867504aa 0x306c2208158816b 0x354c71885a10ba6 0x209a0acc28b0cea)))))) (q (q (q (q (q (w 0x56405a41b38462 0x11c00280b304aa 0x10d2002c1b3102a 0x60c400404788de) (w 0x2c1406088ae8167 0x74c2ff83b2816b 0x159c24e80fe8183 0x98c06e883d08ce)) (q (w 0x1eac35086bb0e06 0x3fe31287a113b2 0x7667a580e10fa1 0xabc06080650601) (w 0x74c2ff81a50662 0x7ae05a80051122 0x37463380af0c49 0x91c0a140af8aaa))) (q (q (w 0x169c21c8ad900f2 0x17fc13b898f0752 0x74c060878f2092 0x7ac0578331034a) (w 0x2d400281b30c9e 0x223407f8918815f 0x1e7c4bd86af053a 0x66c48740ff8c4a)) (q (w 0x148c05780ff0c12 0x37441e40af800a 0x18bc2598e1a81ff 0x261c3b0864509ca) (w 0x159431287a10f52 0x38c12e85cf083e 0x2bc12a86750b32 0x2d406980b5000a)))) (q (q (q (w 0x10c1f68092815f 0x60425185190a3a 0xdd419e409389fe 0x128c28c851d0aca) (w 0xa5a05ac4ff0302 0x68402181e304e2 0x13fc3cb81810946 0x9c414941eb8366)) (q (w 0x8c627f83ee83db 0x99603a80790871 0x30ac74480a11411 0x223421183c30dda) (w 0x18943d586bb053a 0x167431240a1884e 0xa2644683c88507 0x16c414e888d03c1))) (q (q (w 0x18943d089871972 0x11e05a80468557 0x429a167cc670aa9 0x13740e0829100ea) (w 0xad47498a5b02f2 0xb5e30c826f034a 0x43a167c0b5059d 0x406488810d0202)) (q (w 0x43e2b384590bbd 0x40408784551231 0x2d4312879f12f6 0x6cc02382d7059e) (w 0x225a023c0af000a 0x1eac14787150af2 0x243c17786251fb6 0x1402389231162))))) (q (q (q (q (w 0x2e842544047815e 0x14475844b1122 0x78c10e8438816b 0x21f440081a11c2e) (w 0x13fc3cb81810946 0x40628b86190c9e 0x6cc05a82d70371 0xaac02380af000a)) (q (w 0x12cc0c940b5808e 0x23b416b889717fa 0x11c05a890f0c4a 0x11e05780050366) (w 0x23da05ac26f03a5 0x2bc04988ef021e 0x13fc1dc41a1800a 0x83c3d090c28373))) (q (q (w 0x1d42107cc671132 0x47c7298149009a 0x41464c816d09da 0x1aec4ec87611916) (w 0x1eac3d087a90e06 0x83c087892f0c4a 0x22340d0864b0372 0x140578047016a)) (q (w 0x43e7a587d8809b 0x4b4100827304c9 0x146428e83ed0b02 0x52627f81810946) (w 0x243c1778fdb0126 0x2bc002864f009a 0x31c4d2404d808e 0x1d6c16989d90a56)))) (q (q (q (w 0x107c2b284ed15fe 0x38c051825d0b9e 0x16c412a86750b32 0x14023833f009a) (w 0xb5c4754047815e 0x27d405780050366 0x23241e4404d808e 0x138c1c78093922a)) (q (w 0x27d430f8cc1009a 0x4040f5404d808e 0x132057c6190366 0xba023c04701a6) (w 0x21944c984a10ace 0x10cc11686cd0dbe 0x1a8438a8a0718e6 0x1d843d089870f56))) (q (q (w 0x23f417086250f52 0x23fc4628905115a 0x452017c0471212 0x17fc13b88e91172) (w 0xcc40d281d3055e 0x3aea026c047000a 0x84432c40e38196 0x268c06c80cb16b2)) (q (w 0x25ec47e819b021a 0x18943d5879f0e06 0x148c026889304c6 0x11c47f88c5000a) (w 0x42c82f402f805e 0xd14184846d0d5a 0x1c54350898712f6 0x1e843cf8e7b05c2))))))) (q (q (q (q (q (q (w 0x189448083990f56 0x22b45ea8e970a7e 0x18640d98b0d034a 0xbc2cc88c5120a) (w 0x13602388fd000a 0x32c5ac90352079 0x4344d184b301b2 0x1c0c4bd81930336)) (q (w 0x98c31287ab0f3e 0x148c47e804d1126 0x140178047118a 0x5bc2f08820805f) (w 0x8a402781bb08fe 0x32c1a580691e26 0x41c5588efb212a 0x1e7c4bd86bb118a))) (q (q (w 0x1eac38a82e11816 0x140d289090c4a 0x1efa026c04711fa 0x30140cc82611372) (w 0x13445686770662 0x69431287ab0d42 0x11c00281b30c3e 0x2edc729404d805e)) (q (w 0x32c5ac82111e02 0x268c0cd810d01b2 0x1e7c381897b11fa 0x13444986250f56) (w 0x11c46280050a46 0x17dc2048a60809b 0x6945ea853f19ae 0x1c543818b4d1126)))) (q (q (q (w 0x23f443f85990c32 0x134339801f115a 0x38740238005005e 0x136023830c805f) (w 0x140d982d711d1 0x1122085c047005e 0x11c085804d09c6 0x31c0a4809e809b)) (q (w 0x23f40868a9f11d2 0x42c449804d115a 0x11c002864f1212 0x5a4293409f805e) (w 0x694749833514b6 0x39a40c9410b84de 0x107c47f86250f52 0x95433a825d003e))) (q (q (w 0x224c47e804d115a 0x14017809f0216 0x20f2002c0470366 0xbf407a402f8276) (w 0x147c02140478946 0xa2c3928756809b 0x3d61d1883c813f 0x2dfc32680310dfd)) (q (w 0x32ea018c9870826 0x15ec08f410b85b6 0x15aa08ac2631ad6 0x31c54f413b99f6) (w 0x1d84173822a8293 0xb5408a41938f52 0x6ea08aca951bee 0x6400041a18302))))) (q (q (q (q (w 0x247a009c01d0026 0xb4c0b781810352 0x3a413986e3052e 0x60c0e24019892a) (w 0x19d422b401d80f2 0x6a60be81c48307 0x6ce5e986571451 0x24fc2a483cf11f1)) (q (w 0x50c184823c8373 0x4c03d825302ce 0x714038821e83d7 0xb4c0b78103037a) (w 0x1c6129897916c2 0x260416d83231451 0x4141e18f2d208a 0x3cb417490448207))) (q (q (w 0x40e08283c30206 0x3dfa079c01301e5 0x91c7a9420f8026 0xb8a108c01317c2) (w 0x262a10ec587098a 0x129400a421f8ace 0xba436d4015895a 0x2c14485422b85b6)) (q (w 0x5ee03c817a847b 0x13d20f1c01303c5 0x4c718425d8026 0xabe0098bbe8557) (w 0x1502167c01314b5 0x4c64942d78026 0xbf6009855885c7 0x2f1a180c0131aa5)))) (q (q (q (w 0x4c7a9430d8026 0xc460098d78861f 0x1c6a18bc0131619 0x4c35843358026) (w 0xd5e009902c867b 0x2492166c0130599 0x4c77343718026 0xf6009803c8727)) (q (w 0x9fa165c0130595 0x4c14c427f8026 0x66600981988533 0x5620b3c01302cd) (w 0x4c29e41598026 0xd3e009834e872b 0x482104c0130411 0x4c0b441218026))) (q (q (w 0xe66009852482d3 0xada1d1c0130a71 0x4c19d42b78026 0xea600984dc8677) (w 0x12ba13ac01304e9 0x4c08043ab8026 0x40625c8d108027 0x2ce21d7c5a103c5)) (q (w 0x8440cc43b38ce2 0xcc7c3421182aa 0xee624388fe876f 0x29dc2338b491a55) (w 0x84c52f87bd13d6 0x1bc437b86a1134e 0xef6318829d111a 0xf060de88810389)))))) (q (q (q (q (q (w 0x9fa1e2cb051205 0x3f9429f81d10b52 0x74627f861d034a 0xbac4dc89d11961) (w 0x1d64599854484ff 0xe425e84310242 0x246c4a981451216 0x1f145548f3a828b)) (q (w 0x4721e7c4d11c96 0x48415a806901f6 0x1ef40d2861d0d76 0xacc65882611146) (w 0x18c406a82eb04fe 0x242a13fc9350ace 0x259c0de42b38906 0xc3c1a890a7017e))) (q (q (w 0x9dc03a8e93056a 0x187409080791a3e 0xd460aa81a50422 0x8345fa801d11ad) (w 0x13fc45c8fe5065e 0xf3a197c61d034a 0x74445143cf8896 0xfb6587890a87c3)) (q (w 0xc7c0b88ef70df1 0x238410989a3158a 0x24d4318891b128e 0x51449442138072) (w 0xd46451814586a2 0x1ec413f88050426 0x26c43de86a10e06 0x254c3188039126a)))) (q (q (q (w 0x201470783508427 0x1ef4381821305d6 0x18c401c89351362 0x6947f2421392a6) (w 0x383c10388a30c3a 0x13fc441810b1452 0x1c0c4bd89a70f76 0x1d1c39e8a5f126a)) (q (w 0x2db423085670ade 0x84c48580dd0896 0x253c48d894711c2 0x84e49f89530c62) (w 0x5144518fbb0df1 0x254c48d827f100a 0x23e449f8039129e 0x112c5b64145917a))) (q (q (w 0x15b40a2890b01ba 0x253c48d88f90426 0x51645e89530c62 0x8aa109c3631235) (w 0x410c192874b06d6 0x18c4131810d082a 0x24d41f08451098e 0x251c1098d0f0c92)) (q (w 0x24fc45e8631129e 0x9fe48d814512a6 0xe449a82131361 0xa1439e42138c62) (w 0x84c48580dd08c2 0x246c0a2845104fe 0xdb20a2c94f12a6 0x379468e82138066))))) (q (q (q (q (w 0x159c27d8a5d218e 0x117401c81b9126a 0xfb42918631128e 0x27bc3b68e4b099a) (w 0x246c3d887b7134e 0xe41e7890a84ff 0x23e413f8d0f126a 0x253c4a9891b028a)) (q (w 0xe46e4890a84ff 0x27644c38d0f126a 0x9fc228906d0f86 0x254c48d814511f2) (w 0x246c4a980c5129e 0x13c02a8dd8828b 0x1c0c86c4055892e 0xe743b2885f17a2))) (q (q (w 0x98c02a816d0842 0x1846f3874d021a 0x253c4a388e10122 0x15648d88a3021a) (w 0x260a13fc48311f1 0x27e421b803f0612 0x51433b810d11f2 0x112c1318779100a)) (q (w 0x22f448d827f1216 0xcac2218746807f 0x201401f83f308c2 0x242c06e844b0ef2) (w 0x19dc131891b04fe 0x242a01fc8bd028a 0xfc259848316ce 0x23e445180551252)))) (q (q (q (w 0x48201fc91b127e 0x193c0e9827704ca 0x22f40a2803900ab 0x48601f893f11f2) (w 0x6942a282530285 0x27643ad8f4b0fc6 0x253c090890b161e 0xfc48d893f11f2)) (q (w 0x5ec0464285917a 0x30402a80f704ee 0x21dc30c80f303a6 0x48419886770656) (w 0x24fc01f82851252 0xfe47c88bd028a 0x236086874f0205 0x232060cdaf1315))) (q (q (w 0x251c47080611bce 0x6e448d8711021a 0xfc4a780370a46 0x3e24485408d91f2) (w 0x23648d810d011a 0x25bc08e837b218d 0x3de3b2875b0d76 0xe449a85670181)) (q (w 0x246c083894f1236 0x23e401b88f90122 0xb42b38e2c8073 0xffc82782870436) (w 0x1d1c36082eb0272 0x3742308a5f0f76 0x59c402402d8896 0x255c7a587e3005a)))))))) (q (q (q (q (q (w 0x23e44a7894711c2 0x2344518331007e 0x1cf44bd88bd028a 0x37423089d90eb6) (w 0x246c01c890b0896 0x3c4c0418366805b 0x47409c839f004a 0x41c77780b708fe)) (q (w 0x251c470880505d6 0x25ec3a386c10d76 0x112c06e84610e7a 0xb449480f31236) (w 0x228c30d80391216 0x51445e803f011a 0xb6200811e804b 0x24a201fc0911b61))) (q (q (w 0xe411e408d84fe 0x2b7c83b4025804a 0x29dc6b786930e02 0x183c3d886f10076) (w 0x18c413180d90196 0x267418f8325097a 0x3b3c4bd8de08073 0x168c4bc89b50de2)) (q (w 0x4341ae839505a6 0x20cc40282550cfe 0x94241890b04c6 0x39b448d40b79236) (w 0x2012081c6bb0eca 0x48648d84bf0dea 0x63c0a881ff04a1 0x1a403681c50fc6)))) (q (q (q (w 0xd9c01180d9023a 0x11f42ec8121131a 0x251c4bb8eef1dae 0x24fc12a84bf020e) (w 0x40c49a88bd1236 0x2bac01288f9006a 0x271a081c91b097e 0x41c081890b01ba)) (q (w 0x2602081c91b097e 0x386c184849f165a 0x54102863b173e 0x214188881b0b9e) (w 0x19d416b85991cca 0x242c4a98805006a 0x228c7c782fb0d46 0x22f412a88f9020e))) (q (q (w 0x21648d8103004a 0xc3c05f81ff028d 0xad40738015055e 0x242c402813d1d26) (w 0x347c0298da304ee 0x3f3c0de895300f2 0x18740d283170936 0x238412a8103010a)) (q (w 0x246c45e8025128e 0x26d4763405391f2 0x2dc2e98e650cbe 0x9421e867f04aa) (w 0x14c49488bd02aa 0x120c4858fd512a6 0x246c08382bd100a 0x21647c80531252))))) (q (q (q (q (w 0x18c4159844b17c5 0x23e46ef85651236 0x83c40282550cfe 0x22f404288a3004a) (w 0xb8a05bc0531252 0x60c286820309de 0x377c05b89530c36 0x23e445e867f04aa)) (q (w 0x228c01280531252 0x8046ef4025810a 0x14e33983710496 0x120c4858b050049) (w 0x21647c80911252 0xb840428e5f1235 0xec477c4085804a 0x16640d28e970a7e))) (q (q (w 0x41c01f40918c36 0xdc48d802505c2 0x23e404280dd1216 0xde12381e2804b) (w 0x194201fcadd12a5 0x19bc5764085955a 0x39e123880a816f 0x40e26481290931)) (q (w 0x1fd4175805711d5 0xcb40c6405791da 0x1aca090c02505d6 0x163a094c11f0152) (w 0x17b46118c010832 0x2a6c09ec62d0bce 0x121c30b8011115a 0x58435a8f34828b)))) (q (q (q (w 0x1fda06ac12101aa 0x15c01284870e72 0xee206ac0d50ff2 0x15c06a87fb01be) (w 0x28841d94057804a 0xa847a440d5923a 0x9206fc587134e 0x9202bc05703b6)) (q (w 0xfd401241218592 0x51c16288ec828f 0x23c20b0c025090e 0xaba0c1c011090e) (w 0x12fc090418d8666 0x3cb438b80f6831f 0x379c1e1872d073e 0x23bc275868f0e9e))) (q (q (w 0x184c1d9810700c2 0x230422e88fb11e6 0x4840b08183031e 0xd7a030c8ab004a) (w 0x94c3388361031a 0x4c445588fb02a2 0x58402b802500c2 0x1e403a800080c3)) (q (w 0x94243806080f3 0x23aa030c0250136 0x25ec02f40f7897e 0x10343b287590d76) (w 0x5f85c2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,1918659562391637983241),(2,17114497145),(3,108505150873358752861700110),(6,1805979735667294212),(8,2040039),(9,9408924972111030198324),(10,121510330744989),(11,9150616501986083668020),(12,1032509700468880635174532677684),(13,1085491219885859020),(14,125907571703941),(15,9445881516150925041857),(16,11364455386441161293829),(18,16643981365),(20,267917185646780748361289248947909222021679371046141957),(21,8053940326),(22,35737684852756),(23,841872979638681768753896267796),(24,15385089015613317677100),(26,132506520821961),(27,106115355779246),(28,2576128494085509559736035585728533),(29,14020912671778255814701),(30,8449478081103512387636),(31,628948497785444761346194767894),(32,15237582622516214161430),(33,73752924623208216073109653),(34,6896281738756178232941160849121286),(35,8449410521610939695156),(38,604183957996758822214448619572),(40,886458763716739102561779728391),(41,77077913344508113330823304),(42,77077544423125892612939829),(43,10469965877),(46,136901412159542),(47,874019823801056255073164206133),(48,72543814277555471272902709),(49,869295341517537332),(51,1035937327917334664),(56,6247551668680171883895756744482869),(57,8523332621290379026567),(58,13490004103),(59,8301940153461960220805),(60,13490077833),(61,13490069641),(62,59380138205271),(66,38387896273766103323918406),(67,193521630584909),(70,136353737015392),(71,15237582622516415488022),(72,631422266339562392689642496148),(73,66526225375287),(76,77078282346933684381294735),(77,136904231788640),(78,71282143448725748070671991124602830866),(79,72543998654944558195810356),(80,20106723611852411243351442520497553425),(81,140195249438784),(82,53331682836500),(83,1842030526073380910),(84,124826276857168573766492182),(87,9408924972111030288436),(88,4685981958111746310204),(89,1099005318040985733),(90,1148544911525994548),(91,3579091736498079801373),(93,16711950536),(94,1878060422603907092),(96,486442092378906646),(97,1144051208039678036),(98,69824827367477),(103,7221340040619295027379512805720073),(104,14020912664082144206868),(105,1013426477343907925),(106,1121522214249676886),(111,1022576860013929463193266602039),(112,110513871945873),(113,2068969206700267092929646004609028),(114,86321663205428),(115,140200686117041),(116,117107988783156),(117,86321663090740),(118,117108525670534),(119,117108525670452),(120,117107988668468),(121,77078097879504493567467677),(122,12544330961208448688148),(123,13422567519),(124,572024230133899351),(126,218257487486980),(127,66527701934133),(128,279807395686176675921849172014),(129,1878051078231703581),(133,25501851701),(135,1585346241255710806),(137,31435871780660140451487751),(138,3568541233080838878362222924260596980803608596),(139,1878063174000615492),(140,136904298725440),(148,38387564200849228427345940),(150,1031430429486719028),(151,9224371956933029240979),(157,6490650879657268016648745269076017),(158,633902378322701699530760921271),(159,229256429215789),(160,1697904891965546503),(161,11812520072),(162,631424684523157430384135405632),(163,109959216676917),(164,10000211990),(165,1013426477343907926),(166,1288056434617171990),(172,77077913236405778549964852),(174,1540353673946349590),(175,1878068120661958733),(177,85842883480326750016806972),(178,959372834509135924),(179,7416460416825209102481),(180,16174760113),(181,1157562001888428096),(182,193521630584911),(185,8523817068),(186,1315079681447600132),(187,36574138591451586067177525),(188,11611185204),(189,1080989818140393605),(190,15369347237),(191,11074052148),(192,15369281588),(194,102769025321353052380839956),(195,8302030241950000717958),(196,102767402561873950525792308),(197,671110017394835484),(201,1697910390262341661),(204,1153045212618539165),(205,4464571480832150511636),(206,12282355879),(207,11745419399),(208,1031421082832273460),(209,12282290311),(210,15503646887),(211,15503515783),(212,125905893957768),(213,7084252333680798203926),(214,140754200477748),(215,4685981958111746572348),(216,13245334264205454123073),(217,519972560299817519759766127567471764783148),(218,487338521435333821470807615610590740463670),(219,4685896380920115945494),(220,9150621005580275163241),(221,96768164659336),(222,11812520100),(223,13208377720165559361615),(224,11141415048),(225,96718751587158889660424247),(226,11812503688),(227,32704912998315856624469724559587844350449868529693),(228,1117016415598936150),(229,18611342099260499994968268333807779889),(230,47834460512285),(231,1769972931565568044),(232,76775645023141754605936823),(234,16712081601),(235,208920095055925),(236,871570543300606306396618367030),(238,1080985420899664029),(239,314470926044064373018454573122),(240,36574138591449935994437687),(241,12483674284),(242,1080980466318188597),(245,33400768352283026146096829674994573406),(246,1098981675722113076),(248,11363685274753373151252),(249,9002970472558433034292),(251,77380624270623806024188077),(254,14228717665),(256,15906218120),(260,7047507517102942773384),(262,12953460911),(264,1153045212618481821),(265,32039855012066195602448421),(266,1396163717200535605),(267,131956026753228),(270,4685981958111478063124),(271,549501283724959838),(272,933445177185391090599784366145),(273,1076457079710187656),(274,954868680629084224),(275,125906363514932),(277,1783483730649063470),(280,127008962543668),(281,13577600837514064396368),(283,15089724909611687182352),(284,1860056472005304399),(287,11879702673),(288,15101239382),(289,125906699345972),(290,8892344059559652221088),(292,136905305530480),(294,11812503561),(295,1031432077814431796),(297,12953460881),(298,16174817457),(299,16174686353),(300,572019281996030039),(301,33854018585800178959499308),(302,103915527053364),(303,69293656063182660708832301237662138421),(306,1040442024640192638),(307,1116962534630006839),(310,102769025226775806978719749),(311,12282388532),(312,12550823988),(313,12013690932),(314,140200014872726),(316,116554004439093),(317,38387896246749454301323311),(318,164715443085367617087998382205174255099921),(319,136354543083640),(320,239463482126563849794418520584874804671038947357761580),(321,66527567552567),(324,819721659748982839),(325,106115556941876),(326,35738087776278),(327,127008962437172),(328,103365100077108),(329,1098981675118133300),(330,1098981675118002228),(331,1098976176620339252),(332,1148543812014366772),(333,7821991497737477562423),(337,66527433597015),(341,106115557081140),(342,4362526773),(347,9445881507352281227316),(348,609129370887500983591545225351),(351,6936836650514047664979981656702980),(352,262462330902642123870004674578),(353,1013416031312355440),(355,32040334703977153335582773),(356,16711852118),(357,138000387440692),(358,105015240130715),(359,140200551833772),(360,9224227824150619832372),(366,25501851677),(375,66527433515093),(376,106115557187636),(377,16711688304),(378,103916399468596),(379,106115557072948),(380,572017632325853239),(381,69825498374197),(382,959364588843016244),(383,3210116313280856645670),(384,1148550409083945012),(386,5839167508),(387,9445818458605624852591),(390,9445746381770133455005),(391,106115691372716),(392,77077913358002968488968349),(406,5704745013),(407,76775645023141754673045687),(410,1153054009718202557),(412,13134550210374361653293),(413,1107991623890296884),(414,9187347844052431306804),(416,38387564200831634429632560),(417,14020966714974589665325),(419,136903493484640),(422,277331515718263861816842534956),(423,77078208303230768561193012),(425,262463238002884746258285780996),(426,139646433239125),(427,12819341489),(429,229255422844996),(434,32039855012066195602448405),(435,262474421489161483201370275844),(439,103374595022301687643037749),(441,8301989666117410021431),(443,107598567378292548068614221),(446,32704556170029883141271583867050285066336753565714),(447,38386973832963681686052886),(449,8523817057),(451,8264843959346146222135),(452,1157548812715696310),(454,2150190459327278751542655389589525),(455,954863184681631798),(456,15385251152348003999796),(457,9076694401208206639236),(458,77379554359468629979152541),(459,1026937276964839556),(460,837766298721116212),(464,132502762094644),(465,77380661425349872177651920),(467,1121500773102034996),(468,9076649365211933098148),(469,1148520721599004838),(470,210015244443713),(471,1148550412171165868),(473,1148554810687791297),(474,549498533872025629),(475,762659319474357775914693468197),(478,420610109240040555389812943361530340409364),(480,1035927981665927332),(481,15053020595190753755202),(482,1035944469373394997),(483,1008922871139590228),(484,544993833457819703),(485,4685936918815998222391),(486,1144050659022520440),(487,572019281995948117),(488,1540278906820091926),(489,8120606749),(490,207266130042957),(491,792318199059693735408094863382),(492,544997684231725141),(497,4686017988555683930167),(498,105563585953853),(499,228706002673681),(501,7564052382712339865754),(503,125909249589300),(504,1157562006384918624),(507,188022797295686),(509,73751042703977494428295220),(513,1121500773102043188),(514,132504104517768),(516,6491004975546894130851348884332609),(517,21103766337811040899765554716277588012),(518,62128917159996),(519,33854018585813373099032620),(520,572010484828979222),(521,229253879136276),(523,53332622925884),(525,1121499673590276148),(526,16710942806),(534,1490967),(536,15238051037011849756759),(537,114859760166772155756224557),(547,1540298698364862486),(551,36573917189982056488558621),(556,81921737326677),(557,237500216344596),(559,7748194942241286634869824764084240),(561,382838955621646348),(562,267426484357436309217093320724),(568,130857387499655),(569,127008962683013),(572,1035927980860309638),(582,16712114228),(583,32945590051500394952376348),(585,1531276106215890964),(586,16443416628),(587,32040297760945562395926534),(589,127005875372168),(593,16443547700),(595,959372835784204340),(597,1098981675453677620),(600,554644290392720721813535465492),(617,38387305910391853193617452),(620,3984789487985929674774),(621,572004987136622614),(623,140204444623077),(624,1697903792789823493),(627,13134550210374361587757),(632,1121499673590530100),(633,1031447474265260128),(635,1143983582705680469),(636,140754199961652),(638,153936392798215),(640,15436906723),(642,1148524020133707828),(643,8486511197329034125408),(644,73751559406502079957729332),(645,614092010897345122198344368180),(646,9445881516148374601911),(649,13134568226422339477509),(650,1085478024068391047),(651,1148550411634417799),(653,129757741613220),(655,124807187562548),(665,1153054011127627949),(666,124805576818740),(667,69824827531319),(674,1117003217701371920),(680,1098981675453546548),(681,53332152950839),(686,69827108986933),(689,66527433515028),(693,2292174755704676234238833057022001),(699,572023680109650007),(700,1441218408326111287),(702,1121500773101920308),(703,1121499673254731828),(704,131957301805228),(705,1031422181739896884),(710,567609765519758759037375278585479487143980),(715,13909236890928232718364),(722,109959283482679),(725,9002853371271070253108),(726,11812503591),(727,4464616515728912588820),(730,1148522921024938140),(732,140204444229684),(733,111225640025578959729721392),(734,13577312602188096577573),(741,8265006083984794845204),(751,666599272888442932),(753,1927607717301207090),(754,135800693096500),(756,76775866442592142153121844),(772,1008859098793811989),(793,176475978784806),(796,210015244501051),(799,9113723013288842002484),(800,1098981673708707892),(805,16107708528),(814,125908376657972),(820,210015244443710),(823,436900846472011805),(835,1751936540138848260),(836,421967749342159459622661977500297076244501),(838,1787965337157812228),(840,1751958533056086060),(841,1823994134176776196),(842,459410047710519335),(843,1842008532686258180),(847,22885007420),(848,3547445),(853,4169450606599229415441),(859,3449113),(860,3514649),(861,3547417),(864,3547421),(865,3547423),(868,3252517),(870,3350821),(875,14646976032994075500562),(877,1783483730447679532),(880,14499618272979467206722),(881,117110606028852),(886,14942340130748496445506),(887,1878068121400131634),(893,1148524020133584948),(897,3547447),(898,27985436732),(899,6752310062980900307046),(900,208915397091357),(906,3547457),(913,3318087),(914,1080950232232017972),(918,14610298737421724516418),(923,277330608654923736974124138512),(924,6510272597),(930,572016532612694076),(932,279253416017051656),(934,436900846740488214),(942,66527433597008),(944,3514721),(950,3449189),(951,3481957),(952,421967749342159459622661977496996930535428),(953,16107044928),(954,3383655),(957,1031441424602669108),(958,137999716352052),(959,69827109462117),(965,72543961761470703555387444),(966,1031441425274011700),(969,3481969),(972,9003092097790079803588),(974,116556756058167),(977,572023680109404210),(985,75566940623001156706558099),(988,252559717245803276298761584644),(991,1117016416874364956),(995,12618144956902162350135),(1001,572023680109387824),(1008,116556286443604),(1029,140200686117036),(1032,15100477526),(1036,28412966863738020437475350),(1038,954863183070945334),(1039,2251609936497299083896645445173292),(1048,69827109249089),(1051,210015244501039),(1055,139654687866964),(1072,1711434935388610605),(1073,391859902328791060),(1082,846789374361613980964590379047),(1087,1148550411634614491),(1089,14094852773211485651023),(1092,4685855845774891655188),(1094,1491011),(1116,1040455772226904199),(1123,4685909891720541642807),(1127,572019281861730359),(1129,9408969986661927780404),(1155,15385071003414905135125),(1186,14093884496544365289527),(1190,227056332455986),(1196,8855473083358559150134),(1200,210015244501054),(1202,1540282755446382614),(1207,3416421),(1213,3383639),(1214,3383607),(1215,35737819201544),(1218,103363288014900),(1219,3416445),(1222,549494686386733133),(1224,153937466810388),(1229,4685909895567288754198),(1230,572010484828979255),(1231,1540282755446104086),(1233,1396163717401862197),(1234,186922815889428),(1235,3383679),(1237,69824827367484),(1238,1540278906820018231),(1240,208915397484645),(1242,9150598491985956544632),(1247,136902083248192),(1249,572023680512360510),(1250,11437553349376742924335),(1251,423386199433068564),(1254,1711434936193818669),(1255,572024230268117086),(1258,2941271),(1260,3416405),(1265,436895898468384797),(1266,1144038014638342265),(1267,508960088569380881),(1270,28723593276),(1271,3449173),(1274,123703179010133),(1275,175930383802428),(1283,66524816048176),(1284,66524816064560),(1285,8486529217774857560160),(1286,4685909891719199383600),(1297,314473646385435442613838397520),(1298,69825498456117),(1300,262470492037476332793191841836),(1303,1148522920622260288),(1312,170979897286676),(1318,17046683732),(1319,103374595819432222470094855),(1320,4464598511778850701372),(1321,139654688678014),(1327,3514709),(1335,69825498669118),(1339,1819512527466643500),(1344,104465886683271),(1352,208914793406524),(1353,38387564223371075929227312),(1354,1261074419808641029),(1356,226503757905980),(1358,170428664832038),(1359,8120352788),(1361,131956697792621),(1362,1031448573777617060),(1365,572024228724490305),(1368,18791194644),(1371,69827109330999),(1375,67076719624252),(1376,67076719509564),(1378,1387141674270367780),(1379,32040223973969267557703684),(1383,69823350931511),(1384,1441221704109449264),(1389,25502253107),(1391,3514711),(1393,27985395820),(1394,1860040527677186103),(1395,27649646686),(1399,572010484829167686),(1401,940872817421031300909836484654),(1405,25502408764),(1407,59380138115132),(1409,436900845264027708),(1410,5704785973),(1411,1080989267109191734),(1412,2398355982998929981462),(1417,46734747287572),(1418,382851049779789832),(1419,9445818464106672947404),(1420,549498532529684540),(1425,1010273924179175291839989817410),(1427,1711434936193916973),(1428,175933739245628),(1433,1585329197751713809),(1434,25503309946),(1436,140754200477925),(1438,73752924623181822558904340),(1442,1085498366040080493),(1443,170427993702438),(1444,208915397189701),(1445,207266465456215),(1454,235853767778391),(1456,1387155418165714980),(1458,819740899793092629),(1462,549498533872025620),(1464,226506643775508),(1467,186922815889437),(1472,4169450606599229538352),(1478,109961632456725),(1481,1387155418031472676),(1483,25502916716),(1486,14093884496544566927454),(1502,105565801275548),(1505,572003887423651869),(1515,73752924623181824371146837),(1518,25502113852),(1527,1107986125592977431),(1533,69827109388348),(1535,140204444647649),(1539,572023680109625406),(1541,1441214007528095761),(1542,8855473099851636269140),(1543,8120336392),(1544,126458065109075),(1546,544992735355494422),(1549,9445818464106471563440),(1558,544971292731105302),(1559,1108016912255041711),(1560,604187283170069161690155950244),(1561,13208364209916567396390),(1562,47834460299286),(1564,69824827367453),(1565,1107986125593821247),(1568,572004986935320598),(1572,572004987136606237),(1574,116558702747783),(1576,436900846740586551),(1578,819740898450972726),(1581,109961632292925),(1586,1396163717603188774),(1588,1026930674324349033),(1591,109963377123391),(1592,66524816007197),(1593,123323420617485105863778370),(1595,32644834507272616415625236),(1597,1878060425221546020),(1602,4685981954812272091156),(1603,123314603042287727034376258),(1605,23623114843),(1608,69825498693694),(1610,170428463505427),(1611,193522570109019),(1612,18791178259),(1615,46733405380628),(1617,1860056472475148343),(1619,13208949690512576405571),(1621,14094708658021262041135),(1623,170428463505458),(1624,1711437684973281340),(1625,114851937648368659401637916),(1628,3113067),(1631,1720444884831576111),(1632,1117016416874659904),(1636,15385156571807825543213),(1637,77380661380305077797257391),(1638,25501900859),(1646,108211847831768195333365839),(1649,13134568226422474448964),(1651,210015244607582),(1653,66527432966152),(1657,175930383802427),(1661,21475369019),(1663,1026937276494618756),(1664,1085493418036633764),(1665,108203030288100962167349295),(1671,208915733028965),(1672,34156176199688194714189870),(1675,292768064666255380),(1683,69825498636348),(1684,8523620412),(1687,9408956494009484279928),(1688,193520556679185),(1692,940867074765187757585522548742),(1698,2398355985748178911254),(1700,25502253147),(1701,7583834157),(1702,572010484829003831),(1707,1824004582758588422),(1709,8120967262),(1712,140204444647665),(1715,56826647007790112698964401252586405894),(1716,229254953082957),(1717,11437445232199360462895),(1719,421967749342159459622661963987299036446724),(1726,124826092322162295106363431),(1731,176477455179783),(1733,1711434935858372661),(1736,15237402456538739040278),(1742,436900846740586518),(1748,127004733988935),(1749,25503310013),(1750,486442092378726455),(1752,436900846740406294),(1755,8523620417),(1757,940871306116065728196103225372),(1765,14093884491595489370191),(1769,1878091761571397733),(1771,69827109421160),(1778,13134590746619634556964),(1779,53332421566486),(1780,208928684646445),(1781,69827109437502),(1782,66526292500535),(1788,66527433252884),(1790,175926222970928),(1791,186922681532445),(1793,617039883697045524),(1794,69824827531293),(1795,9445881516150320775343),(1801,544983389372465174),(1803,1148544913740783817),(1807,188022327369750),(1815,62871263855893024783581320),(1817,1040457422299799716),(1818,1062975420436652196),(1819,572010485298765879),(1832,572023680713678910),(1833,8120352776),(1840,131957301805245),(1846,23623114839),(1849,175926223028277),(1853,66524815990832),(1857,991299),(1860,14905446628856175190060),(1865,1040435979809603750),(1868,2576128490155799620174094440783916),(1869,69826236915806),(1872,105561170010176),(1874,69826371133534),(1875,1860038328989499447),(1879,208915396993069),(1881,229251731570733),(1883,8120967255),(1888,549492487161913373),(1892,15237433991081509568534),(1894,13134824936549372452965),(1904,1157565304919687264),(1910,1720563082667606103),(1911,22951977047),(1916,1022438075987951764),(1917,18791194632),(1919,136905774383158),(1920,30830043577577798159613956),(1921,8486529194685113376822),(1922,959356887429316694),(1923,3568500366627193245553119710929085336419188740),(1929,2435051291319650533380),(1934,136905774579814),(1937,4686022490505305563183),(1942,1842008535035191302),(1946,153937466794013),(1949,188025011888210),(1955,69827109249079),(1956,1720444884228038718),(1957,193521630584849),(1964,32038969482774016138862596),(1968,1860038328989442086),(1980,1842018981268070406),(1990,1116978477548609557),(1991,5839167541),(1995,69824827506753),(1996,140204444524769),(1999,69824827531329),(2004,1144000075715485717),(2005,1008892084881104917),(2009,136901412257846),(2018,1153058410179903542),(2019,1144024266984579137),(2023,1085494517682479270),(2030,75566055071188231870718099),(2033,42540468498610616544949466179386720444),(2042,8523538487),(2044,1148544913941913775),(2046,1585336895406874641),(2048,1062975419631042697),(2051,1445707163271413815),(2052,3468379734763266039856),(2056,9371981942711529709673),(2059,544988887064944695),(2060,436900846740611092),(2061,572010484829167636),(2064,1035953272043544681),(2087,208914792947741),(2098,544971292731154468),(2120,1720444884832100399),(2121,23690125317),(2122,18790662149),(2128,136904298889300),(2129,136903425523796),(2131,10134659206),(2134,1751958533525987372),(2140,186922681409555),(2147,1603343596663906372),(2149,486442092378890260),(2150,103912372445271),(2153,8523817020),(2159,193522570109008),(2164,8449599694788474675347),(2166,2454434025279855001543575337312278),(2167,954846144130785364),(2169,954868684588482621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722680 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274389813b0695 0x1084083802d0196 0x2304479805f09d6 0x103407b8417028e) (w 0x121c03082e111d6 0x9424388ed004a 0x1214012848711ee 0x3e3c486402d804a)) (q (w 0xecc7c788ac80c3 0x23a2030c0610c26 0xb447588ed0e72 0x1d6c038810e813b) (w 0x443a389d90d42 0xeda038c29d004a 0xef41158b930d92 0x244406a85871e46))) (q (q (w 0x940088913122a 0xba416d826301ba 0x119c2ec82c7065a 0x232402b807108c2) (w 0x3740088913122a 0x1c6012802d11fa 0x87448e86710279 0x244c03888950c2e)) (q (w 0xb447e80dd0022 0x1c648788af004a 0x3560088f8f1205 0x30207bc10d0251) (w 0x1844808567078e 0xe407b4061821a 0x231448280d500c2 0xc3c0d489008073)))) (q (q (q (w 0x94c03d816703d6 0x1f243b08b330fae 0x18631884bd173a 0x224c03081451219) (w 0xe606a88ad0072 0xe2030c6130765 0xb402b80250e72 0x218a01cc071013a)) (q (w 0x248202bc44b0c12 0x4f204ec011079e 0x185c04e892b07e2 0x22c40088057112e) (w 0x94038803911fe 0xf1c13c4039805a 0x15e01c8b05005a 0xf1402b805f09d1))) (q (q (w 0x241413c80250022 0x15e0168039160a 0xb402b8b0511fd 0x7943b980398072) (w 0x842016c039005a 0x2ec01240398cfa 0xb40128489005a 0x243c17d8894805b)) (q (w 0x19ec31684850c2e 0x16c405188af123a 0x2894012802d0c0e 0x1214487405791fa) (w 0x15e47e802500ae 0xb402b8d611239 0x15e01288fd0c0e 0xb42d882f3115d))))) (q (q (q (q (w 0x15c22e8279004a 0x23c43a8ec880af 0x26fa02fc4bd12f6 0x9401685b105e6) (w 0x23e24388aa80e3 0x2ee01281d50059 0x2ec02b80dd0b95 0x9405d811900e2)) (q (w 0x2ee02b80c500e3 0x9402e82ad00e1 0xf1c0838db080bb 0x23a4170848911fe) (w 0x17430b862d0c0e 0x2c14038802500ae 0x2fbc08f405780e2 0x17638686b5068a))) (q (q (w 0x19b405d8b05107d 0xb4012807100ae 0x23ec01a8936804b 0x15e24388ee805b) (w 0x212016c02d09be 0x1c626685910736 0x92042c4b5082d 0x67415840bb8aba)) (q (w 0x31630d80f28183 0x247201bc20d006d 0xe0c01240a38146 0x3ce131868881ab) (w 0x34200dc43b0035 0x33aa068c2e903e2 0x1eac35d811f0096 0x43a4000404b8c52)))) (q (q (q (w 0x3a0c01240f788e6 0x4861978910821f 0x3de27f88b901ed 0x13fc07b8e1703b9) (w 0x3b404840f7806a 0x6947e78517002a 0xeac7fc81e2802b 0x6d2048c1a500aa)) (q (w 0x3ca076c4fb19ba 0xa7444682df05aa 0x3ca094c2631ad6 0xd1456281e70616) (w 0x1c5408a8129140e 0xa7444686a10d76 0x1eac38182631ad6 0x23fa08ac0250c4a))) (q (q (w 0x38c09141298a0e 0x2d1c6578a95153e 0x1eac38186bb020a 0x43c01282630c4a) (w 0x1407b805481c7 0x22bc0718895123a 0x3543fc88eb1226 0x48a071c02507a6)) (q (w 0x1a47398a9506a6 0x79c0e287150d76 0x281c0b787ab0452 0xb8401290650c4a) (w 0x2f740b683648263 0x1ea44c380bd0ec2 0x153c3148a510f42 0x2464488840d0ace)))))) (q (q (q (q (q (w 0x9e448e801501ee 0xb845828131112a 0x245447587f901c6 0x941e9810f1226) (w 0x5f4719401581aa 0x243202ac09100aa 0x3adc00a4091800a 0x14434b4015804a)) (q (w 0xec2de85d7190e 0x153414e888d04c6 0xd43b94051804a 0x2b140b880511222) (w 0x65407980cb05d2 0xc746458a95153e 0x1c0c0828b47195e 0x261c3d586a10d76))) (q (q (w 0x1d843cf87750f42 0x18943d387930f52 0x245414e888d04c6 0xdf2028c02511d6) (w 0x119c2ee856d0a9a 0x2d8407a85af2172 0x243406e846101fe 0x98c17d8051000a)) (q (w 0x27643d586a10e06 0x18943cf87750f42 0xa407e4051804a 0x1a8454f8c0f0096) (w 0x18943cf87750f56 0xcc40b34029804a 0xa413e891d0fb2 0x1b8439686d50e42)))) (q (q (q (w 0x15340b680870dda 0xf4c3fc88eb1192 0x1ea43b08c8b112a 0x28c0128625122a) (w 0x5402880d5115e 0x1e844c3810a8053 0xa02025c0250c4a 0x18943d587150a9a)) (q (w 0x152c0764051804a 0x1c8c368805102ee 0x23240258a77039e 0x281c21981150416) (w 0xcfc1708e7303ae 0x1a8435d87150052 0x1dd43d089870f56 0x18943d487610f3e))) (q (q (w 0x9200ac025002a 0x1a8406840299d6e 0x12e3d089870f56 0x3aba028c99f0041) (w 0x5205ec987027e 0x97c01240158052 0x72445740298f42 0x48444a40d1921e)) (q (w 0x225c02a800481ab 0x248447688b11256 0xb0c4484055804a 0xb0c1c740e39156) (w 0x15c467140ed915a 0x3143fa40f59692 0x31645588fb1122 0x375a071c0e311d9))))) (q (q (q (q (w 0x22440e88c691546 0x193c01288f11156 0x35448940f78b62 0x3f624188fc81ab) (w 0xa445785b101a9 0x243c07b80fd0c4a 0x193c00a80250176 0xb0c44a4029821e)) (q (w 0x2ee05d890f115e 0xa600a80250052 0x273465384d31739 0xf544c38775134e) (w 0x394431187a10f3e 0x18c401285b10a9a 0x5401280290176 0x2ee24180908053))) (q (q (w 0x9448780d591d6 0x3dc22e80d281ef 0x22bc0128015121e 0x1a4a014c9150052) (w 0x14401d8a7709fa 0xc841948ce707ee 0x13442f0836908a6 0x41c3188f3b0cd2)) (q (w 0x269c3d089870d42 0x1e7c4bd87ab0d76 0x2ea028c0250c4a 0x9402a80c513ea) (w 0x120c06240558b62 0x18943d586bb1e6a 0x941ec80910b62 0x43cc82b8818b)))) (q (q (q (w 0x11d48748ef90c02 0x16ea07bc60b070a 0xf0c0a6858b0852 0x2f41fc812b14ee) (w 0x1af407b81dd0216 0x1ac796800d0d26 0x5ec0b387db0246 0x248c2d88987004a)) (q (w 0x32c06c80c70ff6 0x247c2b38906801b 0x1e4c3d086c3001a 0x1eac35d8f350f4e) (w 0x18943cf897b1dde 0x94083854d182a 0x186c1988a9f11da 0x314458892b112e))) (q (q (w 0x41c02a83d90122 0x18943d586bb1e6a 0x293a006c051004a 0x1ee40cd4055820e) (w 0x2ea035c0251bda 0x1dc205dc02507b2 0x2ec47980bd9d66 0x98c0108ded0f42)) (q (w 0x1eac38186a10d76 0x2ee06580250c4a 0x32c05d89230179 0xc8c02a806b1322) (w 0x268c10a8b470042 0x41c00682631bda 0x25ec3d086a10e06 0x18943d586bb0f3e))))))) (q (q (q (q (q (q (w 0x3b2006c051004a 0x2ee07189f50906 0x3b841ac80350621 0x225c12a80050662) (w 0x2ec458892b0ff6 0x2ee3b9802501c6 0xe542ec815d1c0d 0x1fd407982550076)) (q (w 0x23cc45588fb0712 0x1e844c386a10906 0xc246f68263053a 0x25ec3d587031346) (w 0x37404886250f3e 0x139c48f403b804a 0x23b409480f3006a 0x374048803b1246))) (q (q (w 0x1ac4c8852306de 0x2d1c010832300aa 0x98c6f689a3042a 0x14400687730176) (w 0x1a844b7897b1e6a 0x1e843cf87030d76 0xa408386250f56 0x362a006c015004a)) (q (w 0x120422384cf1a22 0x1a940378009009e 0x10cc1a2822d215a 0x41c77780271cf6) (w 0x1aec77d8cfb1562 0x75c3cf897b0d42 0x302c19f87a1130e 0x9431287ab0e2a)))) (q (q (q (w 0x387c783400985c2 0xb8467d81070866 0x1eac35086bb0e2a 0x261c0eb879f12f6) (w 0x9419f86250f42 0x3400480cb01b2 0x18943d586bb1562 0x1c143864009804a)) (q (w 0x354010c2e113ee 0x374004800d004a 0xa60048015121e 0xd12010c0210019) (w 0x12c27087151eb2 0x943128a9f0f56 0x120c002890d05c2 0x245446488eb121e))) (q (q (w 0x3400480290042 0x22ba004c025002a 0x372c441400d8296 0x61c7ee4015899a) (w 0x9624188aa8043 0xa60d380650a85 0xdfa01dc5371205 0x434506831521da)) (q (w 0x13e10681e28097 0x23c447683cb1121 0x15628f851880a3 0x40a032c2d30aca) (w 0xd4475406b88a2 0x31c14b406f9232 0x17fc2a680091bf2 0x1bc4758aa51e0a))))) (q (q (q (q (w 0x240c084a30a06 0x2ee13981f280df 0x1ba05ec00902c9 0x32e27980c59d6e) (w 0x26743e386951ec1 0x25ec00a84bd0152 0x160206ac10d134e 0x3bc0238ef9095a)) (q (w 0xefa023c0090bfe 0x160403c83e900ce 0x71c458812d0032 0x24842ff80470ff6) (w 0x38d47198aa50a0e 0x60414e888d070a 0x23b400489230b62 0x1dd403780cb018a))) (q (q (w 0x1e7c38a86bb12f6 0x6631287ab0f42 0x31c4033c3130b2d 0x189422e806680df) (w 0x31624185a480cf 0x88a065cff50481 0xaac2da8663041a 0x1a4148877d0bca)) (q (w 0x2f44c88e53018e 0x43447d88ab0cee 0x19dc15b40d98012 0x31406580d881bb) (w 0x90431287ab0d76 0x240c080190906 0x2ee00480ba8033 0x23e2062cd911531)))) (q (q (q (w 0x2400c8017802e 0x32e00480dc8033 0x1fbc0c981d91115 0x38d44508aa5008e) (w 0x6044468035070a 0x224400487a90ec2 0xd600c88970c4a 0x64023c4831121)) (q (w 0xd5c5404019806a 0xd60d181bd0382 0x90c05d877b0002 0x2413784a30302) (w 0x42441908af281bb 0x261c318866900d6 0x5c06e801880d7 0x398428c40178012))) (q (q (w 0x128c12785350716 0xb2400b40198012 0xaac106839881c7 0x140c01640ed85e2) (w 0x1c4c594402d802e 0x47c5de86b90782 0xb400c80c701de 0x38c008810d00a2)) (q (w 0x1e3424282d3090e 0x2400b833f0302 0x6600b84871122 0x23ec02f84bd15cd) (w 0x43400c88ab00c2 0x23c400b848701c6 0xb600b8011090e 0x22c2028c487002d)))))) (q (q (q (q (q (w 0x1974242800101da 0x128c0c080bb0f1a 0x640168009002e 0x5c0288890802f) (w 0x660c88c3a802f 0x200bc0dd002d 0x2425180b3034e 0x7e41008054805b)) (q (w 0x240c081c50946 0x2434482804a80a3 0x1892025d017000a 0x12c45280559696) (w 0x2432025c005111a 0x2ce00b8005156e 0x355c64386e90475 0x13040c280a11ef2))) (q (q (w 0x7a40848d5b09da 0x325c1eb8345138a 0x1c5418a891515a2 0x27643d586bb0e06) (w 0x18943d487610f42 0x2844a585788143 0x18943d58715000a 0x12c44a80170166)) (q (w 0x5ca025c017111a 0x128c0c090d300ca 0x2400b8005121a 0x147c063802e80cb) (w 0x2425181810522 0xa2c31287a113b2 0x144a5844f100e 0x2adc45f8009002e)))) (q (q (q (w 0x5c002888d00ca 0x2614000402f8096 0x196004828b0c82 0x2cf428f82d31a51) (w 0x71402d806516ca 0x128c0c08255037a 0x2431880171126 0x12c4458005114a)) (q (w 0x13a02dc017005e 0x1d413881c500a2 0x128c145809f0526 0x2562027c0090302) (w 0x278c3ae83750462 0x1f44215804f0fde 0x2244450818101c2 0x224c025888b00b6))) (q (q (w 0xbe0048017005e 0x27644c38b350311 0x109c205404b8012 0x13b44a28cab08be) (w 0x1bf43ad87c315a2 0x29bc260804b0e1a 0xb4c16c82e51922 0x18c40c08acf062a)) (q (w 0x147c5eb405b8012 0x22f4145809f8522 0x242c251863100b6 0x240c08947002e) (w 0x3de40cb8b088143 0xa3464f83c30396 0xff408283131916 0x34c4059c4e909da))))) (q (q (q (q (w 0x24fc00b890b128e 0x2844a988f90026 0x1bf206ec009129e 0x2a741ee83db06b6) (w 0x95c0d081910166 0x24fc06e87e30a8a 0x253c4a388f90026 0x242c27680a112a6)) (q (w 0x118206ec009002e 0x17646b58d6f019a 0xb4c49f804b0bb6 0x140c47c80310026) (w 0x27644a78181128e 0x5c4858987199a 0x1c0c4c38de90012 0x1d943ad90930e2a))) (q (q (w 0x254c00b890b01ba 0x1d402140138142 0xa4428f81c500ca 0x5c251828b04aa) (w 0x22f2018c0090302 0x4e4a780310026 0x10e00484a3013d 0xfc192848f01f1)) (q (w 0x18c4327810d133a 0x2234009403f8012 0x246a009c02f1146 0x5c4858065839a) (w 0xbc4518013100a 0x146c6d5851e8027 0x261c6ff837507de 0x1f8c7a5875b13b2)))) (q (q (q (w 0x242c027880501c2 0x240c085b1002e 0x22f42a9891a813f 0xbc4518013013e) (w 0x10846888ae28027 0xc7435a85d9089a 0x47c58980a50646 0x23e204fc105193e)) (q (w 0x23a2009c02f0026 0xbd40f6402f802e 0x13414840a18012 0x358414d890c809b) (w 0x22b400480170946 0x245402d40a5802e 0x9cc000405b918e 0x5a414b801d0732))) (q (q (w 0x201c58980a1018e 0x247408681cd0896 0x128c0c08d6100b6 0x7600482f3014a) (w 0x10c1698b5d13d9 0x22fc457805b8c62 0x2425181811ac2 0x1ec46dd8ada81bb)) (q (w 0x267402f8819064a 0x240868631097a 0x29400e80dc80bf 0xb4c021401d85e6) (w 0x229402d8894814b 0x4c25181811ac2 0x16e00480171126 0x14a418c82c10bc5)))))))) (q (q (q (q (q (q (q (w 0x3a940668b5d05ca 0x406c6938aef1922 0x242258631097a 0x223400e805a81bb) (w 0x5c0fe401d8026 0x30c4127401d803a 0x2c4c06382910a6a 0x60448c810d0896)) (q (w 0x2400b89090946 0x7600e88a111ee 0x10e00481810085 0x2400b84a30099) (w 0xeec392824e809b 0x16e004818100ea 0x14641dd82010605 0xa4429a824f04e2))) (q (q (w 0x240c084a3052e 0x240c0804c81c7 0xc4c1149008809b 0x5c02d83c7038a) (w 0x3b6004818109c6 0x31343eb807b08f1 0x3b487980e313ce 0x16c4008801711fa)) (q (w 0x4c0c0801d067e 0x8640f140ed8012 0x16c0e280510382 0x240c084a30142) (w 0xa4c169841280b7 0x1e409282730d6a 0x31c626847900d2 0x604076805b01c6)))) (q (q (q (w 0x16c400880170946 0x24009801d067e 0x402017c02f01db 0x1364581828d0986) (w 0x81c4468c6f020a 0x134169801d04ba 0x116a079c00901da 0x1c541388297018e)) (q (w 0x8a40fc834b0606 0xbc0798bbd0782 0x128c0c0804d05a6 0x3b419f80130022) (w 0x1ec3e8402f8012 0x31343ad84791e96 0x2d9462a80e30826 0xcfc2d8818100b6))) (q (q (w 0xbc4498011003a 0x22440048013002e 0xbe447e402f805e 0x5c030890d181a) (w 0x5c45680110b62 0x1f642158ac081db 0x22bc02180e105a6 0x240c082590c62)) (q (w 0x3de2d8805a81e7 0x2ddc3f289d907cd 0x22fc48e880701c2 0x2c54034847881c3) (w 0x3a8408680d7189a 0x16e445787f101c6 0x4400b80f701c2 0xbc07681810c3e))))) (q (q (q (q (w 0x38e0048013003a 0xb4c1458bc30ffd 0x3cc02188b51822 0x4400b80e30c62) (w 0x4c00e802f01da 0x328c3d840e38012 0xb4c2c386310c92 0x18447d40ed809a)) (q (w 0x38c47880ed1156 0x4c00e802f0022 0x5ac78e81ac81c7 0x3cc44840ed8012) (w 0x226c00e8061114a 0x222c00b88930022 0x4e009802f01c6 0xa5a00ec0090525))) (q (q (w 0x2414a402f8012 0x38e00482f680c3 0x3ba079c0090521 0x2407440ef8012) (w 0x3c600480f081d3 0x5d207bc00904e5 0x2424640f98012 0x3fe004849481fb)) (q (w 0x9ba080c0090945 0x2413841038012 0x42e00482f48213 0x13c2087c0090955) (w 0x2420141158012 0x4a6004825c8243 0xaaa095c0090835 0x2427c412d8012)))) (q (q (q (w 0x4ee00485048263 0x142a09ec0090a11 0x2428f413f8012 0x51e00488d2828b) (w 0x15420a5c0090dad 0x2417e414d8012 0x576004857c82a3 0x15fa0b0c0090601)) (q (w 0x242c141658012 0x5ae00485b882cf 0x17a20b6c0090bbd 0x2431f41718012) (w 0x5d6004864082e7 0xcf20bbc0091965 0x24371417b8012 0x60e00486fa82fb))) (q (q (w 0xa3a001c0090005 0x241fd41858012 0x626004878a830f 0x62a031c00900c5) (w 0x24253418b8012 0x63e0048390831b 0xa2a072c00901c9 0x2439241938012)) (q (w 0x3ae00480ea8337 0xf20d0c0090b55 0x240c0403d8012 0x6a600483a68303) (w 0xb420d6c0090595 0x240bf41b58012 0x5e6004817882ff 0x90a0e3c0090531)))))) (q (q (q (q (q (w 0x2411341c98012 0x56600481588397 0xd3a0e7c0090741 0x2419d41d18012) (w 0x2d600480b483a7 0x103a004c009015d 0x301c4e182d905ca 0x29432440af97f6)) (q (w 0x18c400b88ff0302 0x24ac31287a1130e 0x29600b8013000a 0x6f403481910e91) (w 0x24ac0b48315038a 0x4040c08d610142 0x23fc0e687fb021a 0x22c2050c0170026))) (q (q (w 0x24a448780a105e6 0x2860098927014a 0x37ac38a85570385 0xc5444686250f56) (w 0x3ae0758000814b 0x2792010c0210001 0x28400b8005014a 0x27640af8044814b)) (q (w 0xaa41cf86fd1482 0xf32022c10d05fe 0x57e32780170912 0x5c33c81731671) (w 0x99c48541c38302 0x29400b815f0386 0x9b4346415f8142 0x9a41a186db071a)))) (q (q (q (w 0x1c0c64a82a50bb6 0x1ec4359873d0ea6 0x43475389650e16 0x7560cb81950896) (w 0x351452082e50719 0x75e086828d054a 0xd9a0ecc38d1625 0x2c6406280db0aea)) (q (w 0x13240ec82e51a2e 0x176c135844b021a 0xa3418981d503ae 0x6841d740c5821a) (w 0x290411480c71836 0x40406282a91612 0x36e1898673021a 0x14cc0b48ccb03c5))) (q (q (w 0x1efa0d0c43d0ce6 0x734299893f01b6 0x246c4a986730012 0x10f4244890b128e) (w 0x23e2004c181002e 0x2940af80090386 0x12a004c0a1111a 0x12e31890d305a6)) (q (w 0x144f283730019 0x12240e140a5802e 0x57e00b8cc101b7 0x7147c6844b1c05) (w 0xc448d890b0222 0x5c0c080db04aa 0x28400480a502be 0x112c0868c408013))))) (q (q (q (q (w 0x2542018c0171212 0x253c3b980311f32 0x24484891913ea 0x182004c0170142) (w 0x36c45140318326 0x225c4508017071e 0x1e82004c0130012 0x5c47f86250096)) (q (w 0x5ca025c1810026 0x30e431687fb00b6 0x16c408088b10d06 0x5c009864f0012) (w 0x5c24540a18302 0x31241698042814b 0x284052804f0ff6 0x243c47f804b1252))) (q (q (w 0x4c31880090b62 0x5c3ce4043802e 0x24541f1800c8097 0x223400b804b13ea) (w 0x1224485400d8086 0x1efa025c01711d2 0x16c400b804f186a 0x5c32783cc809f)) (q (w 0x8a42d640a1801a 0x22ac18a8341008a 0xb4c0388b390cfa 0x13447881730896) (w 0x4424488eb11e6 0x3402586310142 0x223400b85030302 0x246a006c0430012)))) (q (q (q (w 0x290464a4043883a 0x2444854045819a 0x1a4c036811a809b 0x176c5938a77071a) (w 0x261c35b82a5192a 0x1c3c0ca819712fa 0xd24584870b0e1a 0x2472038c28d046a)) (q (w 0x5c050c91b000a 0x27d449540cd801a 0x9c7894111800a 0xbfc4bf8a41073e) (w 0x251c02280c5153a 0x33044a3888d00e2 0x2447c810d009e 0x3402681111252))) (q (q (w 0x9e06680170026 0x7ec132802d0375 0x85c2c0863b025e 0x14644da83811a5e) (w 0x40427f8e170a3a 0x762016c9530302 0x9a022c10d0896 0x1efc016893f0626)) (q (w 0x4340278cc1039a 0x334088892911f2 0x13400485b10026 0xd82013c017001a) (w 0x64c0aa819901ce 0x4c476402d8cee 0x16c1c3890e809f 0x4c00b88ff009e))))))) (q (q (q (q (q (q (w 0x294a004c0090b62 0x404013800917fe 0x144f24009801a 0xe3c7d988a2801b) (w 0x260048013002e 0x4e00b90d30121 0xc246ce80fb0241 0x243425e8c910cde)) (q (w 0x242c06d84df11fe 0xd40c588fd0026 0x72c0c080171212 0x4e00481c905a6) (w 0x8a435d824d0249 0x6043128a070f56 0x72c06381c905a6 0x1ce449440278012))) (q (q (w 0x1fc563404f9236 0xf7c4f787371bfe 0xff425b84630f6e 0x245446487f915f6) (w 0x140c80d8ac1157e 0x72c06381c905a6 0x1c631880130012 0x31c03884b1121d)) (q (w 0xea40ce81290396 0x4c013804f0c2e 0x240e481030302 0x1fe0fa834c80e3) (w 0x13b43dd83df0c9a 0x118c3ad8a5f0976 0x104c4d280852032 0x2394495891d100e)))) (q (q (q (w 0xea40ce812900e2 0x140c027861709be 0x72416981810206 0x9c00481cb018e) (w 0xf7403f40718026 0x1eec401864d08c6 0x297c02d84bb09da 0x21405290190eb6)) (q (w 0x237448c8413134a 0xb4c2818071124e 0x240e580c70392 0x394000405b8026) (w 0x240e5810302ce 0x34bc31e866480e3 0x10f468081a1066a 0x2430d81c90302))) (q (q (w 0x22244a988f90ce6 0x112c01a80710f7e 0x60400b891b129e 0x240e580c70392) (w 0x1fe009802700b6 0x66c22588891005 0x2ffc01a891912a2 0x4c02d807f01b6)) (q (w 0x31c0e481810202 0x6f2009c0090396 0x16e12a812d033a 0x60400b8909115a) (w 0x1fe00980090392 0x14042d01b117d 0x72c0638017117a 0x16c45888af00fe))))) (q (q (q (q (w 0x4c00481810392 0x24426f80848123 0x60402d88af1162 0x240e580c70392) (w 0x4c3b9807f0026 0x36c02d8cc0810b 0x240e48181002e 0x253a02dc0850026)) (q (w 0x22ec4fa81d30c2e 0x1fc042805b1232 0x4e00481c90026 0x261c23085d90e11) (w 0x15342bb405b93b2 0x23fc47e890b009a 0x144101900080ff 0x14600481c90302))) (q (q (w 0x14602882cf0351 0x1fc09888e90d06 0xcfc00985b10396 0x5c00481851206) (w 0x1534110862080ff 0x2314482890b009a 0x240c2890311fa 0x12a042c0170026)) (q (w 0x12e03f80850c3e 0x31c01383051235 0x9e02580090396 0x72c34180510149) (w 0x4c419f80130b62 0x23aa025c009004e 0x12c2448bff1f8e 0x404013803500e2)))) (q (q (q (w 0x9e00481c90302 0x6740dd90ef0079 0x5c456812d041a 0x240e581c90302) (w 0x15345fd403d804e 0x12e489891b123a 0xf64494825912a5 0x2484642894080a3)) (q (w 0x22f2025c04b00a2 0x2400b8005038e 0x6140254051804e 0x72c06381c905a6) (w 0x14401e80130012 0x254c62488048027 0x330406981931236 0xb4c00b80510026))) (q (q (w 0xf401380090392 0x1c408381aa8027 0x185c0e98035115e 0x724013803d0026) (w 0x1e8a004c0090302 0x452005c00b0296 0x2009c2d302de 0xba00bc0e901e2)) (q (w 0x9e07f80f102fe 0xbe48d8383121d 0x401ac17f01e5 0x1d40cf8404807b) (w 0x407880348097 0xf60be803c806b 0xc607f80ef0061 0x5c201ac17d0069)))))) (q (q (q (q (q (w 0x1012028c0c701f6 0x3aa038c075034e 0x12c0f1407f81ca 0xc401e81790212) (w 0xf607780bd0326 0x107c3f182531c5d 0x53c86f8ffd012a 0x1f2c3e486c30ec2)) (q (w 0x12e08283270caa 0x2160048e371165 0x10a048cdb7115d 0x2454464861f03be) (w 0x243a04ac0091222 0x25401782f30122 0x266a017c02f121e 0x43425e88bd062a))) (q (q (w 0xba048c02f1e8e 0x4334030405580aa 0xbc07f809581de 0x10c449f40a58206) (w 0x242c27480dd0eb2 0x228c7608805014a 0x18c402a8947117a 0x15601784bd0122)) (q (w 0x104417685911d31 0x379c4c68d2705f2 0x223431884bd0fe2 0x22cc45b810d053a) (w 0xba048c0091a9a 0xa7c02f40a59fea 0x4cc3a586ef036e 0x13ec048844b12ca)))) (q (q (q (w 0x353404288b5115a 0x18c401784bd021a 0x254081889080bf 0x1fd2042c48701fa) (w 0x12f424380851d82 0x154017808f0c62 0x37444d4085814a 0x2d12047c89d1126)) (q (w 0x4a43a28169185e 0x24608182d30216 0x95c166815b07d5 0x68c1df8143072e) (w 0x62c03c839302ba 0x43c030817502f2 0x13ac20f80910256 0x12f44b087c90ec2))) (q (q (w 0x185c08180fd005e 0x182048c0090fee 0xac403f819d0252 0x1fdc048830902ba) (w 0x24630b810301fa 0x112c80d80511b39 0x23a2028c4bd0c9e 0x23c30b80510122)) (q (w 0x3f400884bd1d82 0xbc112802f0c62 0x22ec06e890880a3 0x2140288943127a) (w 0xbc02a8011014a 0xaec176881e80a3 0x263464889cf0e9a 0x18c425e8de71b62))))) (q (q (q (q (w 0x201401e8490811f 0x251c49a808f129e 0xa74446810d1e8e 0xf60048051005e) (w 0x3c0c16980710069 0x192c03185771a4e 0x433401a40718012 0x192c03888a30a2a)) (q (w 0xbc028803d0922 0x242c047803e807b 0x3d1c4468947126a 0xfe004829d021a) (w 0x242a038c0631039 0xf401f80710e72 0xbcc028833f005e 0x159c74d403d80a2))) (q (q (w 0x1460048056807f 0x17a02bc23f0285 0x17e04280550022 0xbc02f82591f89) (w 0x16c4341805501fa 0x1e7a02ac64f007a 0x12a02fc62501aa 0x20140c9817500f2)) (q (w 0x17c4a38935011e 0x43431880ff097a 0xa74446802f007a 0x12e248800900aa) (w 0x24d444c81890aed 0x12f4025821f0012 0x15401e85b1005e 0x7a411b404b8c62)))) (q (q (q (w 0x2a4c3d8842b1646 0x152413d80a91446 0x87c028405f835e 0xbc0258631097a) (w 0x14dc3ce404b807a 0x22640c482ee80a3 0xfc00489351202 0x12c2d884bd00a2)) (q (w 0xfe017803d00aa 0x14600482591259 0x14dc482805f1205 0x12f414e810d111a) (w 0x14602885670c62 0x17e01782590079 0x32140e980c70299 0x17c3f08eff1136))) (q (q (w 0x4402880fd0c3e 0x15419f804b007e 0x22c201ec02f007a 0xfe017803d1062) (w 0xfc494803d0135 0x18c44b403f807a 0xfc01e8929014a 0x1dfc01fc03f05e6)) (q (w 0x12e004803d123e 0x35f2028c7b11a1d 0x1046198f4908ee 0x18c43ba89a701be) (w 0x24842a4858709f6 0x247c02589290022 0xbc01e810d007e 0xf448f80510012))))))))) (q (q (q (q (q (q (q (w 0x3d22020c009007e 0x1dd44d38c330032 0x4449085490b0e 0x185c081803f123e) (w 0x12c4948041112e 0x379200cc009007a 0x1ec43b48cb10026 0x248402088970032)) (q (w 0x159c02589290022 0x2401e891f007e 0x384c6d48dea8027 0x3a4c15a830901f6) (w 0xbbc50581a50c3a 0x40c017801311fe 0x2401e80a5112e 0x18c455588b08033))) (q (q (w 0xbc00988ff0896 0x6449482f3007a 0x153c1774019807a 0xfc04e8928807f) (w 0x247c00988ff0032 0x4e004802f007a 0x20c400cc0091221 0x667fa8018805f)) (q (w 0x22cc00c82c31131 0xf60048013005e 0x19e400c81311131 0x24cc01e89350026) (w 0x152c07a40198012 0x132c0578a29007b 0x270c6038cbf080e 0x269c4b7831b0fa6)))) (q (q (q (w 0x1eac38a8cf30f3e 0x188c3d0898710c2 0x7da020c0190c62 0x2c36d404b81c6) (w 0x1f4c67d8041197e 0x1e7c4d387ab0e2a 0x188c3d0898710c2 0xc32005c0190c62)) (q (w 0x19fc0aa8193048a 0x24c457404184aa 0x15619f80d080a3 0x187c00984e300a2) (w 0x14448a800a80a3 0x8a424d400b915e 0x3ec7298a0900d2 0x6941588309056a))) (q (q (w 0x244c02fc1030c3a 0x225400c800b0a96 0x138c02a88af00a2 0x4c408861f0026) (w 0x20c47fa888a8017 0x5bc06740518016 0x1c6418800a80ab 0x3bb2042cff50015)) (q (w 0x1e7c4d3897b060e 0x19fc025800b0c4a 0x193c02882550026 0x18e40d9404b8012) (w 0x269c4bd84d11dde 0x14600586250f3e 0x3bb2047c3691e75 0x332402840918aae))))) (q (q (q (q (w 0x25bc27d803d0472 0x23c31887a1130e 0x1e7c4bd89a70122 0xf600580190c4a) (w 0xfdc31c883704b5 0x14600584d11dda 0x3cec02885dd1991 0x269c4bd87a1007a)) (q (w 0x6400586250f3e 0x134421888b4807b 0x12c01e854b0586 0x2c312879f0026) (w 0x201200cc0710032 0xb4c173806101de 0x228c08189ab01fe 0xf60058019010a))) (q (q (w 0xf4485844b1555 0xf600580190c62 0x12e47c84830025 0x1044028e051216) (w 0x4c00c803d117a 0x4c444840198016 0x6433c8489010a 0x20c44a740198026)) (q (w 0x643b980190016 0xf400c8248807b 0xf47cf8908807b 0x643b980190016) (w 0x1a4436280f88017 0x2c3bf89108033 0xf600988110012 0x188c3cf89a7075a)))) (q (q (q (w 0xbe005802f0a9e 0x2401e8ff51131 0x1aa020c00b0efe 0x1e7c4bd89a7002a) (w 0x63431187fd0f42 0x234445989010312 0x4c4fa800b0b62 0x24020802f007a)) (q (w 0x2a00ac00b0efe 0xf2017c03d119e 0x10600a88a31fea 0x104028c4850025) (w 0x24041e7892c80c3 0x1ae01e80110016 0x1c644983cf1135 0xf400583cf1201))) (q (q (w 0xf401d802f0012 0x4403080710022 0xbe01e800b0082 0x1ffa01dc00919fd) (w 0xf400587f7079e 0x1860e980348083 0xf2025c0150095 0x12c485800b079e)) (q (w 0x136c01e4071802a 0xad407d804b1216 0x40c0d282b10612 0x54038893f0c3a) (w 0x12e0288015805e 0x146004806b0029 0xb4c4b78ecd0229 0xc247a480b10f86)))))) (q (q (q (q (q (w 0x6c461981910562 0x185c08185870a92 0x2c2b3802f002a 0x1ac6088f9680d7) (w 0x4401e804b00a2 0xf3c850406b802a 0x5401e800b0026 0xed4020403d8096)) (q (w 0x240c60888b50072 0x12c0288567007a 0x44017801300d6 0x2e0058631002a) (w 0x2264004892f0791 0x4e004888d126a 0x5648a82891129 0x1c046b487610165))) (q (q (w 0xb9426c402f8dfa 0x2a741c680398ae6 0xc4c64f828d005e 0xc2c1a2402f820a) (w 0x163437e403d85b2 0xe34261822d153a 0x152404f8dad1bfa 0xf601e8d4b0ace)) (q (w 0xf4146838d0c65 0xf66a58105013e 0x1ba020c0151235 0x12e2a5862305de) (w 0x225a028c54b0545 0x1340258051008e 0x104009854b05de 0xe6c05b404b8016)))) (q (q (q (w 0x154c49440518976 0x10402588a30906 0x3264777836680d7 0x35a435c8adf212a) (w 0x319417f86fd0e02 0x4341468039008a 0x251c44680398626 0x228c020806b009a)) (q (w 0x23e4005804b0026 0x51c3d940138096 0xcdc06040458002 0x112025c61b0206) (w 0x11745264017802e 0x3fc00b40458016 0x52409e40178c36 0x68c15a82b101f6))) (q (q (w 0x186c0258151002e 0xcfc07f8027008a 0x4c08185230a02 0x404427b40458012) (w 0x148c022804d000a 0x43a022c0090016 0x16416781790412 0x5c0d182b50562)) (q (w 0x40c07f802702a2 0x3ca00bc04b0c36 0x282035c07f0252 0x4c0228953002e) (w 0x2c19f85230a02 0x68c035406f8012 0x40c13a82b502f2 0x702038c04b0c36))))) (q (q (q (q (w 0x1d415882cf02f2 0x23e430d81030346 0x2c022801312a6 0xb3c0da81e280ff) (w 0x1ac0d680bf02f2 0x1c403f90a70002 0x4c4a9804b0252 0x253a038c00b008a)) (q (w 0x1a43dd80531522 0x271c58a8a5f0966 0x20147c682e716ee 0x41c49488f900e2) (w 0x13422589350e72 0x4c0228953002e 0x1bc19f85230a02 0x3c4a029c0090016))) (q (q (w 0x11fc1b3839f0106 0x41c0b18127162a 0x25ec22588e1128e 0x1b0409c81370e7a) (w 0x3e344028b770e8e 0x1ac40282e70046 0x12c029800f02fe 0x1144a98017009a)) (q (w 0xcfc29185010026 0x3e004800b00de 0x2294005894b0505 0x19c00240138016) (w 0x178415f89ac8047 0x3240a08f01054e 0x47c0918c2d212a 0x22340868023008b)))) (q (q (q (w 0x25ec3d586bb0e06 0x225a029c6250f3e 0x14c00284831d6e 0x14e0098015001e) (w 0x11400a80230025 0x1c0c446800f021a 0x1e7c4bd87ab0d76 0x14c44880150c4a)) (q (w 0x21c6b4875a8027 0x228c2a98040802b 0x4c04680238026 0x10242599006808b) (w 0xc4c58b83a30cc2 0x1664339887f0036 0x24a44a9893f0c32 0x10400788a30046))) (q (q (w 0x6e00580090026 0x36446b48eef1acd 0x1c2c3868d8712f6 0x82029c10d0896) (w 0x34bc1df8073074a 0x224045803b0132 0x54c03b80ab015a 0x8d43f18545087e)) (q (w 0x23e40298dfd0452 0x24a449f8953128e 0x1f840e688050046 0x10449a800f008a) (w 0x228c189801b129e 0x4e00580090026 0x261c6b483d11a71 0x1c346c3897b1b22))))))) (q (q (q (q (q (q (w 0x43422583490e16 0x250400b80048037 0x17c004800b0a02 0x86009833f001e) (w 0x7400080590411 0x7608180ff0176 0x3cc0a28029214d 0x254c16781790c36)) (q (w 0x24fc0d287071d26 0x3c01080130206 0xb3c0bc83a90016 0x24fc30d81a51d26) (w 0x4c081802112a6 0x15a007c00b001e 0x5fc0f18001033e 0x4e08480f702f2))) (q (q (w 0x7140cf81f903c5 0x4c07984790382 0x3f400881870212 0x2c41f800e8027) (w 0x22442a988ea8043 0x121c1a3800f090e 0x154c47e4023801e 0x224c474848911fe)) (q (w 0xd54011c00f0046 0x250c01740298016 0x22340088933127a 0x3f40148d610046) (w 0x2442017c009001e 0xee00480230e72 0xbc01d888d0079 0x3a2400d403d8046)))) (q (q (q (w 0x12ec146856b0dda 0x10c628810d00fa 0x187c008803d1822 0x352c22e888d001e) (w 0xbc01d80150ace 0x31c0c3401b8046 0x1ec44a68b6d04c2 0x24540158cb90896)) (q (w 0xec00d85670ab6 0x8c00780fd0c3e 0x162c053401b805e 0x15ac1e1864d0b6e) (w 0x12ec31a87930f76 0x432c5b6874314be 0x1ec00980c7134a 0x22543e8844b00fa))) (q (q (w 0x2c1c00a85490d56 0x226444d88a11122 0x2234008801b113a 0x3f40148d610046) (w 0x247a00dc009001e 0x2407e893717fe 0xe448e40298016 0x2234008894b1282)) (q (w 0x3c00d80290046 0x27541e8402b8016 0xe4487402f837e 0xac5ff89211246) (w 0x223407e80110052 0x3ecc007801b0046 0x242200dc01b001e 0xcfc0108d61002e))))) (q (q (q (q (w 0x3c008850101fa 0xd54011c0090036 0x1ce448c40298016 0x3f401180291ac2) (w 0x5d40e84023801e 0x3f430f8129022a 0xa600d804b001e 0x1db486382130a1d)) (q (w 0x144206864d0f6e 0x1f401487f721e6 0x13ec2a4856711fa 0x5c48189051202) (w 0x44280833f0042 0x24011800f0036 0xcfc34181308057 0x3e201cc01b001e))) (q (q (w 0x143c39681ef0d92 0xde44f7876d0926 0x118c23284210f6e 0x35c57f864d2196) (w 0x159c00a84fb0a92 0x245448987f907ca 0xa419f88c91222 0xac27185b10072)) (q (w 0x2400780110046 0x1eec5cb8114802b 0x269463b8a5f02de 0x3f42a48187018e) (w 0x8e2b3844b0206 0x5201cc69f16ed 0x428a00ac02b0e72 0x140419f8021002e)))) (q (q (q (w 0x5400d800f0022 0x122400740218012 0x2c00a892b11f6 0xb9c02d805c8057) (w 0x40c24487fb1f56 0xac01480210c2e 0x5600a800f0036 0x1fd462d803911d5)) (q (w 0x358401080151546 0x3c015802901fa 0x2c526400f8012 0x23944a581e0802b) (w 0x6e00588a50016 0x153c2b38459031d 0x18943d080150036 0x240058953126e))) (q (q (w 0x5422e800c8037 0x2c4a9801b1256 0x24dc01f80a0801b 0x2c4a9801508ba) (w 0x22fc4a980630012 0x36005800d001e 0xd6403a81cf1015 0x95433a8159006a)) (q (w 0x3c75b80a2802b 0x5447c401b8016 0x3c3b9801b117a 0x6e005804d001a) (w 0x45c63d84210425 0x159c6a4808709da 0x1e843d489870ec2 0x244448a854f0c52)))))) (q (q (q (q (q (w 0x8675b80090036 0xdc0f1819f0285 0x42401a817900f2 0xc40c980bd01ee) (w 0x13447c800f117a 0xc08e40298016 0x2e0434386bb045e 0x321c02480c70eca)) (q (w 0x1b3401a80f318e6 0x3e400c82d30d8a 0x413c326803302de 0x261c08b8c7b05ba) (w 0x8ca001c56700fa 0x125c2c28143084a 0x12403a8471034e 0x111c16983d1006a))) (q (q (w 0x19342a481b90bb2 0xc4bd87931362 0x1d6c3ac875f130e 0xa4402807d1cda) (w 0x23e448d810d0ace 0x844a389351146 0x24446804d0036 0x9445840038016)) (q (w 0x1c7c02a4019801e 0x1aec4b7869701b2 0x5043d587a10192 0x1f54312856300da) (w 0x394c81088f10fea 0x7c0aa8157020e 0x58447688ef1122 0x1dcc00c80151dc2)))) (q (q (q (w 0x340518003111a 0x24005804d001e 0x2c001804d011a 0x2a7c063816c802b) (w 0x24487891f021a 0x660018015112e 0x6e004848311dd 0x1aec2418dd301b1)) (q (w 0x153c31287ab0f42 0x3c120801b0ace 0x13400c80470016 0x4d200ac00b002a) (w 0xbb40408697024e 0x13200cca290786 0x54001892904fe 0x25c00340038016))) (q (q (w 0x6542c5822f0646 0x5e400e40079a06 0x69474982b5145e 0x40c013861b001e) (w 0x5c0c18060802b 0xc30d80150a02 0x2c004800d009a 0x1174002804e8007)) (q (w 0x6200ac00d0006 0x13ec2a4800706ee 0x201403288a2800f 0x1400a88bd005a) (w 0x3c006800308ba 0x6633a850c802f 0x19dc7f184d70cc9 0x4fc2f38019002a))))) (q (q (q (q (w 0x60c19880b503a6 0x22f400b861b0276 0x34001845d000a 0xce43264003801e) (w 0x340c3b787bb02ee 0x26943ba874314be 0x159c2a484fb16e2 0x22bc2438224800b)) (q (w 0x3c458800f0006 0x3c08c800f1156 0x5ac061400d8006 0x560058003001a) (w 0x4c3ad8f4b0fc9 0x5d40638079031e 0x3f40998193000a 0x3c07689370a92))) (q (q (w 0x22941798015123a 0x2c001800d02d6 0x5bc63b40058012 0x3b42a48fa901c2) (w 0x159c48e844b001e 0xbcc00a816b126e 0x240058003001a 0x4c01180048027)) (q (w 0x24dc495891d002a 0x3c17980ed02d6 0x24005800d0006 0x32002c00b11f6) (w 0x16002800302d6 0x5940bd80b90001 0x12c09d818303a6 0xc309800d0206)))) (q (q (w 0x144c26480068003 0x2b944e386c10ede 0x1d0c089802f162a 0x2ddc22587470e7a) (w 0x10b44748b8d0fea 0x13ec2b38fb30faa 0x40658485005a 0x23bc47988c10a92)) (w 0xbcc47d88eb11e2 0x1424484e30022 0x2c0048003001a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h15 h16 h20 h28 h36 h44 h46 h58 h59 h62 h64 h79 h92 h107 h108 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3956,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R u121 Z2944 121)⟩,⟨⟨Z261,Z4044,Z261,Z261⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),(R Z3313 u126 126)⟩,⟨⟨(R u12 Z516 12),Z4116,(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1549 u126 126),Z2537,Z3578⟩,⟨Z924,Z1750,(R Z2803 u126 126),Z3810⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3993 u36 36),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1167 85),Z2019,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z372,Z4061,Z372,Z372⟩,Z1358,Z2325,Z3339⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4134,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R u15 Z1569 15),(R Z2593 u116 116),Z3644⟩,⟨Z969,(R Z1787 u36 36),Z2841,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4009,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1215,Z2056,(R Z3155 u126 126)⟩,⟨⟨(R u65 Z446 65),(R Z4079 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1458 21),Z2390,Z3458⟩,⟨⟨Z719,Z4153,Z719,Z719⟩,Z1608,(R Z2643 u116 116),Z3710⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1875 37),Z2888,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4027 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3258⟩,⟨⟨Z479,Z4097,Z479,Z479⟩,(R u62 Z1513 62),(R (R Z2434 u79 79) u107 107),Z3539⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1658 u92 92),(R u101 (R u85 Z2745 85) 101),Z3762⟩,⟨(R u85 Z1073 85),(R u37 Z1911 37),(R u57 Z2928 57),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3981 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1130 21),(R u37 Z1974 37),(R u121 Z2976 121)⟩,⟨⟨Z287,Z4049,Z287,Z287⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2266 108),Z3318⟩,⟨⟨(R u12 Z520 12),Z4120,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1553,Z2557,Z3613⟩,⟨Z929,Z1754,Z2812,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3997 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1182,Z2027,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z403,Z4066,Z403,Z403⟩,(R (R Z1366 u28 28) u59 59),Z2368,Z3353⟩,⟨⟨(R u15 Z622 15),Z4138,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u15 Z1573 15),Z2606,Z3661⟩,⟨Z980,Z1801,Z2851,Z3863⟩⟩,⟨⟨⟨Z88,Z4015,Z88,Z88⟩,Z1220,Z2064,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u12 Z460 12),(R Z4083 u107 107),(R u12 Z460 12),(R u12 Z460 12)⟩,(R u85 Z1481 85),(R u15 Z2395 15),Z3491⟩,⟨⟨Z723,Z4157,Z723,Z723⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2648,Z3716⟩,⟨(R u21 Z1045 21),(R u101 Z1891 101),Z2901,Z3885⟩⟩,⟨⟨⟨Z141,(R Z4031 u20 20),Z141,Z141⟩,(R u57 Z1248 57),(R u108 Z2144 108),Z3262⟩,⟨⟨Z495,(R Z4103 u36 36),Z495,Z495⟩,(R u62 Z1518 62),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3550⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1677 1) 37),Z2765,Z3775⟩,⟨(R u21 Z1078 21),(R u101 Z1934 101),(R u121 Z2932 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3985,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1140 21),(R u101 Z1987 101),(R Z2998 u126 126)⟩,⟨⟨(R Z297 u69 69),(R Z4053 u36 36),(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1335 u92 92),(R u108 (R (R Z2274 u76 76) u107 107) 108),Z3323⟩,⟨⟨(R u15 Z531 15),(R Z4125 u107 107),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1558,(R Z2565 u58 58),Z3617⟩,⟨Z936,Z1760,Z2823,Z3828⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4001,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1196,Z2043,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u1 Z408 1),Z4070,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1389 u92 92),(R Z2379 u126 126),Z3417⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4143,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1586,(R Z2616 u59 59),Z3668⟩,⟨Z985,(R u108 Z1846 108),Z2859,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4019 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1224,(R u57 Z2076 57),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z469,Z4087,Z469,Z469⟩,Z1496,(R u15 Z2401 15),Z3500⟩,⟨⟨Z817,Z4164,Z817,Z817⟩,Z1641,(R (R Z2672 u20 20) u36 36),Z3722⟩,⟨(R u85 Z1060 85),(R u101 Z1896 101),(R Z2908 u116 116),Z3902⟩⟩,⟨⟨⟨Z173,Z4036,Z173,Z173⟩,(R u121 Z1268 121),(R u108 Z2156 108),Z3297⟩,⟨⟨Z505,(R Z4107 u36 36),Z505,Z505⟩,Z1527,(R u108 Z2473 108),Z3563⟩,⟨Z901,(R u101 (R u65 Z1703 65) 101),(R u62 Z2770 62),Z3782⟩,⟨(R u21 Z1083 21),(R u101 Z1939 101),(R u121 Z2936 121),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3989,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),(R u101 Z1998 101),(R u121 Z3036 121)⟩,⟨⟨Z336,Z4057,Z336,Z336⟩,Z1339,(R Z2299 u46 46),Z3328⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u107 107),(R Z4129 u107 107),(R (R (R Z563 u76 76) u79 79) u107 107),(R (R (R Z563 u76 76) u79 79) u107 107)⟩,Z1562,(R Z2589 u116 116),Z3632⟩,⟨(R Z957 u20 20),Z1765,Z2837,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4005,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1204 u20 20),Z2049,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z434 65),Z4074,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1393,(R u15 Z2386 15),Z3437⟩,⟨⟨(R (R Z697 u16 16) u46 46),Z4148,(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,(R Z1600 u79 79),Z2639,Z3690⟩,⟨Z1027,(R u108 Z1853 108),(R Z2883 u64 64),Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4023 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1229,(R u121 Z2109 121),(R Z3237 u59 59)⟩,⟨⟨(R u12 Z473 12),Z4093,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u62 Z1504 62),(R Z2429 u107 107),Z3519⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1654 u92 92),(R u37 (R u21 Z2719 21) 37),Z3758⟩,⟨(R u85 Z1065 85),Z1905,(R u57 Z2924 57),(R Z3908 u107 107)⟩⟩,⟨⟨⟨Z183,(R Z4040 u107 107),Z183,Z183⟩,(R u121 Z1280 121),Z2188,Z3307⟩,⟨⟨(R Z511 u76 76),(R Z4111 u36 36),(R Z511 u76 76),(R Z511 u76 76)⟩,Z1538,Z2488,Z3570⟩,⟨Z920,Z1732,Z2791,Z3787⟩,⟨(R u85 Z1104 85),Z1958,(R u121 Z2940 121),(R Z3951 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3957,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),(R u37 Z1970 37),(R u121 Z2945 121)⟩,⟨⟨Z262,Z4045,Z262,Z262⟩,(R (R Z1311 u28 28) u58 58),(R u108 Z2260 108),(R Z3314 u126 126)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4117,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,(R Z1550 u126 126),Z2541,Z3579⟩,⟨Z925,Z1751,(R Z2804 u126 126),Z3816⟩⟩,⟨⟨⟨Z35,(R Z3994 u36 36),Z35,Z35⟩,(R u85 Z1168 85),Z2020,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4062,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1363 u28 28) u59 59),Z2359,Z3341⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4135,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,(R u15 Z1570 15),Z2594,Z3645⟩,⟨Z970,(R Z1788 u36 36),Z2842,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1216,Z2057,(R u62 Z3167 62)⟩,⟨⟨(R u65 Z447 65),(R Z4080 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1462 21),(R u15 Z2391 15),Z3467⟩,⟨⟨Z720,Z4154,Z720,Z720⟩,(R (R Z1628 u28 28) u64 64),(R Z2644 u116 116),Z3712⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 (R Z1888 u5 5) 37),Z2894,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4028 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1239 57),(R (R Z2141 u44 44) u58 58),Z3259⟩,⟨⟨Z484,Z4098,Z484,Z484⟩,Z1514,Z2435,Z3540⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,(R u101 (R u85 Z2746 85) 101),Z3763⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1915 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3982 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1131 21),Z1983,(R u121 Z2980 121)⟩,⟨⟨Z288,Z4050,Z288,Z288⟩,Z1322,(R u108 (R (R Z2271 u76 76) u107 107) 108),Z3319⟩,⟨⟨(R u12 Z521 12),Z4121,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1554,Z2560,Z3614⟩,⟨Z930,Z1755,Z2813,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3998 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1190,Z2031,(R u108 Z3090 108)⟩,⟨⟨Z404,(R Z4067 u36 36),Z404,Z404⟩,Z1384,Z2370,Z3380⟩,⟨⟨(R Z643 u5 5),Z4140,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1580,Z2610,Z3663⟩,⟨Z981,Z1810,Z2855,Z3864⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4016,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1221,(R u57 Z2067 57),(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨(R u12 Z462 12),(R Z4084 u107 107),(R u12 Z462 12),(R u12 Z462 12)⟩,(R u85 Z1482 85),(R u15 Z2398 15),Z3495⟩,⟨⟨(R u15 Z743 15),Z4160,(R u15 Z743 15),(R u15 Z743 15)⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2649,Z3718⟩,⟨(R u21 Z1052 21),(R u101 Z1892 101),Z2905,Z3886⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4033 u20 20),(R u12 Z146 12),(R u12 Z146 12)⟩,(R u57 Z1251 57),(R u108 Z2147 108),Z3263⟩,⟨⟨Z502,(R (R Z4104 u36 36) u107 107),Z502,Z502⟩,(R u62 Z1519 62),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3551⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1678 1) 37),Z2766,Z3776⟩,⟨(R u21 Z1080 21),(R u101 Z1936 101),(R u121 Z2933 121),(R Z3943 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3986,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1142 21),(R u101 Z1995 101),(R u121 Z3026 121)⟩,⟨⟨(R Z298 u69 69),Z4054,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1336 u92 92),(R u37 Z2287 37),Z3325⟩,⟨⟨Z532,(R Z4126 u107 107),Z532,Z532⟩,(R u15 Z1559 15),(R Z2567 u58 58),Z3618⟩,⟨Z953,Z1761,Z2824,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1197,Z2044,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u1 Z414 1),Z4071,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1390 u92 92),Z2382,Z3432⟩,⟨⟨Z671,Z4144,Z671,Z671⟩,Z1588,(R Z2618 u59 59),Z3670⟩,⟨Z988,Z1848,Z2862,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4020 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1225,(R u57 Z2080 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u12 Z470 12),Z4088,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1500,(R u15 Z2402 15),Z3501⟩,⟨⟨Z818,Z4166,Z818,Z818⟩,Z1642,Z2700,Z3724⟩,⟨(R u85 Z1061 85),(R u101 Z1898 101),(R Z2910 u116 116),Z3905⟩⟩,⟨⟨⟨Z174,Z4037,Z174,Z174⟩,(R u121 Z1271 121),(R u108 Z2158 108),Z3298⟩,⟨⟨(R Z506 u76 76),(R Z4108 u36 36),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1529,(R u108 Z2479 108),Z3564⟩,⟨Z903,(R u101 (R u65 Z1704 65) 101),(R u62 Z2771 62),Z3783⟩,⟨(R u21 Z1085 21),(R u101 Z1940 101),(R u121 Z2937 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1157 85),(R u101 Z2000 101),(R u121 Z3038 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4058,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1340 u92 92),(R u101 Z2304 101),Z3331⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4130 u107 107),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,(R u15 Z1563 15),(R Z2590 u116 116),Z3635⟩,⟨(R Z959 u20 20),Z1782,Z2838,Z3840⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1205 u20 20),Z2051,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z437 65),Z4075,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1449 21),Z2387,Z3439⟩,⟨⟨Z709,Z4149,Z709,Z709⟩,(R Z1603 u79 79),Z2640,Z3694⟩,⟨(R Z1036 u92 92),(R u108 Z1859 108),(R Z2884 u64 64),Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4024 u20 20) u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1230,(R Z2112 u107 107),Z3246⟩,⟨⟨(R u12 Z474 12),Z4094,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u62 Z1507 62),(R (R Z2430 u79 79) u107 107),Z3521⟩,⟨(R (R Z828 u76 76) u79 79),(R Z1655 u92 92),(R u37 (R u21 Z2720 21) 37),Z3759⟩,⟨(R u85 Z1066 85),(R u37 Z1906 37),(R u57 Z2925 57),Z3909⟩⟩,⟨⟨⟨Z186,Z4041,Z186,Z186⟩,Z1288,(R (R Z2191 u44 44) u59 59),Z3308⟩,⟨⟨Z512,(R Z4113 u36 36),Z512,Z512⟩,Z1540,(R u57 Z2490 57),Z3572⟩,⟨Z921,(R Z1734 u36 36),Z2792,Z3789⟩,⟨(R u85 Z1106 85),(R u37 Z1959 37),(R u121 Z2941 121),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3958,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1112 85),(R u37 Z1971 37),(R u121 Z2974 121)⟩,⟨⟨(R Z270 u5 5),Z4046,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1312 u28 28) u58 58),(R u108 Z2261 108),(R Z3316 u126 126)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4118,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,(R Z1551 u126 126),Z2551,Z3598⟩,⟨Z927,Z1752,Z2806,Z3817⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3995,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1170 85),Z2025,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z391,Z4064,Z391,Z391⟩,(R (R Z1364 u28 28) u59 59),Z2362,Z3351⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4136,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1571,Z2601,Z3649⟩,⟨Z971,Z1797,Z2849,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4011,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1217,Z2058,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1475 85),(R u15 Z2392 15),Z3488⟩,⟨⟨Z721,Z4155,Z721,Z721⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2645 u116 116),Z3713⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1889 101),Z2899,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4029 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1242 57),(R (R Z2142 u46 46) u58 58),Z3260⟩,⟨⟨Z491,Z4101,Z491,Z491⟩,(R u62 Z1515 62),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3545⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),Z2753,Z3764⟩,⟨Z1076,(R u101 Z1932 101),(R u121 Z2930 121),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1132 21),(R u101 Z1985 101),(R u121 Z2981 121)⟩,⟨⟨Z293,Z4051,Z293,Z293⟩,Z1331,(R u108 (R (R Z2272 u76 76) u107 107) 108),Z3321⟩,⟨⟨(R u12 Z522 12),Z4123,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u15 Z1556 15),(R Z2562 u58 58),Z3615⟩,⟨Z932,Z1757,Z2814,Z3826⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3999,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1191,(R Z2033 u36 36),(R (R Z3100 u92 92) u116 116)⟩,⟨⟨Z405,Z4068,Z405,Z405⟩,Z1387,Z2373,Z3399⟩,⟨⟨Z650,Z4141,Z650,Z650⟩,Z1583,Z2613,Z3665⟩,⟨Z982,(R Z1813 u107 107),Z2856,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4017 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1222,(R u57 Z2070 57),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u12 Z463 12),Z4085,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u85 Z1487 85),Z2399,Z3496⟩,⟨⟨(R (R u15 Z745 15) u16 16),Z4161,(R (R u15 Z745 15) u16 16),(R (R u15 Z745 15) u16 16)⟩,Z1634,Z2652,Z3719⟩,⟨(R u21 Z1057 21),(R u101 Z1894 101),(R Z2906 u116 116),Z3899⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4034,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1256,Z2152,Z3295⟩,⟨⟨Z503,(R Z4105 u36 36),Z503,Z503⟩,(R u62 Z1520 62),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3557⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),(R u62 Z2767 62),Z3778⟩,⟨(R u21 Z1081 21),(R u101 Z1937 101),(R u121 Z2934 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3987,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u121 Z3027 121)⟩,⟨⟨Z300,(R Z4055 u107 107),Z300,Z300⟩,(R Z1337 u92 92),(R u37 Z2290 37),Z3326⟩,⟨⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R Z4127 u107 107),(R (R (R Z560 u76 76) u79 79) u107 107),(R (R (R Z560 u76 76) u79 79) u107 107)⟩,Z1560,Z2574,Z3619⟩,⟨Z954,Z1762,Z2829,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4003,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1202,Z2045,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u1 Z415 1),Z4072,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1391 u92 92),Z2383,Z3433⟩,⟨⟨(R Z692 u16 16),Z4145,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1592,(R Z2619 u59 59),Z3680⟩,⟨Z1016,(R u108 Z1849 108),(R Z2880 u64 64),Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4021 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1226,(R u121 Z2096 121),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u12 Z471 12),Z4090,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1501,Z2411,Z3505⟩,⟨Z819,Z1646,(R u37 (R u21 Z2710 21) 37),Z3735⟩,⟨(R u85 Z1062 85),(R u101 Z1901 101),(R Z2911 u116 116),(R Z3906 u36 36)⟩⟩,⟨⟨⟨Z177,(R Z4038 u36 36),Z177,Z177⟩,(R u121 Z1274 121),Z2168,Z3299⟩,⟨⟨(R Z507 u76 76),(R Z4109 u36 36),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1532,(R u108 Z2480 108),Z3566⟩,⟨(R Z904 u20 20),Z1712,(R u62 Z2773 62),Z3784⟩,⟨(R u21 Z1086 21),(R u101 Z1941 101),(R u121 Z2938 121),(R Z3949 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1159 85),Z2009,(R u121 Z3040 121)⟩,⟨⟨Z353,Z4059,Z353,Z353⟩,Z1341,(R u101 Z2311 101),Z3333⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4132 u107 107),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,(R u15 Z1565 15),(R Z2591 u116 116),Z3639⟩,⟨Z967,Z1783,Z2839,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4007,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1213,Z2054,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z441 65),Z4076,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1452 21),Z2388,Z3446⟩,⟨⟨Z717,Z4150,Z717,Z717⟩,(R Z1605 u79 79),(R Z2641 u116 116),Z3707⟩,⟨(R (R Z1037 u92 92) u116 116),(R u108 Z1862 108),(R Z2885 u64 64),Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4025 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1231,Z2117,Z3252⟩,⟨⟨(R u12 Z475 12),Z4095,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u62 Z1510 62),(R (R Z2431 u79 79) u107 107),Z3524⟩,⟨Z830,Z1656,(R u101 (R u85 Z2736 85) 101),Z3760⟩,⟨(R u85 Z1068 85),(R u37 Z1908 37),(R u57 Z2926 57),Z3910⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4042,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1305,(R (R Z2193 u44 44) u59 59),Z3309⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4114 u107 107),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,Z1543,Z2511,Z3574⟩,⟨Z922,(R Z1735 u36 36),Z2795,Z3792⟩,⟨(R u85 Z1107 85),(R u37 Z1960 37),(R u121 Z2942 121),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3960,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1129,(R u37 Z1972 37),(R u121 Z2975 121)⟩,⟨⟨Z284,Z4047,Z284,Z284⟩,(R Z1313 u58 58),(R u108 Z2263 108),Z3317⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4119,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R Z1552 u126 126),Z2553,Z3603⟩,⟨Z928,Z1753,Z2811,Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3996,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1180,Z2026,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z402,Z4065,Z402,Z402⟩,(R (R Z1365 u28 28) u59 59),Z2366,Z3352⟩,⟨⟨(R u15 Z619 15),Z4137,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u15 Z1572 15),Z2604,Z3651⟩,⟨Z972,Z1798,Z2850,Z3862⟩⟩,⟨⟨⟨Z87,Z4012,Z87,Z87⟩,Z1219,Z2061,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,(R u85 Z1478 85),Z2394,Z3489⟩,⟨⟨Z722,Z4156,Z722,Z722⟩,(R (R Z1630 u16 16) u64 64),Z2646,Z3715⟩,⟨(R u21 Z1044 21),(R u101 Z1890 101),Z2900,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4030 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1245 57),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3261⟩,⟨⟨Z492,Z4102,Z492,Z492⟩,(R u62 Z1516 62),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3546⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),(R u62 Z2764 62),Z3769⟩,⟨(R u21 Z1077 21),(R u101 Z1933 101),(R u121 Z2931 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R u121 Z2982 121)⟩,⟨⟨(R Z296 u69 69),Z4052,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1334,(R u108 (R (R Z2273 u76 76) u107 107) 108),Z3322⟩,⟨⟨Z528,(R Z4124 u107 107),Z528,Z528⟩,Z1557,(R Z2563 u58 58),Z3616⟩,⟨Z934,Z1758,Z2815,Z3827⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4000,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1192,(R Z2034 u36 36),Z3105⟩,⟨⟨Z406,(R Z4069 u107 107),Z406,Z406⟩,(R Z1388 u92 92),(R Z2376 u126 126),Z3401⟩,⟨⟨Z651,Z4142,Z651,Z651⟩,Z1584,(R Z2615 u59 59),Z3666⟩,⟨Z983,(R Z1817 u107 107),Z2858,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4018 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1223,(R u57 Z2074 57),Z3211⟩,⟨⟨Z465,Z4086,Z465,Z465⟩,(R u85 Z1488 85),(R u15 Z2400 15),Z3498⟩,⟨⟨(R (R u15 Z749 15) u16 16),Z4162,(R (R u15 Z749 15) u16 16),(R (R u15 Z749 15) u16 16)⟩,Z1635,Z2658,Z3721⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),(R Z2907 u116 116),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4035,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u121 Z1265 121),(R u108 Z2154 108),Z3296⟩,⟨⟨Z504,(R Z4106 u36 36),Z504,Z504⟩,Z1521,(R u108 Z2468 108),Z3559⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),(R u62 Z2768 62),Z3780⟩,⟨(R u21 Z1082 21),(R u101 Z1938 101),(R u121 Z2935 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1154,(R u101 Z1997 101),(R u121 Z3029 121)⟩,⟨⟨(R u15 Z308 15),Z4056,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1338 u92 92),(R u37 Z2291 37),Z3327⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u107 107),(R Z4128 u107 107),(R (R (R Z561 u76 76) u79 79) u107 107),(R (R (R Z561 u76 76) u79 79) u107 107)⟩,(R u15 Z1561 15),(R Z2588 u116 116),Z3620⟩,⟨Z956,Z1763,Z2830,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4004,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1203 u20 20),Z2048,(R u57 Z3117 57)⟩,⟨⟨Z429,Z4073,Z429,Z429⟩,(R Z1392 u92 92),Z2385,Z3434⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4147,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z1597,Z2636,Z3689⟩,⟨Z1021,Z1851,(R Z2881 u64 64),Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4022 u20 20) u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1227,(R u121 Z2100 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u12 Z472 12),Z4092,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1503,Z2416,Z3517⟩,⟨Z823,(R Z1653 u92 92),(R u37 (R u21 Z2716 21) 37),Z3756⟩,⟨(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z3907⟩⟩,⟨⟨⟨Z180,Z4039,Z180,Z180⟩,(R u121 Z1277 121),Z2181,Z3300⟩,⟨⟨(R Z508 u76 76),(R Z4110 u36 36),(R Z508 u76 76),(R Z508 u76 76)⟩,Z1537,Z2485,Z3569⟩,⟨(R Z906 u20 20),Z1729,Z2776,Z3786⟩,⟨(R u85 Z1103 85),Z1957,(R u121 Z2939 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1166 85),Z2011,Z3052⟩,⟨⟨Z366,Z4060,Z366,Z366⟩,Z1352,(R u101 Z2317 101),Z3337⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4133,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1566,Z2592,Z3641⟩,⟨Z968,Z1785,Z2840,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4008,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1214,Z2055,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z443 65),Z4078,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1456 21),(R u15 Z2389 15),Z3454⟩,⟨⟨Z718,Z4151,Z718,Z718⟩,Z1606,(R Z2642 u116 116),Z3708⟩,⟨(R Z1038 u116 116),(R Z1867 u116 116),Z2887,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4026 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1232,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3257⟩,⟨⟨Z478,Z4096,Z478,Z478⟩,Z1511,(R (R Z2433 u79 79) u107 107),Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1657 u92 92),(R u101 (R u85 Z2742 85) 101),Z3761⟩,⟨(R u85 Z1069 85),(R u37 Z1909 37),(R u57 Z2927 57),Z3913⟩⟩,⟨⟨⟨Z258,Z4043,Z258,Z258⟩,(R Z1309 u28 28),(R (R Z2194 u44 44) u59 59),Z3310⟩,⟨⟨(R u12 Z515 12),Z4115,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1548 u126 126),(R u121 Z2516 121),Z3575⟩,⟨Z923,Z1749,Z2798,Z3794⟩,⟨(R u85 Z1108 85),(R u37 Z1961 37),(R u121 Z2943 121),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
