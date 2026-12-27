import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2695146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885450816) (lf 57349) (lf 57349)) (lf 8486322024707295297670) (lf 1695823) (lf 17248944352)) (node (lf 112711552835717) (lf 62126769446957) (lf 122609976533143) (lf 3506497)) (node (lf 118207768879251) (lf 12819341499) (lf 8634112179769926238370) (lf 3424633)) (node (lf 18143888220177) (lf 1153027620096835744) (lf 7584211023) (lf 10469859356))) (node (node (node (lf 1409392645) (lf 15436636262) (lf 1409392645) (lf 1409392645)) (lf 1532077) (lf 14966972559) (lf 3244301)) (node (lf 3422724115) (lf 132504104607889) (lf 16846119067) (lf 3211601)) (node (lf 1261025489527668744) (lf 35738221912093) (lf 1892455) (lf 3408255)) (node (lf 106113677861009) (lf 6778626117) (lf 1657386792527724592) (lf 15033172003))) (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 123709085556881) (lf 3195173)) (node (lf 29138736029701) (lf 1482805) (lf 6376087639) (lf 3490145)) (node (lf 120409073885339) (lf 1564735) (lf 132506789404901) (lf 125353990062096)) (node (lf 55528894275589) (lf 963883583311200390) (lf 2007251) (lf 1376323))) (node (node (node (lf 84122371432583) (lf 983147) (lf 84122371432583) (lf 84122371432583)) (lf 91277957943850287122137102) (lf 22817685572) (lf 3375413)) (node (lf 1237015) (lf 30239992635415) (lf 123709890961617) (lf 3342701)) (node (lf 6375563287) (lf 516143) (lf 7584194661) (lf 126454038577176)) (node (lf 56628540203047) (lf 1794243) (lf 3080313) (lf 125356405981236)))) (node (node (node (node (lf 1335429) (lf 125357211287616) (lf 1335429) (lf 1335429)) (lf 128104447402121) (lf 6375989319) (lf 3187075)) (node (lf 113261375774854) (lf 106114751783081) (lf 9076770979996205891734) (lf 3227975)) (node (lf 118209782145171) (lf 12550824091) (lf 59930162274341) (lf 3539321)) (node (lf 53328528777233) (lf 680003) (lf 110620845065368920025317422) (lf 1376291))) (node (node (node (lf 11074084997) (lf 16107044931) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 7583965263) (lf 3227925)) (node (lf 10403094675) (lf 3691421747) (lf 123160135155868) (lf 3424597)) (node (lf 119307817394313) (lf 4094074909) (lf 61029808136231) (lf 3539327)) (node (lf 1008911880453062808) (lf 125357547602052) (lf 9445818464107210014896) (lf 15435874339))) (node (node (node (lf 13355786375) (lf 15033368672) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 1008921229322190992) (lf 3211559)) (node (lf 3556941829) (lf 1387137825643986964) (lf 778327) (lf 3195235)) (node (lf 10478020867438799962132) (lf 35738356211759) (lf 131957033582820) (lf 9664659472)) (node (lf 95119098552453) (lf 180325276237892) (lf 2023635) (lf 15302197348))) (node (node (lf 92919001325701) (lf 16040468655) (lf 22817570836) (lf 3359031)) (node (lf 1677910023) (lf 1396149973036613654) (lf 123709622460577) (lf 3342703)) (node (lf 10551960982613441822734) (lf 105015844192430) (lf 7315693645) (lf 10201530392)) (node (lf 100617059377319) (lf 5436448837) (lf 138004414546106) (lf 131953475846196)))) (node (node (node (node (lf 1597575) (lf 131954281152576) (lf 1597575) (lf 1597575)) (lf 1044931881915957412) (lf 100949364644900102929432590) (lf 3293443)) (node (lf 6493974569610265067656) (lf 132504104607919) (lf 15034163414) (lf 3457353)) (node (lf 963870385950048390) (lf 35738222026805) (lf 1603340847750348836) (lf 3391869)) (node (lf 53330676293657) (lf 1728707) (lf 1080995317913600174) (lf 12214255651))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 7583965261) (lf 3473689)) (node (lf 14161207443) (lf 3691405331) (lf 53332690034775) (lf 3408215)) (node (lf 972861642219094152) (lf 106115557187741) (lf 1612349146650951718) (lf 10939924496)) (node (lf 417827) (lf 6912925767) (lf 9445818463007429755056) (lf 1925283))) (node (node (node (lf 13355901063) (lf 131956697071716) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 745555) (lf 3195179)) (node (lf 99516339626131) (lf 134702322458773) (lf 123160269373646) (lf 3424613)) (node (lf 8117414157133615939732) (lf 4362592303) (lf 893035) (lf 11275534360)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 1728691) (lf 16107503728))) (node (node (lf 24740957921293) (lf 16040583343) (lf 1540278906820018198) (lf 3522871)) (node (lf 47830433718279) (lf 1107989974220161190) (lf 9445746397716005191840) (lf 3457393)) (node (lf 4362346525) (lf 1441187619047604256) (lf 132507057823917) (lf 98966515908636)) (node (lf 127005875314855) (lf 14027432133) (lf 25502253116) (lf 117659958689846)))) (node (node (node (node (lf 1089541) (lf 15033172035) (lf 1089541) (lf 1089541)) (lf 1044931881915941000) (lf 14966972615) (lf 3449251)) (node (lf 7674638256168252850312) (lf 132504104607917) (lf 14967087323) (lf 3244363)) (node (lf 10330320810210796666888) (lf 4094124061) (lf 8707908163813707907236) (lf 3506557)) (node (lf 123705863938201) (lf 6778626117) (lf 62129856946225) (lf 1597475))) (node (node (node (lf 2617319431) (lf 15772336214) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 101553901350691461298487312) (lf 3522845)) (node (lf 1677893651) (lf 12148170899) (lf 6510338135) (lf 3318163)) (node (lf 6107144219) (lf 106115557073053) (lf 8781695141208057757862) (lf 105562780467216)) (node (lf 1466531) (lf 127008023109831) (lf 203416228479026) (lf 1335416))) (node (node (node (lf 1140924423) (lf 131956831289446) (lf 1140924423) (lf 1140924423)) (lf 7449468967) (lf 14698602707) (lf 3457327)) (node (lf 99516339626117) (lf 1098977826827436180) (lf 1585320401457250336) (lf 3359079)) (node (lf 4228128791) (lf 516155) (lf 1958123) (lf 13087473688)) (node (lf 6641602578041397330052) (lf 1925325) (lf 16577781975) (lf 12080144436))) (node (node (lf 95118293082253) (lf 35737416622097) (lf 135804653084887) (lf 3350935)) (node (lf 3691175943) (lf 9076653868811560468630) (lf 1859683) (lf 3391859)) (node (lf 6509830169) (lf 1153027620231151792) (lf 1957999) (lf 117658213859356)) (node (lf 127005875298439) (lf 15906480325) (lf 25636356158) (lf 12214689846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087801408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 5436465223) (lf 17248944320)) (node (lf 3154255887) (lf 62126769446929) (lf 9076798002144061571270) (lf 3522881)) (node (lf 100615582834823) (lf 16845873339) (lf 1876069) (lf 3449251)) (node (lf 35736342732825) (lf 1597507) (lf 7584210991) (lf 15771861020))) (node (node (node (lf 2483200005) (lf 1925187) (lf 2483200005) (lf 2483200005)) (lf 1925293) (lf 16040714383) (lf 3490065)) (node (lf 3422740499) (lf 8855301943827497320616) (lf 123709890977949) (lf 3342673)) (node (lf 119307280507017) (lf 4362575917) (lf 61029808365639) (lf 3441023)) (node (lf 123705863905425) (lf 6778560517) (lf 141303419363537) (lf 15033720928))) (node (node (node (lf 9597689991) (lf 15033262176) (lf 9597689991) (lf 9597689991)) (lf 11611185293) (lf 132505178579089) (lf 3227941)) (node (lf 1677893637) (lf 33538661720085) (lf 6376087639) (lf 3514795)) (node (lf 1286173) (lf 35738356244535) (lf 128108608659625) (lf 126453501706256)) (node (lf 10773132750418740527108) (lf 1035941177349128326) (lf 2007219) (lf 1597608))) (node (node (node (lf 92919001325703) (lf 1925240) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 22817685524) (lf 3391797)) (node (lf 1677910035) (lf 1396149973036711974) (lf 141302345474257) (lf 3211631)) (node (lf 6375858199) (lf 106115691405495) (lf 62129722662989) (lf 10201423896)) (node (lf 56628540137479) (lf 1925339) (lf 3080313) (lf 126455917625396)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (lf 128104984289445) (lf 7449731143) (lf 3195139)) (node (lf 1187857) (lf 97318524493969) (lf 9076798002144061472918) (lf 3375433)) (node (lf 118209782145159) (lf 16845856923) (lf 1603340847750594628) (lf 3187075)) (node (lf 53330676293661) (lf 811075) (lf 132507192058063) (lf 1376419))) (node (node (node (lf 13221568645) (lf 16107724912) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 5436465169) (lf 3375385)) (node (lf 12013707411) (lf 3959857203) (lf 121510666272924) (lf 3490133)) (node (lf 720660063086346376) (lf 4094009373) (lf 1612349146651181126) (lf 83572547584016)) (node (lf 1335331) (lf 1630279) (lf 8892402629997261095088) (lf 15436374118))) (node (node (node (lf 11208351879) (lf 126459138850916) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 1080978823360118928) (lf 3227943)) (node (lf 83417800140907063963435012) (lf 11363464594523139899412) (lf 778319) (lf 3228003)) (node (lf 10478020867438799912972) (lf 4362592311) (lf 128108541542568) (lf 85772107743256)) (node (lf 125905692598437) (lf 180324605132808) (lf 2023603) (lf 15436415078))) (node (node (lf 92919001391241) (lf 12819226791) (lf 1761367) (lf 3408183)) (node (lf 3691192343) (lf 11437260579116744491030) (lf 141302345441441) (lf 3375473)) (node (lf 1318945) (lf 1581121) (lf 7315693613) (lf 10469269532)) (node (lf 96218610196615) (lf 7315529805) (lf 3113068) (lf 12080578612)))) (node (node (node (node (lf 1335443) (lf 12885884992) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 14027448519) (lf 3326211)) (node (lf 7674566190327676371080) (lf 106114751766697) (lf 1794139) (lf 3490121)) (node (lf 1253401) (lf 35738222026781) (lf 130307766132901) (lf 3416479)) (node (lf 53330676293649) (lf 1859779) (lf 1076488969238724782) (lf 12215148598))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 7584096337) (lf 3490073)) (node (lf 7748434236364146507923) (lf 92484965266054652776169490) (lf 6510338139) (lf 3424599)) (node (lf 972865490711134344) (lf 103916399665309) (lf 128108608413863) (lf 11275468816)) (node (lf 811043) (lf 5839052807) (lf 811091) (lf 16107044899))) (node (node (node (lf 13356032135) (lf 15301804132) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 679955) (lf 3244331)) (node (lf 86321931657349) (lf 846776247694688404) (lf 1843297) (lf 3457381)) (node (lf 8117414157133615890572) (lf 532543) (lf 909419) (lf 98966247473176)) (node (lf 99517413499013) (lf 1695949) (lf 9224480056518695862450) (lf 1376376))) (node (node (lf 42333143965709) (lf 16040452239) (lf 1540282755446259734) (lf 3391803)) (node (lf 47832447000599) (lf 1107989974220161174) (lf 9445746397716005126304) (lf 3482023)) (node (lf 6509830173) (lf 1441187618913386528) (lf 130307497500845) (lf 100066027552796)) (node (lf 127004935774343) (lf 14832771277) (lf 7449862207) (lf 123157516910646)))) (node (node (node (node (lf 1409359877) (lf 15033983072) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 16040714439) (lf 3482023)) (node (lf 7674638256168252833928) (lf 106114751733905) (lf 14832853203) (lf 3293515)) (node (lf 1261025489527685140) (lf 35738221977645) (lf 9003056068993060733092) (lf 3539325)) (node (lf 106113677893777) (lf 827461) (lf 1657386792662171728) (lf 1335363))) (node (node (node (lf 4764803079) (lf 131955757547606) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 132506252353743) (lf 3490079)) (node (lf 3556941843) (lf 12550856883) (lf 6510338135) (lf 3375457)) (node (lf 10404369013426366930962) (lf 103915996946589) (lf 9076843046387410583718) (lf 13087408144)) (node (lf 1859747) (lf 118211393151111) (lf 2023669) (lf 12080971828))) (node (node (node (lf 1677795335) (lf 15436021862) (lf 1677795335) (lf 1677795335)) (lf 4228243471) (lf 14430134419) (lf 3178801)) (node (lf 702645114753925252) (lf 9002857884217955877012) (lf 193520556703776) (lf 3424615)) (node (lf 6375612439) (lf 4228309039) (lf 1925347) (lf 117657945423896)) (node (lf 8412526040113556504708) (lf 1695939) (lf 16577781943) (lf 13087703092))) (node (node (lf 112710479126669) (lf 62126769446959) (lf 122610110881943) (lf 3375425)) (node (lf 5838659591) (lf 4228358203) (lf 6913040483) (lf 3252619)) (node (lf 4362346513) (lf 1153027620231151776) (lf 7584211047) (lf 123155772080156)) (node (lf 6715398561535624495238) (lf 13758931085) (lf 210014103650366) (lf 15772074038))))) (node (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 97318121824393) (lf 6376005711) (lf 17248813248)) (node (lf 113809185431687) (lf 11215908654132681342992) (lf 8191327264458147414166) (lf 3547567)) (node (lf 118207768879239) (lf 12819325083) (lf 59930162520101) (lf 3473785)) (node (lf 53328528777241) (lf 565315) (lf 7449927759) (lf 131951865233436))) (node (node (node (lf 4630814725) (lf 1597547) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 1712209) (lf 3522833)) (node (lf 5570224147) (lf 8855301943827497320592) (lf 123709890863261) (lf 3375445)) (node (lf 119307817394325) (lf 4362575901) (lf 61029808365607) (lf 3473791)) (node (lf 123708011454617) (lf 125907840311429) (lf 141303419314385) (lf 15301640227))) (node (node (node (lf 10134560903) (lf 15772418144) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 132506252353681) (lf 3309861)) (node (lf 3556974613) (lf 1387141674136125476) (lf 778331) (lf 3539297)) (node (lf 33537319477269) (lf 4362592315) (lf 132506789404841) (lf 15771762704)) (node (lf 10773348923200854310916) (lf 5436399685) (lf 2056439) (lf 14362673238))) (node (node (node (lf 84122371432581) (lf 16107110512) (lf 84122371432581) (lf 84122371432581)) (lf 12819243183) (lf 186922480205844) (lf 3424565)) (node (lf 30238247673875) (lf 1396149973036711958) (lf 123709890896033) (lf 3244399)) (node (lf 10551816850932691550222) (lf 106115691372719) (lf 7584194637) (lf 15771828248)) (node (lf 10846928735012479320070) (lf 1053962173398220994) (lf 3080313) (lf 12080472116)))) (node (node (node (node (lf 1204359) (lf 12885778496) (lf 1204359) (lf 1204359)) (lf 128104984289417) (lf 7449862223) (lf 3227907)) (node (lf 82209907356971112272592904) (lf 132503030849705) (lf 9076798001593970114710) (lf 3408201)) (node (lf 819738705199775878) (lf 9224227824150620029082) (lf 1603340847750594596) (lf 3219847)) (node (lf 35736342700049) (lf 1614019) (lf 132507192058031) (lf 12080021539))) (node (node (node (lf 13221601413) (lf 983107) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 62128917192783) (lf 3408153)) (node (lf 14161191059) (lf 3557187603) (lf 123160135041180) (lf 3539285)) (node (lf 7969714099905612644488) (lf 95507501207548606221221916) (lf 1612349146651181094) (lf 85771570872336)) (node (lf 303139) (lf 5839118407) (lf 9445818464107209818288) (lf 1925155))) (node (node (node (lf 13355835527) (lf 15301697636) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488437388) (lf 1728595) (lf 3309863)) (node (lf 86321931657363) (lf 1387141674136010772) (lf 123710025195735) (lf 3342691)) (node (lf 103914386137229) (lf 4362592311) (lf 131957033566376) (lf 10200834072)) (node (lf 99517145063557) (lf 180325276237832) (lf 1859795) (lf 1376363))) (node (node (lf 684626317392527492) (lf 11745419407) (lf 1540282755446358086) (lf 3424567)) (node (lf 5838675991) (lf 105015642742935) (lf 9445746397716005191888) (lf 3408241)) (node (lf 2214830105) (lf 1441187619047702576) (lf 110016382146554406048989228) (lf 10940022812)) (node (lf 127005338443943) (lf 7315497029) (lf 25502253116) (lf 105565330604086)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 1044928033423917192) (lf 14966989007) (lf 3350935)) (node (lf 7674638247921714299016) (lf 132503030833321) (lf 6376087635) (lf 3162443)) (node (lf 18143619768341) (lf 4362575931) (lf 9003074085041039229124) (lf 3441021)) (node (lf 88521223381137) (lf 1613893) (lf 1974385) (lf 12885426211))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 6510223377) (lf 3522841)) (node (lf 1220629) (lf 12282405043) (lf 6510338139) (lf 3490135)) (node (lf 972865490711117960) (lf 106115557138605) (lf 9076870068535266394310) (lf 98965710602256)) (node (lf 1351843) (lf 6912794631) (lf 811059) (lf 16107462768))) (node (node (node (lf 7305658333200028598407) (lf 15435915366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243495) (lf 6107619411) (lf 3309867)) (node (lf 99516339658901) (lf 1098981675319574692) (lf 193520556818512) (lf 3506533)) (node (lf 2214813719) (lf 4228341815) (lf 876643) (lf 100065759117336)) (node (lf 125906229502117) (lf 1679555) (lf 16443547829) (lf 100067638165556))) (node (node (lf 9887797121271134789636) (lf 8781505959783715618958) (lf 119311441748167) (lf 3178813)) (node (lf 3691175955) (lf 1107986125593821334) (lf 9445746397715736690848) (lf 3506545)) (node (lf 2214797329) (lf 106115691421873) (lf 1080994218401956012) (lf 105563585773596)) (node (lf 127005875364007) (lf 15906513101) (lf 25636487262) (lf 125356540198966)))) (node (node (node (node (lf 2483101701) (lf 15301640259) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609442) (lf 13893165199) (lf 3547567)) (node (lf 1204243) (lf 132504104607913) (lf 14832853147) (lf 3342667)) (node (lf 1261021641035644936) (lf 35738221977629) (lf 9003074083391570215076) (lf 3359103)) (node (lf 123705863938193) (lf 565253) (lf 1657386792662171696) (lf 14362001443))) (node (node (node (lf 2617434119) (lf 14362280022) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 123709085573265) (lf 3522847)) (node (lf 29139004497941) (lf 12282388627) (lf 6510338127) (lf 3408225)) (node (lf 102814874558611) (lf 864795044787617948) (lf 9076870068535266164902) (lf 117657408552976)) (node (lf 1351717) (lf 127007486173319) (lf 2056437) (lf 12215189558))) (node (node (node (lf 1677795333) (lf 16107044971) (lf 1677795333) (lf 1677795333)) (lf 7449600047) (lf 14698569875) (lf 3211569)) (node (lf 810731505810817156) (lf 1098981675319459988) (lf 123710025179297) (lf 3178861)) (node (lf 6375858209) (lf 4228309039) (lf 2056427) (lf 123155503644696)) (node (lf 1368103) (lf 1794255) (lf 16577650871) (lf 117659824472116))) (node (node (lf 112711552868493) (lf 62125695688721) (lf 119311441649815) (lf 3408193)) (node (lf 5838921751) (lf 4094124083) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 6509830161) (lf 9445602264933595480224) (lf 62129856897103) (lf 125354795368476)) (node (lf 8486322024707362447522) (lf 15906611405) (lf 210014103650366) (lf 131953610063926))))) (node (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 128104984289447) (lf 7449747535) (lf 3162371)) (node (lf 113261375783055) (lf 11216124826914795126800) (lf 9076798002144061571222) (lf 3211591)) (node (lf 118209782161559) (lf 16845889723) (lf 55531981545509) (lf 3506553)) (node (lf 35736342732817) (lf 581699) (lf 7449927727) (lf 10469965852))) (node (node (node (lf 10000343173) (lf 1925315) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 6510223439) (lf 3178773)) (node (lf 10134659219) (lf 1466419) (lf 123160135155916) (lf 3391829)) (node (lf 119307280490633) (lf 4094074925) (lf 56631493189671) (lf 3506559)) (node (lf 123708011454609) (lf 112163408068740) (lf 9445818464107210014928) (lf 15302156388))) (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 1080987069898670284) (lf 3326245)) (node (lf 3557007381) (lf 1387141674136125460) (lf 6376054863) (lf 3162467)) (node (lf 33537050976269) (lf 4362592315) (lf 132506789388457) (lf 131951059927056)) (node (lf 99517413531813) (lf 4765294601) (lf 2023651) (lf 15033761888))) (node (node (lf 92918464454789) (lf 11879702671) (lf 186922480205844) (lf 3522869)) (node (lf 47830433718291) (lf 1396146124410372118) (lf 141302345441489) (lf 3309935)) (node (lf 10551960982613844475918) (lf 105565935583406) (lf 7584194605) (lf 131951596797976)) (node (lf 10847144907794593103878) (lf 1679437) (lf 3080313) (lf 15772057652)))) (node (node (node (node (lf 1335431) (lf 15772155968) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 7449731087) (lf 3252619)) (node (lf 82209907429036952849055752) (lf 106114751783057) (lf 123709622509721) (lf 3424585)) (node (lf 963853893275631750) (lf 1548349) (lf 1603336999258325028) (lf 3375485)) (node (lf 53328528744465) (lf 1630403) (lf 131407143362735) (lf 12080930868))) (node (node (node (lf 11074183301) (lf 1597560) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 6510223437) (lf 3424537)) (node (lf 10403111059) (lf 3959873587) (lf 1826911) (lf 3359063)) (node (lf 972865490711134356) (lf 106115557187765) (lf 1612345298024710182) (lf 9663963152)) (node (lf 319523) (lf 6912860231) (lf 9445818464106941382832) (lf 1335403))) (node (node (node (lf 11208417415) (lf 15772450916) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 712787) (lf 3162411)) (node (lf 99516071190675) (lf 103915996881045) (lf 123710025162959) (lf 3391845)) (node (lf 6936696433977169445004) (lf 4362592303) (lf 1925227) (lf 10939990040)) (node (lf 125906229469349) (lf 180325276221448) (lf 1859763) (lf 1925288))) (node (node (lf 756683911430455428) (lf 16040452263) (lf 1540282755446358038) (lf 3506487)) (node (lf 30238247673863) (lf 855784546461073558) (lf 8302034753247350751392) (lf 3441009)) (node (lf 2214830097) (lf 1441187619047702560) (lf 132507057823949) (lf 11275567132)) (node (lf 100616656707719) (lf 7315496973) (lf 3113020) (lf 13087719478)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957384) (lf 16040730831) (lf 3416479)) (node (lf 7674638256168252850316) (lf 106114751766673) (lf 1558297154224275482) (lf 3195211)) (node (lf 18143619751945) (lf 4094124085) (lf 9003074085041039229092) (lf 3473789)) (node (lf 106113677893785) (lf 630853) (lf 62129856946257) (lf 12886237248))) (node (node (node (lf 1543577607) (lf 14362173526) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 7583965201) (lf 3244315)) (node (lf 29138736029715) (lf 12550840499) (lf 53332690001999) (lf 3391835)) (node (lf 3959660571) (lf 106115557138589) (lf 9076870068535266394278) (lf 100065222246416)) (node (lf 1368227) (lf 98531217821735768159698950) (lf 679987) (lf 983075))) (node (node (node (lf 1122313) (lf 15772467302) (lf 1122313) (lf 1122313)) (lf 3154436111) (lf 5839151123) (lf 3326251)) (node (lf 99516071190661) (lf 1098981675319574676) (lf 193520556818464) (lf 3539301)) (node (lf 4228128795) (lf 4228341815) (lf 1941739) (lf 105563317338136)) (node (lf 125906229436549) (lf 1794253) (lf 16443539636) (lf 105565196386356))) (node (node (lf 86321394720901) (lf 1450033) (lf 122610110881991) (lf 3309885)) (node (lf 5838659603) (lf 1107989974220062870) (lf 9445746396616225063072) (lf 3359091)) (node (lf 4362346521) (lf 869299194305052832) (lf 1067481769849749676) (lf 13087506460)) (node (lf 127005338427527) (lf 14832738501) (lf 25636487230) (lf 126456051843126)))) (node (node (node (node (lf 4630585349) (lf 15302418532) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 16040845519) (lf 3383707)) (node (lf 1543675923) (lf 132503030800529) (lf 14967070931) (lf 3359055)) (node (lf 1261025489527685128) (lf 4362575925) (lf 9003074085041038983332) (lf 3383707)) (node (lf 123708011454621) (lf 6778560517) (lf 1657386792661942320) (lf 14362632278))) (node (node (node (lf 4764917767) (lf 125359358771296) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 132506252353741) (lf 3178789)) (node (lf 1946361877) (lf 12550824083) (lf 794719) (lf 3440993)) (node (lf 120407060603027) (lf 851282596235411612) (lf 9076870067985174806694) (lf 123154966773776)) (node (lf 55528894341157) (lf 127008023044231) (lf 2007267) (lf 12886278208))) (node (node (node (lf 1677860873) (lf 16108052592) (lf 1677860873) (lf 1677860873)) (lf 7449468943) (lf 5570600981) (lf 3227955)) (node (lf 810733704834072708) (lf 1499191) (lf 141302345490641) (lf 3309933)) (node (lf 4228079639) (lf 516151) (lf 1941613) (lf 125354526933016)) (node (lf 30239724199943) (lf 1925327) (lf 3080313) (lf 123157382692916))) (node (node (lf 95118293049477) (lf 35737416605713) (lf 122609976631495) (lf 3440961)) (node (lf 100615582834835) (lf 11584834534455804051482) (lf 15504023779) (lf 3408249)) (node (lf 6510092321) (lf 1153027620231053472) (lf 62129856897071) (lf 126454307012636)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 141303419248833) (lf 12214796342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x219e0b8834b06dd 0xbda434c3b108d9 0x1afa177c2ef0b96 0xb7217bc62f0e06) (w 0xbca169c2d30b86 0x73416942dd856a 0xd7c2fc486b81b2 0x21be227846e90db)) (q (w 0x1b4430c87150bd5 0x21c62b0839b0a22 0xb1a439c7130d9d 0xb5a43ac2a9018a) (w 0x1c7c3574877866e 0x19a2345c68b10f3 0x21ee31586698e3e 0x314154811b05ca))) (q (q (w 0x21fe25f886c90fb 0x1af4440c7130e21 0x135c442c5eb1107 0x147a444c569110f) (w 0x71228cc5190b7e 0xc30386090c7e 0x81610283768a3f 0x222e2e585cf0a6d)) (q (w 0x17e2446c57b0bed 0x223e35986190e46 0xb92448c5b708dd 0x225607e88938552) (w 0x1c7244bc44f08c5 0x226e38788998e3e 0x132444ec5ef0bf2 0x1324447846e913f)))) (q (q (q (w 0x122a450c44f01fa 0xb5a242c4850b92 0x2204376448b8b76 0x22962cd85eb1147) (w 0x1bf2453c4fb0a55 0x22a62f1871d0e3e 0x22ae357871f0d49 0x1bde30f86f70b71)) (q (w 0x1a5a456c7130cf9 0x1c7c35d48af8e1a 0x1364459c71d1163 0x19963818664916b) (w 0x1a9a45bc5b30a1d 0x1c042f148b98e26 0x22f635f88bb8c32 0x1b02458c8b10d5d))) (q (q (w 0x22b433146c18d86 0x230638186a8917f 0x185c461c6ff0bc5 0x8aa463c6a7118b) (w 0x6d40e381cf109e 0x232e1a685f89193 0xdc445dc8bb0cfd 0xa4e149822a919b)) (q (w 0xb24462c8c50cc5 0x96c12b82e2919f 0x234614e838084b7 0x1362469c2a90591) (w 0x1ae434d48d5917a 0x235e10e83d10caa 0xb5a46cc1ef05e9 0x103c2fa48db8572))))) (q (q (q (q (w 0x87430a8656881f 0x198c38986fe8caf 0x237e0f782ee91bb 0xb5a470c57b0bf5) (w 0x8ec11548e3856a 0x239638986628477 0x20be3dc882f002d 0x239e0f885db0a79)) (q (w 0x119a474c1e905dd 0x1b0c35548eb8b6e 0x1f7c0d287d68d57 0x6640cb880691db) (w 0x6d40db821491df 0x23ce381870091e3 0x22e437f48f58cfe 0x1b6638f86d891ef))) (q (q (w 0x23e62e485d105e9 0x1c1232ac6550439 0x167c37885e10c36 0x23ee2ff85ae8c37) (w 0x106424c83f707c9 0x4d247ec4f509ee 0xbd247fc19701aa 0x6e43c989018bba)) (q (w 0x199438a4903836e 0x241638187148ccb 0xb8a332c6650bdd 0x22b43884907869a) (w 0x4d2484c36f115b 0x22bc371490b81a6 0x1aca457c58907a2 0x243639186b38e06)))) (q (q (q (w 0x1c0c347490f88da 0x19b6381866c8d1f 0x1bec30649118e46 0x245600186531227) (w 0x86248bc71d10fd 0x8fe2ba823f048a 0x1a62122c61f122d 0x244e1e880031226)) (q (w 0x17ba442c88509a9 0x17ba48bc6170e22 0x246626d88839106 0x1a3248dc2a90589) (w 0xdc248ec6a70e26 0x16d4171491f869a 0x248e15482e29243 0x17e2492c26d0111))) (q (q (w 0x185430949279166 0x18562d9850a8c27 0x185c35386cf08c2 0x1c9c36084d48d4f) (w 0x1ad2367c87f097e 0x24a633786b58d86 0x8aa46dc0d111b5 0xd34491492b8576)) (q (w 0xaa41af82e2925b 0x24c61b1837a925f 0x1ff21e0c38f0781 0x17ba499c7f50ac2) (w 0x22fc1b749099212 0x24de21984da926b 0x11ca441c88309ad 0x22b42f649299252)))))) (q (q (q (q (q (w 0x24e62b385ec915b 0x17b2349c6c30d25 0x187431a493b8b32 0x24f61cd84688c6b) (w 0x1dc249fc39b08c1 0x230438a4941817e 0xe542f584691287 0x251628b851b0abe)) (q (w 0x251e30c87150bdd 0x1836307860d0005 0x16dc30c86a908c5 0x19942f782c70e2a) (w 0xb242db84628c1f 0x16bc1fa85768c33 0xc3c2f746a98b52 0x252e1cd87e09293))) (q (q (w 0x2536062831f0c1d 0x157c2d5494f8f76 0x254e1cd87f492a3 0xbca4aac3ed0bd5) (w 0x24ae0db81f51256 0xb524abc0b508d1 0xc1c2e94959856a 0x19c630e867092b7)) (q (w 0xddc4aec3410bed 0x258606288d292bf 0x26a30ec61d0ccd 0x245410e46678536) (w 0x258e2af85ea922b 0xb1a4b2c1d512b1 0x253c3df49678cca 0x194e329821c929f)))) (q (q (q (w 0x17ac4b4c94308c5 0x1a6634c83d092d7 0x8aa4b6c32f0455 0x1bc219dc33b0666) (w 0xe6c1e446f18de6 0x198c389862c92df 0x25c634983c88cc7 0xb22120c24105ad)) (q (w 0xd7c43e4973818a 0x1bcc348487d81d6 0x250606289408d23 0x1c7630f871d1195) (w 0x1cca43ec17910f9 0x3ac17448cb80be 0x21ee43d811e92eb 0xa4bbc8b90c59))) (q (q (w 0x25d2303c6090c0e 0xc3c1bb460986be 0x25ee070847292f3 0x25f623189770235) (w 0x25ca4bfc97708c5 0x11c24c0c1ad0362 0x118c352861f0d5e 0x1abe0f887be8c3f)) (q (w 0x19fc317c7030c5d 0x26161b8811b1307 0x24224c1c983023d 0x1c442f54987869a) (w 0x26262b086178c2e 0x121a4c5c0c10241 0x25a4c6c0e1095e 0x19f41b7498f80f2))))) (q (q (q (q (w 0x264e2b087c89323 0x13624cac6bd126d 0x1fb2458c4731162 0x1ac04c46af8d5e) (w 0x22861af88a0932f 0x259e19480c712cd 0x1c4c1a5817f1321 0x1c4618f85ef0e22)) (q (w 0xb2a4c8c43309a9 0x5cc44142cb8cca 0x249c26b49998652 0x17aa4cec16b1337) (w 0xc242e9499f8ac2 0xc9c2f643098616 0x1acc236430b8ace 0x268e13680909343))) (q (q (w 0x12fc1a9817f1335 0x25b619a896c934b 0x145a4cbc29f132d 0x17e24d3c51b07f2) (w 0x26ae26489a986a6 0x17ba4d6c3290c1d 0xca406388971286 0x3ac43d8974935f)) (q (w 0x1324239487b869a 0x15ec2fa49758762 0x4dc09c88d69363 0x26d638187229367) (w 0x26de10f822106cd 0x26e60038005021d 0x17b44ddc9050da1 0x26fe180833c937b)))) (q (q (q (w 0xcfa4e0c4cf0905 0x120a4e1c37f033e 0x12224e2c459099a 0x271e2ee810908b6) (w 0x27261cd88b708c9 0x54a4e5c109105d 0x137424449cd833e 0x22ac23144dd891a)) (q (w 0xce411548ab90de 0xe5428e43318662 0x25fe4bf8118939f 0x2fc4b4c9690bdd) (w 0x274e0cf838093a3 0x2756028805305e9 0x16424ebc1bd05a5 0x161c46b49d98836))) (q (q (w 0x1a2c1e549db8b0a 0x277627f85368d17 0x4ca377c7030ddd 0xec430f49df808e) (w 0x1324436461f889e 0xe041b2833093c3 0xcc449849e386fe 0x278c14c82910456)) (q (w 0x1b4638186d093cb 0x240a4dac9b50db5 0x133c27a49e7820e 0x129427b49e98876) (w 0x128c27849eb887e 0x15842f649ed899a 0x15e41d5853e93df 0x27ce1a085f893e3))))))) (q (q (q (q (q (q (w 0x27d6244853305e9 0x4ba369c6f30da5 0xdfa4fbc133004e 0xa6411549f984c6) (w 0xdec1c0836306ca 0x177c4a3870093f7 0x24164828700928f 0x11cc4fec8790df9)) (q (w 0x11ba4ffc3b10bbe 0x27f622785df13fa 0x17e2500c3630455 0xa41694a039152) (w 0x2d44eb4a05804e 0x177c47b846293af 0x8ee132823a91ef 0x1682503c0490a75))) (q (q (w 0x13ba451c5eb1146 0xda41bb44ab8956 0x282e26489fc9413 0x28362df85cf05a9) (w 0xb62507c437079d 0xa508c5bf0b9e 0x1c44d946138c26 0x26ce0b781490296)) (q (w 0x187a509c4cd0909 0x176429d461f81fa 0x177a50ac4ff0a82 0xd041bd4a17920a) (w 0xa444b64a19861e 0x41c50588389437 0x7e417a4a1d81c2 0xdfc1b2896c943f)))) (q (q (q (w 0xc041b34a218702 0x227e1a9889e9447 0xb62112c2250679 0xbc219ec5d503ae) (w 0x9ac17a4a2584de 0x14b2513c2b505ba 0x176c16e4a2989f6 0xb745138a229457)) (q (w 0x28b622788f69447 0x1c02120c24105b1 0xc9444f46ef8dde 0x1a0e34286828e03) (w 0x1682517c26305dd 0x111404d4a31886e 0x28d627d852e9467 0x24342374a378762))) (q (q (w 0xb5a51cc4c91356 0x2742511c2b51446 0x1c0c36d49d1889e 0x1c0e16f89e68db7) (w 0xdfa4f3c4ff0a69 0x22aa517c365145e 0x13244d048ab889e 0x1a1431e49a18e46)) (q (w 0x28ee1a988cc8c7b 0x1dfa51ec3250ee5 0x286c4fd4a3f864a 0x13242fc4a1b9442) (w 0x12e02589249443 0x17a20fec1b703f9 0x15642c945e98aba 0xf0e1c783c28b27))))) (q (q (q (q (w 0xe9a280c3930a01 0xe341d443a7871a 0x7ee0db81fa8753 0x7fa100c1b70401) (w 0x15642c841ff836e 0x15d62ab85748b23 0x7622bbc5570aed 0x6d40ed41d9836a)) (q (w 0x8ee0da823a83b7 0x21da492c55913b1 0x15442b6487781aa 0x122e2e5848a8adb) (w 0x79a0f2c1af03c9 0x6c415941e7835e 0xede1c383b68567 0x16220e1c1ad0385))) (q (q (w 0x155427e45898aa6 0x7160d681c489fb 0x23f22aac0ed12e9 0x176c49548fd871a) (w 0x8fe2ab823e9257 0x21ea4bac0c71359 0x131c207487b82ee 0x26b62a989da881f)) (q (w 0xa28fc1ad0a3d 0x182c00146118c22 0x182e327821c8007 0x98210ec6510439) (w 0x197c15942618cb2 0xbfe33982fe8567 0xf42327c69507a1 0x1a6c1e846518d2e)))) (q (q (q (w 0xf4634e83d08cb3 0x125a208c69f0821 0x1b2c27e44978d6e 0x19ce36684fc8cbf) (w 0x13f234ac6c909f9 0x1be42dc44fd8d8e 0x104638f84108b73 0x125a17fc71305fd)) (q (w 0x1c4c2dc44978e26 0x98637982608b73 0x18ca311c6c30c45 0x1b0c31d46338d86) (w 0x18e634286388c77 0x182a312c6850c49 0x1c2c327460b8e16 0x13f638584fc8c9f))) (q (q (w 0xa320c70d0c81 0x1c3410e40038e1a 0x19463868650843b 0x18a2342c70d0d29) (w 0x1bec32146298df6 0x192e37d864a8c87 0xaca344c6fb0d11 0x1bec32f42b38df6)) (q (w 0x184635c86108cbf 0x191a32cc6b90cb1 0x209c00b46478cf2 0xf6e1ed80168cf3) (w 0x5a1c8c391002d 0x1e6400b438d871a 0x1a5e41280168d2b 0x5a1c1c383002d)))))) (q (q (q (q (q (w 0xe4c00b438f871e 0xf561ea80168727 0x5a1f0c3e1002d 0x207c00b469b8f86) (w 0x1a7e40180168d3b 0x5a35bc82b002d 0x1fbc00b46b9902e 0x1b1e41080168d87)) (q (w 0x5a364c759002d 0x1f6c00b46cb9036 0x1bce39d80168d9b 0xf9200bc777002d) (w 0x2c1f24015802a 0x4600883e48017 0x14021f2c7b10cf1 0x6ac34a45018376))) (q (q (w 0x1a563d786968cf3 0xe4a1c1c79b0705 0x6cc33943938376 0x13f60d984fc8ce7) (w 0x197a342c1b30d09 0x1e2c34d465f8366 0x1a6e3d3869c8d2f 0x1ada34ec7970d3d)) (q (w 0x1e7c35c469f8f6a 0x1ae63c986c28d6f 0x1b22361c7ab0d8d 0x1e8c36546c78e9e) (w 0x1b2e3c786cc8d93 0x5a366c7310de5 0x24ac17740178eda 0x17c42af851c8de7)))) (q (q (q (w 0x1bee45d83728df3 0x1c2e15682ab1229 0x2c0088015105d 0x3fc417470d90c6) (w 0x3f417247138206 0x176c29d471f8696 0xb9239dc1f10e63 0x27843acc7290ce2)) (q (w 0x1dde07e82a906be 0xb1a152c2650549 0xaa43c9c5e111ba 0x73c15c82d88f33) (w 0x178c47a836e8f87 0x28c23f7c3530fb7 0xc743f748038ac2 0x206e1d887e2902f))) (q (q (w 0x11cc22b83b30c19 0x15ec3f1481f88de 0xa0c46648218fd2 0x209e45d8866904b) (w 0x20ae18f83250ee1 0x237647c81ef0721 0x209a447c88f10dd 0x1bbc2d04827864a)) (q (w 0x14da377c4370bbe 0xa5c50048f583e2 0x24561c0837b051e 0xb52495c191126d) (w 0x114448949d9805e 0x2fc234491388a6 0x25de4bb846893b7 0x6f42874a018242))))) (q (q (q (q (w 0x118405a85b305a6 0x28c645c887308d2 0x239445c88eb058d 0xa5c147822a91d7) (w 0xa5e072860c851f 0x17e2520c34106ed 0x12d426b4a438966 0x218c1478748948b)) (q (w 0x2fc08d4a478f72 0x118a525c0eb1493 0xac41724a4d88a2 0x46a072c0e50563) (w 0x17e2527c0b901c6 0x16dc1724a519132 0x22e4334846314a7 0x3ac08d862d0c56))) (q (q (w 0xd7c25f85fa94ab 0x29662bd852a94af 0x2c00880150d39 0x297603b809a94b7) (w 0x17e2048c0790121 0x117c2dc4a5f86b2 0xa5e077829694c3 0xcb2531c0eb05c9)) (q (w 0x193e3278a658cea 0x272a533c3190bdd 0x94c2fb49cb8216 0xe142304a6984a2) (w 0x93c1744a6b8712 0x15442f54a6d84a2 0x29c611885f094df 0xe862b483a10d4d)))) (q (q (q (w 0x14ba539c3150bdd 0x93c5144a75807e 0x1b4c3824a7784a6 0x29d601e8a748da7) (w 0x47c53cc6350e11 0x13ec2854a7b8bca 0x29fe53c85e694fb 0xdba53ac4fb14e9)) (q (w 0xcc1c64a81868e 0x2a0618a8a809507 0x2c00a80110d35 0x29c61198a70950b) (w 0x1c1a543c4bf1405 0x6d45414a898d26 0x296e4078a5a9507 0xfa61f483eb0d4d))) (q (q (w 0xdc2545c6e50b11 0x15e44ae4a8d869e 0x2a461f585ea951f 0x2a4e32c86df0ad9) (w 0x1ba42c44a958472 0x2c00886b6952f 0x118254cc839002a 0x19fc1b74a9b88a2)) (q (w 0x1a441e74a9d8c5e 0x26ec28546318c62 0x26ee1d584848d23 0x260a54fc40509ad) (w 0x12fc4414aa181c2 0x2a9619289089547 0x1962553c8ad06dd 0x1a62554c4bd0966)))))))) (q (q (q (q (q (q (q (w 0x1682555c4bd0966 0xa441154aad8ac2 0x6d416a42998532 0xeac2464aaf8372) (w 0xc3c48b4ab181c2 0xa841c04ab39462 0x19ec33482e4956b 0x159c4568372956f)) (q (w 0x156c28048ad8646 0x27664ec82d68a03 0x220a55cc45b0721 0x22cc2fa4abb861e) (w 0x105c2c84abd89ae 0x9e613c8a8c957f 0x135a546c0bf08c5 0x22f426d4ac1917a))) (q (q (w 0x2b1653b83709587 0x2b1e1cc85690a15 0x136a564c34b05c9 0x100c2954a9f953e) (w 0x9fc1b94acb880e 0x2b3e0f482f0959b 0x2aca568c55f0be1 0x2b4e2f386ff0736)) (q (w 0x70a56ac16309ad 0x231c5354ad7846e 0xe8c061846894d7 0x2b6e18f85ec95b3) (w 0x14420c84810781 0x2b7618385e88903 0x12a625683d70951 0x2292256c6c10e0d)))) (q (q (q (w 0x22044f748a58af6 0x287e2ed8a1e95bf 0x4ba233c61508cd 0x21cc4614615820e) (w 0x2b8e45087bc95c3 0xf0a572c39b0795 0x12242678ae78092 0x11c5034ae9890e)) (q (w 0x1aec43c846e940f 0x41c2434aeb89ae 0x266625f899895db 0x220a44ec3291139) (w 0x10cc46a4aef8652 0x2bc6032813491ab 0x1222579c87910dd 0xf0a57ac10711f2))) (q (q (w 0x2bde24484870832 0x14aa57cc0650d2d 0x21ba57dc57d075e 0xc3c5684afd81fa) (w 0x75c2e782d30a2e 0x2b4606b85d5067a 0x2bfe09780450269 0x251a45ec8bd09a9)) (q (w 0x75428b4b01861e 0x34c34b4b038ae2 0x1bf42ef4b05819a 0x2c2627f8516960f) (w 0x1a5a512c2711449 0xe6c4ed4b0b81a2 0x2c3602781fe93b7 0x17d2560c1791581))))) (q (q (q (q (w 0x3c43094b0f8b02 0x1a641e8881f01ce 0xeb4207841081e3 0x1a62207c8990b02) (w 0x24142f544118c86 0x283a588c5df120b 0x2bcc3154b1380be 0x2c561b1823a95e7)) (q (w 0x256258bc0ed1415 0x26d42fb4b15962a 0x2c6606c833c936b 0x2baa585c0d91615) (w 0xdca258c4b108aa 0x2c6e1918a7194e2 0x118a58ec8a90bed 0x6c41714b1f892a))) (q (q (w 0x3cc2384b21835e 0x2c9633486fc9647 0xaa41728b278bc6 0x2cae15482c69653) (w 0x46a4bbc9770235 0x2f408d4b2d8c6a 0x2cc60c8811a965f 0xdb449dc93b0bed)) (q (w 0x1bdc33e87210e1e 0xe24154831f0b72 0x2baa599c34d0716 0x29ac4164b3582e6) (w 0x2cde0b68a5494d7 0x2ce62f086d30a15 0x178a59dc1cf05a5 0x80c29b4a899512)))) (q (q (q (w 0x1794369850e967b 0x2cfe2ec84888da7 0x122236bc61d0dad 0x298a5a0c4870832) (w 0x2adc1b74b438552 0x2d160bc84d6956f 0x2d0a5a3c199025d 0x2d2e3388b4986be)) (q (w 0x22325a6c19f09e5 0x1442434b4f869a 0xeec2424b518906 0x2d561d3851a96a7) (w 0x47a5abc04f0911 0x91437e4b5980be 0xca41634b5b8bc6 0x2d7e15485b896bb))) (q (q (w 0x280a5aec2a916b9 0x2d8e2578b6186be 0xd7c5b2c57b1639 0x2da60bb836e96cf) (w 0x3ac5964b6b8696 0x2ca596c5e50e12 0x40406782b908b6 0x2d4e0828b5296db)) (q (w 0xdb25b7c24b0ae9 0xd7c1724b71869a 0x2dd6191893896e7 0x167a5bbc2a91591) (w 0x15d25bcc283086e 0x1c9c2fa4b7b8492 0xc7c1624b7d8d6a 0x110c03d809a96ff)))))) (q (q (q (q (q (w 0x110e0de851880f7 0x135a5c0c18b06dd 0x11642434b838976 0x2e1615e82f488b3) (w 0x14ba5c3c31f06dd 0x22644d54b8983ba 0x2e364f7870f1717 0xbd25c7c5d105e5)) (q (w 0x12457a4b9183e2 0xbd25c9c5dd008e 0x2e2c37e4b958b9e 0x5c440b4b978bbe) (w 0xad42ea82d8902f 0x73c06782d89733 0xe1c52c4b9b8baa 0x4fc0594a598716))) (q (q (w 0x2e6222ec45d027f 0x4f41864b9d839e 0x2e8644882e6973f 0x121424383bf1571) (w 0x9a42c84ab98bb2 0x73c15b82d49747 0xa4e1448292974b 0xf025d3c5db05e1)) (q (w 0x2ea629b85390bb2 0x2eae1ab835d11ad 0x7920ecc03303b1 0x2eb6295852f04b2) (w 0x2ce25d7c4ff0e75 0x3243094b398ac2 0x543634bb18176 0x2ece3b2800b0022)))) (q (q (q (w 0x19a4079889105c9 0x5b4597489190f2 0xbc013820e965f 0x1c2e38582c6976b) (w 0x17ba5dbc3290bdd 0x5f426c4bb9864e 0x12440974bbb886a 0x2ef624784848923)) (q (w 0x150c5d74bbf820e 0xb1411b85f0975f 0x17c644088e5064e 0x2dfe0d681b116fd) (w 0x4bc4fb80cd0cf1 0xc7c49a8b7e9783 0xfbc03a49358f1a 0x1a43e1867887df))) (q (q (w 0x113c57547c380c6 0x16225e1c4bb02fe 0xd4c50146e38dc6 0x29fe53f811a978b) (w 0x19e45e3c0d70679 0x2f2615a810301fe 0x28e25e5c1cf0f11 0x2a7408d4bcd889e)) (q (w 0x2b3e1b28ace953b 0x6cc0d783b10a5d 0x2f461cd850e979f 0x15ec2964bd390e6) (w 0x151c3d987a917ab 0x6cc0d787890a86 0x1e925ebc6fd0db2 0x1bfc4398bd717a2))))) (q (q (q (q (w 0x1edc0d981ad0bbe 0x236608588d897af 0x19e25ecc17114fd 0xbd406b8bdb83de) (w 0xad45e48b9d1736 0x1e941cd86d29793 0x2f260d981ad1792 0x2f760d981ad17a1)) (q (w 0x2f3e37e86d9179d 0x176c3d485dd0f3a 0x2f245efc7b70bbe 0x35c33c4bc98f6e) (w 0x14044ad4be1819e 0xb440e381cf0456 0x2a924adc7ad0356 0x1d341b1879502ee))) (q (q (w 0x1f6a552c3411792 0x276a5f1c183064a 0x1e942ef86ff1172 0x2f963db876b0baa) (w 0x29e62f18a790241 0x1e5410c818300ae 0x2f9416a896d047a 0x1dac4ad8aa50456)) (q (w 0x1eb40d580ad01a2 0x2d45e4874d17ae 0xbd40f882dd144e 0x27620c1c7b7056a) (w 0x2a94115823d17ca 0x364013876b0432 0x7bc0c18679039a 0x6ac17a8a2705ba)))) (q (q (q (w 0x1d345eb82b50f5a 0x9c10a41839792 0x2e5c3ca423d839a 0x85c16882cf162a) (w 0x42c022879d042a 0x1eb4176823d0cf2 0x8f60538bd70f6e 0x177c167c5611209)) (q (w 0x1ecc2ea87a505a3 0x1e544b6829d13b2 0x9c3b5821917b2 0x7a433c81cd01b2) (w 0x29c11e82f1009e 0x1eb40d5818301c2 0x1d345eb87b7056a 0x177a0c1c0b51792))) (q (q (w 0x2f7c0c1423d979e 0xbb61b288e88307 0x178c38486351491 0x1eda4adc33b0ed6) (w 0x7341084a49972e 0xbc408482650cf2 0x23645eb81e9144e 0xb4a552c2b50bba)) (q (w 0x19e40bb81cd12b6 0x1eb40d580e10212 0x177446c8bc90e9a 0x29243ce8aa5056a) (w 0x1daa4adc1830f6e 0x2f3e1698be30676 0x1edc3d681ab039a 0x2a940c18bc90e9a))))))) (q (q (q (q (q (q (w 0x17744ad82dd0682 0x2f3a5ebca490f3a 0x2cc182822b038e 0xd045eb867908b6) (w 0x2364552895b05ba 0x6ac524879d0bba 0x1d343db82b50f5a 0x2f6a4adc1831792)) (q (w 0xc3416e82f1015e 0x7340e3822b06c6 0xb5c16985bb0b7a 0xad43d681ab12da) (w 0x60e4ad87950306 0x2e9c3ce823d0f51 0x60c1b281e9154a 0x1edc15a895b0f2a))) (q (q (w 0x8f60fa89dc8307 0x4ca0c1c1830f11 0x2c94173495b9726 0x3ac0d881af0bca) (w 0x29260c1879113bb 0x2c82552c5e30f6d 0x2f2638486710696 0x2c825e7c3ed0791)) (q (w 0x1c243388bd786be 0x2f265e485e297b3 0x25125edc9110bed 0x2cec5068945816a) (w 0x2f8e0d2837e97bf 0x6cc0d8844f0b71 0x6cc0d78bd497cb 0x2f9e25c85f497ab)))) (q (q (q (w 0x1edc0c18bc90f21 0x8540f6896c9793 0x150c59d81cf0f86 0x6ac56987a50baa) (w 0x2f243ca87b70f5a 0x2fa63c483bf17c2 0x146c3d9856f074d 0x73c56884330a2e)) (q (w 0x13542ea854309fe 0x22044398bdd0f4a 0x12bc38386c10dfe 0x150c5684beb8f12) (w 0x40433c8bdd0f4a 0x1e245f5848d020a 0x220443985d917d2 0x12bc4364ad18dfe))) (q (q (w 0x1e44247848317d7 0x2b443d04bed8306 0x22645f485d917da 0x2b463db85df0dfa) (w 0xb623e1cbe10f85 0x22e423180b51796 0x2b4c3d285df0dfe 0x17042e8844d0f6e)) (q (w 0x27743a64ad195a2 0x60c3c887b715a2 0x19c407e82e693bb 0x6c40d785e30e12) (w 0x1e743db81830f22 0x104c5d4418393ba 0xcbc5d249dd8a72 0x6040904ad18baa))))) (q (q (q (q (w 0x292652487b6974b 0x1ea437e86d917a9 0x60e3db85df0306 0x1f0e2ea80630f85) (w 0x8643e18a490e99 0xa4c0c187b30a8e 0x1eb40d581cf15a2 0x60e3c48bc90f2a)) (q (w 0x1bfa3d9c4510b71 0x6cc55281ad17a6 0xf020c1c1830f4a 0x4aa3e1c5370836) (w 0x19e2524c10300c6 0x4ac17a8069057a 0x2ea62ed81f11492 0x2f2614e8545042d))) (q (q (w 0x1cea5d4cba90f11 0x5e45c147c38f86 0x1e844cc876a9707 0x60c3c681a5032e) (w 0x178c5f286fe9797 0xca406382ca97a7 0x60c3c681ad0362 0x2f4e5e987b68597)) (q (w 0xa4a5eac8c51301 0x2b845ee49319262 0x6b40d888ce95c3 0xdba467c1830f1a) (w 0x176c11e4bdd86a6 0x11cc4f885f4847b 0xbbc17880e10b9e 0x24d24f8c4b90bb6)))) (q (q (q (w 0x1c6c2f749358306 0xc7c3328b7e97c3 0xf0a5bfc1830f1a 0xbba5f2c41903e2) (w 0x1a409a4be986ca 0x41c173879097db 0x1e740d881af01c2 0xe9a593cb2717a6)) (q (w 0x2b843d24bef8066 0x24c23d2c7b70a8e 0x6ac51789e30662 0x286416241ab8f5a) (w 0x1c24338861d1642 0x6c40d587910bc6 0x1edc0c1878d035a 0x6b659387b68357))) (q (q (w 0x6b40cb81ab0f11 0x60c3c689670ed6 0x6ae5bf87950362 0x1e340d58bd50e99) (w 0x26020d5c7b70306 0x1e3455287090c3a 0x2f642f141838306 0xa742d5478d8f6e)) (q (w 0x15e43c484250f4a 0x1ea402b852d079e 0x1e343c88ba90256 0x1a4c2f5845f0abe) (w 0x1c1c44085b90db2 0x178c05a86ff0dfa 0x6bc3008605119e 0x6b43db81b30362)))))) (q (q (q (q (q (w 0x5ac0d5c1ab0e9a 0x1cbc0ca81aa8367 0x1d340d984db086a 0x6ae165876b0f42) (w 0x6ac35f88f31549 0x1e740c1874d091e 0xb2c3b541ab97a6 0x2f2c0998b931782)) (q (w 0x2f4c3ce81070356 0x6cc0c1874c8367 0x1e443348bd68307 0x60e3db8b070306) (w 0xbd20d9cb070f6d 0x271c15e848717ca 0x2e4c034867908b6 0x241c3c885dd0262))) (q (q (w 0x6bc0d681b30cd2 0x6ac5e9879d0362 0x24d20d5c1830f2a 0x6ac3a6835302ee) (w 0x233c0c18795016a 0x197a0c1c7890f6e 0xe2c33941ab8716 0x6be1c584fc835b)) (q (w 0x2dba0d8c38b0d09 0x177446c41b387fe 0x117e2ee8af48597 0x27d213cc17b04f1) (w 0xa0445644fd8bb6 0x103e263840e8cbf 0x14e629c85c70a79 0x103a29ec2b91735)))) (q (q (q (w 0x704164440f8852 0x19a443c8ba08ce7 0xb2436b850e8cf3 0x1afe579811a8d0b) (w 0x94c12889210a59 0x1cbe1d8852a8daf 0x23da3a6c84f1509 0x39c237476b8b66)) (q (w 0xe642b1850a81cf 0x255423045638b66 0x32a3c4c8811172 0x189e0c186070c4e) (w 0x4ba3c6c0d715e1 0x2b0a3c8c101019e 0x1bba3cac4350312 0x2d823cec85f0ac2))) (q (q (w 0x5436647a18992 0x1e963a280110016 0x118c234839d1225 0x13ca3d4c1830aca) (w 0x26c23d6c43f094a 0xc8c2f747b7916a 0x233e0c68acc915b 0x236602280490909)) (q (w 0x11ba47bc4c90be9 0x235a261c0ed0986 0x24860c184c1098e 0x24c62f189710e0d) (w 0x1bfa49ac177023d 0x60c4d946a78d4e 0x26060c189ac92e3 0xa303c1830c0d))))) (q (q (q (q (w 0x60c48940038306 0x184e0c186129227 0x1842306c1830c19 0x60c32a46118306) (w 0x195e0c186568cab 0x182a329c1830ca5 0x60c10e460b8306 0x207e0c1881e843b)) (q (w 0xa5a46bc18311ad 0x60c07842978306 0x26b60c18baa81e3 0x2ec2385c1830e15) (w 0xd4c5b441838306 0x27d618f85ee9367 0x28662c0858510b1 0x28be06680d3105d))) (q (q (w 0x1936308864d03cd 0xd4c542c4bf0bf1 0x2b363088654954b 0x14da570c88b05e9) (w 0x2bc627f81f10a86 0x83a579c06b041d 0x164c2d54af583ba 0x1ca4341836e8b27)) (q (w 0x5fc1a98aa51643 0x194c32581e4964f 0x2da6219859e83cb 0x1b225b7c4b91335) (w 0x211400a800b0022 0x2e6e30983d096ff 0xb5450282b90d8d 0x274e19889d29743)))) (q (q (q (w 0x161c1ae8bdb1245 0x4242434ba983c2 0x8425d5c45b0bba 0x13da5d8c2170052) (w 0x4b25e0c1a5091e 0xbca5e5c10511b2 0x2f4e2e885c9020e 0xb1416380230a3d)) (q (w 0x7cc1df853a8a3f 0x27c3134bd58bb2 0x94e129858897af 0x4d25cdc3971735) (w 0x2f661d3802b0062 0xb925c8c5db1721 0x11ba5f2c2a901e6 0x14fa5f8c4c901da))) (q (q (w 0x1e743d24bf383e2 0x18623cec29b053a 0x1c2437f861d1172 0x2fd614e87ce8c33) (w 0xf6428a8bef0a2d 0x2bc25f7c55b0aae 0xd045424bf78bb6 0x2a162ef86fd1132)) (q (w 0xf025fcc3290f05 0x176c47a40498092 0x15641058b3c91eb 0x14c29a4b3d8ab6) (w 0x275429f4bfb8a6e 0x2ff62ad855903f2 0x28b25ffc2070f9d 0x2b41f24c01816a))))))))) (q (q (q (q (q (q (q (q (w 0x15744ec82d70ba6 0x9dc3ce455d8ab6 0x1e761f183df07b2 0xbd2601c0d50ec9) (w 0x29c09a4c05820e 0x40c1f24c078266 0x5d40904c0981fe 0x17e426289809817)) (q (w 0x31408e4c0d8bee 0x4cc08283e4981f 0x26ec2984c07980e 0x159e2b388d69377) (w 0xbc2608c3170ca9 0x2c3615a82dd161a 0x9dc43184370c35 0xf8c1ef829b0f4a))) (q (q (w 0xa7442f857b07b2 0x58c53f461b8f9e 0x17c3d24c1382ea 0xf640b581a7023e) (w 0x25ea60ac3e307be 0x1d324bdc2f90756 0x218c3e785430f3a 0x14542dd8b3c8f3b)) (q (w 0x305e2ad85570a32 0x145a60cc5e310c5 0x76428a4c1b8b76 0x80c60d41d98a2e) (w 0xf241d585390a6a 0x156460b8395086e 0x186c42b855b0aae 0x1e9460c87070d26)))) (q (q (q (w 0xf641f183df0536 0xa6c40187a4982f 0x306438286f104ee 0x2fd442f8c170e9a) (w 0x1f3c1ef83d907c6 0x200e0d585b88f4b 0x1e925fac0d30255 0xf7c1ec83e30f3a)) (q (w 0xf0230dc61b10ae 0x35c1f2479d8206 0x13c4ef47a5819e 0x305e083813293bf) (w 0x9dc60dc1771475 0x2ab260ec61b101e 0x10cc2ef87050de2 0x1514431884f10be))) (q (q (w 0x21143e782770a86 0x213c4648516955b 0x156c2ab8229044e 0x156c2ac88f49193) (w 0xd340bf88cc91eb 0x2ab443188f50ff6 0x186c407884504ee 0x294437e4aad8f9e)) (q (w 0x300e601878294a3 0x29441b8815b05d1 0x203c13b81dd069a 0x1c2433886830c36) (w 0x3cc5298b2294a3 0x1bf443c87090ce2 0x17644f0883894a7 0x156c2ac8a510a6e))))) (q (q (q (q (w 0xdb2528c6fd1132 0x29442f14b23863e 0xefc529883894a3 0x34406a838f0eca) (w 0x1ec61d587b110d6 0xb4c3d881710f05 0x2cf429f831f0fce 0x2334103855b0ab2)) (q (w 0x1c24341836d061e 0x9dc3e78a511832 0x1ec630d880f069a 0xb54529c31f0fcd) (w 0x1ec410585bb0b96 0x1c24341836d061e 0x1f3c13b8a511832 0x218c30d880f069a))) (q (q (w 0xd4c0bb83708417 0x9dc08387650f63 0x203c2ef87090d06 0x121a528c8630c36) (w 0x29443fd48f991f2 0xc7c4754a518416 0x3141cd86ff167b 0x123c3f387650bbe)) (q (w 0x29445c888f9056a 0x7c4556861b101e 0x15642ed8af1109e 0x1f3c10587fb10c6) (w 0x1f9c3418b2294a3 0xbbc15a87090682 0x1445fe8aad8bbe 0x14fc4318a510782)))) (q (q (q (w 0x82c3fd85db03e2 0x9dc2ad83df0ab2 0x29463e7861b101e 0xad41a08b230fcd) (w 0x203c13b8b9105de 0x1fea591c7cf0c36 0x11b42db8b230e3e 0x1bf4341867110f2)) (q (w 0x203c43185df0e12 0x12041d584af0c36 0xefc41c805314a2 0x2c8e1a68a028e3f) (w 0x23d44318aad09f9 0x11fc10587fb03e2 0x120438f83c108ee 0x186c407827707be))) (q (q (w 0x2fca23bca510f9e 0x12062ad85590bb6 0x1f3c240820b0ff5 0x223442b420b88ee) (w 0x203c1a688990416 0x38453f44778c36 0x1c7e192878289fb 0x294630d831f101d)) (q (w 0x9dc528835306d9 0x203c2f187090d06 0xad41784a518c36 0x213c2ea88c8955b) (w 0x186c4d5880e9193 0x2ff62ef86fd1132 0x307e11a82390a19 0x217c14f817b0e89)))))) (q (q (q (q (q (w 0x9dc1a588cd08ee 0x177c37e861b101e 0x18c3c883e49843 0x30961b382f09847) (w 0x19f245fc8bf06d9 0xbc2613c36d122e 0x6441b84c298b86 0x300e0c58c029857)) (q (w 0x21ba616c31f0df5 0x172c16a4c2f81da 0xa7c3e74c318b76 0x11dc0bd885f0e8a) (w 0x1c2437e868306e2 0x186c407834d04ee 0x30ce2a387ce88ef 0x11de43184770bcd))) (q (q (w 0x186c40782b514a5 0x1a0c1a9836d184a 0x9dc11482270e12 0x1fec2ee861b101e) (w 0x11de43185e108ee 0x11dc41c8bfd10c5 0x294e0298b5688ef 0x155c10382030a2d)) (q (w 0x26a22adc4770ab6 0x30840fe4b57895e 0x89c10584770ff6 0x1ba632b86e883fb) (w 0x14625fec0530785 0x1f3c610c2070406 0x155c1ec8005074e 0xc7c4a34c2588ee)))) (q (q (q (w 0x232461bc7e7186b 0x213c61281ff040e 0x203c1058477044e 0xd9c5c74c258c36) (w 0x30743b281070912 0x1774113861b0452 0x309451b883903fa 0x82c42b83df17fa)) (q (w 0x1bf436c847703ba 0x28743b241fd8bbe 0x23ac1a080c505e6 0x24b43fd831f06da) (w 0x1f9c2dd85c3072a 0x213c464855b1842 0x1bfc0ee82770aae 0x177c38486710d06))) (q (q (w 0x11dc103861b101e 0x203c13b8c2c840f 0xec441c455b8c36 0x13f416e45c3891e) (w 0xb4c3fd8c31016a 0xc3c1a0834d0fce 0x9dc37d83710ab6 0x63410187090d06)) (q (w 0x7f451a85c30eca 0x15ec42f829f0e8a 0x11dc0ee82071452 0x203c2ef86fd0db2) (w 0x1f3c10588570c36 0x81e5ff847683fb 0x30da0fec1fd1089 0x203c1038bef0baa))))) (q (q (q (q (w 0x15fc46b42078c36 0x203c0bf81fc8417 0x2d449e41fd8c36 0x177c37f88b905a6) (w 0x29443f38207109e 0x1bea103c4770406 0x9dc103830f03fa 0x7f63e7861b101e)) (q (w 0x218a103c1911805 0xc7c59341fd83fa 0xb9404f851e88ef 0x27bc0f182a9058e) (w 0x19c418f892d16ea 0x1c8444087290c3a 0x301a04fc34d111a 0x1e443c683e500c2))) (q (q (w 0xcdc3c140618342 0x88c4e183788ab7 0xe02111c1fd0452 0x7f40b581850ab6) (w 0x21a42d9872e8ab7 0x2f9c39186b30db6 0x5e43db457f8972 0x31447545c3897e)) (q (w 0x1ede4a1893e8c37 0x1cba487c90f1361 0x243c39185b30db6 0x1cbe1d8857b1362) (w 0x4cc4fb8b9307c9 0x24b61cd8464921f 0x1094422855b1585 0x2a241e6455b90c6)))) (q (q (q (w 0x28d624288389387 0x1e0c0cd8a8506fd 0x22042ad87e7176e 0x218c2ef84490dfe) (w 0x15642d683df108a 0x156e1ec81fd0aae 0x203a51bca8510c5 0x213a2adc85f0ab6)) (q (w 0x1a4c1e7839b1866 0x10942d485df0e0e 0x11143a2805f10c6 0x7f42ab85590b5a) (w 0x156e3b2855b10be 0x208c2a78aab09a9 0x218c56988c894a3 0x2a2658083769193))) (q (q (w 0x2edc3c18aab8336 0x28dc0fe88c90fce 0x218c2ef86ff1102 0x15642d584490f9e) (w 0x7f42ab83df07b2 0x217c40785ff108a 0x47405285b88893 0xe7c30680b7055a)) (q (w 0x25e43c940a5879e 0x1d1405b82ad0336 0x29402e805f0c1a 0x7f441183b514a2) (w 0x1b0434987090c6a 0x215c27d8ac70e0e 0x22045db878310e6 0xe7e43185df0dfe))))))) (q (q (q (q (q (q (w 0x16c5d6864b14a1 0x1bf436c839f079a 0x2b1c38386c10d26 0x1bfc439885709f6) (w 0xe7e4318a370bbe 0xe7c21a8aab0e89 0x2edc3c181fd146e 0x218c2ef86ff1102)) (q (w 0x177c37e889910fe 0x2b5c285439f90c6 0x2b4c3f348c98a1e 0x15142a3884f073e) (w 0xe7e43185ff108a 0x1f3a51bc2ab0589 0x217c4078449073e 0x12f42c285f4873f))) (q (q (w 0x1d941cf855a8893 0xdac2698604873f 0xec451a455b873e 0x1fea302c3cd0756) (w 0x181442b88f501d6 0x17c0c6811f01c2 0x137c27384450e8a 0x155c2ac85ab084a)) (q (w 0x29d405244df83fa 0x1974143805f023e 0xdcc5348653043a 0x1a0c411854f1502) (w 0x226436c87090c6a 0x13ec38386930dfa 0x220418f85ed0ad6 0x29643185e30dfe)))) (q (q (q (w 0x1a0c302c31f1365 0x218c47ac5e30e12 0x29465698862946b 0xe6c54d4aab8fce) (w 0x213c51a8aaa95af 0x1c2431a84df0a8e 0x21142f187070d26 0x1b7226fc86310be)) (q (w 0x137c3e74a358c16 0x137e1cf87650ab6 0x63442284450e89 0x294555455b8322) (w 0x151442b855b084a 0x16b43e78547109e 0x155c2ac81fd0b52 0x1d941cf84df10be))) (q (q (w 0x16c001865c814b 0xcb2001c28700ba 0x182c58f8675018a 0xe7e411854f11ae) (w 0x235c1cf80bf163d 0x17b21cfc8230a9e 0x21e461744df862e 0x218c2abc5e30dfa)) (q (w 0x6c306455b8eca 0xbbc02883c08ceb 0x1d161ef81f10902 0xbbc1bb80e11829) (w 0x27bc1878353101e 0x215c0f88af1109e 0x18d444088991362 0x177c38486ff0dfa))))) (q (q (q (q (w 0x1f3c3b281fd0ab2 0x17741a08863014a 0x156e2ad8839108a 0x218a411cb910785) (w 0x218a2adc55b1406 0x7f44bc8aab928e 0x2d843fd49798682 0x2ce22adc8630ab6)) (q (w 0xdb259cc4fb0736 0x2e3e1918b758502 0x2fbe2cf82330b35 0x23525c3c191170d) (w 0x2942ad876502f2 0x5dc3b2455b90c6 0x2eac5a883e497ff 0x8743244b518bba))) (q (q (w 0x20e4264855a9807 0x30562b285ea980f 0x2d4260ec6ff1102 0x12045c885c108fa) (w 0xcdc42b855d10d6 0x5b458e87830af6 0xad42ee82cb02ba 0x12bc052876510c6)) (q (w 0x2822240c7cf0ab6 0x7f411482271292 0x2d460ae855a9413 0x1bfc440816b1411) (w 0x2ffc40784810bc2 0x215a240c863180e 0xd4c178888d03e2 0x89c15a85dd06ce)))) (q (q (q (w 0xdac05287cf0452 0x23342cc85ea97ff 0xd2c2fb80a510c6 0x213a5ffcbff0ff6) (w 0x25242ae85d5133e 0x29415a85dd0596 0x292c3c1455d8f9e 0x21143b28a09033e)) (q (w 0x2ffc407855d0ff6 0x1bf431a88811132 0x218c2f087090dfe 0x1f9a240c481180e) (w 0x1bfc440848113ea 0xe7a2aec8630bc2 0xe844f78327062e 0x160442b8af1109e))) (q (q (w 0x2d442fb888d0b06 0x156c3e787650ab2 0x220445c84810fce 0x178437e88990dfe) (w 0x17742ae8863014a 0x300c0f3439f980e 0xb9401e85831413 0x25e449185f7111a)) (q (w 0x153c43a8327062e 0x1c2430e86710eca 0x2942f086fd1132 0x153e3fd82a910c6) (w 0x5ac2ae880f073e 0x1e4a1cfc4810fce 0xddc179830f054e 0x21c23c9c86303fa)))))) (q (q (q (q (q (w 0x2bc4107884f037a 0xd04446885703e2 0x7f42ac85dd0f26 0x1bf444c8c070f9e) (w 0x48402b811b01c2 0x17843848635018a 0x1574407819f073e 0x1d9405289750f06)) (q (w 0x211424087e710c6 0x1574407819f0a9e 0x1f9c42289750f06 0x12fc2ad40a58902) (w 0xd1c32a40a5814a 0x15ec298434786a2 0x7741cfc8570762 0x120616e82ef0bb6))) (q (q (w 0x178437e8b8b101d 0x113c3c4454f90c6 0x156e4f087fa8ab3 0x1f3c09989f71845) (w 0x2942a78839091e 0xf945f687ce8abb 0x157408281010f4a 0x2942a78839091e)) (q (w 0x66438f8bdc8a9f 0x294407854f02d6 0x218c2f087090d06 0x12042ff885e8a9f) (w 0x2940d281fd06fe 0x15761a08a208903 0x217c4f78bc7109d 0x12042ff830f1812)))) (q (q (q (w 0x7f42ae837f06ee 0x120615a80a5034a 0x123c0838791121d 0x2940d284811072) (w 0x22642a7855b0903 0x1bfc44086fd0db2 0xf922adc8630bc2 0x29409989f711b2)) (q (w 0xcdc22584aa8e3f 0xda41bf83770bfe 0x20e4247806117d6 0x69424087fb0ab6) (w 0x220436c88990a9e 0x89c2f086ff0dfa 0xf8c1ef83d90452 0x18643180a503fa))) (q (q (w 0x1bfc113c88113e9 0x1f9c61a880e8453 0xf66431884500c2 0x7743e78745073d) (w 0x11ac36c8a1d05de 0x157411185ff10be 0x218c2f086fd1132 0x2fe2111c0a500c2)) (q (w 0x2e4c1f28917019a 0x41c09989f7025e 0x6941118839091e 0x1f9c2f086ff014a) (w 0x1f9a111c86300c2 0x88c3fd80610eee 0xf7e0708b72873f 0x1e0c09780cd0e3d))))) (q (q (q (q (w 0x2fac1ef85ef0652 0xaa41cf8839091e 0x220444c82230ff6 0x1c2437f86fd0ce2) (w 0x1f9c1ec81a50bc2 0x218c42280a500c2 0x29622285ac80c3 0x2a92111c16b09ad)) (q (w 0xe7e2f386fd1132 0x14b21ecc06917e9 0xe9a1efc25504ba 0x88c03043e38056) (w 0x18410384d68447 0x2cec528884e840f 0xc3c38386c1040e 0x30643f387cf1556))) (q (q (w 0x81c18f8aaa840f 0xd045014207901e 0x1b04111837707cb 0xc3c0fe8c190e0e) (w 0x7f643182071556 0x22da103c39b1461 0x12fc03042238736 0x324306406183fa)) (q (w 0x1034202859e83fb 0x364068869a8903 0x153e19285ee8957 0x17b22adc40b0be9) (w 0xd0458e471f8ad6 0x1d96227892c8e8b 0xdf23c1c59b10b9 0xd342fb479384ee)))) (q (q (q (w 0x1c7e191871e8f4b 0x14ea170c2e10ded 0x6dc11547cf83f2 0xbcc17a836306ca) (w 0x5cc26b47e780c2 0x203e17d85f88ff7 0x194a41cc317146d 0x11c21a2c345069e)) (q (w 0x6dc178447181f6 0xecc23848458372 0x13fc2a085148767 0x8ae030822a88e3) (w 0x1bca427c06111f9 0x18435446f380c2 0xcee030833a8d53 0xcc242bc06112d9))) (q (q (w 0x1844f1433180c2 0x218e0308a1a90bf 0x27ea11dc0610475 0x184005487180c2) (w 0x22de03089148017 0x42147c061051d 0x18400a401180c2 0xa660308298802b)) (q (w 0x2c5246cc06113c9 0x18414948fd80c2 0x18603089d28527 0xb4a487c2af0ded) (w 0x6943bd491590ae 0x17fc431496d832e 0x25e600586ca90c7 0x2f5a43bc5d510ed)))))))) (q (q (q (q (q (q (q (w 0x19524e9ca6b01f6 0x182c53249e38692 0xcdc0cf88d093cb 0x25e6008897893eb) (w 0x15c428c49fb802a 0x1be250dc5470396 0x175459d8a11061e 0x5434b46f9839e)) (q (w 0xd8c1494a118016 0x1fd21bdc38106f6 0x140c4a946f98df2 0x28b405a87bd0df2) (w 0x22e423083951102 0x1be622785df0dfe 0xb1428f822f06d9 0xc4418d86548a3f))) (q (q (w 0x2876192876e92a7 0x28de3ae80c50fbd 0x292e0dc81b505b1 0x1d4a287c4fb0a1d) (w 0x25064a0874b018e 0x29465d385cf0a75 0x1442532c16d14fd 0x40c46f45118ac2)) (q (w 0x33406986c891bf 0x17540e78958954b 0x122c0e387e69557 0x5ac2484b1585a6) (w 0x1c1c05a86c109ae 0x134c23585df145a 0x4b25a8c9fd01c2 0x3643634b7380d6)))) (q (q (q (w 0x2e425c5c74b01a2 0x445084b93857a 0x2f761b1822a9423 0x23325f5c2b51721) (w 0x1cea5fcc34904f6 0xb1a5ffcb910b9e 0x2b8a601c2a9063e 0x3841d887cb1456)) (q (w 0x17e44fe846d0682 0x21e422788990992 0x2b8e3dd85e50dfa 0x122a603c1f1174d) (w 0xbbc16e81e910ae 0x2d4076874f0eaa 0x27f40708a030682 0x177c37e887915fa))) (q (q (w 0x28b65168ae30992 0x132451685570ead 0x155c58b87528aaf 0x27d62ff89f48aaf) (w 0xc3c070848b05b9 0x1e8450583410df2 0x2f7237cca03128e 0x300437c47a186ca)) (q (w 0x18c10746f98992 0x2d444764a0b83d6 0x8141068538945b 0x17d41a0857906ee) (w 0xeac40d8b011406 0x21e444c812b08da 0x177c4fe86fd01c2 0x132451687d7089e))))) (q (q (q (q (w 0x300437c8ae30aae 0x8361ce8b9a840b 0x184a102cb970409 0x17da2abc0b90186) (w 0x249457846f98b06 0x2362516c5db175e 0x160c2ce48d98bfe 0x2ec0648acc8b3b)) (q (w 0x251c2318bb9101e 0x11b42fa803f04ba 0x22e444088791132 0x29ac4fe86ff0dfa) (w 0x8142278a030bbe 0x1a2c236403f8992 0x15145ff42058762 0x8d611a81c48d17))) (q (q (w 0x177c37f888114dd 0xcc201fc03f13fb 0x65c1bd885f0512 0x17bc3db88528513) (w 0x1e1c3f58325173a 0x217e49285368f6f 0x24963c380bf0ed1 0x216a571c9d50a75)) (q (w 0xe8c01188730a1e 0x3b44e9872117d6 0x113c51c89ab01c2 0x2d40a18b9d10a6) (w 0x38451c49d3807e 0xfc22787b695e3 0xfc3f580b513a6 0x8ac5cf810e8f6f)))) (q (q (q (w 0xd0417881e903de 0x21bc35a87270bf2 0x71c3f380e10e26 0xb4c245886b0b7a) (w 0xad4235833711c6 0x1c4e4a1899e821f 0x218c43289d3927e 0x2bf65ce8853034a)) (q (w 0x245258bc0e11669 0xad43f38a27038e 0x5ac55d848a966b 0x212458b8491166a) (w 0x43c3c3892515fa 0x2d4227846b1026 0x2792087c7b90992 0x2bf612e8abb8472))) (q (q (w 0x215a087c10f0fd5 0x1edc0874b17959e 0xe6c102410f807e 0x66409584c900ae) (w 0x216c5ce8853089e 0x2dba102c03f17d6 0x2124248816b06a6 0x113c2358af1040a)) (q (w 0x3b451c4205807e 0x113c10287690f6f 0x113c3db4205807e 0x81406a87690f6f) (w 0x1c043c34205807e 0x26e2102c205007e 0x40c06d49b981ae 0xbc206dc0a7000a)))))) (q (q (q (q (q (w 0x22e4496455d8aba 0x384264886f0d62 0xcdc5558853089e 0xad458a4a39807e) (w 0x30c40e387a0962b 0x20bc0f782f505de 0x21ac51c8b1501a2 0xfc3dc8813066e)) (q (w 0x13244474a39856a 0x8140878a38911f 0xc340578b149473 0x7a40f7822b105e) (w 0x71c0e687a105e2 0x238c169848b0b7a 0x118c35587191292 0x20ba057c7b9056a))) (q (q (w 0x11ac05380db1372 0x113c01f8813015e 0x215c3d088e88917 0x226451045bd866a) (w 0xb7423183410d4a 0x20ba4dcc44f0b76 0x8ac0f7830d0152 0x1e842e288e905de)) (q (w 0x27644ac81c70fce 0x2bc24585bd1372 0xfc22787b91026 0xad458b40a9856a) (w 0x81451c80a8815f 0x12410b40a9821e 0xfc05487ea821f 0x8164d089aa8153)))) (q (q (q (w 0x2e0a186c03f0fd5 0x122e23188b90d7a 0x1c322dec58d0a6d 0x22843ff45c58946) (w 0x2a44dcc03f1343 0x28e6031882e8153 0x1d2258ac0fd1785 0x66c1bb4b1780be)) (q (w 0x2d4644c888c966b 0x2dbe06a833b05a5 0x16722bfc57b0afd 0x251416c459d94d2) (w 0x159a5c1c5c70b96 0x129400a45678aca 0x9642fb4b9b8946 0x2ebe13d8370973f))) (q (q (w 0x1712318c631023d 0x2e6c4bc45c5894a 0x16c08e49798946 0x2ee62bc85389737) (w 0x2a444fc31f113d 0x2f762cc8ada9787 0x147e341861d0a3d 0x23aa5ffc4c90e5d)) (q (w 0x26d45144c01804a 0x27564ea838e936b 0x214a514c2630401 0x16045fb88d715ae) (w 0x297c42d83610af2 0xc2c4d88a210bea 0x22e444085590e4e 0x132443786b10d6a))))) (q (q (q (q (w 0x214a2acca6b01c2 0xfc432844f13a6 0x7c45f48a2c9443 0x2884264872f10b6) (w 0x204c2ff88650ab2 0x26e401f80a91092 0x132445545599786 0x1192455c0ed018a)) (q (w 0xc3c52045078a0e 0x1c9c4dcc5ef0bf2 0x5ac35886b51102 0x1804575886f053a) (w 0x204c269844f0972 0xa6c2a182189443 0x2f0c0708a209483 0x26e2510c03f0ab2))) (q (q (w 0x1a9435588990e32 0x11ac24880b508c6 0x2bbc3c34491889e 0xa74248816b032e) (w 0x1da426986010972 0x2f0c40985590152 0x122a248ca21007e 0x1564248844f018a)) (q (w 0x28d42b6448b8152 0x2f9c2cb896a8923 0x226435e84d5089e 0x113c23186a51172) (w 0x2f0c40945598972 0x18341a24601807e 0x12620d80488e33 0x26bc3ff82890f0d)))) (q (q (q (w 0xfc3b487b91142 0x22ac054848b0c02 0x6dc10840a98152 0x78c566448b836a) (w 0x22ae1d58bb88c03 0x23824b5c34313c5 0x4ec0b449af86a6 0x26e605382f482d3)) (q (w 0x1afa106c3850419 0xe1607684c902da 0x1afe4788293042d 0x23c60a5807312e1) (w 0x14ea11ec2690479 0xa74245426990be 0x258411a88748917 0x8f42c7810e846b))) (q (q (w 0x1cec5168bf703e2 0x8f60e78bde821f 0x22aa42fc5db15c1 0x150458448ab83ba) (w 0x24c13382a292c3 0x15f410540938136 0xd3445f82c68417 0xad45e342678552)) (q (w 0x22fe1c489128547 0x130a1bac37511f9 0x29ac31344c388aa 0x23e62ee88f88c4f) (w 0x236247eca6b17ad 0x16ec5c148d9833e 0x159e2a885669227 0x82a11ec5d50479))))))) (q (q (q (q (q (q (w 0x78436b420b8aa6 0x25c619489168daf 0x1ea21c2c0bf0709 0x83423247a98aa2) (w 0x63402f812093c7 0x28d60bb87689443 0x1dba570c27715e9 0xe9a575c751017e)) (q (w 0xd343de4aef87e2 0x28b61388a2c95eb 0x16ba17bc2f70235 0x6dc17a4b098b1a) (w 0xa3c04b4b838372 0x2ee60fa822a851f 0x1f0e0f885db0f85 0x15e429c888b12f5))) (q (q (w 0x12e42fc85f50682 0x25ee44c88790bb6 0x1cee1c9838f0e75 0x1952516ca2d17ed) (w 0xb1a189c3130642 0x15143f443218556 0x22ae45585f49787 0xc6c166822f06e5)) (q (w 0xe1c1c4846c845f 0x207c2058a8a88db 0x1f5a205c4730bea 0x9742fc4a8b972e) (w 0x21e444c840b0bea 0x2f1e0c68b588817 0x24aa1a2c2810689 0x11ba256c5df095a)))) (q (q (q (w 0x207a495c4c108aa 0x1cca07dc60d01f6 0x3fc5c94bd78506 0x14fc21180549727) (w 0x26dc15243bd877a 0x28e60348a38854b 0x273a54bc657152d 0x198c59549cf8abe)) (q (w 0x24a444a46638236 0xda244ac35f01fa 0x2252494c21f0442 0xabc56648958992) (w 0x25604a873297bf 0x136a5f3c3570ca9 0xd044934be9885e 0x7e45d34c0989ae))) (q (q (w 0x2abe557878e9833 0xdcc1b7828112d5 0x207c07b80fa9843 0x17d412e858881ef) (w 0x308e14d820e81f7 0x1b32612c3610bf5 0x3c0da81b715e6 0x1e0a579c0130012)) (q (w 0x14523c1c5510aa6 0x39a617c3f507e2 0x296441440e788ae 0x29662ed8aac88af) (w 0x182c32d4aad83e2 0x64c3964287850e 0xc7459341938316 0x2c9e1ab85f88cb7))))) (q (q (q (q (w 0x2dbc14589a3041d 0x6540048077039a 0x1274253428b80d6 0x268e0ce84f2893b) (w 0x1e0e42e84330f05 0x1aae36a86ab08d1 0x1b563f28adb1019 0x23e41a084af0bf5)) (q (w 0x116c57448f985de 0x30c62c589e695d3 0x46a5a6c5ff1699 0x314619c15d02c6) (w 0x27f64fe8860986f 0x17d2101c20306f1 0x15844434c399152 0x27864f087dc9877))) (q (q (w 0x17da61ec55f15b5 0x187444c871b17ba 0xaa416382670cc2 0xfb61f6856c84cf) (w 0x19861ae81e11369 0x14dc29a805303f5 0x9ae13589f8936b 0x27e60bb81750e71)) (q (w 0x30a25eec8cb14f1 0x1cbc42d4c298b76 0x30fe1cd8a7c8e5f 0x2ee2620c05f14f1) (w 0x2ee627f853f036e 0x1e7a621c3610df1 0x2c944914c458e06 0x122424f84d0988f)))) (q (q (q (w 0x7c234449f890a 0x1b1431a80c30242 0x46a00fc6bd1172 0x194a624c11f0036) (w 0xd9a625cb1b14e6 0xbd413282bb0526 0xec2974c4d85de 0x313e53a811f0072)) (q (w 0x116c15e81090165 0x178c5928a6c98a3 0xe45664b25919a 0xba4624811f055e) (w 0x39431a8b2505ca 0xe62f187090ce2 0x120a629c8a914d1 0x120a2e8c5cb0ba2))) (q (q (w 0x201262ac38f0722 0x2e545034c57807e 0x1bcc138885e972b 0x8fa138c21f03ea) (w 0x30f428c423f8056 0x30f618f82cd037a 0xf4e1e983f10b25 0x3c3d780a90d2d)) (q (w 0x1e7c1f8c0130012 0x31662a186968b27 0x2b2e56583af0791 0x5a525ca4b0f1d) (w 0x1e3c34e80d5104e 0x4c00780090d72 0x1754569869a98b7 0x240098c5b1496)))))) (q (q (q (q (q (w 0x1d3c3dc878f001e 0xfc435b874f0e06 0x292e00780130012 0xb9a62dc40911ad) (w 0x18340e281e314ea 0x1ebc3cd86530c86 0x1e2c0708b7298bb 0x1c2405a867105ca)) (q (w 0x1b3424785df0f32 0x5ac0bf817b0f46 0x1a7435b834b06de 0xfc462286b90552) (w 0x3c004874f0f72 0x1ee445d8a4b0026 0x7f605d81fc96e7 0x1a74525831f16e5))) (q (q (w 0x292e00780090026 0x2dce0f183b50a61 0x15c0358a0f0d99 0x283e00780090026) (w 0x311626a815d1585 0x70462e88bf121d 0x2f441e783eb037e 0x15c27d839b187e)) (q (w 0xa742a3820f0d36 0x3d407c81e10916 0xd7c17289230f16 0x292c3d781b7036a) (w 0x21cc38486710552 0x1a4c37e86d90dfe 0x2441785e50e0e 0x2d7a245c00f0026)))) (q (q (q (w 0xe741cb8527117e 0x10dc02b8a0f1386 0x6dc0da8af3041e 0x1c1c34986ff0f5e) (w 0x3e4491848b0f6a 0x19c43c582a905ca 0x2441785e50e12 0x149e3a7800f0026)) (q (w 0x14a41e48a610f51 0x10dc2cf86ef0a4a 0x149c13b829b0d9a 0xb94491878b01f2) (w 0x19c41548a4b0f36 0x1a4c37f88b90e12 0x179438286f10e0e 0x3c0098009105e))) (q (q (w 0x122e1af848b0f6a 0x2232293c4130785 0x1c0c2c946ef86be 0x3c00486b90e9e) (w 0x2aba245c48b0026 0x1e9c2ea85939602 0x1ee4245878f15a6 0x16142658c388917)) (q (w 0x3c0048013105e 0x6d44d3448b8916 0x3ac01c41bb8376 0xdac2568a4a8f37) (w 0x3c0098009105e 0x1e9e2ee8844895b 0x4c5d3857f0d85 0x6dc00780090372))))) (q (q (q (q (w 0x1ee454287a70f3e 0x3c00480130d72 0x1e9e2ef882e8aff 0xa123d4c4331179) (w 0x1ee2422c21d0cba 0x5e456147a98f52 0x270e1ab85f6934f 0x9dc02b820f0f15)) (q (w 0x1a3437685a1079e 0x6dc0da89890ac2 0x4c34d839b0866 0x1b2a2d0c00f0012) (w 0x1d3c3b688771126 0x5e4622817302b6 0x3c00481b90026 0x1c1c33886c11586))) (q (q (w 0x4c41785df0e12 0x1e5c219800f0012 0x16843d4857f095a 0x1c543688c3e895b) (w 0x20bc16085928aff 0x164e0048013001e 0x4c00482d1105d 0x164c2ea869b001e)) (q (w 0x164e00780130012 0x16860db81b51845 0x1a361a6893b16e1 0x121c106844d08c1) (w 0x2ca407080f901ea 0x2d841af84c50996 0x176445c848f0f5e 0x1adc5b185e10dfe)))) (q (q (q (w 0x1ae40098009001e 0x1d3c24587ab0e06 0x164c36584ad0f46 0x2441783f10d6e) (w 0x1c22256c00f0026 0x12b4376c5e11696 0x2441785930d96 0x3102381c00f0026)) (q (w 0x164c36580c502ea 0x4c004882f095a 0x16843c5476d801e 0x240c070811d00ae) (w 0x1c2431a876d0d9a 0x1c0c1f886b70bc2 0x12b42c986cb018a 0x3c0098009105e))) (q (q (w 0x223461989b0895b 0x1b2c47a869c8b43 0x20bc2568a4b0b26 0x12b600780130012) (w 0x164e24781770d8d 0x120c2ec8b650d85 0xe441c7882f0b26 0x22a44174593895a)) (q (w 0x164c366c4af0bf2 0x164c0bf8b7e8b27 0x12b41ea83db07c2 0xc8c4b5459386a6) (w 0x16c5ef47039842 0x47c62480e505ca 0x1e6a336c62f0cda 0x1c2434183710502)))))))))) (q (q (q (q (q (w 0xe0c34a834d0f4e 0x2fca140c82f0b26 0x23842fd86c30af2 0x22a4256838f0726) (w 0x30541e8476d8d2e 0x2e4061805b0c26 0x1bfc53f8a7b1102 0x38426284cb0bbe)) (q (w 0xe0c34a84af091a 0x164c2568391071e 0xa0435c85dd105e 0x1e2c1a9876c8f17) (w 0xa0435c85dd105e 0x2dfc46a882e8503 0xa045d98593091e 0x12b41f083db07aa))) (q (q (w 0x1ae4591882e8b27 0xe3c2c984830bba 0x164e36684ad0722 0x315424784bf16fd) (w 0x1db61ea83db07c2 0x17643618b650e19 0x2ecc36685930eda 0xf841ed83d50502)) (q (w 0x235a140c353095a 0x123c268459395f6 0x134625683e107b6 0x41c366c35f0d71) (w 0x1e5e2ee86cc8f17 0x12b41c8838f0912 0x1232268c4d10f16 0xe3c3c584d10f2e)))) (q (q (q (w 0x1842268c4ad0722 0x16423c5c0b90186 0x1e6e29d853504de 0x1b343d1c1f10d2d) (w 0x22640ae85f48f4f 0x38402b86fd14f6 0x20bc474820f0bc6 0x134436383410d2e)) (q (w 0xb040ed8ba30af2 0x164410f879b18b2 0x1e5c1c787a70a7e 0x165425683db0726) (w 0x2ab436647a78d9a 0x15341a087a70d96 0xe4c2ca879b18b2 0x1e5c25683db071e))) (q (q (w 0x14745bd83768f37 0x1d3456881cf0526 0x12bc62a84eb1672 0x177c37e88990bea) (w 0xd041c683930b2a 0x1e6c361857b0f2e 0xa0452d8697105e 0x12b41ea83e107b6)) (q (w 0x175459c869a89d7 0x1b0c41784eb0e9b 0x1d3441744eb8f36 0x25623a6c79b0d86) (w 0xad405782f10406 0x1a5c275874d0d9a 0xf841ed828114b6 0x1e5c1a084ad07aa))))) (q (q (w 0x1b1c21985c28407 0x2dfc3cd86c309a2 0xf841ea83db0406 0x30dc2fa4203895a) (w 0x1c2437e86351132 0x1344363882f0bc2 0x1b2c3cd86c30af6 0xaa43ac42038406)) (q (w 0x1e8c08642818bf2 0x176429f876d091a 0x17dc44685790d86 0x177c25786fd1132) (w 0xe441c783931406 0x4364178203095a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2271793298505211346584496205070345),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,194065949990917),(28,20106723535092572172617941517043179542),(31,991319),(36,131406002446473),(37,13825794191),(48,77379554359460933263442077),(61,72845344589573134576918664),(72,53199119357155448965939336),(73,4868293345967529398097962876371080),(74,62870636630557474967060496),(79,4169428067708224069685),(82,77380144857966263972266129),(84,11342266455),(87,74356059200793093166407842),(109,824244503850426503),(114,1396149973036507155),(115,1540282755445891091),(120,56826646987983072070380302455355416580),(123,14648255077280830210052),(125,115465919294318281243607103),(134,968354193227153521),(135,594281345077947391071370010793),(159,66196437058138960729112723),(180,47525620721578902731620965680362438670),(193,1842008535035191302),(201,702640713217089569),(213,218259904036963),(214,224307217989731),(215,213861857525859),(216,216060880781411),(217,16108069005),(221,1099005867796832419),(225,1315079681447600132),(226,1315106069726666756),(236,604186074354943536044875022504),(237,1026919682631049348),(242,32038674285319895036256262),(243,1324114368627269638),(253,819750800968704134),(254,1787965339506745350),(255,1035923583082487942),(256,1035927981531652230),(258,47834259308609),(259,229260792340581),(261,279808000370424893023302664236),(262,3911115110478472429574),(270,1769972931565568044),(273,195719848419364),(274,864795044049420444),(275,27984928821),(276,25300574261),(277,102266259734690),(279,96725429056282854917668884),(282,93098061459255695694307332),(285,105015844151461),(286,1044961020249284777),(287,72544293978515965767655557),(288,1098977826827509908),(290,27716755511),(297,13503521126143398363185),(301,1396146124410445839),(304,128452426897000134244352014),(307,34154552760099022364385300),(308,74357793388417197140197542),(309,1153027619224346784),(312,1044962119425319062),(316,175926222905361),(320,423372453524709398),(323,33853833920188962826453008),(324,77378373722800370482389145),(325,6678482549341814923397),(327,515041393876433066745964642444),(329,869296994543542434),(331,14647012062339038109700),(332,1085473625552068770),(337,1031424932129742981),(338,1080969476504428688),(344,1396149973036482579),(345,14646976032994075500562),(357,968374537145360519),(359,25300967525),(360,8121098341),(361,103366241058964),(366,1107989974220185750),(368,15237452002731239989271),(374,869295345141883030),(375,104465886920854),(379,1589788262325731348),(383,15384863813639971684378),(388,9076897086833086128283),(389,208914793013293),(390,12080308276),(393,14905446628856040898589),(400,1387141674538803220),(408,869298643609600157),(413,851279847053607069),(414,1031423832416747653),(418,14610330271414336610353),(419,1819512527936544812),(442,9002880407713986551985),(445,77378373745326065670439072),(449,80273342496835),(450,5838708761),(454,887298196832829572),(455,896305396087570564),(456,950348591616016516),(457,124804368744580),(463,8120967233),(464,27985223757),(467,13691822212),(468,15302434948),(473,188022327492615),(475,12027736550504854511622),(478,609136323133350497794323972231),(480,117661570228358),(481,126457663250566),(488,15053020595190753755202),(489,596758434119235746451376439470),(490,923326993851793540),(492,6235720159176139391109),(493,932334193106534532),(495,1612345298024652847),(496,986377388634980484),(497,13691822217),(498,12818784350),(500,229254953050189),(502,13429734148748914237484),(503,9887945740058838016004),(504,1335383),(517,1022572326136232493918474911748),(519,227056735150159),(520,10810269458237556883522),(545,1062977070777794597),(548,210013633912911),(555,196828688343107),(556,9076798003793396162710),(558,8080475631340185878675),(559,7969961822626344386713),(563,13135613063734913171476),(566,188022797295683),(568,9003096605238333579460),(571,6510092341),(576,1657386791655301168),(578,999917878962077846),(581,10939588632),(584,277331515939669825596911108140),(587,1878052727767580698),(590,123160135041179),(591,74357203020540446961614998),(596,15034196124),(597,8412530535465772695652),(598,1335409),(600,436899197472735254),(609,188022595969049),(622,74357239909522245437104278),(623,208914457518133),(638,680110066334113812),(640,15436906723),(643,12544240888116188323860),(647,1603338098971279396),(648,1603343596529418276),(652,1062977070777794724),(655,71946493676246669305866396131615981574),(659,126457864577158),(668,1071984270166769830),(670,1031423831812808851),(679,25501900829),(682,188023401275417),(683,1842008533156143110),(684,62128917241876),(685,210013029785671),(686,14094420458439691255895),(689,1603343596529541197),(691,34156176199688194714189870),(694,13429734148748914294828),(698,131957301805228),(699,130307430383788),(703,209464213692517),(708,13503521126143398363182),(712,131957436039342),(713,487303126926414804873430394193598350737452),(718,1720577375379226671),(720,14094573542339080560660),(732,229254751731762),(734,74357830281905344559308966),(738,1013431426018943096),(744,999917878962077875),(756,16846110906),(760,229251731570733),(768,17614360195764928077432756408097587204),(770,175926222954521),(771,1751936540138848260),(772,170427993604121),(773,1751958533056086060),(774,1787965337157812228),(775,4026966036),(776,1823994134176776196),(777,1842008532686258180),(778,7969961814378463568020),(779,3416172),(780,207261498900500),(781,1878038432035807257),(782,3547445),(783,56630687752212),(785,3514641),(786,3547409),(787,15717068780756244143063044),(788,3252501),(791,3449113),(792,2951785314162053398536),(793,3514649),(794,3547417),(796,3547421),(797,3514655),(798,3547423),(800,3219749),(801,3252517),(803,3350821),(805,3252519),(806,30830043577577798159613956),(807,144294678971646624732480153884450944811036),(808,14499618272979467206722),(809,1783483730447679532),(810,1819512527466643500),(811,1842030525603495980),(812,14942340130748496445506),(813,53330676457501),(815,62126769414176),(816,495452590638030895),(817,18135916674775919785852948),(818,2531388),(819,62871263824369476659413128),(820,3383607),(822,69952773377026010453851045877095014422),(824,3547447),(825,11363649242107861958661),(826,14647012043646870560774),(828,15237433991081509568534),(833,3547457),(834,30528992813381748808515604),(836,3252551),(837,8892371083905859920022),(838,115466436739907112971763767),(839,3449161),(840,1715930838434857028),(841,3514697),(842,80273342496875),(843,92368775725188),(844,14610298737421724516418),(845,1026900988382969956),(846,864771401797632064),(847,1080944183911415920),(851,207265190420548),(852,77380144857964065150337196),(853,23958421524),(855,1040437078246555702),(857,3449175),(858,3514711),(859,963850593599782998),(860,819735405523927094),(863,8560158547195238596744),(864,3514721),(867,684627416702812184),(868,1008886589873487968),(869,810728206269186100),(871,6510215223),(872,3449189),(873,544991086826258468),(874,1711473423597535339),(875,13209264929289064030255),(876,3383655),(877,3449191),(881,14462751817976295047214),(884,1652879341253935148),(886,66524144902169),(887,210014305050679),(888,3481969),(889,1040435979809554582),(891,227055728476210),(892,210014304714799),(893,544971293066657824),(896,5839003677),(897,1000352269977598010409685016608),(901,51177427936563469212387987540404125700),(902,119860593524856),(904,53330676473909),(905,22885048421),(908,262463238002884740209226858500),(910,227055459901495),(911,208913987805229),(919,1035893892576952407),(920,8560329705973257527462),(925,574474000446768720772995268740),(930,12818784366),(946,186923755429908),(949,8120983572),(955,5838921781),(961,202326246514785),(964,27985068109),(965,1823994134646661126),(966,7969808679346279424133),(968,7969961813278951940243),(969,9445602264933595349041),(970,66526963277841),(972,544968543952085012),(974,7896134314484615553175),(976,869299743725289634),(978,210014103412791),(982,77380144799411770892746909),(984,175926222913561),(985,229254751805490),(987,5839003673),(993,70126220951341721758015622),(999,74357498236005667501957255),(1005,544971293200973856),(1011,9076667379610442629270),(1015,66524816048160),(1021,193520556818461),(1025,15386372542607636709426),(1031,210013029638203),(1035,66524815990813),(1037,1035926876180766772),(1039,119998505593084561080893444),(1040,1080990366486618164),(1041,62267022338551338585211014),(1042,4464621008333893271569),(1043,66524816007197),(1045,98966516015165),(1047,80273342496888),(1052,169328750534692),(1058,32038895664264827462058000),(1063,77379554463061318557016224),(1067,869298644079460514),(1071,8781695141205171814550),(1073,72846082535909922618753184),(1075,1441187618913443869),(1076,1540287703718486098),(1077,846776247090651269),(1078,25636356151),(1079,188022797295638),(1080,77380144655277889642840224),(1081,3416421),(1082,1387141674270367769),(1083,8449478080004806123673),(1084,3383639),(1085,292764214899187720),(1086,53330005368857),(1087,25636380727),(1088,3416445),(1089,53332622671904),(1090,59380138229840),(1091,59380138229792),(1092,454916894987231264),(1093,1071984270166614182),(1094,210014305050686),(1095,5838979094),(1096,15237433991081979469849),(1097,1396149973036736534),(1098,47833453879349),(1099,22817726484),(1100,3383679),(1101,3137917),(1102,51681207689245),(1103,5839003701),(1104,712759),(1105,62129655382064),(1106,62129655570512),(1107,1612349146651205702),(1108,3137657),(1109,14094357434427549212711),(1110,25501900845),(1111,2271904730338006202848682145497134),(1112,29319919505397767626555414),(1113,3137889),(1114,1724931989905735712),(1115,77378373745326065200660625),(1116,3416405),(1117,2629753),(1118,66526963810384),(1119,3911083585281550499844),(1120,3449173),(1121,3407993),(1122,2531449),(1123,2793593),(1124,107605171299158485925003268),(1125,92368640614409),(1126,544971293200875552),(1127,11806208974138261053457),(1128,9445818439364976648352),(1129,1387138925356941332),(1131,262470492037476332793191841836),(1132,8892344059559316570269),(1133,1098981675319402643),(1134,63777589254200074196631684),(1135,855784545856987271),(1137,1098981675453816980),(1138,3416373),(1139,8781695141206178586793),(1141,1878038432035807252),(1142,6641553030194527731764),(1143,725165861937872960),(1144,47189743978921096183509525336372183057),(1145,3449209),(1147,25636487255),(1148,115460385735011465050636398),(1149,72846562326919316090921136),(1150,15717068780757343856017412),(1151,7969862734086948462728),(1152,968374537145335958),(1154,3088492),(1155,1396151622304153638),(1156,35738289143840),(1157,7969714102104837128325),(1158,3137879),(1159,1860040527677186103),(1160,3137847),(1161,1112516666678747300),(1162,7121258459652959781012),(1163,3416124),(1164,53331683147808),(1165,1387141674270367780),(1166,2793801),(1167,1441187618577842208),(1168,262472003526792244406432153644),(1169,1396149973036736550),(1170,85772108496917),(1171,23690199102),(1172,12819284141),(1173,188022595969046),(1174,186923755388948),(1175,170427993727014),(1176,66525822763076),(1177,1080989267109191734),(1178,1261043631469543432),(1179,193521630584864),(1180,208914793070637),(1182,22817841172),(1183,22817841234),(1184,98966516727829),(1185,3121493),(1186,9003056068993060470933),(1187,991292),(1188,3113149),(1189,125356405727284),(1190,4362510361),(1191,105565197238297),(1192,8892402627796626964589),(1193,14905446628856040955950),(1194,25501999173),(1195,22818234436),(1196,1098981675453816996),(1197,65289927183388373549236359),(1198,25637150830),(1199,14094181770408085422190),(1200,9003096605238333579428),(1201,3113197),(1202,9003042535651304448173),(1203,3557179421),(1204,5503418388),(1206,869283249036984348),(1207,180326685605958),(1208,27984830493),(1209,1387137825643986969),(1210,434205),(1211,306262368525139988),(1212,68010231742057156204273716),(1213,124830151204892793897754711),(1214,369312763308326932),(1215,3025410157021814226952),(1216,33551491928950896100589612),(1217,1445673074249875464),(1218,19647332181193240051105812),(1219,35738154885152),(1220,27985322085),(1221,10330415389651463372805),(1222,9076770979996205047831),(1223,62870636653085369849487502),(1224,193521630584926),(1225,125355600781421),(1226,228706002673696),(1227,72845455238512379174199438),(1228,6509994013),(1229,53332622688288),(1230,88517196365886),(1231,25502294117),(1232,12214796375),(1233,77379554490089513994657937),(1234,794689),(1235,66526963695641),(1236,25636356161),(1237,25636298817),(1238,262470492037476332793527459884),(1239,1720437186975481921),(1240,210014305050718),(1241,175926223011865),(1242,609138438975003871658447847592),(1243,12886466733),(1244,9076622340864584360083),(1245,886432171481282684980134993958),(1246,23958749244),(1247,864796144500572316),(1248,74357239914028594649227462),(1249,210014103363639),(1250,9076811514592278274246),(1251,972895730301067411),(1252,1603468391098908692),(1253,968374535333118072),(1254,68010194790013415992754316),(1255,9003042556540749717573),(1256,47832782577689),(1257,7584129106),(1258,74356280534697629862477956),(1259,103366240018453),(1260,1098981675319574661),(1261,186923754954777),(1262,71939646596776409890603142),(1263,972869339471618183),(1264,1720492717479747636),(1265,841831266569061645923993665542),(1266,262462633392378466706752110620),(1267,9076870068535266418886),(1268,77380144799408473029337248),(1269,77380144799408472357863581),(1270,77379554476576516559077533),(1271,208914793406524),(1272,945889561694859127416836333655),(1273,25637150814),(1274,8892344059559182409885),(1275,972865490711134341),(1276,105562780213273),(1277,981897982156111924),(1278,107),(1279,544992186069606422),(1280,306262368525123592),(1281,8120942654),(1282,103366240837765),(1283,9076843046387410083975),(1284,32040297616812779986280454),(1285,6494042136800291659911),(1286,124807187701924),(1288,119860593524904),(1289,8302021240249378193558),(1290,8892371100950437871782),(1291,3121273),(1292,131956831281231),(1293,1085493417432424617),(1294,92369446248509),(1295,1040432131183132807),(1296,1261043631469527057),(1297,74357940782199410422628500),(1298,1108016912255041711),(1299,1107986125795221654),(1300,1035927981732978822),(1301,1040435979809628310),(1302,8855477612801408032937),(1303,707149264137011320),(1304,1878104410854039620),(1305,72846082459336082153635976),(1306,83570937307169),(1307,1008905282778824725),(1308,761192459464155256),(1309,66524815949856),(1310,819740898450972726),(1311,1035913683047817277),(1312,69823915560818241636016264),(1313,210013231210558),(1314,193520556793888),(1315,869296994543140880),(1316,6752269527285920596103),(1317,12886237208),(1318,22817759252),(1319,153933775577107),(1320,74357498235990273802297510),(1321,9076770979996205637767),(1322,279253415614423060),(1323,210014103674935),(1324,1040435979809628326),(1326,62870636594536924620849285),(1327,25636356155),(1329,1396149973036711961),(1330,544951499508334612),(1331,25501851677),(1332,25635987503),(1333,67),(1334,1396146124343336982),(1335,3113067),(1336,14020966683638172590112),(1337,25501900859),(1338,1612345298225651719),(1339,1612345298225864751),(1340,544953148775759880),(1341,544953148775776264),(1342,1603340847884836932),(1343,544953148775776276),(1344,175926223003680),(1345,108312969494662),(1347,8120967230),(1348,869299193499615353),(1349,864790092622520372),(1350,186922479886361),(1351,25637544127),(1352,25502031949),(1353,2271899778577775274351287710793772),(1354,2271899778577775274351287710793789),(1355,277332120402588641210264829996),(1356,981902380337037398),(1357,22817759300),(1358,19647332235236435579551764),(1359,193520556695584),(1360,1445738495661514760),(1361,6510051360),(1362,8264848494286016135264),(1363,486424498045157408),(1364,14942340134597927993410),(1365,1031427681043259561),(1368,9076798001593969074199),(1369,229260321923140),(1370,9445818439364976574609),(1371,19647332235249081641074710),(1372,69823657410009289765077124),(1373,269902967459890680502558244892),(1374,60479649857568),(1375,131957436063918),(1376,66526963810329),(1378,886461785994385625646570528800),(1379,195719848542285),(1380,1396151622304153622),(1381,13209345994085242626116),(1382,262463237744553761983627837444),(1383,9076667379610442653865),(1384,1031430430090764457),(1385,12147695717),(1386,1585320399376482327),(1387,22817841243),(1388,186923754921989),(1389,208914457567285),(1390,16846110911),(1391,229255758520380),(1392,761198506106298407),(1393,609136625549358419929361334407),(1394,180326685523976),(1395,126457663250569),(1396,609136020865042665324292497545),(1397,92369446961173),(1398,74357129233564152391721113),(1399,14027366532),(1400,83018967040065),(1402,100066832949311),(1403,74357424381469331744276614),(1404,6198795139783477764230),(1405,1612350795918622799),(1406,2251617368972795316747496375877660),(1407,972865490711117959),(1408,1548409),(1409,73753367372096930460377261),(1410,756691059329900678),(1411,3375225),(1412,77380144830941916288123055),(1413,815243902068105350),(1414,74357424264358147300638888),(1415,210014304976975),(1416,991340),(1417,1477242804748099601),(1418,53332152950839),(1419,79172890468361),(1420,1031423832416821381),(1421,1711543784623677472),(1422,8121073726),(1423,186923352809492),(1424,1724914395572043808),(1425,66526762246199),(1426,36572404399325531397685270),(1427,210013029621815),(1429,1387141674270367764),(1430,544965793629282324),(1431,1261037034668236822),(1432,10330613566177009647636),(1433,508943595894923317),(1434,7121298999746992775313),(1435,279253415413096468),(1437,1031427680908943508),(1438,1878038432371351572),(1439,8523368657784919343254),(1440,9076770979996205965462),(1441,1396149973036736537),(1442,193520556818457),(1443,8302007697010741919892),(1444,170427993727001),(1445,238047958835225),(1446,72846082666534654589804701),(1447,1720437186975244343),(1448,227056735281214),(1449,8191327264457945718919),(1450,73753035317191154062360708),(1451,25637412929),(1452,1261025489527685137),(1453,8120967223),(1454,1387138925356883988),(1455,1878054926186635317),(1456,8120942647),(1458,66528037625918),(1459,66528037625911),(1460,1657386792662081584),(1461,1441187618913443865),(1462,968373436022988947),(1463,6678505071188846551193),(1465,1612349146650828807),(1466,11806425149670295044141),(1467,1396151622304178198),(1468,1657386792661819409),(1469,131957301805245),(1470,23019241566),(1472,11806353092076257116189),(1473,135252212474006),(1474,1107986124788383891),(1475,11806353092076257058841),(1476,1612380482732572742),(1477,6678405983748827086872),(1478,508962289069072444),(1479,1441214007528112173),(1480,1040432131183288470),(1481,1040432130579177619),(1482,609136625549164755797656281223),(1483,8120885313),(1484,1031424932129833108),(1485,1261021641035644935),(1486,1031424932129874068),(1487,210010882039847),(1488,604171565363247490315808981016),(1489,131957436039345),(1490,10330307299411780313096),(1491,1040435979809603750),(1492,56628540252207),(1493,999917878961954963),(1494,108209708004949294739537926),(1495,11806425149670294937632),(1496,1044931881915957381),(1498,792726454291046533),(1499,25501802525),(1500,609138438938101360918879723692),(1501,193520556818449),(1502,8302034750497363271830),(1503,8302034750497363517593),(1504,77379554481079565961142425),(1505,8597223168829962453044),(1506,8120942657),(1507,1261043631469543441),(1508,8892371081156141301896),(1509,67103352950413652806238343),(1510,5839003670),(1511,1477240606530576454),(1512,195719848542244),(1513,968389931113570457),(1514,8560329705974398263431),(1515,756683909819277361),(1516,972889682919817369),(1517,20871757886),(1518,6198754593635351863316),(1520,3539004),(1521,9445746381771072995481),(1522,11437373172956055117849),(1523,14905446627756126617644),(1524,193520556679200),(1525,1040432131384615062),(1526,7969754636150751002757),(1527,1657386792661942317),(1528,188022327492633),(1530,5903665252851260653701),(1531,1071983720276615337),(1532,4464621008333423632416),(1533,9076870068535266394247),(1534,126457663250599),(1535,7584145495),(1536,15384854802590949605381),(1537,1387144423049437204),(1538,9076766458802244731033),(1539,1040435979809603753),(1540,105009870782496),(1541,1261021640901402632),(1542,115456216144786130077171756),(1543,1261037034399776776),(1544,14905446626656480772140),(1545,4464539942438605848593),(1546,25502294093),(1547,7969961814378463568008),(1548,1040435979809603719),(1549,66524815949849),(1550,25300967501),(1551,1603336999258267693),(1554,210014103650351),(1555,35738289143856),(1556,134702926586022),(1557,11806353092076257017881),(1558,544971292596895776),(1559,9003056068993060839629),(1560,74357830281905344760897734),(1562,8120705077),(1563,1261060126694350873),(1564,8121073758),(1565,508962289740398624),(1566,940927525705320017642188611604),(1568,544953148775759889),(1569,25636511791),(1571,1697891148070559782),(1572,1261025489527685125),(1573,119697677108554466792423456),(1574,74355690211860725858844822),(1575,886449696736189497494751879175),(1576,968374535534575763),(1577,8120573999),(1579,117660630065216),(1581,2150170653798176453410861072367660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695146,get4 s2695146 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695146 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a2101c0af1555 0xf6c0868a990d2a 0x1a5c25683e107aa 0x13ae2ce88d689a3) (w 0x14fc29a81f10a99 0x170e2408b0e8a9b 0xb1416380c90389 0x35c35b42ab8556)) (q (w 0x40c35b42c5819e 0x1a435b42c781fe 0xf7c56246c380c6 0x88c23046cd89f6) (w 0x30c2111c8b910e6 0x109c458474d8772 0xaec11544b7896e 0x107c24247598fce))) (q (q (w 0xee44e0441f8836 0x13ec369476d8bb2 0x8e411986fa8da7 0x16c0778a7a8df7) (w 0x1cc627f87308f2f 0x7c435f82bb180d 0x1e8e4ee85ae8f37 0x2fb23d3c32b1271)) (q (w 0x231448d47a9805e 0x22c626684588f5f 0x235601780ab071d 0x27ea470c325130d) (w 0x126624c841507e6 0x23a6220843d13f5 0x242247ac2730111 0xc041b4490386a6)))) (q (q (q (w 0x21b444d899e86d3 0x242619289029137 0x1b2a49cc4290b35 0x2ad249dc1050202) (w 0x10fc4fd496b8336 0x25e427849c18876 0x8fa4bcc9e90f5a 0x74428b851b07f2)) (q (w 0x277602e83ce847f 0xdf2441c4af1105 0xd744f243318662 0x15fc2f54a0f86ae) (w 0x296e25f8abc8aff 0x24fc4cf85b30d21 0x1a463f0894b0ac2 0x298658e81630be9))) (q (q (w 0x1d32059c2bf0165 0xbdc26d42bf8bb2 0x1d3621188f485ef 0x23d602e805b0c19) (w 0x123c542c03f0fb9 0x22f625f88bc9533 0xcfa556c5dd15d9 0x2f641bf83011436)) (q (w 0x1f5c3dd829d0702 0x10944d387de9437 0x38453d49a78ea6 0x29ea557c753090a) (w 0x5d455787dd01da 0x104c21e873500be 0x269c27087530932 0x176427e8458955f))))) (q (q (q (q (w 0x250401f816d0fba 0x2abc4fd84a30ee2 0x12643a989a709c2 0x1ea452044fd87e6) (w 0x25bc3f087bb00ca 0x177c3eb87070d26 0x24ec3ea83ab104e 0x176422c8aad0906)) (q (w 0x126c3b8803f0fba 0x10944fd844b0946 0x138427e83f30932 0x17644f0444b89ca) (w 0x2fdc2a187d50a6a 0x226416787e109fe 0x177c20984170dfa 0x104e3f4844b0f76))) (q (q (w 0xf7622383dd094d 0x1d4a209c3f30826 0xf2402f894b1436 0xeac3838693079a) (w 0x176424185df1056 0x126c01f87dd128e 0x11144e087350946 0x109427184e109ca)) (q (w 0x104e20983f30932 0x104c21288bd0fbd 0x111e1af8b1c8827 0x1f82225c4251179) (w 0xcac4c083a11436 0x209c4a3835f0bee 0xfcc3ec8aad0faa 0x126c24986fd1132)))) (q (q (q (w 0x25e43b88a671382 0x138c272849909c2 0x1bfc440844b0fbe 0x116620987e30bbe) (w 0x114c1da83af0419 0x17c2318469079a 0x124c22c87531282 0x11144e089790e6a)) (q (w 0x1f7c27184e109ca 0x1c1c45c86930896 0x10943f285df0dfe 0x112e20987e30932) (w 0x20ac1a0837d0fad 0x9dc4a3888d061e 0x299c3d3820b0b3e 0x124c2518771182a))) (q (q (w 0x1bfc44084250fb2 0x1c1437886fd1132 0x1f8c22587e90bbe 0x116627284e30826) (w 0x167c1a087930fad 0x2084446830f16f2 0x11644748735128e 0x226421284e309ca)) (q (w 0x177c38286f10dfa 0x104c3f1844b0fd2 0x11661a68a0e8827 0x112c1f9841307b9) (w 0x1e221eec7eb150a 0x1e9417289810b6e 0x82c2954413869a 0x112e2f187ea8417)))))) (q (q (q (q (q (w 0xafa241c4bf1581 0x3ec2fc42bf8a82 0xf3c01d83b681f7 0x109c26a403b8792) (w 0x2bf42fa4499897a 0xbec44088990bd6 0x280c4a386ff0dfa 0x19c52e449b8bbe)) (q (w 0x13fc2a18bd4894f 0x13d41ee84f089c3 0x30c45f846089c7 0xf961f282ee89cb) (w 0xbd227ac3bf167d 0x13f62ee82bd0212 0x29615085ff0149 0x2d12150c4b511ad))) (q (q (w 0x69c3334793897e 0x133426789fa8ccf 0x63e0c78b588f4b 0x2b323d4c2310071) (w 0x209e27d8a77189e 0xb601683fb074d 0x22e41cd856108cd 0x2b9c24443fb90e6)) (q (w 0x232c08e44679682 0x38c0748718917b 0x38c074860c8e33 0x24ee18088e291d3) (w 0x2b449d80b11455 0x29c51540b18baa 0x174c181830711c6 0xad427f85db0162)))) (q (q (q (w 0x9244ac40b18baa 0x7d411581d50a2e 0x2c400985d509fe 0x7d415a89b883eb) (w 0x92416d43038bb6 0xc1e2ea81d50a2e 0xc0c1838a250455 0x4c05881f50a6e)) (q (w 0x2c615a84ff0bb6 0x17540eb89450679 0xc0e1a98b1c83eb 0x13fc2ed81f915c5) (w 0x1cec34b4307856a 0x13fc0fa80b1060e 0x175458140b1856a 0xc1e268869e83eb))) (q (q (w 0x13462ed83bf0f9d 0x240da81bb16a9 0x2c62ea84ff0162 0x2b72256c4ad0f69) (w 0x150c3e843d787ae 0x43234fc0b10a82 0x2c644ea410d89fa 0x12b42ed82b509fa)) (q (w 0x1cee05885330a82 0x1ed6058853314b1 0x24c3a889f917b9 0xb6a049c0b5004e) (w 0x13b40d48093137e 0x116c23a839108fe 0xf5c3e985d30c06 0x6cc2b983fd07ea))))) (q (q (q (q (w 0xad427f85db0a26 0x150425685430baa 0x1ed439d83bf0162 0x75c1d2851c8127) (w 0x13fc049810d0baa 0x1a7c1df80b10a66 0x15cc040824c8127 0x13f44ea885703aa)) (q (w 0xad41b287a106ea 0x176c3da80930baa 0x2c42998541095a 0xc45bd851c8103) (w 0x27540eb833d13b2 0xad427f85db09fa 0x14cc2a084ad0baa 0x432018c0810162))) (q (q (w 0xefc34f80310546 0x1f12018c0b10a66 0x150c3e94081807e 0xc405885430102) (w 0x24e5128bb88063 0x238c120832f10ae 0x12b42ea82b50bb6 0x43601880b10a82)) (q (w 0x6a605885430f7d 0x17543d0885712c9 0x7560818a1e8367 0xad460c8a250365) (w 0x14fc0588541095a 0xc427f85db03f2 0x28ac51381b28483 0x2c42a084ad0bb6)))) (q (q (q (w 0x215c19a809286eb 0x29c18389d9065e 0x176c086824106ea 0x150425685d5056a) (w 0x287a049c0310162 0x12842f440a78216 0x116c62885d30612 0xa8c0ea8306821b)) (q (w 0x7560588541056a 0xad427f85db0219 0x2a3c17c410d8baa 0x75c18381f90a7e) (w 0x13fc2ed8b0105b6 0xc42a085d5056a 0xfc2a187c5021a 0xd141b742418162))) (q (q (w 0x293c18788f506e6 0x75c0bb82db023e 0x904070810b060e 0x226408681d50ea2) (w 0x1c2437e86830c6a 0x27f43e087c50bbe 0x15042ea82b5007e 0x43605885430d3e)) (q (w 0x752120c325128d 0x15e43a241d5819e 0x7e429f82f90613 0x176c120876f1616) (w 0x150c01882b509fe 0x29fa018c10d0162 0xc4070875102ee 0x150c08680b503aa))))))) (q (q (q (q (q (q (w 0x24c0d440318162 0x34406c83068127 0xc60188092821b 0x24e3d881771305) (w 0x2c42a180310fa5 0x2c60bd873e8063 0x1faa0d4c9670f0d 0x2043e941d59532)) (q (w 0x90654287ea83f3 0xbe61cd86a70bcd 0x8ea197c451092d 0xbec55d423b8576) (w 0xdd605e8ba4868b 0x24b21c8c4451345 0x1914303878b08a6 0xe9602d805d0c7e))) (q (q (w 0xb2c0848823138d 0x2e441e1848887af 0x11a21fac2cb0bba 0x1f9421883c509ca) (w 0xf161d783b50ea6 0x94e1298c530dd1 0xc8c1b682330bd9 0x17ac1f58bce87fb)) (q (w 0x1c1c34986ff1102 0x9742fa43eb8bbe 0xd341928c2688eb 0xb1e08382c688ff) (w 0x6ca250c1b511a9 0x2ccc04f41b386ca 0xd96081895a813f 0x2a5a1a2c5510689)))) (q (q (q (w 0xfe41e944e58aa6 0x12de1d684b687a7 0x207a111c39b0445 0x11b407b44ed88da) (w 0x11b61a48b2481ef 0x1532289cb831899 0x5bc478451d8bb6 0x14ce5378c4a82df)) (q (w 0x153632c86f90ca9 0x26d22b9c5510da9 0x17a62d5853704c6 0xe222ec2bd08b9) (w 0x2d3234fc1770646 0xc8c46746a78946 0x1ba62bc88f68dab 0x1cee3de80310f75))) (q (q (w 0xc9c2f682371235 0x1bfc44087090c3a 0x89610f82248f6b 0x1c8c08a86b308dd) (w 0x12e42bd89b1157a 0x1f3e62b881288df 0x139240fc5ff11a1 0x260412e8597080e)) (q (w 0x208e50185f509aa 0x233e17e82fb05c9 0x1fda46ac0d705a5 0x133c27748f18bba) (w 0x10242ad443d887a 0x101c20285f48ab7 0x23de3da85e2880f 0x246e18f817b0fb5))))) (q (q (q (q (w 0x233c11c85650c9d 0x14c2327c5ef0bd6 0x2722298c25504ba 0x1e6a496c8b910e6) (w 0x13413a479b945a 0x7de2a081f70a72 0x118c22884530419 0xad4480427588d2)) (q (w 0x24ee1af8a629203 0x15da463c8c704e9 0x126a125c24b07fe 0x17b21ffc4d702e6) (w 0x2204439856b183e 0x3f41f287d48937 0xf0c4e243e581c2 0x64426d43c393f6))) (q (q (w 0xc541578ab689b7 0x256e3c586548aef 0x1a463f087130d21 0x2eba389c4bf1335) (w 0x23d430885330e06 0x2cc408f80b900b6 0x1af434186351102 0xf5a299c9370d8a)) (q (w 0x1b2c4e38bab0832 0xd2461543d78596 0x14cc14b865304f6 0x1b14341865f003e) (w 0x24dc35e888114e6 0x15b42f5401f8322 0x1b2a1a4c6e1052f 0xd142f7423f847e)))) (q (q (q (w 0x1ba444543458bd6 0x1bf444c81f10a8a 0x1bf444c855d0896 0x1fa42ed81f10896) (w 0x281c3e145338f76 0x176c27f85430f36 0x157416787e08abb 0x177c545859508d6)) (q (w 0x14ce3dd87eb0a66 0x8fa2aec2d10fd5 0x28b42708c2909fa 0x15743f084ff0a86) (w 0x14cc3ee87e903e2 0x10944a8850a847f 0x24c413b86ff10e6 0xf5a270cc1b0bca))) (q (q (w 0xa7442f8bb108fa 0xeac4a584e10fae 0x14dc473888b09f2 0x15140f887eb0bb6) (w 0xefc34543d78a06 0x13f45d886cb0216 0x11f62a281f1053a 0x15e4270c3030fd5)) (q (w 0xf5e23e87d707ae 0x1f845fb85790605 0x8fc23e87d707ae 0x1eec3f585330fba) (w 0x12e44f989f0847f 0x217c3488bc28607 0xd042fb857917ee 0xc0c3ee810705de)))))) (q (q (q (q (q (w 0x177c37e88791132 0x1eec0f8823f0ea6 0x2ed409843038fd6 0x144c1df86cb00d2) (w 0x2e4c2ed810708be 0x1f7c0ea87bb03e2 0x90411f87530606 0x18d456c8826847f)) (q (w 0x1b6437f88b90e12 0x25a2181c5e30dfa 0x4c40cc80b51056 0x1eec46e806913ee) (w 0x121c2268bab0f1e 0xf5e2ee8107091e 0x10ec27380350785 0x11a42d485ab0f16))) (q (q (w 0x1eec2af83ed0a8e 0x260437085eb07ce 0x131432b86550fc2 0x17e453485790606) (w 0x293c1188b1d1502 0x22e444088991366 0x1bfc37e86830c6a 0x28ec2f182770e12)) (q (w 0xd4c1eb875302ee 0x8fc3f187d90fca 0xc0e2ee85950fd6 0x1fac18188a916ad) (w 0x47c07485568607 0xf4434c88f50242 0x109c26c43c3949e 0x235c366829687af)))) (q (q (q (w 0x196436f8a811636 0x29145f48a9f052f 0x1a0c44086d90d82 0x1c2437f86fd0e0e) (w 0xc0c3ef817f0bbe 0x8fc3f187d90fca 0xc0e12085950fd6 0x29145f48a9f0785)) (q (w 0xc0c41084e08787 0x1a0c14b4303847e 0x1b6437f88810e12 0x11ca14bc5e70dfa) (w 0x2a4426a43e781da 0x1fac3f283fe884f 0xf0a1ffc4bf0606 0x1b041ff43c382f2))) (q (q (w 0xf921ffc44b0e0e 0x21a44ff85b31712 0x1b6443c881b0992 0x8fc3f185df0dfa) (w 0xf963f585dd0fba 0x27dc36580ad08cd 0x23b41b2812f0266 0x8fc056c48f020e)) (q (w 0xd22225c7df0606 0xdec3dd44678cae 0x17fc3c785ef061e 0x1f7c2f086ff1102) (w 0xffc3f583030fae 0x2504620873486f7 0x11f60b5819f034e 0x1f5c225875306f6))))) (q (q (q (q (w 0xf941ff87df0606 0xc3618687dd0fd6 0xffc3ef83030159 0x2b611f82410bba) (w 0x1f5c1ff847d0fbd 0x2b43a987eb0606 0x299c228820a8483 0x2504231876b0f4e)) (q (w 0x1bf436c87d90ee2 0x1bfc45c8881182a 0x2082105c7eb0bbe 0xd121bdc23f061a) (w 0x82c0a1888d0a62 0x220418687e90606 0x1bf444c86d90dfe 0x1fac11f87e30bbe))) (q (q (w 0x904544420b815a 0x82c1e2859f04ee 0x22e405683030fae 0x177c38286f10dfe) (w 0xc343f4837b0fc6 0x1fac3a287eb047e 0x2ac429740ad86f6 0x16dc22685b305ce)) (q (w 0x2b412287d48417 0x8fe3f58b070fbe 0x261a120c6c10785 0x91605687d51056) (w 0x8fc0cc816b0fae 0x1dc40b882448607 0x5ec2628296848b 0x1f8c39a8a0307d6)))) (q (q (q (w 0xeac20e83b9132e 0x16543ec87e5090a 0x1fac05687d5069a 0x27ec20087a507ba) (w 0x91411f84a50946 0x1c742628412852f 0x1bf427286711132 0x2c7423687090dfe)) (q (w 0xc361a685770bc6 0x131412c841309c9 0x19c444c871d05d2 0x1bfc37e83150646) (w 0x178c58e89470e12 0x27ec200829701c2 0x8fc3ec84a50946 0x2b43ea834d0b2a))) (q (q (w 0x284a122c2450fd6 0x235c07083eb0756 0x5ec13c830d1502 0x1a0c37f888107fa) (w 0x22642fc840d0e12 0xd3458e85e30dfa 0x11144e087350926 0x1bf444c8b5709de)) (q (w 0x8fc3ec87e50bc6 0x1fac05687d50b2a 0x22843ee4245848a 0xc0c05687d5048a) (w 0x75411f42458fae 0x75412287ba83ab 0x2dac075869e848b 0x8060238200852f)))))))) (q (q (q (q (q (q (q (w 0x2884540879712b5 0xd341fe8635031a 0x1c2434186ff1102 0x2a0414343038bc6) (w 0x161c1818177123e 0x1f643f28b1d07fa 0x22041a687e30b2a 0x178c38486830dfe)) (q (w 0x1f5c3ea82450ea6 0x278a181c7eb015a 0x4542db80ef163e 0x96448f890705d2) (w 0xd3407284e504a6 0xff42fc8a73081a 0x19c445c88811132 0x1c2437f86fd0d06))) (q (q (w 0x1f941a685e3163a 0x2b43eb85950faa 0x148412287530fd6 0x78c45741158606) (w 0x13142308397041a 0x17dc12c85b70996 0x18240728a630bf2 0x1bf433888b91132)) (q (w 0xd7c2f187090dfe 0x1f542ca87d90fca 0x2e6a122c7eb015a 0xc0e13a825381de) (w 0x12bc0568b610fa9 0x1fac2ff81d509c6 0x134c08a836b11da 0x4561228753047e)))) (q (q (q (w 0x220444c8c150a99 0xc6419584cb098a 0x251c50186ff0dfa 0x1fac3ec87e50bbe) (w 0x1f541af81150fd2 0x5d453d4245815a 0x5ec412430d80be 0x2e3c01c437b8696)) (q (w 0x1c24341834b02ee 0x8cc42240398bc6 0x1a421e2c59b0b3e 0xf7608a87e90a86) (w 0x1f821f2c5970bd5 0x1eec2ae83dd13ce 0x17642bc81150fd2 0x1f5422387eb150a))) (q (q (w 0x111a1eec7eb015a 0x2b43ea83dd1042 0xac21eec7eb022a 0x6c09680cb01c2) (w 0x75405687d500ae 0x8fc3b887530332 0xf941e640cb816a 0x19c41ee83ab0196)) (q (w 0x1a4c37f88810e12 0x4543f485e10e0e 0xdc45f40cb8fd6 0x159c157890f05ca) (w 0xf341e4839d0bd6 0x32c1fd81ab07ca 0x1c2433886fd0b06 0x1c1c34986ff1102))))) (q (q (q (q (w 0x18a405687d50bc2 0x4543f485810d32 0x1fac1f587d90fca 0x193a01bc3dd0756) (w 0x131401b80eb0072 0x1f643f28a03048a 0x1c2433885810a42 0x1f542f086ff1102)) (q (w 0x1fac08a87e9015a 0xde05687d506be 0xe605684470fa9 0xe201bc0370fd6) (w 0x1fac08a80371042 0x1e1405f8766806f 0x2b625f87fa8073 0xd441b8581118d))) (q (q (w 0x17d424088c68197 0xd405a88370196 0x9dc06780d70d6e 0x1c1437886fd1132) (w 0x132c46341158bbe 0x1e7c43187f110da 0x1adc01a80b5106e 0x7560d280cf01ae)) (q (w 0x22640ea81151075 0x257a08ac5df0dfa 0x22042f780cb061e 0x4542ef81a50dfe) (w 0x33c06b86b7016a 0x207c3e240cb9152 0x1c8444085ef061e 0x694065883b03aa)))) (q (q (q (w 0x456569883c8197 0x73c2a386c30431 0xa7408a88330a7a 0x184400d83ce822b) (w 0x235c32a84691522 0x8345408a3b14d2 0x22e407a80f902b6 0x1a0c1fe87070d26)) (q (w 0x132c37f88810e12 0x1bf444c85f9098a 0x235a0eac3530bc6 0x16dc15782590f12) (w 0x2c740ea82e505d2 0x1c2434183fd0ce2 0x131426586ff1102 0x178c37e88990bf2))) (q (q (w 0x31c5ae41d586a6 0x91642b8036847f 0xc32158cc470bc9 0x2b4401b430d81d6) (w 0x1c24341829687bb 0x15040fa43e58bc6 0xd5c17f41f589fe 0x172451142ff855e)) (q (w 0x231443a43ff8b82 0x235c37c8a928827 0x10762fc85f7081a 0x9ee46b827b1525) (w 0xfba223c49904e9 0x8611c81470042 0x24620a3c4f5060d 0xd7c44e43ef8652)))))) (q (q (q (q (q (w 0x1b5c130444b897e 0xd7412d858703c2 0x2d24488886c84b7 0xb9c12a860084c3) (w 0x1992173c2a91126 0xc1a11fc23f0652 0x17b2236c10b0212 0x31430c447d942e)) (q (w 0x121e06281208903 0x110e2af83950885 0x152a25cc03f0ef1 0x13862d785ad0ade) (w 0x109c4118157065d 0x12fc501880f09ae 0x1c1c36086fd1132 0x1bfc44085eb0472))) (q (q (w 0x137c46b44e38bbe 0x4fe15e813e89bf 0xc9c2f682370599 0xd641b088d689cf) (w 0x74e0e988d48a5f 0x2afc2c88423131d 0x24742344423843e 0x7662ba81d88a63)) (q (w 0x17aa299c0c5112d 0x110427b454b9286 0x1536191865689ef 0x152e2b0854b13b5) (w 0x14e20a3c46d028d 0x53a236c58b0772 0x1a04538414f893a 0xc8c31686331102)))) (q (q (q (w 0xd0e1a18576893b 0xc1a26fc30b09bd 0x60c13a4539820a 0x29ac45c8b5f035a) (w 0x14e629c8ab8835b 0x1b4428585b313a5 0x15841cd85eb0e2a 0x14e40808ab88abb)) (q (w 0x15d60b9899a8a73 0x1efa2bbc4bf06be 0x67427b4597943a 0x16b6226876c89ef) (w 0x275a2e4c0eb1269 0x2b7c1fd8511061e 0x7a288c39b10e6 0x16042b3401f94d6))) (q (q (w 0x180645c82748bdb 0x23d230cca6b0785 0x47a314c11f016e 0x19f4433463391ea) (w 0xe5461e465f92e2 0x113c23785588d17 0x1a461d8889488df 0xda34fc4cd1421)) (q (w 0x232c1e746cb866e 0x2f419486628d9b 0x2bfc34b466382da 0x1ba647f80d5140a) (w 0x1a12381c57b14b5 0x1f4a0e0c3a30382 0x104c01b43a38bc6 0x47219bc30f066e))))) (q (q (q (q (w 0x256a209c05d0182 0x251a0f0c1e103c6 0xcbc46b44e389c6 0x8e41b08157080e) (w 0x251c26b84d5084e 0x1bfc44085eb0bf2 0x226452f87070d82 0xcbe25f85e30dfa)) (q (w 0x16d42d9850712e5 0x1bfc45c87090c3a 0x2a545884507818a 0x12f425983eb128e) (w 0x1c760b888e08d0b 0x2be21f2c34b07c9 0x4bc09a8aff0202 0x104446447358342))) (q (q (w 0x22e44398ad715b2 0x1d4e47a898a8e8b 0xda06ac0d5006d 0x29a42cf42b98572) (w 0x1bec56d476d8b06 0x8f62a1823c8df7 0x1dc65f086390295 0xda0e3c1c7006d)) (q (w 0xb6401b42d585aa 0xb7616e803685b3 0xda16bc2d7006d 0xb6c01b4335866a) (w 0xb4e169803685b7 0x3723c7c86b006d 0x36401b40dd8582 0x37e16080de81b3)))) (q (q (q (w 0xda068c0d1006d 0x35c01b40cf819e 0x175e16085d681af 0xda2eac5d5006d) (w 0xad401b41cd839a 0xcfe160833e856b 0xda15bc2b7006d 0x73c01b43338666)) (q (w 0x75e0eb8036839f 0xda0edc2c103b5 0xb044a7479b92b2 0xcee19d80368f4b) (w 0xda3d3ca27006d 0x283401b433d867a 0x1f0e51880368f77 0xda3eac8e3006d))) (q (q (w 0x2cec01b47d79616 0x1f765b680368fb3 0xda3efcb9d006d 0x14f401b47e19732) (w 0x1e463c880368a7b 0xda3c6c78d006d 0x2e8401b47e395a6 0x1fa658680368fcb)) (q (w 0xda151c2a3006d 0xb0451b44ab8956 0x2be05780368fd7 0x25023fdc877006d) (w 0x2e2c01b481b8582 0x20865f58036903f 0xda411c915006d 0x218c01b48279556))))))) (q (q (q (q (q (q (w 0x215e4fa80369057 0xda42fcb6f006d 0x236c01b48639226 0xa2e145803690cf) (w 0x15ca0d9c1b3006d 0x80c01b45738582 0x43608680368407 0xda018c031006d)) (q (w 0x32c01b48699202 0xb1616280368197 0xda08ac115006d 0x74c01b43ff87fe) (w 0x76616081d883a7 0xda0fac1f5006d 0x2acc01b4207840e 0x144628880368583))) (q (q (w 0xda374c6e9006d 0x16dc4b94037847a 0x2cb43f8423d88ca 0xb1c0954465907a) (w 0x199e035866690d7 0x119243ac9a11079 0x20ca232c16d017e 0x1f1441388778fc6)) (q (w 0x25d40d2875b08ca 0x1196580819f0972 0x20ca44bcb01104d 0x21c244bc89705a2) (w 0x21c641d85ff1602 0x11943cf85df059e 0x132c262852e9153 0x20cc58087d88a5f)))) (q (q (q (w 0x45441d80cb0a22 0x1072065c5e30dfe 0x1594436835f098a 0x20544a383170bd6) (w 0x1bf444c86ff1102 0x1fc406588f70bc6 0x32e2f182cf106e 0x17fc14e89490701)) (q (w 0x220423280cb1076 0x1d6a065c5e30dfe 0x178c38480cb1696 0x131432745118fe2) (w 0x2a3425c88571076 0x17e4172840d0b6e 0x205441b836b0bee 0x22e438486710fe2))) (q (q (w 0x1bf444c86ff1102 0x1444065875b0bc6 0x1d6c07587f106be 0x170a065c7f10196) (w 0x1c1437886fd1132 0x101c2ad83cc8a23 0x32e06587c48b87 0x1bfc0648c010599)) (q (w 0x17e2166c7090c3a 0x43a327c15902b6 0x20d2087c54309fe 0x32c3e2810f0b42) (w 0x226438486350b2a 0x3141fd88330dfa 0x1f121fdc5df0dfe 0x2a222d0c0cb112e))))) (q (q (q (q (w 0x24142cc8b1d0682 0x534435481584ee 0xa6c03584a706ee 0x109421b873d0cce) (w 0x15ec446859f0682 0x20cc0878835102a 0xfec25c875b1152 0x1bc43e285a112ea)) (q (w 0x177c37e87051132 0x43e2ca80cb08ca 0x21c20a6c0bf14c9 0x1e7c23280cb021e) (w 0x43e02f83748197 0xcce15b833305b5 0x1c321bac3150a99 0x22ac23943f387e6))) (q (q (w 0xfee44c88790cf2 0xffe556810707fd 0x11962dd85cb05b1 0x20ea239c4b90f0d) (w 0x2a208ac7c5022a 0x2a601f87d310c2 0x17743dc82030fa5 0x80e3ff80a9107a)) (q (w 0x5b408c87c30c59 0x1e3c3c38925094f 0x1e1a25cc1130736 0xb4c05a80d1094e) (w 0x20bc0848759038e 0x2b3c165839b0972 0x17743dc80af056a 0x71c3d08376894f)))) (q (q (q (w 0x2d449282d30336 0xb4a25cc29b0f72 0xddc06887a1038e 0x1ee43c7819b105e) (w 0x5b44bb419b8536 0x2c5c25c819b0f0e 0x1f4c16580af094e 0x2a441e85dd0f72)) (q (w 0x214c1cd87ff056a 0x23220cdc1130406 0x174303863f0d56 0x2802253c39b105a) (w 0x20ba25cc39b02da 0x12e43c3878f01a2 0xb4c27d80b5094e 0xb2c41081c710b6))) (q (q (w 0x3a410188530fa6 0x17743f3833501c6 0x38415a80a9107a 0x208a0cdc7ff0336) (w 0xb2c0e3882f019e 0x1f9c12281d30fa6 0x66c3b481070f4e 0x2a441e85dd0f72)) (q (w 0xa3a0cdc7ff056a 0x1c34037844100fa 0x4cc5a0808907ea 0x1ee40d2848f1162) (w 0x1f9c110821f08b6 0x41c2ee882f057a 0x28bc2ba878680fb 0x17741798341025e)))))) (q (q (q (q (q (w 0xaf403e8849097e 0x22720e9c107105e 0xfcc4c74203897e 0x263a044c21f0112) (w 0xee424684150842 0x4fc03c81530112 0x41c2ee812700de 0x4aa044c82f08b6)) (q (w 0x1e1c19c8089145e 0x212417983410406 0x13f40ff81d300fa 0x20bc15e87e7043e) (w 0x2eea044c1070bba 0x224523813f924e 0xbcc1a087e70442 0x1f442484bf0bba))) (q (q (w 0x226083882f057a 0x4ac035813f0e91 0x2241018787145e 0x12fc2ee82f30682) (w 0x20bc15e807d1092 0x212425f899d020e 0xaf4179834100fa 0x1f608385dd105e)) (q (w 0x2124044c9990f0d 0x7fe0d2819703a7 0x50c06f8a490fa5 0x12fc09f4203801a) (w 0x1d245238090827f 0x14742a440918442 0x26c02685a50846 0x72c12187490122)))) (q (q (q (w 0x1afc1a0820f027e 0x173c15d87590a26 0x7bc51c88df0512 0x1e1c3e982cb05da) (w 0xd9424788490406 0x1ee403e800d03fe 0x1f4a006c1070bba 0x123c424808907b2)) (q (w 0x7fc006810713ee 0x3605487ff107a 0x1360aa815705c9 0x295a03ec5610afd) (w 0xac2044c4d51166 0x1f12048c25904ba 0x2b84466413f8fb2 0x1fc4153834b05c6))) (q (q (w 0x73c413806305aa 0x178c38486710baa 0x1de40b882c5107a 0xc3c3e2813f01aa) (w 0x55e06a813482ab 0x5c409580d50ef1 0x55441e87ef02d6 0x4420ffc53d0d86)) (q (w 0xdb2088c2c50fc2 0x1fc413b834b1176 0x4440278103041e 0x73c29e86c303fe) (w 0x4463e28155107a 0x32c41886c10159 0x20f2056c779107a 0x1b2c09f41558bbe))))) (q (q (q (q (w 0x55438380ad01aa 0xb4a056c111100a 0x11d4521413f96f6 0x1b7c549860b1552) (w 0x5562b684990dba 0x26ba0ffc4bf14bd 0xd4c5904203916a 0x23cc1d142219356)) (q (w 0x26c4144c7230487 0x90c39189a8851f 0x5ac0d38bdc8487 0x10ec5a684f315d6) (w 0x17fc3e98081099e 0x5ac53c42c58ea2 0x1f4c5a684f315d6 0x1a7a176c7510bfe))) (q (q (w 0x2f0427889e9087e 0xce62ff81a5091e 0x16e42ab80a31179 0x148c45f83d1041a) (w 0xf341ce8397076a 0x28444658493079e 0x1f34212843f088a 0x69c46540a38f82)) (q (w 0x1d442ff84f305da 0xbb63e980810672 0x1fa40ba80c517b9 0xa443de87330bba) (w 0x15bc270835f014a 0x28c17684cd1422 0x161419c8751058a 0x17e42fa83410af2)))) (q (q (q (w 0x1bfc29080810bfe 0x1bf444c87090c6a 0x1f442ef87070d26 0x90c3df87d3051e) (w 0x1f043e6832e8487 0x8e40aa428f8fa6 0x251c588842705f6 0xa3c3e341558bf2)) (q (w 0x251a121c24305f7 0xf943de436d8b2e 0x314345861a8747 0xe8a1ecc881063e) (w 0x17b21f9c7c10f9a 0x24144a3880f149a 0x1bfc45c85f50b06 0x3142ef86fd1132))) (q (q (w 0x1f4c3a887c10062 0x21b43de43f58f96 0x177c37e889907ea 0xfd612187d30fa2) (w 0x220444c86c102a9 0x178c37f86fd0e0e 0x1f4c28187c10f9a 0x1efc2ff85a682ab)) (q (w 0x17e42fa83530af2 0x10fc2f186fd1132 0x1f142668a110ade 0x121c39d4415807e) (w 0x1ccc465886d02ea 0x1bf422286351132 0x17fc2f184f30e12 0xfc3e282bf082a))))))))) (q (q (q (q (q (q (q (q (w 0x1d442ca81550f8e 0x1f2c3e983f50a82 0xc457a44158486 0x187444c83d90bf2) (w 0x178c38486ff0dfa 0x2bac09044218fa6 0x5ac0d3819f1196 0x1c243df8635082a)) (q (w 0x5543e385e30842 0x1d441fa85950a82 0x55612187cb0fa6 0x1f1419c8bc50f7d) (w 0xbec0aa87d3007e 0x105659187d287eb 0x1dbc508860309ed 0xc408389751162))) (q (q (w 0x68c247843d0bb2 0x108420a87bc8843 0x1c1c36089910f8e 0x2040aa87d10bbe) (w 0x90c3e587d307ea 0xdec3e9441586d6 0xc7c0bd837286f7 0x2f5c1bd87bd0062)) (q (w 0x1c2434184150e66 0x1f4c1fa87d10bbe 0x51a1bdc2430f96 0x4bc17989f70156) (w 0x17643de8bd3020e 0x694501834110da 0x1f1c247837b0f7e 0x226404081551322)))) (q (q (q (w 0x177c38386c10dfa 0x1f2c3e983f50fa2 0x2ae25f80818486 0x1f4c0a3c55f1621) (w 0x10dc02b809482ab 0x1c1c34983c90796 0x98c13687d10bca 0x2fec3e981fb0bd2)) (q (w 0x25629a83ab0a6e 0x1bfc30e88b90479 0x1d442ef80c50e12 0x2540188bab091e) (w 0x6f40198a8315de 0x145428b8395005a 0x1f4c04084af02aa 0x13fc5fd80ab0f8e))) (q (q (w 0x123c55640338bb2 0x12042218468812b 0x177c37f88b91622 0x2543a880c50fa6) (w 0x2ac3e38081095e 0x55601985d50b82 0x178c3848671125d 0xcc2ea81550f7a)) (q (w 0x176427f853703ba 0xd7c3de40338fa6 0xcc2bc8b1d02ab 0x30dc3a841fb8fa6) (w 0x18d40fd8095047b 0x12bc2f18b1d0e12 0x2ac3e387d30102 0x17542e080330af2))))) (q (q (q (q (w 0x164410f81d8812b 0x13c420b8c2f0b46 0x8f4247819909de 0x178c58e87090c6a) (w 0x20425789750ede 0x2ac3e387d309fe 0xce04a80330af2 0xce019803103f5)) (q (w 0xc5c41c82cd0389 0x137c32c85670c8a 0xc2c26284cb1886 0x140c3e087cd182a) (w 0x1c2430e85410fa2 0x1bf444c86ff1102 0x20401887d30bce 0x159c58840958066))) (q (q (w 0x118c05a82d68157 0xa9c2db8947061e 0x1f4c2f386ff1172 0x1ecc32841d98baa) (w 0xf40f386490362 0x7620d8c2e305ca 0x1be420681b10552 0x1f043e68c15163a)) (q (w 0x1f4429080810a06 0x220438486710a82 0x179c37e88990dfe 0x2543de87d30066) (w 0xce04a87bd06be 0x131458887c10acd 0x20426587d30102 0x15ec14485f6812b)))) (q (q (q (w 0x7661ac81b18f96 0x1bc437e88990ed9 0xd840d841e78e0a 0x25601981d9012a) (w 0x1f4c0d8c3611639 0x76601987cb0b0e 0xed40fdc3eb0691 0x2a0432986570c1a)) (q (w 0x63436a80b90186 0xdb41c887331442 0x12bc3e087cd0f7e 0x1c2431a86830fa2) (w 0x1d442ef86ff1102 0x2c7405c8c12831b 0x10241da80a3041a 0x232c24983cd079e))) (q (q (w 0x10fc2228a110e66 0x63416282ed084a 0x12bc28187cd0ea2 0x18d40ec86ff0102) (w 0x177c38386930e12 0x1f2c04a87d10fa6 0x6642cb40a38066 0x123c19c84f1128e)) (q (w 0x1f4c04084af0146 0x189a051c0950fa2 0x6c08b86111822 0x2fa41e78453028a) (w 0x2a4c1cb842f0f12 0x2c441da823904ea 0x12cc25e89470d0a 0x1b0434986ff1172)))))) (q (q (q (q (q (w 0x19d200dc5df0e0e 0xfac22983cf076a 0x15b423484611522 0x220445c8b1107da) (w 0x177c38386930dfe 0x45e1ba86530dc2 0xff20a2c3150646 0x5144a3418d86a6)) (q (w 0x1f1c05185ff0f7e 0x1f443e981d90036 0x140c3e087cd012a 0x6e01987cb0102) (w 0xce26284cb07a1 0x13243e240958cae 0x1f2a00dc0810036 0x1654238849107be))) (q (q (w 0x2062af85030f9a 0x552051c3df0b25 0x1f4405187cb0062 0xe541cb841d0102) (w 0x118c23485b308a2 0xc6445c86d91132 0x251c37f86fd0656 0x1f043e68b110bc6)) (q (w 0x1dbc4ba85d50a06 0x75c03740818fa6 0x69439a813515fe 0x25d4187859705a6) (w 0x2bac24780b50ede 0x1f4c01f87c50102 0x1ef2037c7d3128e 0x251c18f83ff03aa)))) (q (q (q (w 0x133c1b587c10f9a 0x2d4c58287d3091e 0x128c50884cf091e 0x206037801b094a) (w 0x1f12051c03f0fa5 0xe8a040c0a30102 0x1e943e087cd0062 0x28e3e9836b0ea2)) (q (w 0x5163e983f30ea1 0x2d43eb803504e9 0x161c58e41558f9a 0x12320eac3470caa) (w 0x7662ee845b0212 0x1a5c01a878b04e9 0x75c45681d503b2 0x1f340a28b0105a6))) (q (q (w 0xfc3e284cf0f82 0x22e40aa888114e6 0x28c3e585df0dfe 0x1d441b587a50fa6) (w 0x12942518a110802 0x219c34b40a38036 0xeec58082d303ae 0xfc3e285d50146)) (q (w 0x177c37f88b902aa 0x1d441b587a50fa6 0x128c50884010102 0x20600d806f094a) (w 0x22e42ea81550fa9 0x28e3e985e30dfe 0x71422883970821 0x12042318469004a))))) (q (q (q (q (w 0x9637f88b9018a 0x233c17481df13c9 0xbf453140ef81de 0x3bc3c58677065a) (w 0x28c3de84590606 0x140c3e087cd004a 0x251c11c830f0286 0x1c2431a86711622)) (q (w 0x1f4c2f186ff1172 0x1fec15c86e88147 0x6b2077c7510f7e 0x194c5d487cb0b5a) (w 0x1f043e6827503fa 0x51645c84010a06 0xf6491803d1125 0x3bc18b814506be))) (q (q (w 0x2d4c58286150f7a 0x19c40518751091e 0x8e438486ff099e 0x178c3e28b11061e) (w 0x67c3e9803f128e 0x284420080810f7e 0x6c03784a50946 0xfdc0a7401b85f6)) (q (w 0x9d2037c4a9005a 0xd345c0408183fa 0x3be4ab82da8147 0x1bfa0a2c57b14ad) (w 0xb6a0a7c5e112e2 0x6c4c94155816a 0x6b600d87c905f2 0x1f4a0eac1bd0a1d)))) (q (q (q (w 0xe8437f41ad835a 0x6c3e487d30bce 0x27a44f58a1083b3 0x2cf4161894683bf) (w 0x11a2106c5e70dfe 0xf4432388c90046 0x143c565820d1536 0x22e443986d90d26)) (q (w 0x179c37f86fd0e0e 0x1f043e684fb0fa6 0x76400d87c90736 0x741db8ae4841b) (w 0x191c34388c90002 0x2f4422883d10ca2 0x100c57240018b66 0x123c0ab4239879e))) (q (q (w 0x70c1d287510332 0x411c8057003a 0x16cc5e8850b046e 0xe6c23587c10f9a) (w 0xa3c3e3801b0f92 0x1bfc43988b903b2 0x1f4c2f387070d26 0x1f241cd8461041a)) (q (w 0x179c37f88b90036 0x30d43e940018fa6 0x27b40ef40018002 0x67c0d687d10bfe) (w 0x11a20e1c28f0f8e 0xd7c3de82dd018a 0x11e423d8a030682 0x1f241cd87ad095e))))))) (q (q (q (q (q (q (w 0x6b43e885ff0036 0x179c37f88b9033e 0x70c24787510fa6 0xa3c3e380010f7e) (w 0xe4421286cc83b3 0xb1450884cd0d4e 0x17fc00d87c90736 0x1c1c34981ad0fa2)) (q (w 0x123c3a887d30bce 0x1f1c00087bf0386 0x1d120d6c1d9051e 0x15a428280c50802) (w 0xbe411184691422 0x1d440ec81ad0946 0x1bfc45c81c3091e 0x43df87d30bce))) (q (q (w 0x1f241cd87c10f9a 0x7e414787c70036 0x1bfc4b887e28003 0x6c3e481ad8bce) (w 0x63e980010ede 0x1c3200dc92906f1 0x73416941c3899a 0x77e1cd875e83b3)) (q (w 0x19a444c8b9f1245 0x2e5c3ab41f986ba 0x8de3ef8000841b 0x9340e5c1cb0001) (w 0x5f60be872a8473 0x29ac11ec32f0ed1 0x151c00042438ec6 0x2c742bc85a904c7)))) (q (q (q (w 0x1e842ff82990ae2 0x1d741a083630e9e 0xc5c2f742438486 0x305437c88d704db) (w 0x132c26288811132 0x177c50186ff0dfa 0x1d8c53582430ece 0x1d3c3d081b3045a)) (q (w 0x1f8a121c7690682 0x1d3c46c874b176e 0xa262ef86ff1102 0x1da414482d10ecd) (w 0x8f43ae428f8ebe 0x1d8c5358243051e 0x10e41cd803a847b 0x22bc34486a104f2))) (q (q (w 0x1a6432886830d26 0x131438487070ad2 0x178458e8b110996 0x29ac1cf803f1406) (w 0x1d5c1a085210ec6 0x284231403b847a 0x260424a86f70566 0xc7c18a88b90ca6)) (q (w 0x1bf42c385690ad6 0x2c7458889470dfe 0x1d8427d8a030bc2 0xd043b18a6b0076) (w 0xee11e875705be 0x45a050cc350061 0x17dc2c38947062a 0x1a0c440889907fa))))) (q (q (q (q (w 0x178c38486ff0dfa 0x2843b0876314d6 0x1d5c1a0803b0ebe 0xb3c3af403b847a) (w 0x15ec11487610062 0xd0401d8b1d0bc2 0x201dc23d0eae 0x2a7c15040a1904e)) (q (w 0x7c4000411789ae 0xd7447b8be683e3 0x1be03781528487 0x1c2437f861d07b1) (w 0x2fb213cc5e302a7 0x2147c48f034a 0x1cbc41e429980d6 0x123c5e6883c8543))) (q (q (w 0xb165fb80008567 0x452166c5450001 0x177c37f8881133e 0x4560568833107a) (w 0x216dc7e31091 0xb6c41f41cd839a 0x86610c800085b7 0xc3c176c9471091)) (q (w 0x35c16d81d705a6 0x7660ec800083af 0x216dc7e3107d 0x45406b81d7051e) (w 0x17fc58088d083af 0x1e444178001060e 0xb5a147c48f034a 0xae416d85d51602)))) (q (q (q (w 0x75c14786c9019e 0x71c00042f9822a 0xbee2ea82da838f 0x75c14782f91091) (w 0x18c00041d7822a 0x25217cc133051f 0x30740f383190656 0x177c21b89471872)) (q (w 0x1cfc4218a6b0af6 0x256424896d0342 0x14fc17ec1f30001 0xefc24f85cd083e) (w 0x25442085d909ea 0xafc16d4095820a 0xafe2ec83bf093e 0x974440878908cd))) (q (q (w 0x280c37f83190656 0x1f8c2ef89471872 0x12bc4218489089a 0x1fca12ec105090a) (w 0x12bc12e85dd16c2 0x21244b68095090a 0x2264606425d820a 0x1bf41af83190656)) (q (w 0x177c3f9894707d6 0x9741d5805310d2 0x25442382bf1082 0x21244b6810514d6) (w 0x1b4a04ac11503ae 0x97616981bd0736 0x20fc0e7c1cf0001 0x2c04169825d057f)))))) (q (q (q (q (q (w 0xb5a12ec8491082 0x21a16bc5bf0b9e 0x1541de853f04e6 0x68458082d705fa) (w 0x4a412e85d9077e 0x21240828095024a 0x20fa02ac11503ae 0x414983dd040e)) (q (w 0x2c041bb85df0dfe 0x752043c849001e 0xadc41f82d50736 0x24a4115409587ba) (w 0xbec37f8873012a 0x212416f800f0bbe 0xef45d140958002 0x2f243dd820f0a7e))) (q (q (w 0x24b446141a183e6 0x2d40d081d5837a 0x18c01b812b107e 0x21042ec83bf0002) (w 0x21240438105012a 0x2d449682be806f 0x18e0de828f0256 0x1bfc0318a0b0001)) (q (w 0x41401b82650bbe 0x1e6a01bc849010e 0x4ac05a81d505f6 0x21a40d98047107e) (w 0x41400780370fe6 0x75c02a80871092 0xde4248b01022a 0xe0202acb610ee5)))) (q (q (q (w 0xbe2031c5ff0522 0x41401b81a5091e 0x1eaa01bc11503ae 0xae416c40878916) (w 0x1f8c34d4095819e 0x68653584e2822b 0x157442941b3806e 0x1e1c2bb87fe83ab)) (q (w 0xe6c160872083af 0x1f64429819b10fe 0x66a0f9c0d50d96 0x6cc0f987870aee) (w 0x1e343a44037806e 0x6ce08387a68337 0x7ce0808105105d 0x201bc0370001))) (q (q (w 0x7b40004207841e 0x76606b81d883db 0xda107c6230de9 0xfc42440378152) (w 0x2be057800084bb 0x9ce252843f1781 0x111a10ac2150001 0x22e43608a2f006a)) (q (w 0x227439087270f0e 0x12fc430835f10fe 0xdc0068037016a 0xa4e20684e48523) (w 0x20ba145c28b08e5 0x5dc3a5419b8336 0x5c400b42b982e2 0x11ca15fc0d7019e))))) (q (q (q (q (w 0xb5e24782c182e2 0x5ec00b80650e59 0x2bfc09a80ff02e2 0xb0216dc16b025e) (w 0xafc06d89df10d2 0x36e0b582d705b6 0x5ec39e803f0e91 0x4bc247806b057f)) (q (w 0x40b580db01aa 0xf8401f870c80d7 0xa8c08883d507b6 0x41c1b581131496) (w 0x66a088c0ff0206 0xb1a0cdc16b02f6 0x19415f42a3807e 0x3fc091819b0546))) (q (q (w 0x19603581070206 0x4440838b9710ed 0x3540b580650256 0x4d407082b301b6) (w 0x36c06a80650256 0x5fc364406582d6 0x2c60bf80b080d7 0x5c40bf828b0f8d)) (q (w 0x3fc03580b1020e 0x2035c0650206 0xa6409540db8596 0x5fc058877b01aa) (w 0x5ac032806b02e2 0xcf43f1875e80cb 0xb74084810b0d8e 0x1d6c2ee82b50076)))) (q (q (q (w 0x5dc032836b041a 0xec06d881e8077 0xad40bb820d0eb6 0xee0a1806506d6) (w 0x28d2035c2b501b5 0x201dc03b00ca 0xec15c40b183de 0x1fe430c403b80ca)) (q (w 0x1c1c36087090c6a 0xe9a032c7ff0bbe 0x1a7206dc38d0376 0xfdc1878017139a) (w 0x374475832904f2 0x1bfc01683a7018a 0x44c06d85e30baa 0x213a06dc82f072a))) (q (q (w 0x17fc0d28a1515de 0x1d3c5258087091e 0xe340db830701b6 0x36e1d4830704c6) (w 0xc1a06ec2130001 0xfc435b40ff84c6 0x55206dc38d01b6 0x22e448b8469061e)) (q (w 0x3144b080868207 0x185c08184690abe 0x6e42ef86ff1172 0x65c016806e810f) (w 0x31434e80170e9e 0xc3c18f8329016a 0x1bfc45c891708d2 0xc1c04385df0baa)))))))) (q (q (q (q (q (q (w 0x20bc06d8a83072a 0x7da016c38d0752 0x2e0c3ac406f8b1a 0x36e2568538810f) (w 0x1982081c177123d 0x154c45741118b0e 0x5562a88a928247 0x17b20b8c0c90381)) (q (w 0xc7c133419b8b06 0x6e6119827a836f 0x20ddc2950001 0xa6c00041c18392) (w 0x7be14e80008393 0x20fbc5430001 0xa34000420d853e 0x1a603480008427))) (q (q (w 0x2033c0670001 0x7a400042098412 0x7ae0f5800083d3 0x20e8c1d10001) (w 0x85c00042118422 0x1ec43d489b28003 0x8ce1a68296842f 0x99e2ea81cf0a35)) (q (w 0x25d436488d9002d 0xc1c1c18695065e 0xd4c35c80178d3a 0xb407f826706be) (w 0x54c00b42798726 0x99c1c78bbf0d8e 0x5e1c9802d01fe 0x224c36380e11779)))) (q (q (q (w 0x12bc00b86b91686 0x9e45438a030d92 0xe3c2f087090ce2 0xe4c01680ff04ce) (w 0x3fe0f78000802f 0x14ea0a9c0e311e9 0x5c417427983e2 0x9ee180833e802f)) (q (w 0xe4c08a826304cd 0x24f208ac307005a 0x88c48b82678586 0xa2e34d88c31172) (w 0x1ada13cc5db04f1 0x51c28c428d807e 0xb400b81b5105e 0x24f200bc30704c6))) (q (q (w 0x11a2016c8b9018a 0x22e406284810a12 0x5c14541478dfe 0xc7c4c34017905e) (w 0xa2e2af847c836b 0xa3641780170519 0x1c7c143ca69050d 0x20bc1468114852b)) (q (w 0xa5e0ce8a32822b 0xa7603b829b841a 0x8340f882cd01b9 0xa8e27e8114853f) (w 0x1a415142b38052 0xae62ee8c048547 0xafe0dd82130455 0x9960f4826505dd))))) (q (q (q (q (w 0xa3c1048b850229 0xec41f3420980d2 0x133c0e142c1907a 0xf0402886f28387) (w 0x16c2028c2790f42 0x15bc0f785ff04c6 0x15f449c42c3887e 0x1c3c43c84c28597)) (q (w 0x26c021809685af 0xaa424a86f68087 0x1040f284090ace 0x26c4296852b04aa) (w 0x226436c857b111a 0x1062a88317064e 0xaaa0f2c0230389 0x876320821d062e))) (q (q (w 0x45212ac1d10421 0x18544fb8365019a 0x2f4c5298af68557 0xb6e08385dd05de) (w 0xbe644980e113ed 0x42e058810b05dd 0x4ca17dc31b16e9 0x5842fc42fd8532)) (q (w 0xb220afc14902be 0x2ca156c0b7055a 0x83410c40b3827a 0x12bc0ee89ba827b) (w 0x1b6444c89b111f2 0xaec15f42c98af6 0x2ff2181c2b90002 0x7c415143078832)))) (q (q (q (w 0x86451482148637 0xbd411d8000865b 0xb34000423b85de 0xc5c190400183e2) (w 0x7c40fb87308643 0x8ee11d82148673 0xd1e1a885870bed 0x229c2fa83df18b5)) (q (w 0xd4627d89810bee 0x26f42b581bf0a19 0x8620dfc3270ad6 0x7ac023822b038e) (w 0x271c1838baa83d7 0x1a409482a3022a 0x7b42de4129851e 0x73c28c42a3859a))) (q (q (w 0x6941c0430784c6 0xcc60cf833086b3 0x4520f5c1eb0421 0x2e00a80110016) (w 0x6944f489ed04e6 0x7b403787a28023 0xcc427f82cd0b1a 0x1a4146401583de)) (q (w 0x7b615e806f851e 0x1963f980650ea9 0x85a12ec25d1061 0x85e535834b01d6) (w 0x864139c0690229 0x217c199821303d6 0x175404a826301aa 0x5dc10b41eb839e)))))) (q (q (q (q (q (w 0x85e1c58bac8427 0x2fd2109c8550425 0x5e083801700de 0x32a146c1971215) (w 0x12d409d4333807e 0x3ba09dc16702ca 0x146428b83950b9e 0x6640ab40ef8baa)) (q (w 0x1c24341821282af 0x24007811482cb 0x14c19640098026 0x72459a400f842a) (w 0x14e0a7874a8027 0x1d320b3c14f0ef5 0x12c29b853b077e 0x41c18d823a8097))) (q (q (w 0x7dc27f84d103e2 0x1cdc02f8c0a8427 0x1d9c4c4875e86c7 0x25141fc813e86db) (w 0x73c2ea85170a36 0xb6209fc4ff03ee 0xa8c4a2822b056e 0x13fc0fa81cf0baa)) (q (w 0x17aa0fac2cd0012 0x220445c8a9b139e 0xdee3dd894486f3 0x1d5208bcbe9022d) (w 0xb721c0c7ed006e 0xdc3af42dd820e 0x17c00143839012 0xc4e36b83128007)))) (q (q (q (w 0x17430889530e15 0x29fc53c80e901c6 0x1c2430e8683045e 0x98c06e40e98bce) (w 0x74410c40dd839e 0x1c640018a7a845f 0x3a437d80c1016e 0x1f6c37f82511102)) (q (w 0x5dc18f85e3185a 0xc0c27e806e81d3 0x4aa128c2cd03e2 0x98c0ed4303820e) (w 0xbcc15e80168717 0x17ea00bc5dd0216 0x5f2048c35d0122 0x1d5c3aa823d0026))) (q (q (w 0x260461288d682fb 0x1a043178240871b 0x3d430642418cfe 0x946004825081eb) (w 0x23a21c7c6291539 0x1a641c780e30ea6 0x1a0431786c1153e 0x64418f8b870cfe)) (q (w 0xaae08382aa81c7 0x8d20d1c1a305f9 0x2e8c12a42358c86 0x13f429b83b9022a) (w 0x13fc0f8827909a2 0xe744ee42558bba 0x9560fb825484f3 0x7ca17ec00911b1))))) (q (q (q (q (w 0x17fc008438f80d2 0x25c44ca4011891e 0x1e1c424818510ca 0x95c09d41858ed2) (w 0x18dc329835b05d2 0x17c408f826d11ea 0x19c431a863d1102 0xbdc36286bd016e)) (q (w 0x3ac1548433126e 0x50c432882d10c2 0x6143b481790ed2 0x1c0c42d413b9092) (w 0x214a0c2c17910ca 0x219412a84bf1876 0x4ec3ff818502f2 0x2caa09dc8490ed2))) (q (q (w 0xc9c32941858cca 0x21f43b44257862e 0x70412642e99092 0xaf4043811500fe) (w 0x42c17782f303d2 0x4640708c090bba 0xc3c2af86c50c6a 0x12fc551888509b2)) (q (w 0x2c5c21a817903de 0x3024009407f8e92 0xc3c03f8087897e 0x23203fc1791546) (w 0x188412b80210106 0x2c5c21a818f11d2 0x1d240bc882d10c2 0x1894043807f0182)))) (q (q (q (w 0x221c18786c50c6a 0x12fc0bc8aa30f26 0x4ec0e982e90ffe 0x1c4a010c8490ed2) (w 0x89c316407f86a6 0x1af456a8b868107 0xc7c48b811b0cfa 0x18ca043c1910106)) (q (w 0x2914071869902c6 0x20c26b8be90932 0x1c6408f408d8322 0xdcc58d834f0006) (w 0x1af43418881170e 0x30405b808d0d8a 0x218418f8083010e 0x21244098191105a))) (q (w 0x1da4010813b0b2a 0x11441cb81548043 0x220423184690bd6 0x57c59740839172) (w 0x2364ba8786810f 0x11a412b839d0469 0x18ac47288b903f2 0x2de06281850c5a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1085494516071661704),(1,277318517883936931956115259401),(4,163),(5,14631420108),(6,869278848775536693),(7,8560325187529149284488),(8,8892344071654615523481),(9,869299194304897169),(10,5192893615457678886769623303471261),(11,532371647621374206332428795957),(13,9445602263833681199277),(15,4169441595549536411673),(16,1008924524232507445),(18,933438829845096646747355447321),(22,229254952820761),(24,127008962437172),(25,1837526928459399234),(27,12953264180),(28,1080949682677350421),(29,100609676443681),(30,1396149973036736519),(31,991319),(32,1022572628625982353051662917685),(33,7674638256168252833927),(36,131406002446473),(37,74357498236005668642996367),(38,1396146124410331163),(40,4706091024657542326580500145471650),(41,702645112874115096),(42,819740902209339420),(48,77379554359460933263442077),(49,8892344059559652221088),(50,123157517369398),(51,9731907717),(52,10268778629),(53,118209782014004),(55,84122438541365),(61,72845344589573134576918664),(62,7584145509),(63,6510092320),(64,119998431860146513969061894),(65,126034649215900450522759188),(67,7748583703164273418965254452486164),(68,495449291633590327),(70,10469965877),(72,14093857459549747191855),(73,292760365736050696),(74,1098968479300739124),(79,508963387104223285),(80,125906699345972),(81,11806353092076122857501),(82,8892402629996791210129),(83,1040449723704950919),(84,87),(85,36574175412870042740015150),(86,1031441972680376372),(87,9076667382909312974900),(88,12282290311),(89,7748474770410060284051),(91,10367547605964542091289),(101,1013427576855535702),(103,84122639949876),(104,86321663205428),(106,86321931657268),(107,84122639835188),(108,86321663090740),(109,72544072572557683256926340),(110,8892362064610836152372),(111,702643465285042229),(114,1396149973036507155),(115,1540282755445891091),(116,36574138591432892221923353),(119,102767402575407291007533108),(120,56826646987983072070380302455355416580),(122,14647012062338903752708),(123,1788117074863382532),(125,14094960851357212065870),(127,1085495066498482312),(129,1441187618577842201),(133,118210252169351),(134,1080950232232017972),(135,1261037034668236817),(136,56631627276335),(138,9798992004),(139,871541827770093120966097207328),(145,277332120254960645426268094510),(148,8486470648442398122121),(158,1085495064552153224),(159,131956899356724),(162,1720437186975506487),(163,1697916989680820249),(166,66522399842326),(167,8120606749),(169,1787965337627713545),(171,8302007697010741805108),(178,113949744545944340477173785),(179,1008892086558916661),(180,47525620721578902731620965680362438670),(183,5760466794301891623963564903137297),(184,454917441991360517),(190,465512910717969940316732792856),(193,1842008535035191302),(198,208928684646445),(201,702640713217089569),(205,4169464120146420842554),(208,991329),(209,1013428673683046545),(212,85769960464434),(213,218259904036963),(214,8120999965),(215,213861857525859),(216,8121073711),(217,9076766458802043297844),(218,35737819324448),(219,4169256928722689630228),(220,18112881625602677411431079099828224049),(221,16174686381),(223,55531914305581),(225,1013432526134935672),(226,1315106069726666756),(227,11611185204),(228,12953460881),(229,15369347237),(230,11074052148),(231,15369281588),(232,15369281669),(234,15301804145),(235,100066028093537),(236,103364361756724),(237,1026915284114505781),(239,125354526679064),(240,2150190453584585946951140925186069),(242,1315106069726666773),(243,207265525792815),(244,12282355879),(245,8892362056913650917428),(246,824257148368265269),(247,16174817457),(248,15503646887),(249,968358042658701432),(250,1108018014988312628),(251,15638257893),(252,227052842557487),(253,123324453671185329353703468),(254,1787965339506745350),(255,25636380731),(256,1035927981531652233),(257,34155954870293304623767584),(258,47834259308609),(259,96768164659336),(260,9076847523593859547273),(261,7261870235288784176542525006733350),(262,16174686353),(263,3023121),(264,127555161342116),(265,9076838541687533265049),(266,127554490237064),(267,108209708004933901375422470),(268,127555161325704),(270,118788325448923261138485292),(272,47833118375968),(273,27985223716),(274,105565801275548),(276,25300574261),(277,102266259734690),(279,1044961019443609733),(281,96718530158654020435501081),(283,125906363514932),(284,8707894630471481794700),(285,9076843019995104592008),(286,869299743725125656),(287,3691421725),(288,1445713761012301849),(289,14905514205390574116917),(290,869298643609600052),(293,15906668685),(296,8892371093251708624949),(297,1261038133911388167),(298,1080990919531618487),(299,1783483730649063470),(301,128461577598983638876569647),(302,15034138720),(304,51680737927193),(305,16175145189),(306,100617193644182),(307,1531279402737246245),(308,74357793388417197140197542),(309,1153027619224346784),(310,25501851701),(312,1044962119425319062),(313,84122438541446),(314,1531282152656896006),(316,180325275869189),(317,860291444220592181),(320,423372453524709398),(323,115456548321283046751174672),(324,596755108134174070147155533848),(325,15905792060),(326,7969862720892540354693),(327,10268778631),(328,869278850722234465),(329,33854018585813373099032620),(330,7748821336878629104809317027422224),(331,72846082459334432886194312),(332,10268844169),(333,8892344039765556953224),(334,8892344039765556920453),(335,8892371075658247446664),(336,1035945570093375582),(337,1108018014988288175),(338,1080969476504428688),(341,7969961814378463600793),(342,1387137824704372755),(344,544969643463712806),(345,7932924201697455186054),(346,12282388532),(347,12550823988),(348,968374537145335961),(351,132503634845858),(352,12618536782715201241113),(353,1085493419378843841),(354,130857387729079),(355,824242854582845526),(356,124829560837024840080564327),(357,1657386792527913039),(358,16175145191),(359,25300967525),(360,8121098341),(361,103365100077108),(362,1098981675118133300),(363,209463072710681),(364,1098976176620339252),(365,8486475169636157939865),(366,9076766462650870865972),(368,15237452002731239989271),(371,421967749342159459622661977496996930535428),(374,15033172028),(375,104465886920854),(379,3579028655863706599444),(380,767588112254842187864619802677),(381,11806425149670294986797),(382,1085491218207924381),(383,1878034033922203674),(385,7932924198398115086472),(387,1085497267937902644),(388,16040583289),(389,208914793013293),(390,66524144672785),(393,67133275657331223571131634469447278621),(397,8523364136589280223366),(400,169328750534676),(406,8560325178182092259462),(407,66527567814722),(408,633893309312767016789217656989),(409,123709421002873),(410,106115557072948),(411,7121294479101243351065),(412,127008962560183),(413,851275997957562420),(414,1031422181135917108),(415,851282595698409525),(417,292766415063351318),(418,14019813761033517252636),(419,210013633650735),(420,15054254593584757571628),(424,63477898163842262124171923865874153516),(428,9445746381770938777753),(433,10330996415577991618580),(434,7969961814378463568007),(436,105016045519022),(438,1878133001310896152),(442,1842030526073380910),(444,15385683561692093775963),(445,73753035317170260656955444),(448,819690320177823768),(449,1026875694917255192),(450,5838708761),(453,8892380076810255237173),(454,63472786989191781178536261776373661740),(455,968358042658742392),(463,8120967233),(464,27985223757),(473,188022327492615),(481,12987768894067814449177),(482,7464206541842064321423802859110416),(488,15053020595190753755202),(489,72846340956972236466946222),(491,1585320401457242144),(497,13691822217),(498,4464589483686459007001),(500,229254953050189),(501,8120803398),(503,436893147877081117),(509,124830151204843860328374294),(510,1711543784623816749),(515,25636249679),(517,1022572326136232493918474911748),(519,227056735150159),(521,1261037034399776773),(531,1711561378957606989),(548,210013633912911),(549,53330005368861),(555,196828688343107),(558,8080498149338322731155),(559,7969961822626344386713),(562,135800693096500),(566,8892375605649576943782),(567,508963389251969049),(569,14362574876),(571,6510092341),(575,35737819283485),(577,8120967193),(587,1878052727767580698),(588,23623114831),(589,229254953189421),(590,154485746147360),(592,896314743211597958),(597,8412422444675662381108),(600,436899197472735254),(603,436896997912608790),(609,188022595969049),(616,8560329705974398378119),(621,1585320400517603353),(622,74357239909522245437104278),(627,1711537186748604436),(629,520012603435179790603169360369429984526380),(630,14648255077280829849604),(638,118209782268051),(640,15436906723),(643,1697912591500091417),(648,207265525784624),(652,1062977070777794724),(655,71946493676246669305866396131615981574),(659,126457864577158),(663,3911137627376896696364),(664,22079373332),(665,186922815627289),(677,62129185202201),(679,25501900829),(682,188023401275417),(683,1842008533156143110),(684,62128917241876),(685,25636233287),(686,925797),(689,1603343596529541197),(691,34156176199688194714189870),(697,208920095055925),(703,7248601189),(708,13503521126143398363182),(718,1720577375379226671),(737,210028733259784),(738,1013431426018943096),(740,1261043633482833928),(744,999917878962077875),(746,16443547700),(747,16443539509),(768,1878059323964424198),(770,175926222954521),(772,170427993604121),(774,1787965337157812228),(775,4026966036),(776,1823994134176776196),(777,1842008532686258180),(778,7969961814378463568020),(779,3416172),(782,3547445),(783,56630687752212),(791,3449113),(792,2951785314162053398536),(794,3547417),(796,3547421),(797,3514655),(801,3252517),(805,3252519),(806,30830043577577798159613956),(807,25635856407),(809,1783483730447679532),(810,1819512527466643500),(811,1842030525603495980),(812,14942340130748496445506),(813,53330676457501),(815,292766964819337245),(817,247727118509875222),(818,2531388),(820,3383607),(822,69952773377026010453851045877095014422),(824,3547447),(825,11363649242107861958661),(833,3547457),(838,115466436739907112971763767),(839,3449161),(840,56630687752245),(841,3514697),(844,14610298737421724516418),(852,77380144857964065150337196),(855,1040437078246555702),(857,3449175),(858,3514711),(864,3514721),(868,1008886589873487968),(869,106115556941876),(871,6510215223),(872,3449189),(876,3383655),(877,3449191),(881,14462751817976295047214),(886,66524144902169),(887,210014305050679),(888,3481969),(892,210014304714799),(896,5839003677),(901,51177427936563469212387987540404125700),(904,53330676473909),(910,4362526749),(934,16040190086),(946,186923755429908),(949,8120983572),(950,1720577375378997295),(952,270233571774595084),(955,5838921781),(961,202326246514785),(964,27985068109),(966,7969714099905276977204),(968,7969961801733610037300),(970,66526963277841),(971,544965793629282311),(972,544968543952085012),(974,7896134314484615553175),(976,869299743725289634),(979,1107986125392363572),(983,544968543952085028),(984,175926222913561),(986,207261633257517),(987,5839003673),(989,124807187562548),(999,14362869824),(1005,544971293200973856),(1006,968358592548855860),(1009,8120999988),(1010,604171564736004140367616573464),(1011,9076667379610442629270),(1013,1008889885857587221),(1025,15386372542607636709426),(1035,66524815990813),(1037,85772107948053),(1042,4464621008333893271569),(1045,72846082535909921343668276),(1058,32038895664264827462058000),(1073,1112516666678607924),(1076,968374536339898420),(1078,25636356151),(1079,188022797295638),(1081,3416421),(1082,14362787960),(1084,3383639),(1085,292764214899187720),(1086,53330005368857),(1088,3416445),(1089,122602056548384),(1091,59380138229792),(1092,454916894987231264),(1093,1071984270166614182),(1094,210014305050686),(1095,5838979094),(1096,15237433991081979469849),(1097,1396149973036736534),(1098,47833453879349),(1100,3383679),(1101,62129185734711),(1103,5839003701),(1104,712759),(1105,62129655382064),(1106,62129655570512),(1113,3137889),(1115,77378373745326065200660625),(1116,3416405),(1119,3911083585281550499844),(1120,3449173),(1126,544971293200875552),(1129,1387138925356941332),(1131,262470492037476332793191841836),(1136,35737819152413),(1140,1787965337627713540),(1143,725165861937872960),(1144,1112515566226948150),(1146,1787965337627672585),(1147,66524144902189),(1149,72846562326919316090921136),(1150,15717068780757343856017412),(1153,4362567712),(1155,1396151622304153638),(1156,4362338333),(1157,7969714102104837128325),(1158,3137879),(1163,3416124),(1165,544971293200916497),(1168,262472003526792244406432153644),(1169,1396149973036736550),(1170,85772108496917),(1171,23690199102),(1172,12819284141),(1173,188022595969046),(1174,229254952681492),(1176,66525822763076),(1177,1080989267109191734),(1181,170427993702425),(1183,22817841234),(1186,9003056068993060470933),(1187,991292),(1190,4362510361),(1194,25501999173),(1198,25637150830),(1201,3113197),(1205,9445818439364976550033),(1206,869283249036984348),(1210,434205),(1213,124830151204892793897754711),(1214,369312763308326932),(1215,3025410157021814226952),(1218,19647332181193240051105812),(1220,27985322085),(1222,9076770979996205047831),(1224,193521630584926),(1229,53332622688288),(1231,25502294117),(1234,794689),(1237,25636298817),(1238,262470492037476332793527459884),(1240,210014305050718),(1241,175926223011865),(1243,12886466733),(1249,210014103363639),(1253,968374535333118072),(1255,9003042556540749717573),(1256,47832782577689),(1263,972869339471618183),(1271,208914793406524),(1275,972865490711134341),(1276,105562780213273),(1278,107),(1280,306262368525123592),(1281,8120942654),(1284,32040297616812779986280454),(1292,131956831281231),(1306,83570937307169),(1309,66524815949856),(1310,819740898450972726),(1311,1035913683047817277),(1314,193520556793888),(1318,22817759252),(1319,153933775577107),(1320,74357498235990273802297510),(1322,279253415614423060),(1328,210014841978903),(1329,1396149973036711961),(1331,25501851677),(1332,25635987503),(1333,67),(1334,1396146124343336982),(1337,25501900859),(1338,1612345298225651719),(1341,544953148775776264),(1342,1603340847884836932),(1344,175926223003680),(1347,8120967230),(1357,22817759300),(1358,19647332235236435579551764),(1360,1445738495661514760),(1361,6510051360),(1362,8264848494286016135264),(1363,486424498045157408),(1364,14942340134597927993410),(1379,195719848542285),(1380,1396151622304153622),(1387,22817841243),(1389,208914457567285),(1390,16846110911),(1394,180326685523976),(1396,609136020865042665324292497545),(1400,83018967040065),(1405,1612350795918622799),(1407,972865490711117959),(1408,1548409),(1412,77380144830941916288123055),(1416,991340),(1417,1477242804748099601),(1418,53332152950839),(1419,79172890468361),(1422,8121073726),(1427,210013029621815),(1429,1387141674270367764),(1431,1261037034668236822),(1435,279253415413096468),(1443,8302007697010741919892),(1444,170427993727001),(1447,1720437186975244343),(1448,227056735281214),(1453,8120967223),(1454,1387138925356883988),(1455,1878054926186635317),(1456,8120942647),(1458,66528037625918),(1459,66528037625911),(1460,1657386792662081584),(1465,1612349146650828807),(1467,1396151622304178198),(1468,1657386792661819409),(1470,23019241566),(1478,508962289069072444),(1482,609136625549164755797656281223),(1483,8120885313),(1491,1040435979809603750),(1492,56628540252207),(1499,25501802525),(1507,1261043631469543441),(1509,67103352950413652806238343),(1512,195719848542244),(1517,20871757886),(1520,3539004),(1521,9445746381771072995481),(1522,11437373172956055117849),(1524,193520556679200),(1527,1657386792661942317),(1528,188022327492633),(1532,4464621008333423632416),(1535,7584145495),(1537,1387144423049437204),(1542,115456216144786130077171756),(1543,1261037034399776776),(1546,25502294093),(1547,7969961814378463568008),(1550,25300967501),(1562,8120705077),(1564,8121073758),(1569,25636511791),(1572,1261025489527685125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695146 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38e1ce853104f1 0x2d2426586010cd5 0x218405b825304c2 0x2de3b4855d018a) (w 0x118c2f585b30081 0x18b431588b91102 0x14aa020c63517c2 0x5742d98119078e)) (q (w 0x26c4231846902c6 0x1b6444c88c10bee 0x47e2bd870f0e2a 0x9f42cf820f011d) (w 0x23a4310825700ea 0x5d421b811901c6 0x20b44308749162e 0x1e411c4075818a))) (q (q (w 0x1d40e480130f42 0x17ac187855f0aca 0x10408f830b0bde 0x1ffc12a885b0af6) (w 0x20b42ae8853016e 0x314046814310ca 0x10600487691026 0xcea03ac0090455)) (q (w 0x24122408d8012 0x2de00488b6811f 0x1e82030c00900c1 0x2441540e38012) (w 0x4ee00481ea823f 0x52028c00900a1 0x2419840158012 0x57600482be82ab)))) (q (q (q (w 0x6a2004c009015d 0x183412b40af8552 0x7e407282530ce6 0x1a9433886350c3a) (w 0xaa41cd84690d5a 0x20a0afc0c50c1e 0x98433581638996 0x20b4430815f1692)) (q (w 0x31430783270b2a 0x183c187837d0682 0x17fc057819f018a 0x204c02081ef0042) (w 0x5b4043415f8ed2 0x18e431a8769017a 0x17bc38788990e36 0x1ffc17e87870652))) (q (q (w 0x84409804102be 0x25c3a680a48043 0x38c12382490086 0x11140d380b706fe) (w 0x253401040418bfe 0x22640a240218ed2 0x8416f800c8087 0x10cc0b983ee810f)) (q (w 0x25e43288490f0e 0x1ffa052c2c90dd5 0x22341a082db06be 0x216c2f7870f1132) (w 0x81a05bc021091e 0x5bc0ee87490392 0x384063802f05d6 0x36c03489f7026a))))) (q (q (q (q (w 0x21b437c84af0996 0x20b443082a906be 0x18e433881a5091e 0x17bc38788990e36) (w 0x34010832910ca 0x204c1948865016e 0xc7432f402f8042 0x1e1c04b802f016f)) (q (w 0x15ec052859e826b 0x10dc017828310b6 0x123c08381a30e92 0x4d43ff88650042) (w 0x1ffa052c787012e 0x81a05bc02f016e 0xa941df81310942 0xbd422f813580de))) (q (q (w 0x7c40d184fd05de 0x2942ec80b7020e 0xbc1b58021091e 0x2232017c787012e) (w 0x1e1a04bc89906a6 0x21c3ff88490896 0x24a413d40a59026 0x6940f7837f06b2)) (q (w 0x29401780b78bfe 0x204c04388130042 0x29638e8786810f 0x196c4244145810e) (w 0x30320afc787010e 0x1c40398353026e 0x18e444c81490296 0x20b42f7871b0e1e)))) (q (q (q (w 0x31c3a48187063a 0x216c04381a30f0e 0x123c0a287ff020e 0x1ffa039c02102be) (w 0x1cc01080af04a2 0x12fc044402f805e 0x21942bd88490866 0x204c010800d10b6)) (q (w 0x5fc25f820280e7 0x2194219885b00e6 0x33403740739092 0xa32043c133025e) (w 0x21c08081f300de 0x112445984988113 0x4ac03b81f2815f 0x10d43a482990136))) (q (q (w 0x3414886cf084a 0x8401781ef032e 0xbc0cb808880ef 0x1dc40940898042) (w 0x2124039847700ef 0x226044881280e7 0x22204dc0f901e9 0x123c15587ff013e)) (q (w 0xbc01080730332 0x300a04fc85b10ca 0x4b405a831f0cca 0x840178199091e) (w 0x1d2414c829d03e6 0xaac3ff81b502f6 0x8424781990112 0x1cc04f80c7805e)))))) (q (q (q (q (q (w 0x226247808880e7 0x219421986cf0019 0x269442480211026 0x1c4403b409f9092) (w 0x27c12887ff1092 0x2642039c0730042 0x305446b4077924e 0xb9204fc88104da)) (q (w 0x1c6c338851f01f2 0xc7c1a582a90bde 0x123c15587ff105a 0x1cc010802f0332) (w 0x840448072819b 0x226c0ad8b768113 0x2ec38d80cd0ce2 0x21940db81b50bde))) (q (q (w 0x123c15587ff0696 0x1cc01780210332 0x1cc0638089063e 0x14641e983e28043) (w 0x6ec2b881cb0432 0x80410c402f843e 0x163c02840738422 0x7c41348537043e)) (q (w 0x14627f81f70bb6 0x1d2458b81810231 0x31e5ed8be48113 0x2f94066c0510ffd) (w 0x3b420940f58be6 0x1c6c31a84c901e2 0x103c430882d10f2 0x20f43b485ef0e1e)))) (q (q (q (w 0x166a078c8650042 0x10c42b2881301ea 0x3d6010883d10ca 0x1443ff80f307f5) (w 0x3d407cc83d03ee 0x1c3c38d86711026 0x842f787170de2 0x158c5f840f590a6)) (q (w 0x1da442d80f101ea 0x1c54368870f10f2 0x8441e88650bde 0x26b42c180c681e3) (w 0xc9c18b84c71242 0x95c5be84ec818f 0x26b41ae84130b02 0x31c07c82810c56))) (q (q (w 0x20b402887ff01e6 0x204c432883d10c2 0x214c193802110b6 0x13aa063c0f10ed2) (w 0x1c5c44c840f0de2 0x31c2b0899f0e1e 0x219441e8861105a 0x3c419383170042)) (q (w 0x20f426480f8818f 0x17ac387885b0042 0x3d63b488650aca 0x228c2ce8b131089) (w 0x1bc407a88530732 0x1c5438b88990d1e 0x159421885eb0e1e 0x204c4328861018e))))) (q (q (q (q (w 0x3c419383170ed2 0x8416b883c818f 0x1ac4401825681e3 0x3cc140892b06ba) (w 0x33422a84c10552 0x3c44cf85ef10a6 0x204c432876910c2 0x8441e80c710b6)) (q (w 0x845ff883c818f 0x20f444f8865018e 0xb3452840c78042 0x552066c5db03e2) (w 0x14ca078c5ff1612 0x216c16086b11172 0x8441e84bb0ed2 0x1da443e87fe81e7))) (q (q (w 0x13b448680fa81eb 0x196434c80c10dce 0x18ac35d84270232 0x25ec25b84b10e1e) (w 0x3d40f8800100ae 0x218441681ef059a 0x3b440980c70b2a 0x148425d876902f2)) (q (w 0x306010883d01e6 0x3ce01086911079 0x22431588790aa9 0xbf40208787017a) (w 0x3b442d80f30ffe 0x21243b48021107a 0x31c40981ef0182 0x86c12f81688113)))) (q (q (q (w 0x3dc31b86e50b12 0x104c26180e70bfa 0x18ac31d86b50e52 0xeb4448866f0ce2) (w 0x2254331835f1692 0x2e5205ec4c901da 0x844014806d008a 0x176c0f880010082)) (q (w 0x148416680bd0ffe 0x8441e81ef0112 0x212406385950ed2 0x882014c8130182) (w 0xc7c010883d146a 0x228400640298052 0x360148021107a 0x8ea022c8a11079))) (q (q (w 0xb340f882f503da 0x8443a40898bb6 0x214c1d58338817b 0x13245c682050542) (w 0x20f418f844f017a 0x219400688130042 0x3410288128183 0x22442d83b1089e)) (q (w 0x20f401480bd0182 0x344098af10042 0x36010883d089e 0x32010c0350229) (w 0x95402840298dda 0x1462ec88f0806b 0x48408d81530ca5 0x2f630e86350642))))))) (q (q (q (q (q (q (w 0x22643848c43018a 0x1bfc440830b0dfa 0x306535800d0bbe 0x197414285110049) (w 0x1c2430e8989043a 0x177c37f88810616 0x22640ba8c43001a 0x177c0608a6b0dfa)) (q (w 0x27f40608177001a 0x30601f800c804b 0x31e3bf810f0e85 0xe6c28381470a15) (w 0x21cc3fe803510a2 0x2d2400685e30dfe 0x178c384867110b2 0x181440840e7801a))) (q (q (w 0x178c384868301ce 0x280a073c00d004a 0x2042079c15902b6 0x3cc08e40e981d2) (w 0x161c53040f38242 0x341948b2f0e16 0xd040b18a0281eb 0xb4307830f0026)) (q (w 0x17c3a380f50f0a 0x139c079805b00ba 0x187431a885d1052 0x226437f88810e12) (w 0x31400685df0dfa 0x9442e882901d2 0xdb2009c00d01ce 0x2822012c755006a)))) (q (q (q (w 0xd7c158803d04da 0x2204012830b03f2 0x1c2437f86fd0ce2 0x1d8c3b3800d0bbe) (w 0x242012c0130ec2 0x1bf444c8bf902b6 0xdba016c00d0bbe 0x282418882ff009a)) (q (w 0x2b2417d803d005a 0x1bfc1548907069a 0x177c38486710d06 0x30d43ab402d801a) (w 0x960068013004a 0x223460e830b0a5d 0x22043b18a6b1362 0x177c37e88990dfe))) (q (q (w 0x940098767001a 0x160452688d68027 0xc8432b80331872 0x6844204025801a) (w 0x173c0534035801a 0x3fc10882b309a2 0x1360f882cd03de 0x32048c4130815)) (q (w 0xa43f980a78906 0x134114880681cf 0x39c05388411062 0x29e00685e30026) (w 0x34065c0cb1009 0x16bc18480f081cf 0x11141b140e98bfe 0x3144ba877301d2))))) (q (q (q (q (w 0x178c384863503de 0x1fb2078c2cd001a 0xa43fb80f10452 0x29c00685e30026) (w 0x13402080c681e3 0x76a020c1ef05fa 0x26403c804b09fe 0x67414e8297053e)) (q (w 0x17c39c8445041a 0x1abc23685dd00ae 0x482025c2cd05be 0x1dd40258c0f0c9e) (w 0x10440580c512ea 0x1c2431a801301ce 0x342f186fd1132 0x1a0c30280f1014e))) (q (q (w 0x10600685e30e12 0x1bf407684c90121 0x342f187090c6a 0x2c7414985f88097) (w 0x2fc41c4804a8123 0x342f186fd10f2 0x10600985950082 0x12fc5228be90719)) (q (w 0x3032025c44902f2 0xddc27d8ac70682 0x190c18782ad038a 0x1954329870b0c22) (w 0xc8437e889910e6 0x187437f888109ce 0x18d4079805d00b6 0x29e00685df0e12)))) (q (q (q (w 0x2f2063c5870361 0x187427380a702d6 0x177c37f88810e12 0x29e0f7800d018e) (w 0x192c0538387042d 0x31c079865300b6 0x187431a832109ce 0x1b6437f88810e12)) (q (w 0x27f400685df0dfa 0x10400980c50052 0x1bf444c804a8053 0x203440087070d82) (w 0x1bfc44084e70642 0x342ef87090c3a 0x2c24983508097 0x71404284fb158e))) (q (q (w 0xab403d8099022a 0x834222829d013a 0x27e432188f50eea 0x15c02e816b02da) (w 0x31c07980bd0ca6 0xc84273804b100e 0x21cc384861d0c6a 0x226436c86ff1102)) (q (w 0x203400685df0dfa 0x4c01480c51002 0x1962014c94d0082 0x2fa45228aa907ae) (w 0xdf41a080908083 0xc8402981f9033e 0x16540d0875d0bfe 0x1d543cc830f03de)))))) (q (q (q (q (q (w 0x1bf444c87090c3a 0x1d6c3ab804d0bc2 0x3400980290ec2 0x16e47b800c8097) (w 0x1d5c02687550096 0xa43ad87610026 0x1760c580408097 0x12e0068c350095)) (q (w 0xd041e7801503bd 0x17fc014803d00b2 0x90c49140158026 0x1cac00a864d0c22) (w 0x3240748425088a 0x68440d87eb0176 0xb343b18a6b03f2 0x1bf43aa81ef0096))) (q (q (w 0x1c1c34987090ce2 0x1d6c3ab804d0bc2 0x3400980290ec2 0x1ddc00ac00d186a) (w 0x334024888a8097 0x7c411e8001174e 0x1d5c0f782cd0eaa 0xa43b0846b0096)) (q (w 0x545cb80150026 0x2d6c0064001801a 0xf42c28080802b 0x67c1be8341163a) (w 0x2cac329874b061e 0x1d8c535832116ba 0x187433880291752 0x178437f88b90e12)))) (q (q (q (w 0x12600985ff001a 0xb9c1da8a7503f5 0x195c05d80c903fa 0x29ac00985950ca6) (w 0x19c40148ba90ec6 0x1b6437f88810e12 0x12e00685e10dfa 0xc5c17f816105c9)) (q (w 0x1240258357164e 0x1d5c0f780150eba 0x19c415480130052 0x1bf444c86ff0e12) (w 0x5600680010bc2 0xd8408b8b0102f9 0x2edc3a581ff150e 0x2204014876314d6))) (q (q (w 0x1b0437e88990dfe 0x12600685df0e0e 0x1243ae82fd00a5 0x1d5c3aa8013001a) (w 0x3461a80150052 0x42415e87e6802b 0x13ec0df40498bba 0xac14585188097)) (q (w 0x1d7c13181d10432 0x42c02481150096 0xc9c02d8755047a 0x4009875703de) (w 0x8b4014800d0eb6 0x22040c64001802a 0x178438486ff0d06 0xfc00680150002))))) (q (q (q (q (w 0x7943cc4001801a 0x32009c00d0f5e 0x15a453e4015902e 0x7bc47d402992aa) (w 0x115c29789b08057 0x220436c88990616 0x178437f86fd183a 0x12e006859516ca)) (q (w 0x106c41d879d0111 0x176c16283390426 0x30d400640538002 0x2f8c1b4835880b3) (w 0x1b8a040c1ef0bfe 0x2162fb821d0996 0x22640fc835f10da 0x23dc38486fd0c3a))) (q (q (w 0x20402c880d0bc6 0x400685d90546 0x1bc14681148103 0x2260438101020a) (w 0x974048c0590195 0x4405b4099801a 0x224a04ec00104a2 0x123c1af886d131a)) (q (w 0x113449f40a78002 0x19c445c8899014e 0x178438486ff0dfa 0x176404e88090fda) (w 0x164000800d04a2 0xd9418d8c16816f 0x36c33882f88177 0x2d842f084af0e12)))) (q (q (q (w 0x69405d87fd06be 0x3405b80591022 0x2de04c8001091e 0x202c008814f0efd) (w 0x3405b885900b2 0x24c205bc0990002 0x17da05ec55b080e 0xe6c05e89ad0246)) (q (w 0x23dc0fc83a115ae 0x1bfc45c884314d6 0x1fcc2ef86fd1132 0x211c006884104a2) (w 0x26405b883f0002 0x158456d80ca8133 0x1a448540b7801a 0x21e0008087058e))) (q (q (w 0x4ac10380d303b5 0xaf41b3806f04ca 0xbbc17a89b70576 0x220405b40bd8002) (w 0x3412e85e10dfe 0xbba05bc0991066 0x68c15c845f026a 0x123c0f8810709fa)) (q (w 0x69405d40c58002 0x2ee000848f018a 0x165405d89890fe9 0x31600685e10dfe) (w 0x95c44980190135 0x12bc4f7835f01b6 0x25d43c080550efa 0x2ec000848f14d6)))))))) (q (q (q (q (q (q (q (w 0x220438486710b2a 0x178437e81f90dfe 0xb3c4044019801a 0x31400c81990112) (w 0x342f08001091e 0x6604c80b700b2 0x212c2b08b110019 0x20fa00cc0990032)) (q (w 0x3404c801905a2 0x246048800c8033 0x140c40880810fd9 0x2145b0408189fe) (w 0x1bf430e889903f2 0x3402d85e10e12 0x21743fe808586be 0x14c02c8081013a))) (q (q (w 0x14e04880190a06 0xd64180802f067d 0x7bc2ff81a506fe 0x16440582630022) (w 0x24400c800110b2 0x1e74138401180a6 0xb1419c82690b1e 0x7dc00085db03e2)) (q (w 0x20dc016405389fe 0x165441a80530fe2 0xb607380190022 0x6940a780890ee5) (w 0x4247800d0fda 0x18fc12b801280a7 0x11345af81af0356 0x19c437f880d014e)))) (q (q (q (w 0x7e43da88990e12 0x4e00685e10dfa 0x27a040c0890001 0x1e0402a84c50996) (w 0x4c0d289750102 0x123c53587b503f2 0x1bfc37e85d90002 0x165405d80530bc2)) (q (w 0x642818059001a 0x37a008c02d0022 0x185460b89f715d2 0x2043fb8051020e) (w 0x8fc000848f034a 0x202c0d280810efe 0xb4247801100b2 0x140c04240118002))) (q (q (w 0x176410987f31086 0x4400c825d1082 0xf40c140138002 0x21b41af80250066) (w 0x29ac02d8c1503f2 0x1c2430e86711086 0x226437f88811172 0x4c00685df0dfa)) (q (w 0x21042ec82130fe6 0x400c801104ba 0x4e006803f0023 0x21a00cc1970101) (w 0x4a012c001032e 0x4e00685210342 0x972016c1890081 0x29ac02c80cb065e))))) (q (q (q (q (w 0xce00680c1106e 0x145a020c1a10019 0x157c40481bd04c6 0x5c446985bb0b8e) (w 0x26c0fe80a70bd6 0x17bc5af8257089a 0xf42fb88110a4a 0xd7c02582e51246)) (q (w 0x1c2430e867114d6 0x22042b986fd1132 0xcc2f082a90dfe 0x1fb4403800d1752) (w 0x11ac020801100b2 0x64000403d8066 0x32423440198066 0x95c606809b12aa))) (q (q (w 0xb942a985ef062e 0x22e4535835f163a 0x96c44c86ff1102 0x19c415486fd0db2) (w 0x16c2f087050e12 0xcc2358011001a 0x53c3b9404b8082 0x1043f9848f0032)) (q (w 0xcc000803d0096 0x26dc1c54019801a 0x211c01ec2070476 0x209413b80b10216) (w 0xd4c39f80d3154a 0x6640ca81311476 0x21c0b5812911de 0x1774006801308d6)))) (q (q (q (w 0xcc0008019020e 0x98c05e404b8082 0xc0c55280b10476 0x400c81070bba) (w 0xf408540518066 0x41c2ee80050162 0x1601980010032 0x2cc17981e906cd)) (q (w 0x177415e845b09fa 0x14e131822e807b 0x20fc27d826717a1 0x1401e86c900a6) (w 0x49451d87db04ee 0x64083805102d6 0x201c1a9846b0022 0x22e40208001091e))) (q (q (w 0x12c2ef86ff10e6 0xf2002c00d0066 0x64083806f024e 0x211a028c0330002) (w 0xd4c028800516a2 0x123c2ef88070dfa 0x44000800d0096 0x16019846b0082)) (q (w 0x3440388170ef5 0x5448d872c8023 0x41c0d1800d06a6 0x5600080190066) (w 0x12e006814f0ee9 0x17740098ae900dd 0xcc0008019020e 0x4400a804a80a3)))))) (q (q (q (q (q (w 0x442478041000a 0x1040198001000a 0x11ac0128166800b 0x1400c8033001a) (w 0x14460b40118082 0x640198001034a 0x20fa008c011000a 0x81c13181bd125a)) (q (w 0x2d455280b10476 0x41c2ee81970606 0x175c2e9401583de 0x11740178add0a02) (w 0x49c10482bd08b6 0x5c00a80e300de 0x17740a7896d0ef6 0x6840028019020e))) (q (q (w 0x177c37f8001091e 0x3400980330022 0x65c4ae8016802b 0x211c083857b1132) (w 0x177c37e8035002a 0x68400280190026 0xcc008848f001a 0x340d081670002)) (q (w 0x40198011091e 0x1bf444c85c28003 0xf12002c7070d26 0x270c5f78655005a) (w 0x1bf444c857b03ce 0x1c1437887070d82 0x2b43ad400d8866 0x1eec28b40118002)))) (q (q (q (w 0x1932009c30f0abe 0x310c62480e50f2e 0x3ac1af816d0c12 0x1c2431a867114d6) (w 0x562ef86fd1132 0x15c58b820d01b9 0x220c24640178002 0xb6418789450b9a)) (q (w 0x5740c982b705aa 0x41410c800f041a 0x218c0fa85d5051e 0x409d8263039e) (w 0x454034832c8033 0x218c0fa8019004b 0x98c0e785d5012a 0x4c4a340198002))) (q (q (w 0x175400c87691622 0x40088263039e 0x661cf87688027 0x28c02e83131199) (w 0x1a0c42c87850316 0x1bf436c87090ce2 0xd342ef87070d82 0x35458082d2805b)) (q (w 0x2d3c016402f8002 0x29ac4a38a3d147e 0x1bc43c186fd1132 0xb601785df0e0a) (w 0x1bc453981b916d1 0x1c8439284b31102 0x2bc2bd888d00ee 0xd3421988a50aca))))) (q (q (q (q (w 0x21843ff886510b6 0x29ac281813f005a 0x640008013039e 0xa3c09e87388027) (w 0x2543ba80250f2a 0x7d42ea80370276 0x413181cf10c6 0xc3c02387e48033)) (q (w 0x7bc4a382190422 0x73c2ea80190eae 0x9d200cc00104c6 0x2d406b80cf0042) (w 0xdc40240218002 0x2232016c0010eb6 0x202c3b6800d068a 0x2204219880d027e))) (q (q (w 0x1bc437e88990dfe 0x440885df0e0a 0x401b838114d6 0x1bf2006c0130032) (w 0x4fc2ef87610086 0x4c00c87670702 0x204a006c001001a 0x3400cc769006e)) (q (w 0xfc006c0010026 0x3458a87fe8027 0x4c00c400d8026 0x192006c001001a) (w 0x2d6c269800d0226 0x22044b180ee8027 0xb4a00cc0011172 0x29b446b402f86f6)))) (q (q (q (w 0x18ac24e8a810cd2 0xf0c1208a4506e2 0x136c20280eb0696 0x21840c88be909ae) (w 0x6618780188067 0xcc35e8035922e 0x44328263039e 0x1754365802e8067)) (q (w 0x1060008263039e 0x219402080331025 0x42ea802e8067 0x10e2ab8274805f) (w 0x1ffc0068a6b0065 0xce00981d70026 0x114421685670c2d 0xbdc1ad83550c5a))) (q (q (w 0x3ac52a811b12fa 0xb4c05a804b82f2 0x12a028c0010d96 0x44c0e78051124a) (w 0x4430801f1026 0x3400987ff0066 0x1e3408a400d94d6 0x406a819515fe)) (q (w 0x7e187802e8027 0xb62019c00105a9 0x419a404b8002 0x14e00082d280a3) (w 0x175202ac001019d 0x415a40598002 0x17600082b680b7 0x23a032c0010119))))))) (q (q (q (q (q (q (w 0x43d340698002 0x1de000833c80df 0x1f72040c0010f75 0x43c840858002) (w 0x22600087e2810f 0x12aa046c00111f9 0x408f408f8002 0x26600088628123)) (q (w 0x21a2018c0010061 0x41a2409d8002 0x28e00080d0813f 0x1b2a053c00101a9) (w 0x408640ad8002 0x2c600080d8815f 0x73a059c00108c9 0x401b40b78002))) (q (q (w 0x2ee00081cc806f 0x71a01dc0010075 0x40d940bd8002 0x25600080948183) (w 0x282062c0010275 0x411b40a18002 0x32600081d8818f 0xc1a066c00102ad)) (q (w 0x403540cf8002 0x26000800880d7 0xe0a068c001027d 0x41c040d38002) (w 0x35e00081f481ab 0x1372000c00105b9 0x277c04c89450b9a 0x854027800f091e)))) (q (q (q (w 0x16404a8025051e 0x187c008400f816e 0xc3c05a82ed001e 0x57402e80330096) (w 0x254012828f0432 0x2dc290800d00b2 0xd437f400f84c6 0x98c3b480b70bbe)) (q (w 0xdd42f7400f801e 0x178437f88810692 0x14a4059820a804b 0x941f587890042) (w 0x12bc2c38a1907fa 0x19c445c88810db2 0x1bf45018b1d0d06 0x17841a687090dfe))) (q (q (w 0x2174290850310ca 0x4405b80371022 0x3c3b38865007e 0x1cc13b847e801f) (w 0xbc06b82250efe 0x2dc13180c50132 0x35a010c00f006e 0x8440580258bb2)) (q (w 0xfc0088037001e 0x12e012885a805f 0xdc01780211025 0xfc012875a8043) (w 0x3c01087610ed2 0x8406888588043 0x7c2f7400f801e 0x220442380b704c6))))) (q (q (q (q (w 0x212400685e30dfe 0x154c119401f801a 0x178c3848b1d0d06 0x21ea010c34d14d6) (w 0xc8c05c800303c2 0x240c52a81031502 0x2f1a012c34d02ee 0x17ac21c870f05c2)) (q (w 0x184c45f855f0d46 0xe541ce8397019e 0x149400b83cb079a 0x29ac0ee81e30a52) (w 0x5e0078861001a 0x218453583470049 0xd4390800f0042 0x1822017c0b704c6))) (q (q (w 0x3942fb8585002e 0x19a444c868f0c5e 0xd34017867b0cfe 0x12a00bc00f0042) (w 0x5e00780170042 0x3a017c0b10229 0x5c02280358042 0x1cc1378210802f)) (q (w 0x251a015c1ef0056 0x1bfc13180b70032 0x9c03b40198bc6 0x149c03684e90ba2) (w 0xac023826b088a 0x84410c80730386 0x17fc0f782c30a42 0x98c00c88130096)))) (q (q (q (w 0x5c0078113016e 0xd7c59b4027803e 0x11601f80ca8057 0x113c02b816d12fd) (w 0x3f410c8473124a 0x98c0f78041107a 0x1143e78113016e 0x3c00f8017004e)) (q (w 0x5c01a8864802f 0xcc153893a803f 0x28642954027815a 0x94c13a876b0ab6) (w 0x34442c80270072 0x21740898059016e 0x22e438486350ce2 0x1bf444c86d90dfe))) (q (q (w 0x7c40888650bc6 0x2192007c017001e 0xa7200bc83b007e 0x643ff401f80ce) (w 0x2102007c00f0ffa 0x3c2ca80d116ce 0x360068849001a 0x14a00cc34d16c9)) (q (w 0x1a343bf830f014e 0x1a0c44088990a9e 0x178438486ff0dfa 0x9e05b800f0032) (w 0xdc0138b671015 0x2d9c3b04027801e 0x1d22013c00f004e 0x153c5bc87870026)))))) (q (q (q (q (q (w 0x15ec5a8870f0dd6 0x254409885b069a 0x2dc02c8037091e 0x3400780270ed2) (w 0x4e007859501a2 0x9e00786ef10b5 0x179a01acb67001d 0xe601a801302ca)) (q (w 0x1dfc15380ad0065 0x20200ac01514c6 0x1642f78379061e 0xd7c00a40339102) (w 0x19c401a80391016 0x3c02c85e70e12 0x273a00ac013016e 0x2bec16583c909f2))) (q (q (w 0x1a3c02c8429075e 0x1c9437887230db6 0x9e00a8026806b 0x30545b9804307a1) (w 0x22e444080330db6 0x9c3908723006a 0x54430885b0af6 0x4c05b800f14d6)) (q (w 0x4e007859501a2 0x13142288139092d 0x32c1f28010802b 0x34535803f106e) (w 0x4c43a400d8026 0xe3c097400d801a 0x123c0538199019a 0x3c2ca80d08023)))) (q (q (q (w 0x4c04b87f68027 0x3400785df0dfa 0x2234621809e8027 0x9e00788810286) (w 0x30744a3832b0a5d 0x1bf444c888d1362 0x3443fb80270ee6 0x1bfc3fc8a6b0026)) (q (w 0x16542ef86fd1132 0x343ff800d001e 0x2841878902801b 0x842007c00d0076) (w 0x4e0f7806903d2 0x177400489471025 0x3c00680a1061e 0x98c00987ce804f))) (q (q (w 0x3c00680a1016e 0x4e0138017004e 0x2d4016855904b9 0x3c009800d018e) (w 0x251c41e4017804e 0xfc23788488067 0xd42ac8840806b 0xc3c01880170066)) (q (w 0x3406380b50142 0x1e1a009c0270026 0x2b441e876913a2 0x4c3e78333006e) (w 0x3c00680a1061e 0xe7c418400d804e 0x34044883e801f 0xd344cd4013873e))))) (q (q (q (q (w 0x212425f817f0ffe 0x22440440138026 0x4c4098017801a 0xc1405e80748027) (w 0x45402a808500a6 0xec26b40278192 0x12fc2f187070d82 0x6b43bd40318026)) (q (w 0x1ac01380650067 0x1d740608001107e 0x235a01ac00d0bba 0x131418a83a114d2) (w 0x26cc11885f90996 0x206441f83530f62 0x226438486830dfe 0x27f400685e30dfa))) (q (q (w 0x5c0098031006a 0x212401d807e802f 0x4e00980171026 0x4c402800f1079) (w 0x45405d8052801f 0x12408a4013815e 0x5e03580bd0176 0xc619580710ee1)) (q (w 0x235a017c0a3005d 0x16d437f83a10936 0x13142658a63055e 0x22642fb825910da) (w 0x19c4304835f0dfa 0x206441f85e30e12 0x3401b875d1086 0xca01ac00f0342)))) (q (q (q (w 0x2400b8053005e 0xd43f985dd00d6 0x3400781a1107e 0xcc04488328067) (w 0xd7c4cd4033801a 0xdc3b48179097e 0x13442d40359092 0x226418c886506a2)) (q (w 0x15843c380150db2 0x1af435d8aa30ad6 0x222426b8887005e 0x5e425f800900a6) (w 0x1ffc2ee806b002e 0x1da4430882d006a 0x344248853006e 0x2a40078033107a))) (q (q (w 0x21c57f8272801f 0x1df40cc80a7019a 0x34007848f0e3a 0x3441980d30ebe) (w 0x213440e83e48067 0x25aa01ac00d0066 0x5343a0877d066e 0x20242ff80eb061a)) (q (w 0xcc0078851006a 0xce0068853001a 0x40358b01004d 0x1d7c42985dd0182) (w 0x3441980330fea 0x29ec06188e88003 0xc2c286530106 0x28ec5278b1d07fa))))))))) (q (q (q (q (q (q (w 0x18d4426881d06a6 0x1a0c54086ff1102 0xd1c3fa803b0e12 0x42f186fd1132) (w 0x20a001c00d0066 0x17c00280bf0062 0x1df42ef87410dfe 0x24417e816b034e)) (q (w 0x214440e80031012 0x3c00080330fea 0xff41434003801a 0x3841a08bc7119a) (w 0x21340f8809d174e 0x18d4001884b00b6 0x1bf444c86ff1102 0x178c38486831502))) (q (q (w 0x1fd401d88330002 0x2022000c00d0066 0x1fd44288001009a 0xc42588330066) (w 0xfc0068853001a 0x9ca000c00d10a6 0x6640668bcb010e 0x2001c48f014e)) (q (w 0x4405240058112 0xec4844027801e 0x3c00887ff0f0e 0x2d1a018c0270023) (w 0xc43b44033814e 0x1dd2018c005107a 0x12bc0018035835a 0x3c01b835f1406)))) (q (q (q (w 0xe6018802d0002 0x1fb408380330069 0x3c01b848f0072 0xb6018802d0002) (w 0x26c572801d17a1 0xabc17182e50a52 0xa424d83510d32 0x13142658b1d09f6)) (q (w 0x1c24338835f1406 0x1b6437f888110e6 0x1c1c34986fd1132 0x14400d401d8bc2) (w 0xb3400e87608037 0x29ac58e85790d52 0x7bc00d835f0ec6 0x3400785ff05be))) (q (q (w 0xc43ab87670002 0xa2406a401b805a 0xb43b387570036 0x6e0188001001e) (w 0x763b480371025 0x18200dc0310036 0x17fc0cf80ad00c6 0x19b433f402983de)) (q (w 0x4442bf80250ad6 0x3ac1a68a6b0002 0x2a6c46b40258036 0x10ac127827f1172) (w 0x21ec049862d07d2 0x1d2458b8bc70c62 0x28d41a1886114d6 0xb61cd80eb0226))))) (q (q (q (q (w 0x18ac1918899050d 0xc64c2811b153a 0x1d4005814102a1 0x16ac2c6858b00ca) (w 0xa6c03d824b00f2 0x6741068445059a 0x226414a400b801a 0x24c316862b1102)) (q (w 0xd607580010b92 0x92c2e2858b0b55 0xd402b829b0016 0x11141068031016a) (w 0x216c166802d0116 0x4430800f004a 0x44c51a8343069a 0x3400d800501d6))) (q (q (w 0x2c47087868017 0x1400d8113146a 0x1e1c492802a8017 0x204c089800f0052) (w 0x2e002801b0016 0x452012c39b1401 0x1ac01789cb007a 0xdbc550806e8057)) (q (w 0x14c58b830f00ca 0xbc01580bb003e 0xa4035881306a6 0x204c51a800f0bba) (w 0x6c089800f05fa 0x7e002800b0ffe 0x2c5c08989250049 0x24244098091034e)))) (q (q (q (w 0x1ffc00f878702da 0x1400d8001001e 0x1441e400b8016 0x14432400b8016) (w 0x88a005c00b0037 0x21bc1d9808d0046 0x1c8c45c86b30eca 0x132438089ab0e42)) (q (w 0x1da401b88130002 0x6002800b089e 0x1e1a00fc00b0f6e 0x7c4098029070a) (w 0x2c0078001000a 0x36c51f40018036 0x42ca80030192 0x12bc187800f091e))) (q (q (w 0x400c89471406 0x20f2001c027069a 0xc002c83305a2 0x2c42001c00d0002) (w 0x16543ff800b9266 0x1da200cc00d0002 0xc00dc75f05a2 0xe00680010032)) (q (w 0xc9437f89890ef9 0xcc00889470bc2 0x4007848f020e 0x2007c00d05be) (w 0x6a002c00d000a 0x40018005001e 0x2a001c021001a 0xc00680010b2a)))))) (q (q (q (q (w 0x340ea80008007 0x166458840038006 0x41a98a3b163a 0x4a005c0030076) (w 0xc943c3802b000e 0x1ac1a98aa7061e 0x158401d836b0b2a 0x2c006800110a6)) (q (w 0x2c41e40038006 0xb4440440038006 0x1e00680010006 0x131426582af0155) (w 0x19c449d886d1886 0x178c37e88990e12 0x3401b875f0002 0x340038a6b0fea))) (q (q (w 0xc00e40078112 0x3e00688528017 0x1e00080070aba 0x534588819b14c1) (w 0x23c3be801514ce 0x1ac004801700a6 0x2204000881d0bba 0x178c37e88990dfe)) (q (w 0xc40480d3001a 0x46044800d000e 0x14c017854b0f0d 0x1ac40980170012) (w 0xc00785dd0016 0x1400380110002 0xa002c03f0007 0x1e00287ff1142)))) (q (w 0x4002807d10a5 0x223c0014001801a 0xbc41a082f501c2 0x216c2ed805b03e2) (w 0x380050002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h20 h28 h36 h42 h44 h46 h52 h58 h59 h62 h63 h64 h79 h92 h106 h124 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4065,(R u1 Z3 1),(R u1 Z3 1)⟩,Z988,Z1958,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨Z292,Z1197,Z2214,Z3618⟩,⟨Z542,(R u85 Z1475 85),Z2537,Z3860⟩,⟨Z788,(R Z1658 u92 92),(R u63 Z2814 63),Z3955⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4090,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1062 85),(R u101 Z1999 101),Z3375⟩,⟨(R u1 Z414 1),Z1228,(R u101 Z2322 101),Z3690⟩,⟨(R (R Z591 u28 28) u44 44),Z1514,Z2594,Z3882⟩,⟨Z820,(R u42 Z1729 42),(R (R Z2885 u52 52) u64 64),Z3999⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),Z2052,Z3489⟩,⟨Z473,Z1288,(R u63 Z2394 63),Z3762⟩,⟨Z654,Z1553,Z2674,Z3910⟩,⟨Z903,(R Z1813 u100 100),(R u121 Z2933 121),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z172,(R Z4156 u124 124),Z172,Z172⟩,Z1154,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3563⟩,⟨Z512,Z1355,Z2472,Z3817⟩,⟨(R u15 Z737 15),(R u63 (R u15 Z1573 15) 63),(R u62 Z2764 62),Z3933⟩,⟨Z954,(R u101 Z1898 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4071,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1025,(R u37 Z1969 37),Z3318⟩,⟨(R (R Z352 u69 69) u79 79),Z1213,Z2220,Z3645⟩,⟨Z554,(R u85 Z1490 85),Z2560,Z3864⟩,⟨Z792,(R u37 (R u1 Z1677 1) 37),Z2829,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4095,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u36 Z2017 36),Z3415⟩,⟨(R u65 Z437 65),(R u57 Z1239 57),(R (R Z2378 u106 106) u126 126),Z3710⟩,⟨Z609,(R u62 Z1519 62),Z2613,Z3886⟩,⟨(R Z826 u79 79),(R (R Z1762 u100 100) u106 106),Z2907,Z4003⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4138 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R Z2059 u100 100),Z3500⟩,⟨(R u42 Z479 42),(R (R Z1312 u28 28) u58 58),(R u63 (R u15 Z2401 15) 63),Z3767⟩,⟨(R Z694 u46 46),Z1558,(R (R Z2694 u100 100) u124 124),(R Z3915 u124 124)⟩,⟨Z921,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2937 121),(R Z4026 u20 20)⟩⟩,⟨⟨Z181,(R u85 Z1159 85),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3572⟩,⟨(R u15 Z517 15),(R (R Z1366 u28 28) u59 59),Z2479,Z3825⟩,⟨(R u15 Z750 15),(R (R Z1605 u79 79) u127 127),(R u62 Z2770 62),(R Z3937 u124 124)⟩,⟨Z967,(R u37 Z1906 37),(R (R Z3155 u126 126) u127 127),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4075,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1037 u92 92),Z1983,Z3325⟩,⟨Z400,Z1217,(R (R (R Z2270 u100 100) u106 106) u124 124),Z3656⟩,⟨(R Z564 u79 79),Z1501,(R (R Z2567 u52 52) u58 58),Z3874⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),(R Z2856 u127 127),Z3985⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),(R u36 Z2023 36),Z3436⟩,⟨(R u65 Z447 65),(R u57 Z1251 57),Z2383,Z3718⟩,⟨(R Z615 u92 92),Z1529,(R (R Z2619 u52 52) u59 59),Z3899⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1773 36),Z2911,Z4008⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4144,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),(R u57 (R u42 Z2070 42) 57),Z3519⟩,⟨Z491,Z1334,(R (R Z2432 u79 79) u127 127),Z3778⟩,⟨Z720,(R u63 Z1562 63),(R u37 (R u21 Z2710 21) 37),(R Z3922 u20 20)⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),(R Z4030 u20 20)⟩⟩,⟨⟨Z261,(R u85 Z1170 85),(R (R Z2194 u44 44) u59 59),Z3579⟩,⟨Z521,(R Z1389 u92 92),Z2484,Z3829⟩,⟨(R u15 Z780 15),(R (R Z1631 u28 28) u64 64),Z2792,Z3944⟩,⟨Z971,(R u101 Z1932 101),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z4055⟩⟩⟩,⟨⟨⟨⟨Z35,Z4085,Z35,Z35⟩,(R Z1041 u92 92),(R u101 Z1995 101),Z3333⟩,⟨Z404,Z1223,(R u101 Z2304 101),Z3665⟩,⟨(R Z587 u44 44),(R u62 Z1510 62),Z2590,Z3878⟩,⟨Z816,(R u36 Z1724 36),Z2863,Z3990⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4128,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),Z2035,Z3458⟩,⟨(R u42 Z463 42),(R u121 Z1271 121),(R u63 Z2388 63),Z3756⟩,⟨(R u15 Z622 15),Z1540,Z2643,Z3903⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4012 u124 124)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4150,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1142 21),(R u121 Z2102 121),Z3540⟩,⟨Z502,(R Z1338 u92 92),(R (R Z2460 u44 44) u64 64),Z3784⟩,⟨(R u15 Z730 15),(R u63 (R u15 Z1569 15) 63),(R u101 (R u85 Z2742 85) 101),Z3927⟩,⟨Z930,(R u101 Z1892 101),(R u121 Z3039 121),Z4036⟩⟩,⟨⟨Z287,Z1190,Z2202,Z3613⟩,⟨(R u15 Z529 15),Z1393,Z2488,Z3835⟩,⟨(R u15 Z784 15),(R Z1654 u92 92),Z2806,Z3951⟩,⟨Z982,(R u101 Z1937 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4066,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1016,(R u37 Z1959 37),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨(R u15 Z308 15),Z1202,Z2217,Z3619⟩,⟨Z546,(R u85 Z1482 85),Z2541,Z3861⟩,⟨Z789,Z1659,(R u63 Z2815 63),Z3956⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1064 85),(R u101 Z2000 101),Z3397⟩,⟨(R u1 Z420 1),Z1230,Z2359,Z3696⟩,⟨Z600,(R u62 Z1515 62),Z2606,Z3883⟩,⟨Z821,(R u42 Z1732 42),Z2893,Z4000⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4135,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1108 85),Z2053,Z3491⟩,⟨(R u42 Z474 42),Z1305,(R u15 Z2395 15),Z3763⟩,⟨Z671,Z1554,Z2677,Z3911⟩,⟨(R Z904 u20 20),(R Z1814 u100 100),(R u121 Z2934 121),(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z175,(R Z4157 u124 124),Z175,Z175⟩,(R u85 Z1156 85),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3564⟩,⟨(R u15 Z513 15),(R (R Z1363 u28 28) u59 59),Z2475,Z3820⟩,⟨(R u15 Z743 15),Z1580,Z2765,Z3934⟩,⟨Z956,(R u101 Z1901 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1028,(R u37 Z1970 37),Z3319⟩,⟨Z353,Z1214,Z2221,Z3652⟩,⟨Z558,(R u85 Z1493 85),(R (R Z2562 u52 52) u58 58),Z3866⟩,⟨Z793,(R u37 (R u1 Z1678 1) 37),Z2838,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4096,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2018 36),Z3432⟩,⟨(R u65 Z440 65),(R u57 Z1242 57),(R (R Z2380 u106 106) u126 126),Z3713⟩,⟨(R Z612 u92 92),(R u62 Z1520 62),(R (R Z2615 u52 52) u59 59),Z3895⟩,⟨Z830,Z1765,Z2908,Z4004⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4141,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R Z2060 u100 100),Z3501⟩,⟨Z480,(R Z1313 u58 58),(R u63 (R u15 Z2402 15) 63),Z3769⟩,⟨(R Z697 u46 46),(R u15 Z1559 15),(R (R Z2697 u100 100) u124 124),Z3918⟩,⟨Z922,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2938 121),(R Z4027 u20 20)⟩⟩,⟨⟨Z184,(R u85 Z1166 85),Z2170,Z3574⟩,⟨(R u15 Z518 15),(R Z1367 u59 59),Z2480,Z3826⟩,⟨Z777,Z1606,(R u62 Z2771 62),Z3941⟩,⟨Z968,(R u37 Z1908 37),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z4047 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4076 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u101 Z1985 101),Z3327⟩,⟨Z401,Z1219,Z2276,Z3658⟩,⟨Z565,Z1503,Z2580,Z3875⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),(R Z2858 u127 127),Z3986⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u36 Z2028 36),Z3437⟩,⟨Z455,Z1256,(R u63 Z2385 63),Z3719⟩,⟨(R Z616 u92 92),Z1532,Z2630,(R Z3900 u20 20)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1774 36),(R u57 Z2926 57),Z4009⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4145 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R u57 (R u42 Z2074 42) 57),Z3521⟩,⟨Z496,(R Z1335 u92 92),Z2435,Z3780⟩,⟨Z723,(R u63 (R u15 Z1563 15) 63),(R u37 (R u21 Z2716 21) 37),Z3923⟩,⟨Z926,(R u101 Z1889 101),(R u121 Z2945 121),(R (R Z4031 u20 20) u124 124)⟩⟩,⟨⟨Z262,(R u85 Z1171 85),(R (R Z2195 u44 44) u59 59),Z3591⟩,⟨Z522,(R Z1390 u92 92),Z2485,Z3830⟩,⟨(R u15 Z781 15),(R (R Z1632 u28 28) u64 64),Z2798,Z3945⟩,⟨Z972,(R u101 Z1933 101),(R u63 Z3231 63),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),(R u101 Z1996 101),Z3335⟩,⟨Z405,Z1225,(R u101 Z2307 101),Z3668⟩,⟨(R (R Z588 u28 28) u44 44),Z1511,Z2591,Z3879⟩,⟨Z817,(R u42 (R u36 Z1726 36) 42),(R (R Z2880 u52 52) u64 64),Z3991⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4129,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),Z2045,Z3465⟩,⟨(R u42 Z469 42),(R u121 Z1274 121),(R u15 Z2389 15),Z3758⟩,⟨(R Z643 u5 5),Z1543,Z2644,Z3905⟩,⟨(R u85 (R u65 Z875 65) 85),Z1809,(R u121 Z2930 121),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4151 u124 124),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1143 21),(R u121 Z2106 121),Z3545⟩,⟨(R Z507 u106 106),Z1339,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3787⟩,⟨(R u15 Z731 15),(R u15 Z1570 15),(R u101 (R u85 Z2745 85) 101),Z3930⟩,⟨Z934,(R u101 Z1894 101),(R u121 Z3040 121),Z4037⟩⟩,⟨⟨Z288,Z1191,Z2203,Z3614⟩,⟨(R u15 Z530 15),(R u21 Z1449 21),(R u57 Z2490 57),Z3854⟩,⟨(R u15 Z785 15),(R Z1655 u92 92),(R u63 Z2811 63),Z3952⟩,⟨Z983,(R u101 Z1938 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4069,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1021,(R u37 Z1960 37),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨Z333,(R Z1203 u20 20),Z2218,Z3620⟩,⟨Z547,(R u85 Z1487 85),Z2548,Z3862⟩,⟨Z790,(R u37 (R u1 Z1666 1) 37),(R u63 Z2823 63),Z3957⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4093,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),Z2011,Z3399⟩,⟨(R u1 Z421 1),Z1232,Z2370,Z3707⟩,⟨Z604,(R u62 Z1516 62),Z2607,Z3884⟩,⟨Z822,Z1757,Z2902,Z4001⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4136,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),Z2057,Z3495⟩,⟨(R u42 Z475 42),(R (R Z1310 u28 28) u58 58),(R u63 (R u15 Z2398 15) 63),Z3764⟩,⟨Z683,(R u15 Z1556 15),Z2680,Z3913⟩,⟨(R Z906 u20 20),(R u36 Z1819 36),(R u121 Z2935 121),(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z178,(R Z4162 u124 124),Z178,Z178⟩,(R u85 Z1157 85),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3566⟩,⟨Z515,(R (R Z1364 u28 28) u59 59),Z2476,Z3821⟩,⟨(R u15 Z745 15),Z1584,(R u62 Z2767 62),Z3935⟩,⟨(R Z957 u20 20),(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4073,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,(R u37 Z1972 37),Z3321⟩,⟨Z375,Z1215,Z2222,Z3653⟩,⟨(R Z559 u79 79),Z1496,(R (R Z2563 u52 52) u58 58),Z3868⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),Z2839,Z3983⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4097 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,Z2019,Z3433⟩,⟨(R u65 Z441 65),(R u57 Z1245 57),(R (R Z2381 u106 106) u126 126),Z3715⟩,⟨Z613,Z1521,(R (R Z2616 u52 52) u59 59),Z3896⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1770 36),Z2909,Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1128,Z2064,Z3505⟩,⟨Z486,(R (R Z1314 u28 28) u58 58),Z2409,Z3774⟩,⟨Z714,(R u63 Z1560 63),(R (R Z2699 u100 100) u124 124),Z3920⟩,⟨Z923,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2942 121),(R Z4028 u20 20)⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1167 85),(R (R Z2191 u44 44) u59 59),Z3575⟩,⟨(R u15 Z519 15),Z1384,Z2482,Z3827⟩,⟨(R u15 Z778 15),(R (R Z1628 u28 28) u64 64),Z2776,Z3942⟩,⟨Z969,(R u37 Z1911 37),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1039 u92 92),(R u101 Z1986 101),Z3328⟩,⟨Z402,Z1221,(R u37 Z2287 37),Z3661⟩,⟨Z566,(R u62 Z1504 62),Z2588,Z3876⟩,⟨Z814,Z1712,Z2859,Z3987⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R u21 Z1081 21),(R u36 Z2029 36),Z3439⟩,⟨Z459,(R u121 Z1265 121),(R u15 Z2386 15),Z3722⟩,⟨(R Z617 u92 92),Z1537,Z2641,Z3901⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1775 36),(R u57 Z2927 57),Z4010⟩⟩,⟨⟨⟨Z139,Z4148,Z139,Z139⟩,(R u21 Z1140 21),(R u57 Z2076 57),Z3524⟩,⟨Z497,(R Z1336 u92 92),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3782⟩,⟨(R u15 Z725 15),(R u15 Z1565 15),(R u37 (R u21 Z2719 21) 37),Z3924⟩,⟨Z927,(R u101 Z1890 101),(R u121 Z2981 121),Z4034⟩⟩,⟨⟨(R Z272 u5 5),Z1180,Z2198,Z3598⟩,⟨(R u15 Z524 15),(R Z1391 u92 92),Z2486,Z3831⟩,⟨(R u15 Z782 15),Z1634,(R Z2803 u126 126),Z3946⟩,⟨Z980,(R u101 Z1934 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4087,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),Z3339⟩,⟨Z406,Z1226,(R u101 Z2311 101),Z3670⟩,⟨(R (R Z589 u28 28) u44 44),Z1512,Z2592,Z3880⟩,⟨Z818,(R u42 (R u36 Z1727 36) 42),(R (R Z2881 u52 52) u64 64),Z3997⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4130 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),Z2046,Z3467⟩,⟨Z471,(R u121 Z1277 121),(R u63 Z2390 63),Z3759⟩,⟨Z650,(R Z1550 u126 126),Z2645,Z3908⟩,⟨Z883,Z1810,(R u121 Z2931 121),(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4154,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1144 21),(R u121 Z2109 121),Z3546⟩,⟨(R Z509 u106 106),(R Z1340 u92 92),Z2468,Z3810⟩,⟨(R u15 Z734 15),(R u63 Z1571 63),(R u101 (R u85 Z2746 85) 101),Z3931⟩,⟨Z936,(R u101 Z1895 101),(R u121 Z3041 121),Z4040⟩⟩,⟨⟨Z289,Z1192,Z2205,Z3615⟩,⟨(R u15 Z531 15),(R u21 Z1452 21),Z2511,Z3858⟩,⟨(R u15 Z786 15),Z1656,Z2812,Z3953⟩,⟨Z984,(R u101 Z1939 101),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1022,(R u37 Z1961 37),Z3317⟩,⟨(R (R Z350 u69 69) u79 79),(R Z1205 u20 20),Z2219,Z3644⟩,⟨Z548,(R u85 Z1488 85),Z2551,Z3863⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),(R u63 Z2824 63),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4094,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R u36 Z2016 36),Z3412⟩,⟨(R u65 Z434 65),Z1235,(R (R Z2376 u106 106) u126 126),Z3708⟩,⟨Z606,(R u62 Z1518 62),Z2610,Z3885⟩,⟨Z823,(R (R Z1760 u100 100) u106 106),Z2906,Z4002⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R Z2058 u100 100),Z3496⟩,⟨(R u42 Z478 42),(R (R Z1311 u28 28) u58 58),(R u63 Z2399 63),Z3765⟩,⟨Z688,(R u63 Z1557 63),Z2686,Z3914⟩,⟨Z920,(R u36 Z1822 36),(R u121 Z2936 121),(R Z4025 u20 20)⟩⟩,⟨⟨Z179,(R u85 Z1158 85),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3570⟩,⟨Z516,(R (R Z1365 u28 28) u59 59),Z2478,Z3824⟩,⟨(R u15 Z749 15),(R (R Z1603 u79 79) u127 127),(R u62 Z2768 62),Z3936⟩,⟨(R Z959 u20 20),Z1905,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1036 u92 92),(R u37 Z1974 37),Z3322⟩,⟨Z379,Z1216,Z2256,Z3654⟩,⟨(R Z560 u79 79),Z1500,(R (R Z2565 u52 52) u58 58),Z3873⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),Z2851,Z3984⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4098 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u36 Z2022 36),Z3434⟩,⟨(R u65 Z443 65),(R u57 Z1248 57),Z2382,Z3716⟩,⟨(R Z614 u92 92),Z1527,(R (R Z2618 u52 52) u59 59),Z3898⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1771 36),Z2910,Z4007⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4143,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1130 21),(R u57 (R u42 Z2067 42) 57),Z3517⟩,⟨Z488,Z1331,Z2413,Z3776⟩,⟨Z718,(R u15 Z1561 15),Z2700,Z3921⟩,⟨Z924,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2943 121),(R Z4029 u20 20)⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1168 85),(R (R Z2193 u44 44) u59 59),Z3578⟩,⟨Z520,(R Z1388 u92 92),Z2483,Z3828⟩,⟨(R u15 Z779 15),(R (R Z1629 u28 28) u64 64),Z2791,(R Z3943 u20 20)⟩,⟨Z970,(R u37 Z1915 37),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1040 u92 92),(R u101 Z1987 101),Z3331⟩,⟨Z403,Z1222,(R (R Z2299 u46 46) u61 61),Z3663⟩,⟨Z576,(R u62 Z1507 62),Z2589,Z3877⟩,⟨Z815,(R u42 (R u36 Z1723 36) 42),Z2862,Z3988⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4127,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u36 Z2030 36),Z3445⟩,⟨Z462,(R u121 Z1268 121),Z2387,Z3735⟩,⟨(R u15 Z621 15),Z1538,Z2642,Z3902⟩,⟨(R u85 (R u65 Z868 65) 85),Z1791,(R u57 Z2928 57),(R Z4011 u124 124)⟩⟩,⟨⟨⟨Z141,Z4149,Z141,Z141⟩,(R u21 Z1141 21),(R u57 Z2080 57),Z3525⟩,⟨Z499,(R Z1337 u92 92),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3783⟩,⟨(R u15 Z727 15),(R u63 Z1566 63),(R u101 (R u85 Z2736 85) 101),Z3925⟩,⟨Z929,(R u101 Z1891 101),(R (R (R Z2998 u106 106) u124 124) u126 126),Z4035⟩⟩,⟨⟨Z284,Z1182,Z2201,Z3603⟩,⟨(R u15 Z525 15),(R Z1392 u92 92),Z2487,Z3833⟩,⟨(R u15 Z783 15),(R Z1653 u92 92),(R Z2804 u126 126),Z3948⟩,⟨Z981,(R u101 Z1936 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4088,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u101 Z1998 101),Z3341⟩,⟨(R u1 Z408 1),Z1227,(R u101 Z2313 101),Z3680⟩,⟨(R (R Z590 u28 28) u44 44),(R u62 Z1513 62),Z2593,Z3881⟩,⟨Z819,(R u36 Z1728 36),(R (R Z2884 u52 52) u64 64),Z3998⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),Z2051,Z3488⟩,⟨(R u42 Z472 42),(R u121 Z1280 121),(R u63 (R u15 Z2392 15) 63),Z3760⟩,⟨Z651,(R Z1551 u126 126),Z2646,Z3909⟩,⟨Z901,Z1811,(R u121 Z2932 121),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4155,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1145 21),(R u42 Z2126 42),Z3557⟩,⟨(R Z510 u106 106),Z1341,Z2469,Z3816⟩,⟨(R u15 Z736 15),(R u63 (R u15 Z1572 15) 63),Z2753,Z3932⟩,⟨Z953,(R u101 Z1896 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4041⟩⟩,⟨⟨Z290,Z1196,Z2207,Z3616⟩,⟨Z541,(R Z1470 u61 61),(R u121 Z2516 121),Z3859⟩,⟨(R u15 Z787 15),(R Z1657 u92 92),Z2813,Z3954⟩,⟨Z985,(R u101 Z1941 101),Z3310,(R Z4062 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
