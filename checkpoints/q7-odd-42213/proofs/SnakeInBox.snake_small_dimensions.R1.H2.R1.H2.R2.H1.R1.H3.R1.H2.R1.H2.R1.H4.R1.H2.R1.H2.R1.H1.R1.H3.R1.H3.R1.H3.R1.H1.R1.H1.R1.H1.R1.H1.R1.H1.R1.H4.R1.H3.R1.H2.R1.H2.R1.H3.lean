import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2710045 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 59930162520133) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1261021641035644936) (lf 3178773) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1450033) (lf 3473785) (lf 1450033) (lf 1450033)) (node (lf 1153027620096835744) (lf 15033172054) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 11208302727) (lf 1941613) (lf 11208302727) (lf 11208302727)) (node (lf 6509830169) (lf 3506485) (lf 6509830169) (lf 6509830169)) (node (lf 3959873587) (lf 10201251864) (lf 3959873587) (lf 3959873587)) (lf 4765294601)) (node (node (lf 1220629) (lf 1007667) (lf 1220629) (lf 1220629)) (node (lf 417827) (lf 3342667) (lf 417827) (lf 417827)) (node (lf 4362575925) (lf 983075) (lf 4362575925) (lf 4362575925)) (lf 7583965201)) (node (node (lf 1237015) (lf 140753462083774) (lf 1237015) (lf 1237015)) (node (lf 10994736881380318609442) (lf 3342691) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 4228341815) (lf 131953475846196) (lf 4228341815) (lf 4228341815)) (lf 14832853147))) (node (node (node (lf 873787397950718084) (lf 1603336999258325028) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 972865490711134356) (lf 3424537) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106114751783081) (lf 3391869) (lf 106114751783081) (lf 106114751783081)) (node (lf 1614019) (lf 1925206) (lf 1614019) (lf 1614019))) (node (node (lf 1677795335) (lf 110016382146554406048989228) (lf 1677795335) (lf 1677795335)) (node (lf 53328528777233) (lf 3424567) (lf 53328528777233) (lf 53328528777233)) (node (lf 1387141674136125460) (lf 10469425180) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 7315497029)) (node (node (lf 29139004497941) (lf 1666398938913718322) (lf 29139004497941) (lf 29139004497941)) (node (lf 1351717) (lf 3490133) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 12886278208) (lf 4094074909) (lf 4094074909)) (lf 679955)) (node (node (lf 3691192343) (lf 3162371) (lf 3691192343) (lf 3691192343)) (node (lf 4094042157) (lf 3457383) (lf 4094042157) (lf 4094042157)) (node (lf 1581121) (lf 15033172022) (lf 1581121) (lf 1581121)) (lf 6376087639))) (node (node (node (lf 4630683653) (lf 56631493189671) (lf 4630683653) (lf 4630683653)) (node (lf 8117414157133615890572) (lf 3162411) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 132503030833321) (lf 10939924496) (lf 132503030833321) (lf 132503030833321)) (node (lf 565253) (lf 15033368672) (lf 565253) (lf 565253))) (node (node (lf 92919001325701) (lf 16175194287) (lf 92919001325701) (lf 92919001325701)) (node (lf 123705863938201) (lf 3375425) (lf 123705863938201) (lf 123705863938201)) (node (lf 12148048020) (lf 10469965852) (lf 12148048020) (lf 12148048020)) (lf 7449747535)) (node (node (lf 1946329093) (lf 3080313) (lf 1946329093) (lf 1946329093)) (node (lf 125906229469349) (lf 3490135) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138589) (lf 1376363) (lf 106115557138589) (lf 106115557138589)) (lf 22817570836)) (node (node (lf 47832446984211) (lf 3293443) (lf 47832446984211) (lf 47832446984211)) (node (lf 11611185293) (lf 3457393) (lf 11611185293) (lf 11611185293)) (node (lf 1441187619047702576) (lf 12885450816) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1585320401457250336))) (node (node (node (lf 4764803079) (lf 893035) (lf 4764803079) (lf 4764803079)) (node (lf 4362346525) (lf 3244337) (lf 4362346525) (lf 4362346525)) (node (lf 132504104607913) (lf 9664659472) (lf 132504104607913) (lf 132504104607913)) (node (lf 6912860231) (lf 983147) (lf 6912860231) (lf 6912860231))) (node (node (lf 1543675923) (lf 9445818464107209818288) (lf 1543675923) (lf 1543675923)) (node (lf 123708011454617) (lf 3547567) (lf 123708011454617) (lf 123708011454617)) (node (lf 1396146124410372118) (lf 1335350) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 62128917192783)) (node (node (lf 86321931657363) (lf 25502367852) (lf 86321931657363) (lf 86321931657363)) (node (lf 95668720124038) (lf 3440993) (lf 95668720124038) (lf 95668720124038)) (node (lf 4362592315) (lf 12080144436) (lf 4362592315) (lf 4362592315)) (lf 1540282755446259734)) (node (node (lf 10134634630) (lf 3449251) (lf 10134634630) (lf 10134634630)) (node (lf 4228259887) (lf 3375481) (lf 4228259887) (lf 4228259887)) (node (lf 869299194305052832) (lf 12885884992) (lf 869299194305052832) (lf 869299194305052832)) (lf 193520556703776)))) (node (node (node (node (lf 1335429) (lf 59930162274341) (lf 1335429) (lf 1335429)) (node (lf 1261025489527685128) (lf 3326229) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 62126769446959) (lf 3506553) (lf 62126769446959) (lf 62126769446959)) (node (lf 565315) (lf 15301640278) (lf 565315) (lf 565315))) (node (node (lf 11208351879) (lf 7584194661) (lf 11208351879) (lf 11208351879)) (node (lf 4362346513) (lf 3522869) (lf 4362346513) (lf 4362346513)) (node (lf 3691405331) (lf 125354526933016) (lf 3691405331) (lf 3691405331)) (lf 5436383241)) (node (node (lf 1677893651) (lf 811091) (lf 1677893651) (lf 1677893651)) (node (lf 811043) (lf 3375445) (lf 811043) (lf 811043)) (node (lf 4362575917) (lf 1335416) (lf 4362575917) (lf 4362575917)) (lf 62128917192721)) (node (node (lf 1677910035) (lf 17248952545) (lf 1677910035) (lf 1677910035)) (node (lf 1532077) (lf 3391845) (lf 1532077) (lf 1532077)) (node (lf 4228309039) (lf 12080578612) (lf 4228309039) (lf 4228309039)) (lf 1826911))) (node (node (node (lf 1409359877) (lf 129757943210148) (lf 1409359877) (lf 1409359877)) (node (lf 972865490711117960) (lf 3490073) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106114751783057) (lf 3416479) (lf 106114751783057) (lf 106114751783057)) (node (lf 1613893) (lf 16107044950) (lf 1613893) (lf 1613893))) (node (node (lf 1677795333) (lf 1957999) (lf 1677795333) (lf 1677795333)) (node (lf 53328528744465) (lf 3506487) (lf 53328528744465) (lf 53328528744465)) (node (lf 1387137825643986964) (lf 10469687324) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15906480325)) (node (node (lf 1946361877) (lf 3080313) (lf 1946361877) (lf 1946361877)) (node (lf 10773348923200854310916) (lf 3359063) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115557187765) (lf 1376323) (lf 106115557187765) (lf 106115557187765)) (lf 22817685572)) (node (node (lf 5838675991) (lf 3187075) (lf 5838675991) (lf 5838675991)) (node (lf 7315267629) (lf 3539303) (lf 7315267629) (lf 7315267629)) (node (lf 35738356260913) (lf 15301640246) (lf 35738356260913) (lf 35738356260913)) (lf 6376054863))) (node (node (node (lf 4630814725) (lf 1612349146651181126) (lf 4630814725) (lf 4630814725)) (node (lf 6375858209) (lf 3244331) (lf 6375858209) (lf 6375858209)) (node (lf 106114751766673) (lf 13087408144) (lf 106114751766673) (lf 106114751766673)) (node (lf 6778626117) (lf 15301804132) (lf 6778626117) (lf 6778626117))) (node (node (lf 92919001391241) (lf 1974385) (lf 92919001391241) (lf 92919001391241)) (node (lf 106113677893777) (lf 3408193) (lf 106113677893777) (lf 106113677893777)) (node (lf 103366241058964) (lf 1376419) (lf 103366241058964) (lf 103366241058964)) (lf 6375989319)) (node (node (lf 3557007381) (lf 3080313) (lf 3557007381) (lf 3557007381)) (node (lf 1368103) (lf 3318163) (lf 1368103) (lf 1368103)) (node (lf 106115557073053) (lf 1376376) (lf 106115557073053) (lf 106115557073053)) (lf 1540282755446358086)) (node (node (lf 5838659591) (lf 3326211) (lf 5838659591) (lf 5838659591)) (node (lf 12684992653) (lf 3482023) (lf 12684992653) (lf 12684992653)) (node (lf 1441187619047702560) (lf 12885606464) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 193520556818464))) (node (node (node (lf 2617434119) (lf 909419) (lf 2617434119) (lf 2617434119)) (node (lf 6509830173) (lf 3375413) (lf 6509830173) (lf 6509830173)) (node (lf 132504104607889) (lf 11275534360) (lf 132504104607889) (lf 132504104607889)) (node (lf 6912925767) (lf 1925240) (lf 6912925767) (lf 6912925767))) (node (node (lf 3422724115) (lf 9445818464106941382832) (lf 3422724115) (lf 3422724115)) (node (lf 123708011454609) (lf 3375433) (lf 123708011454609) (lf 123708011454609)) (node (lf 1396149973036613654) (lf 704547) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6510223437)) (node (node (lf 99516071190675) (lf 208915397443644) (lf 99516071190675) (lf 99516071190675)) (node (lf 792726454291169416) (lf 3490145) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 35738356211759) (lf 12080300084) (lf 35738356211759) (lf 35738356211759)) (lf 1835225)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 7449468967) (lf 3408249) (lf 7449468967) (lf 7449468967)) (node (lf 1153027620231151776) (lf 704579) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 6913040483)))) (node (node (node (node (lf 1335431) (lf 1603340847750594628) (lf 1335431) (lf 1335431)) (node (lf 1261025489527668744) (lf 3375385) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 62126769446957) (lf 3539321) (lf 62126769446957) (lf 62126769446957)) (node (lf 680003) (lf 835670) (lf 680003) (lf 680003))) (node (node (lf 11208417415) (lf 7584194637) (lf 11208417415) (lf 11208417415)) (node (lf 6509830161) (lf 3359031) (lf 6509830161) (lf 6509830161)) (node (lf 1482805) (lf 10201530392) (lf 1482805) (lf 1482805)) (lf 180325276237832)) (node (node (lf 1946329107) (lf 811059) (lf 1946329107) (lf 1946329107)) (node (lf 1351843) (lf 3391829) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 12080971828) (lf 4362575901) (lf 4362575901)) (lf 712787)) (node (node (lf 30238247673875) (lf 17248952513) (lf 30238247673875) (lf 30238247673875)) (node (lf 1053944579064430754) (lf 3457381) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 12953575611) (lf 12885426230) (lf 12953575611) (lf 12953575611)) (lf 6510338139))) (node (node (node (lf 4630585349) (lf 127558718357668) (lf 4630585349) (lf 4630585349)) (node (lf 119859250946194) (lf 3522841) (lf 119859250946194) (lf 119859250946194)) (node (lf 132504104607919) (lf 3441021) (lf 132504104607919) (lf 132504104607919)) (node (lf 630853) (lf 983126) (lf 630853) (lf 630853))) (node (node (lf 1677860873) (lf 62129856897103) (lf 1677860873) (lf 1677860873)) (node (lf 53330676293657) (lf 3522871) (lf 53330676293657) (lf 53330676293657)) (node (lf 103366241058964) (lf 123155772080156) (lf 103366241058964) (lf 103366241058964)) (lf 5436465223)) (node (node (lf 1677893637) (lf 3080313) (lf 1677893637) (lf 1677893637)) (node (lf 99517413531813) (lf 3408215) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187741) (lf 1376342) (lf 106115557187741) (lf 106115557187741)) (lf 22817685524)) (node (node (lf 30238247673863) (lf 3227907) (lf 30238247673863) (lf 30238247673863)) (node (lf 7315234853) (lf 3244397) (lf 7315234853) (lf 7315234853)) (node (lf 35738356260897) (lf 1925174) (lf 35738356260897) (lf 35738356260897)) (lf 1843297))) (node (node (node (lf 13221666949) (lf 1612345298024710182) (lf 13221666949) (lf 13221666949)) (node (lf 1318945) (lf 3309867) (lf 1318945) (lf 1318945)) (node (lf 132504104607917) (lf 9664380944) (lf 132504104607917) (lf 132504104607917)) (node (lf 112163408068740) (lf 1925222) (lf 112163408068740) (lf 112163408068740))) (node (node (lf 7674638256168252850312) (lf 1657386792662171696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 123708011454621) (lf 3440961) (lf 123708011454621) (lf 123708011454621)) (node (lf 1396149973036711974) (lf 12080930868) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 7449862223)) (node (node (lf 3556941829) (lf 1007707) (lf 3556941829) (lf 3556941829)) (node (lf 56628540203047) (lf 3375457) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564735) (lf 12080037940) (lf 1564735) (lf 1564735)) (lf 1540282755446358038)) (node (node (lf 5838921751) (lf 3350935) (lf 5838921751) (lf 5838921751)) (node (lf 1433647) (lf 3391859) (lf 1433647) (lf 1433647)) (node (lf 1441187619047604256) (lf 123158187999296) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1585320401457250336))) (node (node (node (lf 4764917767) (lf 876643) (lf 4764917767) (lf 4764917767)) (node (lf 2214797329) (lf 3391797) (lf 2214797329) (lf 2214797329)) (node (lf 3691421747) (lf 98966247473176) (lf 3691421747) (lf 3691421747)) (node (lf 5839052807) (lf 16107110512) (lf 5839052807) (lf 5839052807))) (node (node (lf 10134659219) (lf 1007715) (lf 10134659219) (lf 10134659219)) (node (lf 303139) (lf 3244363) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 1335382) (lf 1548349) (lf 1548349)) (lf 7584096337)) (node (node (lf 99516339658901) (lf 25502367804) (lf 99516339658901) (lf 99516339658901)) (node (lf 1044931881915957412) (lf 3514795) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 4362592311) (lf 123157382692916) (lf 4362592311) (lf 4362592311)) (lf 6376087635)) (node (node (lf 18143619768341) (lf 3547567) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 3424633) (lf 12819243183) (lf 12819243183)) (node (lf 9445602264933595480224) (lf 1597526) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 106993846205060452603936802)))) (node (node (node (node (lf 1335443) (lf 1603340847750594596) (lf 1335443) (lf 1335443)) (node (lf 720660063086346376) (lf 3408153) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11216124826914795126800) (lf 3187075) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 811075) (lf 876630) (lf 811075) (lf 811075))) (node (node (lf 1122313) (lf 7584194605) (lf 1122313) (lf 1122313)) (node (lf 6510092321) (lf 3408183) (lf 6510092321) (lf 6510092321)) (node (lf 1387141674136125476) (lf 98966515908636) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 12175328519692063703106)) (node (node (lf 3556941843) (lf 679987) (lf 3556941843) (lf 3556941843)) (node (lf 1368227) (lf 3424597) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 1376310) (lf 4094074925) (lf 4094074925)) (lf 745555)) (node (node (lf 1677910023) (lf 17248821441) (lf 1677910023) (lf 1677910023)) (node (lf 3288703013) (lf 3359079) (lf 3288703013) (lf 3288703013)) (node (lf 12953575599) (lf 704566) (lf 12953575599) (lf 12953575599)) (lf 6510338135))) (node (node (node (lf 2483200005) (lf 129757741613220) (lf 2483200005) (lf 2483200005)) (node (lf 6936696433977169445004) (lf 3178789) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106114751766697) (lf 3383707) (lf 106114751766697) (lf 106114751766697)) (node (lf 827461) (lf 125359358771296) (lf 827461) (lf 827461))) (node (node (lf 92919001325703) (lf 13503521126143666798638) (lf 92919001325703) (lf 92919001325703)) (node (lf 106113677893785) (lf 3350935) (lf 106113677893785) (lf 106113677893785)) (node (lf 12617949348) (lf 125354795368476) (lf 12617949348) (lf 12617949348)) (lf 6376005711)) (node (node (lf 3556974613) (lf 3080313) (lf 3556974613) (lf 3556974613)) (node (lf 125905692598437) (lf 3473751) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557138605) (lf 15033761888) (lf 106115557138605) (lf 106115557138605)) (lf 186922480205844)) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686309) (lf 3244399) (lf 11879686309) (lf 11879686309)) (node (lf 35738221944865) (lf 983094) (lf 35738221944865) (lf 35738221944865)) (lf 193520556818512))) (node (node (node (lf 2617319431) (lf 132506789388457) (lf 2617319431) (lf 2617319431)) (node (lf 2214830105) (lf 3326251) (lf 2214830105) (lf 2214830105)) (node (lf 106114751733905) (lf 125353990062096) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839118407) (lf 983142) (lf 5839118407) (lf 5839118407))) (node (node (lf 7674638256168252833928) (lf 1657386792661942320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106113677861009) (lf 3522881) (lf 106113677861009) (lf 106113677861009)) (node (lf 1396149973036711958) (lf 442403) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 1712209)) (node (node (lf 83417800140907063963435012) (lf 1007675) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 56628540137479) (lf 3408225) (lf 56628540137479) (lf 56628540137479)) (node (lf 35738356244535) (lf 105565196386356) (lf 35738356244535) (lf 35738356244535)) (lf 1540278906820018198)) (node (node (lf 47832446984199) (lf 3416479) (lf 47832446984199) (lf 47832446984199)) (node (lf 3288719399) (lf 3252619) (lf 3288719399) (lf 3288719399)) (node (lf 1441187618913386528) (lf 125357211287616) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1585320401457250336))) (node (node (node (lf 4765048839) (lf 1007723) (lf 4765048839) (lf 4765048839)) (node (lf 4362346521) (lf 3424565) (lf 4362346521) (lf 4362346521)) (node (lf 3557187603) (lf 10200989720) (lf 3557187603) (lf 3557187603)) (lf 5436399685)) (node (node (lf 10403111059) (lf 1007699) (lf 10403111059) (lf 10403111059)) (node (lf 319523) (lf 3293515) (lf 319523) (lf 319523)) (node (lf 4362575931) (lf 15302156388) (lf 4362575931) (lf 4362575931)) (lf 6510223377)) (node (node (lf 99516071190661) (lf 25502253116) (lf 99516071190661) (lf 99516071190661)) (node (lf 1044931881915941000) (lf 3539297) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 4362592303) (lf 125356405981236) (lf 4362592303) (lf 4362592303)) (lf 8255168603)) (node (node (lf 1261025489527685140) (lf 3383707) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16040468655) (lf 3449251) (lf 16040468655) (lf 16040468655)) (node (lf 1153027620231053472) (lf 983107) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1876069)))))
set_option maxRecDepth 65536 in
private def p2710045 : Prog := (q (q (q (q (q (q (q (q (w 0xe7e04c815d02e5 0xe8614482ff05b1 0x3921d1c1c503a9 0xb8a1d2c16502ce) (w 0xc3c16542e38616 0xa9618782a4874f 0x32a1d4c30b0611 0x4134826b051e)) (q (w 0xa3e08e81368197 0x7140e643ab80ea 0x71403a81d6875b 0xec60248128875f) (w 0xb0a1d9c1fb0425 0xaca1dac2cb061e 0xc3c16a43b78616 0x9dc16b81f48773))) (q (q (w 0xba417982ce83eb 0xa6e152829a859f 0x93a174c30b0589 0xb641ddc27905fa) (w 0xee61dc82ca85b3 0xb1216dc2dd05b5 0xbfc16341f583ea 0xef617d824e858f)) (q (w 0xf0616283bf84ee 0x5d41ddc3bb0569 0xf1608780e48787 0x4ac1dfc3bf0539) (w 0xb4c15f412b823a 0xafe07081a7052a 0xa5e0708275052d 0xf1e14e830b05f5)))) (q (q (q (w 0xa721e4c0ef01c9 0x2e41ab429d8616 0x2e41b943cb86ba 0x2bc1ba43cd8702) (w 0xbfc17e40b18162 0xba417d4375856a 0xb9e18782e6879f 0x5fa14ac29501c1)) (q (w 0xbfc186430f8232 0xd601a831487a3 0xaa21dbc3b70611 0xbdc13642a985fe) (w 0x4d217bc0010526 0x9d413943d3823a 0x9d616e82d084e7 0x14c0e642d18556))) (q (q (w 0xf5e0de81f887ab 0x4e21ecc3b704b5 0x9f414642d185a2 0xf6e0c781ca851b) (w 0x732163c2c70619 0xc34164825d047e 0xa7c150827904f6 0x9bc136800084f3)) (q (w 0x9be0c7836a84db 0xab213dc1a904b1 0x9f4151429f84fa 0xa8617b80e084fb) (w 0x38213cc2790251 0x8f410242938526 0xab615e81a68547 0x97a15ec14b01c9))))) (q (q (q (q (w 0x8fc12e42c9876e 0x9dc16283090396 0xbc617982f0858b 0xa1a17bc06900fd) (w 0x9a4000430d85d2 0xb440eb426984d6 0x734186807e84d7 0x9fc16581d685a3)) (q (w 0xa2213fc1cd0586 0x57409d428985fe 0xbfe12381d68597 0x9de13b830904b1) (w 0x9e2184c15d07a5 0x7ba13cc14900a6 0x1040e6430d837a 0xaf60a782bc876f))) (q (q (w 0x72a14dc29b0251 0xb1e0c7825f058e 0xf760eb82430425 0x5fc0bd810b0579) (w 0x60408983a48217 0x7040d2411382f6 0x604077812c834b 0xe8c1da81cc81df)) (q (w 0x5340a980e487bf 0x7140cd827e87c3 0x436086817e84ff 0xbf2172c2f305c9) (w 0xbce125825d07a2 0x92c0ea83a705f1 0xf3c0e642fd838a 0x3f41e443cf8496)))) (q (q (q (w 0x9ce139800081fb 0xada1e4c1c5079d 0x7ec10a42b78572 0xf460e283de8573) (w 0x4560a781150301 0x3620c4c1890329 0x31407e40d9818e 0x65610c822881fb)) (q (w 0x7f2114c21b045d 0x1d416541fd843a 0x2f605e80ca843b 0x382000c2710001) (w 0xb040d340cb8522 0x69e17081fc81c3 0x7f618582f50491 0x32a117c2dd0515))) (q (q (w 0xb4c00040cb860e 0x92615782828003 0x22138c37d0011 0x30c0d340098626) (w 0x69e19e82708187 0x83a004c3110011 0x5da107c25f0442 0x1d409b42718776)) (q (w 0x344098428382ba 0x9341e381288517 0xdd40b94291823a 0xeec1cf42af849e) (w 0x47414d83aa8583 0x514160429b82ba 0xb4e0b3817e8583 0x90c09680c90411)))))) (q (q (q (q (q (w 0xb8c0e881cb0082 0x194136420985d2 0x7960f281f285bb 0x86e10c821b0469) (w 0x19411ac123026d 0x10c031807e80cb 0x734123813685c3 0xa1c14282e9054a)) (q (w 0xb7217ac06900fe 0x87c12d42dd80da 0x87c12c43078432 0xc2e12b825c843f) (w 0x6160c281830395 0x3de07c80f70275 0x97a10fc219043d 0x4fc185431181d2))) (q (q (w 0xc4e00e82148617 0x81c172c2e50601 0x84a103c1fb04a2 0xc4a0dac1b3036a) (w 0xa3418243138036 0xdf6128808306eb 0x94a1e3c1fb0409 0xa8c12d43df86ea)) (q (w 0x4fc0ac817284b7 0x3ae07583108547 0x72a150c1430541 0x6bc0f94311838e) (w 0xbae14f82ea835f 0xb121ecc3d902e5 0x4da104c209027a 0x9621f1c2b1054a)))) (q (q (q (w 0xb240bb425984aa 0x7ca164c143044e 0xb640fc43e585b2 0x1a40ae813685b3) (w 0x6d60da81f687cf 0x4d20d7c1af03f1 0x84a09ac15b01aa 0x6b60da81b1035a)) (q (w 0x94c17d818f0411 0x6d61e081848363 0xbca165c0690595 0x53c07743e9847e) (w 0xef2077c267074a 0xe9c0ea43eb85c6 0x8fc0ea43ed85aa 0xfb61f681f287df))) (q (q (w 0x66611681990425 0x84e08a83a502f5 0x762116c05307a1 0xb3c10a41d98336) (w 0xe9c17383dc859f 0x50c075817687bb 0x7760ee81cc81d7 0xbe21f8c06f03ad)) (q (w 0x47409443f3854a 0xfde146807e87eb 0x5d21fcc0ad00fd 0xe9c1d743fb82ba) (w 0xdfa1fec24f05f2 0xb9410241b5836a 0x3440964205849a 0xb96182824e825b))))) (q (q (q (q (w 0xffe0348155026d 0x5041f1c3e302e5 0x100e01680828803 0x5ca202c0410251) (w 0xfda203c15d013e 0xfde128830500d2 0x8a2204c1e703e5 0x16c098422981f6)) (q (w 0x344097440b81a2 0xf1608483c4881b 0x9ca102c2230409 0x222207c04700aa) (w 0x3b412f408983b6 0xea414e8147024e 0x4e400f81d681db 0xc1417c829f074e))) (q (q (w 0x9d41d1414780ee 0x10461d580750556 0x2121efc3df00fd 0xd021bac24f06ea) (w 0x6ac0c44341849e 0x6ae03a81388313 0x4320a5c14b0819 0x84c08a82bd074a)) (q (w 0x4560508408821b 0x6aa109c0a103ed 0xd0205fc0c1017e 0xcdc05f82a505f2) (w 0x3061df8126817f 0xcea0d5c14104bd 0x61c06140bf817e 0x436132810c8187)))) (q (q (q (w 0xf3a0c3c1050591 0x66c0eb42c98486 0x1c40918138866f 0xba413d81ca8247) (w 0x44150427b8752 0xba40e681cb04ba 0x15a150c0bf0752 0x9a605f82690502)) (q (w 0x2a60df80a905b1 0xcee0f783b90745 0x1bc038807704d1 0xd060a1825c80ef) (w 0x75603581e903a9 0x1ac1dcc09f0105 0x9ce05f8272877f 0x2136c0bf04d9))) (q (q (w 0x2fc14a4001817e 0xa5e05f8296852b 0x32a149c0bf0525 0x2fc15f40cb817e) (w 0xb7605f82dc857f 0xa5205fc0bf081d 0x9cc07044098002 0x4a400780bc881b)) (q (w 0xe4134400f824e 0x103e0c6840c817b 0xeb40e58051008a 0x1160ce8197038a) (w 0xb621d6c07505f9 0xdb20e0c1c1014a 0xe6c1c4819b07fa 0x89c15f436d872a))))))) (q (q (q (q (q (q (w 0xe5605681748713 0xc421cdc02b05b9 0x1f41e44311831e 0x63c10243fd85fa) (w 0x4140b8420583f6 0x7c13944138286 0x105e1338260882b 0x9b213dc1c504f5)) (q (w 0x7405e405580aa 0x10660a2825c817b 0x382179c25505e5 0xc4407041d583aa) (w 0x684040431184e6 0x1ac0e281cf03ae 0xbec1748305051a 0x106e12882f9074e))) (q (q (w 0xd2c0ce827303a9 0x6cc021804d06a2 0x1ac1d181c503ae 0x106c12882f9074e) (w 0xba40e281cb031a 0x10320d9c25105f6 0x7ca0cbc191032e 0x57c14941d58136)) (q (w 0x4405e415982b2 0xba41d381cb03a6 0x92c17e82fb05f2 0x75205ec1b5038a) (w 0x2f4125830305b6 0x6340ce819683ab 0x75c03980be832f 0x7140c6819701c2)))) (q (q (q (w 0x7ac0f480bf808e 0x67403981d68697 0x1c6038823480e7 0xdb405c80ef02f5) (w 0x8d61b683a4833b 0xaf2072c36d01c9 0xdb41f042bd86da 0x3f61b680fc86a3)) (q (w 0x44a085c36d0215 0xdb4077411386da 0x4361b6810c81df 0xaf21b6c36d0789) (w 0x2e40ce817f01fe 0x2e419640ff84ce 0x3fc130419d815e 0xa52196c0ef01ff))) (q (q (w 0x6cc18d43a382b6 0xbec17483da8367 0xd5218dc1c504a2 0x99c07f43a5809e) (w 0x3be199834f01de 0xeda07fc11d028d 0x2e417d80ef05d2 0x3be0e2834f04a2)) (q (w 0x6040a3c14f0469 0x8d40bd433382fe 0xccc084810f057a 0xd3e1da83368667) (w 0x75a191c28b0645 0xc8c0358043032e 0xba41d381cb030a 0x71412582fb05f2))))) (q (q (q (q (w 0xc6c0f480410366 0x6a41c441858792 0x97412f80f504ae 0x72a07ac13d06a2) (w 0xbe417483a70696 0xc740d9c24b05f6 0x95e0c281c5036a 0xc8e1ac81e9032d)) (q (w 0x5ec0c0810f0469 0x72c19183f086b3 0xbec17c82e9074e 0xe94021804f04a2) (w 0xf240e2818504ae 0x78c0f380ee830b 0xd140da834a81df 0xe9c0e681cb01de))) (q (q (w 0x94417d82f905d2 0x4c2077c185038a 0x2e41964257818a 0x62c107432384ce) (w 0xf0417d81cb0752 0x344096813d0496 0xc8c0e281e7071e 0x95e0f1804104ae)) (q (w 0x6d40e281b306c1 0xf2c029819c8367 0x37401780d8833b 0x8d4067832381be) (w 0x4641af8335042e 0x85c191432d82ce 0xd4411a832f019e 0x372191c1670232)))) (q (q (q (w 0x314063833f042e 0x5fc19680530646 0x4640f3819d0302 0x3bc12b81b304ca) (w 0xc9a062c31b030a 0x7ac1d780f5008a 0xe9c12e81df06aa 0x4f417483a9058a)) (q (w 0x92c1ac82fb05f2 0x6d419a835d04ce 0x2fe05f81ca808b 0xbec17c82e9074e) (w 0x7a40f581c50496 0x79c0ce8045036a 0x3bc18d8257018a 0x4f41074045830a))) (q (q (w 0xf22062c0d1025a 0xdc41a54045808a 0x3141ab82f9074e 0x71417481cb0316) (w 0x10412582fb0752 0xc6c022834906ee 0xdb40bf40458792 0x13c18f40c7846a)) (q (w 0x3ac14a40ef86aa 0x3e40b940f58616 0xd5207ac0f504e2 0x640eb40f98356) (w 0x3141b5401984e6 0x4b61208126818b 0x10c0358019077d 0xb0402b4019838a)))))) (q (q (q (q (q (w 0x6418f815d00e2 0x7ac0da80e10492 0xbec17481cb0022 0x494182829f051a) (w 0x92c17c83a7008a 0x72a00cc3c9038a 0x7140eb82e90342 0x660f48018830b)) (q (w 0xd1c06281ff04dd 0x62c1d483c90082 0x92c17d82e90396 0x1c402b419d838a) (w 0x3840ae82c10492 0x32c0ad813a8343 0x15c1348281003e 0x84414b80c280af))) (q (q (w 0x48c0fe815b0402 0x75c02b803b00e2 0xbcc1a0814500ee 0x7ac0d081df04b2) (w 0x114185819d0077 0xc1414f8125036a 0x4417c83a70752 0x92c17d82e90396)) (q (w 0x15e03d83c9038a 0x874038841503ad 0x1c6070815d00ea 0xa0a00cc0570031) (w 0x31402bc27b0482 0x64c0c583a90082 0x1de0e282e90396 0x6403b8057068d)))) (q (q (q (w 0xbec182829f008a 0x8da00cc3c90496 0x3ec1888195033e 0x7c13682a105da) (w 0x20c0b6816f0276 0x9641798341030a 0xd5200fc07103be 0xbe41d381b50696)) (q (w 0xbec17481cb039a 0x1c60e280190496 0x3b40938203001d 0x3fc08e81ab0282) (w 0xea4182827d008e 0xbec17481cb039a 0x1bc00f4077838a 0xc740f5804307e2))) (q (q (w 0xba40e681cb0022 0x1141d4830b038a 0x7c03d803a803f 0xa7c0da807100ee) (w 0xbe41d38305051a 0x72c008830105e2 0xc2c0e282e9039a 0x6412582fb0752)) (q (w 0x15c07c4011808a 0xc1414f80110352 0xbec17481cb0752 0x71402280190496) (w 0x3c07381708023 0x4b412e400f824e 0x7e13383328033 0xd640a68153018d))))) (q (q (q (q (w 0x11605a803b84ce 0xd1c194803b06c9 0x7b419480b10672 0xf941fe81d480af) (w 0xf22038c0110792 0xeb4038812501de 0x25404440718022 0xc0c02082db03e6)) (q (w 0x1840f6824b0792 0x1c6008807105fa 0x4417e806b063d 0x7a03bc011075a) (w 0xce41b283550172 0x1dc1d6834706d2 0x3d2058c01100e2 0x6d402880010132))) (q (q (w 0x7140e681450072 0xadc17d83a905d2 0x73405e824b060a 0x7417d82e900f6) (w 0x92c17c83a703a6 0x2200ec2fd038a 0xcc01883170816 0x1d41b44009805e)) (q (w 0x2c400e80768073 0xe417e401d8022 0x73c08f81968073 0x14617981c50252) (w 0xe603880110071 0x1c60e281970395 0x1dc00e805300ad 0xf2400883ad0072)))) (q (q (q (w 0x14402380708073 0x9f40da814105e6 0x94417d82e9060a 0x94417c83a703a6) (w 0x440e2801d0072 0x56c08183c28023 0x4740a08128803b 0x1460c8840e8073)) (q (w 0x15e021804d04e5 0x92c17d83a9043d 0x12c19240118022 0x29c1f640718662) (w 0xba416b811480ef 0xb3c1f840b1839a 0x1d40f38076817b 0x30e19b839680ef))) (q (q (w 0x7140c78209059a 0x441b780750022 0x7141a783da818b 0xb0c1d380c2818f) (w 0xe4c0e2828b076e 0x32e13f83968187 0xdbc03a80110185 0xc62061c0c50022)) (q (w 0x540c440c5805a 0x56098820d0416 0xd8a076c2250711 0x30e06180ef8022) (w 0xb1a07ac10302e9 0x30c0a08223038a 0xa4a07cc011073a 0x98c07c40fb8206)))))))) (q (q (q (q (q (q (q (w 0x20207cc0110726 0x1cc00740ff8052 0xa9414e82750562 0x57402382a70556) (w 0x4740e2829b0506 0xdbc0a0837f03fe 0x1ce07c80110186 0xe4403bc07706dd)) (q (w 0x1ce0398011038a 0x441c8826706f1 0x6f419d40f980e6 0x9941ce806103ce) (w 0x4407c807306f2 0x254020808880e7 0x7140f383ed07a2 0xc9403980f903da))) (q (q (w 0x1d41b740738022 0x1ce0088073022b 0x1cc0e2804f0161 0x2fa039c0c301f2) (w 0x7ac0f482e904ea 0xeac20882a70556 0x5040e2829b02ba 0xde41bf80c3017f)) (q (w 0x2fa07cc01106de 0x9b40ac40bf86fe 0x1de0e28076823f 0x14e03a80530195) (w 0x2e401d836f0662 0x4401dc3250686 0xf540df81f48197 0x2bc05b83310632)))) (q (q (q (w 0x8b41984123812a 0x59c1b7835100ea 0x79c091818102fe 0xd0c0e280cb0722) (w 0x32e08c8011064a 0x44061803b01f1 0x79c03a833a8077 0xe44091c1bd06de)) (q (w 0x3e4065839d0076 0xee00880c300e6 0x1ce198809705a1 0x112058c0b10721) (w 0x13c0e280730686 0xec07c801100d6 0xec02780b10186 0xee00880c3038a))) (q (q (w 0xd62039c075018d 0xd440c040b186a2 0x2bc05840c7815e 0x59c084817e8163) (w 0x1ac13f40b18162 0x2c605780b080d7 0x142065c1570745 0x86407640518306)) (q (w 0x3e6175821481db 0x1bc05e824504d5 0x4961d0807e817b 0x9ac09c824301f1) (w 0x102205ec0bd048e 0x1bc05e40f98242 0x49e0dd81f8817b 0x5dc0b981050195))))) (q (q (q (q (w 0x4b61f583c68253 0x134042800d03a1 0xb5c17482df051a 0x20c005807e801b) (w 0x3ac18582928017 0x93c1f980f681d7 0x5c20440f78786 0x4ec00580830242)) (q (w 0x19414680f7026e 0x5e1278305053e 0x5ea07bc01106e5 0x30209cc0b506a2) (w 0x441a140c18282 0x140038003034e 0x1614c81068007 0x22a003c04700a9))) (q (q (w 0xfa41e740558082 0x4a40a180ca8117 0x4a608e8400820f 0x19409b802901f1) (w 0xa2415480830016 0x3e60cc82be8017 0x536021804d0001 0x17e02d805f034d)) (q (w 0xbe0178031034d 0xef414e83a90031 0xa4036837c8033 0xf401f808e8063) (w 0xfe0f0808c807b 0xf8a046c11d0181 0xd6a060c3d90482 0xb4c06340ef81de)))) (q (q (q (w 0x4940fc40c7815e 0xac014826c824b 0x2dc08d803682b3 0x2ae0558402806f) (w 0x5a08dc15906f9 0xea412d401781d2 0x12419540e985c6 0x5be1ad80498642)) (q (w 0x18e0318067023d 0xcaa08fc0110699 0x47c1a9417584f2 0x5de0018234823f) (w 0x60e15c82290765 0x972075c21f01d5 0x3dc1bc418584aa 0x6260a483b081ef))) (q (q (w 0x28e0a080a3055d 0x1420c5c1bd05b1 0x7440e681c70392 0x70c05281f880a3) (w 0x4fc09083e2814b 0xe9c17f81368243 0x53414a4137854a 0x3ac08380f48323)) (q (w 0x10c01481590002 0xa341d483f90106 0xf5c16f82d7056e 0x40c0ad83948003) (w 0x3400082dd0526 0xc2c16f82b7030e 0x2b41eb82d70752 0x20c03380568003)))))) (q (q (q (q (q (w 0x3841568159010a 0x79409381af05c2 0x994187400d8142 0x10e13280b08053) (w 0x3614682db0019 0x37406f802101b1 0x860888217019e 0xdf202bc06d01fd)) (q (w 0x3ba016c02d013a 0xaf40774067821a 0xb6034802c80db 0xfd2042c14b01dd) (w 0xaf41a880ef02de 0x2b609e807b067a 0xe12058c0110655 0xfc04740cf8022))) (q (q (w 0x23e0ab8120807f 0x366111818f01d1 0x37608981470215 0x206fc0690771) (w 0x25417b4001836a 0x3a60ae812881c3 0x3ba075c15101dd 0x78c1f240dd81ba)) (q (w 0x35406b819081eb 0xdd41cd83de81ff 0x17602e80ee8207 0x3ba066c0cd01dd) (w 0x4c40774107825e 0x4360a780ee8217 0x3ba088c13301dd 0x344077405b80b6)))) (q (q (q (w 0x48620580ee81a3 0x3ba093c1b101dd 0xccc077401f803e 0x2600480ee8253) (w 0x3ba00ac01501dd 0xfdc1b3405f80be 0xf9c1b940ef871a 0x1d407440b38166)) (q (w 0x25c02580ee80eb 0x25e09383828097 0x2c405c804b0641 0xcf400f404b816a) (w 0x1140ba401f8096 0xd9c19e801f023a 0x2c4198401f869a 0xd4c1cc803a808b))) (q (q (w 0xfc048403b8022 0xcaa01fc0e302a6 0xdcc05783cd0152 0x7e40df83148097) (w 0xd32048c095016e 0x2be0bb8111019a 0x661c681490031 0xcac01f803d0111)) (q (w 0x3c40c082670032 0x5940bb80c901fa 0x29418a4019815e 0xf4c06980db0066) (w 0xc14181829f05b6 0x43c021838b049e 0x5dc0aa833d069a 0x6600c80af071a))))) (q (q (q (q (w 0xe0201ec01f0719 0x5d200cc03d0032 0x26c0c5403d823a 0xfc1338380807f) (w 0xd341ac82650716 0xe3419e80190656 0x43c01780da8033 0xa7c1e980d3069a)) (q (w 0x4ac02c83050192 0x5dc0aa803d049e 0x10e1c680190082 0xb640db81c30069) (w 0x43c01780db0046 0x26c1a6838d019a 0x17c02d832b0716 0xe04021805d00ce))) (q (q (w 0x5dc19e8019003e 0x54c01e4019871a 0x5dc0b3801900da 0xfc1c04019867a) (w 0xcf41a8832b003e 0x70418a4023871a 0x5e413381170702 0xa41c5802302f6)) (q (w 0xa3a011c38d0032 0x18416c81ef0126 0x10141c683810112 0xa7c0de813d023a) (w 0xc0c16d830504fa 0xd61c683810496 0x49c045800900a9 0x3ac19581db0152)))) (q (q (q (w 0x99c09e8381006a 0x8c084817f02f2 0x64014838b071a 0x3440834009869a) (w 0xcaa00cc13d069a 0x25404c808700ba 0xabc0ae83668047 0xbc00c838d0046)) (q (w 0xeec0b840238242 0x36c1b3810102ba 0xbc0118079004a 0x641c680d10242) (w 0x92c1c64019869a 0x9600483668047 0xa600c800906e5 0x8c18182db0121))) (q (q (w 0x7c1c083670052 0x661c6801906e6 0x2dc18a804b0719 0x8e1b9802506e6) (w 0x2cc18a80690155 0x47419080e10092 0x2b40be402586ce 0xa7c08e83ff004a)) (q (w 0x934182827d051a 0xe04093832106ce 0xe2c08c8265003e 0xe2c11883730046) (w 0xa60568320804b 0xcac059802d0629 0xffc014817d0312 0xe2c132829f04fa))))))) (q (q (q (q (q (q (w 0xb941b3811d0642 0x21401080e48053 0x8c401283830052 0xdcc08c8023067a) (w 0x3d413040218716 0x994094809502ee 0x1040774025867a 0x94066810d0222)) (q (w 0x4a404a801f0702 0xc841c5833d04ca 0xa60db8212804b 0xb613081e30476) (w 0xc82014c1e30051 0xb74177402f8142 0x67c0d1818306fa 0x4b41038013035a))) (q (q (w 0x8841b3837b03f6 0x7dc1c580290472 0xe0a009c26103c6 0xe140178013042e) (w 0xb9c16d83ff005a 0xc1417c8303053e 0xe04012811d049e 0x99408c8021003e)) (q (w 0xc841b3838b06e6 0x4e1c6834d0046 0xa3a010c1e70719 0x47a00dc3d30036) (w 0x7641c640258212 0x6d408e800e8053 0xb610b811e801f 0x47a017c01106cd)))) (q (q (q (w 0x5a401140338066 0xd6068811e8047 0x8a01ec0db023d 0x30c08f403b8076) (w 0x4418c40238046 0xc4c040403f862a 0x634156805102b2 0x7440ee81990392)) (q (w 0xc1414682c9039a 0xbe417382fb05d2 0x27c1fd40438496 0x12e087811e8093) (w 0x47a02ac117023d 0x5c0b940598232 0x3140d240178786 0x2ec06e405b8632))) (q (q (w 0x574034801680bf 0x35c0074017836a 0xe4023830902ba 0xe2c06780d9005e) (w 0xbec15b829f04fa 0x440a08253060a 0xb240cc400f81ee 0x5e04f80168073)) (q (w 0xf7c082802b00c5 0x27c157827106ea 0x18c08d82928057 0xa8c026815f020a) (w 0xb8401582af04e2 0xc1414682b7013e 0x94c17d83a9060e 0xa4c0a681028057))))) (q (q (q (q (w 0x5ac018821b0196 0xc04178815b02da 0xdd2023c1b504a6 0xa54149814d02b2) (w 0x760da801d0062 0xa3402b803900a1 0xb9c17d82e9060a 0x4ea018c25305f2)) (q (w 0xa7c018807d01fe 0x740da8253060a 0x50c09f804700ca 0x761298305053e) (w 0x64190837b0055 0x441c582050706 0xac00e802e8057 0x8141c180190642))) (q (q (w 0x441c580cf070e 0x12007c0f7001e 0x6c07380070146 0xa7c15b814102e2) (w 0x574046824f060a 0x8cc08e8291026a 0xa7c008837b0282 0x33c017824f060a)) (q (w 0x6404b4005801e 0x5c01740078022 0xc1415b80070642 0x440028387049e) (w 0x10c186400581ee 0x2440044007870e 0xc8402780068013 0xe1416d802f0012)))) (q (q (q (w 0x4418183810716 0x1e0da80050496 0x1c11980110025 0x7a003c00502d2) (w 0x1400380098022 0xdec0068320800f 0xc141818381070e 0x1c011824b0022)) (q (w 0x160028009000a 0x2d40bf80250271 0x260018112800f 0x31a003c003000d) (w 0xc02f400d8006 0x3e02a803c8007 0x4e02c82650019 0xe341cb804f00d5))) (q (q (w 0xfbc12e4017864a 0xb5c16a83a9074e 0xe341ce8021061a 0x5fc07981768037) (w 0xc6405b8009006e 0xb540f881b7037e 0x1641cb8029074e 0xa41cb400984ca)) (q (w 0x6fc0f882d5074e 0x26c00480330632 0x261c681e7002e 0x5c00480130661) (w 0xe32004c3790036 0xe72004c009022a 0xcc4009838d0246 0x241bc80170292)))))) (q (q (q (q (w 0x2403a838c8013 0x2600480a706de 0xcc41c6805306dd 0x1c02581768027) (w 0xde40098267001a 0x1e00b80090722 0x1c1c68399017d 0xc82003c00506de)) (q (w 0xa004c0070032 0x9c007400384ce 0xa1415d808300b6 0x8ac0f18416801b) (w 0x4dc1ee802902aa 0x2f4069800d074e 0x3603783970336 0xde2001c0070005))) (q (q (w 0x22007c3250046 0x1dc00440138022 0x4c00740098026 0x52004c0070012) (w 0xe740038035005a 0x3b413b400f800a 0xa1c11f81c70372 0xb44092816302c2)) (q (w 0x28403482f500fe 0x3ac08880410027 0x1c40094015800e 0xde403d8035002a) (w 0x3c00383990002 0x6d4004800506de 0xad4113800a8003 0x1a40ae84070182)))) (q (q (q (w 0x2e003810a8013 0xd2009c00700b9 0x3fc1684007800e 0x5e002836e802b) (w 0x8f4112813501f1 0x97c18581850482 0xa9417383a90832 0x26415882b3030e)) (q (w 0xe3200cc145073e 0x50c00a401b800a 0xf9c06a82470012 0x27c034808f0596) (w 0x1240ac80fa8013 0xac417080df0826 0x2415582a5045e 0x1a404f815d011e))) (q (q (w 0x4c0054009872e 0x64022400b800e 0xec07b83970016 0x441cc800f036a) (w 0x6d4004400b8036 0x2c00783250732 0xfa004c01b0022 0x3dc0068003013a)) (q (w 0xe4400583250012 0x3c000801b0022 0xe4a000c017000e 0x6c0398001000a) (w 0x141cb800506de 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2710045 : (runProg 5 (evenMask 217) (s2710045,get4 s2710045 0) p2710045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h20 h28 h36 h42 h44 h46 h52 h58 h59 h62 h64 h79 h92 h106 h123 h127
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
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2710045 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2547,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z589 u28 28) u44 44),Z3412,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1182,Z3862,Z1182,Z1182⟩,⟨(R Z1658 u92 92),(R Z4124 u107 107),(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),Z2753,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u15 Z784 15),Z3569,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u57 Z1248 57),(R Z3930 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u36 Z1822 36)⟩,⟨⟨Z459,(R u57 Z2925 57),Z459,Z459⟩,⟨(R u21 (R u1 Z847 1) 21),Z3670,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u62 Z1513 62),(R Z4011 u124 124),(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u36 Z2030 36)⟩,⟨⟨Z512,(R u127 (R Z3261 u125 125) 127),Z512,Z512⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3774,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u15 Z1565 15),Z4046,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u101 Z2311 101)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2565 u52 52) u58 58),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z614 u92 92),Z3434,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1213,Z3874,Z1213,Z1213⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4128 u107 107),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u36 Z150 36),Z2776,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z792,Z3575,Z792,Z792⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z3945 u91 91),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,(R u37 Z1911 37)⟩,⟨⟨Z471,(R (R (R u57 Z2929 57) u58 58) u59 59),Z471,Z471⟩,⟨Z883,Z3713,Z883,Z883⟩,⟨(R u62 Z1519 62),(R Z4019 u20 20),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u15 Z518 15),Z3317,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u21 Z1078 21),Z3789,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1606,(R Z4056 u91 91),Z1606,Z1606⟩,(R u15 Z2395 15)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2610,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z723,Z3517,Z723,Z723⟩,⟨Z1221,Z3899,Z1221,Z1221⟩,⟨(R u42 (R u36 Z1727 36) 42),(R Z4138 u124 124),(R u42 (R u36 Z1727 36) 42),(R u42 (R u36 Z1727 36) 42)⟩⟩,⟨⟨Z181,(R u127 Z2841 127),Z181,Z181⟩,⟨Z816,Z3614,Z816,Z816⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z3958 u124 124),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,(R u37 Z1961 37)⟩,⟨⟨(R u42 Z477 42),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z924,Z3722,Z924,Z924⟩,⟨Z1538,(R Z4028 u20 20),Z1538,Z1538⟩,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58)⟩,⟨⟨Z528,Z3325,Z528,Z528⟩,⟨(R u85 Z1108 85),Z3829,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R Z1628 u28 28) u64 64),Z4065,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R (R Z2457 u44 44) u46 46)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u37 (R u21 Z2710 21) 37),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z780 15),Z3547,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1226,(R Z3915 u124 124),Z1226,Z1226⟩,⟨(R u36 Z1771 36),(R Z4156 u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩⟩,⟨⟨(R u1 Z408 1),Z2909,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z822,Z3620,Z822,Z822⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z3986 u91 91),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,Z2019⟩,⟨⟨Z486,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z486,Z486⟩,⟨(R (R Z988 u91 91) u115 115),Z3760,(R (R Z988 u91 91) u115 115),(R (R Z988 u91 91) u115 115)⟩,⟨(R u15 Z1556 15),Z4036,(R u15 Z1556 15),(R u15 Z1556 15)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R (R (R Z564 u79 79) u91 91) u107 107),Z3333,(R (R (R Z564 u79 79) u91 91) u107 107),(R (R (R Z564 u79 79) u91 91) u107 107)⟩,⟨(R u21 Z1131 21),Z3858,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R Z1653 u92 92),(R Z4076 u124 124),(R Z1653 u92 92),(R Z1653 u92 92)⟩,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2560,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z590 u28 28) u44 44),Z3420,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1191,Z3863,Z1191,Z1191⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4125 u107 107),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u65 Z126 65),(R u62 Z2764 62),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u15 Z785 15),Z3570,(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R u57 Z1251 57),Z3932,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u36 Z1831 36)⟩,⟨⟨(R u42 Z463 42),(R u57 Z2926 57),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u21 (R u1 Z849 1) 21),Z3707,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u62 Z1515 62),(R Z4012 u124 124),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2031⟩,⟨⟨(R u15 Z513 15),(R u127 Z3298 127),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u85 Z1062 85),Z3776,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u15 Z1570 15),(R Z4047 u124 124),(R u15 Z1570 15),(R u15 Z1570 15)⟩,Z2382⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z2589 u113 113) u122 122),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z617 u92 92),Z3437,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1216,Z3875,Z1216,Z1216⟩,⟨Z1712,(R Z4129 u107 107),Z1712,Z1712⟩⟩,⟨⟨(R u36 Z156 36),Z2806,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z795,Z3578,Z795,Z795⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z3951 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u101 Z1937 101)⟩,⟨⟨(R u42 Z472 42),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z906 u20 20),Z3716,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1527,(R Z4020 u20 20),Z1527,Z1527⟩,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58)⟩,⟨⟨(R u15 Z519 15),Z3318,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u21 Z1080 21),Z3792,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1608,(R Z4057 u91 91),Z1608,Z1608⟩,(R u15 Z2400 15)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z2615 u52 52) u59 59),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z734 15),Z3521,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1222,Z3905,Z1222,Z1222⟩,⟨(R u42 Z1729 42),(R Z4145 u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩⟩,⟨⟨Z184,Z2859,Z184,Z184⟩,⟨Z817,Z3615,Z817,Z817⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z3982 u20 20),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R u37 Z1969 37)⟩,⟨⟨(R u42 Z478 42),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z936,Z3756,Z936,Z936⟩,⟨Z1540,(R (R Z4031 u20 20) u124 124),Z1540,Z1540⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u15 Z530 15),Z3327,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u85 Z1110 85),Z3830,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z4069 u107 107),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u37 (R u21 Z2716 21) 37),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u15 Z781 15),Z3563,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨Z1228,(R Z3922 u20 20),Z1228,Z1228⟩,⟨(R u36 Z1773 36),(R Z4157 u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨(R u1 Z414 1),Z2910,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z823,Z3652,Z823,Z823⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z3997 u107 107),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,(R u36 Z2022 36)⟩,⟨⟨Z488,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z488,Z488⟩,⟨(R Z1036 u92 92),Z3762,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1558,(R Z4040 u107 107),Z1558,Z1558⟩,(R (R (R (R Z2270 u100 100) u106 106) u107 107) u124 124)⟩,⟨⟨Z565,Z3337,Z565,Z565⟩,⟨(R u21 Z1142 21),Z3859,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R Z1655 u92 92),(R Z4083 u107 107),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u57 Z2490 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2562 u52 52) u58 58),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z591 u28 28) u44 44),Z3432,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1197,Z3864,Z1197,Z1197⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z4126 u107 107) u115 115),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u65 Z128 65),(R u62 Z2767 62),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z786 15),Z3572,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1288,(R Z3937 u124 124),Z1288,Z1288⟩,(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨⟨(R u42 Z466 42),(R u57 Z2927 57),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u85 (R u65 Z862 65) 85),Z3708,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u62 Z1516 62),(R Z4017 u20 20),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨Z515,(R u127 Z3299 127),Z515,Z515⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3780,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u127 Z1583 127),(R Z4050 u91 91),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u15 Z2386 15)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2591 u113 113) u122 122),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z670 u69 69) u79 79),Z3439,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,⟨Z1217,Z3876,Z1217,Z1217⟩,⟨(R u42 (R u36 Z1723 36) 42),(R (R Z4130 u107 107) u124 124),(R u42 (R u36 Z1723 36) 42),(R u42 (R u36 Z1723 36) 42)⟩⟩,⟨⟨(R u36 Z159 36),Z2812,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z796,Z3579,Z796,Z796⟩,⟨(R (R Z1335 u89 89) u92 92),Z3952,(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩,(R u37 Z1959 37)⟩,⟨⟨(R u42 Z474 42),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z920,Z3718,Z920,Z920⟩,⟨Z1529,(R (R Z4024 u20 20) u107 107),Z1529,Z1529⟩,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58)⟩,⟨⟨Z520,Z3321,Z520,Z520⟩,⟨(R u21 Z1083 21),Z3813,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1609,(R Z4060 u91 91),Z1609,Z1609⟩,Z2435⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2618 u52 52) u59 59),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z777,Z3524,Z777,Z777⟩,⟨Z1223,(R Z3908 u107 107),Z1223,Z1223⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z4149 u115 115),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩⟩,⟨⟨Z404,(R (R Z2881 u52 52) u64 64),Z404,Z404⟩,⟨Z819,Z3616,Z819,Z819⟩,⟨(R (R Z1363 u28 28) u59 59),Z3984,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,(R u37 Z1972 37)⟩,⟨⟨(R u42 Z479 42),(R u62 (R u57 Z3111 57) 62),(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z954,Z3758,Z954,Z954⟩,⟨Z1553,(R Z4034 u91 91),Z1553,Z1553⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u15 Z531 15),Z3328,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1129,Z3835,Z1129,Z1129⟩,⟨(R (R Z1631 u28 28) u64 64),Z4070,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R Z2459 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u37 (R u21 Z2719 21) 37),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u15 Z782 15),Z3564,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u57 Z1239 57),Z3923,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z1774 36),(R Z4162 u124 124),(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩,⟨⟨(R u65 Z434 65),(R u57 Z2923 57),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3665,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1500,(R Z3998 u107 107),Z1500,Z1500⟩,(R u36 Z2028 36)⟩,⟨⟨Z497,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),Z497,Z497⟩,⟨(R Z1037 u92 92),Z3763,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u15 Z1559 15),Z4041,(R u15 Z1559 15),(R u15 Z1559 15)⟩,(R u37 Z2287 37)⟩,⟨⟨Z566,Z3339,Z566,Z566⟩,⟨(R u85 Z1157 85),Z3860,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1656,(R Z4084 u107 107),Z1656,Z1656⟩,Z2511⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2563 u52 52) u58 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z612 u92 92),Z3433,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1205 u20 20),Z3866,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z4127 u107 107),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z141,(R u62 Z2768 62),Z141,Z141⟩,⟨(R u15 Z787 15),Z3574,(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R (R Z1310 u28 28) u58 58),Z3944,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,(R u37 (R Z1888 u5 5) 37)⟩,⟨⟨(R u42 Z469 42),(R u57 Z2928 57),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3710,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u62 Z1518 62),(R (R Z4018 u20 20) u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u15 Z517 15),(R u127 Z3300 127),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u21 Z1077 21),Z3784,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u127 Z1588 127),(R (R Z4055 u91 91) u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u15 Z2389 15)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z2592 u113 113) u122 122),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z718,Z3488,Z718,Z718⟩,⟨Z1219,Z3881,Z1219,Z1219⟩,⟨(R u42 (R u36 Z1726 36) 42),Z4133,(R u42 (R u36 Z1726 36) 42),(R u42 (R u36 Z1726 36) 42)⟩⟩,⟨⟨Z175,(R Z2830 u63 63),Z175,Z175⟩,⟨Z815,Z3613,Z815,Z815⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z3953,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,(R u37 Z1960 37)⟩,⟨⟨(R u42 Z475 42),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z922,Z3721,Z922,Z922⟩,⟨Z1537,(R Z4025 u20 20),Z1537,Z1537⟩,(R (R (R u42 Z2141 42) u44 44) u58 58)⟩,⟨⟨Z522,Z3322,Z522,Z522⟩,⟨(R u85 Z1103 85),Z3821,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1620,(R (R Z4062 u91 91) u124 124),Z1620,Z1620⟩,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2686,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z778 15),Z3525,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨Z1225,Z3910,Z1225,Z1225⟩,⟨(R u36 Z1770 36),(R (R Z4151 u115 115) u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩,⟨⟨Z405,(R (R Z2884 u52 52) u64 64),Z405,Z405⟩,⟨Z820,Z3619,Z820,Z820⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z3985 u91 91),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,Z2011⟩,⟨⟨Z480,(R u62 (R u57 Z3112 57) 62),Z480,Z480⟩,⟨Z956,Z3759,Z956,Z956⟩,⟨Z1554,Z4035,Z1554,Z1554⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z532,Z3331,Z532,Z532⟩,⟨(R u21 Z1130 21),Z3854,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R Z1632 u28 28) u64 64),Z4071,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u37 (R u21 Z2720 21) 37),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u15 Z783 15),Z3566,(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u57 Z1245 57),(R Z3924 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u36 Z1819 36)⟩,⟨⟨(R u65 Z443 65),(R u57 Z2924 57),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z3668,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u62 Z1504 62),Z4002,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u36 Z2029 36)⟩,⟨⟨Z499,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z499,Z499⟩,⟨(R Z1041 u92 92),Z3764,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u15 Z1561 15),Z4042,(R u15 Z1561 15),(R u15 Z1561 15)⟩,(R u37 Z2290 37)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3341,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u85 Z1159 85),Z3861,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R Z1657 u92 92),(R Z4097 u124 124),(R Z1657 u92 92),(R Z1657 u92 92)⟩,Z2541⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2710045 ok2710045)
