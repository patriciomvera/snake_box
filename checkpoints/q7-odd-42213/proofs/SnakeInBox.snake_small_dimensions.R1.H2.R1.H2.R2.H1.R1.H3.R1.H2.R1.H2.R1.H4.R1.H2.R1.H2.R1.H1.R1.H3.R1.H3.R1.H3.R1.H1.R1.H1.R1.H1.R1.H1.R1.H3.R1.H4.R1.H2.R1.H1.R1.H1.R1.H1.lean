import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2601279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539301) (lf 57349) (lf 57349)) (lf 7315234853) (lf 6510223439) (lf 140203907735727)) (node (node (lf 112711552868493) (lf 12080930868) (lf 112711552868493) (lf 112711552868493)) (lf 33538661834789) (lf 118211594469526) (lf 16846119099)) (node (node (lf 810733704834072708) (lf 138551351017536) (lf 810733704834072708) (lf 810733704834072708)) (lf 9298023808194401697948) (lf 53332690001999) (lf 3293443)) (node (lf 1008911880453062800) (lf 127008023044231) (lf 7584161893) (lf 3277119))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 132505178579089) (lf 13577312605488510992432)) (node (node (lf 44533509398537) (lf 1376323) (lf 44533509398537) (lf 44533509398537)) (lf 105015642841239) (lf 14832853203) (lf 1153060609606910172)) (node (node (lf 18790662164) (lf 14227955796) (lf 18790662164) (lf 18790662164)) (lf 17114325167) (lf 141302345474257) (lf 3391763)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 909419) (lf 3375433))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 14698569875) (lf 9445818464107209818288)) (node (node (lf 3422773267) (lf 116560312827956) (lf 3422773267) (lf 3422773267)) (lf 12819341499) (lf 68725987057741) (lf 140754603163838)) (node (node (lf 10478164980977407000588) (lf 15301697636) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1614019) (lf 59930430971941) (lf 3391773)) (node (lf 127005875364007) (lf 7315628109) (lf 110016824881924623630434348) (lf 3375445))) (node (node (node (lf 1122313) (lf 10940022812) (lf 1122313) (lf 1122313)) (lf 132503030833297) (lf 990909030104334484) (lf 137454121795762)) (node (node (lf 1946329093) (lf 1491051) (lf 1946329093) (lf 1946329093)) (lf 68723839311917) (lf 139103053766813) (lf 141304224555201)) (node (node (lf 8117414157133615890572) (lf 139654083887216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 125908377182341) (lf 13208337187768711561254) (lf 3309867)) (node (lf 876603) (lf 6376005711) (lf 69826572574823) (lf 3342685)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 7583965261) (lf 131407143362735)) (node (node (lf 1171471) (lf 548899) (lf 1171471) (lf 1171471)) (lf 1387141674136125460) (lf 136904298930389) (lf 1711436586065690716)) (node (node (lf 5838659591) (lf 14362894422) (lf 5838659591) (lf 5838659591)) (lf 69823350956079) (lf 69825364418639) (lf 3449251)) (node (lf 811043) (lf 1035945575395639430) (lf 128108608659625) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (lf 4228243471) (lf 1080978823360118928) (lf 132507192107241)) (node (node (lf 114908697059469) (lf 15033761888) (lf 114908697059469) (lf 114908697059469)) (lf 12953510057) (lf 16846119067) (lf 1153060608667254972)) (node (node (lf 1269787) (lf 138552693194836) (lf 1269787) (lf 1269787)) (lf 1441187619047702576) (lf 1153045214430691536) (lf 3326231)) (node (lf 6641602578041397330052) (lf 1925325) (lf 1958123) (lf 3490121))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (lf 62126769446959) (lf 1531274456545771540) (lf 1007699)) (node (node (lf 12013707411) (lf 15772057652) (lf 12013707411) (lf 12013707411)) (lf 12819325083) (lf 51132995575837) (lf 141304359002353)) (node (node (lf 121506840682651) (lf 15435915366) (lf 121506840682651) (lf 121506840682651)) (lf 1613893) (lf 13134550210374361710628) (lf 3178789)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 132507057823917) (lf 3490133))) (node (node (node (lf 139273) (lf 105563585773596) (lf 139273) (lf 139273)) (lf 8855301943827497320616) (lf 52232641372183) (lf 140754200363224)) (node (node (lf 5704425477) (lf 16912924796) (lf 5704425477) (lf 5704425477)) (lf 68723570745373) (lf 139103322218701) (lf 141303419248833)) (node (lf 855771900466610318) (lf 5839118407) (lf 131407143526599) (lf 3211569)) (node (lf 1925293) (lf 5302181903) (lf 69826572574767) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (lf 11611185293) (lf 7583965201) (lf 9372026984762365821102)) (node (node (lf 113809185431687) (lf 15033720928) (lf 113809185431687) (lf 113809185431687)) (lf 12148170901) (lf 136354476007636) (lf 1711436585126035516)) (node (node (lf 118209782145171) (lf 2031683) (lf 118209782145171) (lf 118209782145171)) (lf 140200686117039) (lf 1843297) (lf 3383707)) (node (lf 1859747) (lf 7046995977) (lf 136905372803301) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 5704933395) (lf 132507192074449)) (node (node (lf 6493974569610265067656) (lf 1925288) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16711590057) (lf 68725987057755) (lf 1720444884832075838)) (node (node (lf 12550643867) (lf 16644751446) (lf 12550643867) (lf 12550643867)) (lf 175926223028272) (lf 1153045214162190496) (lf 3473689)) (node (lf 1368103) (lf 1053962173398220994) (lf 68727060930661) (lf 3244363))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (lf 11216124826914795126800) (lf 121510599237843) (lf 679987)) (node (node (lf 12013756563) (lf 12886392896) (lf 12013756563) (lf 12013756563)) (lf 9224227824150620029082) (lf 105180088500219139439820828) (lf 141304358969569)) (node (node (lf 103914386137229) (lf 139653412798566) (lf 103914386137229) (lf 103914386137229)) (lf 5704818693) (lf 1062977070778040516) (lf 3211559)) (node (lf 15637749927) (lf 15906480325) (lf 139104127590605) (lf 3424599))) (node (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (lf 11289668610479358230546) (lf 1540282755446259734) (lf 8389615675)) (node (node (lf 46732801122309) (lf 117660629778496) (lf 46732801122309) (lf 46732801122309)) (lf 106115557073053) (lf 121510330736797) (lf 9482770504547611443392)) (node (lf 104464343285902) (lf 6912794631) (lf 1071984270166999206) (lf 3391797)) (node (lf 1925307) (lf 14027448519) (lf 69826438094895) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3211631) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218125) (lf 123709085573265) (lf 62129856946225)) (node (node (lf 13892706439) (lf 2031779) (lf 13892706439) (lf 13892706439)) (lf 12282388647) (lf 6376087635) (lf 139105067180221)) (node (node (lf 118209782145159) (lf 117661971955796) (lf 118209782145159) (lf 118209782145159)) (lf 17114325179) (lf 193520556818512) (lf 3211535)) (node (lf 10773348923200854310916) (lf 1477237857751449608) (lf 1117024664621465828) (lf 3260741))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 14698586323) (lf 132507057660081)) (node (node (lf 7674638256168252850312) (lf 17047027838) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 136352328220840) (lf 68725718605853) (lf 141304358887615)) (node (node (lf 14698373275) (lf 131956428636256) (lf 14698373275) (lf 14698373275)) (lf 565315) (lf 106993846205060452603936802) (lf 3244315)) (node (lf 127005338443943) (lf 7315529805) (lf 68727060930605) (lf 3490125))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 119311307415701) (lf 2056371)) (node (node (lf 1946329107) (lf 14362787926) (lf 1946329107) (lf 1946329107)) (lf 68723570860085) (lf 139103322218715) (lf 141304224751857)) (node (node (lf 8117288054694580748428) (lf 16912449643) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 97926681115943859833552900) (lf 1062977070777794724) (lf 3162411)) (node (lf 15637749897) (lf 15906480269) (lf 8855504637150434525356) (lf 3359067))) (node (node (node (lf 95117487743109) (lf 16644276252) (lf 95117487743109) (lf 95117487743109)) (lf 12282388627) (lf 118761685926086) (lf 16980599003)) (node (node (lf 99516339626117) (lf 12885778496) (lf 99516339626117) (lf 99516339626117)) (lf 139100905971869) (lf 9298167940976811278492) (lf 3195139)) (node (lf 15100813469) (lf 98531217821735768159698950) (lf 1908841) (lf 3522869)) (node (lf 4094042157) (lf 13893165199) (lf 140203907735783) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (lf 7315365933) (lf 7583965263) (lf 132507191861423)) (node (node (lf 95118293049477) (lf 1490979) (lf 95118293049477) (lf 95118293049477)) (lf 29140480991253) (lf 123709622509781) (lf 9372081034554964132026)) (node (node (lf 954862087049461892) (lf 139650862661696) (lf 954862087049461892) (lf 954862087049461892)) (lf 9298023808193998979228) (lf 69825498701911) (lf 3326211)) (node (lf 303139) (lf 1035945575865442498) (lf 1621357445551800420) (lf 3326271))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (lf 7449485359) (lf 132506252353681) (lf 13577312605488510795824)) (node (node (lf 10035244958226898321416) (lf 1597608) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 855784546461073558) (lf 16846135515) (lf 1153060609606910140)) (node (node (lf 153933104447496) (lf 15772319828) (lf 153933104447496) (lf 153933104447496)) (lf 9371810785588751548590) (lf 141302345474209) (lf 3522835)) (node (lf 125906229502117) (lf 1695949) (lf 876643) (lf 3408201))) (node (node (node (lf 1543577607) (lf 3506557) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 9445818464106941382832)) (node (node (lf 82814444134824463330082835) (lf 117659824472116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685107355) (lf 53332555702301) (lf 140754603065534)) (node (node (lf 10478164998020038606868) (lf 16644866148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1630403) (lf 59930162274341) (lf 3440925)) (node (lf 127005875298439) (lf 7315496973) (lf 110016824868412175078228012) (lf 3391829))) (node (node (node (lf 73735) (lf 11275567132) (lf 73735) (lf 73735)) (lf 132504104607913) (lf 990910679573102740) (lf 17249018089)) (node (node (lf 3557007381) (lf 1925302) (lf 3557007381) (lf 3557007381)) (lf 68723839311901) (lf 123709890928845) (lf 141303956250849)) (node (node (lf 10805797015) (lf 16913465468) (lf 10805797015) (lf 10805797015)) (lf 954875284410613892) (lf 13208364209916567142438) (lf 3326251)) (node (lf 10994736881380318609442) (lf 7449747535) (lf 62129856897103) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3506535) (lf 1335429) (lf 1335429)) (lf 11879686285) (lf 62128917192781) (lf 140203773255855)) (node (node (lf 1216014783430647814) (lf 1597603) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1387137825643986964) (lf 123159866687700) (lf 1711436586065690684)) (node (node (lf 1252047976952643590) (lf 15435874371) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1432213954964701230) (lf 12913153249393756520526) (lf 3482023)) (node (lf 1351843) (lf 4765294601) (lf 136905372803303) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 1728595) (lf 141303419363565)) (node (node (lf 114908697059465) (lf 15302197348) (lf 114908697059465) (lf 114908697059465)) (lf 16711688375) (lf 1126020867820241050) (lf 2089087)) (node (node (lf 1270064576834273307) (lf 139652204838996) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1441187619047702576) (lf 1013430876934635680) (lf 3375385)) (node (lf 8412526040113757855906) (lf 1794255) (lf 1925347) (lf 3539273))) (node (node (node (lf 4764917767) (lf 3408255) (lf 4764917767) (lf 4764917767)) (lf 35737416605713) (lf 1531270608053633044) (lf 1007667)) (node (node (lf 14161191059) (lf 131953475846196) (lf 14161191059) (lf 14161191059)) (lf 16845889723) (lf 68725718556701) (lf 141304359002337)) (node (node (lf 103914386186389) (lf 131956831289446) (lf 103914386186389) (lf 103914386186389)) (lf 5704884293) (lf 13134568226422339960868) (lf 3227941)) (node (lf 11342766245) (lf 15906513101) (lf 139104396091597) (lf 3539285))) (node (node (node (lf 92918464454791) (lf 13087506460) (lf 92918464454791) (lf 92918464454791)) (lf 1466419) (lf 1540282755446358086) (lf 2056315)) (node (node (lf 5704687637) (lf 17047142526) (lf 5704687637) (lf 5704687637)) (lf 106115557187741) (lf 123709890863261) (lf 9482770506747171700928)) (node (lf 87971266216078) (lf 6912860231) (lf 127008828350631) (lf 3244337)) (node (lf 1532079) (lf 7449862223) (lf 62129856700463) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 62128917192721) (lf 9372022478413690945710)) (node (node (lf 11745239183) (lf 1925283) (lf 11745239183) (lf 11745239183)) (lf 12685058213) (lf 1794139) (lf 141304224768237)) (node (node (lf 12282159239) (lf 2031811) (lf 12282159239) (lf 12282159239)) (lf 17114341567) (lf 53332690051153) (lf 3178765)) (node (lf 1351717) (lf 1477237857751449668) (lf 132506789388457) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (lf 11879702671) (lf 6107619411) (lf 141303419363537)) (node (node (lf 7674566190327676371080) (lf 16107503728) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16711688361) (lf 53332555816989) (lf 1720444884831944766)) (node (node (lf 14698127515) (lf 138552827412566) (lf 14698127515) (lf 14698127515)) (lf 175926223011888) (lf 9445746396616225063072) (lf 3490073)) (node (lf 1324083581831888902) (lf 1679437) (lf 62129722662989) (lf 3260747))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 119311307530437) (lf 1666398938913718322)) (node (node (lf 14161240211) (lf 1491011) (lf 14161240211) (lf 14161240211)) (lf 1548349) (lf 105181121531399715726917660) (lf 141304358969537)) (node (node (lf 121506572181645) (lf 16107044971) (lf 121506572181645) (lf 121506572181645)) (lf 6778560517) (lf 1062977070778040484) (lf 3227943)) (node (lf 11879653541) (lf 13758931085) (lf 139104127590573) (lf 3473751))) (node (node (node (lf 42333143965709) (lf 125354795368476) (lf 42333143965709) (lf 42333143965709)) (lf 12282405043) (lf 119311441748167) (lf 8523833435)) (node (node (lf 99516339626131) (lf 123158187999296) (lf 99516339626131) (lf 99516339626131)) (lf 139101174472877) (lf 139103053717661) (lf 9482761497348356702400)) (node (lf 104463940632718) (lf 56630687948871) (lf 1044962122311188646) (lf 3424565)) (node (lf 1053944579064430754) (lf 16040730831) (lf 110620845065368920025317422) (lf 3539297)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 132505178595473) (lf 62129856716849)) (node (node (lf 13892968591) (lf 12080971828) (lf 13892968591) (lf 13892968591)) (lf 12282388631) (lf 6376087579) (lf 139105067049149)) (node (node (lf 963870385950048390) (lf 123159530176596) (lf 963870385950048390) (lf 963870385950048390)) (lf 12819292335) (lf 193520556802128) (lf 3293455)) (node (lf 95119098552453) (lf 1477237857751433224) (lf 1080992019110461608) (lf 3293509))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 14295916691) (lf 9445818464107210014928)) (node (node (lf 7674638256168252833928) (lf 12215287860) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228341811) (lf 53332555767885) (lf 140204578824383)) (node (node (lf 981886983818403986) (lf 16644833376) (lf 981886983818403986) (lf 981886983818403986)) (lf 581699) (lf 15504023779) (lf 3277083)) (node (lf 100616656707719) (lf 5436448781) (lf 68726792429645) (lf 3359055))) (node (node (node (lf 13355901063) (lf 123154966773776) (lf 13355901063) (lf 13355901063)) (lf 97318390276241) (lf 990910679573217476) (lf 1859795)) (node (node (lf 3556941843) (lf 15033876576) (lf 3556941843) (lf 3556941843)) (lf 35738221977645) (lf 123709890977949) (lf 141304224751841)) (node (node (lf 8117414157133615939732) (lf 17046683755) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125908377247941) (lf 1892455) (lf 3195179)) (node (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 9298240007368015970476) (lf 3178845))) (node (node (node (lf 112709673787525) (lf 139648446742556) (lf 112709673787525) (lf 112709673787525)) (lf 12550824083) (lf 118761685926038) (lf 16980598971)) (node (node (lf 117108525670533) (lf 15772155968) (lf 117108525670533) (lf 117108525670533)) (lf 139100905906333) (lf 9298154428528259072156) (lf 3227907)) (node (lf 15100813457) (lf 127008023109831) (lf 62129454243941) (lf 3162431)) (node (lf 7315267629) (lf 16040714383) (lf 132507192058063) (lf 3424613))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234829) (lf 62128917192783) (lf 140203773452495)) (node (node (lf 112711552966797) (lf 1491107) (lf 112711552966797) (lf 112711552966797)) (lf 33538661720085) (lf 136903762043093) (lf 2072701)) (node (node (lf 1237015) (lf 14227767363) (lf 1237015) (lf 1237015)) (lf 1564735) (lf 69825498701903) (lf 3350935)) (node (lf 319523) (lf 963883583311200390) (lf 132506789404901) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 1080987069898670284) (lf 13577312605488242360368)) (node (node (lf 10035389090457605750792) (lf 14228455508) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12282405033) (lf 14832853147) (lf 1153060609606779068)) (node (node (lf 18790662152) (lf 131955623329876) (lf 18790662152) (lf 18790662152)) (lf 1581121) (lf 141302345441489) (lf 3227927)) (node (lf 125905692565637) (lf 1679555) (lf 1007723) (lf 3424585))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 1744981) (lf 9445818463007429755056)) (node (node (lf 10134659219) (lf 125356405981236) (lf 10134659219) (lf 10134659219)) (lf 16845873339) (lf 68725987057693) (lf 140204511707326)) (node (node (lf 10478164998020038557708) (lf 138553766936676) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1728707) (lf 13134568226422340206660) (lf 3490077)) (node (lf 6715398561535624495238) (lf 100344827939109294114897932) (lf 139104396091621) (lf 3424597))) (node (node (node (lf 1140924421) (lf 98966515908636) (lf 1140924421) (lf 1140924421)) (lf 132503030800529) (lf 1761367) (lf 17249018073)) (node (node (lf 5704491029) (lf 16107618416) (lf 5704491029) (lf 5704491029)) (lf 68723570810925) (lf 139103322218709) (lf 141303956250817)) (node (node (lf 10805797007) (lf 17047683198) (lf 10805797007) (lf 10805797007)) (lf 1026932878448541828) (lf 131407277777095) (lf 3522863)) (node (lf 1433773) (lf 6375989319) (lf 62129856897071) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 7584096337) (lf 9372026984762366017710)) (node (node (lf 9731956871) (lf 14228414548) (lf 9731956871) (lf 9731956871)) (lf 1387141674136010772) (lf 136354006221012) (lf 1711436586065559612)) (node (node (lf 12282159251) (lf 876611) (lf 12282159251) (lf 12282159251)) (lf 140200686117051) (lf 12913288357932669026382) (lf 3514795)) (node (lf 1368227) (lf 5436399625) (lf 132506789404841) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (lf 91277957943850287122137102) (lf 5839167571) (lf 132507192107217)) (node (node (lf 114910844559503) (lf 15436415078) (lf 114910844559503) (lf 114910844559503)) (lf 16711606441) (lf 1810525) (lf 69826438225983)) (node (node (lf 1270064576834265106) (lf 123159664394326) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 175926223028284) (lf 1153045214430691488) (lf 3408153)) (node (lf 8412490009117514285188) (lf 1925327) (lf 2056427) (lf 3162443))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (lf 62126769446957) (lf 12544200348022960848916) (lf 811091)) (node (node (lf 10403111059) (lf 16644472884) (lf 10403111059) (lf 10403111059)) (lf 12550824091) (lf 68725718491165) (lf 141304359002305)) (node (node (lf 88521223348365) (lf 16644882534) (lf 88521223348365) (lf 88521223348365)) (lf 6778626117) (lf 130307766132933) (lf 3309861)) (node (lf 11879653543) (lf 14027432077) (lf 139104396091565) (lf 3359063))) (node (node (node (lf 92918464454789) (lf 116558702215196) (lf 92918464454789) (lf 92918464454789)) (lf 3959857203) (lf 1540282755446358038) (lf 8523849851)) (node (node (lf 29139004465157) (lf 13087801408) (lf 29139004465157) (lf 29139004465157)) (lf 139100906021045) (lf 139103322218653) (lf 9482770506747171569856)) (node (lf 104464343318678) (lf 6912925767) (lf 131407143297191) (lf 3309875)) (node (lf 1925295) (lf 7449731087) (lf 69826438291535) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (lf 12684992653) (lf 101553901350691461298487312) (lf 1974385)) (node (node (lf 13892722831) (lf 16107462768) (lf 13892722831) (lf 13892722831)) (lf 12148056213) (lf 6376104027) (lf 141304224768221)) (node (node (lf 14429642887) (lf 16912449603) (lf 14429642887) (lf 14429642887)) (lf 12819325111) (lf 1585320401457348688) (lf 3244301)) (node (lf 55528894341157) (lf 1477224662940811272) (lf 136904835899561) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 5839151123) (lf 141303419347177)) (node (node (lf 7674638247921714299016) (lf 2031784) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105565331554472) (lf 68725718605909) (lf 1720444884026638398)) (node (node (lf 120407060603027) (lf 125359358771296) (lf 120407060603027) (lf 120407060603027)) (lf 12953559201) (lf 1859683) (lf 3522841)) (node (lf 1324114368157466630) (lf 5436448837) (lf 62129722662957) (lf 3293515))) (node (node (node (lf 11208351879) (lf 11275468816) (lf 11208351879) (lf 11208351879)) (lf 132503030849705) (lf 117112149942421) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 1597622) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738222026805) (lf 105181121517887267174711324) (lf 141304358904033)) (node (node (lf 121508719730837) (lf 2031723) (lf 121508719730837) (lf 121508719730837)) (lf 55531042086981) (lf 1044961022799544484) (lf 3309863)) (node (lf 11342749833) (lf 15906611405) (lf 130307497500845) (lf 3490135))) (node (node (node (lf 9887797121270329483268) (lf 126454307012636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148170899) (lf 119311441649815) (lf 8523833403)) (node (node (lf 117108525670547) (lf 125357211287616) (lf 117108525670547) (lf 117108525670547)) (lf 139101174472861) (lf 139103053652125) (lf 3162371)) (node (lf 10805813393) (lf 47834057990151) (lf 1071984270166769830) (lf 3473717)) (node (lf 1417261) (lf 14027448463) (lf 110621361578709332567638062) (lf 3342691)))) (node (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (lf 1433647) (lf 132506252353741) (lf 62129722695729)) (node (node (lf 927837190414786694) (lf 1491112) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819292327) (lf 8255135771) (lf 141304224653533)) (node (node (lf 1543675913) (lf 125358553464916) (lf 1543675913) (lf 1543675913)) (lf 140200551833775) (lf 123709890961617) (lf 3457297)) (node (lf 125905692598437) (lf 647245) (lf 1117024664621449384) (lf 3342661))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 14698602707) (lf 9445818464107210014896)) (node (node (lf 1812127763) (lf 105565196386356) (lf 1812127763) (lf 1812127763)) (lf 4228341787) (lf 68725987057749) (lf 140754603163886)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 680003) (lf 8634112179769926238370) (lf 3293467)) (node (lf 127005875314855) (lf 6241755205) (lf 68726792429613) (lf 3457359))) (node (node (node (lf 13356032135) (lf 131951059927056) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 990910679573217428) (lf 1859763)) (node (node (lf 5704425491) (lf 15302312036) (lf 5704425491) (lf 5704425491)) (lf 35738221977629) (lf 139103053766869) (lf 141304224751809)) (node (node (lf 8117414157133615939724) (lf 16644964464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 117111747289221) (lf 13208364209916567371846) (lf 3244331)) (node (lf 385069) (lf 1695823) (lf 9298226494919463764140) (lf 3277149))) (node (node (node (lf 95118293082253) (lf 1376291) (lf 95118293082253) (lf 95118293082253)) (lf 6863008549520194945170) (lf 972895731106496662) (lf 17114816731)) (node (node (lf 117110136348821) (lf 131954281152576) (lf 117110136348821) (lf 117110136348821)) (lf 7084401006900703232156) (lf 53332690034775) (lf 3252619)) (node (lf 106113677893777) (lf 118211393151111) (lf 7047274597) (lf 3211583)) (node (lf 4094009381) (lf 1071971074416623758) (lf 132507192058031) (lf 3457381))))) (node (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 6510223437) (lf 140203773452463)) (node (node (lf 918828892453707908) (lf 12886237248) (lf 918828892453707908) (lf 918828892453707908)) (lf 1387141674136125476) (lf 136904298930391) (lf 68726792364093)) (node (node (lf 5838659603) (lf 14228676692) (lf 5838659603) (lf 5838659603)) (lf 69823350956091) (lf 69825364451415) (lf 3416479)) (node (lf 417827) (lf 1035941177349128326) (lf 136904835916005) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 1008921229322190992) (lf 13577312604388730732592)) (node (node (lf 10035389090457605734408) (lf 14362673238) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16711606453) (lf 14698569883) (lf 1139548160517701820)) (node (node (lf 18790645768) (lf 16644735060) (lf 18790645768) (lf 18790645768)) (lf 35738356260913) (lf 123709622460577) (lf 3277079)) (node (lf 125906229436549) (lf 1794253) (lf 1941739) (lf 3457353))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (lf 35737416622097) (lf 1531274456545771588) (lf 1007715)) (node (node (lf 10403094675) (lf 12080472116) (lf 10403094675) (lf 10403094675)) (lf 12819325107) (lf 68725718556749) (lf 141304359002361)) (node (node (lf 88521223397525) (lf 139653278580836) (lf 88521223397525) (lf 88521223397525)) (lf 1859779) (lf 13134568226422340206628) (lf 3522845)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 132507057823949) (lf 3473749))) (node (node (node (lf 73733) (lf 12215091228) (lf 73733) (lf 73733)) (lf 7084346957107568115856) (lf 52232641470487) (lf 16712016089)) (node (node (lf 3556941829) (lf 2031798) (lf 3556941829) (lf 3556941829)) (lf 68723570810909) (lf 123709890928797) (lf 141303956119745)) (node (node (lf 12819112087) (lf 139654889193596) (lf 12819112087) (lf 12819112087)) (lf 1630279) (lf 128108608413863) (lf 3178801)) (node (lf 1532077) (lf 7449731143) (lf 69826572574799) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 6510223377) (lf 8855513644349823500462)) (node (node (lf 96216999387271) (lf 14362632278) (lf 96216999387271) (lf 96216999387271)) (lf 12148170917) (lf 136354476007638) (lf 14020088513050138345532)) (node (node (lf 14429642899) (lf 16107044931) (lf 14429642899) (lf 14429642899)) (lf 140200686117047) (lf 12913288357382577635406) (lf 3547567)) (node (lf 1466531) (lf 5436383241) (lf 136904835915945) (lf 3506497))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 6107603027) (lf 132507192107185)) (node (node (lf 97317584773261) (lf 1376363) (lf 97317584773261) (lf 97317584773261)) (lf 16711688373) (lf 53332555817045) (lf 1720444884832075870)) (node (node (lf 10537361555) (lf 131955757547606) (lf 10537361555) (lf 10537361555)) (lf 1441187619047702576) (lf 1153045214430625952) (lf 3424537)) (node (lf 8412526040113556504708) (lf 1794243) (lf 1941613) (lf 3195211))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (lf 62126769446929) (lf 1531274456545656852) (lf 811059)) (node (node (lf 12013723795) (lf 139650057355316) (lf 12013723795) (lf 12013723795)) (lf 16845856923) (lf 105181121531399715726983244) (lf 141304358969585)) (node (node (lf 103914654638229) (lf 138553901154406) (lf 103914654638229) (lf 103914654638229)) (lf 6778691653) (lf 130307497435301) (lf 3326245)) (node (lf 11342766217) (lf 14832738501) (lf 132507057627309) (lf 3408215))) (node (node (node (lf 92368171745412) (lf 117658213859356) (lf 92368171745412) (lf 92368171745412)) (lf 3557187603) (lf 1540278906820018198) (lf 8389615707)) (node (node (lf 46732801187861) (lf 116561118134336) (lf 46732801187861) (lf 46732801187861)) (lf 139100906021021) (lf 139103053717709) (lf 9482770506746634698944)) (node (lf 104464343318670) (lf 5839052807) (lf 1071984270166999238) (lf 3375413)) (node (lf 1532067) (lf 100949364644900102929432590) (lf 69826438291503) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 132506252353743) (lf 62129856946257)) (node (node (lf 11745222791) (lf 2031651) (lf 11745222791) (lf 11745222791)) (lf 846776247694688404) (lf 6241869907) (lf 141304224768189)) (node (node (lf 14429905047) (lf 17046683715) (lf 14429905047) (lf 14429905047)) (lf 140200551866551) (lf 193520556818524) (lf 3293453)) (node (lf 55528894275589) (lf 1477237857080344584) (lf 136905372803241) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 14430150867) (lf 132507057856721)) (node (node (lf 7674638256168252850316) (lf 16912810108) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 136352328237236) (lf 51133398294557) (lf 141304358985967)) (node (node (lf 120409073885339) (lf 126458870415456) (lf 120409073885339) (lf 120409073885339)) (lf 17248559265) (lf 6913040483) (lf 3162395)) (node (lf 100617059377319) (lf 6241787981) (lf 68727060930637) (lf 3342667))) (node (node (node (lf 13355835527) (lf 12214992912) (lf 13355835527) (lf 13355835527)) (lf 106114751783057) (lf 121510599237829) (lf 2056403)) (node (node (lf 1220629) (lf 14228570196) (lf 1220629) (lf 1220629)) (lf 68723839311931) (lf 123709890978005) (lf 141304358772929)) (node (node (lf 6936696433977169445004) (lf 2031851) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 55531042021381) (lf 1062975421309026468) (lf 3326247)) (node (lf 15637815465) (lf 14832738445) (lf 139104127393965) (lf 3539287))) (node (node (node (lf 86321394720901) (lf 131951865233436) (lf 86321394720901) (lf 86321394720901)) (lf 12550856883) (lf 118211661586583) (lf 17114833147)) (node (node (lf 117110136283283) (lf 126456722931776) (lf 117110136283283) (lf 117110136283283)) (lf 139100905971885) (lf 8265136760400524181660) (lf 3187075)) (node (lf 12953329821) (lf 56630687883271) (lf 1071983720075411622) (lf 3506485)) (node (lf 3288703013) (lf 16040714439) (lf 110621361574202983892762670) (lf 3375461)))) (node (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 123709085556881) (lf 13577312605488510992464)) (node (node (lf 1187857) (lf 12886278208) (lf 1187857) (lf 1187857)) (lf 12282290327) (lf 104576584825608357357961242) (lf 141304224653501)) (node (node (lf 153933104447496) (lf 126458065109076) (lf 153933104447496) (lf 153933104447496)) (lf 17114325175) (lf 123709890961569) (lf 3522833)) (node (lf 125906229469349) (lf 745551) (lf 893035) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 14430134419) (lf 8892402629997261095088)) (node (node (lf 5570224147) (lf 13087703092) (lf 5570224147) (lf 5570224147)) (lf 8254873627) (lf 53332555767837) (lf 1153061709118554302)) (node (node (lf 10478020865789331144716) (lf 139653010145376) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 811075) (lf 1876069) (lf 3326235)) (node (lf 127004935774343) (lf 7315497029) (lf 110016382146554406048989228) (lf 3178833))) (node (node (node (lf 7305658333200028598407) (lf 16644177936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751766673) (lf 972894631594852500) (lf 1728691)) (node (node (lf 46732801122323) (lf 15436529766) (lf 46732801122323) (lf 46732801122323)) (lf 68723839311925) (lf 121510733455517) (lf 141304224686305)) (node (node (lf 8117414155484147122316) (lf 138554572243056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125907840311429) (lf 13208364209916567371814) (lf 3260715)) (node (lf 483373) (lf 5436465223) (lf 1957999) (lf 3293533))) (node (node (node (lf 112710479126669) (lf 1376419) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 118761685827734) (lf 17114816699)) (node (node (lf 117110136283269) (lf 16644571200) (lf 117110136283269) (lf 117110136283269)) (lf 9298023808194401697964) (lf 69825498701915) (lf 3260675)) (node (lf 123705863938193) (lf 127007486173319) (lf 7584161895) (lf 3244351)) (node (lf 3020201997) (lf 1712209) (lf 140203907735759) (lf 3506533))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11aa4b4c36d08d5 0x21e24b5c3730a02 0xb4c16e86a709e6 0x1cbc41987ea92db) (w 0x25c633686b292df 0x111a4b9c42d08d9 0x7ca4bac6890c92 0x1aca186c30d0622)) (q (w 0x20f43fc43118c92 0x152c4bcc82112ef 0x1f34238497b8c4e 0x4944bec72b0e22) (w 0x2606075828892ff 0x1e844c1c8490f99 0x261e41e883a930b 0x262e34489898fd2))) (q (q (w 0x26362dd84c10a2e 0x1bd437b87490331 0x19742b84749800a 0x26462f086b0931f) (w 0xd924c9c6570d79 0x116c22e85c50076 0x265621c86790d42 0x11b44cbc9830e55)) (q (w 0x266e03481251333 0x624cec65108d9 0x116c22e803b01ea 0x268632b845c933f) (w 0x19dc35049a38d42 0x269e2168448934b 0x20e44d4c849108d 0x26b64c388209357)))) (q (q (q (w 0xa224d7c61f0d12 0x194416e89b181c6 0x9e413b813a9367 0x8dc14e81c8936b) (w 0x26de36389a48393 0x1d024dcc5370ab9 0x26ee3f48741907a 0x26f633b86cd0d49)) (q (w 0x26fe3e688490f81 0x27063b988330e85 0x20b6388882d0ca5 0x24024e1c83d0f11) (w 0x240a480c6d30d8e 0x240648089670dba 0x1a924e2c8370f5d 0x21243f349c78cee))) (q (q (w 0x14644e5c8471393 0x273e4df844a939b 0x19a24e8c32103e5 0x20cc3b949d38d8e) (w 0x1c443f3851893ab 0x1c343f7851893af 0x1b3447f49d98f1e 0x2406480896312ca)) (q (w 0x1f4a4edc81f0c49 0x1f0a4eec809104e 0x27863f489df907a 0x146a4e4c9c90f99) (w 0x278e3e187070fd2 0x1e3c4f2c7f10fdd 0x27a64e1877093cf 0xafe24e82bf0259))))) (q (q (q (q (w 0x1f1224ec66d0d5d 0x11343a189eb9066 0x1ddc1454743828a 0x1aba4f6c7c90e1a) (w 0x27c623589ef8c92 0x1ac24f9c83d0fd1 0x1e2419949f58cda 0x27e633b86a293ef)) (q (w 0x271a4fdc8490f0d 0x1e1c19849c78d96 0xc2a4fec8470e22 0x27fe325826d0d5e) (w 0x1d12500c5c50d51 0x25e43134a038e1a 0x1d843f287b4940b 0x27c2503c1e30742))) (q (q (w 0x1d8a1f6c3e907da 0x1c923b1c1e30e0a 0x178435a47259062 0x2826279845c93e3) (w 0x282e26f84f10761 0x1dc2394c7050e51 0x244c00c4a0d907a 0x172c35449139132)) (q (w 0x1fc43bb4a0f89ea 0x112a509c7c91423 0x209c3e349ed93da 0x15242258a158ffa) (w 0x286609780d4942f 0x7ca50dc0f504f2 0x27ec4234317862e 0x28764fe86b493f7)))) (q (q (q (w 0x1f2250fc9e3089d 0x197c23e4a218fe2 0x28962d786a89447 0x1aca401c8491005) (w 0x19e42554a278ce6 0x28ae27485289453 0x112a516c4e10761 0x1d840f14a2f8ca2)) (q (w 0x110409a84aa8ec3 0x173412e86449463 0x27f64fe89909467 0x51251ac31108d9) (w 0x7ac13e4a37898a 0x63415982af038a 0x27564ea883e9473 0x1314173868d0512))) (q (q (w 0x282c4cf4a3b81c6 0x28f6419883e9417 0xa3451fc9d50d19 0x290e4f482889483) (w 0x291646c81bd114d 0x20ea523c7870659 0x292619689c39386 0x1172525c1bd1149)) (q (w 0x1982526c6610d2a 0x28fc1434a4f8d02 0xa22528c2e7098a 0x31400c4a538ca2) (w 0x116c22e847b0076 0x11ea52ac4370946 0xa6415a8a39019e 0x7ac3414a57886e)))))) (q (q (q (q (q (w 0x63415a81c50da6 0xe844e2881894b3 0x29761848a5b8be6 0xd0c1c284371415) (w 0x1f4252fc05d031a 0x298642687d19066 0x20cc3d24a6388d6 0xe64533c7eb14cb)) (q (w 0x1af2535c51914d3 0x20c437d4a6d8cee 0x29c6002875d14df 0x15442aa82130bb5) (w 0xbb417b81f294e7 0x1453787b094eb 0xc242f94a6f8742 0x29de33689710d5e))) (q (q (w 0x145253cc2cf0d05 0x2624346498b9316 0x29ca53ec51b14f7 0x20c43d84a7f86c2) (w 0x2a0e281846a9503 0x2a163e1883d0f45 0x13842554a878726 0x17442a94a898266)) (q (w 0x9ec33d86609517 0xd7c0ce801903e6 0x2a362e885510aa6 0x2a3e17782fb03e5) (w 0xc8a516c4f51459 0xb260b8816b0592 0x352191c7050e05 0x19f4330470384ea)))) (q (q (q (w 0xacc0f386ef04fa 0x10f41b180090bb6 0x1c1615883b114e6 0x1c141e881cb0aa9) (w 0x1c160c685110686 0x111c548c64d0a89 0x1fe638387c30ff2 0x1a04549c2770cc1)) (q (w 0x12a43414a95887a 0x33423b8a390cc2 0x2a5e02e816f02e2 0xad23eac7f10fa9) (w 0x145a54cc28f0532 0x1f343888a9b8fce 0x10b454fc46b153b 0x19e43304aa1897a))) (q (q (w 0x12fc07784489547 0xec42eb81f2954b 0x1aa435286790cf6 0x19a2553ca2d151e) (w 0x19b43464aa98916 0x2a5e0bb8a969557 0xa2a4f9c9f30ee1 0x103428c4aad8326)) (q (w 0x2ac64c4851a955f 0x2ace28b89e70659 0x145a55ac34f11e9 0xd0c1c24ab793c2) (w 0x2aee159889c9573 0xacc4534abd91a2 0x23742d888e4957f 0x2b0e524868c9583))))) (q (q (q (q (w 0x2b1614489e90659 0x1fa4563c40d0a35 0xec2564c83b0e0e 0x190c31e83f10b9e) (w 0x29ec28b4acb8686 0x2b3614e86c294f7 0x2b3e321820d0c75 0x2b02568c4850cd1)) (q (w 0x20ec34585af0aa6 0xb7c19687890e0e 0x2b5646888bb15a7 0xc4c0e282b10396) (w 0x19ac1828237053a 0x1740c686bd0d86 0x159c2b6856b0c2a 0x2b6652588d695af))) (q (q (w 0x2b2c47e8ad31195 0x7cc15881cb039a 0x7142d6866b0cfa 0xc6435e805d031a) (w 0x2b4e18282370626 0x2b6e11781cd0389 0x159c5668ad30d85 0x2b4e56b856b0ada)) (q (w 0x1a2a56bc67f03e5 0xb7c1998add9386 0x2b86155889c95bf 0xe141f8864311c9) (w 0x185c28c4ae38686 0x20ec3f786af0d16 0x1c44383870d108e 0x19b43c387890f1e)))) (q (q (q (w 0x2b9e2dc868a95cb 0x1a0c16783f902e5 0x1f34235842b0cc2 0xeac1d687e70e22) (w 0xd0c20683850a32 0x2ba6281868506ce 0x4c442e8acf03e5 0x9141994aeb82ea)) (q (w 0x219443b82df0c86 0x145c20784c515d6 0x2bae3c387e70a32 0x11ac2158a790cc1) (w 0x5cc57587110f9a 0xe141d583ad07e2 0x5c434283670686 0x2bae32188b294f3))) (q (q (w 0x227c1c283f914f1 0xa7c14c82a715d2 0x140c44e81c1053a 0x15ac02e818d0686) (w 0x159c2b68a4515c2 0x1ea63f887a894f3 0x1a2a53cca791171 0x211c41d86af0c32)) (q (w 0x1f9c3f487110e0e 0x103457285190666 0x140c33688bb05be 0x73457188eb11a2) (w 0x29e40de82b10566 0x159c2b6805d148a 0x2b960ba816c94f3 0x49c39ac70f0e69))))))) (q (q (q (q (q (q (w 0x29e45688ad895d3 0x49253ccad30ace 0xd3c2274ad9820a 0x2bbe1a7844695db) (w 0x22ea578c0e510c9 0x22ea579c1bd0562 0x27ac41f4af5837a 0xd24344844f15ef)) (q (w 0x2be62a985550b5e 0x20fc38487c515d9 0x1a34324844895f7 0x1c3441f87c915fb) (w 0x1f263b987770e12 0x2be43468afb11b9 0x23ac468866d05be 0x12f42b582b30396))) (q (q (w 0xac457a80eb037a 0x2bb446e4af58ace 0x1bf437d800495f7 0x1c243e2844895ff) (w 0x1a34144883f0ca2 0x1cb40934b018f92 0x2b4c57a88b89607 0x26fc5414b0594f2)) (q (w 0x18ea4dfc42d0892 0x8dc54b4b0787fe 0xaac0e281eb0472 0xb7c173889f10c6) (w 0x26fc45888a71602 0xd9c0758b050cda 0x1a142b5805d031a 0x2b4c53c8af5097a)))) (q (q (q (w 0x35625480d4952f 0x5b2582c2a71135 0xa9c44e4b098262 0x2a5c586c89b1617) (w 0x29e65698a7915ea 0x231254bc43d149d 0xb7c5804ad3869e 0x12f444d8af581d6)) (q (w 0x2c463b1881c961f 0x2c4e1ff85af0c7d 0x237258ac1050241 0x2c2c5874b17869e) (w 0x19b457a8af30cda 0xefc3444af3897a 0x22ec0de889a961f 0x2c6e0cf889c9633))) (q (q (w 0x2c5c0de834f1155 0x146c5338394963b 0x2c860dc81f2963f 0x22f42d886e51195) (w 0x1b9444f4b23918a 0x2c9e2d888b2964b 0x1de2594c13102b9 0x20fc344470f8e1e)) (q (w 0x1b943e28ac10e12 0x78a3e2c8d115f6 0x1e8c1c94a7194e2 0x1604206870715f7) (w 0x1b9434488cb1076 0x12f445e8b2315a6 0x3ac25e87c49647 0xd9c53c866d1646))))) (q (q (q (q (w 0x2c8e155889e8f8b 0x22aa3e2c7c5037a 0x2bcc3e288f50566 0xf540b088668f8b) (w 0xe401a855114e6 0x7940f681a9007a 0x1b9419b82ab038a 0x227c0e58685031a)) (q (w 0x2be416982e70396 0x7b633680eb1602 0x7b445e82b31135 0x15ac2b3805d0f8a) (w 0x7b657984bd14f2 0x1a0c0f582a70389 0x10fc13a83a70cc2 0x154c01e801906c6))) (q (q (w 0x1740c683430aa2 0x12a40878172866f 0x7ac11c82370d06 0x1aac342818d038a) (w 0x10fc13a8661054e 0x6342aa81a70032 0x79459285da8f8b 0x1f141e882a7038a)) (q (w 0x6341a185a70562 0x1a142b5856700ba 0x1f160f68af314f2 0x67c1b183a9066d) (w 0x1f142a88553007a 0x159c1a186ab03da 0x1f1634284450ad6 0x21542068069163d)))) (q (q (q (w 0x8e411780b51166 0xcdc33f86cf03e6 0xea41e383d30cc2 0xd8c037843f04ea) (w 0xf40cf81a30032 0xd0c2a885530692 0xcde02e818d06ce 0x146c1d4c40d1165)) (q (w 0x1c1c3f488b90d9e 0x198433586891076 0x69c00c843f04ea 0x16bc02e818d0686) (w 0x22f636788b884eb 0xa9c0e281e50bb6 0xac413a855507a2 0x1740c683370b4e))) (q (q (w 0x1f2414442758d0a 0x3ac3e4c64b066f 0x226c57acaf505be 0x22e43698af9913e) (w 0x154a592c4bd163f 0x1982382c4450e0a 0x7cc21f867f04f6 0x1c140d0819d0032)) (q (w 0x63428883430dde 0x240a382c8fb00ba 0x2bd43828b2b8d9e 0x2c9445d84bd0d0a) (w 0x2c940de81b90566 0x15ac2b387c504ea 0x29e425e837b088a 0xd3c543844e84eb)))))) (q (q (q (q (q (w 0x25844a38581081a 0x1f1620683928e0b 0x1f1c38587a70b02 0x23d455a88fd089e) (w 0x2caa382c7050da6 0x2bd40f687050dca 0x12f41b3827f01d6 0x78a382c27514f2)) (q (w 0x2bdc224470b8eba 0x22e40de88ea91eb 0x2ad63238544950f 0x2c9637282b1113d) (w 0x1bba595c7b10741 0x1aac3428511055e 0x29e457981ed164a 0x270e4e1869083db))) (q (q (w 0x1fb4412c8271049 0x2c96533839295e7 0x2cbe2c08b2d8a36 0x22ac598c40d069e) (w 0x1b3c59ac8b31667 0xd9c15888b9097a 0x232c2068b2e966f 0x233c4628ad30d9e)) (q (w 0x9d438281ed166e 0x7b61b38a79097a 0x9d61a785810725 0x1c1636386cf12bd) (w 0x1c144b386d912c1 0x71433d8a928e0b 0x2b3c11781cd03e6 0x22e2462c18d0c86)))) (q (q (q (w 0x12aa597c8cf0562 0x2ce633e8b378266 0x287a59dc6c7150d 0x20f43964b3d881a) (w 0x83c0d44b3f8ee2 0xd8c1e786a90526 0x2a625a0c551007a 0x25dc3d14a998396)) (q (w 0x2d025a2c54b1687 0x16044bd4b478ba2 0x2154459824f0826 0x8bc017834f016a) (w 0x7cc0d688ab0472 0x175c2e583d90796 0x16b40c9818d0b5e 0x18ec59a41ad8cf6))) (q (q (w 0x25ee1b384ad0792 0x2cd6149820f0355 0x2d1c0d6897b0d52 0x198433c85ad0762) (w 0x6341a183251532 0x7120d6c1cb088a 0xabc15581ab03ca 0x6ae44f81cb031a)) (q (w 0x72c222818d1682 0x6ae0e581aa92f7 0x2a640d480091471 0x19e43308299051e) (w 0x84c0d585d10762 0xd0c0d6897b0b4e 0x11cc0e5805d031a 0x15ac2b685670cd2))))) (q (q (q (q (w 0x28bc14541ab86f6 0x1c1c3b887c3035b 0x25ee14f847a851f 0x6ac0e58665113a) (w 0x12b41b38b329473 0x154459a86a71166 0x195c21f8019007a 0x1740c683431472)) (q (w 0x1b640e5856b0ace 0x2d1413a4a398356 0x22ac206834f0b02 0x10f41d885d11166) (w 0x169c2d786930cc2 0xd0c0e58a991472 0x64c1bd856b06ce 0x6ae0d586d90dba))) (q (q (w 0x1ba51cc3490aa1 0x3ac1454a99805e 0x287c2e28b1c966b 0x231425f863d07fe) (w 0x19a44338473039a 0x239447186d9154e 0x1740c6834301d6 0x15ac1bd81bd0372)) (q (w 0x287a5a0c5670ada 0x12fc07285c515a6 0x2314432863d07fe 0x19a45538473039a) (w 0x2d0446488cb0db2 0x159c02e818d0686 0x6e41bd856b0ada 0x12fc59848658562)))) (q (q (q (w 0x1e9a464c86711ba 0x232e39887a7904e 0x9f2569c0eb15e1 0xb340f940d181a2) (w 0x1a4c2e984ab0cc2 0x2a342a983b10d3a 0x9d44658120951b 0x22ec46e840d01d6)) (q (w 0x154c2d38a8c95e3 0xd0c23d810515e2 0xd2450f4a8d86ce 0x9d4542844a95e3) (w 0x3ac54588dd163a 0x238c45d840d0762 0xd0c546842b087a 0x159c02e818d06ce))) (q (q (w 0x6e40de837b0ad6 0x21940d582b10cca 0x155425f8af0950b 0x103456988c910ce) (w 0x23244718aa69193 0x6e44328a850562 0x6341b38343037a 0x6ac1bd856b0ace)) (q (w 0x5c40ba885490cb 0x1c1c3e1844e9193 0x146c2aa87e90692 0x218c25f80e51666) (w 0x1e2c1984a85881a 0x2bc609882d0951b 0x1a9c1d885d703e6 0xd0c5168657087a)))))))) (q (q (q (q (q (q (q (w 0x199423d88b1151e 0x2a9c14e829f0532 0xdec0c683430382 0x22c42b3856b150a) (w 0x21940d5889d06ce 0x28b603488548357 0x49c542c96f0a35 0x2c762e98552954f)) (q (w 0x1aa2599c3490895 0x23141e48acb0412 0x7cc45985d700ba 0x16b433c867b0762) (w 0xd0c33282990cc2 0x1b644594b41831a 0x159c5a0847a968b 0x7041bd856b0ada))) (q (q (w 0x2d165a286689683 0x11d45a0447388e6 0x22742b38473168a 0x1aca0d5c8650356) (w 0x277c39644738c96 0x1bdc37a800490cb 0x23a40de88b68deb 0x6ae0f681ab0def)) (q (w 0x145a0f6c9830edd 0x140c5504b41897e 0x2d1608284709543 0x26fc46886d311d5) (w 0x2d1e25e80eb15ea 0x16bc5608b1b0aa5 0x71411b86c49637 0x2b24344866b0562)))) (q (q (q (w 0x63445d88e51636 0x15ac2b6856700ba 0x2b5a58dc6cf097a 0x6f45824ad78b5a) (w 0x482582cb2f1636 0x41458dc44910ca 0xd9c5508b04965f 0x26fc0de8b1e9543)) (q (w 0x2a8413f80eb168e 0x23c24dfc4bd06ce 0x26fc25e8af5157e 0x230a550c1ab14f2) (w 0x29e44df8aa10562 0x26fc45381ab0dee 0x1bde0d586f714f2 0x1f0438887cd08dd))) (q (q (w 0x6f445c49bf8892 0x112c1c785189543 0x1cac3e087e7024e 0x140c54187cd0e22) (w 0x3ac1b3842d1676 0x2c1609983b0957f 0x1e2c58fc8330e5d 0x29125a3c1211677)) (q (w 0x18456c4a45957e 0x215c0ba80b902e2 0x1f9c28c83ff0826 0x23943e687110e56) (w 0x22e41b385031506 0x71411c8237045e 0x63415388670562 0x1b645228b1900ba))))) (q (q (q (q (w 0x10b40d586f70d8e 0x140c54e8a82845f 0x10b411784bf150e 0x8be37b86c706ce) (w 0x2c6411782b1114d 0x8be0d586f7148a 0x2b6a209c6770d7d 0x10b454146f7831a)) (q (w 0x2a7625f8866948b 0x11140d5822f1551 0x22720d5c5670a22 0xbf2117c1b90382) (w 0xc1c5884abf842e 0x1abc359822b0be6 0xe141f88aea95b3 0x159c02e84650686))) (q (q (w 0x1f9c5574adb8ada 0x2c46033812695d7 0x143978b1981ce 0x1bf43f586fb0e12) (w 0x78c206875d0a32 0x7cc0fa887d1136 0xc242d6867b0b42 0x42433086af060e)) (q (w 0x10ac32484350622 0x211c2358471067a 0x140c57587110f9a 0xa64153856b06ce) (w 0x22e402e818d038a 0xa742098adb0ebb 0x1740c6822f038a 0x227a56dc89f0ada)))) (q (q (q (w 0x71414e84130eba 0x15b402e818d045e 0x1c443c383328ebb 0x2a0c35287cd05a6) (w 0x2314215865708a2 0xeb41f888b91166 0xd9c1a1848b070a 0xa7420984650a22)) (q (w 0x91402e818d038a 0x159c11786690ad6 0x227c3ae8adb0ada 0x11462328ae2875b) (w 0x215c1a480690729 0x1d760a3817508c2 0x219c164817309e6 0x26cc2158105060a))) (q (q (w 0x1e9423584710622 0x1c243e688470ee2 0x1fa43f587110e0e 0x22ec20685190fce) (w 0x29b4475850311a2 0xd0c245838507f2 0x1144232851106ce 0xeb40de82b1039a)) (q (w 0x159c334856d00ba 0x6ac46b41cd845e 0x2362228c1bd075b 0x19a40e68451090a) (w 0x229a228c567037a 0x114445288c5890a 0x159c33481ab039a 0x11461598ae0839b)))))) (q (q (q (q (q (w 0x292c1d641cd839a 0x140c46c41ab8356 0x9f40f883b0875b 0xf3c06784dd03e3) (w 0x292e22f8a4d08ba 0x13bc26e81f10cc1 0x6401d845b0d2a 0x10dc23d8a4b018a)) (q (w 0x6341a1837b090a 0xeb40f8c56b00ba 0x292e21b847a875b 0x29360de829f114e) (w 0x140c1d681bd118a 0x231633281cc875b 0x218c56dc4f3133d 0x1dc454189b30856))) (q (q (w 0x1fa438887070f9a 0x226c20685190fce 0x22cc44f834306ce 0x1b7402e818d149a) (w 0x7340d583ad0db2 0x1462462c8c5037a 0x1e243f483330c36 0x26cc35787710e0e)) (q (w 0x1f344238a830c92 0x7c446c461b85ba 0x219c2158ada83e3 0x1c443e6861b1506) (w 0x239420685190fce 0xd0c0f888d11176 0x1b6402e818d06ce 0x1b7446281ab075a)))) (q (q (q (w 0x1d740b94a4d839a 0xc44082830502e2 0x1e9454184710856 0x1c4438487cd108e) (w 0x103428c87e70fd6 0x13cc1b388d911ca 0x10344eb861a8ebb 0x219c0f888bb11ca)) (q (w 0xe141fc88d10eba 0xeb44628a4d090a 0x1b7402e83670686 0x7c60d581cd0db2) (w 0x7c41d6c6c711d5 0x1b1c0f88aa1039a 0xac458541cd839a 0x15520e6c1cd03e3))) (q (q (w 0x1944237461b86c2 0xccc59d81248ebb 0x275e18f86c4918b 0x2c4a526c0e7024d) (w 0xccc28c868b048a 0x2b6e3c387e71072 0x295c3308a5514b1 0xd0c47188d10566)) (q (w 0x10dc242805d031a 0x295e082847a94ab 0x20ec383872d0242 0x219c07184c50d1a) (w 0x23a447182df1416 0x6341a18a55086e 0x23a2505c48500ba 0x15ac1bd8a0b0cda))))) (q (q (q (q (w 0x282e0d581f1039a 0x56a52ac05d1571 0xfe41c24a59825e 0x28ec433817702e2) (w 0x25c43288105060a 0x1f344238a8308e2 0x140c33683670686 0x1c44575417791b2)) (q (w 0x144430a86ef02ee 0x73447486ab00ba 0x5de50588d90a06 0x4c434180d10cc1) (w 0x29541d583f902e6 0x4141828a3b10ce 0x11c44b8842b0ca2 0x1c443e688471506))) (q (q (w 0x1b9446882df15b6 0x2364281817711ca 0x282c474866d11c6 0x159c0c683670d56) (w 0x7c40e6856b0ada 0x5c40ba885682ef 0xcb41998305049e 0x1fbc082870d0f1e)) (q (w 0x2b7a505c51908e2 0x215c53f824f1582 0x19ac09781750032 0x23a4362817302e2) (w 0x12571c8e511c6 0x1ec437e86fb1632 0x1fbc28d84c10742 0x1e3c384870d0e5e)))) (q (q (q (w 0x2b8c182832d0f16 0x234c08281070212 0x23a416f88e11106 0x2ea37dc8e5081a) (w 0x215c0ba807d04b6 0x1cbc092806100d2 0xcb40f9878b0e12 0x1bf647183050632)) (q (w 0x215c034824f1189 0x46c066816f02ea 0x13f437d86fd15c6 0xb7c1b383431416) (w 0x239420688d911d2 0x46e03e80b6819b 0x1b1442b8ad702ea 0xccc1828245049e))) (q (q (w 0x1f343888787065a 0x239447482df019a 0xa24325868c819b 0x1c1c3b8883b0df7) (w 0x146c397c7e90dfb 0x33443380e3098a 0xdec206889d0372 0xe8c1ee83f907e2)) (q (w 0x15b42b3805d031a 0x234416f88e50ad6 0x1e2419640cd91d2 0x1dc43628707060a) (w 0xb7c51d82890cd6 0x2d442b477181c6 0x28412283ff00e2 0xccc28d8a3700c2))))))) (q (q (q (q (q (q (w 0x1e243f48745024e 0x210c383870d0e5a 0x1cda3d8c4c51076 0x1d40968713106a) (w 0x7c126840b0936 0x145c1468a370286 0x27c09383330a36 0x1e243f487730e8a)) (q (w 0x1c3411c809d0e5a 0x210c3d887070e12 0x9b4346883b107e 0x13143b8864b04de) (w 0x297a386c2df01c6 0x1c344338a55090a 0x1b3c46888e5019a 0x23a447188eb0da6))) (q (q (w 0x6ac0e6856d00ba 0x284414440cd82ee 0x1c3609081778e66 0x11c4389c9c90a31) (w 0x1d1646581248e6f 0x2da3b8c2ab0199 0x1dc444f47b184c2 0x118a3b8c0cd037a)) (q (w 0x73445b47ef86c2 0x25ea462c0cd037a 0x3340d58485086e 0xd0c4cf886292f7) (w 0x23224cfc05d031a 0x49c199851b0142 0x1c1c39687890fd2 0x12b427c868d1076)))) (q (q (q (w 0xa744cf82df0a22 0x19ac32b8665053e 0x29541fc83ab0746 0x6f43b888c512f6) (w 0x23260e681ab019a 0x22ac1c985811165 0xd840868018933f 0x2c9c45549c98686)) (q (w 0x272632b84611392 0x218c0af80af02b5 0x79c16782c504ce 0x2724367863f0d06) (w 0x1a3434584ad0b5e 0x2be33585ad064a 0x18fc34181e70bb9 0x267a2eec5ad0d9e))) (q (q (w 0xd241b085dd0752 0x19442378858933f 0x64c01a8287016a 0x2841d485dd0aaa) (w 0x267c23084ad0a36 0x184122810d0032 0x1fa43b981250666 0x1f3439687890f46)) (q (w 0x20fc38887070e12 0x41405788391076 0x195c16f83670686 0x5cc0a48170815f) (w 0x199414e845d09f2 0xfc446480d7015e 0x29541d183ab07f2 0x1740c685110cae))))) (q (q (q (q (w 0x7342b5856d0ace 0x3340e081bd0356 0x2be4bd8771118a 0xc9428889d70ddd) (w 0x177608281708293 0x22e2383c6cf0751 0x1c1c384c8a70a06 0xdec3f4851b0a2e)) (q (w 0x19b445e81488e0f 0x20f441d868d0cd6 0x3340e6856d0e0e 0x1982383c8c505be) (w 0x29da388c43b04f2 0x20dc4248819108e 0xe8433687af15b6 0x228445788b90e12))) (q (q (w 0x2bc0a486150d9e 0x1c1c26284c10962 0x156c06688c505be 0xf740e6856d0ace) (w 0x3d450c40af86f6 0x1c1e21d8a1a8293 0x2be0f880af1135 0x7c405787711135)) (q (w 0x1dc618c86c4815f 0x2bc0de80cd1175 0xab445b40af83e2 0x29e43b9c8e9019b) (w 0xe12057c1cd015e 0x226a0e6c34315a2 0x25ec41dc8bb055a 0x7340f88343070a)))) (q (q (q (w 0x1742b381ab015e 0x210c3bb86fa815f 0x7c620687368357 0x2e405883cd0849) (w 0xf3636c8642870b 0x2a9237dc13302b5 0x211e21684bf13c6 0xcde17380ef066d)) (q (w 0x1a2242cc0c702d5 0xb3433048bd8b62 0xb9434542cf859e 0x27143f148c58b72) (w 0x143e28788c98742 0x1dc2161c2c305fd 0x8e404e47718cfe 0x267e173886892f7))) (q (q (w 0xc0618081e70605 0x6340e282370d85 0xc1456a423780ba 0x2b5c56588e90d86) (w 0x16b4335867d0cee 0xacc0e586bd031a 0x1bdc11b82b10372 0x1742b685670ad6)) (q (w 0x23ac11bc56d159a 0x2c1211bc2371542 0xd0c0b8816d07f2 0x15541e885528607) (w 0x15ae5a383328acf 0xcca37bc43708bd 0x132c19b49c585c6 0x22a40de88da866f)))))) (q (q (q (q (q (w 0x2bc11b8a870da2 0x272642487f6846f 0x278e17384cb1601 0xa2c505c64f0a8d) (w 0x1e4c41987790ff6 0x1a323bcc845107e 0x3bc26589a715ee 0xf2c31e4a1185ce)) (q (w 0xdec2454a1b8c86 0x297e326855c9477 0x132c4d34a7788de 0x10441cc4a7981ca) (w 0x2a8604980b8950f 0x1122566c5e10d5d 0x20cc4264ad58996 0x2b8e29d857295b7))) (q (q (w 0x1e8c1cd4b058b0e 0x28f651e87fa9627 0x10f423c4b278d16 0x2d260888912968f) (w 0xbae17582f103e5 0x19b426588f50d19 0x201247ac0e505e3 0xfdc3084b4b907a)) (q (w 0x2d3e1088160969b 0x2d462f685ef140d 0x15c25a9c64d0ac1 0x20cc4114b558a76) (w 0x10b41b689be96af 0x2d664bc8620937f 0x1a3a5adc6470ab9 0x2d7e2268b5d95ee)))) (q (q (q (w 0x1fea5b0c3550b76 0x1fc43ff47fb9066 0x285650a854496c7 0x202256dcadb100d) (w 0x2d2c3e14809904e 0x2d2e20b85308f87 0x14b25b2c4eb0a65 0x16c43454b6789b6)) (q (w 0x2dae1b3857696d3 0x209c3fe4b6d8bbe 0x1e965ab87a48ffb 0x56a5abc4831495) (w 0x17143514b6f8262 0x15244e487cc96e3 0x14dc1b6834f08de 0x272602985728f9b))) (q (q (w 0x2dce34489ad0c4d 0x1afa5bac0310aa9 0x10441cd4b778caa 0x2dee1e5853296f3) (w 0x125bec3d9010d 0x19b45b943238646 0x2dfe1b6856296e7 0xc5a5c0c09302e1)) (q (w 0x132c3464317863a 0x18943d28398863b 0x157a5c1c4110bc2 0xb143304b858a6e) (w 0x1e463c98790970f 0x15825c4c4230175 0x9a25c5c36d0a6e 0x2d8c3994b8d840e))))) (q (q (q (q (w 0x10b447a454b8a96 0x2b6e56d86b496c7 0x1172403c833100d 0x3bc56a483389ca) (w 0x2e4629d856e971f 0x2b5a5c9c20d0aa5 0x2e5636186c10c02 0x2a061d08a810f2d)) (q (w 0x17e43b889d11729 0x2e5e32a855693a3 0xc643604b998d42 0x25ea5cdcad703e6) (w 0x63c13e497b80aa 0x16b62d6868284fb 0x183a309c5a90c25 0x16a4306460f8b52))) (q (q (w 0xe0e1a183828c1b 0x14f21c3c343070d 0xd14221453d868e 0xd8e1a083628887) (w 0x7121b2c34106c9 0x6340e341c5831a 0xe261a18388838f 0x1762308c5a90c21)) (q (w 0x169c2ed45d98b4e 0x6a60c581a88b4f 0x7220d7c18b035d 0xb3406841c9831a) (w 0xb362d48b4c81a3 0x17022d4c59f0b85 0x167c2df45c18b3e 0x6d60c281b48b7f)))) (q (q (q (w 0x9c20c2c1850365 0xce41ac4187830e 0x9c619d83788367 0x17da1acc5a10be9) (w 0x16842f943798b42 0x14e62d185388b87 0x2e2a0ccc1830331 0x7a456545db8afa)) (q (w 0x17ce07789e283d3 0x2d82181c1790605 0xebc4ca45f5898e 0xfb628483ec875f) (w 0x2e0a2fbc5a116a1 0x60c3a446838afe 0x1c0638080048307 0x1237cc6f90009))) (q (q (w 0x1c8406140058dfe 0x30e39180c28dff 0x78a390c75903c5 0x1d7c0f147238eb6) (w 0x8b63b2822c83c7 0xe820c3c76d030d 0x1ebc1d047498f5a 0x1d6e3d983a08eb3)) (q (w 0xe823afc7b50741 0x1ee41e243a18f6e 0x1d963dd83ee878b 0x127a1f7c7bd07dd) (w 0x1fd429c449f8fb2 0x194e41786528a73 0x127a3b2c8490ec9 0x20f437f449f9092))))))))) (q (q (q (q (q (q (q (q (w 0x194e41e86528dff 0xfba38ec8270e39 0x1fc439943ef904e 0xf163f883c48e67) (w 0x1c7a3a3c7930e8d 0x1e4c061471f8f26 0x8b63c9822c8187 0x1c823b6c8350ef5)) (q (w 0x20d43a44721906a 0x1be641b86f88e93 0x1d62391c8370e45 0x20c43a54759906e) (w 0x1d4e41887528e97 0x1e623bdc8310f2d 0x206c00247939036 0x78e40d81e2800b))) (q (q (w 0x1c5a3adc81b0eb5 0x1f9438d47178fca 0x1cf63f2873c8e37 0x1e7a3cbc7e50f35) (w 0x1f943ef47998fca 0x1c063f287008f37 0x1e0a3afc7e50ebd 0x1e143a747838f0a)) (q (w 0x1cfe3c2873e8e9f 0x623abc7850ead 0xd0400c4345868a 0xd0e1a180188683) (w 0x621a3c3470031 0x228c00c43a5874a 0x1e7e48380188f0b 0x623d6c8ed0031)))) (q (q (q (w 0x235400c47af9212 0x1ed645f80188f67 0xec200cc86b0031 0x222c1d84017802e) (w 0x3600683b08f6f 0x1eda009c0130761 0x64429e43b19126 0x3460c780d08a7b)) (q (w 0x14e21a3c191068d 0x21fc3c241898312 0x1e16446879e8a73 0x1eba3cfc8870f59) (w 0x22143d947ad911e 0x1ece44087b48f5f 0xeba00cc8610031 0x15f43e643af874e))) (q (q (w 0x9bc1368a708f6b 0x4c00b89128f6f 0x15ca3dcc957001a 0x97417e47bb837a) (w 0x1aa435086450cf6 0x1a923dec5930b8a 0x1f662ec87cd842e 0x118c3efc3d10cae)) (q (w 0x1f9627289a308ba 0x11c421a836f15fd 0x1f6435047f188da 0x1fd620b85288fb3) (w 0x206e2fc81bd0ae1 0x261c2a386470d11 0x10bc537482792ee 0x394227482f8862))))) (q (q (q (q (w 0x20d6206839a9063 0x20de25f80e5143d 0x49c41ec865089d 0x277c51782889093) (w 0x1f245804865941a 0x21ae33b86c08f93 0x97e12f825703e5 0xe82443c4ff144d)) (q (w 0x187a445c4050816 0x195c23e488f8b66 0x189435685189127 0x19e421e8a889147) (w 0x235639a882a917f 0x228e3f9882b1145 0x1c9e08580050e4d 0x23b63af88150b51))) (q (q (w 0x13fc44389cb0a2d 0x13fc28b4907895e 0x24224cac4af1213 0xf5435249098966) (w 0x289e06c870093c7 0x1572538c84f0d5d 0x2b2e29b8a898bc2 0x3400980170f3d)) (q (w 0x2c062a186268f3f 0x2d364fc85af0c3d 0x2d46046807d0161 0x25625b0c40b0a35) (w 0x25662cf85a50d16 0x1a225c1c66d16d1 0x19c43464b8b8b4a 0x43c08a8912973b)))) (q (q (q (w 0x2d2608c8b48973f 0x2e8611082230d61 0x2e8e11082230d69 0x17025d2c0d7024d) (w 0x2e9e2cf87491022 0x170c3574ba983f6 0x2eae39087668b87 0x29b23dfc7490f7d)) (q (w 0xc7c4354bad8d92 0x1ca639483a0975f 0x2e2a5d8c6c910d5 0x7e43484b8b8b3e) (w 0x2ed616b8b9c9767 0x2e125dbc04b0ac1 0x15725dcc223043e 0x2eda5ddc3e507d6))) (q (q (w 0xc7c3604bb78092 0x1dae57f876a977b 0x2caa5dfc5370a89 0x36426a4bc18802) (w 0x1d6c57f87dd01ba 0x16843574bc39656 0x19d43594bc58b4a 0xf042a24bc7860e)) (q (w 0x2f2e21b84609793 0x1a825e6c2d30659 0xf8c3574bcf8b5e 0xcb25e8c5050a32) (w 0x2ad43454bd3860e 0x2f562008398956b 0xe6a5ebc03d0681 0x2fc2244bd9881e)))))) (q (q (q (q (q (w 0x7ec5d940bf81ba 0x2f6e1a48bca9767 0x2f425eec7330241 0x62c5eb4bdf8c8e) (w 0x2f8608b82a297af 0x1ac23cfc8fb0f3d 0xf3c27c48fb8cea 0x17fc5364be388be)) (q (w 0x2f9e2e689f897cb 0x106c05b42f785ee 0xdec1fe4be9812a 0x2fae04a841b0bf6) (w 0x2fb63af88150b7d 0x15c25e9c2d717a5 0xe6a5f7c5fd0382 0xc2a533c51914ce))) (q (q (w 0x2d2423d47818f02 0x2fce21b848097e3 0x2f2a534ca690a35 0x1fcc1a48735174a) (w 0x281a5d2c51914ce 0x1e2c1964bc7978e 0x2cec0934bf5963e 0x13d427087b89677)) (q (w 0x2fe633d86a697ef 0x2fee39887a70735 0x1aca5fec353072d 0x19e43dc4bff9352) (w 0x300e51e85449803 0x7ca602c5df0d5d 0x19ec2b9856f0476 0x1aa435285cd0caa)))) (q (q (q (w 0x117c1e78364980f 0x5d40594c0988ba 0x29265248aaa9817 0x21ac536823f1735) (w 0x17f42ba42f785ee 0x303e3368a7a981b 0xd92608c01317ad 0x19542b84c13801a)) (q (w 0x162c36785f90d7a 0x1af432a856e982b 0x30542fc80af182f 0x2e5260ac6cf0b16) (w 0xb8c5614c198642 0x2b741964ac3898a 0x141427f875e95bb 0x141427f8b2a9837))) (q (q (w 0x10dc242845c983b 0x30863678ad0983f 0x1b124fcc6c713f1 0xfc42124c2387ee) (w 0x309e2628516984b 0x1462614c3670901 0x15ca615c12712de 0x23a2616c4810cb6)) (q (w 0x16c43fc4c2f897a 0x270c19947f9897a 0x7124e1c2e10b72 0x30c62b9856f0476) (w 0x14f2546cb1f1519 0x2784224453d8b56 0x183a4f0c5170b57 0x21ac5368c33847e))))) (q (q (q (q (w 0x278e4f189f8986b 0x27f261bc9e50a2d 0x10fc1a249fd8cda 0x145c4e586ae9873) (w 0x172c27789a49877 0x30fe04980b6987b 0x310630083210d7d 0x19a2621c08d0161)) (q (w 0xfcc3084c458d9e 0x2f660348bd8988f 0xcc2624c0e515a9 0x16ec2a24bb99772) (w 0xf441b24c4b869a 0xcec19c8392989b 0xe4c0318270989f 0x2eee5dd851884e3))) (q (q (w 0x942138c2710735 0xf7c2ae4bab9756 0x2eee5dd8c5187c6 0x2da1acc81906b1) (w 0xcca015c0b90056 0x163440d4c538496 0x15bc11b85709037 0xb7c3454c558d56)) (q (w 0x31661fb838698af 0x103c28c4c5b8aca 0x178433689ae98bb 0x5ac11e809c935f) (w 0x54c043409d82da 0x2e4105803307ae 0x1b7c35041538166 0x8f627284628417)))) (q (q (q (w 0x2ad21ebc5c50d41 0x19345af4c5f8b62 0x28842264b5f8c8e 0x1a3c2a286490ffe) (w 0xfc455c4c6196be 0x319662d86bc98c7 0x1562341c36d0d05 0x1444e44c678b5e)) (q (w 0x27264c1846c80a3 0x1a4262fc2df18bd 0x31a616f85b11806 0x71a635c64914f5) (w 0x31b602e823b0ada 0x1572637c98312e5 0x146a638c5e306d6 0x14e2639c62515e6))) (q (q (w 0x2ac43484c75809e 0x2d4e5a989689563 0x31de2e481a30aa5 0x31e62b780af0ae1) (w 0x154263dc53b0aa5 0x14e263ec5870a76 0x14e263fc10d0226 0x3dc29c40f381e6)) (q (w 0x70c58240ff81fe 0x20c61a788309903 0x26f2641c36d08e1 0x31e217ac2f509e6) (w 0x1aba4dec5870a76 0x4241914c858bce 0x2cac1d087f1020e 0xda41f68764990f))))))) (q (q (q (q (q (q (w 0xfb64d489830bce 0x13da3b2c9dd0ab9 0xd3c50b49dd8746 0x322e09481429913) (w 0x1a0a646c6d30d81 0x1a45bc4c8f80d2 0x260c4018a7696f3 0x31be637872a94ef)) (q (w 0x112a648c4e50d51 0x32561a78c93942a 0x151a64bc069150d 0x3ca64cc5370af6) (w 0x262434840f381f2 0x262626085b7158e 0x2ece1708bb30665 0x1dda64dc53b0cc1))) (q (q (w 0xec22e4bdd97ba 0x20f40904c9d88b6 0x328607284bf193f 0x328e07284bf089d) (w 0xa225a0c5031681 0x18043614ca59426 0x32a61208170994f 0x5ec2954cab8d86)) (q (w 0x32be211852e995b 0x26c0b84cb18dbe 0x32d62fc86bc9967 0xa2265bc5ff0d85) (w 0x84c0d44cb981de 0x32f630285769977 0x1a8a65fc4f30d4d 0xbce2e9867705e6)))) (q (q (q (w 0x3102660c70f0511 0xc843604c418cee 0x331636d86771987 0x2002663c4190a61) (w 0x265c09048018e1e 0x3326242847a932f 0x50a665c99708dd 0xa224e0c2891382)) (q (w 0x21aa666c82d0ede 0xf3c22f4ccf8d8e 0x2f8c22e4cd188ba 0x334e1bd847897c7) (w 0x157440587a9189d 0x335e2c5866899ab 0xcc266cc5870cd1 0x138c2314cdb8f22))) (q (q (w 0x337e0bd853099bb 0x338623c805b08f5 0x3382671c0eb0895 0x1202672c437090a) (w 0x1b8c3344ce7822a 0x17142a94ce9890e 0x33b61b1855499d7 0x187a677c05908f9)) (q (w 0x6a24bcc54512f2 0x5e42964cf18baa 0xce419e8ce299e7 0x33d6149855299c7) (w 0x268c11e854d0cd1 0x17142e58364847b 0x33de03481248a9b 0x30ce35e8c330d81))))) (q (q (q (q (w 0x226182808902e1 0x338267cc37d0901 0x2dec3544cfb8cae 0x33f6273845c96f7) (w 0x169a67fc43b08b9 0x14ec2aa4d018432 0x3416652844a9a07 0xf2c22d86570d41)) (q (w 0xb845734d07878e 0x13ac0bc852a95cf 0x93c20886249a13 0x343610b85a69a17) (w 0x3352687c43d19c1 0x178419f833b0afe 0x3446532878a99ab 0x25a42bf8985189d))) (q (q (w 0x1ad24c2c33d081a 0x1fc05d4c4f939a 0xbe45b84d138842 0x1b246204d158cee) (w 0x24344448baa9883 0xbde36482f69113 0x11ea486c38708f1 0x32ec2a84bab887a)) (q (w 0x346632d8d178aaa 0xcca68dc2dd0659 0x1b7c5004d1d8f22 0x171436486a09a3f) (w 0x12b45e74d218cee 0xa0c3294bcf8a8a 0x3496272845a9a47 0x1394693c6cb1349)))) (q (q (q (w 0x34ae13582889a53 0x2a2619f833b1511 0xa8a696c2110351 0x34c632f8d2f863e) (w 0x1e12699c2df0659 0x248c009800d002e 0x11ec1c08c389247 0x1fc0ac4c3988fe)) (q (w 0x8d43084d3589d6 0x17f412a863c9a6f 0xe8269cc6a9151e 0x15d269dc3c1092a) (w 0x12243344d3d8bf2 0x350601e81a89a7f 0x154c6a1c551041e 0x280435086551a8b))) (q (q (w 0x6126a3c6d90b8a 0x35262ae8561044e 0x30ea6a5c53b0f75 0x31c261dc4bd0cda) (w 0x2a3c5fc4c718afe 0x3c41914bf983e6 0x31442c40df81be 0x136421e8a2881e3)) (q (w 0x353618b841290b3 0x1a8410b82c103e5 0xa4413e4d4f8d4a 0x1edc14442918192) (w 0x66c12d81da8f6f 0x16246a54d5180da 0x9041fd860e9a97 0x28d62818a349aa7)))))) (q (q (q (q (q (w 0x1ed261bcc370eed 0xb8c53d47b5885a 0x2fd40904d55898a 0x355e2068a6897eb) (w 0x53605c814d0169 0x2d526acc34f0a91 0x27bc2364b558382 0x356e0d3836293df)) (q (w 0x104a6aec1a31639 0x2b6c2af4d5f8bf2 0x35861e8836295b7 0x358e36286570901) (w 0x359633685030d5d 0x30326b3c40f0a35 0xfdc55c4c0d8372 0x1eec6b5c5711ad3))) (q (q (w 0x225c156887c9adb 0x17e462a487d9106 0xf6410c85d89107 0x2d8625d8b60912f) (w 0x31f26b7c4ed0d49 0x195c2304d7188ae 0x35d61b38a829ae7 0x2a0a6bbc2531541)) (q (w 0x35e65e883df0c92 0x27ba6bdc27715e1 0x11225b6c47116da 0x162c4414d7d9426) (w 0x35fe25e87c89107 0x1aa26c0c03d06c5 0x10743224d838b9a 0x13a45bd4d858b96)))) (q (q (q (w 0x10dc241883296f7 0x62619f81889067 0x332219fc3d91a01 0x1b341794cc9886e) (w 0x1b363648d5e85e7 0x3452680c3c91a0d 0x5fc69a4d078d92 0x34d62cf8d3a9a2b)) (q (w 0xeba606c58d1819 0x15ec56543af89ba 0x278e33b89e29597 0x270a476c59f11d9) (w 0x14241f649c3849a 0x34e62c68d3887db 0x351a4f1c6c713c5 0x100c1f64d3b8b22))) (q (q (w 0x12bc25d83a087db 0x21f40708a269a8f 0x304600b8c10944f 0x582691cd230895) (w 0x357e3548897912e 0x29b26c3c1970515 0x1b546574d898d96 0x17341308644995f)) (q (w 0x3636509828c9b17 0x1a8c25682d30892 0xf443544d8f8d42 0x364e1e78d809b23) (w 0x37c6a34d958aa6 0x37e43e8aef0896 0x365e21a810708dd 0x20042a44d9986da))))) (q (q (q (q (w 0x123429648018516 0x31be63781209b37 0x19443468af715a9 0x22243b54ad58c96) (w 0x2ac23b5c87d04a2 0x1572444c40d0b62 0x367e29b8d9d86da 0x11b26d0c6770cc1)) (q (w 0x209c3f44da3820e 0x29ba413c5b1158e 0x25cc235810706e6 0x1f8c2864a6f90fa) (w 0xdb4237450d8eb2 0xd342d985449b4b 0x10f42404da78c9a 0x180c1c1805e9b53))) (q (q (w 0x181c2ba43838482 0x36b635b86609b57 0x29b26d7c6070d89 0x13b43534db18d8e) (w 0x1074275852e9b67 0x87c11386249b6b 0x32163248c849b6f 0x23b26dcc4831a49)) (q (w 0x36ee30f862503f6 0x1a326dec9cd1599 0x141c3574dbf85c2 0x5ec0b54dc18ce6) (w 0x141c2848a069b87 0x9b44c04dc590fa 0x107c20c800c9303 0x37263658bae9b8f)))) (q (q (q (w 0x372e3ec85d30d41 0x145a6e6c65b08c1 0x19a26e7c519076e 0x21f456c4dd18db2) (w 0x17de43e85f695b3 0x1237ac87d0de9 0x21f437c400590fa 0x20be43e882e8df3)) (q (w 0x2bfa191c87d0645 0x21f43804aff90fa 0x1d8643e87608e03 0x1c2a3b1c87d0ec5) (w 0x21f4390470b90fa 0x1c8e43e87228e43 0x1fc20f1c87d03c5 0x21f439347f190fa))) (q (q (w 0x2f1e43e8bc68e4f 0x2f0a503c87d140d 0x21f46434bc390fa 0x1ede43e87b6990f) (w 0x2aaa43ec401140d 0x1d6c3ee4dd385be 0x6f42c485709bab 0x10344ae4dd78a76)) (q (w 0x376e15688e89bb3 0x377638587530309 0x377e4758db111d1 0x18926f0c5090d69) (w 0x12bc4f04de3881a 0x14dc6444de589fa 0x379e19183a09913 0x37a620083690725)))))))) (q (q (q (q (q (q (q (w 0x36426f5c64f0abd 0x19643504d91879e 0x37be071886c9bdb 0x192c19b4df181d6) (w 0x85c0b04df39422 0x6345904df58432 0x1d243ed84d09643 0x30e41c3847e89a3)) (q (w 0xa2401281829bef 0x6942ac4025850e 0x7940f582fc834b 0x6fc1c085729bf3) (w 0x140427e8b2a9bf7 0x37fe18b86c49bfb 0x379a65cc2dd1971 0x14c55c4e018696))) (q (q (w 0x339e1c08ce69c07 0x2432702c66d1321 0x281a703cce5086e 0x193c6ce4e098b72) (w 0x38361b683929c17 0x383e15183671689 0x1542708c03b06c5 0xb226a0c5531a82)) (q (w 0x14ba164c05b00ae 0x121c55c4e1389ce 0x36e621b8db89c2b 0x385e27284371939) (w 0x264270cc6471b39 0x2c541514e1b8612 0x387e219846a9c3b 0x1d8a4f3c9e7155d)))) (q (q (q (w 0x25a2710c2d505b6 0x388e4c189a90622 0xa8a712c4bd15e9 0x2d4a713c305020a) (w 0x9ac1434b5386da 0x33be02e8cee9c53 0x2d4e4c1880316a5 0xe1a40ec7631039)) (q (w 0x17945034e2b80ba 0x238c15688b08bcb 0x191c4018d9c9163 0x15fc28c8dbd0fce) (w 0x238e28185e1081a 0x38b66a487010ea9 0xa32717c4b10bed 0xc9c4c84e318326))) (q (q (w 0x207c4278b690c42 0x20144018809130e 0x38ce33685e10b62 0xe4a71ac0eb10c9) (w 0x281a5a1c5451686 0xcca71bc5b50b66 0x2bdc5774e399676 0x2b3271dc68915df)) (q (w 0x201c6ce4e3d94c6 0x2b3471e884d0c9a 0x228a71fc36d0bc2 0x103419989fd0f22) (w 0x390602b838693fb 0x3ac721c34f0895 0x391e06d8de69c8b 0x1aba724c26d050d))))) (q (q (q (q (w 0x2192725c5050bda 0x14aa726c0eb069e 0x2042727c4e70906 0x1efc20a48118e42) (w 0x9e40868148882b 0x2f2428d41498876 0x1da23dfc407069a 0x94403380630df2)) (q (w 0x394618388fa9793 0x394e1ef8c8508d5 0x145c28c84b11115 0x41c08483229cab) (w 0x19c416c868a9caf 0x396e02d8ab89cb3 0xcaa72ec66d1599 0x7ec30f4e5f849a))) (q (q (w 0xdbc57f4e618c4a 0x399625d851a9cc7 0x2822733c4ad158d 0xf941c94e69891e) (w 0x45c5ab4e6b87c2 0xc2418387609cdb 0x39c65ad89909cdf 0x1fba739c3071b89)) (q (w 0x6c42b147ef81f6 0x39de0fb82869ceb 0x157a73cc995174d 0x17845668e7b8c8e) (w 0x894115855e9cfb 0x39fe1018626844b 0x3a0665c86511549 0x146a741c05702d5)))) (q (q (q (w 0x277c7404e85895a 0x6bc0ed4e818e1e 0x22c645889569d0f 0x21aa18ec2e30639) (w 0xddc23749578d96 0x71a744ce570646 0xc7c0b880550472 0x127202ac1791a5e)) (q (w 0x8e6284846b07ce 0x1d6e3ad87dd09a5 0x390a745c5f914d9 0x1b543614e8d885a) (w 0x1a2a747c5f9063e 0x13ac3cf4e918b7a 0x395c6a3479f89b6 0x3a56338868a9d27))) (q (q (w 0x48a74bc61f12a5 0x10b4225846f0716 0x3a6e6e488b89d33 0xc8a74ec24f0c4d) (w 0x14e274fc3a106de 0xb741464ea1834e 0x61e38081869d47 0x3a9616d81950519)) (q (w 0x3a42753c42d1c89 0xb5c74a4e9185c2 0xd441b48de685af 0x3aae32e82a29d53) (w 0x20b2756c1c30ae5 0x187a757c5a50b46 0x17a758c3df07ce 0xf7c28c4eb3811a)))))) (q (q (q (q (q (w 0x3ade2fc8b909d6b 0x237449a8dc9128d 0x3aee1e085a89d73 0x3af626384b51655) (w 0x22a724c2d91c91 0xc5c43542298452 0x1a8444a88e50ba6 0x3afe458867707ae)) (q (w 0x3afc36586c91271 0xb4c7188b989d7f 0x2e662e28d1f0dbe 0x347e1a5836f1d51) (w 0x24fc754cbaf11b5 0x34b601a8d2c9d83 0x4fa140c2811059 0x19542a8482d80ea))) (q (q (w 0x3b163038d889d87 0x6a2763c5850aa1 0x14ec7634ec98ba6 0xc36458830c9d8f) (w 0x29fa0f9c8b103e5 0x22c45474a7f9162 0x29ce4588a72951f 0xc0a175c8b105d5)) (q (w 0x22c44e843039162 0xc5e458831693a3 0x2e6a53ac8b114e9 0x22c40064b9b9162) (w 0x97e458825e801b 0x5a009c8b10025 0x22c417b40179162 0x301e4588c0685ef)))) (q (q (q (w 0x353a609c8b11825 0x22c46a64d4f9162 0x34e64588d389a9b 0x371a5fcc8b117f1) (w 0x22c46084dc79162 0x37fe4588dfe9823 0x146a458c8b11641 0x343d94b21876a)) (q (w 0x3400b87ae8f67 0x5c00987b29d97 0x6742e485528f67 0x17242ac4ecd8b26) (w 0x14e2767c593033a 0x187a768c00d002e 0xc846534ed3877e 0x3b5619081f2994f))) (q (q (w 0x352276bc0eb1175 0x1dc01f4ed9976e 0x3b6e16f8690807f 0xa1a022c04508dd) (w 0xd2c2234edd8c96 0x340e2c48d029dbf 0x3b8616a82db0ec1 0x1a32771c2e310c5)) (q (w 0x17142ac4ee59dba 0x11ba774c5931dcf 0x14dc2a44eeb86de 0x32ae1908caa9ddb) (w 0x14326d7c3211b5d 0x3bbe24a84bd098e 0x7ca778c0930161 0x662779c25504ba))))) (q (q (q (q (w 0x4c40f94ef5849a 0x2a3c0b0815b00fa 0x3be66e4889c9def 0x3bee18d831503e5) (w 0x112c77ecd1f08d5 0x3c066fa86a69dff 0x3400b80130031 0x3c0e10786a88033)) (q (w 0x18f2782c6590d81 0x3c1e2c685f904ba 0x3b2a768c0131da1 0xb6c0c14f098026) (w 0xd5c6f34f0b8052 0x2a3c5b781f29e1b 0x3c3e4ef8e4296df 0x3802788c2d103e5))) (q (q (w 0x3c4e2258e0186a2 0x1ac278ac3b70725 0xb346eb4f178bd2 0x18b42ba4f199a96) (w 0x3c7610082869e37 0x39bc35886190655 0x19b416f868b118a 0x3c7e20b852e8c33)) (q (w 0x2c240f94f218dbe 0x2e841954b099df6 0x3c8e2f486209743 0x3c02792c17910d1) (w 0xa8c18d8efb151e 0x32a2780c6550cba 0x1eec2b882cd0636 0x164c2e28ec29953)))) (q (q (q (w 0x7f40cc4ec387ae 0x3c9e2848e0083fb 0x2e3c26582e716b9 0x44c086891296bb) (w 0x35ae6b585729e53 0xb342b84f2b8b1e 0x3cbe3d183969e5b 0x1892798c0e510f1)) (q (w 0xef43ad4f3395e6 0x2d0425f85aa9e6b 0x1cc3a145ab885a 0x5ba039c4c906aa) (w 0x1b6c6b74b419aa6 0x3cde0ce8b1c9adf 0x3ce615682a51199 0x217a79dc9ad16d1))) (q (q (w 0x17f42b84f3d80d2 0x105c26d87b89e7f 0x3d06298852d1b6a 0x3d0e20c841f0f71) (w 0x1d6a123c247065d 0x3cc458d432f86aa 0x3d16127885e9e63 0xf5a5a8c06b16a1)) (q (w 0x17845ad4f478dbe 0x17142c9855296b7 0x3d2e2e981f29e93 0x3d3643c84bf1e61) (w 0x1a321e7c3cf06c5 0x35842a94aef95de 0x2bfc6fe4f4f8aaa 0x3d4e3c8882a9ea3))))))) (q (q (q (q (q (q (w 0x367c1c985df160d 0x29844c84b0786da 0xec6b04a619b4a 0x7ca6b0c5550aa6) (w 0x96c5a84f55843a 0x38262db8e0896a3 0x5a7abc007035d 0x15ba7acc4db09d6)) (q (w 0x3cac55c81b90c22 0x285650a84469eb7 0x32327aecf530661 0x2f3c2234c8d8626) (w 0x2ae402d8e82979f 0x10743dc85750266 0x3a0e0bc84170c66 0x4927afc1330f71))) (q (q (w 0x2a36034824f151a 0x1b127b0c2490661 0x2ce43dc860b8c16 0xac44734f638cbe) (w 0x2fec0924f659e72 0x3d9e368866897f7 0xd8a7b4c36314e5 0x15442a983c70342)) (q (w 0x3dae2ca86a10caa 0x30ca7b6c7a70731 0x106453986550a76 0x33ca7b7c6d1083e) (w 0x3ce445d4f7189da 0x2e6a7b2cf651ee7 0x18146c44c199832 0x3dde30287b89eeb)))) (q (q (q (w 0x3cfa50ac34f1429 0x19ec7bcc1f31162 0x277c6914f7b8caa 0x10b46d287b50f9e) (w 0x15223dac537069e 0x25dc329844b0506 0x3a0c295465393be 0x163447381bd091a)) (q (w 0x11143da894d02f2 0x12b4508887908ca 0x259433682df15de 0x2e82508c42d0daa) (w 0x65c3db8aef8612 0x1f2c387828d1d4a 0x393422587891096 0x284407581091743))) (q (q (w 0xb7c488842d069e 0x3d9436a89650cda 0x3ac47774a119286 0x260c412846f12e6) (w 0x348e144876f0eea 0x11bc4b98eb10a19 0x20e44208983104a 0x192c6914e83885a)) (q (w 0xb7c2168e8318ae 0x2bd425a84c701d6 0x17ac3104d239eca 0x1edc72b82490742) (w 0x1c3c4128197032a 0x42442288410ef2 0x934124870a8bd7 0xd5c412862115fe))))) (q (q (q (q (w 0x1b1464987750bbe 0x192c33586470512 0xc7c2f58c571d2a 0x12d469181070212) (w 0xadc0758af5098e 0x1444192827f085a 0x16c47b282df1222 0x28444ae86eb0d56)) (q (w 0x17ae19289631286 0x11aa508c2491e45 0x1edc6e28a0706ea 0xdd6144826d1422) (w 0x1cb408480630245 0x10b41a78e4d1742 0x3a0e0758f649a47 0x3a9425a819706e9))) (q (q (w 0x3a0c3e485f50ef2 0x21043878983104a 0x19b45b488451072 0x234c7b282df085a) (w 0xab447288eb0b62 0x11aa1bac6e30da2 0xdb456545f586ce 0x285c14087c08ef3)) (q (w 0x395c1d042818896 0x17ac1ba8dda942f 0x261c7048c5686eb 0x1f3c18483070a12) (w 0x19b46d28a611c7e 0xdd415688dc94c3 0xd2463343758bd6 0xb7c4c38e3518ae)))) (q (q (q (w 0x1f5c3e7870f1c62 0x2bea2f5c0eb05be 0x14ac70083ff1c6a 0x366423581090a12) (w 0x31c47004afb9b4a 0xa24031864f04de 0x1c3c71a88090246 0x1f5c3e787d30e6a)) (q (w 0x2444216894d1b4a 0x181455c4c6781d6 0x319c6a58dd700b6 0x1b12633c465020a) (w 0x2bea718c1711aa6 0x14aa57dc42d06da 0x2bec4a68dd70c66 0x19b42c985eb02f2))) (q (q (w 0xdd419289650dd6 0x12d425682df1222 0x3d9457a84cb10f2 0x1114232848d12c6) (w 0x19644bd8d2e95f7 0xfd43dc86c5083e 0x5c429581331aa6 0x25ee18f817902da)) (q (w 0x7cc0ce8b9303b5 0x181c1518e0304ee 0x6f46eb86b90c0a 0x25ec6a5853b0b12) (w 0x2bec36a895d18ce 0xdd42328445091a 0x12d425682df1132 0x3d9457a84cb10f2)))))) (q (q (q (q (q (w 0x2674144497b92c6 0x2bee13f82b6933b 0x319e7b28b93864a 0x260c3998a211d31) (w 0x319a6a9c76f0eee 0x2bdc62b497b92f6 0x154c1a485af0896 0x1cb40914c678aaa)) (q (w 0x379c014801f10ca 0x64c29d8c669bcf 0x354c530828d11be 0x19b446982df085a) (w 0x3cba530caf5096a 0x380457f8e3500ce 0xdb471f85091d7a 0x2bd425a866d05be))) (q (q (w 0xfb45108f129d2b 0x64c146876f0eee 0x3a5446f853b18ce 0x12d453081070212) (w 0x9fc2168ed715ea 0x19b44698f6505be 0x23ac2ca88e514c3 0x1b8c3688375055a)) (q (w 0xc246ee437592f6 0x25ec1ba8dda9d2b 0x258c712893a86eb 0x9d24bdc3751eca) (w 0xab44bd4e998f46 0x38941ba88db12f7 0x3bc2d543759eca 0xd3c4e789689d63)))) (q (q (q (w 0x25ec4744eef885a 0x193c144437586ea 0x1f2c402870f1db2 0xa224bdc44b10ca) (w 0x12d45034f2f9aa6 0xaa44734f7d898e 0x23427c0c8ff1eff 0xdd47c04f83855a)) (q (w 0x204640885be9f0b 0xdd446882ad1f09 0x1d921bacf850566 0x38fc1b689690c8e) (w 0x2a9425f8ab68ecb 0x2ade20e8362954b 0x38e27c2c4170f71 0x217c7c3c069049e))) (q (q (w 0x3e2e18d82a29f13 0x366a7c6c1bd1e32 0x12b4265887902f2 0x1194222893b15ea) (w 0x3d9447f896306ea 0x258c7b288ff1c4a 0x3e4620e85329f1f 0xcb27c7cf7f1f1d)) (q (w 0xab47c74b3b9676 0x3af43a9897a9f27 0x11ac08485091c02 0x10b41b68da51b32) (w 0x25ee25a8f6501d6 0x3cfc79582c90ae5 0x319c0e5859708ca 0x17ac4bd88df0a76))))) (q (q (q (q (w 0xb7c57a8d2311ba 0x19b44698597085a 0x3e3c4688f6501d6 0xb267c988eb1f26) (w 0x27422f5c3671d6d 0x16bc58388df1e0e 0x1e8c402864f1926 0x237458b8e4d1a0a)) (q (w 0x25ee44280eb085a 0x369423785eb11bd 0x36722f5c42d132e 0x38d429a8b07900a) (w 0xd242a988df0bbe 0x6742e48f070c7a 0x32ac5cd825d1d9e 0x221407585eb020a))) (q (q (w 0x3e3c156859712f6 0x3d9416f8f6506ea 0xb247c782ad11a2 0x1a457487ca8593) (w 0x10b44338857171e 0xab40bc817b01d6 0x376c7c78f650592 0x193c68242c99f1e)) (q (w 0x23942d8834f1926 0x3d9416f80eb085a 0x25ee09981588bd7 0xd8c01b8dc70076) (w 0x3e1c42b8f6f083e 0x219c47581790a5e 0x2bd46f98a61095a 0x111447288dd0b2a)))) (q (q (q (w 0xb7c0758f8f06ea 0x3e4c46885eb1eca 0x192c69142c98592 0xdd6075842d1a0a) (w 0xb267c782c91bb5 0x3d942f5ce2511b5 0x3e4c4688f930592 0x252a164cf8f1bb6)) (q (w 0x37f2530c5970b1e 0xacc1644ae98ea6 0xdbc06f42c99f1e 0x112a06fcde904ea) (w 0x1e9430f4c678052 0x11241a5875a9957 0xb6c0cc475b8896 0x1122691c2890516))) (q (q (w 0x277c65c844b065e 0xd54786432f941a 0x376e412862686ab 0x24ea75bc09303e5) (w 0x23fc48086e10a06 0x11a409049018d0a 0x14ac1ff82751e1b 0x1cd43d384ed02f2)) (q (w 0xb743e587c710f2 0x12341a783750896 0x24442168465088a 0x25747b2890101d6) (w 0xb2436589650dbe 0x192c1408ba09f1f 0x9bc1aa82818c9e 0x1c2c2d98a109743)))))))))) (q (q (q (q (q (w 0x361c1918aff0742 0x1f2c16d82d50e1e 0xd561aa844b1a0a 0x1cb43e780450245) (w 0x3e3c49d40458212 0xd9c6a5894c9f1f 0x1d6a7c9c46f1b4a 0x239c7c987cf13be)) (q (w 0x3ac4888685085a 0x259428385091eca 0x250c164893b0d96 0x13246f3475b9f1e) (w 0x32e4798828d04de 0x3ac488813d05ba 0x3ac2168d530eb6 0x141c2848f651202))) (q (q (w 0xb2449d86cb12ca 0x379e3808e6e8eb7 0x3ac1448f0b1669 0x10240338a169e17) (w 0x1f1c3d38393072e 0x41c2168e010896 0x1d6c7cac469142f 0x25747b280eb1222)) (q (w 0x259428385090dbe 0x1d6e164893b0d96 0x1d3c1468ef50ad5 0xef479a83a105ba) (w 0x354c4ef844b0892 0x1d6c0008109008a 0x257428485071f1e 0x24ec36586df12ca)))) (q (q (q (w 0x3ac4888685085a 0x67b282c91202 0x1bfc14482d50255 0x112c1ab832304de) (w 0x351c50689df0e7e 0x48458d813d0e5a 0x1bfe07589111e9a 0x1fa46c38b611ea1)) (q (w 0x1cfe3e589df0e1e 0x112c22483571d25 0x6f44a6474f885a 0x200c13589b91a5e) (w 0x177c3a787c10e7e 0x11a4473831f0d8a 0x10b437f8105020e 0x14047b280eb1222))) (q (q (w 0x257433b890109fa 0x428189650d92 0x92431346ff8592 0x484787872c8e7f) (w 0x3ac21686ff0212 0x275c47346ff9eca 0x144c4128dbb0bbe 0x48458d87310976)) (q (w 0x3ac4888685085a 0x19dc27e85011eca 0x140c4b286c912ba 0x1bfe37f82c90002) (w 0x257437f81091f29 0x140427e89650d92 0x244416480010a06 0x1f3a000cf6501d6))))) (q (q (q (w 0x3ac21689731e1e 0x20841aa46ff9eca 0xcca197cba1065e 0x39bc3c48355849a) (w 0xb7465c8ac5141a 0x395c38087e109a6 0x10b4225844906ae 0x134e084810701d6)) (q (w 0x394c6f083270c49 0x260c4d488250512 0x1f2c3e087c70e1e 0xcbc2f3839d09a6) (w 0x3ac37f81070212 0x10b47b282c90d0a 0x6d4124822c89a7 0x29bc3b08e6f07d2))) (q (w 0x1f443a88ea508d6 0x213437c87010e1e 0xa04357835710a6 0x179c269864b04da) (w 0x1a14216832f073a 0x41c7b280eb0592 0xdac6ff0212 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,636376139828978503962292052053),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(18,6247229765882061438279230744051718),(21,7674638256168252850309),(31,59243416400319521383055493),(34,1873545279245025287),(40,1044962122310688903),(42,631418941572030871145016434838),(57,250089580634926464646554746897),(68,87970997067791),(78,7600779218981177393286),(87,1121523314164293729),(95,1531274456545288211),(97,130869245464505973024653331),(102,138555176706172),(104,100067639189659),(106,75868175800576053846638739),(111,254448167070265264233288025384137845820324834609479733),(120,87970930647182),(121,815243902068105350),(127,959366237707739270),(141,62870636653085369849487502),(164,117110270566547),(166,62870636581021727692275848),(169,66800826099900788803485832),(187,1265544484197122068),(193,30225580658762184805892100),(194,161631296610310),(195,19949416080169151068422148),(196,224307217989731),(204,1315106069726666756),(210,8707908163811694452869),(212,810742502202318980),(213,15790975927630359339028),(214,102770058244436240212721684),(215,1026919682631049348),(217,11953940565911115702276),(218,15438527295453012996924935869834785483581632823361),(226,819750800968704134),(227,1035923583082487942),(228,126456656355462),(230,77380439978837199902269574),(241,1806001728584532012),(244,633898146676441616215547707565),(246,2810165),(248,4169401061505099153430),(249,102266259734690),(254,1315106070867517444),(261,9335178533710866424028),(274,13208337187768711503919),(276,1216014784571498502),(279,15503581351),(283,1121523314164293758),(284,115465033918169381509677135),(286,5192923331458787924176897320853652),(291,11806208975238779494417),(303,869296994543485073),(312,812187197062890234389511913540),(314,12101573074642400837702),(318,837769598330101906),(320,11601851327383811903033294147422178917572103274502),(327,15384967400829044949012),(328,102266796662933),(351,155039394127890),(353,9298023808193998979227),(356,9297920179767735935061),(358,1144046262788087982),(359,124258908332187),(363,1711436585125814331),(373,869298643609600157),(376,38388006841633956014825492),(377,1148557008569901229),(378,1148557007496159389),(379,1148557009375109282),(384,1135012671898681500),(385,8301953676907440742550),(390,1148524020670759074),(392,1720444882952806462),(395,1148522920622260386),(398,14020088513048594620445),(401,1842008532686258180),(407,52250997272637108014867944357232508786878859636339238940839133190),(411,562996686222671901),(415,138554573168781),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(426,1441214007528095789),(428,14462814868921438027822),(433,116561924366468),(434,125358017388676),(442,21103644618593711767889082798290993205),(444,13503584176538181550126),(449,4888652519339961606468618897391751),(450,594278926303732231058777817224),(451,126457663250566),(452,126458200121478),(464,15053020595190753755202),(466,923326993851793540),(468,131952670416977),(470,1157564209166729342),(471,9445872508950864920789),(472,119860593524899),(482,129661279064764051601522700),(486,76473745654672370307825840),(487,121510263562372),(491,9445872513900143747292),(502,1860056472676393039),(503,128452427041132916653998094),(521,1153061709319880894),(522,2271892347914856037619194541916176),(545,981902380739747986),(552,2040001),(569,1720444882952634419),(590,1720444885033402462),(591,124826092304153396034289690),(616,2150173130585465956269840052797468),(646,311992929976338370547801489474),(647,311992929939422362203222278210),(668,92368775725188),(670,15436906723),(677,10367556615365907218468),(678,1139543212782297220),(691,1044961022799618212),(693,292766964349321236),(723,1135039063399170220),(724,13429788191944442740780),(725,4685909891720541347860),(726,1144052860663316666),(735,13429734148748914294828),(736,13429788193594314162220),(737,7748786679091591283086777245089838),(748,1080994217999302828),(749,1612345298226176038),(750,104464343220247),(754,18777597050402363529304283675741339692),(757,8264961068879242076213),(761,563017029335293981),(762,1540340480276619346),(763,314470321470415540720478142508),(773,1148555357826039983),(774,1144046262788341934),(775,1080995317645164718),(776,1144046262788145326),(777,1144045712428351662),(780,67133762608537995128238390456628027445),(781,8560320698775009263749),(809,8458066893528130193255825274339381),(833,38387564200843728251920392),(870,1148557009375518910),(890,1751936540138848260),(891,972895731307806868),(892,1769950938648330244),(893,8117553784115428565140),(894,15385147558008749203476),(895,6235454412159078539286),(896,1823994134176776196),(897,7748447747163028619411),(898,1157562001888608368),(899,959367336481177747),(900,1144031964371361887),(901,1783483730447679532),(902,270245118055989268),(903,3547445),(904,1126024165952250003),(905,188572754493520),(907,3318029),(909,3318031),(910,3481873),(911,3547409),(912,1751958533056086060),(913,1769972931565568044),(914,3252503),(915,3173137230899041058820),(916,10293760624173689438274),(919,13023964316573926596628),(921,3514649),(922,3547417),(923,3579091736498750930966),(926,3318043),(927,111225344855152482161532975),(928,3416349),(929,227806659927749087301724176396),(930,22078996488),(931,3547421),(932,14352044320389790793794),(933,3252517),(935,56494340006370119272365526436832010260),(937,3252519),(939,3350823),(940,14499618272979467206722),(942,1540278906014556182),(943,14942340130748496445506),(944,1819512527466643500),(945,1842030525603495980),(946,314470926191642830307068665938),(949,2271773491464582780496249394085892),(950,3187007),(952,17114710203),(953,16913473660),(956,13208440776058035019863),(957,3252549),(960,1801509124409081902),(961,3350847),(962,954843394345042004),(968,3547457),(969,3285317),(971,3318085),(972,3318087),(973,3318109),(975,8302030241949530955840),(978,3023177),(979,3481929),(980,3514697),(982,963850593599782998),(983,100065357119620),(984,72845455256526777146785932),(985,981897982156111924),(986,36876037982436770821087254),(987,51177427936563469212387987540404125700),(988,136354073264332),(989,8560329705973257527465),(990,42540427911503349861769561325069213852),(991,107607384921959781234384973),(993,2941269),(994,12101573076292473503812),(996,4612100396326377136148),(998,9445872513899875238061),(1000,3449175),(1002,3514711),(1004,77380587633869427754893516),(1007,633901773527709959895014596805),(1010,633901773527669425848832401556),(1015,8449599696438547423365),(1016,119998505593084561080893444),(1018,9445818456959310561487),(1020,1032479775865302696979031826500),(1021,3449189),(1022,3481957),(1024,257522057164172478927826354196),(1025,3383655),(1027,3449191),(1028,3481959),(1032,277331515939669825596911108140),(1037,9408924972110828724393),(1038,1652879341253935148),(1042,3481969),(1043,37783101295547713162280996),(1046,47193029724323313617874886896212115460),(1047,262468981064678267941168398340),(1048,1531279404817883165),(1049,1139534415213011092),(1050,12101573076292473487368),(1051,436895898468384797),(1053,16711581748),(1054,1265562078530797588),(1059,3579060210201847570461),(1060,414377899525832712),(1068,1139534415481462938),(1074,15384967400829514850324),(1077,140754603188414),(1086,2150175605558518084890695901233196),(1089,1148554810352263394),(1091,1720444883154198590),(1092,4612194980717128286268),(1093,123314603042287727034376258),(1095,111225344864159682825683021),(1097,1130522268155822230),(1099,594282856124500891624589729940),(1105,1069618581506773910340428619824),(1112,1040433780048076967),(1118,14020088513050473963612),(1119,139102919516317),(1122,14020088513050473570349),(1124,12950091770787864870978),(1125,2695449),(1130,3023129),(1137,572019281996030039),(1142,307042076661112988414421516332),(1146,4686035991410395021341),(1149,1720444884026376251),(1155,572010485097603134),(1156,1585336894333083677),(1158,8486475169637500305542),(1161,136349240836228),(1169,981901280825409620),(1195,140204712927422),(1196,208924121587772),(1204,1540287703718486098),(1205,12618036870511105556559),(1206,626473226892776360596723966005),(1207,2892057),(1208,1720444885033271358),(1209,1540282755446382614),(1210,114860497212369227316109380),(1211,3416421),(1212,279807698323500494243930701892),(1213,8117553768722064375948),(1214,1265563178176659478),(1215,423386198426435592),(1216,1387155418501308469),(1217,3383639),(1218,4169428084752600719427),(1219,3416445),(1220,563012082338471996),(1221,37783433354953239219109968),(1222,4612235513113774637133),(1223,1071984270166614182),(1224,14093884496544566927422),(1225,140754603065555),(1226,1585336894333083733),(1227,23018520596),(1228,1265563178176757782),(1229,423386199231741969),(1230,846844077627690166491336065044),(1231,7084252354570109820981),(1232,1130524467246309524),(1233,77380587570808037050065044),(1234,1153061709319864540),(1235,1531274456680013844),(1236,3383679),(1237,3137917),(1238,3121521),(1239,314474553079800153585719410768),(1240,1387141674136125469),(1241,1387154319325175837),(1242,981885336094474395),(1243,1148557009912430812),(1244,13208364209916567396422),(1245,2892061),(1246,1121527164602982497),(1247,3800443658184345960468),(1248,27807507699143586152136724),(1249,563012082002829357),(1250,1441220604597764125),(1251,1148557008301686972),(1252,1860038328989663254),(1253,3137889),(1254,210562987049040),(1255,1544781406935744532),(1256,9445881516150924607650),(1257,1148557009912398040),(1258,3121461),(1259,140204511707319),(1260,176478126587984),(1261,15200626083974682902576),(1262,8265136760400524206236),(1263,3416405),(1264,3579091739247865643028),(1265,1148557009912176828),(1266,3514721),(1267,176479200354398),(1268,2629941),(1269,3449173),(1270,25692699239112873404039188),(1271,115465033918161135642271766),(1272,14093884491596093440062),(1273,2892085),(1274,1720444885033402430),(1275,228702781145136),(1276,1148557009912430780),(1277,3137857),(1278,2576175538829575279714723762241584),(1279,945882303675396962261567692846),(1280,9445872508951536042172),(1281,3514653),(1282,13171484234767120597040),(1283,262470492037476332793191841836),(1284,9335025395928627650708),(1285,13134568226422339821604),(1286,3416373),(1287,9445872508949925167261),(1288,111225861386506744799698991),(1289,2793781),(1290,32644834507279763912695890),(1291,1260136400722344262900770938656172991513264134),(1292,7748434238013413949587),(1293,9445818464106941358256),(1294,4685968442362645954608),(1295,3579082728199984545812),(1296,3514709),(1297,972895730301034646),(1298,1153060607593250925),(1299,1823994134915096582),(1300,1139531666702352538),(1301,9445872500154570506445),(1302,11275468809),(1303,1531270607113969684),(1304,1126020867819806867),(1305,77380587593332631719485609),(1306,115465033918153988346724374),(1307,85838345315539249942134796),(1308,1062977070778040389),(1309,8523404687681584226503),(1310,3121509),(1311,1391681012522254396),(1312,37783433282875301464145940),(1313,1445688469291941908),(1314,12618144956902162473030),(1315,226503757905980),(1316,4686035995257544884284),(1317,118761685950614),(1318,153935184723973),(1319,1017933926403367090),(1320,37783433305389451108974621),(1321,1387154318989631508),(1322,117661570228391),(1323,118761685925911),(1324,8117414157133615890579),(1325,2271904730338006202848682145497134),(1326,172882053839387668386208036979474164097087),(1327,13208364209916567248966),(1328,1121524411662205030),(1329,1724930340168548422),(1330,3449161),(1331,3837359668177857445896),(1332,3837359667078345834504),(1333,3837359668177857462280),(1334,140754603188462),(1336,1909596069181636702),(1337,76171182117838041390874820),(1338,1139514621721690274),(1339,124825649627337670324174870),(1340,1531292598621872157),(1341,4612235510914550038588),(1342,4612235510914415722556),(1343,623994323909329235074650570885),(1344,11990861078954968186946),(1345,12618144956902162448454),(1346,154487894016080),(1347,12101573076290661130248),(1348,13208440776058102145091),(1349,9335097462319832735908),(1350,508942496181698577),(1351,1139514621251829917),(1352,13134568226422340083780),(1353,1126024165750956215),(1354,1017933926738911415),(1355,1017933926738911410),(1356,92370050818182),(1357,226505905651804),(1358,819740900598718549),(1359,3579091739247999860806),(1360,7674638264415596716168),(1361,1139534965237235890),(1362,3579091735399373381661),(1363,436899746758688776),(1364,9445854489604888641748),(1365,1711437685778513980),(1366,1387199398496583700),(1367,193521630584926),(1368,4612172460519632535612),(1369,3579091739246523301948),(1370,940942028867007175288410374204),(1371,8892344070006422151300),(1372,117661570228358),(1373,16711688374),(1374,16711598144),(1375,8744621485983115149468),(1376,1080989267109322861),(1377,4612235510912603635741),(1378,2398355985748044693524),(1379,193521630584924),(1380,209464549187676),(1381,13208440776058035019846),(1382,14093884496544566927454),(1383,9445818464106941382829),(1384,1153058409375523029),(1385,98966516178965),(1386,37782326446705681365180436),(1387,1148555905367113890),(1388,63473212966840620113051787592276123692),(1389,314470019275912684102266372134),(1390,4612235516959917588540),(1391,4612235516959917514800),(1392,16711688360),(1393,1044962122512515238),(1394,855770251199168657),(1395,14020088513050473668653),(1396,89162190343223924555874370),(1397,226506979418206),(1398,1531279404817883156),(1399,115464222261428487545389103),(1400,9224227824150620029085),(1401,3023201),(1402,563000536660975669),(1403,3121493),(1404,7084360464604760604757),(1405,136352328237109),(1406,114860497212360430753120276),(1407,1787965337157812228),(1408,911158024905821670478988050469),(1409,27917451272),(1410,1121523316177813670),(1411,15348186522466875359319),(1412,55314776489015142755049622),(1413,16711590056),(1414,16711483444),(1415,14020088513049064480837),(1416,18790645765),(1417,1873554624960036872),(1418,18791718932),(1419,125356540076101),(1420,18790916101),(1422,9335097462319832473764),(1423,3449113),(1424,1585320401323008069),(1425,136901479956544),(1426,1589827848435712068),(1427,1607853794636169276),(1428,8117414171977224265868),(1429,14610298737421724516418),(1430,3837359667078345834564),(1431,680094126972747796),(1432,4169419077553211744326),(1433,1531332180906229780),(1434,1387155418031472676),(1435,1126020867820241053),(1436,1148538865957093533),(1437,292768064666238984),(1438,4169401060405453291540),(1439,2531609),(1440,8855513642148115513498),(1441,32644834507279763107266628),(1442,1540314091997552710),(1443,120411020517574),(1444,1117010917370028164),(1445,9445818456959042052256),(1446,7464560636522284730386103480942672),(1447,66497856833789775383339156),(1448,6383334645811997974663),(1449,15237479035876493942822),(1450,8781695141208258961583),(1451,123709488275606),(1452,13171484235866900856880),(1453,108203546882508916916019270),(1454,37783433354946641343717405),(1455,309517654471344368206515503124),(1457,4686035992510107975709),(1458,77379554463061318959366301),(1459,9445746396066468855965),(1460,14020088513050473963580),(1461,1071983720075149383),(1462,7748727289405614060789395989651478),(1463,626464157218722869561577939092),(1464,9445872513900143747260),(1465,314474553079800153584981114928),(1466,8560320698771720708229),(1467,1153061708313157822),(1468,1477242807164370961),(1469,77380587521266241387331744),(1470,1067447680156934276),(1471,13208364209916567281702),(1472,855780147206471825),(1473,14020097521898996146236),(1474,13208364209916567396390),(1475,1017928977191755954),(1476,72846082459336082153635976),(1477,208915598762076),(1478,8855301943827497287845),(1479,12544348966810663952413),(1480,1071984270167023814),(1481,136351656190005),(1482,9445881516148173144226),(1483,1130533264211607716),(1484,6247608628430823146992894694826004),(1485,1153061704017739938),(1486,1711436584052031547),(1487,136353871487108),(1489,1720444882952527919),(1490,544758604907153010367893471240),(1491,307042983687519092713074475052),(1492,307042983687519092713074475057),(1493,120411020517526),(1494,140204713058542),(1495,140754603188407),(1496,140204713058494),(1497,14020966716625669070893),(1498,1711436584052072507),(1499,13208337187768711176199),(1500,886461786031288140784655122479),(1501,108211847831768195333365839),(1502,140754603163831),(1503,13134568226422474448964),(1504,119687567288490562035482690),(1505,20605184100368234123130393486312914948),(1506,210015244607582),(1507,519972560299795235629690440237428496515116),(1508,277318517883936931955645480969),(1509,990910129817288852),(1510,175934544551998),(1511,484618587878160562652850987331594278813764),(1512,14094897809210108289103),(1513,1441221708136063035),(1514,12101532540046328512520),(1515,108312969494662),(1516,1477237858892283921),(1517,990910129816895557),(1518,20736819220),(1519,14094897809208564785231),(1520,968378385771675814),(1521,623989487689483388551901184148),(1522,1153061709319905487),(1523,9445881522748665594029),(1524,8892262985418631422092),(1525,1085494518219399313),(1526,2271899778577775274351287710793772),(1527,8892375605650314944687),(1528,9150557956291043975300),(1529,118211795796118),(1530,292768064666255380),(1531,1139547059999326365),(1532,76473265944715673285705885),(1533,468418346275225608),(1534,12101532542244747280389),(1535,1860056473280430142),(1536,1139548711078707404),(1537,14056905430107817787460),(1538,1720506457818873950),(1539,5192923329041046992433677784809634),(1540,8412688192243149996164),(1541,7674552679528794259592),(1542,1085494517078286505),(1543,4686035998008270356540),(1544,981897982156251301),(1545,1026940575633998021),(1546,1148554810352263265),(1547,9445881514501724758214),(1548,1153061708514033826),(1549,122408425186410819356295234),(1550,119688342092277903713206338),(1551,1121517267924459668),(1552,9408961006405808742613),(1553,1148555357826113726),(1554,1080987069898653895),(1555,1585335794821480477),(1556,118211594076231),(1557,436900846270316552),(1558,8560329699925943435414),(1559,1135007168165814357),(1560,70126220951332925597876358),(1561,9445881521099331387598),(1562,9445881522748598829262),(1563,169881056821340),(1564,8523368657781697724548),(1565,4686036005155297280085),(1566,9445881522748665798861),(1567,7674638264415596716172),(1568,140204713058479),(1569,6493974569610130817159),(1570,1148554810352271576),(1571,1144046262788169902),(1572,1531292598487629853),(1573,13134644787616005505101),(1574,130307430326404),(1575,4685968444013859700798),(1576,13208337187768711651407),(1577,1441187618913361937),(1578,9408961004756541432034),(1579,14020088513050138124341),(1580,131407076188294),(1581,131407277514886),(1582,193520556818449),(1583,7708197100478707247403394881036341),(1584,63140865368410444705342629295335899156),(1585,117661771554950),(1586,9445881521098861371526),(1587,12544168821173281521669),(1588,2535581006341135292622127065735221),(1589,4612122919274464043068),(1590,131404995559591),(1591,423386199433068564),(1592,1612350795918622799),(1593,34156213156237184021954608),(1594,756687760325156996),(1595,8892375604550803300525),(1596,9187550532977523703905),(1597,1062977070912282788),(1598,1121526065091354820),(1599,100616589467780),(1600,9187519006128649724039),(1601,1540287703718486038),(1602,14093884491595489370191),(1603,6936846556150277352341345514569732),(1604,31435871794169839821815828),(1605,10478448742390829391892),(1606,140204511797441),(1607,4685981958110806671377),(1608,9445872506202488479932),(1609,267426484283635822124312592404),(1610,32644834507279763442909204),(1611,1477242807164387345),(1612,13134590746619634556964),(1613,1126026915805282482),(1614,990910679573217413),(1615,414377899525849108),(1616,436895897662758934),(1617,1531277205324726301),(1618,1535760461839351828),(1619,140754603090095),(1620,42207857218949957398849386860642566294),(1621,12138466567739165966416),(1622,1013430876934635665),(1623,9408924968811890999441),(1624,9335137992517052792977),(1625,932349588215693462),(1626,1153061709118578919),(1627,1153061708514320574),(1628,11363577191111095369757),(1629,1067452079008948356),(1630,9408879933364501004454),(1631,9335178530960543547549),(1632,1950091627557437460),(1633,140754603163823),(1634,1148557009912340655),(1635,9445746394416597434513),(1636,136903627808918),(1637,391858252255772692),(1638,36875853429412795251048468),(1639,140204713124030),(1640,972894631594926228),(1641,1040450275608510671),(1642,572019281995890755),(1643,1153058409979633880),(1644,1153058409308528856),(1645,238048629997616),(1646,8302007727800557535380),(1647,1153045214162190481),(1648,118761685926023),(1649,186922681524277),(1650,136903627808903),(1651,127008023134343),(1652,1121528813937500375),(1653,9335137996365948010660),(1654,70126147164364328817426564),(1655,972895731106242695),(1656,71637304344289428509073540),(1657,1153045214430691485),(1658,8707908163813707849909),(1659,18790662161),(1660,968389382498336903),(1661,138003206561927),(1662,8302007727800892760212),(1663,990910679572709523),(1664,9445872495206566863053),(1665,1040457421158686884),(1666,25692699239116721896177684),(1667,9408979020804116619421),(1668,1013428677374484637),(1669,13577312605488242237457),(1670,1135039063399170237),(1671,120411020517511),(1672,2695489),(1673,72845344589573134576918664),(1674,8301958157414907936913),(1675,70126147164355531113824388),(1676,70126147096801536703266948),(1677,1441187619047645213),(1678,238048629981232),(1679,262470492369558261266127536146),(1680,1148557009375502556),(1681,762659319474267695125717221380),(1682,9335065929974743187652),(1683,1148557009039925468),(1684,1148557009039925461),(1685,1387207095547764756),(1686,98967322140813),(1687,1148518522240155798),(1688,1148533915738488982),(1689,1441220604597878837),(1690,15053034108739421585474),(1691,1144046262788145329),(1692,5192923329041194566386265514852509),(1693,76473745654667421699965096),(1694,9408924972660920205478),(1695,1153058409375604949),(1696,71335183677961894102401192),(1697,584377824689863841435209760933),(1698,71335183677961894706446504),(1699,123314344747336099095494722),(1700,108209708009455645025157126),(1701,1040457421293019305),(1702,77380661434355418943291554),(1703,77380587633858430155210914),(1704,8560068465856640852101),(1705,1391660119317725204),(1706,4612235510914549817373),(1707,4169432588352093732872),(1708,13134550210374361849892),(1709,8449563661043385147557),(1710,9335097462319832539309),(1711,5192923328738667914020240177209492),(1712,8560320698774942154901),(1713,9408911452513974599830),(1714,14093884498193632993367),(1715,193520556802065),(1716,131406002446470),(1717,8560329705974331129990),(1718,574474002033391384641664237702),(1719,9335178538108174434461),(1720,75264340174670879870623957),(1721,1130524467044843668),(1722,12618469232568678670418),(1723,7674633757517434462344),(1724,945892588104301574292467490895),(1725,9224227824150620070045),(1726,1391662868097286164),(1727,4612122914324513988628),(1728,116561924366501),(1729,9445872508950931800237),(1730,77380587593332632860598448),(1731,11363649242107861958661),(1732,140204713033953),(1733,77380587593332631719485585),(1734,1535760461839237140),(1735,5192923331761277002917761473871892),(1736,1153060606586691772),(1737,121510263562405),(1738,71335183677961896854192325),(1739,188022327394323),(1740,188023401275411),(1741,77380403053827703919247520),(1742,13208364209916567371863),(1743,13208364209916567396439),(1744,1148557008368713906),(1745,1540282755446358035),(1746,1540287703248683030),(1747,13134590744420476936269),(1748,120410953269398),(1749,9408884439712303276198),(1750,9482775003198496850098),(1751,140204511649967),(1752,140204713124078),(1753,9335178530961348853917),(1754,9445818456958303469725),(1755,13577312602188096593959),(1756,1139534415213011140),(1757,500916249433740747871160036878566971506754),(1758,38387896287281850679541840),(1759,14020088513049064382509),(1760,1720444884026613847),(1761,1013394588621217934),(1762,2576128491667288936085707345477676),(1763,1013429776952729733),(1764,140204712927415),(1765,77380587633869427217891501),(1766,1022438075987951764),(1767,193520556818509),(1768,1139547611097530584),(1769,14020097521897586565173),(1770,12876304794493026664514),(1771,1071983720276615337),(1772,136355548766289),(1773,15680241428791619616816),(1774,3910970977696532979718),(1775,1121527161313804412),(1777,13577312605488242499632),(1778,3579078225700204462100),(1779,2576128482901765028581510140182532),(1780,12101532540046865457220),(1781,13208364209916566986790),(1782,1153060608667254963),(1783,954848888547090453),(1784,116558701961237),(1785,562997787881807901),(1786,8744747577974843482260),(1787,65289927286972264288927876),(1788,864795044384989340),(1789,8560329705974398263431),(1790,119687567288493311217205314),(1791,9408965508352879984802),(1792,262470492295739758674184388614),(1793,117661570228361),(1794,14093884498193834369086),(1795,9187514495383337869518),(1796,2535581007852476998544656895000622),(1797,13208364209916567281715),(1798,12101532543345400348740),(1799,846811137941312940441556729943),(1800,116561924366485),(1801,9445746392767397101725),(1802,9187491977934352736390),(1803,9335065929974877429893),(1804,13208422760010325221463),(1805,115457101795693092269465647),(1806,10331032465823809978388),(1807,1540282755714834502),(1808,15089914069593136472110),(1809,15237582618667923464254),(1810,563003285440045109),(1811,824256599484260375),(1812,1387207095547764772),(1813,126457663250599),(1814,7261360160768925103073702306693124),(1815,21104030009139818081447655068085469228),(1816,77078245453459831821435030),(1817,888879336213870784220666568769),(1818,1878047778421571637),(1819,2292182188181463838263381710028846),(1820,292766964349304840),(1821,37783433354955438108090450),(1822,314473646385412919117069566022),(1823,38387896287282400838008919),(1824,126457663250575),(1825,1531279404348096532),(1826,1531279404348096565),(1827,2150158270771006118239077111218180),(1828,1387177408666705956),(1829,14093884496543895789647),(1830,1878056575655444533),(1831,8302003224201131196573),(1832,1720444884026400827),(1834,1010265462141191375150966882370),(1835,1842020080779714564),(1836,1711436585125765173),(1837,117661570228375),(1838,14093884498193834369118),(1839,11806425149670295044141),(1840,13577312605488242360365),(1841,14647106646730057334788),(1842,1585320400853270605),(1843,193528878473313),(1844,626472621544323758562007556244),(1845,1477237858758156356),(1846,123709488275639),(1847,14905541226988472623148),(1848,7748766872050630666602952947974206),(1849,21103644603738430964414118423584686124),(1850,13208620918393929523270),(1851,11363464594523140005933),(1852,479138676634410564464328488649847200038956),(1853,13208422760010325221414),(1854,945894393560867997995703713830),(1855,111225344837124888237309997),(1856,130881604994736979389620253),(1857,11342094357),(1858,193528878342224),(1859,4706083583113257583045430704406660),(1860,1012738319093439253098075930628),(1861,1153061709319905511),(1862,1531279404482338836),(1863,1148550411634614455),(1864,14020088513049668362285),(1865,2150175606465433851069546549665796),(1866,314468808911066865745063632902),(1867,111230030337156604477898832),(1868,15348200031615281922118),(1869,1139534413065158782),(1870,111225344855152482161532945),(1871,2150158273491163044394182490865668),(1872,8449424029661579591814),(1873,11363487112520337170452),(1874,11363649248705133256724),(1875,1531279404482338869),(1876,1153061709319766112),(1877,1022421581300023446),(1878,8560329705973257527431),(1879,227056332455986),(1880,4685909891720541544477),(1881,7305658333200229924999),(1882,1585320401457242183),(1883,837764099563724943),(1884,1139536058506838112),(1885,13429788191944442880044),(1886,119688268305299409180672066),(1887,9408979014206442307680),(1888,1153060607861178464),(1889,77380587593330983257538729),(1890,1148557008704381103),(1891,1085497268072390852),(1892,76473302878739515617616004),(1893,981897982156128390),(1894,1085493419445690537),(1895,1085493417432424617),(1896,119860593524904),(1897,111225344864159681416372293),(1898,1148522920823586978),(1899,100067638419477),(1900,108209708009455645025157143),(1901,14020088505352482988085),(1902,1387176309222187044),(1903,1531274456545771597),(1904,14905446628856040955950),(1905,756690507694350397),(1906,114859316620739711664037924),(1907,9335137996365947764900),(1908,9335137994714465509540),(1909,1540278906819624967),(1910,13134550211474074664996),(1911,3800484194429417725972),(1912,6494042131851214160008),(1913,1085469776657326242),(1915,626464157218677832465591206033),(1916,140204712927400),(1917,105015642783906),(1918,56826646987983072070411830951483555858),(1919,465562772287832854860998648845845125038098),(1920,42041440018426925176632528130437988500),(1921,9445872506202152607909),(1922,140754602672307),(1923,77380661380311127124451497),(1924,119860593524918),(1925,51177306289150289358004946477890289670),(1926,1261060128305111060),(1928,619027450555899340452879679642),(1929,56494339979131811446129343966883233798),(1930,12101532537847171039300),(1931,14093884496544566591535),(1932,76775645023141753464930473),(1933,72846525433434467273851046),(1934,11363685274753373192237),(1935,9445818456959310487712),(1936,9335137992517053178016),(1937,111225861386506744799559727),(1938,1013415480079679516),(1939,21103644603739338064692769609220243462),(1940,136351724003460),(1941,75264155684703894810968198),(1942,628946084066479763372562038950),(1943,26297272793355833229623316),(1944,9150287672685047201814),(1945,13023910283276955811888),(1946,2515281263158786803703399991230492),(1947,9335097462319832473769),(1948,12282306612),(1949,13614260143428863828028),(1950,16644177929),(1951,8892375605650314879142),(1952,77380403125888046870036637),(1953,1117016417277452433),(1954,1116971880008917041),(1955,9335178533710396661980),(1956,9335137994716478775460),(1957,9335119980315284979874),(1959,8560320698774942154884),(1961,3023169),(1962,102266125434927),(1963,1026919682631049351),(1964,1013431426018943123),(1965,42208039780443733308565310704352305286),(1966,202864257908784),(1967,1117005970977038491),(1968,1441214007528112175),(1969,5172633493912336950582229276680349),(1970,1384500),(1971,1148554809748234456),(1972,623994323909329235074583462020),(1973,5192923331459046196608327495590057),(1974,1914087021606387720),(1975,42374254149430997343372637628991570065),(1976,1153060607929024669),(1977,12080980020),(1978,1148557008704381135),(1979,9408956501706602660044),(1980,596757225156504618829234905250),(1981,626473528865958842726360621218),(1982,2535563671855448907461402672087084),(1983,16644579497),(1984,16644382784),(1985,136902083944512),(1986,9150670551779823460556),(1987,508942496047464465),(1988,9150233641033048490004),(1989,824256600089084054),(1990,628946084029577244384978870422),(1992,77380144799410672119685280),(1993,846825948721449252445187883030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601279,get4 s2601279 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601279 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a946c38de70d65 0x1f2c3e0870f1352 0x42408380eb1d4e 0xd3c140422d8ce6) (w 0x4240da822d06af 0x3d94075842d0dfe 0x8b60758c6e836b 0x25344f88e951cf9)) (q (w 0x26a423583671a96 0xb543e089831006 0x3c2c144844b05b6 0x250c7b280eb085a) (w 0x23fc36f895d036a 0x24ec36589650dc2 0x41c48880010592 0x3bfa1f4c8e70212))) (q (q (w 0x1dbc3bb89831442 0x134e0758911085a 0x3e3437fce3f1299 0x134c1f4826b0c96) (w 0x8b4082810711ce 0x25740da89431eca 0x259437088ff0dbe 0x4164893b0d96)) (q (w 0x375c47343e99222 0x370456685df129a 0x352c37f44d38ce6 0x1f44235836711ce) (w 0xfa433984d3109a 0x23fc4ae81b51286 0x1b2c37086df12ca 0x2444164842d1276)))) (q (q (q (w 0x3a4c28b43e98002 0x277c38787e91b0e 0x134e075874f0f96 0x2912370cea71ec9) (w 0x277c4c187e91d6a 0x244426986e10f82 0xb243648c6f12ca 0x3d9407583e90002)) (q (w 0x2594637810906ae 0xb24216895d0d92 0x3d9407580011222 0x150c39f876086af) (w 0x2cd4225870105aa 0x20947528d870512 0x1fa43f6870f13be 0x134c20285190fe6))) (q (q (w 0x42408380eb085a 0x6f4777894c880b 0xc7c202826b0546 0x18543788c6f020a) (w 0x244419288e706ae 0x14440008f6501d6 0x14621abcf8107d2 0x49c5228405871a)) (q (w 0x277c39a89830fd2 0xa8a2a1c7cb0f82 0x3bec5fc865d036e 0xd242568ecf0aa2) (w 0x25942a1844b0892 0x10b436485930b8a 0x1fa455746e19132 0x222c38946ff93be))))) (q (q (q (q (w 0x841c58e5708d6 0x1cac4c18efc8e27 0x24442168713024e 0x257437f844b020e) (w 0x3ac6f286e10dff 0x250c2168aa510f2 0x1b8611688e7020a 0x1b82389c2a911fd)) (q (w 0x3d9400083e906ae 0x13a43dc40018592 0x372449d435789b2 0x181c190841287d3) (w 0x13b454789c68e7f 0x3bec1fd81708e9f 0x171420b8a330c76 0x19547a4475b8b26))) (q (q (w 0x35f465c49019e8e 0x12b4276887901de 0x1a946618a8e938f 0x3dc24f8c6771132) (w 0x42328445091a 0x3d02522c93b0592 0x1d8a537c179091a 0x3a944c08e6f048e)) (q (w 0x1cb43998a0d0f1e 0x395a123c2dd01d6 0x91c090812700ca 0x10b403983a10ebe) (w 0x141c28482dd01d6 0x1d1c6458dc280cb 0x1ee408287cb012a 0x13642748f310892)))) (q (q (q (w 0x217c0bd8d9b095a 0x10b4232844500ca 0x21e416e80eb1222 0x105c246853080cb) (w 0x366c26c84e90f72 0x2c0a039c465088a 0xd3c71a824780d2 0x217c58dc2dd01d6)) (q (w 0x6d44ae807302f6 0xb246e4896500ca 0x3d9449d80011222 0x37a2039ca4510f2) (w 0xa043e384d30f4e 0x424216834f0896 0x134e075850318de 0x197413b8f3f03e5))) (q (q (w 0x134a5b0cefb0546 0x239c0398f651222 0x134e5d7896480e7 0x239c00082c900e6) (w 0x2e8668e882a80e7 0x48439589831f25 0x330e4a180eb085a 0x19e420b841d1821)) (q (w 0x3d1c48087bd1d86 0x240450b895c9203 0x3ac000891104fe 0x11a40848943064a) (w 0x259428485071986 0x291449d82c91b92 0x34767b288e700e6 0x740968aff0e71)))))) (q (q (q (q (q (w 0x1d1c09381450286 0x112413687cb0e6a 0x42468e84ad138e 0x10b42838cc3020e) (w 0xb7403980eb1222 0x259452288791eca 0x239c49d82c91b92 0x3e1c0bd885e8e73)) (q (w 0x1114480895d1b36 0x250c192827f08ca 0x3ac43c893b05ba 0x7c0ff8182938f) (w 0x1d1c093828d028a 0x11243e587350e1e 0x41c08489c7095a 0xb24216873918de))) (q (q (w 0x1cc07580011222 0x291443c8f6505ba 0x7fe28184d28307 0x10b476185431665) (w 0x27c44b28de50dfe 0x250c11680eb085a 0x8b425689e0845b 0x8b6075842d03fe)) (q (w 0x7fc1168aa510f1 0x10b447380730306 0x67b280010592 0x11146cd40738e26) (w 0x1ce03988e68307 0x1b6c46d84d3855a 0x23aa37fc0730592 0x140c3638713855a)))) (q (q (q (w 0x1ce603986ff0592 0x23924e3c1931669 0xb2403986d9055a 0xfb46718f1293e3) (w 0x14643f487e713be 0x29162168de5081a 0x31bc083810913e2 0x3d9437f873901d6)) (q (w 0x1cc16486c70e26 0x1ce65478c068dff 0x93c34149f1981a 0x1d962f087648d07) (w 0x2e62552c2ad11bd 0x11241a48b17095a 0x2cce50689df0896 0x13642fd808d1d95))) (q (q (w 0x32c41e680b91b0a 0x1a442b817b04ca 0xe4c1cb83ff00c2 0x48408384691c02) (w 0x2ccc39687a3008a 0xab446988e511b6 0x1cc2168a61154a 0x142474186ff0592)) (q (w 0x36925cccf650a0e 0x348a4cbc42d132e 0x1d546a4864f0a6e 0xe5c03387010e9a) (w 0x1f1c38788030f4e 0x380422587cb0f82 0x347615688d29987 0x265c08381091985))))) (q (q (q (q (w 0x3d942168b9906da 0x14240398d1d1d06 0xc8c0c44b998a0e 0x34146668351069e) (w 0x219c2768c068313 0x22146828cb905a6 0x333622587cb0e1e 0x50a39cc4ed0e71)) (q (w 0x9b464384c9025a 0x112c3e58747199a 0x11ac1b483671a3e 0x19c002873b05ba) (w 0x41c022872d024e 0x10b459987cf12e6 0xe2c0388742800b 0x108c05d8005096e))) (q (q (w 0x1a442b817b04ca 0x219c16e812700c2 0x11ac1b38c0d0e72 0x2214599872d0f9e) (w 0x2a9415688e511b6 0x1668e842d14c2 0xab44728b3311b5 0x141b6846b0f9e)) (q (w 0xb247b2842d1732 0x1674186ff00e6 0xab447285971551 0x1cc37f8465088a) (w 0x482002c0050a22 0x1cd4022832f020e 0xd3c22587cb13be 0x141c2848685085a)))) (q (q (q (w 0x3d941648e83000a 0x285c237432f91a6 0x1cd44c180451e1a 0x10b43e587c113be) (w 0x354c146438b91a6 0xe8416e81931cae 0xd2c1a88f350aaa 0xe2c22584490692)) (q (w 0x163c19788dd0a76 0x10b426988d311be 0x1428385090d0a 0x3d9416480731d06) (w 0x338c3e18a88865f 0x265c08381091986 0x1424283832f06da 0x147418f65085a))) (q (q (w 0x19e417e86a4865f 0x16c00981eb0606 0x3cac1bf82cd047e 0x17440e58b050ae2) (w 0x12b463e85550ba6 0x119422584490692 0xe2e29d858f085a 0xc1442b817b02e1)) (q (w 0x3d6c35a8d0b07f6 0x2c142b781bf0bbe 0x25cc235810506ce 0x1f1c4c189a9104a) (w 0x237429d838b0f82 0x236c46f81b50b1e 0xcbc3b284d311a6 0x3d9413f842d08ca))))))) (q (q (q (q (q (q (w 0xc9437f80730592 0x1430a8e830d56 0x41c0848a44836b 0x6d4197c50318de) (w 0x160028e831eca 0x19ac4ef8977179d 0x10b46d287b50f9e 0x2f3a0dac537069e)) (q (w 0x277c4bb86530cd6 0x9d430b89b889a7 0x324c26987a3100a 0x239230bc34f0a6e) (w 0x2a9415688eb1d16 0x13642748f088ca7 0x18147628d4f0e73 0x377c46f867710d6))) (q (q (w 0x1a14475888511b6 0x1d5476c473b855a 0x41c0848701100a 0x14dc0da819709a6) (w 0x3ac2168c89069e 0x2f9439c474386da 0x23ac47288db1d7e 0x34743a182ad11ba)) (q (w 0x14d44328b068f6b 0x15642a982dd0692 0x1d3c2e9819d10ce 0x377c2ef8cc51736) (w 0x165415688eb110a 0x1ed430b8ec11d72 0x1a14216873b06da 0x1cc37f800501d6)))) (q (q (q (w 0x237a002cf650592 0x122c33482ad0b1e 0x185e2888465088a 0x1d0c46e85950cd1) (w 0x185c24582ad11a6 0x119422280050a22 0x1bfc16480731eca 0x1ce54786a4800b)) (q (w 0x20146cf85df1b61 0x10b429b834f09a6 0x14dc1a784d28593 0x3b642038ae889a7) (w 0x1f3c402839312d2 0x225230bc4d30f46 0x31e237fc18b1e92 0xacc7c1474f980a))) (q (q (w 0x1f0e1f8852e8f6b 0xc3244ac64f0ab9 0x35a461842f385e6 0x2ae411d8b04861b) (w 0xaac55e4a458c22 0x1ed63da8a61913e 0x7ca4a0cc951281 0x3e0c44f4a8995e2)) (q (w 0x2ba610781a8954b 0x1552578c09703e5 0x2572583c5511d92 0x15c25ccc9430b02) (w 0x26a473e4bcf8c0e 0x15644a14c059006 0x8d611a8b549913 0x2a22649cf2d0ae5))))) (q (q (q (q (w 0x3b42544c2a30382 0x2cfc1464c958b96 0x22d43da8f7e967f 0x3dfc45a4cc38f6a) (w 0x33360828b60998b 0x3c1a671c2650c89 0x22c45e74d1d8b9a 0x172c3224bcf83e6)) (q (w 0x330e66188fe9a93 0x13843524d538f6a 0x17ec1d881f29afb 0x19e433d8c790bfa) (w 0x37862e585cd0caa 0x7ca544cefb1511 0x2fbc3548de58b9a 0x37a635286550cf6))) (q (q (w 0x38062e682090c79 0x2ae2550c2591541 0x3c842ba8b610226 0x394e54781790382) (w 0x278273ecd7b03e5 0x18046a649e181d6 0x11ca741ca8f05f6 0x18a46a64e8b93f6)) (q (w 0x3a4e10386448c53 0x164429d8d9518f9 0x350474985529b2b 0x350410385529d27) (w 0x18a62e68628840f 0x7ca74ac3191da9 0x3a9e32a867b17de 0x2a3c17d85fd1ca5)))) (q (q (q (w 0x11ac0848f269ca7 0x347e68f842d08de 0x15442a98d911b01 0x171436c8b710caa) (w 0xfec0594eb58b22 0xd8c01b8031001a 0x82413381930ab2 0x37e431d86451b1e)) (q (w 0x13b428e851f15a6 0x119455484e909b2 0x17146a98325085a 0x1a6c36c85910cd2) (w 0x99e69d84451d6a 0x185a34dcefb02e1 0x22b41b681b50a6e 0x144455485790b16))) (q (q (w 0x1b642168465088a 0x6d61a788a1115e 0x48477d80950bb9 0x17ec58d8acf10aa) (w 0x147428f8ed110c6 0x21fc27484d909da 0x5ec65845dd81d6 0x218c58d88550c2f)) (q (w 0x11942ee8de91ca6 0x354c3e5873510fe 0x10b41a780eb0896 0x1d0e2be87428bbb) (w 0x22b42c585dd0cd1 0x1b640da88a90e86 0x2a0c45c41b59142 0xdb426982c90f9e)))))) (q (q (q (q (q (w 0x2272164c42d0afa 0x22aa0dac89b036a 0x6d644d81b504ce 0x22d2133c58518f5) (w 0x181c54741b5836a 0x19ac3a744d39a9a 0x181c6a645dd8caa 0x134e17d84d28e87)) (q (w 0x32623a7c70f1d45 0x8cc1344acf96b2 0x3d2a58dc0bb0166 0x3bec73e4b598cf6) (w 0x1a8263dc6a70ba6 0x3cba64cc5d109ea 0x237a6a6c26f020e 0x363e2ef85e1137a))) (q (q (w 0x10b42c0834f01bd 0x29943f489df081a 0x9b450340df8fd6 0x181416488ac9cfb) (w 0x13842e98ed11156 0x2a3c6a789e313f2 0x36c4667823f1736 0x103433b884710c6)) (q (w 0xb2643f88b31172 0x3462751c3cb0fb1 0x63c0058c9b06c6 0x2d64354418f8b0e) (w 0x22a25acca8f0d4a 0xb2645c82c91df2 0xc0a68ccea30d41 0x18245828a4500b6)))) (q (q (q (w 0x7cc2eb86a89d47 0x7047c54eb9951e 0x7047518b549d7f 0x63c6e58a8f1df6) (w 0x161c2768c990d4a 0x18240898a44831f 0x70418d8b550546 0xd8c5834a458b0e)) (q (w 0x15bc0e18ab8960f 0x2c1a6e5c6110ae2 0x372c1d584430012 0x17446fc82fd1526) (w 0x14ec35086a50ba6 0x174c7818b1c9b97 0x285e0848a169d47 0x22aa760cdc70055))) (q (q (w 0x103466c851901be 0x1114454848b0a06 0x37e45088af08ca 0x30c4b9849b0255) (w 0x3b8439e8701020e 0xa042d78d871422 0x260c41280450d52 0x277c16982d50e1e)) (q (w 0xdd43e587c10f8e 0x10b42c0834f0896 0x19640c740c39aa6 0x22ac5ac82b5148a) (w 0x111409e84ed0186 0x22bc355832508ca 0x22cc06f88a110fe 0xdd2061cd530592))))) (q (q (q (q (w 0x322c0b5412b869e 0x3b443e580950e8e 0x12b426c84e9134e 0x29140f9416b82f6) (w 0x372c75186590cf6 0x5aa0c7c53b0b0e 0x22ac0c784ad165e 0x3e1c44e88550256)) (q (w 0x37c061886305ba 0xc942168465088a 0x228443f88af0d56 0x30e6a982c91166) (w 0x14242838a17132d 0x22b41b6857f0eca 0x2284457842d0186 0x30e07582c91166))) (q (q (w 0x100c1f685e713b5 0x4ae1248ee081bf 0x1b1c45c88af065d 0x22cc06186db1152) (w 0x13b45ac40c381d6 0x6d4061889a82d7 0x63e3038b548187 0x1ee40dac60513ad)) (q (w 0xa0633b84e109ea 0x2b12164c5e30bc9 0x30c45a43759d16 0x34c25384428937) (w 0x9dc54982d101a7 0x17962418e16894f 0x369a4b9c6cb17c9 0x1b7c6c249978b02)))) (q (q (q (w 0x285e0bd8cae93b7 0x1bfa522c1791c9d 0xcf441746ff8322 0x2cbe2bd8e32905f) (w 0x37825f2c4851c0d 0x1b247414c8b8b16 0x18a631a8628995f 0x382256ac4cb15a9)) (q (w 0x167c71b4d858b3e 0xb262d082c89b4f 0x38fa1c1c5fd0705 0x15fc3b24dcb8afe) (w 0x2b3e2bd8ace8ecb 0x3dba413c581104d 0x19647b14de18846 0x2b665e28ad89c0f))) (q (q (w 0x367a4f8c58d13e1 0x5d45a84d9f8afa 0xe0e11d838296a3 0x31ea703c3211c0d) (w 0x6447804c7b951e 0x27f62bf89fc9c13 0x353a061c2a70185 0x227270bc86b1d8a)) (q (w 0xfc42b740c38186 0x17d62fa856e9c67 0x1a94354867b1bc9 0x3cdc0f94de5951e) (w 0x38de63d86550cf6 0x194a71fc3630ab1 0x354c002857d0b02 0x25cc39c8d208ca7)))))))) (q (q (q (q (q (q (q (w 0x23942bf873a8e73 0x144432988dd0e72 0x142bc86690916 0x111447588e10d8e) (w 0x2502329cd5308ca 0x168e002859f0b46 0x194e06182ad0ca5 0x3c2239cc069024d)) (q (w 0x276c1e684d90bf6 0x5ec21182651962 0x19a4245873910ae 0xab446f88e50db2) (w 0x16042be8465088a 0x1f2c39a8d53000a 0x191239dc42d1c86 0x17146f28f6b04aa))) (q (q (w 0x219c47284ad0db2 0x140c2d5832f13c2 0xcbe442842d088a 0x1ce442b842319c5) (w 0x16ae59985c50e5a 0x15c402d823f02e1 0x6e40498f2b160a 0x1eda4a0c17b0a76)) (q (w 0xccc0338309049a 0x219c16e8127065a 0x1ce442b894102d6 0x1e4439a870f008a) (w 0x237c1c587cb13be 0x1b6c2d588e50afe 0x221446e832f11b6 0x119415688d31176)))) (q (q (q (w 0x143558325085a 0x2382022c73b1aa6 0x168a022c045055a 0x11421685790b2a) (w 0xac406186531aa6 0x3d9c45c40458186 0xb746b7886282d7 0x35d44b2432f85a6)) (q (w 0x32a21c5c81b0f76 0x196415145a3837a 0x5b404d8f5e8b57 0x16ac6d985d102e2) (w 0x5e471b81b70636 0xb4c16e887909da 0xa0471b409b9132 0x250c423818f10f2))) (q (q (w 0x1b344ae8581081a 0xa0618f85791132 0x2574329c6c9175d 0x2594140894d0afe) (w 0x25546a98001119a 0x1b8411642819276 0x3ac42a188791c86 0x10b449d82810a06)) (q (w 0x1144aa849b119a 0x362c6668c6e845b 0x29bc42f80650846 0x1cd40de86df0e72) (w 0x16043e5894d12ba 0x11942228e430afa 0x42bc8899085a 0x37244b289551aa6))))) (q (q (q (q (w 0x7b468f4065808a 0x62468282890ce6 0x26c1518d4d04d6 0x2ae477d80410226) (w 0x375c29d83f71e6e 0x11942ad81bd1a96 0x15e444c8911085a 0x25944aa8d530002)) (q (w 0x62602289431b92 0x1cd40bd873910bd 0x1ee408287cb0eb6 0x13642748f31134e) (w 0x1b7c5378901095a 0x6244a6857f12ba 0x111411680651286 0xc9444c842d08ca))) (q (q (w 0x354c24d8001119a 0x114473804512aa 0x1966538de48003 0x239c45a82a50001) (w 0x2e045844001808a 0x205c2e040459df6 0x7b640e83788313 0xcb2116c13302d9)) (q (w 0xb7443c428186ea 0x396072886286eb 0x182a061c0c31169 0x181462a43798642) (w 0x14ba24dc53b0b0e 0x17a450e45438832 0x17a60bc852e8b83 0x30a305c6d919ad)))) (q (q (q (w 0x600080eb1eca 0x934061c2490ec5 0x173470086a28dc3 0x1b2436685f9062e) (w 0x350c13346a38cee 0x347418b473b8a76 0x12aa366c6c90d9a 0x64440d41398272)) (q (w 0xc1435a46cd8d9a 0x15d432e85df0546 0x11b41b381050ae6 0x140c4c189a91506) (w 0x17142768d388eb7 0x1bfe36f86150dfe 0x22d240dc6550d49 0x1cac70e481d8db2))) (q (q (w 0xa0432e875b060a 0x37941698bef0382 0x249a423c5031bd2 0x13cc42349419552) (w 0xd9c4c18b44908f 0x15d4182876f0546 0x70414082890cba 0x37941698bef0bfa)) (q (w 0x218a4b9c4f31bd2 0x29724d3c70f1366 0x2f1418886af17a2 0x27863f988531b9e) (w 0x2a0a423c8471135 0x1ddc4c189e5080a 0xa047378ea50ede 0x22ac431870105ba)))))) (q (q (q (q (q (w 0x42403388a1115e 0x140c0908127020e 0x192c0fb8ad8880b 0xb4c144828d0666) (w 0x145c1b484ad1bd2 0x26a43c787f31506 0x1ccc39a8a0d1306 0x156c202872d0e56)) (q (w 0x211c44d85030c2a 0x140c4b9889a880b 0xcf432489e0908f 0x25cc4d3889a92e7) (w 0x10143288433108e 0x14442ad84651282 0x435188b90a06 0x22d2202c81d0c2a))) (q (q (w 0x445288a91a7e 0x207636f893a8d47 0x101620286a30db2 0x21fc202858b1169) (w 0x482202c325056a 0x211e08286a39332 0x9bc0838bdd0515 0x39bc2e087609283)) (q (w 0x10d408386a28b83 0xb5416d85c08d47 0x3d421d8a188b83 0x31fc15181c30a72) (w 0x25f64be81209333 0x3a9414681970f6d 0x170609585c0934f 0x17044f0ce6f0659)))) (q (q (q (w 0x3a9408480670e02 0x1cd43878121024e 0x1a8c28c87f30f22 0x228423288b90e12) (w 0x2eba50cc40d115e 0x22cc50c8a5d8d8e 0x286644d88b51156 0x34fa537c64b1e2d)) (q (w 0x22944548aa98db6 0x2dec1b24b33916a 0x195c0bf80fb08b6 0xb4c16e832f10c6) (w 0x2d1627286db0912 0x269c1448e6f14dd 0x26a450687011d4a 0x15ac3c38789020e))) (q (q (w 0x18c42a8b450666 0x22bc450806900ce 0x29be4558001114a 0x218c32c80fb1331) (w 0xccc18282dd065e 0x49c399878f0662 0xcbe00088a514de 0x48419681071bcd)) (q (w 0x1ddc50687330f12 0x26660338063134e 0xa241b781090eb9 0x1cac5068983134e) (w 0x2d144cc81270e5a 0x934124824f10aa 0x229445788a1065e 0x1f9474d88ab0002))))) (q (q (q (q (w 0x22a445984890db6 0x286400088b5114a 0xcbe44e84051136 0x171469d8d710915) (w 0x34fc6ca44058c16 0x1b642e28d3b080a 0x10e454944058b0e 0x266620c852a8ebb)) (q (w 0xc243808ee10511 0x1ad408480670c96 0x26a409081270d5e 0x1fcc3f387350e1e) (w 0x22e438485190d46 0x286645788a108ca 0x29be26e84ef1da1 0x17440f9875d1da1))) (q (q (w 0x1b1c53786a11d46 0x286433b818f0936 0x10142ef88b3081a 0x22742c38b3318f2) (w 0x119445a887f114a 0x226c197853b0002 0x10167998518865f 0x1d7607a843b1411)) (q (w 0x29824b7c96f0241 0xe4231432f865e 0x22d250cc3610c36 0x1f344d2432f865e) (w 0x181436247cd8cee 0x240c68d88ce934b 0x14625a2c305063e 0x9ac1514b7b9af2)))) (q (q (q (w 0xcb4095833097bb 0x582637ce6f0257 0x5c2654c07701f6 0xd6c2ab4ccd812a) (w 0x40422e4ce38ba2 0x10e43888d05993a 0xab44934d1b8cf2 0xc145ee4d1d8002)) (q (w 0xb74559828917bb 0xab447f887903fe 0x2f741964d1f837a 0xab447f896d0512) (w 0x25925eec1bd0f22 0x140c15687b9036a 0x1a745ee87f30a2e 0x12b40828d1f0d2a))) (q (q (w 0x347e27984ef09ba 0x1c120ffc2ad03fd 0x2692382c685158e 0x1ee44d2c965168a) (w 0x7fc34a870510f2 0x1e3c3f985170a06 0x347c09087330e6a 0x12b427984dd09de)) (q (w 0x25744f28aae8e0b 0x3bec35985cd10a2 0xc14156889912ca 0x19ac0de81050b56) (w 0x26a45b64b458cee 0x2594090872b1306 0x7fc33b8b45055a 0x6f440d86a90d4a))))))) (q (q (q (q (q (q (w 0x1b1459c8f76968b 0x2db62eb85cd0de2 0x17146718e070de1 0x3b8438081971286) (w 0x21e45b681f3043a 0xa2c144819305ba 0x197432f82770d4e 0x255415185ab04d6)) (q (w 0x338e47f88991222 0xe2c10d86511559 0x21343dc87d1010a 0x1eec2b886b307ee) (w 0x21e432a866b0cf2 0x163477982dd0d4e 0x1bc428182810b9a 0xc7c77d831512ca))) (q (q (w 0x41c0848ce3060a 0x22645a281bd020a 0x18d45b0438b91fe 0x18d46d786f08c6b) (w 0x16ac44c8b6d03e6 0x21e415182770cbe 0x9ac353828905ba 0x2d140de82a30b56)) (q (w 0x28d44b2463591fe 0x26a44c18305063e 0x25ca51ac1210e56 0x11b430a8aad8866) (w 0x23fc4b286f10a06 0x188c0ba8f4499c7 0x1b1463d85df112e 0x226407d840d1b5e)))) (q (q (q (w 0x16bc366895d0cee 0x78c3c04c7b9e52 0x7dc3c0c24903c7 0x15ac5fa826d1a3f) (w 0x21e416e8289051a 0x1cc4412895518f6 0x1b344ae86ab0242 0x18d467186770d4e)) (q (w 0x1cac39a8983146a 0xab447f838b0242 0x34742ad8705168a 0x13bc3dc438b865e) (w 0xa044b2463589ba 0x1c161518d2f060a 0xa241358651108e 0x8c611881f2908f))) (q (q (w 0x4142b58d1f17e9 0x25943668d2f12ba 0x211c135826d0a06 0x255414681bd0512) (w 0xe2c16982ad11fe 0x5d46bb438b865e 0x37b410b81f305fa 0xc1442f82a304ee)) (q (w 0xb4c199832d0142 0x41425683ff168a 0x48428b851900c2 0xab444c88ff024e) (w 0x26920ffc1bd03fe 0x18d428b88790a06 0x18d625684f30d2a 0x18542c68aad0eb5))))) (q (q (q (q (w 0x6f42ad89650de2 0x1b346ec469591fe 0x346a34ac5190d2a 0x2db42eb87b9091e) (w 0xbec2478d048d9b 0x7cc30286cd0d4e 0x197432f827704f2 0xc7c6978daf0d8a)) (q (w 0x1a5428189650cee 0x226409081050c6a 0x27943c481ff055a 0x1ddc506870f0e66) (w 0x6f4232838b0ede 0x24ea0ffc32f1a3a 0x7fe19781ff055a 0xcbc0ff82ad1199))) (q (q (w 0xccc5d189a683ff 0xb7446e87911352 0x219c77487f30fce 0x12b427984570a2e) (w 0x238444288d3180e 0x31bc2e083548717 0x1fcc03387910e02 0xd5620685191856)) (q (w 0x301c1c584ad186d 0x65c46e438b910a 0x12b41d087bd0646 0x145c48483ff0802) (w 0x22ec4698dcf0a32 0x1daa31ac86711c2 0x2e8c0fb830700ce 0xccc1968739024e)))) (q (q (q (w 0x1f9c3c887351352 0xd5447286350fe6 0x234c45d88e111a2 0x19c2008c868c6b) (w 0x49c6e785191212 0x1ddc4c1873313ca 0x219c31a828d0ede 0x23941c582d3151e)) (q (w 0x22ec469850306aa 0x446b88e1110a 0xe2e084810711a2 0x353c26e84ef1e11) (w 0x1a146ef886b0c0a 0x1a564758677110a 0x6e405781cb0716 0x163c00088d70cd2))) (q (q (w 0x23ac39f86948717 0x191464586a48d2b 0x215c1ff84ad04ca 0x163c62e85190a2e) (w 0x64c3a788668d9b 0x1a9413281db09e6 0x49c2ee885700c2 0x1f9c39a89a90e72)) (q (w 0x1b362c786cd0fe6 0x171410e89a711b9 0x18d42798d391bca 0xd544728885051a) (w 0x234c45d88e111a2 0xe3470f8c868c6b 0x373c28c80670802 0x260c39989e5024e)))))) (q (q (q (q (q (w 0xb4c31a876f0eee 0x140c1aa88e50d9a 0x41c084838b0d2a 0x234447088bb11a6) (w 0x25ca1c5c00111ae 0x11b428c8433081a 0x1a5431ac7f30a06 0x48439587351306)) (q (w 0x446b855b0716 0x9244d3438b91a2 0x234c08483548d2b 0x140c35188e511c2) (w 0x260c31a435591d6 0xd54090872b0e6a 0xe2c36386d911d6 0x239c45d88db11a2))) (q (q (w 0x7fe197855b03fe 0x1a844ed84171801 0x2d8410b825d1466 0xab444c81bd1bd2) (w 0x1eec75f82cc86ab 0x1a9440d86590ae2 0x9346f3438b837a 0x49c199832d00ce)) (q (w 0x1ddc50687330f12 0x14ec20f87d88c6b 0x37242d1852f0caa 0xb4c7c3885f02f6) (w 0xd544ae838b8716 0x41447f892709ca 0xd5600082ad1b92 0x214c03387351499)))) (q (q (q (w 0xc142e086b30e02 0x196433585ab0e0a 0x15da359c91112aa 0x3e22366cc4707e2) (w 0x14bc43c817b05ba 0x175c3dc86cd0bd2 0x19e42d58ebf1df6 0x1a9440d86a90cb2)) (q (w 0x1b364ae8dc91132 0x192c19989fb1e2d 0x269c14482490612 0x1b3416987058c6a) (w 0x249c272891112aa 0x25746e489650002 0xd542c685891286 0x6f408281070212))) (q (q (w 0xd5615688ff119a 0x1d3e4d389b31dd5 0xc244a18a0d1306 0x240443c872d0e56) (w 0xb4c729812117ea 0x24444aa84651bd2 0x23fc49384e51132 0x37244b28355119a)) (q (w 0x211a3b5c001055a 0x1ef6090872d141a 0x372449384e50715 0xe2e00082ad12ba) (w 0x39ca423c1bd1ad9 0x3a945fa87bd1422 0x1cb43988a0d104a 0x160448889550242))))) (q (q (q (q (w 0x250c16985af0766 0x14ec40d86a10fb2 0xe2c08988470caa 0x37244b2876b12ba) (w 0x23fc46681bd08ca 0x4156892709ca 0x3ec6af438b86aa 0x1d3a3b5c4e502f2)) (q (w 0x3ca43b5887905ba 0x260c4128a110d9a 0x1cb43958731141a 0x37244b2891112aa) (w 0x1aa42d7894312ba 0x484000892709ca 0x1d3e204861e8d9b 0x1ab46e288251b4e))) (q (q (w 0xc1c12685070a12 0x15ac3de87310612 0x24444aa812117ea 0x250c36682d30ed7) (w 0x15e42c6858912ba 0xd546e4838b12ca 0xab446688ff037a 0x3ec704884686ab)) (q (w 0x152a1c5c1bd000e 0x19c0cb8a4d06a6 0x17044b687010b5e 0x160448889550d66) (w 0x10446ed87308a97 0x2d4442f8739049e 0x19744b68a890b5e 0xb7443c88990caa)))) (q (q (q (w 0x34dc0f28e868b83 0x1eec028837f059a 0xe2c48985c10ae2 0x250c0bc87070b02) (w 0x6f416e809b10f2 0xab44ae84e5119a 0x17065a880448137 0x2264383838b1226)) (q (w 0x28421c5c17b09ca 0x16044d3832d1ea6 0xa8c4a185af060a 0x195432e853b0d4e) (w 0x217c0bd86350b46 0x41c084809b1f0e 0x25540de8465020a 0x259449384e51222))) (q (q (w 0x233436586df12ba 0x25b2359c001055a 0x3ec32a853b112e 0x44c7948179108e) (w 0x233416e809b10f2 0x168a04dc4e5055a 0x2fd418282a30cba 0x217c0bd86cb037a)) (q (w 0xab436f895d1f0e 0x184455c85748d9b 0x176429283a31aee 0x196c29d86a7193a) (w 0x211c6a8806d0caa 0x5ec36681131e52 0x1acc04d8f8710be 0x249c27281bd08ca))))))))) (q (q (q (q (q (q (q (q (w 0xab436f895d0d96 0x214c78b409b8002 0xa245ee83090c96 0x18d44a18525934e) (w 0x41c0848df91e32 0x255423286cd0716 0x1a5c34f89651222 0x249c3658f8710be)) (q (w 0xb4c46686df12ba 0x415688ff0136 0x250c2c0876a8717 0x41408988470a76) (w 0x119404d82d30716 0x259446688ff037a 0xab436f895d0d96 0x4c40418f548137))) (q (q (w 0x1c040ad81611dc2 0x1cc200dc01b01f6 0x1a4208815b9eda 0x170442f438b8e72) (w 0x152c44c84690716 0x41c084801b1226 0x22644888955037a 0x2574365896509ca)) (q (w 0x16244a185790dbe 0xb7443c870702f2 0x6e00082ad124e 0x1a9c0418efb0b55) (w 0x20e07d889702c2 0xecc3808dc50d45 0x16bc2ec8d871422 0x16ac151896d04d6)))) (q (q (q (w 0x226448889551df6 0x250c4ae8001124e 0x292234c2d505b6 0x1a454684110452) (w 0x11a45a8885f049e 0x20943c78c6f0e36 0x1ccc50683ed0e3a 0x484396872b0e62)) (q (w 0x21e416d895d12aa 0x20c489804105ba 0x21e40bc87070036 0x139444c81bd05ba) (w 0x1b2c4b286df124e 0x415685890af2 0x41c08487048037 0x25540de801b0ed6))) (q (q (w 0x257436589651222 0x16244a185790dbe 0xdc6b9401b855a 0x3ec44b81610d4e) (w 0x1daa041c4e502f2 0x3ca4041887905ba 0x249c0de801b020a 0x1b7c4ae86cb12ca)) (q (w 0xab42c489430af2 0x18d4292401b8002 0x6f43b581070212 0x2594493891112aa) (w 0x16244a185790d96 0x6c16986970d3e 0xab447f86df12ba 0x4143b544698002))))) (q (q (q (q (w 0x250c00d82d308d2 0x6f404d85790b12 0x1b2c4b288cd11fe 0xd5415686df12ba) (w 0x235c2c78aa88037 0x40ff801b11ce 0xacc473401b865e 0x6e197801b0552)) (q (w 0x13cc26e84ef0031 0x484713832c8033 0x7fe1268e6e8137 0x26e16e8d2b0135) (w 0xcbe29d81a10c35 0x177c2ba898f1c1d 0x192418886af060a 0x26a44c185030eb6))) (q (q (w 0x1394276886c8623 0xd1c1a187ba86ab 0xf440a58460868f 0x1eec120830302d2) (w 0x197432f898f1bda 0xbec5478efb1d7e 0xc0e27281bd02f2 0x7fe19681ff0665)) (q (w 0x16cc1a684090789 0xe842d9874e878b 0x265c59544699b82 0x149623687f10866) (w 0x15222a5c3c706c9 0x1b2c70b45b38042 0x77477045c18cee 0x1c040eecc6f03fe)))) (q (q (q (w 0xc5c13b82a28c6b 0x1abe13682888d2f 0x2592359c0f514b1 0xcca366c8990b82) (w 0x1c1616d828d03ee 0xd92383c4f300e5 0xf1c1f884291b8e 0x1d3e6f288668e37)) (q (w 0x1d6e0c681bd0372 0x18b40ed8e030ae9 0x16342978f210c72 0x4477989da8c73) (w 0x11842fd8ab91826 0x19ec33c85710ae6 0x163427286550cae 0x304c1f985768ed7))) (q (q (w 0xbec1e3871b1162 0x2ae238dcd5f0a5e 0x3c6c79086391eae 0x118231cc58d0a5e) (w 0x195432b86790e36 0x14bc6af8d1905de 0x2ae2177c17909ca 0x37e478c471b8026)) (q (w 0x3ca418147bb90ce 0x239c44c8589065e 0x211c02d85a28607 0x168e2c4853b1a96) (w 0x15cc2b883f70e35 0x19e423088b106b6 0x162429d86570cf6 0x118c3ef89a28e37)))))) (q (q (q (q (q (w 0x119424784f31412 0x190c0898c628f7b 0xbec12a85fd16c2 0x16346f489f11bca) (w 0xbba321c4f3037a 0x3cf409242ef81ae 0x21e23efc72b0fb3 0x1fc6071853f05de)) (q (w 0xbbe07182ef10e5 0x3a8c3dd871b0d49 0x1eee2c484e50a76 0x3a8c38d83030d49) (w 0x1eec2c484e50a76 0x1aac07187f105de 0xbbe232801b01ae 0x1a9417d81790c71))) (q (q (w 0x1194272876b0d42 0xbbc3ad88790dfe 0x6c07180d709ca 0x38c43142ef9276) (w 0x18e60bf8cb08607 0xec400980170681 0x118237fc36106b6 0x346098017068a)) (q (w 0x379238dc3b10026 0xbbc15c476b8382 0x1ef2177c001124e 0x14440de83110b12) (w 0x239c43c895d15d6 0x6f418847bb8a06 0x226432188788f7b 0x35c23287bb056e)))) (q (q (q (w 0xade177801b01c6 0xae2177c18d0ed5 0xade0008927056e 0x36c07381090c69) (w 0xe641a68e9e8c87 0xd946b9439b8736 0x225c0b080851b66 0x5e45478b6f0106)) (q (w 0x3ca40998ec08107 0x24c129804502de 0xc6c0f281791132 0x1cd432181248ed7) (w 0x1a41cd87ab0f22 0x16043b5885f0822 0x5e42d189430106 0x1aac23285070a12))) (q (q (w 0x41aa80db01ce 0x22644ae891112aa 0x1eee06b80e310f2 0x260c219834d190d) (w 0x1a43ef899b17f6 0x1c7404580a4869b 0x190c37c878d0e32 0x1a406f834d0212)) (q (w 0x1dac42f824f0822 0x250c0418581043a 0xd5406d80e701ae 0x226448889550002) (w 0x168c4ae80e310f2 0x21e4355846502f2 0x1492041c7bb01c6 0x1e1c3c4898312ee))))) (q (q (q (q (w 0x18c1b7897e8117 0x239c04188fe81bf 0xadc35586f10036 0x449340838572) (w 0x20e15b881d0106 0x15c4547862b0d4d 0x39a432b865b1e7e 0x6f444c887909e6)) (q (w 0x239c2c6851108ca 0x144437880e301ae 0xae400089270d56 0x20e00d82b70106) (w 0x20a154c2a91169 0x37a041c8cd198a 0x10e459b42b78212 0x17a21a6c4f30cf2))) (q (q (w 0x1ef443845259f0a 0xab446d45a390ce 0x18d23b5c58f1552 0x2374045c08b06de) (w 0x23444728d8f07ce 0x2f1423889ef11a6 0x163c3b585030f7a 0xdbe4d489830566)) (q (w 0x2394321850313cd 0x234c47088d111b6 0x36c073836f055a 0xdbe2c78aa90566) (w 0x140c1568aaf11c9 0x6c1b787e70ed6 0x140c54d436f8106 0x12b427988710b46)))) (q (q (q (w 0xd9400381cc8b47 0x17141e68dcd07e2 0x17f412a8f3f0b96 0x219c6f28d3913e2) (w 0x1b64156875b110a 0x35c55485a306de 0x20c2c7801b01c6 0x73415688d6839b)) (q (w 0x1f920e6c0830002 0x22a436d848919b2 0x734041801b01ae 0xdbc2c58b3286df) (w 0xdbe0e680830002 0x227c459808b1155 0x36c073833b0a06 0x26a44f783e7178a))) (q (q (w 0x26f44c1850308e2 0x260c28189ef0bbe 0x279c321408b9352 0x140c450889f1166) (w 0x22c28189a9178a 0x1f9c1d485188117 0x20c00d808b0a06 0x218a045c36f039a)) (q (w 0x17740c681c10e0e 0x140c07189a90622 0x87442885c28753 0x37943ea88190ce6) (w 0x218c23886f91786 0x100445088af10fe 0x38c342838d01be 0x185428180db01ce))))))) (q (q (q (q (q (q (w 0x14646e78125095a 0x37e281855b0a2e 0x21541778d8b16c1 0x41462e887f10c6) (w 0x146406f84ad07fe 0xea439587e70a2e 0x22c36c858b056a 0x38c041836f0a06)) (q (w 0x2392045c1cd0036 0x2b8404540df8556 0x445281cd0106 0x35f4491408b839a) (w 0x22c41d8082839b 0x34bc0de82b88107 0x21c427285c08117 0x1b32177c87b10c2))) (q (q (w 0x20c177893b09e6 0x33ca177c01b01c6 0x246c24686cb06aa 0x1194177892b10da) (w 0x6c07180830002 0x19dc39f870685df 0x1f343a1870686ab 0x5a1b7c67709e6)) (q (w 0x32bc50743a99462 0x168e041896487cf 0x1c6a2e0c0e310f1 0x3ca43f7835d036a) (w 0xbd433b808b08c6 0x123c50484390cbe 0x13cc06b851108ca 0x6c17785a30b82)))) (q (q (q (w 0x22e000892711ce 0x20c04582ad1171 0xdba0dac08311d6 0x1b1c156830310fe) (w 0xbd63028db085df 0x21fa181c0e310cd 0x440c681911e56 0x1b1c232830306aa)) (q (w 0x22c00d81b505de 0x2a3c4f181cc836b 0x19dc446873f05ea 0x6d4495886d0d8e) (w 0x6c07180830002 0x22e466801b8116 0x2e6a0dac4ef0f65 0x73646788810f9a))) (q (q (w 0x1cfc0e684dd0369 0x22c46786c705ea 0x4041801b1182 0xdc01880b28107) (w 0x141c219846c8117 0x7360ba8ef6836b 0x373c28c89091781 0xbd6127885485df)) (q (w 0x1a943508277157d 0x2ca181c5ab0546 0xd946924355811a 0x137421c845a86df) (w 0x168e011819888db 0x1cac50689831339 0x1cea2e0c1210e5a 0x17762e285c38b0a))))) (q (q (q (q (w 0x219a31ac4390cc1 0x1182321c8d105ba 0x3400983450202 0x174437f83b1002e) (w 0x1c1e3288a828d9b 0x49a0adc15b024d 0x1a442b473b967e 0x1d0e22b85508e7f)) (q (w 0xf5a3a2c7450731 0x17ec22b86ff0cf2 0x182c2e289bd18fa 0x1dae272852c8eb7) (w 0x1ece27283350a59 0x1c6a3ddc65708b5 0x1ef61d789a30b96 0xdbe2728c9d06dd))) (q (q (w 0x33d23e6c0c50201 0xf5c5008d3b0caa 0xdba3efc5910b8a 0x1a942e587f18cae) (w 0x1ece27287b31922 0x346419ac3350a65 0xcd46c848198d4a 0x195c1b7845b1a02)) (q (w 0x227c27287b31032 0x18a63148d28866b 0x1ece27287f50f79 0x1ef627286370a51) (w 0x340410486130c81 0x37e41b782fd0746 0x82c0a786570cf6 0x18a43d987bd1922)))) (q (q (q (w 0xc94272887f0ed6 0x182c19282b50cd2 0x34043f8436f8912 0x8f2314c4e51a32) (w 0xd1211ec48909ca 0x15fc45643b18762 0x130c28d47b39166 0x2ebc43347bd880e)) (q (w 0x207610482689033 0x1d966e586490ec9 0x13523ddc7bb0d49 0x260c5bd48479baa) (w 0x1dc1b248619352 0x193476c847090db 0x222a438c96906da 0x21ce28c85170966))) (q (q (w 0x2caa440c5e11b81 0x192421987531c96 0x200c4c1896910e2 0x25223a9c9a9178a) (w 0x3a5a438c5a11b3e 0xd6244bc59f0b42 0x367c2ed8759044e 0x840d9422790e2)) (q (w 0x211a1acc3990726 0x36c19145db8866 0x1b24032487181ce 0x29340cb85b280cb) (w 0xf2c1e385508b67 0xcca45dc4251163 0x38c04d48c19cee 0x1a40bd88548137)))))) (q (q (q (q (q (w 0x233e21c8b38919b 0x2ff2480c1130545 0x9c1cb492380ce 0x25ce21a8da2804f) (w 0x265e1b68d991c59 0x266e084837714ed 0x200c4d48e190d61 0x289c588499d8bc2)) (q (w 0x268e3a887550df2 0x5ba4d2c109134d 0x29542b849bd87f2 0x2c4438049e78ade) (w 0x70c48049ef944e 0x27c64f787609203 0x23f2504c69f1a89 0x23de28188f70eca))) (q (q (w 0x1c2445987651171 0x289e23288a9115a 0x28c645a86c70db2 0x265a519ca611169) (w 0x1f9c4cbc9831006 0x146451ac06300ce 0x227252ac36d14d6 0x1c843b34a59975e)) (q (w 0xc1c184872184a2 0x151c1968333032a 0x1a8435285af05a6 0x19143018c948ecf) (w 0x362c0f98259079a 0x395c0c4425990fe 0x35c5df81211d4a 0x16cc22d845d0692)))) (q (q (q (w 0x19e412c86670a6e 0x12b43b386570cf6 0x1dbc3f387f70a2e 0x1d4c42a87870e56) (w 0x29541ff8407081e 0x1c2445c85370afa 0x22b445788ab1142 0x18542328685116a)) (q (w 0x28cc52c88a9144e 0xcd20c4c89b1462 0x1b7c45a848906de 0x144459942598312) (w 0x62412c859b0002 0x62458588b48313 0x9662008bc68313 0x22d40c48b0b0105))) (q (q (w 0x15b41fb860e8313 0x195c2d584810476 0x1fe219ac6c10d86 0x14ba1b7c581069e) (w 0x103444b43cd82fe 0xab445745b392a6 0x11e23b3c8e10ea7 0x23e23fcc4370906)) (q (w 0x255244bc8c718ae 0x17ec5c847538ea6 0x23e64d58c56918f 0x36f24d5c3870901) (w 0x294c2244a27881a 0x1d6e36c875a9463 0x2382529c0eb0241 0x16bc62b47538ea6))))) (q (q (q (q (w 0x1d61e1807494c3 0x22221dfc3bf0b7d 0x1740e243c3898a 0x1a3a0e2c5710ade) (w 0x3bc265828913aa 0x32945c7468f85ce 0x1b2c61a4a8381de 0xeac1d784289513)) (q (w 0x2eaa1d7c927074e 0x4498885902c6 0x14b40bd8529075e 0x18dc6e843af89b2) (w 0x1a841d383ab0852 0x188a31bc67909b2 0x18dc1d748599ea6 0x1364296817b0a52))) (q (q (w 0x18de14f8570875f 0x390a546c043024d 0x5ec6cd4a9b9426 0x2ab602e82a29553) (w 0x2efa154c2ab0551 0xfdc3204aaf869e 0x154c1088d40957f 0x2bae00088a68423)) (q (w 0x1aa422585af1521 0x2292588c9df12ee 0x4c1c34aeb95d6 0x107c7684b3387e2) (w 0x233e26f88ce967f 0xe225a2c57f1c19 0xdec2b7438988ea 0x4441a04b518c0a)))) (q (q (q (w 0x19dc3784b6d8232 0x15ba5b7c6a90d4e 0x3dea5bdc53b0b0e 0x197c6684b8f8b1a) (w 0x10c010882e9723 0x484093844f0892 0xd0c1a284789747 0x236400088d6868b)) (q (w 0x1d8c40b85a89783 0x102e205888e8b53 0x1552447cbff0f0d 0xe46b04bc38b0e) (w 0x2f1e15688a4978b 0x7c25eec40f14d5 0x1b445de41f186da 0x369424c8226977b))) (q (q (w 0x25dc4c188031896 0x1d14396872b07c2 0x14dc2ad897f024a 0x248a113c36d0afa) (w 0x3b6424cc80b0f52 0x192c53085589247 0xb7c14682890326 0x260c4d98da494c3)) (q (w 0x484396872b141a 0x6442b94bfd81c6 0x1b8c66b4bff831a 0x301e2c88d169803) (w 0x3422133c5c504cd 0x446b54c37883e 0x3c52623c191031a 0xf042684c63877a)))))))) (q (q (q (q (q (q (w 0x2326464850a98df 0xe4a63dc41f0a55 0x358a628cc5106d6 0x36a2643c3f907f6) (w 0x321c0b84c8b870e 0x32562038a06990f 0xe1a652c4310891 0x62c2b34cb187e2)) (q (w 0x3d746f141918322 0x334660d8e6e8acf 0x1ebc671c2ad0a71 0x2c00a8ce299eb) (w 0x5444c87af0022 0x25d2008c0110016 0x361a4bac34b0b6e 0x65c50689771416))) (q (q (w 0x15c47b382cc9417 0x14b2671c587160a 0x3cec3104d058792 0x16c42bd85e10cda) (w 0x324462687ba9a13 0x18a40808533029e 0x14b2626c4e50fca 0x45c6974d1789ae)) (q (w 0x346e12783329a33 0x2ae268ec2a50a71 0x120c62647c38f86 0x28965128544989b) (w 0x11e268fc1170089 0x3afc5474d21890e 0x1a32692cded0d52 0x1b1c5684d29896a)))) (q (q (q (w 0x33d667a89129a57 0x281a4bac4c712e9 0x3a43804d2f98e2 0x8ec3084d3981ba) (w 0x117a11dc5730ade 0x120c22d4d3b890a 0xb940ca8edc9a87 0x83c5a74d45918a)) (q (w 0x3a625a7cdf50aae 0x29521b7c40d06de 0x3672233c64d08ce 0x6f42ce4d4d8bc2) (w 0x11ba2bbc5770ade 0x19f431a459d8c92 0x3614174868a8c6b 0x191c50a42e98ec6))) (q (q (w 0x3bc5174a158c92 0x28be4ef8a0d1972 0x2ee26a8c0db0df1 0x33ca5dcc537044a) (w 0x261c7724cf38da2 0xb9c5414d53941a 0x357e110830a9507 0x8f6244823d0fc9)) (q (w 0x265a3f2c4cd140d 0x146a4cbc06700c6 0x35ae2038d638982 0xfd605d83f50161) (w 0x354e5638d530fd1 0x16446b6c5c70aa1 0x140420087369adf 0x1c4e38988b88e6f))))) (q (q (q (q (w 0xe469d4d7192ca 0x11fa69dc437007a 0x1240924d7587ee 0x137c006404980c6) (w 0x8840f14d7789e2 0x35f6199832d1af3 0xb0e0ac82c302c1 0x28921dac3b50365)) (q (w 0x38d422582d30c9a 0x14a2512c9df12ee 0x2f0a6c3c4170dc6 0x137c22e4bc38a76) (w 0x192c3288b5c9b1f 0x1fcc74087e896bb 0x7e40fb828c9b2b 0xe8c1d584f89b37))) (q (q (w 0x303e2818c0e89f3 0x33726cecf731135 0x2d7c6014cdd86b6 0x285650a8e3a96bf) (w 0x14c2565cb2f1595 0xa8a597cd7502ce 0x15740d883671446 0x3b7c503455f8abe)) (q (w 0x26a44c888fb0c92 0x9243f487e713be 0x15fc639851b049a 0x17846278505120e) (w 0x10846a44907881a 0x103c54287389323 0x2a160828bfa9447 0x30e408a810f0689)))) (q (q (q (w 0x300e003810097f7 0xad26a4c7cd1811 0x3d43e64da3822e 0x1794525823d189a) (w 0x323a626c4870db6 0x316c6904da7849e 0xe5a62dc65719f6 0x15ec5df4da986e2)) (q (w 0x2ddc63c457b8b62 0x36ce06982ce96ef 0x1f0a6e5c13302dd 0x14ec5bd857100ba) (w 0x31423d405d8b0e 0x30e406786608f87 0x10dc3e1845d0946 0x171c76340cf8a76))) (q (q (w 0x25bc28d44a38dfe 0x2d1c68783868f87 0x2dee08b848092df 0x30e6033806315fd) (w 0x11e25a0cb410d89 0x264e1f983f11326 0x343e242843708f1 0x1a240d985b7077d)) (q (w 0x14dc40a87951b7e 0x265c38086f50c8e 0x29a41c9806300ce 0x1fac53287e9130e) (w 0x146c3f389831b32 0x1a264b58a06877f 0x178440189a91ce1 0x1a9c31586a4902b)))))) (q (q (q (q (q (w 0x11e41b3855c9b7f 0x37726ecc42b0c9a 0x17fc5d64ddb809a 0x347e0ba8d1e975b) (w 0x145628284010a29 0x11f2043c215010d 0x3141a1447d8702 0x377e6878ce51992)) (q (w 0x300a59bc4df166d 0x137c4bd4c03801e 0x379e04680b692f7 0x95c12f82eb1651) (w 0x97e33e8c3284af 0x30f2594c3611795 0x8fc5364c3d8d92 0x353e33b86c11a9e))) (q (q (w 0x121464e8ddf183d 0x5fc2954de9886e 0x38063648d4e9bdb 0x2caa67cc11519f1) (w 0x261c55a4e079872 0x187c4108e0992ee 0x1842706c5b10b02 0x162479b4e0f847e)) (q (w 0xf4c1b14e178a76 0xf043af4e19806e 0x1a2c34685091cde 0x21146e0849d0d62) (w 0x19b43b7870f1352 0x35460738d509b83 0x8c2430c50310c1 0x48a104c2c10412)))) (q (q (q (w 0x38c4374123945a 0xd9c73a8be08463 0x45c23d847f0cbe 0x11ac3268ed89c3b) (w 0x387e401898308e2 0xf6a611cc231571 0x200203dc35d00f6 0x200622586510c9a)) (q (w 0x1c0a220c441149d 0x8fc1514703853e 0x15ca527c1c116aa 0x10fc007853b1ad2) (w 0x129c1498f4e9ad3 0x10ec32b80090a76 0x35a42b84293887e 0xa4e29d8293053a))) (q (q (w 0xa8c1fb81111571 0xb2c00785730ae2 0x14ec13982930cc2 0x3dc14a8d609ad3) (w 0xa4c1678d690e06 0x3dc6b042938a76 0x68c2a98217052e 0x9cc29d81c103e6)) (q (w 0x383a07bc293002a 0xa5435d85530b92 0x293c151866103e6 0x5413980c50196) (w 0x15c42b983f70526 0xa5a07bc53b01ee 0x1c0e0d18553042e 0x1c0c0f9810d149d))))) (q (q (q (w 0x14ec00a829301ee 0x110c5c3401584e6 0x17241d5829703e6 0x69c2a98ab91ac2) (w 0xf3c2a840f7800e 0x29d42e28ea71b7e 0x16c1bf8a4f0c22 0x9cc0e185730ae2)) (q (w 0x1eb2149c53b1aba 0x5414987850002 0x24ec2818c3a8527 0xa9445c8931124e) (w 0x182455c8572854b 0xa5c53a81c116aa 0xa4c00381a71ac2 0x258c149c2730a76))) (w 0x152c2a50022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,6235476935654773530689),(6,119860593524869),(8,163),(9,119860593524871),(10,8560329707621518319763),(11,119860593524883),(12,1139532216055480348),(13,1139537711398051893),(18,6247229765882061438279230744051718),(19,12101532525199028715525),(21,7674638256168252850309),(31,59243416400319521383055493),(34,55314702657001751930126481),(36,18790801415),(40,1044962122310688903),(42,631418941572030871145016434838),(46,5192913424614001442187910292619424),(50,9408979020803512483997),(57,77380587633858429014261917),(58,9887945740058032709636),(61,71334740884036637108084869),(65,139103724535895),(67,918838238302544004),(68,87970997067791),(69,7674732831760427630725),(77,792374722761754633654877200413),(78,7600779218981177393286),(87,1121523314164293729),(95,1531274456545288211),(97,123616834497173789994262572),(102,138555176706172),(103,4685803661178187157829537433280644),(104,100067639189659),(105,117661972979867),(106,75868175800576053846638739),(111,136905305366640),(114,92369446412309),(120,87970930647182),(121,815243902068105350),(123,22016455610475957889148579250821834030610138677381),(127,959366237707739270),(141,62870636653085369849487502),(145,1261100264304328724),(149,122113314206249757130080309),(156,1126020867820241083),(164,117110270566547),(166,62870636581021727692275848),(169,66800826099900788803485832),(173,468418346409426952),(181,9187523507530461675646),(187,1265544484197122068),(193,77380403053827703918821461),(194,161631296610310),(195,19949416080169151068422148),(196,1139536064345866327),(199,9408884439714383716527),(200,127558718431395),(204,1315106069726666756),(210,8707908163811694452869),(212,810742502202318980),(213,15790975927630359339028),(214,102770058244436240212721684),(215,1026919682631049348),(217,11953940565911115702276),(218,1540300897656692758),(226,71939646596776408078729384),(227,1035923583082487942),(228,126456656355462),(230,76472675441733133644497041),(238,122113314269304002955452469),(241,4649056922773817245740),(244,633898146676441616215547707565),(246,311994441502579288907440308268),(248,4169428084752600719382),(249,102266259734690),(254,1315106070867517444),(255,122113314269304002955452476),(259,71335183677961894102442152),(260,105016045478050),(261,9335178533710866424028),(264,71335183677961894102368397),(274,13208337187768711503919),(275,2555893128923655251886275052093448),(276,1216014784571498502),(278,986392782737481878),(279,15503581351),(280,963856087936049173),(282,8560329707621518287023),(283,1121523314164293758),(284,115465033918169381509677135),(285,76775645027646455489872070),(286,77380587629365827926139028),(291,27917451281),(299,544751954487240800017577025676),(300,4259615213975983427414382317690649456322920492),(303,9445881515601102069966),(307,1139543212379906212),(312,812187197062890234389511913540),(314,12101573074642400837702),(318,837769598330101906),(320,38386863053418398359134228),(327,15384967400829044949012),(328,102266796662933),(329,42208120890274804981384997846256099490),(338,345768095565633836835454281381733790556270),(340,1581239),(347,6308945927),(351,155039394127890),(353,5111711971772587458231506138464396),(356,279808000370424893023302664236),(358,1144046262788087982),(359,124258908332187),(363,1711436585125814331),(372,4561019643068894426825963467554573223954071581),(373,869298643609600157),(375,980554901272097694702830632989),(376,38388006841633956014825492),(377,9408979014204631015586),(378,756683909819277361),(379,1148557009375109282),(384,1135012671898681500),(385,42540427859498684541034913448173207702),(390,591805464999363113123472277638),(392,1022608598670481767612419940439),(395,1148522920622260386),(398,14020088513048594620445),(401,1842008532686258180),(407,8560329707623531487365),(410,77380661375795979873607830),(411,562996686222671901),(415,138554573168781),(416,887298196832829572),(417,896305396087570564),(418,7969961802832651796612),(419,574474000446768720772995268740),(422,139102919499933),(426,7674566190327542120583),(427,1139547060267884750),(428,812186592599971418776158175302),(433,116561924366468),(434,125358017388676),(439,4612194980717128228934),(442,1116978473857425461),(444,140204511453359),(449,72846599139315178533879943),(450,594278926303732231058777817224),(451,126457663250566),(452,1035947224662728838),(453,508963937195294737),(461,3657466509564609364549745593785629328673931268),(464,15053020595190753755202),(466,923326993851793540),(468,9224362942036186472595),(470,1157564209166729342),(471,1153060607929049304),(472,65894242622850078675615876),(474,11953940565911451246596),(479,170158465513742812990282433599215405383745),(481,4612194980717128024093),(482,15827815377532200001548),(486,9445746396615687774353),(491,9445872513900143747292),(499,633902378470253114877692625053),(500,1148557009844887648),(502,1860056472676393039),(503,128452427041132916653998094),(506,7637744768020833730696),(514,34156213156237184156172336),(517,111225344864159682825822285),(521,1153061709319880894),(522,2271892347914856037619194541916176),(544,1017933924859789459),(545,981902380739747986),(552,2040001),(563,257522661590274382982602571799),(564,4549872033103966266778950729452905511210565698),(566,1139531116745236676),(569,1720444882952634419),(574,8523368657784918950023),(588,1616849447609221125),(589,1148554809681158351),(590,1720444885033402462),(591,124826092304153396034289690),(593,72846304058987637320040653),(595,619038331847659695132846284983),(616,2150173130585465956269840052797468),(617,633902378470208070085325897885),(636,1135030266232430748),(646,311992929976338370547801489474),(647,311992929939422362203222278210),(650,1585336894333091919),(658,633900262407274882162256085149),(668,92368775725188),(670,15436906723),(673,9445746396615620690065),(677,125358352932996),(678,1139543212782297220),(687,59487334344221021694586083048166318178),(691,34156213156237182209867824),(693,292766964349321236),(699,614090803816416130059610931383),(701,13134644792563942072388),(718,1540298698364862486),(721,1315106069726666765),(723,1135039063399170220),(724,307042076882518952194490089516),(725,1130507972356915350),(726,1144052860663316666),(729,1657456611449176161),(735,13429734148748914294828),(736,3468379732013882720276),(737,72846488535441619373424808),(748,1080994217999302828),(749,20605184100367327650158143197099343900),(750,76473450461726243993059496),(754,1139534415213011077),(756,1153045214430625949),(757,8264961068879242076213),(761,563017029335293981),(762,846822926517796884433173405778),(763,314470321470415540720478142508),(773,1139547611097522392),(774,1144046262788341934),(775,1080995317645164718),(776,1144046262788145326),(777,1144045712428351662),(779,1139543211977179281),(780,67133762608537995128238390456628027445),(781,8560320698775009263749),(788,633901773527669425848832401617),(794,1148542164492001458),(795,8781695141208057634967),(796,9335137992517052768401),(801,864791194482745397),(809,140204713058487),(833,38387564200843729392771080),(836,3813571725788089097428966604677465285943738412),(839,37783433354946639397535773),(842,419246653542222150748269365000684769017862),(843,77075920906969478210011286),(845,6752283039184784113806),(849,51682885140499),(855,1387141674538803220),(857,8117526762517664342163),(870,5132036482521614609740739795910812),(880,15089945617330784911409),(890,1751936540138848260),(891,972895731307806868),(892,1769950938648330244),(893,8117553784115428565140),(894,15385147558008749203476),(895,1031444175731146949),(896,1823994134176776196),(897,70126147164347284642439316),(898,11807303351597028188180),(899,12618144956902162350131),(900,1144031964371361887),(901,1783483730447679532),(902,270245118055989268),(903,3547445),(904,1126024165952250003),(905,17047691390),(907,3318029),(909,68916889267328125742186644),(910,3481873),(911,3547409),(912,33853833920188962826453008),(913,1769972931565568044),(914,3252503),(915,3173137230899041058820),(916,10293760624173689438274),(919,13023964316573926596628),(921,3514649),(922,3547417),(923,436896997912920086),(924,18790645777),(925,270245117116448776),(926,3318043),(927,12214992905),(928,3416349),(929,71335183677961896854233301),(930,468418346409443336),(931,3547421),(932,14352044320389790793794),(933,3252517),(935,633901773564526861556913553436),(937,107),(939,3350823),(940,14499618272979467206722),(941,76473745654668521815842913),(942,1139529467276009619),(943,14942340130748496445506),(944,1819512527466643500),(945,1842030525603495980),(946,572019281996005463),(947,2039915),(949,9445872500154570547360),(950,3187007),(952,17114710203),(953,16913473660),(956,13208440776058035019863),(957,3252549),(960,311995045965322454789477769260),(961,3350847),(968,3547457),(969,3285317),(971,3318085),(972,3318087),(973,3318109),(975,8302030241949530955840),(978,3023177),(979,3481929),(980,3514697),(983,100065357119620),(984,72845455256526777146785932),(985,131956831748201),(986,2039872),(987,51177427936563469212387987540404125700),(988,136354073264332),(989,77380587498748243787415740),(990,193520556679197),(991,107607384921959781234384973),(993,436899746758705172),(994,12101573076292473503812),(996,4612100396326377136148),(998,810733704968315012),(1000,3449175),(1002,3514711),(1004,153948272066582),(1007,77380587629366377950445736),(1010,20771337599841348607198328976205774877),(1015,8449599696438547423365),(1016,76473819383094722090934476),(1018,9445818456959310561487),(1020,123709488275654),(1021,3449189),(1022,3481957),(1024,841830662511993713534555160596),(1025,3383655),(1027,3449191),(1028,3481959),(1032,277331515939669825596911108140),(1034,124826276857169123924820030),(1036,1153061709319208988),(1037,1153060608063275196),(1038,8855301950424768430248),(1042,3481969),(1043,4612194980717128286244),(1046,47193029724323313617874886896212115460),(1047,32039670540121858879045636),(1048,1531279404817883165),(1049,1139534415213011092),(1050,12101573076292473487368),(1051,436895898468384797),(1053,16711581748),(1054,1265562078530797588),(1059,2515281262251981731506388558430236),(1060,414377899525832712),(1068,11843318662559812943920),(1072,15238595941778422685775),(1074,15384967400829514850324),(1077,140754603188414),(1078,8412634140247971733645),(1080,1842008535035191302),(1081,1010265461698437987236542169117),(1086,2150175605558518084890695901233196),(1088,14093884491596093415511),(1089,1148554810352263394),(1091,1720444883154198590),(1092,4612194980717128286268),(1093,123314603042287727034376258),(1095,1445725307562344510),(1097,1130522268155822230),(1098,13208364209916567142451),(1099,114855037223830736656498795),(1105,1069618581506773910340428619824),(1112,1044961022799651021),(1117,72544109497576526230200526),(1118,14020088513050473963612),(1119,139102919516317),(1120,96725429056286703745384493),(1122,14020088513050473570349),(1123,8892375605650516467910),(1124,262472306053458114634320543810),(1125,2695449),(1126,123706333732873),(1127,140202431127709),(1130,3023129),(1137,572019281996030039),(1142,307042076661112988414421516332),(1146,4686035991410395021341),(1147,72544035543912610829885504),(1148,14130768977492395434037),(1149,1720444884026376251),(1152,1040435979809603719),(1155,21103786607845173868544266300253806654),(1156,1585336894333083677),(1158,8486475169637500305542),(1161,136349240836228),(1169,727940178971597778626527027205),(1184,391842307055452179),(1195,140204712927422),(1196,208924121587772),(1204,1540287703718486098),(1205,12618036870511105556559),(1206,626473226892776360596723966005),(1207,1035948325315731662),(1208,1720444885033271358),(1209,188022797295635),(1210,14021056788619625930829),(1211,3416421),(1212,279807698323500494243930701892),(1213,8080633258976881049740),(1214,423386198426435604),(1215,423386198426435592),(1216,1387155418501308469),(1217,3383639),(1218,4169428084752600719427),(1219,3416445),(1220,563012082338471996),(1221,37783433354953239219109968),(1222,4612235513113774637133),(1223,1071984270166614182),(1224,77380587593332631518183569),(1225,9445881502405955821775),(1226,1585336894333083733),(1227,124825428261902437403082761),(1228,8302025743848468381841),(1229,15237506058024617959431),(1230,124826276857169123924959294),(1231,7084252354570109820981),(1232,1130524467246309524),(1233,10884840047670129213446),(1234,419245490366279128607522231402073390506004),(1235,51177428023221085793878941840464576518),(1236,3383679),(1237,8486470663288824971398),(1238,3121521),(1239,314474553079800153585719410768),(1240,1387141674136125469),(1241,1387154319325175837),(1242,981885336094474395),(1243,1148557009912430812),(1244,13208364209916567396422),(1245,2892061),(1246,932354537024651418),(1247,3800443658184345960468),(1248,27807507699143586152136724),(1249,563012082002829357),(1250,1441220604597764125),(1251,1387199400644091954),(1252,1860038328989663254),(1253,3137889),(1254,210562987049040),(1255,1544781406935744532),(1256,9445881516150924607650),(1257,1148557009912398040),(1258,3121461),(1259,140204511707319),(1260,176478126587984),(1261,9335137996365679403184),(1262,8265136760400524206236),(1263,3416405),(1264,122113314269300151913250860),(1265,1148557009912176828),(1266,3514721),(1267,8781695141208057888974),(1268,2629941),(1269,3449173),(1270,25692699239112873404039188),(1271,14943123743886230568966),(1272,5679337152260212272467214726217734),(1273,2892085),(1274,1720444885033402430),(1275,228702781145136),(1276,1148557009912430780),(1277,3137857),(1278,314474553079777631736741462064),(1279,945882303675396962261567692846),(1280,9445872508951536042172),(1281,3514653),(1282,13171484234767120597040),(1283,262470492037476332793191841836),(1284,636377653311096785366848798888),(1285,126034501659974902866935813),(1286,3416373),(1287,9445872508949925167261),(1288,111225861386506744799698991),(1289,2793781),(1290,37782916828106975731163218),(1291,1148550411231920273),(1292,70126147164368727669645445),(1293,9445818464106941358256),(1294,4685968442362645954608),(1295,3579082728199984545812),(1296,3514709),(1297,53332488126481),(1298,69291202203611429338598374844767051796),(1299,4686022496006085288030),(1300,1139531666702352538),(1301,9445872500154570506445),(1302,11275468809),(1303,15384967400829850394653),(1304,102770058275970783923052564),(1305,1376320),(1306,106691540967682999782490121),(1307,85838345315539249942134796),(1308,1062977070778040389),(1309,8523404687681584226503),(1310,3121509),(1311,1391681012522254396),(1312,37783433282875301464145940),(1313,1445688469291941908),(1314,1013428127954239645),(1315,226503757905980),(1316,4686035995257544884284),(1317,118761685950614),(1318,153935184723973),(1319,70126220964835477874401430),(1320,37783433305389451108974621),(1321,153937332576278),(1322,257522661627212913174079209538),(1323,118761685925911),(1324,140754603188392),(1325,2271904730338006202848682145497134),(1326,140204713124023),(1327,13208364209916567248966),(1328,7708078290577981584557795260669972),(1329,1724930340168548422),(1330,3449161),(1331,3837359668177857445896),(1332,3837359667078345834504),(1333,3837359668177857462280),(1334,140754603188462),(1335,1139532216055480488),(1336,1909596069181636702),(1337,76171182117838041390874820),(1338,1139514621721690274),(1339,124825649627337670324174870),(1340,1531292598621872157),(1341,4612235510914550038588),(1342,4612235510914415722556),(1343,623994323909329235074650570885),(1344,11990861078954968186946),(1345,4612068869479248314397),(1346,680100723706855432),(1347,12101573076290661130248),(1348,9408979020254428274894),(1349,9335097462319832735908),(1350,153933171556359),(1351,1139514621251829917),(1352,13134568226422340083780),(1353,1126024165750956215),(1354,1017933926738911415),(1355,1017933926738911410),(1356,92370050818182),(1357,1391667815899611156),(1358,819740900598718549),(1359,3579091739247999860806),(1360,8892267488468502978696),(1361,1139534965237235890),(1362,16711680064),(1363,436899746758688776),(1364,77380403053827703919247505),(1365,1711437685778513980),(1366,7342659925882862485639),(1367,13134568226422474448981),(1368,4612172460519632535612),(1369,3579091739246523301948),(1370,940942028867007175288410374204),(1371,8892344070006422151300),(1372,117661570228358),(1373,16711688374),(1374,16711598144),(1375,77380144848943670346965168),(1376,1080989267109322861),(1377,4612235510912603635741),(1378,2398355985748044693524),(1379,193521630584924),(1380,209464549187676),(1381,38388006967746293205090369),(1382,14093884496544566927454),(1383,34156213174254881670037540),(1384,1153058409375523029),(1385,98966516178965),(1386,4612068857384486019092),(1387,1148555905367113890),(1388,7748194942241286616875219410231340),(1389,314470019275912684102266372134),(1390,4612235516959917588540),(1391,4612235516959917514800),(1392,16711688360),(1393,1044962122512515238),(1394,855770251199168657),(1395,14020088513050473668653),(1396,851279296895164548),(1397,139102583947432),(1398,1531279404817883156),(1399,115464222261428487545389103),(1400,837764099563708551),(1401,3023201),(1402,563000536660975669),(1403,3121493),(1404,7084360464604760604757),(1405,136352328237109),(1406,114860497212360430753120276),(1407,1787965337157812228),(1408,911158024905821670478988050469),(1409,27917451272),(1410,1121523316177813670),(1411,5132024103121443089840328007811204),(1412,55314776489015142755049622),(1413,16711590056),(1414,16711483444),(1415,14020088513049064480837),(1416,69291202203611432437664898824087830548),(1417,1873554624960036872),(1418,18791718932),(1419,125356540076101),(1420,18790916101),(1421,4868293345967529398097962876371080),(1422,9335097462319832473764),(1423,3449113),(1424,1585320401323008069),(1425,136901479956544),(1426,1589827848435712068),(1427,1607853794636169276),(1428,8449599695888791535749),(1429,14610298737421724516418),(1430,3837359667078345834564),(1431,633897541733844403741810876607),(1432,4169419077553211744326),(1433,1035947775090065607),(1434,1387155418031472676),(1435,1126020317661773981),(1436,1148538865957093533),(1437,292768064666238984),(1438,4169401060405453291540),(1439,8302016732800855900305),(1440,77078245453459831821435034),(1441,32644834507279763107266628),(1442,12101573075742046683204),(1443,120411020517574),(1444,1117010917370028164),(1445,9445818456959042052256),(1446,7464560636522284730386103480942672),(1447,567044850418962585529831628948),(1448,9408884439714182652111),(1449,15237479035876493942822),(1450,8781695141208258961583),(1451,123709488275606),(1452,77380587539282836839481501),(1453,108203546882508916916019270),(1454,4612172453919945285661),(1455,63307018867883559189455605177870942228),(1456,596757225156310956348273868950),(1457,4686035992510107975709),(1458,77379554463061318959366301),(1459,9445746396066468855965),(1460,14020088513050473963580),(1461,1071983720075149383),(1462,7932987261437885997188),(1463,626472622134718654160500687036),(1464,9445872513900143747260),(1465,314474553079800153584981114928),(1466,8560320698771720708229),(1467,633902378322665666335762530401),(1468,1477242807164370961),(1469,118211594469559),(1470,1067447680156934276),(1471,13208364209916567281702),(1472,855780147206471825),(1473,14020097521898996146236),(1474,13208364209916567396390),(1476,72846082459336082153635976),(1477,208915598762076),(1478,8855301943827497287845),(1479,76473819441644812828483746),(1480,972894631259168916),(1481,136351656190005),(1482,9445881516148173144226),(1483,1130533264211607716),(1484,136355549839465),(1485,1153061704017739938),(1486,1711436584052031547),(1487,136353871487108),(1488,202864257892400),(1489,841883855432555732500256227348),(1490,544758604907153010367893471240),(1491,307042983687519092713074475052),(1492,307042983687519092713074475057),(1493,120411020517526),(1494,140204713058511),(1495,140754603188407),(1496,140204713058494),(1497,14020966716625669070893),(1498,1711436584052072507),(1499,13208337187768711176199),(1500,108210667240147478123126831),(1501,108211847831768195333365839),(1502,1148555360644898999),(1503,13134568226422474448964),(1504,139102583947446),(1505,1121523316177797284),(1506,8560320698774942032005),(1507,136903426236500),(1508,277318517883936931955645480969),(1509,990910129817288852),(1510,175934544551998),(1511,631419546256495266526410383522),(1512,14094897809210108289103),(1513,1441221708136063035),(1514,12101532540046328512520),(1515,108312969494662),(1516,1477237858892283921),(1517,990910129816895557),(1518,3837359668177185939464),(1519,14094897809208564785231),(1520,968378385771675814),(1521,623989487689483388551901184148),(1522,1121522765482598606),(1523,9445881522748665594029),(1524,8892262985418631422092),(1525,1085494518219399313),(1526,2271899778577775274351287710793772),(1527,8892375605650314944687),(1528,9150557956291043975300),(1529,118211795796118),(1530,292768064666255380),(1531,1139547059999326365),(1532,76473265944715673285705885),(1533,1040450275608117380),(1534,3800421128089433776150),(1535,127558852591779),(1536,1121528813870391512),(1537,98966516703367),(1538,124826276857169123925016614),(1539,616566985794377865346520776836),(1540,8412688192243149996164),(1541,7674552679528794259592),(1542,1085494517078286505),(1543,4686035998008136097852),(1544,981897982156251301),(1545,1026940575633998021),(1546,1148554810352263265),(1547,9445881514501724758214),(1548,1153061708514033826),(1549,122408425186410819356295234),(1550,119688342092277903713206338),(1551,1121517267924459668),(1552,9408961006405808742613),(1553,9408965495159814340742),(1554,1080987069898653895),(1555,1585335794821480477),(1556,118211594076231),(1557,436900846270316552),(1558,8560329699925943435414),(1559,1135007168165814357),(1560,70126220951332925597876358),(1561,9445881521099331387598),(1562,9445881522748598829262),(1563,1013428677172764817),(1564,218257487446025),(1566,1148557009375371469),(1567,7674638264415596716172),(1568,140204713058479),(1569,6493974569610130817159),(1570,1148554810352271576),(1571,127558852722851),(1572,1531292598487629853),(1573,13134644787616005505101),(1574,626472924366137529570195841204),(1575,4685968444013859700798),(1576,108210962388052657274740804),(1577,1441187618913361937),(1578,9408961004756541432034),(1579,14020088513050138124341),(1580,131407076188294),(1581,75869282735855107216965847),(1582,193520556818449),(1583,7708197100478707247403394881036341),(1584,63140865368410444705342629295335899156),(1585,1477237858623922246),(1586,9445881521098861371526),(1587,12544168821173281521669),(1588,2535581006341135292622127065735221),(1589,4612122919274464043068),(1590,131404995559591),(1591,2211045119104011747347490360803356),(1592,1612350795918622799),(1593,34156213156237184021954608),(1594,756687760325156996),(1595,8892375604550803300525),(1596,9187550532977523703905),(1597,8302025743848334164113),(1598,1121526065091354820),(1599,100616589467780),(1600,9187519006128649724039),(1601,1540287703718486038),(1602,14093884491595489370191),(1603,9408807865323961450646),(1604,9150648037628500541540),(1605,8486488680436113522822),(1606,140204511797441),(1607,4685981958110806671377),(1608,9445872506202488479932),(1609,76775645027646455489609894),(1610,2150175605558518093897895155974188),(1611,1477242807164387345),(1612,9445872513899338244253),(1613,1126026915805282482),(1614,990910679573217413),(1615,414377899525849108),(1616,436895897662758934),(1617,1531277205324726301),(1618,1531274456545263635),(1619,140754603090095),(1620,66498779238544706290983045),(1621,12138466567739165966416),(1622,1013430876934635665),(1623,77078356138405333248000157),(1624,126457864577158),(1625,932349588215693462),(1626,1153061709118578919),(1627,1153061708514320574),(1628,11363577191111095369757),(1629,1067452079008948356),(1630,9408879933364501004454),(1631,9335178530960543547549),(1632,1950091627557437460),(1633,2031680),(1634,2031809),(1635,9445746394416597434513),(1636,136903627808918),(1637,391858252255772692),(1638,932349587208978577),(1639,140204713124030),(1640,2576128492272046993798201755557932),(1641,1040450275608510671),(1642,572019281995890755),(1643,1153058409979633880),(1644,1153058409308528856),(1645,238048629997616),(1646,8449622214436684669076),(1647,1153045214162190481),(1648,118761685926023),(1649,5050914272352038627562636304564390),(1650,136903627808903),(1651,127008023134343),(1652,1121528813937500375),(1653,9335137996365948010660),(1654,70126147164364328817426564),(1655,972895731106242695),(1656,71637304344289428509073540),(1657,9408960997608910422173),(1658,9798992004),(1659,18790662161),(1660,118211594543239),(1661,138003206561927),(1662,8302007727800892760212),(1663,990910679572709523),(1664,9445872495206566863053),(1665,1040457421158686884),(1666,9445746394416732020896),(1667,9408979020804116619421),(1668,38388006967746293205008432),(1669,13577312605488242237457),(1670,1135039063399170237),(1671,136903627808966),(1672,2695489),(1673,72845344589573134576918664),(1674,8301958157414907936913),(1675,9445746396066469290144),(1676,1148536114761842854),(1677,1441214007528095761),(1678,824258247410106500),(1679,7932924204995788906641),(1680,1121520016703504582),(1681,762659319474267695125717221380),(1682,5192923327529852774867304614961302),(1683,1148557009039925468),(1684,14020088513048997437500),(1685,9408979025202364735701),(1686,98967322140813),(1687,487303126926414804873430394193598350737452),(1688,1148533915738488982),(1689,1441220604597878837),(1690,15053034108739421585474),(1691,1144046262788145329),(1692,1824004582758588422),(1693,1121514519010779269),(1694,9408924972660920205478),(1695,1153058409375604949),(1696,71335183677961894102401192),(1697,8302025743299115630788),(1698,114859316620751259287593005),(1699,123314344747336099095494722),(1700,564565947767651425617968291972),(1701,1040457421293019305),(1702,108203546837467972772839511),(1703,1153061709319733410),(1704,1769950940997263366),(1705,37783101264017565485015076),(1706,4612235510914549817373),(1707,4169432588352093732872),(1708,13134550210374361849892),(1709,8449563661043385147557),(1710,9335097462319832539309),(1711,1432213954964701233),(1712,8560320698774942154901),(1713,1585335794821365837),(1714,14093884498193632993367),(1715,193520556802065),(1717,193522435891277),(1718,8892375604550803497156),(1719,9187564042126802657476),(1720,2080894),(1721,1130524467044843668),(1722,1076479072627450006),(1723,995412629462950021),(1724,4649056922773817270316),(1725,9224227824150620070045),(1726,96718714626094207439683628),(1727,4612122914324513988628),(1728,116561924366501),(1729,9445872508950931800237),(1730,309519165997544756919495245870),(1731,9187564039927376838863),(1732,140204713033953),(1733,77380587593332631719485585),(1734,1535760461839237140),(1735,8080646798916378140820),(1736,1153060606586691772),(1737,121510263562405),(1738,13023838211936405069853),(1739,188022327394323),(1740,188023401275411),(1741,1387137825576951828),(1742,1474612),(1743,1612349146651205719),(1744,1148557008368713906),(1745,968379485081895063),(1746,1540287703248683030),(1747,4685981958110806810641),(1748,12101532543344124690439),(1749,9408884439712303276198),(1750,9482775003198496850098),(1751,140204511649967),(1752,140204713124078),(1753,1017931177758515355),(1754,9445818456958303469725),(1755,13577312602188096593959),(1756,1139534415213011140),(1757,500916249433740747871160036878566971506754),(1758,38387896287281850679541840),(1760,51344007512730298545539453113579569196),(1761,1013394588621217934),(1762,2576128491667288936085707345477676),(1763,1013429776952729733),(1764,140204712927415),(1765,986392782737481870),(1766,1022438075987951764),(1767,193520556818509),(1768,1139547611097530584),(1769,14020097521897586565173),(1770,12876304794493026664514),(1771,1071983720276615337),(1772,108206830817283553666850899),(1773,3911029531088892821543),(1774,3910970977696532979718),(1775,9187446939736102576260),(1776,5172638445975168381473989347278993),(1777,13577312605488242499632),(1778,77380587593326032367927453),(1779,7674638256168252833927),(1780,1121517267924459682),(1781,13208364209916566986790),(1782,8302025743848535466129),(1783,954848888547090453),(1784,116558701961237),(1785,562997787881807901),(1786,8744747577974843482260),(1787,65289927286972264288927876),(1788,864795044384989340),(1789,8560329705974398263431),(1790,119687567288493311217205314),(1791,9408965508352879984802),(1792,1148557009375428770),(1793,117661570228361),(1794,14093884498193834369086),(1795,32039854985043497655091209),(1796,126035128867289459990233148),(1797,13208364209916567281715),(1798,37783101322569309785456700),(1799,1144046262788145343),(1800,116561924366485),(1801,9445746392767397101725),(1802,9187491977934352736390),(1803,1139537714687090857),(1804,14228693133),(1805,115457101795693092269465647),(1806,886430358055547203040211435623),(1807,124832438029156795909070918),(1808,15089914069593136472110),(1809,15237582618667923464254),(1810,563003285440045109),(1812,1387207095547764772),(1813,126457663250599),(1815,21104030009139818081447655068085469228),(1816,77078245453459831821435030),(1817,8781695141208057848015),(1818,1878047778421571637),(1820,292766964349304840),(1821,37783433354955438108090450),(1822,314473646385412919117069566022),(1823,71335183677954199131553924),(1824,126457663250575),(1825,1531279404348096532),(1826,1531279404348096565),(1827,2150158270771006118239077111218180),(1828,1387177408666705956),(1829,14093884496543895789647),(1830,1878056575655444533),(1832,1720444884026400827),(1834,1010265462141191375150966882370),(1835,1842020080779714564),(1836,1711436585125765173),(1837,117661570228375),(1838,14093884498193834369118),(1839,11806425149670295044141),(1840,13577312605488242360365),(1841,14647106646730057334788),(1842,1585320400853270605),(1843,193528878473313),(1845,1477237858758156356),(1846,123709488275639),(1847,14905541226988472623148),(1852,479138676634410564464328488649847200038956),(1853,13208422760010325221414),(1854,2150158270771006118239079124811820),(1855,111225344837124888237309997),(1858,193528878342224),(1860,1012738319093439253098075930628),(1862,1531279404482338836),(1863,1148550411634614455),(1864,14020088513049668362285),(1865,5192893616968946859784893688610984),(1866,140200551743650),(1870,111225344855152482161532945),(1872,8449424029661579591814),(1874,11363649248705133256724),(1876,1153061709319766112),(1877,1022421581300023446),(1878,8560329705973257527431),(1879,227056332455986),(1881,7305658333200229924999),(1882,9335174030110769184956),(1883,837764099563724943),(1884,633901772789696058665725083805),(1885,13429788191944442880044),(1886,119688268305299409180672066),(1887,1040432131183337622),(1890,1148557008704381103),(1891,1085497268072390852),(1894,1085493419445690537),(1896,119860593524904),(1897,111225344864159681416372293),(1899,100067638419477),(1900,108209708009455645025157143),(1901,14020088505352482988085),(1904,14905446628856040955950),(1905,756690507694350397),(1907,9335137996365947764900),(1910,13134550211474074664996),(1912,6494042131851214160008),(1917,105015642783906),(1922,140754602672307),(1924,119860593524918),(1925,51177306289150289358004946477890289670),(1928,619027450555899340452879679642),(1931,14093884496544566591535),(1934,11363685274753373192237),(1935,9445818456959310487712),(1937,111225861386506744799559727),(1938,1013415480079679516),(1940,136351724003460),(1941,75264155684703894810968198),(1947,9335097462319832473769),(1948,12282306612),(1950,16644177929),(1951,8892375605650314879142),(1953,1117016417277452433),(1964,1013431426018943123),(1968,1441214007528112175),(1971,1148554809748234456),(1972,623994323909329235074583462020),(1978,1148557008704381135),(1980,596757225156504618829234905250),(1982,2535563671855448907461402672087084),(1987,508942496047464465),(1988,9150233641033048490004),(1992,77380144799410672119685280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601279 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5c2d382ed03e5 0x154c6b0835f0e06 0xd0c0d380f70aaa 0x15bc5aa818d0386) (w 0x54139853b0ae2 0x34c53a8f1081ef 0x368433b8607062e 0x9cc29d8d5d0526)) (q (w 0x356c2a940d381ee 0x110c1d385a714e6 0x9cc29d8ad70cc2 0x3dc2fc80d3002a) (w 0x68c6b08702831b 0x14a2149c2730a76 0xd8c2a8862b0c5a 0x198422184a1074e))) (q (q (w 0xa8c24682a50596 0x15cc02d82cd054e 0x54139853b0386 0x14e21e7c0f70bbe) (w 0x7cc00a83cf068e 0x14a21a3c293031a 0x18b4330800d0942 0x169c16285fb0c56)) (q (w 0xd7c14b82a5091a 0x15542a98d61054e 0x7cc0c68347034e 0x3dc2ef82730a76) (w 0x15ca069c29301a6 0x7043048a4f1cb6 0x3dc139853b01a6 0x34c153889881a7)))) (q (q (q (w 0x1bfc6b6801281a7 0xa8c16586610872 0x9cc2b68ab900b6 0x14ec5f78c7703e6) (w 0x3de2fd80d3188e 0x6362aa861b0681 0x6340d38d4b0a71 0x5407b85730386)) (q (w 0x3de0698c470a76 0x70c1a181a70319 0x5429d85710ade 0x33d2152c0d3188e) (w 0x15520c6c18d034e 0x19840d1870308aa 0xa8c16686bb062e 0x70c2b9805b149e))) (q (q (w 0x54139853b031a 0x3dc15280d3188e 0x540c640d3854a 0x2c68e40f78a76) (w 0x3ab207bc01501ee 0x17ec2d3418d8702 0xa5c2a9800d05da 0xd0401d8bd706be)) (q (w 0x3a842aa41a38a76 0xa4c0f98a970346 0x352c2b78bff0382 0x3dc00a82730ae6) (w 0x68e29d80d3031a 0x70479f86990b4d 0x2a5c21e81f30cc2 0x35841af8297001a))))) (q (q (q (q (w 0xd0c0d385550aa6 0x3dc00a82730526 0x68c1bd853b031a 0x644676401581a6) (w 0x3dc00a800b0316 0x2e29d80d3031a 0x22d200ac43d1545 0x2c069c5890b0e)) (q (w 0x3de0998dc28017 0x6462d683ab0c21 0x9240d1c24d03c5 0x181431a8012834f) (w 0xa4e08b88a684e7 0xa5e04a84190169 0xa8a152c31f1e09 0x22d2176c6610d76))) (q (q (w 0x70c1a1cb051a96 0x3bc56a434799ea 0x1bfc2a84337866e 0x7cc24685d5079f) (w 0x9dc15585650c0e 0x1b5c2d582a30d7e 0x7ca22ac53b061e 0x340c0c7819d0d2e)) (q (w 0x1bfc15c856d8b12 0x16c22a800b091a 0x11560e180130702 0xbb231ac42d1505) (w 0x161c62a8443054a 0x14ec22a84890da2 0x16c1c080110386 0x31f2152ccf5068e)))) (q (q (q (w 0x1bfc22acbc31976 0xa94247848b055a 0x33d41a383810016 0x249c0008930854b) (w 0x2c22a82b8868f 0x226c07589ec88ab 0x24b234bc8a5085a 0x230c49988f11c4a)) (q (w 0x9ac0c986971232 0x3d9c3638dad0aa6 0xae466c858718aa 0xd2400584430a76) (w 0x20c453469787a2 0x4c34b84548d33 0x115667a8381054a 0x22d234bc0eb1149))) (q (q (w 0x300a22ac4550556 0x197c5c8845b09e2 0xae42ea8c7c8d77 0x1aec151830f062e) (w 0x4400584550dfe 0x16c15280130386 0x1bfc2b642b999ea 0x154c0ce8bce861f)) (q (w 0x15b417683d104ee 0x110c6eb85890a76 0xe0402d82b9061e 0x33d400981c30022) (w 0x70c1bf8cbc8573 0xf3c6788bc2861f 0x11562c3853b0dfe 0xf661ec83d318f9)))))) (q (q (q (q (q (w 0x15b626b84e31da1 0x1a4411083b9140d 0x2ecc5da8333065a 0x1aee07181268773) (w 0x17147638d9304cd 0x195433f8bce84cf 0xf3621183cc8cff 0x145c28c84b110f9)) (q (w 0x1b2c6a746bf9b9e 0x2daa381c4ed0daf 0x2eac6e345358a6a 0x25c4115849c8f0b) (w 0x1eb66c6844a8457 0x21f626b84e30f71 0xcba44dc13102dd 0x81403a432f8b12))) (q (q (w 0x81602d838880eb 0x33321c4c6cf19ad 0x13b431c458982f6 0x230e3648be68c73) (w 0x8f22c2c585118d 0x10e459b423d8db6 0x27b627a8eb8918f 0x35322d4c59f0b51)) (q (w 0xb9c19b4aa38afe 0x1160ba8044866f 0x338a4cec57f1339 0xda439b4ad58a76) (w 0x5f60be82568e6f 0x3c2a12bc0db1281 0xcf423349418672 0x119e2c08468867b)))) (q (q (q (w 0xee2234c0eb1449 0x83c0b043b99716 0xb0a512cd2d0586 0x225a59bc33f1bea) (w 0x19f465a48978b3e 0x2d745414b558daa 0x2dae18b8b949507 0xe82170c2e118a5)) (q (w 0x41c72b81871d5e 0x16940f08c570212 0x61e72b83a10b3e 0x4bc0f0c00d19e9) (w 0x12543464b878266 0x101c7324b8b8cde 0x7de0fb85469723 0x79c0f5860f1bfd))) (q (q (w 0x3c08889aa972b 0x22f633688bc9357 0x33ca4d8c2e71361 0x32425f3c4e70912) (w 0x3d467f4bff8dbe 0x314e2c88ce89877 0x237263bcd050a61 0x23a447588d11596)) (q (w 0x32d661c870a9923 0x5c41fe823f0c19 0x370a1bec11506fa 0xe1c69043fd825e) (w 0x33ec486460d99f6 0x32fa65dc6570746 0x7ac1344cbd951e 0xed41cb4cbf83ce))))) (q (q (q (q (w 0x264c29843b58732 0x183632b860c99c7 0x2cac4178c391b51 0x10be217843118a2) (w 0x273e21689cf1b49 0x12aa676cab90475 0x258a678c13309b6 0x4cc5a04cff8ee6)) (q (w 0x17e45bb4b418cfa 0x19f43604b778d9e 0x38640ce82c29a07 0x14ec59b8c7d0aa6) (w 0x20ee158883a9a0b 0x105625a84c70829 0x13f41d0888b1ac5 0x8aa445ce550a02))) (q (q (w 0x19ac4eb4d1d8a06 0x353612789c49a97 0x2b9c1748e6f1e2d 0x1e1c3c489a9130e) (w 0x19b43af83a103fe 0xba625c84cd05c6 0x16c42048a051895 0x16ec2638e3a940b)) (q (w 0x2f561b48bd48b77 0x14a2625c35d08c5 0x5e45b246318c62 0x22f657b88bc96cb) (w 0x218257bc66318c9 0x31963c3878f13ca 0x29aa1e1c2e30785 0x2cb26adc40106d2)))) (q (q (q (w 0x2a7a596c40106d6 0x1d126aec4fd0866 0xc8c61c82b70a26 0x1f43d84d639cae) (w 0x35a62d586c48f63 0x2a4a6b6c4c50a35 0x86a6c6c1f315ae 0x100428c4d939c32)) (q (w 0x87c11185629b53 0x2ed45d98d7c843f 0x177c0d88d688447 0x296a0d8c55d0ac2) (w 0x8645be4a5b8962 0x2df62ee8a008433 0x14ec3408ecd1ef1 0x97e1d5825e976b))) (q (q (w 0x39026b4c2450055 0x19b45284d7d87f2 0x2c3e1de8b0e94a3 0x3bc2515c6df1455) (w 0x1bea0bec2eb02fa 0x64c10d42eb89be 0x281c1248bec8df7 0x10842e583da9b7f)) (q (w 0x11f623e8cf49b9f 0x33d25adcb5b1599 0x35fa6ebc0fb01ea 0x18bc1034d7f81d6) (w 0xb9c2658a3e840f 0x4640888cf48c5f 0x36745698dee8233 0x37be2608e2e947f))))))) (q (q (q (q (q (q (w 0x30e4110877f0615 0x49c699833305ae 0x1ccc3c488451aca 0x1ddc506870f1352) (w 0xb7c12b828d0ede 0x6a46ce82b311a2 0x64c14a80390bbe 0x2f0c63c85af0426)) (q (w 0x116446c88db18fa 0x14ec06b8ad10912 0x1dfe33288d30b0e 0x72c081800f1e55) (w 0x161c29d8d610072 0xc340e24df58efe 0x6a408181e5001e 0x35842c3853b0072))) (q (q (w 0x1dfc2c3853b1bea 0xc36158889c838b 0x2af20e2c465038a 0x236c14a8d9d1c4a) (w 0x71446c84871ac2 0x161c29d877f11ae 0x17cc59b8866838b 0x2ae46f488d71ac2)) (q (w 0xa5c05d823b0a42 0x1e4468d885702f6 0x315c0df81cf108a 0x23ac377866d15aa) (w 0x23940f28cd9110a 0x8342d78ecd067e 0x23a416f819d0aa6 0x36742c3853b1e6e)))) (q (q (q (w 0x73e15988d10562 0x103422e84ad1561 0x235c21c8c9b0522 0x1adc46d8f091c4a) (w 0x73c7b3849b18aa 0x23942d783d105be 0x3b345e1855311d2 0x14ec0f3819d1e6e)) (q (w 0xac46ce8cd90b0e 0x169a0e7c2b311a2 0x14ec5e1855306b6 0x53442b42918b0e) (w 0x2ae47c38c0300ae 0xf542318de901ae 0x22142a785a70796 0x389446b82df11ca))) (q (q (w 0x12aa0a6cd9d11d2 0x10e41678d53095a 0x74c582814d079e 0xa440c981cb03aa) (w 0x23a471282df11ae 0x126c33f8bcf11b6 0x161c29d8f6713a6 0x23441588d9d110a)) (q (w 0x53647281cf0566 0x37a45738dc111b1 0x35c146870f108a 0x234c26b843908ba) (w 0x64c47288e1110a 0x14ec2c385710bbe 0xb7c66c86ef0396 0xacc46882b11b3a))))) (q (q (q (q (w 0x53447588e90cda 0x315c4ea828c852b 0x33742d780d70a9f 0x19b414a8f09079e) (w 0x336447486ef05be 0xacc46882b11b3a 0xfdc0c9814d11d6 0x161c0e58571160a)) (q (w 0xf5436642958a76 0x33c3ae8f09079e 0x20c46c8dfb19ea 0x2c142b883f7052a) (w 0x22142c3853b0396 0x1982067c32f0562 0x10dc60f8cf50192 0x1a7404188d91bf6))) (q (q (w 0x33c2a982910d26 0x33642c3853b065e 0x35d2064c1cf0562 0x34400a8f0902c6) (w 0x20dc433815f02c2 0xd8c01d8037081a 0x1a7c34e88db18f2 0xf442d386db1782)) (q (w 0x14ec5e185530692 0x23940e78cd90b0e 0x33e15880c911ae 0x19840b1c0d11451) (w 0x1744349869d1e12 0x3b8460d8c2a852b 0x2d442b8f8700d2 0x15441b18e190766)))) (q (q (q (w 0x22ec21f840d052a 0x2f0446d8dfb19ea 0x336447088d30db6 0x23ac47282b311a2) (w 0x367406488d71dae 0x74c0ea81a10562 0xb34120821d07ee 0x72c2b8814d160a)) (q (w 0xa5629d8587019e 0x2b9c6e08bfb11b1 0x19b4146870f108a 0x177c14a88e905be) (w 0x64c0d081cb0ae2 0x32446b8ed7019e 0x14ec472814d11d6 0x238444288d30b0e))) (q (q (w 0xacc46882b11b3a 0x26a46b288d88193 0xa1c3d7876f0702 0x2c14330826b04f6) (w 0x64c0e58bb50872 0x235c2a983cf065e 0x38942ef862b0bf6 0x23a446d82df18f2)) (q (w 0x1b643718f7911d6 0x23440e780c90d9e 0x14ec15882b31b3a 0x32666c88850b0e) (w 0x2272067c1a90521 0xc3404140c98192 0x32424288d9029b 0x7ac13e8014839f)))))) (q (q (q (q (q (w 0x30c451d82cd1e12 0x14ec5838009000e 0x7946a041eb9782 0x7ac1d185d10c22) (w 0xbcc43541eb8a76 0x2df213dc6dd110a 0xabc13d81eb04ce 0x31e428886dd0566)) (q (w 0x3240e785870a76 0x2e3c13383d683d7 0xd2441b427b9c2e 0x2d640e588671786) (w 0x22141bd86090ae6 0x235c2c3853b18f2 0x10f40b142919782 0x1a842e88f09002a))) (q (q (w 0x3e1c42b41638a76 0x75435480b505a6 0x9041ec8a8b0ba2 0x19e43088d371e12) (w 0xa4445d81630cee 0x3b5c29d8c790a22 0x239420688d711a2 0x2f042c382b504f6)) (q (w 0x58e44281cf03d6 0x138427a83dd1e11 0x1cd44ef88671746 0x1fcc3f48d950696) (w 0x58c2568ac7143e 0xad413d88e5081a 0x234476b88e1110a 0x73c46b8d9d03d6)))) (q (q (q (w 0x1a7451c8a1e82c7 0x19940b141cf895a 0x1f7a0b1c30d0192 0x121c5e041eb84ce) (w 0x3240b188db0912 0x99e01e8ab682c7 0x32213dc05b02e1 0x5fc68242918cca)) (q (w 0xcdc42b84ad10ce 0x234416f8f870f92 0xacc0e28d9d1dae 0x23a42c388e50562) (w 0x236c24488d702c6 0x127214ac89d0192 0xda428485df14c6 0x203c0bc875900ba))) (q (q (w 0x219c25684c7096a 0x1419b8af50b06 0xacc4758d9d11a2 0x185437188830562) (w 0x2364216889d052a 0x236c244848711ae 0x234c29d853f0ab6 0x58c47480c911c2)) (q (w 0x367471288d0852b 0x58c47482b10566 0xcca157c8d7052a 0x39c72342f390b2) (w 0x215c0ba8b36865f 0x12b4262824f10ce 0x23942068ab105e6 0x23a44688d9d05be))))) (q (q (q (q (w 0x23e46b245838b5e 0x160c44188eb0cda 0x367447488d10b5e 0x1f4438382868b07) (w 0x3594429884d0e1e 0x9cc1638d028c13 0x4c30488eb179e 0x2c14795836707ee)) (q (w 0xd6c0c9819d0396 0xb7c2c185510aa6 0xa4415881c51b3a 0x121446c82b311a2) (w 0x23a40648885055e 0xa5463c85df02c6 0x32644e85870a76 0x26020b1c75b03d5))) (q (q (w 0x35438841c585aa 0xd8c608845908a6 0xf45eb83c7021a 0x81c2fd85530c8a) (w 0x14ec63c800b055a 0x110400b40d58b0e 0x3454b848a8397 0x7cc0e5834106c2)) (q (w 0x144406a85c90b8e 0x14ec63c85fb17de 0x182443740d58b0e 0x8440c98d7102be) (w 0x2b0c2d785530b86 0x326c33584a915ba 0x116422b84530dfe 0xa8c2458367060a)))) (q (q (q (w 0x70c0c68c8100b6 0x220c2ef851101aa 0x31e415682df0bf6 0x2c6ce85870a76) (w 0x359448c40d58cca 0x198441c84391352 0x19b454b868118ae 0x17246b8800d03e6)) (q (w 0x31f46038d6f0b5e 0x2fbc44185df01aa 0x14ec63c82ad0bf6 0x2c6ce8e250b0e) (w 0x2c40ba886e81ab 0x14402b860914a2 0x35c41e38427031a 0x19141088bd70326))) (q (q (w 0x17241b385510aa6 0x9dc14c81f3160a 0x199406a826b04f2 0x2fbc44185df0a22) (w 0xab410382df0bf6 0x36742c3853b18f2 0x121462340518016 0x161c7128051111a)) (q (w 0x146066800b1b3a 0x1a2c28c83df17d9 0x13044c389e512b2 0x212c428833b0962) (w 0x35942818609181e 0x10fc23d40d58cda 0x229c0c68b6d17ae 0xf40fa8d7101aa)))))))) (q (q (q (q (q (q (q (w 0x154c6a0818b0326 0xab466c862b0aa2 0x220c06682df00a2 0x2c6ce853f0c2a) (w 0x161c29d8c790bbe 0x3561b088a480a3 0x29fc1b083d518f9 0x57e2c3853b1432)) (q (w 0x389402882ad114a 0x22920e5c00b1b3a 0x2c6ce81eb9c4a 0xa2406d8024840f) (w 0x13144678862804b 0x943bb89e5158e 0x22cc16f853f1142 0xae4151826b0423))) (q (q (w 0x1040e18c8100b6 0x33c38881f519ea 0x367415681cb040e 0x31e435b86b90016) (w 0x1bbc24d85870a76 0xc94288805119b2 0x1c440af8cf48397 0x72c45b42078a76)) (q (w 0x115400b41cb855a 0x1c440c8867d0936 0x33c0f381e50a76 0x199468142918016) (w 0x84445b4295863e 0xa941d3827304d6 0x104640837f059a 0x7940fa829119ea)))) (q (q (q (w 0x3674156848b019e 0x14ec63c85110016 0x33e0e580510b0e 0x1202108c5a71a81) (w 0xe8c30882ed015e 0x9e421f8a4f1ed2 0x12140c6811919ea 0x161c29d8c79019e)) (q (w 0x1b02067c1cb00a2 0x9ce56b83170cca 0x2492148c587031e 0x24aa152c95f1c4a) (w 0x22dc7128adf0cda 0x90405a82a505ea 0x121414886111a6e 0xf640e5801118f2))) (q (q (w 0x161c28883a31176 0x17542d780510a76 0x2f0c0d0802f18fa 0x2c6ce80cf06be) (w 0x8ec0e08272855f 0x17541578ab90ae6 0x14ec1d1835f18fa 0x72c02880110b0e)) (q (w 0x18420e5c0cf000e 0x31e41fd800d052a 0x1092139c5870a76 0x9cc05a429587e6) (w 0x161c29d8c79052a 0x389406a42738a22 0x72c53982ad116e 0x33c02885870a76))))) (q (q (q (q (w 0x3632028c00b1b3a 0x3a1435240cf831e 0x20a44f282f305a6 0x9cc17a840d0c46) (w 0x34b40178b8d01ab 0x177c63e8bc30b5e 0x2c583832518f2 0x14ec2c38051055a)) (q (w 0x16bc13480d4805f 0xc401b8553163a 0x195c21f802f17ae 0x35d42408b070cca) (w 0x8ec0e0829f0746 0xc9463c85df0ae6 0x63400582ad00a2 0xc0a017c5870a76))) (q (q (w 0x19940b988bf094a 0x5414d8bab064a 0x35042e88b07001a 0xb3470781e50482) (w 0x31e4017837b18da 0xab402885870a76 0x83c4fc402f8016 0x274c1488b1d0ba6)) (q (w 0x14ec1568aeb005e 0xbe02880110b0e 0x35d206ac2ad1165 0xbc06a41cb853e) (w 0xab4453402f8192 0x1c4450c8cf481ab 0x7946a086930d3a 0x63421b8cd30c22)))) (q (q (q (w 0x2c156848515a2 0x352134c53b0b0e 0x35600580510106 0xbc06a8d2b04d1) (w 0x1442c3853b18f2 0xab40b1402f8192 0x324028802f0db2 0xab42ee8eb4805f)) (q (w 0x10fc64d40518016 0x14ec0c68bd704f2 0xab444f40d58b0e 0x324155802f02c7) (w 0xe8c0038cec805f 0x2f0c53982130352 0x9a62c3853b18fa 0x1a2a139c4871151))) (q (q (w 0x3ac336828d13aa 0x227c45288b905be 0x16bc6ce82ab0ee6 0x84c0d48d3b0326) (w 0xa565e1800b18fa 0xabe36d8487075d 0x6a42e8800d1152 0x2f0c0058c7d0426)) (q (w 0x11dc15142c786f6 0x363418b82370cbe 0xb1c14a86ab031e 0x84c00885870a76) (w 0x11fa11bcc7d1786 0x161c2b98291053e 0x9cc0e542918a76 0x15cc2b782910476)))))) (q (q (q (q (q (w 0x31f45e18213046e 0x72e2c380110a76 0x5416681e50421 0xdec23b800d1b5a) (w 0x336414d829f160a 0x46400585870a76 0x4641af82730c6e 0x8de0e585870a76)) (q (w 0x22a2148c35f0019 0x35040f385ad0db6 0xd8c21f83d10cc2 0x2eac37f829119ea) (w 0x2c0c68cd90532 0x31542b882370396 0x14ec2c3856f06f6 0x1adc166429584e6))) (q (q (w 0x350406a81e51126 0x2c2c3853b0aa6 0x79416640d599b2 0x1b6c7b382110476) (w 0x35d406a83d11152 0x8dc14a827319b2 0x2c2c3853b0396 0x3da206ac0c9005e)) (q (w 0x81c33084430012 0x320414c83ab0397 0xb3456a86110322 0x1b6c10881e503ce) (w 0x336400585870a76 0x24b404186ee846f 0x8de1e8823684e7 0x32041d182071ed1)))) (q (q (q (w 0x79c16686110322 0x154c6a0803d03ca 0x14ec13986db046e 0x2c155858719b2) (w 0x81e3258c56807b 0x210c2a982890b5e 0x1f2c51081930e1e 0x3ac216844b0f5a)) (q (w 0x1b44454423785be 0x9a201eccd9007a 0x57c1d38443019e 0x442c3853b14e6) (w 0x31f410981a90012 0x24b20afcbc30016 0x72a0d4c0830db6 0xeac10881e70b5a))) (q (q (w 0x70c14c8ab90746 0xf42b8856f18aa 0x14ec66c81a902be 0x198201ec00b0b0e) (w 0x79c22185ad0532 0xeac1b182110012 0x122470a82690746 0x15c40e1856f0016)) (q (w 0xf4454853b0b0e 0x6a61fb8e1482bf 0x64422182991935 0x8447b481e70012) (w 0x8ec0e083a30756 0x2c2c3853b0ae6 0xf4410841918912 0x64416681e51a82))))) (q (q (q (q (w 0x2c2c3853b04d2 0x57e01e815f1152 0x1c7b483a70571 0x315424d81a9001e) (w 0x64624485870a76 0x22920d4c00d1ed1 0xd246ce889f046e 0x1b0456b85d50aa2)) (q (w 0x6a436884890022 0x6442b9829d1a06 0x63c45484890da2 0x161c29d815f0936) (w 0xaac3b980d5007a 0x229c064800b005e 0x2c06a869901aa 0x1d0c028403d8192))) (q (q (w 0x1b642e2860b0fbe 0x22a2028c5870a76 0x275462b40d58912 0x646336854e82bf) (w 0xb0c3cf89bd0b09 0x2a0c4348f250262 0x367447788f1085a 0x341fc85848353)) (q (w 0x129a0e1c4db1136 0x70c18084fb0d02 0x70e005853b0a3e 0xb7c43d8ad30321) (w 0x5e416141919b3a 0x6445ae868e8397 0x129c33588a51b3a 0x6a40e181cb0602)))) (q (q (q (w 0x7cc45484871df6 0x62c0c98d2d0072 0x301c6b785af0b92 0xaac0058c7d1786) (w 0x14ec2c38bef1106 0x62e06a80510ee6 0x6462a982671d25 0x1474293862d00b9)) (q (w 0xc0202ec6e3090e 0xa7c0b941a982f2 0x16142fd83f90ae2 0x161c34082cb0522) (w 0x2c120e1c53b1b66 0x110c14e83ab1c2a 0x6a40e18c9b05a2 0x2413b80510a5e))) (q (q (w 0x1742e38363000e 0x6442e481f31b66 0x311c5f7800b0dc6 0x17629d84870b0e) (w 0x6a634084a11935 0x13ec54982c502ad 0x17428f81a90886 0xd8c13b80091b66)) (q (w 0x17242e381f31c22 0x1b8c70c8c470322 0x161c5f7800b090e 0x62c45480510a76) (w 0x22a2004c2ab01aa 0x32401e80091802 0x2606482ad005e 0x36aa005c5811aad))))))) (q (q (q (q (q (q (w 0x34743b0402f8372 0x261c4d488c51cb2 0x14643af87e90fce 0x1034281866d0e6e) (w 0x32a43598cf4807b 0x17615988d080a3 0x262c25884c10079 0x16c447088d3081a)) (q (w 0x3674472800911ba 0x140c474866d0562 0xf615688eb11b6 0x3b5c25e88bd15d9) (w 0xf446c848511ae 0x239400488dd11d6 0xac415688e911b6 0x16c42c08a14807b))) (q (q (w 0x35616f88888193 0x367400488dd00ba 0x2fd4124830a82af 0x398c6b1418b8ad6) (w 0xb5a0c8c0e701b6 0x4840c5872d130e 0x2cac1d087830322 0xacc46882df0e6e)) (q (w 0x235c24288d90b02 0x55c25e84b10982 0xac46ce803d0d56 0x23742d888e111a6) (w 0x239446d88e90012 0x1e8c41a403d855a 0x19c1a980e71416 0xb5c6af41578b02)))) (q (q (q (w 0x1e444c38d330666 0x1df444587f30fd2 0x4240ab86f91cae 0x235c24288d9020e) (w 0x16c447088d31c4a 0xac44688d9d05be 0x236c472800911ba 0x1aac156803d11d2)) (q (w 0x1d8c44588d8807b 0x235c184824d090a 0x38946998adf17a6 0x21143c888e111a6) (w 0x367462b884313ca 0x23ac15888d10cda 0x23a42d888db007a 0x2415688dd11ca))) (q (q (w 0xac4041403d8566 0x62e60d81dc8107 0xac46ce8469075a 0x1e9c3c887ed0a32) (w 0x12b425d87ab0f46 0x234c1b38b3104ea 0xacc468858111c2 0x103400488dd069e)) (q (w 0x39bc3248f168353 0x38d47528e431dc2 0x1e244d48a0d13be 0x12ec0c58c1b0f0e) (w 0x6e61a7840d143e 0x77472184310e01 0x18c033879113be 0x146453387f30fd2))))) (q (q (q (q (w 0xd3c20685810372 0x19dc01780728373 0x12b40dc88eb0d8e 0x163c6ce8ed7143e) (w 0xacc46888e111a6 0x23741a7883710ce 0x6a4158840d0012 0x236424288d7005f)) (q (w 0x4446d803d0106 0x17201ec2ad11ca 0x235c46c8581000a 0x238401e8489090e) (w 0xab4472800911ba 0xd9c2158478807b 0x23a425e836f0192 0x160400288d9005e))) (q (q (w 0x2446e88e10022 0x236c468803d11ca 0x302a017c2ad0566 0x15d442b8e0300ae) (w 0xf1c0df8f870bbe 0x33d406b8e0d0746 0x11741a4836507a6 0x30ec206845b193a)) (q (w 0x17646e83c310ce 0x35c039c9a50241 0x92423187350e1e 0x187c17983491056) (w 0x196c63c85df1c1a 0x12b46f488d900ba 0x23a42d882df01aa 0x234447088d30022)))) (q (q (q (w 0xf41588d9d0566 0x16042c7802f11ae 0x2394206800911ba 0x2c5202ec2ad11b6) (w 0x1fcc23d80e30e6a 0x12b42798ac710ce 0x20c46c84371bd2 0x236c472801100ba)) (q (w 0xbc46b82b11b3a 0x17d2017c03d055a 0xfb423385df0d5a 0x112a02ec9a91306) (w 0x235c041ced7162e 0x1d8c02e88d9086e 0x2b745e98249049a 0x10ac47088d315be))) (q (q (w 0x20fc4f588390cb6 0x21143c88841104a 0x16c433682df18ae 0x23ac4748d9d11ba) (w 0x19a47b382b10db6 0xf447280090b1e 0xbc15682b311a2 0x2c5c548808280bb)) (q (w 0x33f443340c991ba 0x6a614489b101ae 0x135c46c8cd31e11 0xa0c22d807309c6) (w 0x193c2a285470692 0x284406488d70352 0x1c3c4f587fb104a 0x211441f88410e6a)))))) (q (q (q (q (q (w 0x19b42d882df18ae 0x3d9c36d88eb11d2 0x16041588d9d0cd2 0xacc468802f00ba) (w 0x238446e88e5007a 0x242c782ad11a6 0xf620f8532805f 0x212439684ad1621)) (q (w 0x3234475405d824e 0xbc44e40c98a06 0x2ad20e1c2a70353 0x1f1c51087fd1086) (w 0x846017889e8397 0x1944324815f0511 0x72c721421385be 0x72e2d88581069e))) (q (q (w 0x210c103c2070511 0xb7c3e58a210e1e 0x19ac5de88b8846f 0x72a133cc571706) (w 0x16c416f80eb0426 0x160450880728397 0x228445785b105be 0x9a65f388b88427)) (q (w 0x209473688a70426 0x211442087350e1e 0x84c5c182688427 0x107c609421385be) (w 0x346c42a852b0832 0xb7c5c188450f22 0x10e45f388b902f2 0x84c06b845d08c6)))) (q (q (q (w 0x72c452848909ce 0x45c3c2852a8427 0x2c8c10988aa84d3 0x84e004802f0352) (w 0x84c139c2a71b39 0x92403942138352 0x1cc73688a684eb 0x1cd438789c50492)) (q (w 0x38c45088af0f22 0x2114133427785ce 0x227c17385b104ee 0x2445588630556) (w 0x3674109802f0352 0xcdc45242678386 0x70c6ce826710c6 0x14ca0e1c02f0426))) (q (q (w 0x21540bf8cc7167e 0xd3c234872d0e72 0x3ac24382af0b02 0x218c4528aeb09da) (w 0x246ce86db1156 0xa9c0e18773005e 0x162476842138352 0xc14082817b18ee)) (q (w 0x1cb442a832d0242 0x227c7268f870f12 0x4f451f88ab114a 0x227a133c4871b3a) (w 0x2bac157826705ba 0x2410982a71b3a 0x1b6c0d482a9005e 0x3132109c1c30ee6))))) (q (q (q (q (w 0x84c0c488a7054e 0x6a400481c30ee6 0x70e01788b3005e 0x22ca109c11908f9) (w 0x2f541cd4267805e 0x2e0c6a2878084ef 0x261c1998d331c92 0x1eac3d187910e1e)) (q (w 0x10342c0825704ee 0x12c42d8815705be 0x39643c0425781aa 0x261c1998d331706) (w 0xb7c3d587a30f22 0x5dc08f42838b62 0x9dc083826f01b6 0x160412b81950506))) (q (q (w 0x16c40ab82df081a 0x222a08fc0d50962 0x1fcc72c86270186 0x1cc439a8987104a) (w 0x1cdc59540c38e5a 0x5de06d811d1872 0x1e4438782750665 0x48472b888b0fe6)) (q (w 0x55e2d8815705be 0x1cb40618a0d1d49 0x12c408f817702ae 0xb7c2d880d51312) (w 0x103400d88b70187 0x22ac44f88a70b02 0xbc00488af1142 0xa9c6ce82ab04ce)))) (q (q (q (w 0x13cc60f411f8352 0x3b4430286bc82af 0x134c4f186a509c2 0x22e212bc6c70cee) (w 0x22ac45282570372 0xbc00880091142 0x6a41538d9d04ce 0xaac10842578ea6)) (q (w 0x1a5c12b42118352 0x6a41538d9d005e 0x16bc4fc42578422 0x12fc6ca8ac684eb) (w 0x99c01788a510c6 0xa9c12b82111b3a 0x368c66442118352 0x47c10882a7005e))) (q (q (w 0x218a108c1a90556 0x327410980f50786 0x84e21b8485183e 0x84c2568ac91db5) (w 0x22dc71285b1114a 0xbc00488ab113e 0x47c1538d9d04ce 0x47e0d482ab0422)) (q (w 0x30e20685810185 0xbc0e1811f1151 0x236c15688a8805f 0x142a087ac823f) (w 0x20c15a82df046e 0x23744708d9d1dae 0xc344688b17085a 0x235c46c80091576))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c69f8bc10ee6 0x33a408f802f0b16 0x1608f802f0b16 0x192c5778e8f1171) (w 0x212c38780730512 0x39343e587890e5a 0x22bc45088ab1d1a 0x1dcc16f80eb114e)) (q (w 0x245e38aeb113e 0x1b8c1538d9d1a7e 0xaac017858b023e 0x162c08f8ce9055a) (w 0x1afa002c005005e 0xc2418389a713e6 0x34ca039c2df0502 0x1c041d08e6f18ca))) (q (q (w 0x1cc07380db0646 0x140c15b866d131a 0x1ce16f8c0f0962 0x218428b898d14b5) (w 0x19b42818d651a3a 0x210c4f288391352 0x23aa039c0731d22 0x156c0398083982a)) (q (w 0x2384469802f0c2a 0x3674002800911ba 0x2aec468889d0562 0x6a433680828353) (w 0x2fea041c005005e 0x1b40ed41a9910a 0x343c42b80af04ca 0x34ec2568a7d081e)))) (q (q (q (w 0x23ac33681a9193a 0x236424284370712 0xb7c71288d70106 0x2aec46882b11b3a) (w 0x14017858b113a 0x20c0a688e88107 0xcb43828e6e815f 0x1f2c3c4875f0e1e)) (q (w 0x12fc51785151722 0x219c3218d951946 0x238446988eb117e 0xd3c60a849311a2) (w 0x3b5c6ce88dd1576 0x24002889d0562 0x2bc46c848511ae 0xbc04188e90c16))) (q (q (w 0x1a842568a22829b 0x9741328b8f10ae 0x1a461541a9910a 0x3284256874e8387) (w 0x196c2408105193e 0x17ec1bd8c79181a 0xac476b834f110a 0x235c00488dd113a)) (q (w 0x182c05788d9090a 0x1404188e90db2 0x1d3a108c02f0b16 0xffc1e485fd106e) (w 0x172c0d486451436 0x3b5c0a682111e12 0x235c1a7889d0562 0x182c05788d9090a))))) (q (q (q (q (w 0x237404188e90db2 0xbc2c58009110a 0x2be1568083800a 0x12b425f8de510c5) (w 0x347c431414d90fe 0x362c393826f1972 0x19c03183ff0e1e 0x212450f87cb10aa)) (q (w 0x5345768c9f1446 0x21fc1a780eb08ca 0x11d475f414d9142 0x17f40e0865d0aea) (w 0x14455814d17de 0xaac0578cd7113e 0x162c04182a71b3a 0x22dc4528009005e))) (q (q (w 0xbc0578cd7090a 0x2bc1538698829b 0x2bc0a688b70106 0x6a605788a6829b) (w 0x6a424281eb113d 0xaac66b80af000a 0x20c1538d9d029a 0xc7c5bb41a9805e)) (q (w 0x20c002802f0b16 0x22ac039889e8383 0x242ad88af1142 0x6a433680af0c2a) (w 0xa9c6ce82ab029a 0x53601780050106 0x5340d4c0af1171 0xdec2ba414d8382)))) (q (q (q (w 0x58c04141c18bf6 0x58e017814d0dca 0x20c108c2a715f1 0x12f4017814d0dca) (w 0x3322109c0af000a 0x20c4528237822e 0x33405788a70426 0xbc0a686d90106)) (q (w 0x1b6405788b6819b 0x22aa109c02f029a 0x228433688af00e6 0x1854004855b015e) (w 0x3341098163005e 0x160418273000a 0x2669989fb12e1 0x140d440738a06))) (q (q (w 0x16017814d0d9e 0xbe0068d771895 0x55c3ae80fb19e9 0x139431485328107) (w 0x33621c8d8e815f 0x353a0a6c34f1149 0xb8c5b141638d8e 0x3600683b08353)) (q (w 0x227c109cee3116d 0x78600981e084af 0x99e2758f5909b6 0xf200bc01703c1) (w 0x331c00b403d82fe 0xf60bf803d16ce 0x10a20f0c41f1bd9 0x1c5c3815900ee)))))) (q (q (q (q (q (w 0xa0e2c088aa84ef 0x121c47842919166 0x4c006429591e6 0x4e5168848801b) (w 0x2b1214dc5f1189d 0x13bc00b429d85aa 0x36c61c429f89ba 0x30e409242a9824a)) (q (w 0x37e06f88fc855f 0xac61728f1d0d15 0x1b443608c5b0d85 0x264c59742b3890e) (w 0x2b7a163ca891b12 0xd2453042cb8cda 0xb5e36d83ae859b 0xbb621f810f08f5))) (q (q (w 0x215a185c6db0cd1 0x2b3a186c8e51a36 0xcde12685b5032a 0x2ef20b5c16b1151) (w 0x1408280550cb2 0x14bc3338de080ab 0xd240bf88ab0a5a 0x273c0918e8d095a)) (q (w 0x1cd43688001137e 0x11bc3e789df0fae 0x22b41b6842d00aa 0x3ac1394055800a) (w 0x2a40ac405580aa 0x3b4463f813301ee 0x26642958c3704ee 0x73c5e281608677)))) (q (q (q (w 0x6e445541cf9412 0x196c45280eb039e 0x1bbc08b847b0106 0x198c4538d9d113e) (w 0x238c33282a70556 0x22b445788a11172 0x1dc0ba8007000a 0x20e454840d0c2a)) (q (w 0xefc45584ad0fdd 0x368c453836d0186 0x25ec017809502e2 0x367471288a501f6) (w 0x22bc4508665054e 0x1dc0ba8005115a 0x1b1c45b831f081a 0x1ecc04186d3113e))) (q (q (w 0x20e30a88a9000a 0x1bdc2568c0f114d 0x254130808b0586 0x25ec0178be90836) (w 0xb7c71288a501f6 0x5d433282a71b3a 0x1b6445b88a900ee 0x1b3c45c86e5113e)) (q (w 0x582017c0831166 0x24c04a881d04ce 0xec018808b0176 0x692041c07702ea) (w 0x13ac2d3408b841a 0x2a6401681610ab2 0x22ac0458b1b05fe 0x1c1228cbf1a12))))) (q (q (q (q (w 0x367416f88b300ee 0x99c19d408b913e 0xac05d8095005a 0x5d403b80830116) (w 0x2b2c2ac88aa8107 0xe40ae836d1a1a 0x9dc5c388a70076 0x148420c841f04d2)) (q (w 0x199415386630106 0x227c3b988b91166 0x1b9c36d86d10dc6 0x1c00288ad005e) (w 0x33c2017c07702ea 0x22ac2ab86550cb6 0x227c67f81cb1a1a 0x5f46ce88a515d6))) (q (q (w 0x3ec01d8039005a 0x2e1c13b815d01f2 0x107c6e388b304ce 0x1c43f84230832) (w 0x4e201dc07702ea 0xbdc6ce4083887a 0x30e21188548117 0x22da07cc3c70c89)) (q (w 0x12b42d786870d52 0x39342278aaf05a6 0x3ac2be89df12ee 0x22946f487088273) (w 0x19b443f8d7f14f6 0x131453e41a59172 0x8365a58ed0839f 0xd62130c00504bd)))) (q (q (q (w 0x22ca133c5b10b6e 0x644090426991c6 0x195c22f42a79cae 0xd0657088b485ef) (w 0x14c420b856d0a59 0x12fc5908ba286a7 0x22bc43180e51946 0x2c40298cb086bf)) (q (w 0x46e6be807d0236 0x2ca41ae897b0e35 0xe260758ba286df 0x35dc03b836f1795) (w 0x2e2c1dc436f82ea 0xeb600288b48737 0xdb470f43b1915a 0xf0e07e8d9c8773))) (q (q (w 0x227c342825705be 0x3b442748f9087a3 0x15b431843d59696 0xf6618f8cb70d86) (w 0x22aa1efc41d1455 0x8dc44e43f986b6 0x2b8444f81eb046f 0x2be20f5cb0d116e)) (q (w 0x109e25e8ae11616 0x10c64528429916e 0x22aa220cd991c0d 0x144c1ad87450afa) (w 0x10ac3468c3908c2 0x3694238859d1656 0xecc45788a10e6e 0x2982221cd9906da))))))) (q (q (q (q (q (q (w 0xe5c455857906b6 0xa40cb8a0d0f4e 0x293439d872d0e62 0x2cac72b8c3901ce) (w 0xecc45788a10742 0x15f41fc445385be 0x1004215833d08c2 0xb7c221845312d6)) (q (w 0xdb42788ae1113e 0xcf600288ad1b32 0x29321fcc4b11ab9 0xe845958e571872) (w 0x110e2808da88857 0x110c595842b055d 0x2114421873513ca 0x22bc4508d99067a))) (q (q (w 0x22b41b683f90766 0x5dc09242af800a 0x41c229433d8242 0x261c3f38443067a) (w 0x1f5c3e789830e6a 0x22841b683f9055e 0x1445683b3115e 0x2bfa157cae1113e)) (q (w 0x4240838dfd003a 0x4840938c27146e 0x6ac39687e91406 0x7626280e30dfa) (w 0xd5219ec8a11871 0x28442a807f02ea 0xcf46fe851907fe 0x41c1d988af1142)))) (q (q (q (w 0x25ac0c340a180c2 0xa342588651003e 0x28344c386fd0512 0xb7c3c387891306) (w 0x366c136870a830f 0xcf43f9870f0512 0x34cc19982210142 0x218c00288ad030e)) (q (w 0x2b8444f82df003a 0x41c45088af0766 0x9b411086888143 0x12c469983330ca2) (w 0x260c3c782890e0a 0x1cac3998a0d0dfa 0x49a19ec2df0e5a 0x14e419e81210142))) (q (q (w 0xabc06b80fb01ea 0x22bc450801d10c6 0xb7c1d98005115a 0x22dc5868ae1113e) (w 0x28621881eb114e 0x280c28d83bb0289 0x7437e81ab0fd2 0xabe2628b0d003b)) (q (w 0x22bc45088cf10c6 0x109c45283d1114e 0x721ddcae101ae 0x51c0b8401d898a) (w 0xc7c44e414782e6 0x14e404c81470857 0x7443180fb01ea 0x2c3406b88af1142))))) (q (q (q (q (w 0xf4445383bb1da2 0xeee5708427114a 0x229c45788a1055d 0x35c21388a507a2) (w 0x130437e42af95c2 0x218a218c72d067a 0x10c46ce80fd055e 0x1445688af1142)) (q (w 0x22941e888a7113e 0x3f657080d7084e 0x57e0fd815f0e09 0x1c041b9801f0c11) (w 0x57c7378a071bde 0x12c426081870666 0x1cc60783070612 0x227445c866d04e6))) (q (q (w 0x41408481070776 0xf4407e8121024e 0x22844538427114a 0x35c00288ad115e) (w 0x2840f58ae1113e 0xeac4b74073916e 0x57e2068b2481fb 0x1445987b3158e)) (q (w 0xabe6358a9e830f 0x5de2e0817712fd 0xe521ddc33d024d 0x1fac2be8a650366) (w 0x10042218d5b0367 0x1bd419187950742 0x41c15b83bb01ce 0xfe415784c102ee)))) (q (q (q (w 0xa221e8c2df06da 0xccc11087051cfa 0x12c453d4427865a 0x19c15344538cde) (w 0x1ecc0c8833d0776 0x2b8444f8005115a 0x228425883a11656 0x1b0a0c8c8af0982)) (q (w 0x64436785ff0856 0x22944678ed107ba 0x6462628863097a 0xac2153ce23148d) (w 0x28344c389690ca2 0xac63c387891306 0x106c022802b18fd 0x92c42a8175012a))) (q (q (w 0x7d41588333048a 0x22841ee875f1cde 0x1304258887f115e 0x22cc33684c510c6) (w 0x2b8444f82a711c6 0x2b92015c005115a 0xf440bb8a2d020a 0x22740158ed10266)) (q (w 0x22e438482a7060a 0x227c45788a10322 0x218c26084b115c2 0x22b41b684bd098a) (w 0x28458688a7000a 0x2c32015c8b703d6 0x227c015817785be 0x2c2015c8b715c2)))))) (q (q (q (q (q (w 0x8420b7c16f0412 0x334452419195c2 0x692066c89d0322 0x233c26f8b0d05be) (w 0x3342458ae1113e 0x32da066c5111da2 0x10341df41918d9e 0x64445987b306da)) (q (w 0x303c45c889d063e 0x1445688a105be 0x3342148ae1113e 0x22dc039802b0142) (w 0xae58681eb114e 0x22bc45080e30039 0x2b8412b8863114e 0x2c3445b81eb0056))) (q (q (w 0x2eac61b8ed0803b 0x52c10481688057 0xb4078853880e7 0x5b2050c17b0166) (w 0x2ec29c8209018a 0x5440bd887f06aa 0x1be046806e819b 0x2dc050804f00e5)) (q (w 0x1bc0a8817b10fe 0x3c463a406f819a 0x3b440bd80ab01ee 0x22aa039c419083e) (w 0x34344528b970396 0x2ba407a83a9116e 0x3cc29c8a8f1b3a 0x5bc44f808d0126)))) (q (q (q (w 0x1064459807302fa 0x5440378423083e 0x1be0bd887f02aa 0x1a342d8814d16bd) (w 0x2e5c26588ab0522 0x28a425588b70cd6 0x22e2039c4451166 0x10b445a82f104c2)) (q (w 0x147445b8df7114e 0x21fc03984d90a42 0x28a41a0830080e7 0x1cc452856d01fe) (w 0xb040f9820f042e 0x14e406580c502da 0x35c43f808d0126 0x1bc431817b05a6))) (q (q (w 0x106420f8ed10846 0x14e4027816e80e7 0x1cc0788dc3010e 0x1bc0bd887f083e) (w 0x37746f58024809f 0x21e071870480e7 0x2863e5884515f9 0xcb412482bd03c5)) (q (w 0x50c3c889c3138a 0x9f2055c2e30e8e 0x9fc08040b784fe 0x32e13f8102818b) (w 0x3672066c27f05f9 0x9fc15a40f1833e 0x3de13f81ae81e7 0xbfa07fc27f0601))))) (q (q (q (q (w 0xbe46ce410184fe 0x52e13f8af88207 0x3672068c27f01a1 0x341c6ce415194ea) (w 0x5be13f8df882ab 0xc0a00dc27f0035 0x9fc3e6417d84fe 0x69613f8da2833f)) (q (w 0x35220d7c27f0585 0x9fc626420f84fe 0xa4613f8a2484fb 0x300a158c27f112d) (w 0x9fc59b42b584fe 0x8400f81ac84ff 0x6b603486ba803f 0xb0626f84f1002d))) (q (q (w 0x171c32283c70ab1 0xbe63c8818a8587 0x1bf217ec5df1bfd 0xe9217fc68504ae) (w 0x5b43dc808d025e 0x3ca45a08ccd02e2 0xcc2180c011063e 0x3182044c0a50112)) (q (w 0x1a8a052cbbf147a 0x19246aa40d981b2 0x28344c382068607 0x1b540d1895c840f) (w 0x271411083050d82 0x38c1038789065a 0x259433885a50cd6 0x1a44262893b0cda)))) (q (q (q (w 0x192c4d8870f108a 0x5e46da41a385ba 0x7de0fd81f6867b 0x2ffc2f2854d1b71) (w 0xe960008cfe86ab 0x28c21d4c00511fd 0x16fa1dfca0d13be 0xb7c3468c570782)) (q (w 0x10a65e88a0687a3 0x3bb2215c24f0acd 0x82431e44558ffa 0x20bc72242098826) (w 0xb9c26286fc8827 0x116608b88e688af 0x3621d84390019 0x11aa02dc05b1559))) (q (q (w 0xdcc4c1880314be 0x50a21cc5010bc6 0xa3221dc5171376 0x1d04506813f0046) (w 0x11be00e88b48047 0x333c45a44759152 0x12241ec4477863e 0x229223ec6d51a7e)) (q (w 0x22dc139847d0be6 0x22a436a86c10cd6 0x22d418f847708de 0x21541ff8cac88ef) (w 0x122e36a8cb688fb 0x118c1e3800d08b9 0x8de11b88b4878f 0x4b224dc40d189d)))))))) (q (q (q (q (q (w 0x50c39e82890182 0x39bc6e083071102 0x270c524884b1406 0x228445782ff0356) (w 0x8dc4538ae1113e 0x22d400288ad0bc2 0x187444a40c190c6 0x81c40383330512)) (q (w 0x212c42687910e1e 0x14241b98acd10a6 0x26c217fc5e10cda 0xba40ef826d1b82) (w 0x9cc07180c105fe 0x22844578863113a 0x8dc4538ae1113e 0x22d400288ad0bc2))) (q (q (w 0xc241bb80728183 0xccc5c1861d0aba 0x261c1038807065a 0x214c425884d0f22) (w 0xa24136864f0bc2 0x81c4028aa280e7 0x2b8444f8005115a 0x77e45a8237114e)) (q (w 0x16dc039888109a1 0xa2432781df0b72 0x144422288a1115e 0x8dc45382ff027a) (w 0x144568ae1113e 0x21144624073916a 0xba6336870f1b82 0xc240ef88811b09)))) (q (q (q (w 0x2924327826d1096 0xbfc03982890dfa 0x1445685e105d2 0x2b8444f8237114e) (w 0x1ce45788a1116a 0xd242a98e0d1155 0x118c13f82910cb6 0x18543428ae108ba)) (q (w 0xffc45a848909ce 0x77c06b807283bf 0x1445685e104e6 0x30427381790a56) (w 0x1ce44e88b50912 0x31fa060c2731169 0x10642c486211ad2 0xc146c2817b012a))) (q (q (w 0x3944358888110aa 0x26a44128d4d15de 0x211441c88410f22 0x139c34683dd10c6) (w 0x227c45084ad0ada 0x19b411b88a715c2 0x22d400288ad0bc2 0x346c23e861e83bf)) (q (w 0x21144208791104a 0x14241848d850d16 0x2b3472886b11102 0x229c570889f1142) (w 0x17843368489046e 0x77c45a8005115a 0xa460398579113a 0x266406b83c70a55))))) (q (q (q (w 0x193c42a828902f6 0x201c4128aa31a16 0x77c148884d109e 0x15e444e80c105d2) (w 0x228445785e100e6 0x2b8444f8005115a 0x22d42448237114e 0xe54465873880e7)) (q (w 0x116c22e834901ae 0x2154516800d06da 0x14a40bd83ff083a 0x144568d870a5a) (w 0x1b8c2448237114e 0x1bf458640c1916a 0x2c320efc8b5048e 0x5ec42a81df01c6))) (q (q (w 0x139c20b88630a62 0x1b8c06084ad0ada 0x22d424480731166 0x22d4570889f02ee) (w 0x1a4688839880e7 0xffc42a8d4d06da 0x14b429488b302f6 0x227c00288ad0182)) (w 0x1b4411b88a715c2 0x1224288816b0af2 0x1cc45c8be710c6 0x1df916a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,2040039),(4,4686035996357056512053),(5,4169419077553211621384),(6,117112150016204),(8,163),(9,6198754577695990382612),(10,1139534965237276850),(11,14631420108),(12,1139532216055480348),(13,139103723774005),(14,138555176583265),(15,102770058244427991660699653),(17,126032730542820661523546117),(18,762601289780525077914945159174),(19,12101532525199028715525),(21,557138307605708099267899605137),(23,77682671213039733154390149),(29,68009973501131130399760517),(30,9445746396616224645265),(31,59243416400319521383055493),(34,6752283039184582787217),(36,18790801415),(39,4564059679002385921409140938383492),(40,66498779238544706290983046),(42,631424683969674035135299379285),(45,896320791733747847),(46,5192923313018056930514794256171016),(50,9408979020803512483997),(55,4564027490444969504405700803174532),(57,1013427025422049405),(58,1207024624592855044),(61,71334740884036637108084869),(65,1126020867820282043),(67,11807303351597028188189),(68,6491044560912472950663652927741960),(69,1148557009374953524),(77,792374722761754633654877200413),(78,7600779218981177393286),(80,15938549880221713530900),(82,20771378191899166632398626289141383188),(85,8782595357054174513948396852846612),(87,633901773527669425848832401568),(91,837769598262722613),(95,1531274456545288211),(96,1085491220020109480),(97,1085491219281543184),(98,702643465285042229),(100,75567051073757820926812247),(101,954845044417790005),(102,7084401006900166230069),(103,5172588922933320084013672874475682),(104,100067571884085),(105,15638257893),(106,37783101282034714921148469),(108,51682885214227),(111,136905304703040),(114,92369446412309),(120,125905424130100),(121,105565331456053),(123,1026915284114505781),(124,77380144848956864352264368),(126,126458535805143),(127,1135012671898484789),(128,9298023808194401632309),(129,139100905775156),(140,118209782145156),(141,69520577224711166858862737),(143,16711942240),(145,1261100264304328724),(149,122113314206249757130080309),(156,1032519370215032420592121315381),(163,855770250930725006),(164,117110270566547),(165,7084306397767517511733),(166,116559507660869),(168,1139514621251829812),(169,66800826099900788803485832),(170,9408979020804116422708),(171,9335174015816043831444),(173,468418346409426952),(175,13023910279977951084612),(177,1148557009912299682),(181,9187523502579437781088),(183,864795044049289269),(187,1121488674581127229),(190,42540427859498684541034905750920675381),(193,77380403053827703918821461),(194,161631296610310),(195,75264487464824116597014596),(196,1139536064345866327),(197,53171695977222787670108087562583679029),(198,8560329705974398378119),(199,9408884439714383716527),(200,1148554810352066750),(204,1315106069726666756),(207,702644564997996597),(209,74958013056127568376668189),(210,968379484276449333),(211,38085332759438776219418673),(212,4686035992510108016669),(213,15790975927630359339028),(214,153935184896017),(215,5111711971772292256281481385705525),(216,7261734044958062171336303631417414),(217,58658757074719537222296114013885497348),(218,1540300897656692758),(220,21103786607844569405602923342847189012),(224,8892375605649576943782),(225,436900846270316561),(226,1387155418836852789),(227,1035923583082487942),(228,126456656355462),(229,4612194980716322758709),(230,76472675441733133644497041),(231,4612235510913610252317),(238,122113314269304002955452469),(239,1013430876732981373),(240,8302025743848334139537),(241,4649056922773817245740),(244,633898146676441616215547707565),(245,1135044009724805217),(246,311994441502579288907440308268),(248,4169428084752600719382),(249,102266259734690),(251,13134550210374361554989),(254,1315106070867517444),(255,122113314269304002955452476),(258,126458401448087),(259,126035128867268016761905172),(260,5192928284428313665725987443679394),(261,9335178533710866424028),(262,633898146196763218805140029600),(263,564565947767651412423493058613),(264,75262716644986069768175701),(265,1134999475543613501),(268,130302598029444),(271,13208337187766832341039),(273,940931148571600694065830043708),(274,13208337187768711503919),(275,2555893128923655251886275052093448),(276,1216014784571498502),(277,1720444885033271343),(278,986392782737481878),(279,15503581351),(280,963856087936049173),(282,8560329707621518287023),(283,14430150824),(284,115465033918169381509677135),(285,76775645027646455489872070),(286,9335174029560744943764),(299,1135012670489198653),(300,4259615213975983427414382317690649456322920492),(303,1153061708447400155),(304,1153061709051461851),(307,6653432572926306143540192748372038),(308,8855193829943884390487),(312,812187197062890234389511913540),(313,16711606324),(314,1148557009912037485),(315,4868323061667661521313334088073349),(317,896320790189949063),(318,626472924366137529570195841077),(319,5111761502976050173704969630416949),(320,38386863053418398359134228),(321,125355600781417),(327,15384967400829044949012),(329,100616589467734),(330,9187455935386055524416),(331,8301967175058919096456),(333,38386973864497126689980463),(334,2398355985198288879636),(335,139103053717710),(338,76171182027701718755057717),(339,38387195225429858555772988),(340,14647975838708488388629),(343,37782510954696409709330492),(344,14020390255875379257397),(345,9408961002007292469438),(346,85771907293237),(347,6308945927),(348,5172586446448372684998147017162884),(351,155039394127890),(352,121510330744989),(353,77380144830940816575168676),(355,5192928284428276736202994618130623),(356,279808000370424893023302664236),(357,4686036004053637832752),(358,7708078290577981264771435391787028),(359,124258908332187),(363,1139547610023682264),(368,1441220604597739537),(372,420610109544294034534921802653665629536309),(373,8080633274370245238932),(374,14497276051),(375,980554901272097694702830632989),(376,38388006841633956014825492),(377,34156213174242234870497328),(378,756683909819277361),(379,1130522268021588116),(380,71947041417684724374874362289043546165),(382,9408965478115571941487),(384,5172628539734697010121259195965572),(385,4612122919273859915805),(389,1139547610493493464),(390,11806997171149904289852),(391,9408879933364500881543),(392,1022608598670481767612419940439),(395,1148522920622260386),(398,14020088513048594620445),(401,1842008532686258180),(407,262470492037476332792856092678),(410,77380661375795979873607830),(411,34156213151735781605679149),(413,39881403960467203845051134557560144017),(414,1153054010859167901),(415,138554573168781),(416,1581224),(417,1040457421293019302),(418,7969961802832651796612),(419,139104865665236),(422,139102919499933),(425,77380144799408472894800032),(426,9335137992516717682876),(427,1139547060267884750),(428,812186592599971418776158175302),(431,871612556682508328791997849678),(433,116561924366468),(434,125358017388676),(439,64987622045089563243847813),(442,1116978473857425461),(444,140204511453359),(446,5152326320067548934869958744195207),(449,72846599139315178533879943),(450,594278926303732231058777817224),(451,126457663250566),(452,841883855432555732500256227381),(453,508963937195294737),(461,63144820480370397701593158669165928508),(464,15053020595190753755202),(466,8322211925),(468,15503720512),(470,1892520),(471,1153060607929049304),(472,1376358),(474,812186592599971418775486529540),(476,15238334720356054188119),(477,170158797820741757707687475590031625846792),(479,15384998935372755279892),(481,117108525670452),(482,15827815377532200001548),(486,9445818456959310078097),(487,71335183677961896652873934),(488,7708216907519667890909367100678188),(490,633901773564549399349078327456),(491,9445872513900143747292),(492,5192928280801241000419129019523240),(495,1139543211977146573),(499,633902378470253114877692625053),(500,1148557009844887648),(502,1860056472676393039),(503,128452427041132916653998094),(506,7637744768020833730696),(508,563003285842878534),(510,8301741980784033669262),(514,34156213156237184156172336),(517,111225344864159682825822285),(521,6896281739058409687844817270259716),(522,20771459326487225480858085001590751248),(531,435612607086797223265232412330160902545428),(532,4259921471595942850919671708045275787168170028),(533,34156213156237182209867793),(535,3992279858616762383393142519677769382013452292),(536,382498151756759435198178190410558715895828),(540,124825760307802113252712527),(541,29319919527904767895617556),(544,6936846558870360446474261157658633),(545,193520556761167),(552,2040001),(553,563003286044237884),(554,15680200893645992788004),(555,15385147560757058314260),(556,16644759703),(563,555404300916011507175164883964768922746946),(564,8458398706495535807934371929292853),(566,1139531116745236676),(567,16912810081),(569,1720444882952634419),(570,16913268904),(571,1148550408412921885),(574,8302025743845850488848),(581,1148550411231813822),(588,1616849447609221125),(589,4685981961959768834110),(590,1720444885033402462),(591,124826092304153396034289690),(593,72846304058987637320040653),(616,2150173130585465956269840052797468),(636,1135030266232430748),(646,311992929976338370547801489474),(647,311992929939422362203222278210),(650,1585336894333091919),(658,633900262407274882162256085149),(666,1071983716048068679),(670,15436906723),(673,9445746396615620690065),(677,125358352932996),(687,59487334344221021694586083048166318178),(691,34156213156237182209867824),(693,292766964349321236),(694,1013431426489106600),(699,614090803816416130059610931383),(701,13134644792563942072388),(708,1013423728363749521),(718,1540298698364862486),(721,1315106069726666765),(724,37480722248663321169739820),(725,1130507972356915350),(729,1657456611449176161),(733,4612235513112969232461),(736,3468379732013882720276),(748,1080994217999302828),(749,20605184100367327650158143197099343900),(754,1139534415213011077),(756,1153045214430625949),(757,8264961068879242076213),(763,314470321470415540720478142508),(774,75869282695318311920132302),(775,1080995317645164718),(776,1144046262788145326),(777,1144045712428351662),(779,1139543211977179281),(780,67133762608537995128238390456628027445),(781,8560320698775009263749),(791,11400650854581838192669),(794,4612077878327770497053),(796,1139543211976663185),(809,140204713058487),(833,38387564200843729392771080),(842,419246653542222150748269365000684769017862),(845,6752283039184784113806),(849,51682885140499),(855,1387141674538803220),(863,7139717697535322645810782765695020),(875,1148557008301686946),(880,15089945617330784911409),(891,972895731307806868),(892,1769950938648330244),(893,8707709976289488240677),(894,15385147558008749203476),(895,1031444175731146949),(896,1823994134176776196),(897,1148557008301211805),(898,11807303351597028188180),(900,1144031964371361887),(901,1783483730447679532),(902,270245118055989268),(903,3547445),(904,1126024165952250003),(905,17047691390),(907,3318029),(910,3481873),(911,3547409),(912,33853833920188962826453008),(913,1769972931565568044),(914,3252503),(915,3173137230899041058820),(916,10293760624173689438274),(919,13023964316573926596628),(921,3514649),(922,3547417),(923,53332153065494),(924,18790645777),(925,270245117116448776),(926,3318043),(927,12214992905),(928,3416349),(930,468418346409443336),(931,3547421),(932,14352044320389790793794),(933,3252517),(937,107),(939,3350823),(942,1139529467276009619),(943,14942340130748496445506),(944,1819512527466643500),(945,1842030525603495980),(946,572019281996005463),(947,2039915),(949,9445872500154570547360),(950,3187007),(952,17114710203),(953,16913473660),(956,13208440776058035019863),(957,3252549),(968,3547457),(969,3285317),(971,3318085),(972,3318087),(973,3318109),(978,3023177),(979,3481929),(980,3514697),(984,72845455256526777952116878),(985,131956831748201),(986,2039872),(987,51177427936563469212387987540404125700),(988,136354073264332),(989,77380587498748243787415740),(990,193520556679197),(991,107607384921959781234384973),(993,436899746758705172),(994,12101573076292473503812),(1000,3449175),(1002,3514711),(1004,153948272066582),(1007,77380587629366377950445736),(1010,20771337599841348607198328976205774877),(1015,8449599696438547423365),(1016,76473819383094722090934476),(1018,9445818456959310561487),(1020,123709488275654),(1021,3449189),(1022,3481957),(1024,841830662511993713534555160596),(1025,3383655),(1027,3449191),(1028,3481959),(1032,277331515939669825596911108140),(1034,124826276857169123924820030),(1036,1153061709319208988),(1037,1153060608063275196),(1042,3481969),(1043,4612194980717128286244),(1046,47193029724323313617874886896212115460),(1048,1531279404817883165),(1049,1139534415213011092),(1053,16711491636),(1054,1265562078530797588),(1059,2515281262251981731506388558430236),(1060,414377899525832712),(1074,15384967400829514850324),(1077,140754603188414),(1078,8412634140247971733645),(1080,1842008535035191302),(1081,1010265461698437987236542169117),(1086,1117016417478811854),(1091,1720444883154198590),(1092,4612194980717128286268),(1095,1445725307562344510),(1105,1069618581506773910340428619824),(1112,1044961022799651021),(1119,139102919516317),(1120,96725429056286703745384493),(1121,1148557009375166637),(1122,14020088513050473570349),(1123,137453652058269),(1124,262472306053458114634320543810),(1125,2695449),(1126,123706333732873),(1127,140202431127709),(1130,3023129),(1137,572019281996030039),(1142,307042076661112988414421516332),(1146,4686035991410395021341),(1147,72544035543912610829885504),(1149,1720444884026376251),(1152,1040435979809603719),(1155,21103786607845173868544266300253806654),(1156,1585336894333083677),(1158,8486475169637500305542),(1161,136349240836228),(1169,727940178971597778626527027205),(1184,6247229771624791176886891294375942),(1195,140204712927422),(1204,1540287703718486098),(1206,626473226892776360596723966005),(1207,1035948325315731662),(1208,1720444885033271358),(1209,188022797295635),(1210,14021056788619625930829),(1211,3416421),(1212,279807698323500494243930701892),(1213,8080633258976881049740),(1214,423386198426435604),(1217,3383639),(1218,4169428084752600719427),(1219,3416445),(1220,563012082338471996),(1223,1071984270166614182),(1224,77380587593332631518183569),(1225,9445881502405955821775),(1226,1585336894333083733),(1227,124825428261902437403082761),(1228,8302025743848468381841),(1229,15237506058024617959431),(1230,15237582624166085582910),(1231,7084252354570109820981),(1232,1130524467246309524),(1233,10884840047670129213446),(1235,51177428023221085793878941840464576518),(1236,3383679),(1237,8486470663288825241747),(1238,3121521),(1239,314474553079800153585719410768),(1240,1387177408264028189),(1241,1387154319325175837),(1242,981885336094474395),(1243,1148557009912430812),(1244,13208364209916567396422),(1248,27807507699143586152136724),(1249,563012082002829357),(1250,1441220604597764125),(1251,1387199400644091954),(1252,1860038328989663254),(1253,3137889),(1254,210562987049040),(1256,9445881516150924607650),(1257,1148557009912398040),(1259,140204511707319),(1260,176478126587984),(1261,9335137996365679403184),(1262,8265136760400524206236),(1263,3416405),(1264,122113314269300151913250860),(1266,3514721),(1267,8781695141208057888974),(1268,2629941),(1269,3449173),(1270,77380587431177754084917405),(1271,14943123743886230568966),(1272,5679337152260212272467214726217734),(1274,1720444885033402430),(1275,228702781145136),(1276,1148557009912430780),(1278,314474553079777631736741462064),(1279,945882303675396962261567692846),(1280,9445872508951536042172),(1281,3514653),(1282,37783101295547713229266992),(1283,262470492037476332793191841836),(1286,3416373),(1287,9445872508949925167261),(1288,111225861386506744799698991),(1289,2793781),(1291,1148550411231920273),(1294,4685968442362645954608),(1295,3579082728199984545812),(1296,3514709),(1297,53332488126481),(1299,4686022496006085288030),(1300,1139531666702352538),(1305,1376320),(1306,106691540967682999782490121),(1312,37783433282875301464145940),(1313,1445688469291941908),(1314,1013428127954239645),(1316,4686035995257544884284),(1317,118761685950614),(1318,153935184723973),(1319,70126220964835477874401430),(1321,153937332576278),(1322,257522661627212913174079209538),(1323,118761685925911),(1324,140754603188392),(1326,140204713124023),(1330,3449161),(1332,3837359667078345834504),(1333,3837359668177857462280),(1334,140754603188462),(1335,1139532216055480488),(1336,1909596069181636702),(1339,124825649627337670324174870),(1340,1531292598621872157),(1341,4612235510914550038588),(1342,4612235510914415722556),(1344,11990861078954968186946),(1346,680100723706855432),(1347,12101573076290661130248),(1348,9408979020254428274894),(1349,9335097462319832735908),(1350,153933171556359),(1351,1139514621251829917),(1354,1017933926738911415),(1357,1391667815899611156),(1358,819740900598718549),(1359,3579091739247999860806),(1360,8892267488468502978696),(1361,13208440776058034995287),(1362,16711680064),(1363,436899746758688776),(1364,77380403053827703919247505),(1365,1711437685778513980),(1367,13134568226422474448981),(1368,4612172460519632535612),(1369,3579091739246523301948),(1372,117661570228358),(1374,16711598144),(1375,77380144848943670346965168),(1376,1080989267109322861),(1378,2398355985748044693524),(1379,193521630584924),(1382,14093884496544566927454),(1388,7748194942241286616875219410231340),(1389,314470019275912684102266372134),(1390,4612235516959917588540),(1391,4612235516959917514800),(1392,16711688360),(1393,1044962122512515238),(1395,14020088513050473668653),(1397,139102583947432),(1398,1531279404817883156),(1399,115464222261428487545389103),(1400,837764099563708551),(1401,3023201),(1402,563000536660975669),(1403,9408965514403549601926),(1405,136352328237109),(1407,1787965337157812228),(1408,911158024905821670478988050469),(1409,27917451272),(1412,55314776489015142755049622),(1414,16711483444),(1415,1711436586065436741),(1417,1873554624960036872),(1419,125356540076101),(1420,18790916101),(1423,3449113),(1427,1607853794636169276),(1428,8449599695888791535749),(1429,14610298737421724516418),(1430,3837386691425694507076),(1433,1035947775090065607),(1434,1387155418031472676),(1436,1148538865957093533),(1437,292768064666238984),(1438,4169401060405453291540),(1439,8302016732800855900305),(1440,77077876473536314042744989),(1441,32644834507279763107266628),(1442,12101573075742046683204),(1443,120411020517574),(1444,1117010917370028164),(1445,9445818456959042052256),(1446,7464560636522284730386103480942672),(1447,567044850418962585529831628948),(1448,9408884439714182652111),(1449,15237479035876493942822),(1450,1148550411634614491),(1451,123709488275606),(1452,77380587539282836839481501),(1453,945894393560867997995703713862),(1456,596757225156310956348273868950),(1458,9445746394416664912029),(1460,14020088513050473963580),(1461,9445881516147703382178),(1462,7932987261437885997188),(1463,626472622134718654160500687036),(1464,9445872513900143747260),(1465,314474553079800153584981114928),(1466,8560320698771720708229),(1468,1477242807164370961),(1469,118211594469559),(1471,13208364209916567281702),(1472,855780147206471825),(1473,14020097521898996146236),(1474,13208364209916567396390),(1475,927853683961716870),(1476,72846082459336082153635976),(1477,1711436584253612092),(1480,193520556744781),(1481,136351656190005),(1482,631424986754742951079100997794),(1483,1130533264211607716),(1484,136355549839465),(1485,1153061704017739938),(1486,1711436584052031547),(1487,136353871487108),(1488,202864257892400),(1489,841883855432555732500256227348),(1490,544758604907153010367893471240),(1491,307042983687519092713074475052),(1492,307042983687519092713074475057),(1493,120411020517526),(1494,140204713058511),(1495,140754603188407),(1496,140204713058494),(1497,14020966716625669070893),(1499,13208337187768711176199),(1500,108210667240147478123126831),(1501,108211847831768195333365839),(1503,13134568226422474448964),(1504,139102583947446),(1507,136903426236500),(1508,277318517883936931955645480969),(1509,990910129817288852),(1510,175934544551998),(1513,1441221708136063035),(1516,1477237858892283921),(1517,990910129816895557),(1518,3837359668177185939464),(1519,14094897809208564785231),(1520,968378385771675814),(1521,623989487689483388551901184148),(1522,1121522765482598606),(1523,1148554809278374045),(1524,8892262985418631422092),(1525,1085494518219399313),(1526,2271899778577775274351287710793772),(1528,9150557956291043975300),(1529,118211795796118),(1530,292768064666255380),(1531,1139547059999326365),(1532,76473265944715673285705885),(1534,3800421128089433776150),(1538,124826276857169123925016614),(1540,8412688192243149996164),(1543,4686035998008136097852),(1547,9445881514501724758214),(1548,1153061708514033826),(1549,122408425186410819356295234),(1550,119688342092277903713206338),(1551,1121517267924459668),(1552,9408961006405808742613),(1553,9408965495159814340742),(1554,1080987069898653895),(1555,1585335794821480477),(1556,118211594076231),(1557,436900846270316552),(1558,8560329699925943435414),(1559,1135007168165814357),(1561,9445881521099331387598),(1562,9445881522748598829262),(1563,1013428677172764817),(1564,218257487446025),(1566,1148557009375371469),(1567,7674638264415596716172),(1568,140204713058479),(1569,6493974569610130817159),(1570,1148554810352271576),(1572,1531292598487629853),(1575,4685968444013859700798),(1576,108210962388052657274740804),(1577,1121528813736173783),(1579,14020088513050138124341),(1580,131407076188294),(1582,193520556818449),(1583,7708197100478707247403394881036341),(1585,1477237858623922246),(1587,12544168821173281521669),(1588,2535581006341135292622127065735221),(1591,2211045119104011747347490360803356),(1592,1612350795918622799),(1593,34156213156237184021954608),(1595,1153045214162165920),(1597,8302025743848334164113),(1599,100616589467780),(1601,1540287703718486038),(1602,14093884491595489370191),(1603,9408807865323961450646),(1604,9150648037628500541540),(1605,8486488680436113522822),(1607,4685981958110806671377),(1608,628949710696188990089914540102),(1609,76775645027646455489609894),(1610,2150175605558518093897895155974188),(1611,1477242807164387345),(1612,9445872513899338244253),(1613,1126026915805282482),(1614,990910679573217413),(1618,1531274456545263635),(1619,140754603090095),(1621,12138466567739165966416),(1623,77078356138405333248000157),(1624,126457864577158),(1625,932349588215693462),(1626,32038969451239472898392073),(1628,11363577191111095369757),(1629,1130529964804464845),(1630,76473782525628771802038429),(1632,1950091627557437460),(1633,2031680),(1634,2031809),(1635,9445746394416597434513),(1636,136903627808918),(1637,391858252255772692),(1638,932349587208978577),(1639,140204713124030),(1640,2576128492272046993798201755557932),(1641,1040450275608510671),(1642,572019281995890755),(1645,238048629997616),(1646,8449622214436684669076),(1647,1153045214162190481),(1648,118761685926023),(1649,77380661308242536896782496),(1650,136903627808903),(1651,127008023134343),(1652,1121528813937500375),(1653,9335137996365948010660),(1655,972895731106242695),(1656,1126023616599310493),(1657,9408960997608910422173),(1658,9798992004),(1659,18790662161),(1660,118211594543239),(1661,138003206561927),(1663,2064508),(1664,9445872495206566863053),(1665,140754602909886),(1669,13577312605488242237457),(1672,2695489),(1673,72845344589573134576918664),(1674,8301958157414907936913),(1675,9445746396066469290144),(1676,1148536114761842854),(1677,1441214007528095761),(1679,7932924204995788906641),(1680,1121520016703504582),(1681,762659319474267695125717221380),(1682,5192923327529852774867304614961302),(1683,1148557009039925468),(1684,14020088513048997437500),(1687,487303126926414804873430394193598350737452),(1688,1148533915738488982),(1689,1441220604597878837),(1690,15053034108739421585474),(1692,1824004582758588422),(1694,9408924972660920205478),(1695,1153058409375604949),(1697,8302025743299115630788),(1699,123314344747336099095494722),(1701,140203705950331),(1702,11806479219254303629329),(1703,1153061709319733410),(1704,1769950940997263366),(1705,37783101264017565485015076),(1707,4169432588352093732872),(1708,13134550210374361849892),(1709,3837359668178327298056),(1712,8560320698774942154901),(1715,193520556802065),(1717,193522435891277),(1718,1585335794821365789),(1721,1130524467044843668),(1722,1076479072627450006),(1724,4649056922773817270316),(1725,9224227824150620070045),(1726,15436669071),(1728,116561924366501),(1729,9445872508950931800237),(1731,9187564039927376838863),(1732,140204713033953),(1734,77077359874610465344946338),(1736,1153060606586691772),(1737,71334445664062866655125668),(1738,13023838211936405069853),(1739,188022327394323),(1740,188023401275411),(1743,1612349146651205719),(1744,1148557008368713906),(1746,1540287703248683030),(1747,4685981958110806810641),(1751,140204511649967),(1752,140204713124078),(1755,13577312602188096593959),(1756,1139534415213011140),(1757,500916249433740747871160036878566971506754),(1758,38387896287281850679541840),(1759,148380726276937133354443399985792811409452),(1762,2576128491667288936085707345477676),(1764,140204712927415),(1765,986392782737481870),(1766,1022438075987951764),(1767,76473450412173454421926028),(1768,1139547611097530584),(1769,14020097521897586565173),(1770,12876304794493026664514),(1771,117108525670534),(1772,108206830817283553666850899),(1773,3911029531088892821543),(1774,3910970977696532979718),(1775,9187446939736102576260),(1777,13577312605488242499632),(1778,77380587593326032367927453),(1779,7674638256168252833927),(1780,1121517267924459682),(1784,116558701961237),(1785,562997787881807901),(1789,8560329705974398263431),(1790,119687567288493311217205314),(1792,1148557009375428770),(1794,14093884498193834369086),(1796,126035128867289459990233148),(1797,13208364209916567281715),(1799,1144046262788145343),(1801,9445746392767397101725),(1805,115457101795693092269465647),(1806,886430358055547203040211435623),(1807,124832438029156795909070918),(1808,15089914069593136472110),(1809,15237582618667923464254),(1810,563003285440045109),(1812,1387207095547764772),(1813,126457663250599),(1816,77078245453459831821435030),(1817,8781695141208057848015),(1818,1878047778421571637),(1820,292766964349304840),(1822,314473646385412919117069566022),(1823,71335183677954199131553924),(1829,14093884496543895789647),(1830,1878056575655444533),(1832,1720444884026400827),(1835,1842020080779714564),(1836,1711436585125765173),(1838,14093884498193834369118),(1839,11806425149670295044141),(1840,13577312605488242360365),(1843,193528878473313),(1845,1477237858758156356),(1846,123709488275639),(1847,14905541226988472623148),(1852,479138676634410564464328488649847200038956),(1853,13208422760010325221414),(1855,111225344837124888237309997),(1860,1012738319093439253098075930628),(1862,1531279404482338836),(1863,1148550411634614455),(1864,14020088513049668362285),(1866,140200551743650),(1870,111225344855152482161532945),(1876,1153061709319766112),(1877,1022421581300023446),(1881,7305658333200229924999),(1882,9335174030110769184956),(1883,837764099563724943),(1885,13429788191944442880044),(1886,119688268305299409180672066),(1890,1148557008704381103),(1896,119860593524904),(1897,111225344864159681416372293),(1900,108209708009455645025157143),(1901,14020088505352482988085),(1904,14905446628856040955950),(1907,9335137996365947764900),(1910,13134550211474074664996),(1917,105015642783906),(1935,9445818456959310487712),(1937,111225861386506744799559727),(1940,136351724003460),(1948,12282306612),(1950,16644177929),(1951,8892375605650314879142),(1953,1117016417277452433),(1968,1441214007528112175),(1971,1148554809748234456),(1978,1148557008704381135),(1982,2535563671855448907461402672087084),(1987,508942496047464465),(1988,9150233641033048490004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2601279 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c532836d192d 0x227c00288ad1a9a 0x8dc45388b515c2 0x2272123c8550af2) (w 0x5ec12388b307b2 0x1224288816b0da2 0x22d445c8be710c6 0x22cc20c82468523)) (q (w 0x15b414883530a62 0x1b445f3886303be 0x144403988b902d6 0x22e2039c8b50912) (w 0x3b4464783f31b62 0x5ec68082f510aa 0x30429685291166 0x1dcc36d84e505ae))) (q (q (w 0x227c00288ad00e6 0x122411b88a715c2 0x1b1c52c4073916a 0x22d403988a9003a) (w 0xc1404a81728183 0x2acc082812910aa 0x12b4537843b1446 0x1f7c07182dd0b82)) (q (w 0x227445986d904e6 0x14456818911c6 0x2b8444f801d114e 0x30438488b9116a) (w 0x30603988a9046e 0x22b20c4c7df0311 0x58c45c800511c6 0x74060886309e6)))) (q (q (q (w 0x8dc45388b510fe 0x22ca0efc0731152 0x8dc45381df0312 0x74060886309e6) (w 0x62645a80731152 0x22e40c486d904d1 0x30443184f302c6 0x21fc03988a9003a)) (q (w 0x229c45a8005115a 0x32c45a34073846e 0xac2958ed1022a 0x121c0bf8999186e) (w 0x342c45388b510aa 0x18542ad87b30eca 0x22a442788250bc2 0x2aac2658863097a))) (q (q (w 0x229472e884b130e 0x227c45a817700e6 0x934202402b8682 0x121c6ee88a9081a) (w 0x30145ad855f009a 0x394445a88af1006 0xc241828acd0c8e 0x178435a889d022e)) (q (w 0x80431040c1914e 0x5de16d824d050e 0xc9c2268ebb0c41 0x348c144828b0052) (w 0x205c3a580eb02ee 0x207c0bb87630e16 0x9cc060876f0f82 0x192c3248309113a))))) (q (q (q (q (w 0x22bc56686b51ca2 0x22941d288b50bc2 0x10346db402980e6 0x1342438ddd1152) (w 0x19d473d855d0abe 0x229c2f088af0c8e 0x71c3328cee809b 0x1a9c35486570b56)) (q (w 0x9242d7832b05a6 0x30610e83091422 0x3ac59a8c671a45 0x1934327870b0e96) (w 0x14fc457855f0313 0x1cc45283a5114e 0x289c45441c784e6 0x77e45388b5090e))) (q (q (w 0x3040ef81c5038d 0x17842ad8273009a 0x1c3c3c888a7116a 0x201c42589df10a6) (w 0xa44278825109a 0xe9445b8341113e 0x14fc0158073114a 0x22941d28292809b)) (q (w 0x376c2ae40c180e6 0x62413941c795b6 0x277c429870f116a 0x213440381c71096) (w 0x22bc2f0853f0052 0x9ca0c4c073114a 0x22d403988a5038a 0x71c7b08188838f)))) (q (q (q (w 0x1e44060804d060a 0x227c01488530e1e 0x13629f802b0682 0x80c13980eb0519) (w 0x13412686210402 0x214c38788b50bc2 0x227c014884f104a 0xac03988a50682)) (q (w 0x18543d9889d0a7e 0x1b643ef402b8ab6 0x21fc17d8044809b 0x7ac45440c1916e) (w 0x10b44b4418998a6 0x22d40268189114e 0x22cc03988a50fa2 0x30c31d41c78056))) (q (q (w 0x315c7be85af05c2 0x22a437182730296 0x164400e85df0bda 0x19b424e889d060e) (w 0xe941158971116a 0x228445788a715d6 0x30e1928073114a 0x213406181891169)) (q (w 0x22cc0e3878b107e 0x13445a40c38056 0x28cc01588b30186 0x22d40b1801c8057) (w 0xac45c887f0187 0x71e43f86d68297 0x264c6198cbb1da1 0x314c243825f0a52)))))) (q (q (q (q (q (w 0x7ae2ad88b503bf 0x22e40f586d11169 0x7ae0a588a90056 0x38d2115c0eb0e71) (w 0x261c16f80eb059a 0x91e02a889c846f 0x1f3c4ef8c4910c6 0x10b445a836d08d6)) (q (w 0x71c45b81eb114e 0xac45c814b1152 0x33c2015c073114a 0xec20a5c67d087a) (w 0x4dc514402b8056 0x100c30f4137887a 0x9cc16d82f2838f 0x7ae570889f049a))) (q (q (w 0x27940f58b91140d 0x2284457861f1052 0x1cc452840d0afe 0x34e41df827283d7) (w 0x31cc3f48371064e 0xd2c5638187120e 0x1d843b185a91a8e 0x15fc30a88a1115e)) (q (w 0x1cc452840d0bc2 0x2b8444f801d0d0a 0x80c5d08de2830f 0x227c0f58187049a) (w 0x22b42f0857f15c2 0x141445a8187913a 0x121c4b741eb89fe 0xc1470e889c8407)))) (q (q (q (w 0x1784401881504d3 0x21540bd8c7a850f 0x3b44143881f1a16 0x15fc1ee83e50406) (w 0x227c24388ad0bc2 0x266459f428795c2 0x142c0bd84930a56 0x1c8c3f188a908ca)) (q (w 0x189430f885503f6 0x22a424388af1a16 0x1a92148cae1113e 0x22dc33586db179a) (w 0x227c2f08e050d62 0x26a4415879115c2 0x207c4018269103e 0xa42134c4870bc2))) (q (q (w 0xa1c1348d0b08fa 0x22d45708487113e 0xac29f81eb1152 0xeb445685e10afe) (w 0x1b6c12b832c83d7 0x227c295852902fe 0x80c768428795c2 0x2154143841f0832)) (q (w 0x2b84243889f1a16 0x213c3c88825116a 0x17842bf88fb10a6 0xc1c5194287915a) (w 0x2e446dd4287850e 0x213c428882513ca 0x7444f86851ca2 0x13fc28288b515c2))))) (q (q (q (q (w 0x228414388a9081a 0x17842bf8073114a 0x9242b34287915a 0x15fc570889f0612) (w 0x22b445a82918bc2 0x342c23e86248527 0x121c44f82690492 0x17842bf88b515c2)) (q (w 0x7ac14988a9115a 0xac1d6853f050e 0x13602681888057 0x11e42948cbb1665) (w 0x13445a41898cae 0x22e2015c02b1166 0x13643f802b0186 0x22e41d686d103bd))) (q (q (w 0x22d402688a90056 0x1e4442182228057 0x29e426580a11442 0x22bc43180e504ae) (w 0x227c03988a5074a 0x229445386ab048e 0x22d400e88a915c2 0x136039802b15d6)) (q (w 0x30e42a82f5191d 0x4cc03e804f02b9 0xd8c63f8ed1008a 0xbc4cc833b03c2) (w 0x1cc43f852d0a56 0x227c061866502f2 0x185400288ad15c2 0x22a4453804d1172)))) (q (q (q (w 0x1cc0158aeb003a 0x1bc0ac402f916a 0x114099807d02ba 0x106463f83631da2) (w 0xbc297803b083e 0x14456887f0186 0x22e40bc8ae1113e 0x2bac00e88a9009a)) (q (w 0x1cc01588a7116a 0x1cb45068236805f 0xf3413988550456 0xbc45985910dc6) (w 0x227c45283a5113a 0x22d400e88a915c2 0xac453807315d6 0x20fc4f58a78805f))) (q (q (w 0x218c12b84cb0d1a 0x13445c866d005e 0x2bac1d288b515c2 0x1cc452802b114e) (w 0xbe6f983a48057 0x97c63b8ce31da1 0xee24380050da2 0x48c026c8d51a15)) (q (w 0x11fc663810510aa 0x2b8444f8b331da2 0xec45c85e10f66 0x14c44598005115a) (w 0x80a027c48718ee 0x3762037c0050756 0xc7447a88391006 0x1b6c45b82570cda))))))) (q (q (q (q (q (q (w 0x22e42f0806f009e 0x22b443184870076 0x1cc4528ae1113e 0xee00287b31166) (w 0x6a412b80ab0141 0xec4538aeb074a 0x227c43188af1166 0xee03988a515c2)) (q (w 0x229c1d28df31619 0x39401d8c53009f 0xac2568073114a 0x14306403b90c6) (w 0xc144018e1c8143 0x2aac524889d1072 0x28461988b90bc2 0x1a1417184fb0746))) (q (q (w 0x22b443184ad00e6 0x1ecc4598ae1113e 0x49a050c06f000a 0x3940348d0b11aa) (w 0x1cc452817b10aa 0x227c00288ad0bc2 0xb1c15940ab95c2 0x28445b80ab1172)) (q (w 0x22cc28f85230cd2 0x229402780050f66 0xbc2027c86300e6 0x3941d2842d04ae) (w 0x16444538aeb02d6 0xec28f804f18a6 0xac03988a515c2 0x34ba01dc8630a22)))) (q (q (q (w 0xec45a404f844a 0x10fc08884808077 0x13b410888b68143 0x2294192802b095a) (w 0xec45a889d00e6 0x1a14237403b9466 0x2b1a055c03b1152 0x16bc2ef861f15e6)) (q (w 0x144fc8db10f66 0x40c459840d116a 0x22a401584ad02aa 0x30e05588b70076) (w 0x97c27b83a31869 0x1b1c03980050c2a 0x54430082088207 0x22cc2c88b710b8a))) (q (q (w 0xac43f86c70206 0x2ac45b86770076 0x2ec2061c8b50186 0xcb44598103860a) (w 0xefc28d8789081a 0x229407782dd1b2a 0x4461a0889f00e6 0x8fc30f8a8f04e9)) (q (w 0x333c6d887b30bbe 0x1fb441288b5000a 0x2eb4459840d1cce 0x218c27084f51da2) (w 0x12b443f80c30222 0x22dc01d88a90056 0xa440c340c38156 0xa42f084ff1ca2))))) (q (q (q (q (w 0x2b8445687b3113e 0x1f9c4d488b5000a 0x3b441ee851b0c2a 0x2ac45b84e109ea) (w 0x103401584ad0a7e 0x30c45c803b1152 0x21540d280c08053 0x3ad407980eb1446)) (q (w 0xa445988b515c2 0xec454802b095a 0x1cc45283a5114e 0xd7a014c0ab116e) (w 0x1e2439684271426 0xefc28a89091722 0x2b8444f82dd1b2a 0x218c07788a1115e))) (q (q (w 0xa445a8073114a 0xec454802b095a 0x22d2014c0c31172 0xa6014802b961a) (w 0xee1f082df0735 0x2ae45980290505 0x121c18581cb116d 0x166c4558073114a)) (q (w 0x227c0148615000a 0x30601588b515c2 0x22bc45c80eb0371 0x22ac03988a51142) (w 0x30e570889f0052 0x740618a5d01e5 0x2b8401580c11152 0x2a3c46140c1916a)))) (q (q (q (w 0x74061cc411832 0x304459887f0d9e 0x2e4421740f3916a 0x288407588008247) (w 0x22b429b85490ffe 0x229401488ab000a 0x1cc0a68b0d00e6 0x22b401488ab0afa)) (q (w 0x2e9a0a8c8b5000a 0x20145dd89951722 0x229445081390fd2 0x22ac2be853700e6) (w 0x22cc36c86850052 0x55645c8005115a 0x279407581230895 0x1fdc3ff88031442))) (q (q (w 0x65c0ca8155155e 0x228445781510056 0x11bc03988a5029a 0x22ac2be85370182) (w 0x22d400288ad0052 0x4e401540f381e6 0x1b6445680f30f46 0x229423788b5000a)) (q (w 0xa44558073029a 0xf52015c0c11166 0x15f41d840f3875e 0x832091c0291156) (w 0x22cc3718179067a 0x22a4243806f0182 0x113a015c8b50056 0x30e475e40c18d0e)))))) (q (q (q (q (q (w 0x111c1cb8c5101ba 0x277c3d388091d1a 0x10b41d287cf0fa6 0x3a2206ec36d0a6e) (w 0x16ec1d087571246 0x22e433685070a12 0x36946cb889d00aa 0x48c1b680dd08d6)) (q (w 0xe9445088af029a 0x144568537085a 0x229c03988a5116a 0x11d401488ab0056) (w 0xae039802b15d6 0x1cc45280ef04e5 0x22e202ac02b10c6 0x227402a82f108ee))) (q (q (w 0x10b40008213116a 0x218c03988a5074a 0x15ea02aca330056 0x1a4441f87fb029a) (w 0x1457088ad04ae 0x15445985b1116a 0x22ac00083a50996 0x218c03988a50052)) (q (w 0x27740b140558056 0x14363825f186a 0x1cc07288a481bb 0x12fc59e40ef8056) (w 0x132c2d880a48273 0x121c18588b704ae 0x166c07781391152 0x22ac45980ab029a)))) (q (q (q (w 0x218c03988a50052 0x22b402a88a70056 0x32e2052cae1000a 0x113432886490c5e) (w 0x95c58681ab1442 0xac43188a5116e 0x1cc0a68ae1113e 0x4a055c0291156)) (q (w 0x229405580f302f6 0xa44558073029a 0x1b8c02a88a7090e 0x2ea41994013814a) (w 0x1e9c3c78aaf18a2 0x1cc439989771006 0x49c169872d0e56 0x2284466853700ba))) (q (q (w 0x53430a8ae1113e 0x12dc09180291156 0x22dc37180f30992 0x1cc45280130996) (w 0x121c052802b10c6 0x144568055114e 0xac03988a501ca 0x22e4088808a8027)) (q (w 0x35641008ba71212 0x101c3fe87e9155e 0x2bb450f87c713be 0x12fc3428b2d01de) (w 0x48c00988a9003a 0x2294450887f029a 0x14dc015886300e6 0xa44558005115a))))) (q (q (q (q (w 0x4e45a80a50c2a 0x38ca00ecc831261 0x36443f8402987e6 0xae27287bb0d4a) (w 0xd3c2be84550f8d 0x37ec009405595da 0x1ac489405d8af2 0xdba039c01300da)) (q (w 0x3ce4009408b81f6 0x2ae12c8518814b 0x1bda072c19d0025 0x164c009402d805a) (w 0x3ce3378d2881df 0x2aba088c1bd0025 0x30bc46b41238afa 0x53654e88d68273))) (q (q (w 0x4a0a8c2a511f9 0x5ae46c8155855a 0x4a0c3c04b0e4d 0x104474e41979076) (w 0x6962c68012833b 0x4a0d4c5950025 0x3c400941b9837e 0x6f622b87e881e3)) (q (w 0x3964462804f1c09 0x207c4c388031352 0x187c26084b11042 0x19b42d88537135e) (w 0x13e2bf85e1081a 0x5a0dfc57f1299 0x6ec00941df86f6 0x76e0ed80128377)))) (q (q (q (w 0x4a0f0cb8b08a5 0x80e6e881eb8b2e 0x2eec28d84ff108d 0x6b42078c5d0f7e) (w 0x64230420d8a6e 0x11a200cc0d701c6 0x1a040414211869e 0x84e36882608107)) (q (w 0x2f92111ca790749 0x16941584225800a 0x91e36a8f1e846f 0x150a12bc3a30945) (w 0x14619425982f6 0x98621f89aa84bf 0x20420f6c5a103d9 0x142bb42698b3e))) (q (q (w 0x7be0f78b9484e7 0x281213ac59f17d9 0x5d402842838b02 0xa1e2808d5a80a3) (w 0x8a103c2df040d 0x12f420a402381da 0xa463368aee81db 0xdf2104c6c90411)) (q (w 0x7ec6df40998132 0x7e074801e8527 0x4a074c25b0025 0x66c009425b84ba) (w 0x97613180128337 0x4a131c2650025 0x94c009425584aa 0x75e0eb801284a7)))))))) (q (q (q (q (q (q (q (w 0x4a036c06d0025 0x764009406b80d6 0x7460e8801283b3 0x4a0dbc1b70025) (w 0x74c00941a18342 0x4e0ea801283a7 0x15520eac2df0861 0x4442b9426581e2)) (q (w 0x48c0608e4c854b 0x25dc4ef80eb069e 0x48e17089e08183 0x1dc131817f1711) (w 0x4440d281da855b 0x33d407d82768563 0xa5c05d808d083e 0x76a058c4e70162))) (q (q (w 0x3b6213bc25b01ca 0x1b405d42979346 0x1c0203cc07901d2 0x18fa159cd39194a) (w 0x14146a342c781de 0x26e2166c51b0a32 0x9540f942d78bda 0x202c5ad42f184b6)) (q (w 0x1b241f342f590a2 0xd7407d846085ff 0x2fdc493831d886e 0x121c6c3432b8746) (w 0x171c1ad85588677 0xd4e21b8d428683 0x97612e86e90c89 0x16a1aec4891989)))) (q (q (q (w 0x259470782e91c52 0x2ae42ef800f0572 0xb7c47382a513ce 0x3c44b1835d0752) (w 0x15542e881930342 0x95c29d895d0aa2 0x25542bc83a70746 0x138c1ad83531262)) (q (w 0x5ca1afc4891222 0x184c0638241047e 0x285c062819f0c7e 0x1ce442f807f04c6) (w 0xb7c14687770e66 0x35c20e83a311fe 0x82c4b1825d047f 0x3c41e786551b9a))) (q (q (w 0x171c1ed81930342 0x6fc4ae841d0682 0xe9c1d1857906be 0x97624484e306b6) (w 0xd0642f8f3d150d 0x3c4105823f12c5 0x19546e681930342 0x3bc1ed83cf0ab2)) (q (w 0xe9c1d1841d0b8e 0xd7424484e306b6 0x92415e89f0847f 0xccc1968109049a) (w 0x21e46cc8121027e 0x260c3998a030f12 0x1dbc3bb8a0d00fe 0x25541c5828d10be))))) (q (q (q (q (w 0x4fe038836d1222 0x217c1a08d111a35 0x38c43c807f06bf 0x64c07882df027e) (w 0xa5c09040f186da 0x260c4018b1f1b32 0x4fe1b687870f16 0x3ada14bc0a511cd)) (q (w 0x5ec77d816905a2 0x67c07f80c711ce 0x1fc0408297018a 0x35c019838b10be) (w 0x155c5cb865d1b9a 0xdb444c825d01e2 0x257447f8931129a 0x138c1ad8353047e))) (q (q (w 0xce244896306ba 0x4143c8871f0111 0xd0412787450f56 0x149c7a1885f1e7a) (w 0x1d040a040c587fe 0x5b409481270e5a 0x5ec43c8efb01c2 0x1a0c42f807f0102)) (q (w 0x4140838e571872 0xe8459580711132 0x24444aa85090a0e 0x292063c7650766) (w 0x31c53b878703ba 0x1d7c3a487db099e 0x1d94284850711ce 0x1a1469389650bc2)))) (q (q (q (w 0x14441d983db0066 0x3144888955088a 0xd7447f823f12ba 0xd4c498894d06da) (w 0x122412e84e306b6 0x2f4c6e24033874e 0x26c405240c58eca 0x31447381e30576)) (q (w 0x2714196824d0492 0x255442287910e1e 0x23fc43c82e31222 0x396414b40c592c6) (w 0x1e941ac40c792c6 0xb2420187970c3e 0x9240638a070ec2 0x255429f89c5049a))) (q (q (w 0x258c47f88791222 0x3c62f181c6818f 0x30e409380e10769 0x36640788b2b0ef6) (w 0x260c5328b1f104a 0x31c3c3878b0f1a 0xdb448889550a7e 0x31434884b910f2)) (q (w 0x258c47f887905c6 0x122462b8296818b 0x41402240c78cde 0x36941a080e191ce) (w 0x20e441f898314ca 0xdb444c8433018e 0x31e24483531262 0x30e409380270769)))))) (q (q (q (q (q (w 0x36640788b2b0ef6 0x1cd44c18a65104a 0x211441c883f1082 0x100c1ac402786da) (w 0x30e41918b2b0f3a 0x5820a0c06700c6 0x1a4476d82d30786 0xe6420184d102c3)) (q (w 0x14441a0817f0282 0x4f44888955088a 0x13440bf81608283 0x14440ce80f110be) (w 0x4f44888955088a 0x29946cc814081e3 0x3c440f88231306 0x111406280c7004e))) (q (q (w 0xdb448889550a7e 0x258c47f83531262 0x3846d240278912 0x94c61f40c59132) (w 0xcfc2ea8026818f 0xecc01985af0ba2 0x8fc4ae894d04ba 0xd74271835b0912)) (q (w 0x259412782ca804f 0x3c05a82b910be 0xa9455c805300ae 0x257429d83a70746) (w 0x258c47381d301a6 0x16bc2e8833f0342 0xf3c45882650aaa 0xd4c29d83a301a6)))) (q (q (q (w 0x9c1d3825709c6 0x1224661835b0912 0xce0698552804f 0xb6c72f40578a76) (w 0x2a2c0728bf881c3 0x9bc14540f18ba2 0x7ac622414181b6 0x5a607d8dde82c3)) (q (w 0x23cc63481611271 0x24d42be853708a2 0xd24087834506c2 0x37a425681690dee) (w 0x1449b889119c2 0x24ec0cb8cc9086e 0x13c41ad846282c3 0x14ec0d0861a82d3))) (q (q (w 0x32740cf419d81a6 0x74e1b086f6838f 0x33d2016c0310059 0x5c4097813115e2) (w 0x178417441e382da 0x95e16c86ae847f 0xd0a12ec3c104d1 0x167470d42658222)) (q (w 0x119c7288e570ec6 0x20243ea881f109e 0x1de419b880b1006 0x1d9428485e106da) (w 0xa5e0358c4284d3 0x11467a80e900fa 0x27d215dc1750292 0x151a164c3090bde))))) (q (q (q (q (w 0x16f459385bd032a 0xfc455f42cb85ca 0xb8e0cd81da85a3 0xe1c5f9849108fd) (w 0x6941178f3e85cb 0x13a426c80168647 0x33ac4ed8d80867f 0xb1432a82f10aa2)) (q (w 0x17140088a0107ae 0x360c5b542c581de 0x172412d86448687 0x3384486435381de) (w 0x345c5a5801686b7 0x86a1aec48318ee 0xd8e072807d01d2 0xdbe2e980e50aa5))) (q (q (w 0x197c1fb805b05c9 0xc7c23d89d708fe 0xc7c08b833486ef 0xdf637083a0866b) (w 0x11e20fcc1f91cfd 0x1b0c32b8cfb18b2 0x1b4059438b8d82 0x1d2c409439780ee)) (q (w 0x8b400b439b8332 0xfcc297422d990e 0x1b2c5448d8909da 0x1fc04880168753) (w 0x5a048cde70172 0x2441d6c41f0832 0xec63268c708123 0xed645f85cb002d)))) (q (q (q (w 0x5a1cdc39b07a1 0xf0e36a848b1a06 0x16aa1e3c095002d 0xcfc6a743cd8376) (w 0xc4e189838a867f 0x1b121e8c5c91c7d 0x13841a143d58bbe 0x2eb417f8caf002e)) (q (w 0x174c1b142ff8d92 0x86c1e584248687 0xd8e03e80bb07ea 0xc6618c89ed002d) (w 0xf2e088898f1a31 0x187a1ecc41d002d 0x3a405d43d587aa 0xcfa1edc17500fa))) (q (q (w 0x454759433f8d96 0x4561c081b900d6 0x318c3df85df0a69 0xbc40f441b98816) (w 0x17e43b889d1182e 0x7a636a8b55034a 0xc8404982530485 0x187a190c607045e)) (q (w 0x19dc2d785d305fa 0x1b2c6718a8885fb 0xdde08b837687cb 0x195c33e8cd3002d) (w 0x36246ba833e87cf 0x25a421c85da882b 0xb645ce441f9306 0x2a3c67c805085b3))))))) (q (q (q (q (q (q (w 0x13cc33b843706f2 0xde60348bc880a3 0x1096035806d19e9 0x211c08c8c2918c5) (w 0x10dc222813d01f6 0x137400b442f8ea6 0x30f45d68e010863 0x5640978cf48873)) (q (w 0x13c403f806b00da 0xa5a21dc2631a26 0x22c00b8cf500fe 0x38ac02c84808117) (w 0x22e0ba808a80b3 0x10fe6be827b070d 0x111e00b85d1079d 0xa7c64d80d11452))) (q (q (w 0x33d2068c53b0cee 0x1204151838104f2 0x2d214fc1110232 0x5a0b2c07902ca) (w 0x3c09d444b87ba 0x35f4102838702e6 0x81607d8b288277 0x5d4226c11b16f5)) (q (w 0x1bfc5e544559a3e 0x118e16f899e88b7 0x1d2c61c81fd0281 0x7c2828c1d0826) (w 0xf1c05c401f80c6 0x5a0a0c1751a26 0x98c68981410836 0x442e98d1e83fb)))) (q (q (q (w 0x104e0088d24878f 0x106c04a87b10d35 0x106e0088175022e 0x34c214ec26d0539) (w 0xddc08b847b0222 0x144433b81550922 0x5544b24377888a 0x58c475437786ee)) (q (w 0x44256837711ce 0x126a1bbc4bd19fe 0x242a233c5050bce 0xf1c42f446f99aa) (w 0x25344a187390826 0x1e2c2f08211163e 0xdf40ee85670f12 0x1d4c233829d0ebe))) (q (q (w 0x1aac19286f11222 0xf1e08b80eb0a22 0xdac16689e505e9 0x9341be87630a0a) (w 0xbe420242f5881a 0x10342f082f51146 0x11ea17ac309060e 0x25340888be10cbe)) (q (w 0x45c1e3830505ea 0x12b40aa89110922 0x12ec25784450a22 0x87a17cc3770ea6) (w 0x1cd44038127071a 0x1004429884d140e 0x17dc6278a1d0d6a 0x87e14e828105b6))))) (q (q (q (q (w 0xbe617c815512b9 0x1dc03e8e9503c5 0x17842b341e38022 0x234c3a988df06fa) (w 0x119c14e88e7000a 0xf1e00288de871b 0x3ac1c682f511ce 0x12bc1bb875311a6)) (q (w 0xbe447282f90976 0x2eb41da89b685eb 0x200c5db810a85f3 0x2fd43c3864f04de) (w 0x3b84392832d158a 0x1d4c10f8c1b183a 0x283c2258a0686ef 0x1cfa1c6c2d305b6))) (q (q (w 0x100400b8c2b1322 0x1c121dac3dd0a0a 0x7f2202c7910e1e 0x112e030841382ea) (w 0x119e39c812710ae 0x1ccc506878f084d 0xe341da84670e5a 0x23ac1bb8307117e)) (q (w 0x11943a988df01d6 0x87412a82f911a6 0x7ac36c8de502aa 0x239c17cc011000a) (w 0x12b425784bb05ea 0x49c225885e86ef 0x3bc773438d8e72 0xa344a183490326)))) (q (q (q (w 0x28340758e4d10ca 0x1d8c20082cc876b 0x1e3c3f98705140e 0x1cb43998735141a) (w 0x255418388bf071a 0x1e22166c0eb1222 0x336a213c32d076a 0x146403487f304a2)) (q (w 0x306c20087691856 0xb6c7708a070e46 0x1854166829d084e 0x946075891112aa) (w 0x277c3d3801f0731 0x1cb43988367141a 0x144c08b838d08fe 0x3ac48889550976))) (q (q (w 0x86c23989c6803f 0x96c0428a0d1352 0xe345b0872d0e56 0x7043dc80eb022e) (w 0x172c00881a50222 0x69408881c10f72 0x3ac00f821f129a 0xc24213821d151e)) (q (w 0xddc17f896504a2 0xbd417c89551222 0x4425684af0976 0x11142888491117e) (w 0x12bc25d82f505f2 0x17b4627401f895a 0x1a9a10dc5050802 0x2f7c5dd421f8cb2)))))) (q (q (q (q (q (w 0xa763f9880d10a6 0x1e2c0858b1f1519 0x2b141968bf504de 0x12ec25782508217) (w 0x4447382ff12ca 0x2fe432a836e84a3 0x2a3c4a185c50d4e 0x1bec14742cd8022)) (q (w 0x96c2e6872d010a 0x22fc5b0838d0f72 0x3ac08881c1022e 0xd3c54788e70022) (w 0x874166857d129a 0x7c256857904a2 0x3c43dc40858022 0x2d4433b88bf1b5e))) (q (q (w 0x5a128c0110a76 0x63c07881f3152a 0x4429d8b5106de 0x12b41288964831f) (w 0x7c0df8b990af2 0x3262147c08512ba 0x239c3dc81170b56 0xc9435586f1117e)) (q (w 0x15c41bd8e0f0a22 0x1bc45ac822f0ae6 0xc94256828f0d56 0x2e6429d85790a22) (w 0x2144ae801f037e 0x4dc00b40858022 0x3c40f986f116a2 0x4429d836f16b2)))) (q (q (q (w 0x86c394810a81e3 0x22c400b41378ea6 0x191431e86550c06 0x17141eb88bf051f) (w 0x1446f857d11ba 0x55436c8de504aa 0x237a17ac0110af2 0x55400288e50afe)) (q (w 0x12b400f808505ea 0x2160088e00803f 0xdec79e8a850901 0xbd645f87b917d6) (w 0xb5e1b582d706b1 0x39bc08b81f516c1 0xbe60088955065a 0xb6c7108e6f0535))) (q (q (w 0x69414dc11105f2 0x200c53282d7129a 0x1fcc3f387eb0f22 0x1f843cd85190f26) (w 0x135428284010fba 0xb5e4888955108e 0x317416d82d50e41 0x1e444f2832d0662)) (q (w 0x13fc443885310a2 0x98c20d808a85f3 0x103c5d2408b8292 0x22c1acc85f1e7a) (w 0x2144b2849309fe 0x8344a14377924e 0x25dc40187ed1652 0x1e843d380fb0e6a))))) (q (q (q (q (w 0x2f6467a87ab0f46 0x22c3dc885f19f2 0x255434288bf0292 0x2144b284371222) (w 0xbd44a6420d924e 0xecc1de8407041a 0x1a14473837705ae 0x2144b28437027a)) (q (w 0x836256801f124e 0x39bc4ff8e211181 0x1e4410d85ed0612 0x1f9c4d487f30e1e) (w 0xb5e20085050a32 0x1e4416b829b1299 0x1e6c28c876d0fe6 0x141420087db0fc2))) (q (q (w 0x255442384d511ce 0xfc431f429b9222 0x45c3dc84810c06 0xb342e28255117e) (w 0x15e421b857d1286 0x70445f87b885af 0x239c16b894d0222 0x249c10685790766)) (q (w 0xb5a17ac4ad003e 0x2f8432e83cf0746 0x8740db82f9060a 0x15f44a182cd0b8a) (w 0x2144b2861512aa 0x32f216bc4930af2 0x33d40f2805d0caa 0xcac5a4814916c2)))) (q (q (q (w 0x4440e087b90b96 0x124c47382d7129a 0x8342bc82f50536 0x1a14256808512ca) (w 0x4400f8927027a 0xd043d28d0a80bb 0x177c1b382bb10be 0x239c4eb811716f6)) (q (w 0x5c1958677086e 0xf74493895d119e 0x9440df41c18022 0x211c0e085791732) (w 0x255409e8685095a 0x7c02e895d1222 0x2ca45b68bf28383 0x318c21783671796))) (q (q (w 0x836008839d095a 0x20a419682fd12d9 0x8343d587a90f22 0x19dc4ae89110d0a) (w 0xa8436242518022 0x36841b385df17e6 0x14f429b8b4312f2 0x253433b84371286)) (q (w 0xc1441483d48537 0x1a1410682510f52 0xf0433b895d1222 0x20944f281b8841b) (w 0x1e343c7897714ca 0x102a0dcc7890f16 0x9c40f687a91052 0x3843cc82d50492))))))))) (q (q (q (q (q (q (q (q (w 0x1034095832d0662 0x2e1c51440e1873a 0xa7c3028007002e 0x6e407083050d8a) (w 0x250c14d855b0222 0x25542568465041a 0xf044738677086e 0x10340e083b3077a)) (q (w 0x249c02e896512ba 0x63c0df40e1803e 0x239c07085791732 0x1744ae8965095a) (w 0xa6421281da81c3 0x14f407b87111b42 0x9142e885d70b32 0x19dc196833112da))) (q (q (w 0x32f411981da81ef 0xd9c2d7819300be 0x443e28bbf1dda 0xa2c1938b0080bf) (w 0x17c1a480190512 0x109467a826b0532 0x166429e87111b42 0x257420686771286)) (q (w 0x1ac1c24019929a 0x375c0a78253011e 0x174422d8b6f197a 0xcac08c80f70032) (w 0x10dc28883250746 0x6600889270cee 0x2e4c00c8051002d 0x25dc3f9870f0f22)))) (q (q (q (w 0x20943f58a650fd2 0x257420685190fda 0x66008892706b2 0xc846738dd70399) (w 0xd6400c8011086e 0x111a00cc92712ca 0x2e640df853b16a2 0x124c24a80190af2)) (q (w 0x249c256896501c2 0x6602e895d003e 0x10ac122845510bd 0x444a685e10ace) (w 0x17e3c881dc80a3 0x211c26a829d0f36 0xd9c5328c62811f 0xf0430f8b7b1046))) (q (q (w 0x25342f088e7011e 0x10dc4888955027a 0x2dea047c40d124e 0x4541ac40e183be) (w 0xcac4238cf50a0a 0x4f434284ad0766 0x384493891112aa 0x23c47388bf0292)) (q (w 0x7c49384370d0a 0x23e00c805d12ba 0xd245e581151bad 0x29940ee879904e2) (w 0x1fcc3f5894d0f22 0x19cc28c83591b7a 0x1034047839f09fe 0x249c4aa84ad08ca))))) (q (q (q (q (w 0x6402e895d003e 0x116c09a8a288033 0xdec1c08dd719ea 0x14ec078822f0ae6) (w 0x15e45cc81bf033a 0x10dc02e895d0032 0x144419284ad124e 0x55446b4019803e)) (q (w 0x7e00f801900bb 0x37a2047c15511c9 0x57c28c40e18022 0x38400f40f1881a) (w 0xa8a00cc4ad0032 0x26d416781f3036e 0xc14737817303ea 0xb74232853d026e))) (q (q (w 0x21e4473811701c6 0xf743af83ab129a 0x7e00889551222 0x98c12d81810d35) (w 0x171416340f78022 0xe1c65883f7003e 0x7e4738b7b1afa 0x2d41828181087d)) (q (w 0x152c1b283d3026e 0xb744888511064a 0x35f44a6887901c6 0x20c06686a68233) (w 0x171422d82770cf2 0x14c5e5811901de 0x1c15a8cf90376 0x11946be80f7003e)))) (q (q (q (w 0x239c5bd81170a22 0x2144b28437064a 0x33d413c8be0803f 0xa04210807b060a) (w 0x1c94085405386b2 0x1ee60d8c1d1cde 0x18cc10a806d02c9 0x9e44c7821f19ea)) (q (w 0x1ee40be8be11452 0xd641408053060a 0x7d412d85cd00f6 0x444673837b16c2) (w 0x45c5bd801f034a 0x255423280e311ce 0xc9421b82dd1222 0x4443c808512ca))) (q (q (w 0x1cd4387809a80a7 0xdf471c40838f22 0x2cac137826d1872 0xe9c2ec8b6e8137) (w 0x7bc09d81e502de 0x275c1fb831f0c1e 0x3a417140cd8cee 0x15942b48d8d00da)) (q (w 0x3340888321053e 0x239c5bd831f13ae 0x217c33b8511064a 0x257416e80e31f0e) (w 0x2d2066c01110f2 0x2dbc1d38219184a 0x94c09d8425000e 0x7bc13082e502de)))))) (q (q (q (q (q (w 0xc7c08b8d7d0c1e 0x2d633b89d707ee 0xc7c05a819d053d 0x217c06688e716f6) (w 0x144419280e31f0e 0x259421b887905ba 0x11ea05ac05312ba 0x2d464e845d033e)) (q (w 0x2f441640b5886e 0x77409089ef0e2e 0x1e4439a8747080a 0x30ac3f9806300ce) (w 0xb740718f870a32 0x26c52140cd881a 0x334282818b01ef 0xb74488895501c6))) (q (q (w 0x21e4029895d016a 0xc240554053924e 0x20c14087f310a6 0x4445b081f500f6) (w 0x38c4738117003e 0xb74488895508ca 0x21e404289650af2 0x33c068401f8022)) (q (w 0x4429d843716a2 0x3bec088817c80f7 0x1ec37888e7173e 0x2e640ce853b06de) (w 0x15e42888325037e 0x14c00f801112ba 0x12fc26184b3124e 0x7e00c84ad10f2)))) (q (q (q (w 0x532029c01102c5 0x1ee00f801902aa 0x307c64e819f1495 0x1ec042c437090a) (w 0x662568019003e 0xb9200fc2a917e9 0x1c9c287804107ba 0x33dc5268c5d01b6)) (q (w 0x1e9c39a87ed071a 0x2f2c1a483950f56 0x5d442f8f3d081e 0xd9c6be8171028e) (w 0x233c18f811716f6 0x24444aa851108ca 0x13045c98965086e 0x131449388790962))) (q (q (w 0x12b400c8963097a 0x17e41e58b9280f7 0x1ee4b2807b034a 0x14dc2be80490ac1) (w 0x9d44018b1f15fe 0x36c3c3878b1656 0x86c56e81f501ce 0xc1477d81371a66)) (q (w 0x126008866d05be 0x2bfc1688041070d 0x39c06d8b2b0b5e 0xb7c09b821b15ba) (w 0xb8421440ab8cda 0x1e9c3c889a90fda 0xd241ca87ab0f42 0x2ac18383091796))))) (q (q (q (q (w 0xbc442f8f3d081e 0x5c40a3813102ea 0xd9c6be804902e6 0x253447381170902) (w 0x10dc488895508ca 0x126008866d0c2a 0x66c15880311795 0x96c6738cf501f6)) (q (w 0x4440a4811716c2 0x10dc02481a511ce 0x1aac37680498022 0x144419284ad00f6) (w 0x131443c84b10982 0x644b184bd124e 0x2ae18e87b880f7 0x2d6192833515f5))) (q (q (w 0x231c1bd80ab19e9 0x10dc2d58b7b19ce 0x2ae08881170292 0x250c29d80e50065) (w 0x3bec56e85af0b62 0xce00880ab060a 0x36f4183850506f9 0x25340df805113fa)) (q (w 0x259433688e70066 0x24444aa840d016a 0x2574493843705be 0x12c443c807b0de6) (w 0x258c25e84c50982 0x642888325095a 0x442568de88067 0x1440aa813880a3)))) (q (q (q (w 0x156200cc0190066 0x96c2e480e51b26 0x12b4070805c8067 0x1ee03783d880a3) (w 0x2ae0f58ce9023d 0x1bc00b841d16c9 0x2d6243833b0dc6 0x14a44c9818904bd)) (q (w 0x8aa066c6d10426 0xbec1a1404d809a 0x33d401c8362819f 0x57414b812f084a) (w 0xbec0f28175039a 0xe6008807d01d2 0x347a068c019023d 0x440ba843d089a))) (q (q (w 0x4661a8839a8217 0xcb2095c78f0e0a 0x13442b4135911e 0x178403783ad0afe) (w 0x121c29580b511ca 0x55446f817902aa 0x33cc389406f800a 0x1406640b5890e)) (q (w 0x1bc05a40cd890e 0x146256805101a2 0x2052037c08500b9 0xcb4464878706d6) (w 0x1ea05ac57f0502 0x1b4406685291b0e 0x31443af407b890e 0x1e243d1880503ba))))))) (q (q (q (q (q (q (w 0x237458b85370422 0x12dc264875311be 0x234c25688e510ce 0x5542bc81a911d6) (w 0x1dcc36d830b0406 0x47c03d8487000a 0x55443340cd895a 0x1bc06684cb01a3)) (q (w 0x1460288019095a 0xd5436f814f06b9 0x39b4473406f9066 0x24ec09bc927019b) (w 0x217a09cc0510032 0x379209dc22b0c72 0x15f440d894d0646 0x1cb41da846905a6))) (q (q (w 0xb144a1834f0276 0x51e00884450dbe 0x1c743c784590111 0x76a044c7310e66) (w 0x33d411a81a116ea 0x34c29d818d1926 0x232c5bc414d8222 0x284212415f8456)) (q (w 0x347c07483db0236 0xff467a40a18022 0x26408dc397173e 0x7ca04cc17f012a) (w 0x4bc09880cb00f2 0x31c54781cd02ba 0x3d0c04c801700fe 0x266008817f117e)))) (q (q (q (w 0xfd4048807719e9 0x5a048c42502fe 0x3d0c04880bb00fe 0x217a048c42502fe) (w 0x6fc2f0804d0132 0x1aac222804d929a 0x12b409c814712ba 0x26602880191276)) (q (w 0x7ca063c1790235 0x4bc098842507b6 0x2a3c00b807f02ba 0x3d0c0638093012a) (w 0x4445f8179022a 0x8ac20880888127 0x24c42f8f3d049e 0x264044c95d02f2))) (q (q (w 0x6449d84ad028e 0x33d2049c0510272 0x9841ed807900d6 0x108c008841b1a3e) (w 0x3934095406b82f2 0x1ccc50689871c6a 0x3cf4115873b0e5a 0x25616f80eb10be)) (q (w 0x24ec04a806b11cd 0x258c33686150032 0x1ae02881390126 0xe5435a83e101d9) (w 0xb7c71a87a31096 0xd241a78c888133 0x85c31f85df0132 0x4bc5f0815d060a))))) (q (q (q (q (w 0x18467a836704f2 0x1e403e8c2d0026 0x45c68f811107b6 0x108c04f891112aa) (w 0x1ac08a81a504c6 0x6449d8179012a 0x258c3368615095a 0x4402881390126)) (q (w 0x3582035c05111ce 0x19540ac810b01a6 0x4cc074807d01ca 0x3d0c68f843d19e2) (w 0x3e1c4a1885f11ce 0x12b40bc852f0396 0x3ac22280191276 0x25744b182df0272))) (q (q (w 0x144049806b0dd6 0x1ae00886ab064a 0x91c36a833d002d 0x3b1418c407d82f2) (w 0xea44ab86cb1eea 0x24e00881790296 0x217c7a180a111cd 0x25740bc80eb1f0e)) (q (w 0x1f4049896305be 0x1e415c40958296 0x346468f82a504f2 0x14ec0698b510222) (w 0x217c7a18afb0022 0x3ac19280951f0e 0x5e40e5894305be 0x1f4049896312ba)))) (q (q (q (w 0x259409c84ad0296 0x64028893b00d6 0x24ec265813680d7 0x14403588790032) (w 0xebc3fa8016812b 0x258a04cc6df07be 0x6449d8099012a 0x217a04ac4ad00a2)) (q (w 0x1cb4115809f8c2e 0x249c2658963076a 0x21e416e80950906 0x14400c893b00d6) (w 0x71c22e4095895a 0x14ac7a18f888143 0x1e2c58f822a818f 0x31c0bd885f1a36))) (q (q (w 0x249c47381171756 0x21e407182dd019a 0x12b400c893b00d6 0x31e028809512ba) (w 0x2f843dc81d11515 0x68432f865b087a 0x35f41308cf516f6 0xc140b88589011a)) (q (w 0x2554232894d016a 0x45c49d817b1222 0x293c64940b591ce 0x534069853b04f2) (w 0x1aac4a180b50222 0xb744ae88e7022e 0x321454d40b590f2 0x10c0338e6b0f6e)))))) (q (q (q (q (q (w 0x49c3af824d0492 0x212c0ee83330242 0x39343c4872d0f46 0x38c16e8581069e) (w 0x3e1c4b1885f016a 0x249c25b84c90996 0x24444aa80c70906 0x1ac43c80e305ba)) (q (w 0x2544ae80191276 0x4436b409580a2 0x120c0508b56816b 0x258c2658927086e) (w 0x12b404a8965016a 0x1ac43c80191276 0x103c0e1401980a2 0x1ae00c87b480a3))) (q (q (w 0x2561eb85c5051d 0x2866be8cb10165 0x2ce1b58371065d 0x330a04ac6790129) (w 0x33d200cc06b0032 0x2734725406b833a 0x3cf45ee40c78802 0x8145f840cb90be)) (q (w 0x2c4a072c4370906 0x3061a7857d0182 0x217c79e840f154d 0xaf405e8cb481db) (w 0xccc3e181270442 0x38c19680870286 0xe468f410b85ba 0x258a08ac01109e6)))) (q (q (q (w 0x1fa44c381151ba6 0x23fc49d895d158e 0xcac37941158032 0x5d419a822d0576) (w 0x46e0088445063e 0x1f0c082811512ca 0x1d1c085887901da 0x1fcc3c887350e1e)) (q (w 0x23fc4ae840d158e 0x644aa89111276 0x250c03581be822b 0x12c0058d570292) (w 0x2e0208063024a 0x45c393811b0fb1 0x2594473891108ca 0x36c005870103ba))) (q (q (w 0x21e4473811501ce 0x1cd438787470216 0x103456387f30f22 0x244449d88ff12ba) (w 0x2502005c01912aa 0x49c02180bf0ca2 0x287c529844915da 0x277c005892701d6)) (q (w 0x1fcc3f487350e1e 0x257400c840d158e 0x2e662893b11fe 0xcb428b87bd19a1) (w 0x28343c787f3010e 0xb7439687330e6a 0x9bc05e89c08083 0x49c02180670e4e))))) (q (q (q (q (w 0x38c16e80410242 0x115c21c89628083 0x6aa025c0110e5a 0x10e40a189631406) (w 0x642328727017a 0x10c03380111222 0x25940258121024e 0x255400c84650082)) (q (w 0x23fc07182dd1222 0x109c08189648097 0x255400c84650082 0x38944b182dd1222) (w 0x23fc43c804b124e 0x12e005893b198a 0x1fcc28b803b0a35 0x1ccc39a89870f1e))) (q (q (w 0x78c5f4403b8e5a 0x10ec0368017173e 0x98c46781750282 0x359c28d885f07fe) (w 0x22fc045406b8032 0x13fc2828c9480db 0x29f41848307080a 0x19b4524884514f6)) (q (w 0x1b44b182df1556 0x24444aa801901da 0x33dc0c38394817b 0x1fcc3f5873514ca) (w 0x217c79e8d67081e 0x239c488846500da 0x22a036c4f317b6 0x103c024885f09be)))) (q (q (q (w 0x29ec53e84ff080e 0x258c37682df0cda 0x35c07380db00da 0x23fc00c86ab017a) (w 0x347a024c8e71276 0x18428d83ff07b6 0x3b437e81270fd2 0x64488803b05be)) (q (w 0x2ecc6bc406d8022 0x261c699833305b2 0x1ac3f987e90f22 0x258c16f89550032) (w 0x44473896505fe 0xbfc4b1806d01ae 0x24ec47f804912ca 0x373a024c01111ce))) (q (q (w 0x18403f88490692 0x106c0fe8bf70f72 0x258c08b8bab02ea 0x12440758e2501da) (w 0x23fc00c8049124e 0x2c02588e71276 0x44547400b998a 0x12e00883168093)) (q (w 0x2c22035c0111735 0x445b0406d8022 0x22e0088de480ff 0xd12022c0110089) (w 0x4474a40bd8022 0x3b60088d4e817f 0x3062081c01116d5 0x4410441158022)))))))) (q (q (q (q (w 0x37600880dc822f 0x30a032c01100c9 0x4438140c38022 0x4ae00882f08237) (w 0x7a2098c011067d 0x4420a41398022 0x17940cf8b568023 0x284c15941479066)) (q (w 0xccc12682490f6e 0x52e1df878903ba 0xfcc28f80e90171 0x2d400883fb0096) (w 0x25946c489570262 0x18c033814b1e7a 0x484093810500c2 0x51c49383bf0e5a))) (q (q (w 0x24444aa801911ce 0xb74071895d0016 0xafa025ccc310f2 0x29040d180750006) (w 0x1c5c39e874b0b46 0x92415e87610e16 0x5146a689c5065a 0x270c50187890286)) (q (w 0x12c4b181ab0dfa 0x25744aa80190a7e 0x330c43c82dd01c6 0x1794107847a8007) (w 0x2c49384370906 0x18c033814a8097 0x64025834f1092 0xb74071891112aa)))) (q (q (q (w 0x2d64a18cc310f2 0x1c3c03186950651 0x39343e588490f12 0x12c1828831069e) (w 0x6405a896512ae 0x38c005891112aa 0x250c661887905ba 0x258c0e581368097)) (q (w 0x2c00189430096 0x239a001c95d1986 0x13b4493804b81ca 0x22402640b58016) (w 0x1114005800309da 0x1364ae8cc30d56 0x2c05a811b12ca 0x152c52240898006))) (q (q (w 0x2d600585e51b72 0xc05a804d124d 0x24c4b2404d8112 0x136001800b009a) (w 0x12a044caf5124d 0x5a025c00b09ce 0xd6c61b83e719e2 0x5fc01e89990dd6)) (q (w 0x21143c88d1b10be 0x12c4a185b11db6 0x22421b848309ce 0xc026896305be) (w 0xc94005801912ba 0x39986 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,136355549732917),(2,2040039),(4,4686035996357056512053),(5,136354475991093),(6,117112150016204),(8,9408979012007151460502),(9,1351817),(10,1139534965237276850),(11,14631420108),(12,14429167669),(13,139103723774005),(14,12618689956779578343446),(15,983009018435227948106461388822),(17,15384854802590412783621),(18,762601289780525077914945159174),(19,1031448024290336973),(20,1044962122311278799),(21,77380587534781988810170556),(22,972895731307323525),(23,47834460495901),(25,8892375604549863833773),(28,76473413536707950306107537),(29,84931650950845872730546229),(31,59243416400319521383055493),(32,2576128492271936358369755771871261),(34,824253300346110097),(36,139100905914525),(37,9150616503086400905269),(39,2576175538829649066693219771236405),(40,53332622344209),(41,140204713124060),(42,3800484193329771479060),(43,129757876101284),(44,8486470663288825110663),(45,896320791733747847),(46,16711843924),(47,130881125514514447676743733),(50,1148557009375428765),(53,140754602541228),(54,6752292051881597051030),(55,9335137992516717682845),(57,136349240926345),(58,1207024624592855044),(60,936843840987472005),(61,1148554809278431447),(62,9408924968811891474589),(63,72846340961463739788607638),(65,15975704617828108115997),(66,9187469458837173665845),(67,11807303351597028188189),(68,9150539892406591430709),(69,9445872508950931685533),(71,16712073328),(72,74961702832821664457310353),(74,5192923332063693587372126399496367),(76,1139543211977179352),(77,153825243944818341567565991143493490597908),(78,7600779218981177393286),(79,9335169526510873444368),(80,69520577152638178315796614),(82,1499188),(85,136905372655712),(87,633901773527669425848832401568),(88,39881403943123953188259889733298126984),(89,262474421489111940856354873365),(91,837769598262722613),(94,972895726811005060),(95,17114325164),(96,37782732347146642854944776),(97,1153061709319905437),(98,846825946618403321258921615442),(99,4686022490508124471375),(100,75567051073757820926812247),(101,9150233636087393927238),(102,136354543100117),(103,1139536611417235601),(104,16711385116),(105,15638257893),(106,37783101282034714921148469),(108,51682885214227),(110,77078356174462170565345436),(111,136905304703040),(112,136903963369685),(118,140754603188444),(119,16175145189),(120,4169432588352227950660),(121,1711436583985127484),(123,436941336622083719794683880462793641992212),(124,77380144848956864352264368),(126,126458535805143),(127,1135012671898484789),(128,9298023808194401632309),(129,1153061708514123948),(133,3568538506834219486358845931131456506800021533),(136,15503646887),(138,140754603090092),(139,77078356138432274840223933),(140,517249969381991904215428989827118587543589),(143,16711942240),(145,1000352270494192435406595129361),(149,16174760113),(154,4686022485558174400572),(156,140203907670241),(157,693322895708574131014538534965),(159,6510911005433813373948848412721158),(160,72845824349043035194138760),(164,117110270566547),(168,76171182027745700227063861),(169,66800826099900788803485832),(170,2039991),(171,9335174015816043831444),(173,468418346409426952),(175,4169432581753413214225),(176,631417127851404190303273328736),(180,8449581680390233628820),(181,16711860310),(187,7464689339364227666481515552194605),(193,77380403053827703918821461),(194,161631296610310),(197,53171695977222787670108087562583679029),(200,1148554810352066750),(203,2039860),(204,1315106069726666756),(206,127008962683013),(208,15369281669),(210,16175145191),(211,38085332759438776219418673),(212,16712016101),(213,15790975927630359339028),(214,153935184896017),(215,5111711971772292256281481385705525),(216,7261734044958062171336303631417414),(217,58658757074719537222296114013885497348),(218,1540300897656692758),(219,12282355879),(222,13023964319322235707412),(223,136354877808745),(226,1387155418836852789),(228,126456656355462),(229,4612194980716322758709),(231,4612235510913610252317),(233,8449581681490282053765),(234,46691668915620048241965111134101348372),(235,1908913),(236,1908873),(238,122113314269304002955452469),(240,1711436584387829820),(245,16712081641),(248,4169428084752600719382),(251,13134550210374361554989),(252,13577312602188096708653),(255,122113314269304002955452476),(257,139104932995288),(259,15385147566805177770004),(261,9335178533710866424028),(265,1148554810285105371),(273,186922815889437),(274,136903627808974),(275,2555893128923655251886275052093448),(276,1216014784571498502),(277,153937332576273),(280,963856087936049173),(283,1711473419906539573),(284,115465033918169381509677135),(285,76775645027646455489872070),(286,9335174029560744943764),(287,420610109544294033325885302574594197520437),(291,9408924968811891384480),(298,16174686383),(299,1387177408666705940),(300,1153045214430617745),(301,16174686381),(302,33853944789828779494457388),(305,16174686353),(306,127008962560183),(307,6653432572926306143540192748372038),(308,21103786607845174016095690446365696004),(313,72544330867513709645316279),(315,8892375604547246407816),(317,896320790189949063),(318,626472924366137529570195841077),(319,5111761502976050173704969630416949),(321,4612194980717195272240),(323,468427693399597064),(328,115464222261430136812830767),(329,18112881625602677411431079099828224049),(330,9187455935386055524416),(339,38387195225429858555772988),(342,8892344039765556920453),(343,37782510954696409709330492),(344,8892371075659052908680),(345,122416283436329225825599492),(347,6308945927),(352,121510330744989),(353,77380144830940816575168676),(354,77380587593330983593279700),(355,8892402629997059768496),(356,14093884498193162969135),(357,37783433336941040000999469),(358,626472622171594125707299758180),(364,1711436584052023349),(372,420610109544294034534921802653665629536309),(373,8080633274370245238932),(374,14497276051),(375,980554901272097694702830632989),(377,34156213174242234870497328),(379,1130522268021588116),(384,5172628539734697010121259195965572),(385,4612122919273859915805),(389,1139547610493493464),(390,11806997171149904289852),(391,9408879933364500881543),(392,1022608598670481767612419940439),(393,9445881510102604374209),(411,34156213151735781605679149),(414,1153054010859167901),(419,139104865665236),(422,139102919499933),(425,1153054011127627949),(427,1139547060267884750),(431,74958713987364174378311740),(439,1139538264443338925),(442,1116978473857425461),(444,33852358140129020014116873),(446,2292174755704676234238833057022001),(449,72846599139315178533879943),(452,841883855432555732500256227381),(453,9445881510102604374206),(454,10331293706490718953492),(464,15053020595190753755202),(466,8322211925),(470,123709689569425),(472,1612350795918499919),(474,126039851864351592940011573),(476,15238334720356054188119),(477,170158797820741757707687475590031625846792),(479,15384998935372755279892),(481,1148550411231789246),(482,15827815377532200001548),(483,16711598182),(486,1130507972356784263),(488,596757225082654602035285229700),(491,9445872513900143747292),(493,936843840786145416),(498,631425893449107672498288910496),(500,1148557009844887648),(502,1860056472676393039),(503,128452427041132916653998094),(508,563003285842878534),(514,1950094376336465940),(521,1085487367500996744),(527,309054618121269122691902417531447726050083228803940380),(530,9799082121),(536,1139532216055480524),(544,6936846558870360446474261157658633),(545,193520556761167),(552,2040001),(553,563003286044237884),(555,15385147560757058314260),(561,864776898751209525),(563,10331262168646527721492),(566,1139531116745236676),(567,1035897740867534915),(588,1616849447609221125),(590,1720444885033402462),(591,124826092304153396034289690),(616,2150173130585465956269840052797468),(636,1135030266232430748),(646,311992929976338370547801489474),(650,1585336894333091919),(658,633900262407274882162256085149),(670,15436906723),(693,292766964349321236),(708,1013423728363749521),(718,1540298698364862486),(725,1130507972356915350),(729,1657456611449176161),(736,3468379732013882720276),(756,1153045214430625949),(757,8264961068879242076213),(776,1144046262788145326),(779,1139543211977179281),(780,67133762608537995128238390456628027445),(794,4612077878327770497053),(809,140204713058487),(849,51682885140499),(863,7139717697535322645810782765695020),(892,1769950938648330244),(894,15385147558008749203476),(896,1823994134176776196),(898,11807303351597028188180),(902,270245118055989268),(903,3547445),(905,17047691390),(910,3481873),(919,13023964316573926596628),(921,3514649),(922,3547417),(923,53332153065494),(925,270245117116448776),(926,3318043),(930,468418346409443336),(931,3547421),(937,107),(942,1139529467276009619),(943,14942340130748496445506),(944,1819512527466643500),(945,1842030525603495980),(946,572019281996005463),(947,2039915),(949,9445872500154570547360),(953,16913473660),(968,3547457),(980,3514697),(986,2039872),(988,136354073264332),(993,436899746758705172),(994,12101573076292473503812),(1000,3449175),(1010,20771337599841348607198328976205774877),(1015,8449599696438547423365),(1020,123709488275654),(1022,3481957),(1025,3383655),(1028,3481959),(1036,1153061709319208988),(1042,3481969),(1043,4612194980717128286244),(1048,1531279404817883165),(1054,1265562078530797588),(1059,2515281262251981731506388558430236),(1060,414377899525832712),(1074,15384967400829514850324),(1077,140754603188414),(1078,8412634140247971733645),(1080,1842008535035191302),(1081,1010265461698437987236542169117),(1086,1117016417478811854),(1092,4612194980717128286268),(1119,139102919516317),(1123,137453652058269),(1127,140202431127709),(1137,572019281996030039),(1142,307042076661112988414421516332),(1147,72544035543912610829885504),(1152,1040435979809603719),(1161,136349240836228),(1195,140204712927422),(1204,1540287703718486098),(1208,1720444885033271358),(1209,188022797295635),(1210,14021056788619625930829),(1213,8080633258976881049740),(1214,423386198426435604),(1217,3383639),(1218,4169428084752600719427),(1219,3416445),(1220,563012082338471996),(1223,1071984270166614182),(1227,124825428261902437403082761),(1229,15237506058024617959431),(1230,15237582624166085582910),(1232,1130524467246309524),(1233,10884840047670129213446),(1235,51177428023221085793878941840464576518),(1236,3383679),(1238,3121521),(1240,1387177408264028189),(1241,1387154319325175837),(1244,13208364209916567396422),(1252,1860038328989663254),(1253,3137889),(1257,1148557009912398040),(1259,140204511707319),(1260,176478126587984),(1261,9335137996365679403184),(1263,3416405),(1266,3514721),(1267,8781695141208057888974),(1268,2629941),(1271,14943123743886230568966),(1275,228702781145136),(1281,3514653),(1283,262470492037476332793191841836),(1286,3416373),(1291,1148550411231920273),(1295,3579082728199984545812),(1306,106691540967682999782490121),(1316,4686035995257544884284),(1318,153935184723973),(1322,257522661627212913174079209538),(1323,118761685925911),(1330,3449161),(1332,3837359667078345834504),(1333,3837359668177857462280),(1334,140754603188462),(1336,1909596069181636702),(1341,4612235510914550038588),(1342,4612235510914415722556),(1344,11990861078954968186946),(1359,3579091739247999860806),(1360,8892267488468502978696),(1361,13208440776058034995287),(1362,16711680064),(1363,436899746758688776),(1364,77380403053827703919247505),(1365,1711437685778513980),(1368,4612172460519632535612),(1372,117661570228358),(1374,16711598144),(1376,1080989267109322861),(1378,2398355985748044693524),(1379,193521630584924),(1388,7748194942241286616875219410231340),(1390,4612235516959917588540),(1391,4612235516959917514800),(1393,1044962122512515238),(1395,14020088513050473668653),(1398,1531279404817883156),(1402,563000536660975669),(1403,9408965514403549601926),(1409,27917451272),(1415,1711436586065436741),(1419,125356540076101),(1420,18790916101),(1423,3449113),(1429,14610298737421724516418),(1430,3837386691425694507076),(1434,1387155418031472676),(1436,1148538865957093533),(1437,292768064666238984),(1440,77077876473536314042744989),(1442,12101573075742046683204),(1446,7464560636522284730386103480942672),(1447,567044850418962585529831628948),(1449,15237479035876493942822),(1460,14020088513050473963580),(1465,314474553079800153584981114928),(1471,13208364209916567281702),(1472,855780147206471825),(1473,14020097521898996146236),(1474,13208364209916567396390),(1477,1711436584253612092),(1484,136355549839465),(1489,841883855432555732500256227348),(1494,140204713058511),(1495,140754603188407),(1500,108210667240147478123126831),(1503,13134568226422474448964),(1504,139102583947446),(1507,136903426236500),(1513,1441221708136063035),(1521,623989487689483388551901184148),(1523,1148554809278374045),(1530,292768064666255380),(1534,3800421128089433776150),(1540,8412688192243149996164),(1543,4686035998008136097852),(1552,9408961006405808742613),(1553,9408965495159814340742),(1555,1585335794821480477),(1562,9445881522748598829262),(1564,218257487446025),(1566,1148557009375371469),(1570,1148554810352271576),(1577,1121528813736173783),(1579,14020088513050138124341),(1583,7708197100478707247403394881036341),(1585,1477237858623922246),(1591,2211045119104011747347490360803356),(1592,1612350795918622799),(1602,14093884491595489370191),(1605,8486488680436113522822),(1607,4685981958110806671377),(1608,628949710696188990089914540102),(1619,140754603090095),(1621,12138466567739165966416),(1625,932349588215693462),(1628,11363577191111095369757),(1632,1950091627557437460),(1633,2031680),(1636,136903627808918),(1637,391858252255772692),(1638,932349587208978577),(1642,572019281995890755),(1646,8449622214436684669076),(1647,1153045214162190481),(1648,118761685926023),(1650,136903627808903),(1653,9335137996365948010660),(1656,1126023616599310493),(1658,9798992004),(1659,18790662161),(1673,72845344589573134576918664),(1674,8301958157414907936913),(1677,1441214007528095761),(1680,1121520016703504582),(1689,1441220604597878837),(1690,15053034108739421585474),(1694,9408924972660920205478),(1695,1153058409375604949),(1701,140203705950331),(1704,1769950940997263366),(1705,37783101264017565485015076),(1707,4169432588352093732872),(1717,193522435891277),(1718,1585335794821365789),(1721,1130524467044843668),(1725,9224227824150620070045),(1726,15436669071),(1743,1612349146651205719),(1747,4685981958110806810641),(1752,140204713124078),(1764,140204712927415),(1765,986392782737481870),(1770,12876304794493026664514),(1771,117108525670534),(1773,3911029531088892821543),(1774,3910970977696532979718),(1784,116558701961237),(1790,119687567288493311217205314),(1796,126035128867289459990233148),(1797,13208364209916567281715),(1799,1144046262788145343),(1801,9445746392767397101725),(1807,124832438029156795909070918),(1809,15237582618667923464254),(1810,563003285440045109),(1816,77078245453459831821435030),(1822,314473646385412919117069566022),(1829,14093884496543895789647),(1830,1878056575655444533),(1832,1720444884026400827),(1835,1842020080779714564),(1840,13577312605488242360365),(1846,123709488275639),(1847,14905541226988472623148),(1852,479138676634410564464328488649847200038956),(1863,1148550411634614455),(1864,14020088513049668362285),(1876,1153061709319766112),(1877,1022421581300023446),(1882,9335174030110769184956),(1897,111225344864159681416372293),(1901,14020088505352482988085),(1904,14905446628856040955950),(1937,111225861386506744799559727),(1940,136351724003460),(1950,16644177929),(1953,1117016417277452433),(1971,1148554809748234456),(1987,508942496047464465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2601279 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf624184e50131 0x8ac322826310bd 0xed41ab872d082e 0x171401e8927058a) (w 0xc077800b0dbe 0x136066800a807b 0xf4049c9630112 0x330c43c82dd0032)) (q (w 0x1d42be8bbe807b 0x30e41588715129a 0x98c473826f0326 0x1a465c828d028a) (w 0x1ff40308f3d00ce 0x1f1c424870f0e8e 0x2444418834f0f96 0x249a03ac2dd01c6))) (q (q (w 0xf44a18075009a 0xc661801910f2 0x1bc36f82c4807b 0x12c044404d89da) (w 0x2c00c804d12c6 0x12e01e80031986 0x3ac1a7883d0275 0x2c00c806f124e)) (q (w 0xf402589430126 0xe66180190006 0x1fa42038e79177d 0x277c50f8b2d0ffa) (w 0xd3c2be81950f8e 0x1452005c05515da 0x42a01ece4b1396 0x3212025c70f0e8e)))) (q (q (q (w 0x1d4c2248ba30316 0x1e4439a89df1352 0xd2c3f987e90fce 0x10342378a1f0a36) (w 0xc242805c809b 0x14075804c80ab 0xc00c8055011e 0x156243811e809b)) (q (w 0x2e1419b8bb91bb5 0x1be2f0857f1372 0x136001804d00a9 0xd2c22483b10711) (w 0x287c39a89df1006 0x10343f987e90fce 0x25844958ac701d6 0x1344a8893f12b6))) (q (q (w 0x121400280190f6a 0xa026c003090e 0x66459a40558f6a 0xacc0fc86510e9a) (w 0x277c1df88250892 0x1fb403183910e1e 0xd3c1a887f30fd2 0x287c5638aa70672)) (q (w 0x24e02e8075881a 0x239204cc0030032 0x121404c86c7175e 0x24a04cc04d0006) (w 0x24e00c8003090a 0x264049845102a1 0x2d32049c003090a 0x29b419685df05a6))))) (q (q (q (q (w 0x1e44412886b060a 0x23bc56387f30fda 0x247c2bf86c708a2 0x266492840d000a) (w 0x2d641382851111 0x191c63882930665 0x3b6c4c48a7d03c2 0x2d422888ef05be)) (q (w 0x1e444c3880305b2 0x2b1c3f987e90fce 0x24844828005123e 0x264494840d01d6) (w 0x6404980eb124a 0x24e0268003090a 0x26624386c71d51 0x24f42288af50529))) (q (q (w 0x1194049891b0132 0xc24384850032 0x13c46e404d809a 0x1144001404f91d6) (w 0x2660aa88de8127 0x295c3e140b5800a 0x235a05cc437081a 0x172066c86702ae)) (q (w 0x2e600180190172 0x35c07181550199 0x2e6001804d0172 0x2e403ac0eb00e9) (w 0x2e6001808f0032 0x23a2066c1a90cd1 0x1d4c66a8155009e 0x354481404f881a)))) (q (q (q (w 0x23c0278967128e 0x2d405c86ef019a 0x144402680030032 0x74c05e404f8126) (w 0x1bf2049cce505da 0x2b1c3f488e905be 0x1f141b38478817b 0x2f406b845f0692)) (q (w 0x2a9456387eb14ca 0x55446f857f086e 0x17205ec00508a2 0x13400c80bd00ea) (w 0xc4a03ac0b90006 0x74a05ec0050da6 0x89467a84f901f6 0x54417680e119ca))) (q (q (w 0x3322072c51108a2 0x282074c121020a 0x41467b885d02ea 0xdc003847908f6) (w 0x117c6048be30062 0x10dc01d80e901ae 0x39405e815111fa 0x2e403a890f12be)) (q (w 0x13c07e85110032 0xc60018005009a 0x6a40aa830b11b5 0xdc13e811e806f) (w 0x200c0e2806e809f 0x1f2c3e087910e1e 0x2c5c46880eb089e 0x1d4c46b88eb11ba)))))) (q (q (q (q (q (w 0x13c01b80b508a2 0x134018801902aa 0xfcc1ed40378006 0x2fc42d80dd186a) (w 0xd3c0af886b14da 0x1b1c002891b126a 0x255c0b3801080df 0x15e40ec806f07ca)) (q (w 0xdc36389d3019a 0xc002804f011e 0x74a008c031009a 0x14846be802d02a6) (w 0x339467a830d0a46 0xbb43c880e10ff2 0x19b416f868d108a 0x55437788eb11a2))) (q (q (w 0xb600280cd08a2 0xde49b8e6d11bd 0x1fe41b38e6d1921 0xb42288037023e) (w 0x2392016c773000a 0xb601689391cda 0x58404284f90449 0x2b7201bc0030ee6)) (q (w 0x2b0446883050cd6 0xe2c0d48af708c6 0x338469084e702aa 0xdc03d8f670da2) (w 0x114421b8773000a 0x1340188011005a 0x2342016c0030032 0x11440aa88d715ea)))) (q (q (q (w 0xc00880190ee6 0xefc5814011805a 0x24aa016c0eb05ba 0x24a018c9671c4a) (w 0x23a401d80e901ae 0x55446d848511a6 0xde62984850406 0x22fc026c72d08cd)) (q (w 0x3ac02083bf10ce 0xb4c46988d711d6 0xdc3a98eb502aa 0x389402e404188ca) (w 0xdc020804f8ee6 0x26e201bcc53023e 0x1ab42be88030166 0x20e420380e909fe))) (q (q (w 0xec53d875311ba 0x19b45558a7d1492 0x237c46988e905be 0x80c0aa88eb000a) (w 0x3ac005403b890a 0x185446e88d7016a 0xec0aa88d30d0a 0x1060aa88eb006e)) (q (w 0x1be46b85eb11d1 0xc2420384ff140d 0x29f453d82cb060e 0xb7c3368a49007a) (w 0x247449485370afa 0x2454005403d920a 0xf471280eb128a 0xc430a8753016a))))) (q (q (q (q (w 0x2ac01b803b0082 0x15400880030032 0xc60f58c208017 0x9dc32d80590391) (w 0x2eb408a886b06de 0xefc396812700c2 0x18040248df111ae 0x3ad42e282d3022e)) (q (w 0x7ac01886cf000a 0x14440aa806f02aa 0x43c64540378062 0x13dc00a80b7001e) (w 0x96c2e686450792 0x2eb408a80c303ce 0x1444367805302aa 0x13c002853d03d6))) (q (q (w 0x1540058031006e 0x3e00c80030022 0x7ac08f84871889 0xc008800b001e) (w 0x90413d8ab88007 0x279c11d8e0f0c22 0x4bc68a400b8052 0x3e04887b901ea)) (q (w 0xf041db8cab18c5 0xdcc2848e3c8023 0x14246ea84ce802b 0xdb43b28011092a) (w 0xe944aa891111c6 0x25340df85e11262 0xc49889630036 0x26c4d8401992ca)))) (q (q (q (w 0x60a014c2df01c6 0xa443c84d102f2 0x1d9449d8011092a 0x178411f88e306da) (w 0x2554488894d037e 0xc49882df095a 0xa44f481dc8063 0x9ca014c75f09a2)) (q (w 0x187c1c985df06ce 0x1954005857901a6 0x9647a1800d19e2 0x209468d885f11ce) (w 0x5e42f4879114ca 0x21e4422883f1082 0xef426683b718ae 0x24ec01483b30782))) (q (q (w 0x255448884950a06 0x1bac336895d095a 0x259416f83250d0a 0x3649380031262) (w 0xa420689d903b9 0x2a405840298ebe 0x3d0c2128dcb015a 0x346c4b8885f060a)) (q (w 0x5242f487911352 0x21e4422883902f2 0x13042668c571276 0x19b44ae84ad0782) (w 0x1ee201bc8e705be 0x244c296837f004e 0x4440ce80d315c6 0x3c0eb85748077))))))) (q (q (q (q (q (q (w 0x217c1b385df04b2 0x26a468d846b093a 0x211441c87911306 0x44401d89431706) (w 0xc9434286eb12ba 0x2594473814902f2 0x2d3c01a81ae801f 0x33d413f83610aae)) (q (w 0x3c43c40359bae 0x12c425c84971276 0x3401b80290926 0x12b44aa8911124e) (w 0xc4001893105be 0x6419286850dd6 0x364ae89651986 0x3e1c49d8aa910bd))) (q (q (w 0x3422280eb1c4a 0xc9434286eb095a 0x330c00c800305be 0x1944012400d92ba) (w 0xfbc238846b008e 0x24c448883690806 0x1f445738b690006 0x212c426884f130e)) (q (w 0x179c28482e9093a 0x6416f866d001a 0x25744aa89111986 0x36001893112ca) (w 0x1d7c07180f703b9 0xd840d0803e801f 0x10940898f291bae 0x33c02240198292)))) (q (q (q (w 0x3c43c80198032 0x39441be8c8f10be 0x330c1a388e70bc2 0x25344ae87650a12) (w 0xc49889630036 0x3e488895512ca 0x330c007805f10a5 0x25743b285090ebe)) (q (w 0x24c44b1801b129a 0x24444aa89650006 0x3c8c4ce881e801f 0x3b844768e6f06fa) (w 0x1d7c00782db05aa 0x330c0df89551222 0x25344ae87650a12 0xc49889630036))) (q (q (w 0x2d12007c94312ca 0x200c3d4881f1da6 0x268a012c4091016 0x41c3bb81850e66) (w 0x38c5fe82890212 0xc498891110f2 0x38c1848ac48053 0x239c00c88790052)) (q (w 0x25346d3885f068e 0xc498895d0036 0x1574327801906ea 0x250c00780250ac6) (w 0x6fc473836d0bc2 0x330c6d3885f068e 0x25944b1801b129a 0x3e001893112ba))))) (q (q (q (q (w 0x3c6cf849904d1 0x6fc4aa891106da 0x258c00d894d0bc2 0x25944ae80031262) (w 0x141c3b2400f9986 0x258c00d894d001e 0xc498896512ba 0x24443af81fe801f)) (q (w 0x1e4441c83ed12aa 0xb7c4ae8aab108a 0x664b280031262 0x9141e280710161) (w 0x15e40698b731286 0xeb446386550016 0x21e40a48e13084a 0xc9437581110106))) (q (q (w 0x5ec04488e70d0a 0x210c4f28ac71276 0x21143c88d1b10be 0x259400182df1556) (w 0x644ae84090b6e 0x414182816c8017 0x127c0da89710252 0x5ec00585070866)) (q (w 0x260c3368ac71276 0x210c4f288391352 0x25743c88d1b10be 0x259416f8aab108a) (w 0x3772005c0031262 0x266c5bf864f02ee 0x25342f08aa31ca2 0x25744aa800b037e)))) (q (q (q (w 0x210441288030e1e 0x1e4441c89a90522 0xb7c0068aab108a 0x24c46618965001e) (w 0x9c66e400b8006 0x26844808dd6801b 0x3e18f86c10cb2 0x1cdc1d088710b81)) (q (w 0x3c43c4019856e 0x389449384ad098a 0x64c2d78056801f 0x3546a98ab11286) (w 0x2574247840d001e 0xc9437988e70016 0x6c4b182df0a22 0x253466180031262))) (q (q (w 0x1d541dc87e6801f 0x395c3808dfd10e6 0x41c0ad80671872 0x38c5fe84c30212) (w 0x42012c36d081a 0x14044eb88470bbe 0xef420f401189fa 0x4428c80f10fce)) (q (w 0x11144aa8911004a 0xdb4206855b037e 0x258c33b80031262 0x31427980388023) (w 0x265c085864d10f2 0x1cd438787471306 0x1fcc3f38f3d0f22 0x258c0088ac714d2)))))) (q (q (q (q (q (w 0x6fc28889551222 0x25741b6840d0ab6 0x482008c0031262 0x18c438802983aa) (w 0xfe439b87450742 0x21c41dd403186da 0x14046fe83a11872 0x330201bc36d07f2)) (q (w 0x29543f9811d0c9e 0x41c01b851914d6 0xb7c4c480310212 0x2444206836d0022) (w 0x6fc001893112aa 0xe92008c55b12ba 0x3c00889271c4a 0x2c001893111ce))) (q (q (w 0x239c1f4800f9986 0x9b40d340118016 0xe63868bf50ad6 0x3401a830f0f71) (w 0x24201ac4e70a76 0x1d141798f3d048a 0x25741b4840307d6 0x93c048885e8077)) (q (w 0x143201ec95d048a 0x2b7c323866f0506 0x2e642d8803b007a 0x5e446780351286) (w 0x35c07188790292 0x24c44aa89110072 0xc19286ab12ba 0xee4b182df1276)))) (q (q (q (w 0xccc32489c90f0d 0x250c2d8803d15be 0x5240bc88cf006a 0xec06b80e310f2) (w 0x257449889550072 0xc192800b0d56 0xb7c473800f1276 0x2534661801112c6)) (q (w 0xfe55c82648077 0x5ec2c48171011a 0xc4ae8f8710be 0x330c008896305be) (w 0x24ec00588e7063e 0x233c01a4041801e 0x38c43c814902f2 0xc94005804101ae))) (q (q (w 0x239c007893b1986 0xe3c62f40358022 0x49c30f87fd108a 0x1cb441087750e1e) (w 0x16c416f82070512 0x382401e89f68083 0x118443c8349119e 0x21f402080d701c6)) (q (w 0x9e44eb85df0c0a 0xa8c2d5826b0cbe 0x250c5cc85b10222 0xec082831f006a) (w 0x3c49d800b12ba 0x444b182df11ce 0x143201ac94d1986 0x16743468b8b18c6))))) (q (q (q (q (w 0x260c4c38a65003a 0x24443c387890f16 0x76498836d12aa 0xf7400e803d0665) (w 0xe406b800d0f72 0x6fc16f893b12aa 0x2ff443c895d0ab6 0x52446780031262)) (q (w 0xc4988bfd10f2 0x14aa006c9630d56 0x19f41d687b9004e 0x5ec2c48e3110fa) (w 0x239c18f800d020a 0x24c41b6835f0016 0xb7c01a855b037e 0x330c001801112c6))) (q (q (w 0x36007893b12ba 0x3ec03b8079035d 0x139c4678301075a 0x20140d8401d82f6) (w 0x38c5fe8207020a 0x14dc2d8801d10f2 0xdb41af800d1286 0x444b182df064a)) (q (w 0x6fc00189311986 0xc7c4ae80350ab6 0x3c49d800b11ce 0xc7c480803e801b) (w 0xe940e5894311ce 0x2d02008c0031262 0x197c4738011063e 0x217c7a184191672)))) (q (q (q (w 0x25742468f870a56 0x2c25682df01d6 0x2bd4265887902f2 0x3449383a51986) (w 0x3c49d80031262 0x3620b85e88017 0x28344c189b312d1 0x388a007c72d0e56)) (q (w 0x1fcc3f384051cde 0x49c4f78c3905de 0x4240718503001e 0x2592007cbfd020e) (w 0x2554488800f0ca6 0x24c466188e70016 0x35ac6fe40118006 0x1fa461c8c27003b))) (q (q (w 0x258c0ea8457024e 0x38c5fe81070022 0xc49889551222 0x3aac67540119986) (w 0x25c12183830026 0x3ca467a831b036e 0x14fc07787ef059a 0x4e1a384f30eba)) (q (w 0x2ec689886d08d9 0x5d41ff80730282 0x15f429b80cb14aa 0xdb448880131286) (w 0x239c1a3875d1262 0x19ec18a8d7a8027 0x4c12a812b0092 0x4e498850311ce)))))))) (q (q (q (q (q (q (q (w 0x13cc009806512c9 0x2932009c963068e 0x395c438806703aa 0xadc26083a10032) (w 0x19b42818c0f018e 0x3ca41e6402785be 0x275c17b836119ea 0x233c0b487b90bfe)) (q (w 0x3cf201ac149063e 0x250a01cc0610826 0xa411380d7006a 0x24c430a89551222) (w 0x249c4b288cf0072 0xc24780131c4a 0x24ec00888791986 0x17fc6a540398016))) (q (q (w 0x130420387b914fa 0x255448880370766 0xb7c001800b1262 0x330c7128927119e) (w 0xe3201dc01110f2 0x24c44aa891103aa 0x4443c80030016 0x1cc209403d9986)) (q (w 0x250c2be80cb007f 0xec01e80d7006a 0x52401c8109020e 0x9c4b288cf11ce) (w 0x4c712892707f2 0x2554488801110f2 0x330c49d848f0016 0xc498894d06da)))) (q (q (q (w 0x1fc0fa86be8023 0x6418881050fce 0x239c22984c10222 0x303c0048309060e) (w 0x6944aa89110a06 0x6c4b182df0016 0x2666180031262 0x263c02d86551845)) (q (w 0x44418f8d3d0ae2 0x244b285f911ce 0x44001800b034a 0x4b401140099276) (w 0x141c183873d0e02 0x372404389651cde 0x1ccc4738a0d0f1e 0x2cec08481070e5a))) (q (q (w 0xb740718bfd035a 0x6c4a689551222 0x185c42f8f3d1262 0x24001834709ca) (w 0x1492008ccc30016 0x4443c834d067a 0x1b7c001834709ca 0x464b1800b0012)) (q (w 0x28344c189b308d5 0x27a009c72d0e56 0x330c43c8013035a 0x2c004834709ca) (w 0x258c00d894d06da 0x8e00880031262 0x29c201ac34d0f71 0x30f46cf89651012))))) (q (q (q (q (w 0x3bc33585df1286 0x276c20e820b0c82 0x3412a80350b96 0xd1c27280230116) (w 0x253400580090dbe 0xc49889630036 0x4c093400d8022 0xc498887901c6)) (q (w 0x21c3f240119986 0x141c2848aab0522 0x1cac4d4898705be 0x38c12b87330f1e) (w 0x250a009c72d141a 0x10742ef83531b3e 0xc7c4a683c30d86 0x259409c86d50206))) (q (q (w 0x244439588030026 0x239c004800b12aa 0x34001893110f2 0x280c0a2401b9986) (w 0x142459584cd0356 0xf0a011c2df0a0e 0x1b54081831f0102 0x2ec038802312ca)) (q (w 0x5ec21182631872 0x49c42f810700c2 0x244400d81ad0242 0x239c004800b12aa) (w 0xc498887901c6 0x1d8a00dccc3001a 0x8e1998d3503f6 0xbac34082150201)))) (q (q (q (w 0x32ca01ac8c712f6 0x34d456e40398636 0x1b40fa8e6f1492 0xecc01a87b90072) (w 0x395c49387010742 0x3ac06d81050212 0x49c0928a4d01ae 0x1a1419289551222)) (q (w 0x239c004817905be 0x141c0068cc30cda 0xe600189310a12 0x1a2c5e982910045) (w 0x261c4d4878f1556 0xe4396872b0e66 0x2554488866d0a12 0x3416f80031262))) (q (q (w 0xcf41e140239986 0x1b201cc6d5063e 0x108c1ed8aa11e52 0x8c0308f3d055a) (w 0x2c473803912ca 0x6e004801b02f2 0x249c0a48035007d 0xc9400580d701d6)) (q (w 0x384c24640239986 0x31bc34540358a62 0x239a01dc66d1556 0x7d456c40398072) (w 0x3a3c1b4807f12ca 0x253400881a50222 0x26cc4d889690c96 0x1cac50689831352)))))) (q (q (q (q (q (w 0x49c47381050e5a 0x24c443c80e30b82 0x24001800b0c2a 0x6c661800d05be) (w 0x1c144d3825c8023 0x283437e82070f1e 0xb7c093872d0e66 0x29c1f18228807b)) (q (w 0x26a438e849d0146 0x48c12587870f1a 0x4d418383090ec2 0x8c42f403f8cda) (w 0x7d40d78071007e 0x1c0438c84e70ec2 0x39c06d8d51124e 0xc1c01e80d701d6))) (q (q (w 0x244415b81350612 0xc94005861512aa 0x440bc82df0d0a 0x6c473866d0012) (w 0xc4988cc3001a 0x3ca403982ac8047 0x80408c403d821a 0x81c4328e4d051a)) (q (w 0xfe16f8a0d130e 0x2c011803912c9 0xb1a008c0110012 0x12742d789430bbe) (w 0x2114429868b1d22 0x4d43808e6f080a 0x244443c80e301b2 0x18c00d82df12aa)))) (q (q (q (w 0x98c004842300ce 0x24c4008800b1e7a 0x34661866d0006 0xf6c01e80448047) (w 0x108c03088e70046 0x2c00480111e7a 0x333443e848c8047 0x5ec50b8cdf063e)) (q (w 0x38c2e088e7020a 0xb7c001893110f2 0x108c00d8cc3001a 0x259436a80111e7a) (w 0x36004800b0046 0x1b54006817f0069 0x3cf4211802312ca 0x2c00180090022))) (q (q (w 0x13141818a9e8013 0x3616183d08017 0x18644ba80f30ebd 0x1e3442087c7109e) (w 0x238c43d401185be 0x237a00dc87710ea 0x23dc46988e1001e 0x5ac46d801b11d6)) (q (w 0x8e00480050006 0x1fcc3c887350095 0xe60aa8008806b 0x5ac00288e30131) (w 0x37a01ec0090006 0x252c4878953001e 0xc0b58005007a 0xc0b5801b0012))))) (q (q (q (q (w 0x8a01ec009000a 0x2b1a011c00908a2 0x240c012c025006a 0x10342bf80230556) (w 0x254448b895b12c2 0x5ac002801b007a 0x2200dc0090006 0x6e00d8023823e)) (q (w 0x2b1c6ab86471469 0xdb4206857f039e 0x268a01ac2e7098a 0x1fcc3f38e1f0e6a) (w 0x7c428c81070212 0x237c064836d0afe 0x10344698677000a 0x23442bf8024807b))) (q (q (w 0x103401e88e111be 0x5ac47288d3000a 0x6c01c80030012 0x243638818804b) (w 0x2408f801b004a 0x10340de8d6c8037 0xc49782311266 0x237c01a88e8804b)) (q (w 0x14469802511ca 0x6e01c801b0012 0x6c012c0d10011 0x2af4004401b8046) (w 0x84c1d68cde8047 0x55401140358da2 0xc46c40238012 0x1061e38008807b)))) (q (q (q (w 0x2f040bd84890ed5 0x38c16e8f8710ae 0x1dcc00486db0006 0x116004801b0046) (w 0x193c4f7813f03fd 0x8fc3b289b10026 0x41c2bf80e305ba 0x23aa009cbfd0212)) (q (w 0x215c2448013006a 0xbc7c388e111ae 0x2446980e305ba 0x1401e804511be) (w 0x2394011801b0012 0x14ba009c0250072 0x2c64380401b875a 0x1cd44c181dd12e6))) (q (q (w 0x14643f987e70f22 0x962068503056e 0x242c012805312a1 0x253c27980051292) (w 0x47a012c005126e 0x23aa012c02511c6 0x4c01284f300a6 0x8c001800902d6)) (q (w 0x243b9800902aa 0x10d401086f8804b 0x29944b48751168a 0x1f9c3f589830772) (w 0xdb453585190086 0x2f02010c40d0afe 0xe940128929178e 0x23c001800902d6))))))) (q (q (q (q (q (w 0x53c05740258012 0x122436d80cd0056 0x243b98013047a 0x5ac1d2805d004a) (w 0x2a02012c0030012 0x2d1430f8267161e 0x15fc1b685e10cda 0x20e43b285090a0e)) (q (w 0x7c2015c81f0f42 0x5ac00440218042 0x2d400440038006 0x41c0848036805f) (w 0x26b42d940318062 0x5544694035846e 0x10344c480350062 0xb7c19280090afe))) (q (q (w 0x8c001802f004a 0xbc4c280208063 0x2408f80030062 0x8404780088043) (w 0x39447308ddc8043 0x266c41285630592 0xac42088031352 0x17842bf836d0076)) (q (w 0x1d9c3b285090a0e 0x5e429583ff19aa 0x22015c511027a 0xc05a802b0e26) (w 0x1114273802305be 0x2401084890026 0x4c0108be7004a 0xae004808f0012)))) (q (q (q (w 0xae015805d0011 0x15fc14488091c15 0x5447082e90022 0x10b416f866d0bc2) (w 0x6c42b401191a6 0x3e1c368821302f2 0x3ac16f801111d6 0x2d40aa8af5095a)) (q (w 0x8400980090056 0x23c00180250046 0x1c141bc40118012 0x1cac3b78331024e) (w 0x4e2818e230f0e 0x5d400983051701 0x144351810510ae 0xdb4281861512fa))) (q (q (w 0x1446f800f10ce 0xc47088db0012 0x4410e802311a6 0x1fdc0fb83328027) (w 0x14dc2be8b530f0e 0x237404a83d6802b 0x6141538e6f002a 0x354438087511dc2)) (q (w 0x95400980e701b6 0x219c279808b043a 0x440f582b7001e 0x238400288df11a6) (w 0x236c28180090046 0x17fc218400f8006 0x23ac61e8db101da 0x235c00888e9001e))))) (q (q (q (q (w 0x114c013400f8012 0x237c00188d30a06 0xb7c00488e1000a 0x1cbc6b540138046) (w 0x41c08480370982 0x7200ac2df0052 0x1e3c58f89e5003e 0x6e16f8d330f16)) (q (w 0x5c6b985cf01f1 0x1ac0c886c10582 0xda00bc8cf194e 0x1e3c08489e51ad6) (w 0x5c1828d330036 0x35c07180db10ce 0x329c035825b002a 0x237c46981eb0006))) (q (q (w 0x23ac01188e1000a 0x5600880090026 0x238446981d508cd 0x110c0d98286802f) (w 0x4743ce83a10802 0x233c00b80e710e2 0x2c26088670032 0xfe400a82af056e)) (q (w 0xb7c00988eb06da 0x235c46f88e1001e 0x234c011801111b6 0x2e00480050006) (w 0x4400481eb1a7d 0x240aa800b11ae 0x8c2f583a48017 0x8e4220400f8006)))) (q (q (q (w 0x1cb43e7884b024e 0x19b4075842d007e 0xe9457a84b5098e 0x2400288df11c2) (w 0x8c00180110c2a 0x2372009c00b11a6 0x1f0401989970afa 0x88c07f802d0c9e)) (q (w 0xc9409e84cb0c6a 0x234c1d28001088a 0x23740c9800c8003 0x274060873b000e) (w 0x215c09983ff00d2 0x285c03e82470a5e 0x1e0bc80eb088a 0x12b426d83bf0099))) (q (q (w 0x96c0008867000e 0xb7c0758ca700d6 0xdb46658105074a 0x3ac216801103d6) (w 0x1447588df001e 0x4c00180230016 0x600481550012 0x236c1b683f9004d)) (q (w 0x1b8c47488d311c2 0xc00880010db2 0x23ac02080230012 0x4400480010d9e) (w 0x294000c00902aa 0x239c00081968007 0x6 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h27 h28 h36 h44 h58 h59 h64 h79 h92 h100 h111 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3783,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1083 21),(R u36 Z2016 36),Z2841⟩,⟨⟨Z289,Z3984,Z289,Z289⟩,Z1293,(R (R Z2222 u111 111) u123 123),(R u121 Z3150 121)⟩,⟨⟨(R Z506 u76 76),Z4077,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1549,Z2387,Z3325⟩,⟨(R Z829 u76 76),Z1811,(R u36 Z2659 36),Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),Z2053,(R Z2881 u64 64)⟩,⟨⟨Z372,(R Z4020 u20 20),Z372,Z372⟩,Z1379,(R u101 Z2307 101),(R Z3205 u122 122)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4118,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,(R u79 Z1599 79),Z2475,Z3403⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37),Z3652⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,(R u85 Z1171 85),(R u121 Z2109 121),Z2909⟩,⟨⟨(R u1 Z423 1),Z4039,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u85 Z1475 85),Z2343,(R (R Z3260 u111 111) u123 123)⟩,⟨⟨(R Z693 u16 16),Z4142,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u101 (R u65 Z1692 65) 101),Z2554,Z3452⟩,⟨Z980,(R u37 Z1913 37),Z2777,Z3707⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,Z1224,(R Z2168 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u12 Z470 12),(R Z4059 u27 27),(R u12 Z470 12),(R u12 Z470 12)⟩,Z1515,Z2365,Z3306⟩,⟨⟨Z723,Z4164,Z723,Z723⟩,Z1758,(R Z2618 u59 59),Z3524⟩,⟨(R u21 Z1057 21),(R u37 Z1960 37),Z2811,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u36 Z2023 36),Z2851⟩,⟨⟨Z300,Z3989,Z300,Z300⟩,(R (R Z1311 u28 28) u58 58),Z2261,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u12 Z521 12),Z4084,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1562,Z2399,Z3333⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1815 u100 100),Z2677,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1143 21),(R Z2060 u100 100),Z2886⟩,⟨⟨Z383,(R Z4025 u20 20),Z383,Z383⟩,(R u92 Z1425 92),(R u101 Z2322 101),(R Z3210 u122 122)⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,(R (R Z1627 u16 16) u28 28),(R Z2482 u111 111),Z3430⟩,⟨Z930,(R u101 Z1892 101),(R u101 (R u85 Z2742 85) 101),Z3658⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1191,(R (R Z2140 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z440 65),Z4045,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1487 85),Z2347,Z3292⟩,⟨⟨Z701,Z4148,Z701,Z701⟩,Z1712,(R Z2565 u58 58),Z3488⟩,⟨Z988,(R u101 Z1933 101),Z2792,Z3713⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3946,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1230,Z2188,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u12 Z474 12),(R Z4063 u27 27),(R u12 Z474 12),(R u12 Z474 12)⟩,Z1520,Z2369,Z3310⟩,⟨(R u79 Z771 79),(R u36 Z1770 36),Z2632,Z3546⟩,⟨(R u85 Z1064 85),(R u37 Z1971 37),Z2815,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1108 85),(R u36 Z2030 36),Z2856⟩,⟨⟨Z333,Z4000,Z333,Z333⟩,(R u92 Z1317 92),(R (R Z2275 u76 76) u100 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z554,(R Z4097 u60 60),Z554,Z554⟩,Z1588,Z2435,Z3341⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1834 36),Z2684,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R u57 Z2074 57),Z2891⟩,⟨⟨Z400,(R Z4029 u20 20),Z400,Z400⟩,(R u92 Z1435 92),Z2332,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z647 79),(R Z4130 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2486 u111 111),Z3436⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),Z2764,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1205 u20 20),Z2144,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z449 65),(R Z4050 u27 27),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1496,Z2351,Z3296⟩,⟨⟨Z714,Z4153,Z714,Z714⟩,(R u36 Z1727 36),(R Z2588 u122 122),Z3500⟩,⟨(R u92 Z1024 92),(R u101 Z1937 101),Z2796,Z3719⟩⟩,⟨⟨⟨Z247,Z3952,Z247,Z247⟩,(R Z1256 u27 27),(R (R Z2195 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨Z479,Z4069,Z479,Z479⟩,Z1540,Z2373,Z3315⟩,⟨(R (R u79 Z775 79) u111 111),(R u36 Z1775 36),(R Z2642 u123 123),Z3564⟩,⟨(R u85 Z1073 85),(R u101 Z1985 101),Z2826,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3820,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1112 85),Z2046,Z2863⟩,⟨⟨(R u79 Z344 79),(R Z4012 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u92 Z1369 92),(R u37 Z2287 37),Z3193⟩,⟨⟨Z558,Z4114,Z558,Z558⟩,(R u79 Z1595 79),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3384⟩,⟨(R Z906 u20 20),(R (R u36 Z1843 36) u44 44),(R Z2694 u100 100),Z3637⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),(R u121 Z2096 121),Z2901⟩,⟨⟨Z404,(R Z4033 u20 20),Z404,Z404⟩,(R u92 (R Z1446 u76 76) 92),Z2339,Z3246⟩,⟨⟨(R u79 Z660 79),Z4137,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u37 (R u1 Z1666 1) 37),Z2511,Z3445⟩,⟨Z969,(R u37 Z1908 37),Z2768,Z3677⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3908,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,Z2158,(R u121 Z2941 121)⟩,⟨⟨(R u12 Z460 12),(R Z4055 u27 27),(R u12 Z460 12),(R u12 Z460 12)⟩,Z1507,Z2358,Z3301⟩,⟨⟨Z719,Z4158,Z719,Z719⟩,Z1737,(R Z2593 u122 122),Z3517⟩,⟨(R u92 Z1035 92),(R u101 Z1941 101),Z2802,Z3733⟩⟩,⟨⟨⟨Z285,(R Z3958 u60 60),Z285,Z285⟩,(R u121 Z1277 121),(R (R Z2217 u111 111) u123 123),(R u121 Z3137 121)⟩,⟨⟨Z502,Z4073,Z502,Z502⟩,Z1545,Z2379,Z3319⟩,⟨(R u79 Z807 79),Z1791,Z2647,Z3570⟩,⟨(R u21 Z1078 21),(R u101 Z1997 101),Z2837,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1085 21),(R u36 Z2017 36),Z2842⟩,⟨⟨Z290,(R Z3985 u27 27),Z290,Z290⟩,Z1296,Z2250,Z3155⟩,⟨⟨(R Z509 u76 76),Z4078,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1552,Z2388,Z3327⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1812 u100 100),(R (R Z2669 u20 20) u60 60),Z3612⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1133 21),Z2057,(R Z2883 u64 64)⟩,⟨⟨(R Z374 u16 16),(R Z4021 u20 20),(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1393 u123 123),(R u101 Z2310 101),(R Z3206 u122 122)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4119,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1601,Z2477,Z3410⟩,⟨Z927,(R u101 Z1889 101),(R u37 (R u21 Z2719 21) 37),Z3653⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,Z2112,Z2910⟩,⟨⟨Z429,Z4040,Z429,Z429⟩,(R u85 Z1481 85),Z2344,(R (R Z3262 u111 111) u123 123)⟩,⟨⟨(R Z694 u16 16),(R Z4145 u60 60),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u101 (R u65 Z1698 65) 101),Z2560,Z3454⟩,⟨Z982,(R u37 Z1915 37),Z2778,Z3708⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R Z3943 u20 20),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1226,(R Z2169 u122 122),(R u92 Z3096 92)⟩,⟨⟨(R u12 Z471 12),(R Z4060 u27 27),(R u12 Z471 12),(R u12 Z471 12)⟩,Z1516,Z2366,Z3307⟩,⟨⟨(R u79 Z751 79),(R Z4165 u60 60),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z1760 u100 100),(R Z2619 u59 59),Z3525⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),Z2812,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3791,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1105 85),Z2025,Z2852⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3992,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2271 u76 76) u100 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4089,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R (R Z1579 u15 15) u27 27),(R Z2404 u15 15),Z3335⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1822 36),Z2678,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),Z2064,Z2887⟩,⟨⟨Z386,(R Z4026 u20 20),Z386,Z386⟩,(R u92 Z1427 92),(R Z2325 u111 111),Z3211⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4123,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R (R Z1628 u28 28) u64 64),(R Z2483 u111 111),Z3432⟩,⟨Z931,(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101),Z3660⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1196,(R (R Z2141 u44 44) u58 58),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z441 65),Z4046,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1488 85),Z2348,Z3293⟩,⟨⟨Z703,Z4150,Z703,Z703⟩,(R u36 Z1723 36),(R Z2567 u58 58),Z3491⟩,⟨(R u92 Z1017 92),(R u101 Z1934 101),Z2793,Z3715⟩⟩,⟨⟨⟨Z173,Z3948,Z173,Z173⟩,Z1235,(R (R Z2191 u44 44) u59 59),Z3105⟩,⟨⟨(R u12 Z475 12),(R Z4064 u27 27),(R u12 Z475 12),(R u12 Z475 12)⟩,Z1529,Z2370,Z3312⟩,⟨(R (R u79 Z772 79) u111 111),(R u36 Z1771 36),Z2636,Z3547⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),Z2816,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1109 85),Z2031,Z2858⟩,⟨⟨(R u79 Z334 79),Z4008,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 Z1325 92),Z2276,Z3186⟩,⟨⟨(R u79 Z555 79),(R Z4098 u60 60),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u79 Z1589 79),Z2437,Z3372⟩,⟨Z883,(R (R u36 Z1839 36) u44 44),Z2686,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1158 85),(R u57 Z2076 57),Z2893⟩,⟨⟨Z401,(R Z4030 u20 20),Z401,Z401⟩,(R u92 Z1438 92),Z2333,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z648 79),Z4131,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2487,Z3437⟩,⟨(R (R Z957 u20 20) u27 27),Z1905,Z2765,Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,Z2145,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z450 65),(R Z4051 u27 27),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1500,Z2353,Z3297⟩,⟨⟨Z715,Z4154,Z715,Z715⟩,(R u36 Z1728 36),(R Z2589 u122 122),Z3501⟩,⟨(R u92 Z1026 92),(R u101 Z1938 101),Z2797,Z3721⟩⟩,⟨⟨⟨Z262,Z3953,Z262,Z262⟩,(R u121 Z1265 121),Z2198,(R u57 Z3117 57)⟩,⟨⟨Z491,Z4070,Z491,Z491⟩,Z1541,Z2374,Z3316⟩,⟨(R (R u79 Z776 79) u111 111),Z1782,(R Z2644 u123 123),Z3566⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z2829,Z3764⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,Z1128,Z2047,Z2869⟩,⟨⟨(R u79 Z346 79),(R Z4017 u20 20),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u92 Z1370 92),(R u37 Z2291 37),Z3194⟩,⟨⟨(R Z562 u76 76),Z4115,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u79 Z1596 79),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3388⟩,⟨Z921,(R (R u36 Z1844 36) u44 44),(R Z2696 u100 100),Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),(R u121 Z2100 121),Z2906⟩,⟨⟨Z405,(R Z4034 u27 27),Z405,Z405⟩,(R u21 Z1458 21),Z2340,Z3252⟩,⟨⟨(R Z669 u69 69),(R Z4138 u60 60),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3446⟩,⟨Z970,(R u37 Z1909 37),Z2770,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3909,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1220,(R Z2164 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u12 Z462 12),(R Z4056 u27 27),(R u12 Z462 12),(R u12 Z462 12)⟩,Z1511,Z2359,Z3302⟩,⟨⟨Z720,Z4160,Z720,Z720⟩,Z1755,Z2594,Z3519⟩,⟨Z1038,Z1957,Z2803,Z3742⟩⟩,⟨⟨⟨Z286,Z3960,Z286,Z286⟩,(R u121 Z1280 121),(R (R Z2219 u111 111) u123 123),(R u121 Z3138 121)⟩,⟨⟨Z503,Z4074,Z503,Z503⟩,Z1546,Z2380,Z3321⟩,⟨(R u79 Z812 79),Z1808,Z2648,Z3606⟩,⟨(R u21 Z1080 21),(R u101 Z2000 101),Z2838,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1086 21),Z2019,Z2849⟩,⟨⟨Z293,(R Z3986 u27 27),Z293,Z293⟩,Z1305,Z2252,Z3158⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,Z1553,Z2390,Z3328⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1813 u100 100),Z2674,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R Z2058 u100 100),(R Z2884 u64 64)⟩,⟨⟨(R Z378 u16 16),(R Z4023 u20 20),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u92 Z1422 92),(R u101 Z2311 101),(R Z3207 u122 122)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4120,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1606,Z2478,Z3425⟩,⟨Z928,(R u101 Z1890 101),(R u37 (R u21 Z2720 21) 37),Z3654⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,Z2117,Z2911⟩,⟨⟨(R u65 Z434 65),Z4042,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1482 85),Z2345,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R Z697 u16 16),Z4146,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2562 u58 58),Z3456⟩,⟨Z983,Z1931,Z2790,Z3710⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3944,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1227,Z2170,(R u92 Z3097 92)⟩,⟨⟨(R u12 Z472 12),(R Z4061 u27 27),(R u12 Z472 12),(R u12 Z472 12)⟩,Z1518,Z2367,Z3308⟩,⟨⟨(R u79 Z752 79),(R Z4166 u60 60),(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z1761 u100 100),Z2626,Z3543⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),Z2813,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R u36 Z2028 36),Z2854⟩,⟨⟨(R u79 Z331 79),Z3996,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2273 u76 76) u100 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z550 79),Z4091,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1583,(R Z2406 u15 15),Z3337⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1825 36),Z2680,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1154,(R u57 Z2067 57),Z2888⟩,⟨⟨Z389,(R Z4027 u20 20),Z389,Z389⟩,(R u92 Z1429 92),Z2329,Z3231⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4124,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2484 u111 111),Z3433⟩,⟨Z932,(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101),Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1197,(R Z2142 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z443 65),(R Z4047 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1490 85),Z2349,Z3294⟩,⟨⟨Z708,(R Z4151 u60 60),Z708,Z708⟩,(R u36 Z1724 36),Z2579,Z3495⟩,⟨(R u92 Z1020 92),(R u101 Z1935 101),Z2794,Z3716⟩⟩,⟨⟨⟨Z179,Z3950,Z179,Z179⟩,(R u57 Z1242 57),(R (R Z2193 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨Z476,Z4066,Z476,Z476⟩,Z1533,Z2371,Z3313⟩,⟨(R (R u79 Z773 79) u111 111),(R u36 Z1773 36),Z2639,Z3560⟩,⟨(R u85 Z1068 85),(R u37 Z1974 37),Z2823,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1110 85),Z2035,Z2859⟩,⟨⟨(R u79 Z335 79),Z4010,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u92 Z1328 92),(R u37 Z2278 37),Z3187⟩,⟨⟨(R u79 Z556 79),Z4099,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u79 Z1591 79),(R (R Z2456 u44 44) u64 64),Z3375⟩,⟨Z901,(R (R u36 Z1840 36) u44 44),Z2688,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R u57 Z2080 57),Z2896⟩,⟨⟨Z402,(R (R Z4031 u20 20) u60 60),Z402,Z402⟩,(R u92 (R Z1441 u76 76) 92),Z2335,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z651,Z4133,Z651,Z651⟩,(R u92 Z1644 92),Z2488,Z3439⟩,⟨(R (R Z960 u20 20) u27 27),(R u37 Z1906 37),Z2766,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3900 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1215,Z2152,(R u121 Z2939 121)⟩,⟨⟨Z455,(R Z4052 u27 27),Z455,Z455⟩,Z1501,Z2354,Z3298⟩,⟨⟨Z716,(R Z4156 u60 60),Z716,Z716⟩,Z1729,(R Z2591 u122 122),Z3505⟩,⟨(R u92 Z1029 92),(R u101 Z1939 101),Z2798,Z3722⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3954,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1271 121),Z2205,(R u57 Z3118 57)⟩,⟨⟨Z492,Z4071,Z492,Z492⟩,Z1542,Z2375,Z3317⟩,⟨(R u79 Z805 79),Z1783,(R Z2645 u123 123),Z3568⟩,⟨Z1076,(R u101 Z1988 101),Z2830,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1129,Z2051,Z2872⟩,⟨⟨(R Z349 u69 69),(R (R Z4018 u20 20) u27 27),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1372 92),(R u37 Z2296 37),Z3198⟩,⟨⟨(R u12 Z567 12),Z4116,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1597,Z2472,Z3395⟩,⟨Z922,(R u37 Z1873 37),(R Z2699 u100 100),Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),(R u121 Z2102 121),Z2907⟩,⟨⟨(R u1 Z417 1),Z4035,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1461 21),Z2341,(R (R Z3258 u111 111) u123 123)⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,(R u37 (R u1 Z1677 1) 37),Z2537,Z3447⟩,⟨Z971,(R u37 Z1910 37),Z2771,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3914,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z463 12),(R Z4057 u27 27),(R u12 Z463 12),(R u12 Z463 12)⟩,Z1512,Z2361,Z3303⟩,⟨⟨Z721,(R Z4162 u60 60),Z721,Z721⟩,Z1756,(R Z2615 u59 59),Z3521⟩,⟨(R u21 Z1044 21),Z1958,Z2804,Z3746⟩⟩,⟨⟨⟨Z287,(R Z3981 u20 20),Z287,Z287⟩,Z1282,(R Z2220 u123 123),(R u121 Z3143 121)⟩,⟨⟨Z504,Z4075,Z504,Z504⟩,Z1547,Z2383,Z3322⟩,⟨Z817,Z1809,(R u36 Z2650 36),Z3608⟩,⟨(R u21 Z1081 21),(R Z2009 u111 111),Z2839,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u36 Z2022 36),Z2850⟩,⟨⟨(R Z298 u69 69),Z3988,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1310 u28 28) u58 58),Z2255,Z3178⟩,⟨⟨(R u12 Z516 12),Z4082,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1557,Z2394,Z3331⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1814 u100 100),Z2675,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),(R Z2059 u100 100),(R Z2885 u64 64)⟩,⟨⟨(R Z379 u16 16),(R Z4024 u20 20),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u92 Z1424 92),(R u101 Z2320 101),(R Z3209 u122 122)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4121 u60 60),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1608,Z2479,Z3427⟩,⟨Z929,(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101),Z3656⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1190,(R (R Z2138 u44 44) u58 58),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z437 65),Z4044,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1484 85),Z2346,Z3291⟩,⟨⟨Z698,Z4147,Z698,Z698⟩,(R u101 (R u65 Z1704 65) 101),(R Z2563 u58 58),Z3458⟩,⟨Z985,(R u101 Z1932 101),Z2791,Z3712⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R Z3945 u27 27),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1229,Z2183,(R u92 Z3098 92)⟩,⟨⟨(R u12 Z473 12),(R (R Z4062 u27 27) u60 60),(R u12 Z473 12),(R u12 Z473 12)⟩,Z1519,Z2368,Z3309⟩,⟨⟨(R u79 Z756 79),Z4167,(R u79 Z756 79),(R u79 Z756 79)⟩,Z1765,Z2630,Z3545⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),Z2814,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),(R u36 Z2029 36),Z2855⟩,⟨⟨Z332,Z3998,Z332,Z332⟩,(R u92 Z1316 92),(R (R Z2274 u76 76) u100 100),(R Z3183 u58 58)⟩,⟨⟨(R u79 Z551 79),Z4095,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1586,(R Z2408 u15 15),Z3339⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1831 36),Z2682,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R u57 Z2070 57),Z2889⟩,⟨⟨Z393,(R Z4028 u20 20),Z393,Z393⟩,(R u92 Z1433 92),Z2330,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z645 79),Z4129,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1630 u16 16) u64 64),(R Z2485 u111 111),Z3434⟩,⟨Z934,(R u101 Z1898 101),Z2753,Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1202,(R (R Z2143 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z446 65),Z4049,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1493 85),Z2350,Z3295⟩,⟨⟨Z709,Z4152,Z709,Z709⟩,(R u36 Z1726 36),Z2586,Z3496⟩,⟨(R u92 Z1023 92),(R u101 Z1936 101),Z2795,Z3718⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3951,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨Z478,Z4068,Z478,Z478⟩,Z1536,Z2372,Z3314⟩,⟨(R (R u79 Z774 79) u111 111),(R u36 Z1774 36),(R Z2641 u123 123),Z3563⟩,⟨(R u85 Z1069 85),Z1983,Z2824,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),Z2045,Z2862⟩,⟨⟨(R u79 Z343 79),(R Z4011 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1339 u122 122),(R u37 Z2281 37),Z3188⟩,⟨⟨(R u79 Z557 79),Z4101,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1592,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3378⟩,⟨Z903,(R (R u36 Z1842 36) u44 44),Z2691,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u121 Z2093 121),Z2897⟩,⟨⟨Z403,(R Z4032 u20 20),Z403,Z403⟩,(R u92 (R Z1443 u76 76) 92),Z2336,Z3239⟩,⟨⟨Z654,Z4134,Z654,Z654⟩,(R u92 Z1651 92),(R u57 Z2490 57),Z3441⟩,⟨Z967,(R u37 Z1907 37),Z2767,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3902 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1216,Z2154,(R u121 Z2940 121)⟩,⟨⟨Z459,(R Z4054 u27 27),Z459,Z459⟩,Z1504,Z2356,Z3300⟩,⟨⟨Z718,(R Z4157 u60 60),Z718,Z718⟩,Z1732,(R Z2592 u122 122),Z3506⟩,⟨(R u92 Z1033 92),(R u101 Z1940 101),Z2799,Z3724⟩⟩,⟨⟨⟨Z284,Z3957,Z284,Z284⟩,(R u121 Z1274 121),Z2211,(R u121 Z3132 121)⟩,⟨⟨Z495,Z4072,Z495,Z495⟩,Z1544,Z2377,Z3318⟩,⟨(R u79 Z806 79),Z1785,(R Z2646 u123 123),Z3569⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),Z2832,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),Z2052,(R Z2880 u64 64)⟩,⟨⟨Z353,(R Z4019 u20 20),Z353,Z353⟩,(R u92 Z1375 92),Z2299,Z3199⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4117,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,(R u79 Z1598 79),Z2474,Z3399⟩,⟨Z924,(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37),Z3649⟩⟩,⟨⟨⟨Z87,Z3876,Z87,Z87⟩,(R u85 Z1170 85),(R u121 Z2106 121),Z2908⟩,⟨⟨(R u1 Z421 1),Z4037,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1467 21),Z2342,(R Z3259 u123 123)⟩,⟨⟨(R Z692 u16 16),Z4140,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u37 (R u1 Z1678 1) 37),Z2541,Z3449⟩,⟨Z972,(R u37 Z1911 37),Z2776,Z3689⟩⟩,⟨⟨⟨Z139,(R Z3915 u60 60),Z139,Z139⟩,Z1222,(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z469,(R Z4058 u27 27),Z469,Z469⟩,Z1513,Z2362,Z3304⟩,⟨⟨Z722,Z4163,Z722,Z722⟩,Z1757,(R Z2616 u59 59),Z3522⟩,⟨(R u21 Z1046 21),(R u37 Z1959 37),Z2806,Z3747⟩⟩,⟨⟨⟨Z288,(R Z3982 u20 20),Z288,Z288⟩,Z1288,(R (R Z2221 u111 111) u123 123),(R u121 Z3144 121)⟩,⟨⟨Z505,(R Z4076 u60 60),Z505,Z505⟩,Z1548,Z2385,Z3323⟩,⟨Z818,Z1810,(R u36 Z2653 36),Z3609⟩,⟨(R u21 Z1082 21),Z2011,Z2840,Z3782⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
