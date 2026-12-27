import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (lf 155655) (lf 106115557073053) (lf 1013431976714764496) (lf 3211615)) (node (lf 117108525670547) (lf 127008023044231) (lf 139104396091621) (lf 105562780467216)) (node (lf 1351717) (lf 62128917192781) (lf 16712016089) (lf 123157382692916)) (node (lf 11216124826914795126800) (lf 68725718605853) (lf 3195179) (lf 138553498501216))) (node (node (lf 13221601413) (lf 12953575611) (lf 1892455) (lf 3539301)) (node (lf 18790662152) (lf 1695949) (lf 110620845065368920025317422) (lf 131951865233436)) (node (lf 11879653543) (lf 5839167571) (lf 1720444884832075838) (lf 12885778496)) (node (lf 483379) (lf 121510733455517) (lf 3522869) (lf 16913358972))) (node (node (lf 92918464454791) (lf 12953575601) (lf 1908841) (lf 3375473)) (node (lf 1279072875734867994) (lf 7315628109) (lf 62129856946257) (lf 15033172003)) (node (lf 7315234853) (lf 52232641372183) (lf 3326211) (lf 16107044931)) (node (lf 16711688361) (lf 69825498701911) (lf 3506497) (lf 16711688361))) (node (node (lf 13892968591) (lf 6778560517) (lf 909419) (lf 3391869)) (node (lf 999903581619568782) (lf 14027448519) (lf 1007667) (lf 14228455508)) (node (lf 91277957943850287122137102) (lf 136354476007636) (lf 3490073) (lf 139652204838996)) (node (lf 68723570860085) (lf 140202699612375) (lf 3457359) (lf 68723570860085)))) (node (node (node (lf 1597573) (lf 139100905971869) (lf 1013431976446263456) (lf 3440993)) (node (lf 1237015) (lf 4765294601) (lf 132507057627309) (lf 16644177936)) (node (lf 10773348923200854310916) (lf 7583965201) (lf 8523833435) (lf 15772057652)) (node (lf 106114751766697) (lf 68725987057741) (lf 3326251) (lf 16644866148))) (node (node (lf 4765048839) (lf 17114341567) (lf 61029808136231) (lf 3457383)) (node (lf 2293768) (lf 1794255) (lf 132507192058063) (lf 1376291)) (node (lf 483375) (lf 5839151123) (lf 17114710238) (lf 138551351017536)) (node (lf 1387141674136125476) (lf 123709890928797) (lf 3473719) (lf 138554572243056))) (node (node (lf 9887797121270329483268) (lf 565315) (lf 7584161893) (lf 3482023)) (node (lf 8117288054694580748428) (lf 15906480269) (lf 13577312605488510992432) (lf 1335403)) (node (lf 15906218125) (lf 1540282755446259734) (lf 3482023) (lf 16912449603)) (node (lf 1531963) (lf 12913153249393756520526) (lf 3375433) (lf 1531963))) (node (node (lf 44531361882121) (lf 125907840311429) (lf 1958123) (lf 3506557)) (node (lf 15100813469) (lf 14966972615) (lf 1666398938913718322) (lf 15436415078)) (node (lf 16040452263) (lf 6241869851) (lf 3375389) (lf 14362173526)) (node (lf 35738221912093) (lf 14967038159) (lf 3473749) (lf 35738221912093)))) (node (node (node (lf 1597587) (lf 4362592315) (lf 1876069) (lf 3539297)) (node (lf 5838659591) (lf 7047094281) (lf 69826572574823) (lf 11275567132)) (node (lf 1368103) (lf 132505178595473) (lf 1711436586065690716) (lf 139650057355316)) (node (lf 132504104607917) (lf 51132995575837) (lf 3244337) (lf 131956831289446))) (node (node (lf 13356032135) (lf 1581121) (lf 13208364209916567142438) (lf 3244397)) (node (lf 12550643867) (lf 1679437) (lf 140203773452495) (lf 12885426211)) (node (lf 1532079) (lf 186923151433810) (lf 140203706269886) (lf 14362894422)) (node (lf 4228177943) (lf 121510330736797) (lf 3277117) (lf 139654889193596))) (node (node (lf 95118293049477) (lf 1614019) (lf 136905372803303) (lf 3391859)) (node (lf 10805797015) (lf 6376005711) (lf 1085498367919587536) (lf 16912449571)) (node (lf 4228259887) (lf 122060287959190) (lf 3178765) (lf 123159530176596)) (node (lf 94905178124558541550665754) (lf 140202833862875) (lf 3490121) (lf 94905178124558541550665754))) (node (node (lf 7674566190327676371080) (lf 5839118407) (lf 62129722662957) (lf 3408255)) (node (lf 106113677893777) (lf 8781650092566125265038) (lf 2039989) (lf 2031784)) (node (lf 8781505959783715618958) (lf 14967087323) (lf 3178789) (lf 138552827412566)) (node (lf 68723570810925) (lf 53332690051153) (lf 3408215) (lf 68723570810925)))) (node (node (node (lf 2483101701) (lf 69823350956079) (lf 13134568226422340206628) (lf 3391845)) (node (lf 14429642899) (lf 1477237857751433224) (lf 69826572574767) (lf 116558702215196)) (node (lf 127005338443943) (lf 132506252353681) (lf 1711436585126035516) (lf 117660629778496)) (node (lf 132504104607889) (lf 105181121531399715726917660) (lf 3391797) (lf 16107044971))) (node (node (lf 73735) (lf 175926223028284) (lf 130857454854342) (lf 3244399)) (node (lf 14698373275) (lf 5436448781) (lf 8855513644349823500462) (lf 14227767331)) (node (lf 4094042157) (lf 121510599237829) (lf 3227907) (lf 15435874371)) (node (lf 170428463366166) (lf 1826911) (lf 3375425) (lf 170428463366166))) (node (node (lf 113809185431687) (lf 6778626117) (lf 132506789388457) (lf 3449251)) (node (lf 12819062927) (lf 5302181903) (lf 1085498367650955440) (lf 12080971828)) (node (lf 7449468967) (lf 136903762043093) (lf 3375385) (lf 15772319828)) (node (lf 35738222026805) (lf 15101321431) (lf 3244363) (lf 35738222026805))) (node (node (lf 1812127763) (lf 6912794631) (lf 68726792429613) (lf 3539327)) (node (lf 319523) (lf 62128917192783) (lf 1876181) (lf 12080144436)) (node (lf 35737416605713) (lf 68725987057755) (lf 3211559) (lf 15033262176)) (node (lf 106115557187741) (lf 1585320401457348688) (lf 3539287) (lf 106115557187741))))) (node (node (node (node (lf 9518817198302440767492) (lf 139101174472877) (lf 8302034753247350751392) (lf 3318163)) (node (lf 99516339626117) (lf 963883583311200390) (lf 132507057823917) (lf 116557896908816)) (node (lf 55528894341157) (lf 53331750395921) (lf 8523849851) (lf 125356405981236)) (node (lf 106114751783081) (lf 53332555767885) (lf 3244331) (lf 139653010145376))) (node (node (lf 1105927) (lf 140200686117051) (lf 61029942616135) (lf 3359079)) (node (lf 2293782) (lf 1679555) (lf 110621361578709332567638062) (lf 16644276252)) (node (lf 8560081976655523119240) (lf 6107603027) (lf 1720444884831944766) (lf 15772155968)) (node (lf 417811) (lf 139103053766813) (lf 3359031) (lf 17046683755))) (node (node (lf 92918464454789) (lf 12953559217) (lf 62129454243941) (lf 3408241)) (node (lf 1279072875734867980) (lf 14832771277) (lf 62129856946225) (lf 15033720928)) (node (lf 7315365933) (lf 1540282755446358086) (lf 3350935) (lf 16107724912)) (node (lf 12886376616) (lf 69825498701903) (lf 3522881) (lf 12886376616))) (node (node (lf 927837190414786694) (lf 55531042086981) (lf 876643) (lf 3416479)) (node (lf 999903581619536014) (lf 14966989007) (lf 811091) (lf 14362673238)) (node (lf 11879702695) (lf 1794139) (lf 3522841) (lf 123159664394326)) (node (lf 35738221977645) (lf 14967070935) (lf 3375445) (lf 35738221977645)))) (node (node (node (lf 1335431) (lf 139100905906333) (lf 1013430876934635680) (lf 3473761)) (node (lf 188435) (lf 5436399625) (lf 8855504637150434525356) (lf 138548129792016)) (node (lf 99517413531813) (lf 62128917192721) (lf 8523833403) (lf 131953475846196)) (node (lf 97318390276241) (lf 53332555702301) (lf 3457327) (lf 138553766936676))) (node (node (lf 13355786375) (lf 17114325179) (lf 13208364209916567371846) (lf 3506535)) (node (lf 1269787) (lf 1925327) (lf 132507192058031) (lf 1376419)) (node (lf 10994736881380318609442) (lf 6107586579) (lf 17114710206) (lf 139650862661696)) (node (lf 169328817643570) (lf 139103322218701) (lf 3506487) (lf 139654083887216))) (node (node (lf 86321394720901) (lf 581699) (lf 132506789404901) (lf 3506545)) (node (lf 8117414157133615939732) (lf 8707854109071898083468) (lf 111225344864161882050265136) (lf 16107462768)) (node (lf 8707709976289488437388) (lf 12617996332616565440534) (lf 3514795) (lf 16913031292)) (node (lf 4228358203) (lf 12913288357932669026382) (lf 3408201) (lf 4228358203))) (node (node (lf 44533509398537) (lf 954875284410613892) (lf 1941613) (lf 3539325)) (node (lf 12953329809) (lf 16040714439) (lf 2072825) (lf 1376363)) (node (lf 12819226767) (lf 6376087635) (lf 3440925) (lf 15772336214)) (node (lf 68723839311917) (lf 17114587351) (lf 3490133) (lf 68723839311917)))) (node (node (node (lf 873787397950718084) (lf 69823350956091) (lf 59930162520101) (lf 3228003)) (node (lf 712727) (lf 1477237857751449668) (lf 62129856897103) (lf 98966515908636)) (node (lf 6912598055) (lf 132506252353741) (lf 1711436586065690684) (lf 12885450816)) (node (lf 106114751733905) (lf 68725718556701) (lf 3309873) (lf 16644882534))) (node (node (lf 7305658333200028598407) (lf 35738356260913) (lf 13208364209366475784230) (lf 3309933)) (node (lf 14698127515) (lf 5436448837) (lf 140203773452463) (lf 12886237248)) (node (lf 1053944579064430754) (lf 186922681647172) (lf 3162371) (lf 15033172035)) (node (lf 170428463464486) (lf 139103053652125) (lf 3309885) (lf 170428463464486))) (node (node (lf 112710479093893) (lf 1630403) (lf 132506789404841) (lf 3506547)) (node (lf 12819112087) (lf 7449747535) (lf 1085498367919587504) (lf 16912769148)) (node (lf 7449485359) (lf 118761685827734) (lf 3244301) (lf 125358553464916)) (node (lf 12819325083) (lf 15101321435) (lf 3539273) (lf 12819325083))) (node (node (lf 7674638256168252850316) (lf 6912860231) (lf 68727060930637) (lf 3441023)) (node (lf 123705863938193) (lf 1712209) (lf 2072805) (lf 16912810108)) (node (lf 1450033) (lf 122060556427418) (lf 3227941) (lf 139652339056726)) (node (lf 68723570810909) (lf 1585320401457348688) (lf 3424599) (lf 68723570810909)))) (node (node (node (lf 4630585349) (lf 8523341883) (lf 13134550210374361710628) (lf 3424613)) (node (lf 14429642887) (lf 745549) (lf 69826438291535) (lf 123155772080156)) (node (lf 127004935774343) (lf 1080987069898670284) (lf 139104060407996) (lf 123158187999296)) (node (lf 434227) (lf 123709890978005) (lf 3424565) (lf 2031723))) (node (node (lf 1140924421) (lf 175926223028272) (lf 130857454854310) (lf 3285391)) (node (lf 981886983818403986) (lf 6241755205) (lf 9372026984762365821102) (lf 14228414548)) (node (lf 3288702989) (lf 990910679573102740) (lf 3252619) (lf 15436636262)) (node (lf 12953493673) (lf 53332690034775) (lf 3408193) (lf 12953493673))) (node (node (lf 11745239183) (lf 5167947781) (lf 136905372803241) (lf 3187075)) (node (lf 855771900466610318) (lf 7449862223) (lf 1085497268139327664) (lf 12886278208)) (node (lf 4228243471) (lf 136904298930391) (lf 3408153) (lf 131955623329876)) (node (lf 35738222026781) (lf 140202833862863) (lf 3293515) (lf 35738222026781))) (node (node (lf 10403111059) (lf 56630687948871) (lf 110016382146554406048989228) (lf 85771570872336)) (node (lf 417827) (lf 53331750412305) (lf 1876149) (lf 13087703092)) (node (lf 62126769446957) (lf 53332555816989) (lf 3227943) (lf 15772418144)) (node (lf 139101174472891) (lf 193520556818512) (lf 3178845) (lf 139101174472891))))) (node (node (node (node (lf 1106053) (lf 139101174472861) (lf 1013431976714764448) (lf 3375457)) (node (lf 117108525670533) (lf 1035941177349128326) (lf 139104396091597) (lf 117657408552976)) (node (lf 55528894275589) (lf 7584096337) (lf 8389615707) (lf 126455917625396)) (node (lf 97318524493969) (lf 68725987057749) (lf 3260715) (lf 126459138850916))) (node (node (lf 1543577607) (lf 12953575599) (lf 61029942616103) (lf 3408231)) (node (lf 18790662152) (lf 1794253) (lf 110621361574202983892762670) (lf 138548935098396)) (node (lf 385069) (lf 5704933395) (lf 1720444884026638398) (lf 131954281152576)) (node (lf 1482805) (lf 123709890928845) (lf 3408183) (lf 17047576702))) (node (node (lf 15944059559941) (lf 869299194305052832) (lf 7047274597) (lf 3441009)) (node (lf 103914386186381) (lf 15906513101) (lf 62129856716849) (lf 15302156388)) (node (lf 15906250925) (lf 1540282755446358038) (lf 3416479) (lf 2031683)) (node (lf 16644571316) (lf 69825364451415) (lf 3547567) (lf 16644571316))) (node (node (lf 1187857) (lf 55531042021381) (lf 1007723) (lf 3441021)) (node (lf 10805813393) (lf 16040730831) (lf 811059) (lf 15033761888)) (node (lf 12819243183) (lf 6376104027) (lf 3244315) (lf 125358687682646)) (node (lf 35738221977629) (lf 17114587355) (lf 3391829) (lf 35738221977629)))) (node (node (node (lf 1597575) (lf 9298010295745849426076) (lf 6913040483) (lf 3490145)) (node (lf 5838659603) (lf 5436383241) (lf 9298226494919463764140) (lf 139647641436176)) (node (lf 125905692598437) (lf 132506252353743) (lf 2072701) (lf 16644472884)) (node (lf 132503030833321) (lf 68725987057693) (lf 3178801) (lf 139653278580836))) (node (node (lf 13355835527) (lf 17114325167) (lf 13208364209916567371814) (lf 3539303)) (node (lf 1270064576834265106) (lf 1794243) (lf 140203907735759) (lf 12080021539)) (node (lf 1433773) (lf 1744981) (lf 17114579134) (lf 14227767363)) (node (lf 169328347856932) (lf 123709890863261) (lf 3522871) (lf 16913465468))) (node (node (lf 95118293082253) (lf 680003) (lf 136904835916005) (lf 3539313)) (node (lf 8117414157133615939724) (lf 1695823) (lf 13577312605488242360368) (lf 2031651)) (node (lf 1433647) (lf 122060287959238) (lf 3547567) (lf 17047249022)) (node (lf 4228341787) (lf 12913288357382577635406) (lf 3424585) (lf 4228341787))) (node (node (lf 10035389090457605750792) (lf 1026932878448541828) (lf 68727060930661) (lf 3359103)) (node (lf 15100813457) (lf 13893165199) (lf 2040037) (lf 1925288)) (node (lf 16040583343) (lf 6376087579) (lf 3490077) (lf 131955757547606)) (node (lf 68723839311901) (lf 17114587343) (lf 3539285) (lf 68723839311901)))) (node (node (node (lf 1089541) (lf 4362592303) (lf 59930430971941) (lf 3342691)) (node (lf 5838659603) (lf 1477237857080344584) (lf 62129856897071) (lf 105563585773596)) (node (lf 6912532487) (lf 123709085556881) (lf 1711436586065559612) (lf 13087801408)) (node (lf 132504104607913) (lf 68725718491165) (lf 3326257) (lf 138553901154406))) (node (node (lf 1122313) (lf 1441187619047702576) (lf 128108608413863) (lf 3342701)) (node (lf 120409073885339) (lf 6241787981) (lf 131407143362735) (lf 548899)) (node (lf 1417261) (lf 1531274456545771588) (lf 3187075) (lf 15033983072)) (node (lf 170428463464470) (lf 9298167940976811344076) (lf 3277119) (lf 170428463464470))) (node (node (lf 1216014783430647814) (lf 1613893) (lf 136904835915945) (lf 3539315)) (node (lf 10403111055) (lf 6375989319) (lf 8892402629997261095088) (lf 17046683683)) (node (lf 4228243495) (lf 122060220711062) (lf 3244303) (lf 126458065109076)) (node (lf 104466222637210) (lf 123710025162959) (lf 3162443) (lf 104466222637210))) (node (node (lf 7674638256168252850312) (lf 6912925767) (lf 68727060930605) (lf 3473791)) (node (lf 123708011454621) (lf 6510223439) (lf 2072789) (lf 17047027838)) (node (lf 35737416622097) (lf 1810525) (lf 3309861) (lf 125359358771296)) (node (lf 95509714830349899919622172) (lf 1585320401457348688) (lf 3473751) (lf 95509714830349899919622172)))) (node (node (node (lf 4630814725) (lf 8523341871) (lf 13134568226422339960868) (lf 3457381)) (node (lf 117657878806662) (lf 745551) (lf 69826438291503) (lf 125354795368476)) (node (lf 783718705347707014) (lf 1008921229322190992) (lf 2089087) (lf 125357211287616)) (node (lf 3959857203) (lf 139103322218715) (lf 3473717) (lf 2031851))) (node (node (lf 73733) (lf 175926223011888) (lf 1071984270166769830) (lf 3309935)) (node (lf 1286173) (lf 7315497029) (lf 9372022478413690945710) (lf 14362001443)) (node (lf 7315267629) (lf 1761367) (lf 3260675) (lf 876611)) (node (lf 16711688373) (lf 69825498701915) (lf 3440961) (lf 16711688373))) (node (node (lf 13892722831) (lf 6778691653) (lf 1117024664621465828) (lf 3219847)) (node (lf 999887088542466190) (lf 7449731087) (lf 1007715) (lf 1376323)) (node (lf 7449600047) (lf 136904298930389) (lf 3424537) (lf 16644735060)) (node (lf 68723839311931) (lf 15101321423) (lf 3342667) (lf 68723839311931))) (node (node (lf 84672462880915) (lf 98531217821735768159698950) (lf 110016824881924623630434348) (lf 11275468816)) (node (lf 811043) (lf 6510223437) (lf 1745077) (lf 116560312827956)) (node (lf 62126769446929) (lf 68725718605909) (lf 3309863) (lf 131956428636256)) (node (lf 103916399665309) (lf 193520556802128) (lf 3277149) (lf 103916399665309))))) (node (node (node (node (lf 1335429) (lf 103915996946589) (lf 1013431976714698912) (lf 3408225)) (node (lf 117110136348821) (lf 5436399685) (lf 139104396091565) (lf 123154966773776)) (node (lf 10773132750418740527108) (lf 6510223377) (lf 8389615675) (lf 12080472116)) (node (lf 106114751783057) (lf 53332555767837) (lf 3309867) (lf 15301697636))) (node (node (lf 2617319431) (lf 140200686117039) (lf 61029808365607) (lf 3424615)) (node (lf 18790662152) (lf 1695939) (lf 140203907735783) (lf 139648446742556)) (node (lf 483373) (lf 6107619411) (lf 14093884496544365527102) (lf 16644571200)) (node (lf 1387141674136125476) (lf 139103322218709) (lf 3424567) (lf 16644964464))) (node (node (lf 42333143965709) (lf 1597507) (lf 7584161895) (lf 3457393)) (node (lf 6936696433977169445004) (lf 13758931085) (lf 13577312605488510992464) (lf 15436374118)) (node (lf 15906349229) (lf 1540278906820018198) (lf 3449251) (lf 2031811)) (node (lf 16644473000) (lf 69825364418639) (lf 3227975) (lf 16644473000))) (node (node (lf 26939175854089) (lf 117111747289221) (lf 1941739) (lf 3473789)) (node (lf 12953329821) (lf 14027448463) (lf 679987) (lf 15302197348)) (node (lf 12819226791) (lf 6241869907) (lf 3277083) (lf 126458199326806)) (node (lf 68723839311925) (lf 140202699579599) (lf 3424597) (lf 68723839311925)))) (node (node (node (lf 1335443) (lf 1564735) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 188423) (lf 7046995977) (lf 1957999) (lf 10940022812)) (node (lf 125905424130181) (lf 123709085573265) (lf 68726792364093) (lf 138550545711156)) (node (lf 106114751766673) (lf 68725718556749) (lf 3211569) (lf 15435915366))) (node (node (lf 13355901063) (lf 1144019871287689390) (lf 13208337187768711561254) (lf 3178861)) (node (lf 10537361555) (lf 1053962173398220994) (lf 140203907735727) (lf 12080930868)) (node (lf 1433763) (lf 1531274456545771588) (lf 140203706269886) (lf 14228676692)) (node (lf 169328817643556) (lf 139103322218653) (lf 3359035) (lf 17047683198))) (node (node (lf 112710479126669) (lf 811075) (lf 128108608659625) (lf 3359091)) (node (lf 8117414157133615890572) (lf 5436465223) (lf 13577312604388730732592) (lf 2031779)) (node (lf 3288719399) (lf 999917878962077846) (lf 3383707) (lf 117661971955796)) (node (lf 8254873627) (lf 123710025195735) (lf 3457353) (lf 8254873627))) (node (node (lf 6493974569610265067656) (lf 1630279) (lf 62129722662989) (lf 3383707)) (node (lf 15101075617) (lf 16040714383) (lf 2040021) (lf 16107503728)) (node (lf 16040452239) (lf 8255135771) (lf 3522845) (lf 16644751446)) (node (lf 33538661785629) (lf 1843297) (lf 3359063) (lf 33538661785629)))) (node (node (node (lf 872488965) (lf 8523358271) (lf 13134568226422340206660) (lf 3375461)) (node (lf 5838659591) (lf 1477237857751449608) (lf 69826572574799) (lf 13087506460)) (node (lf 10847144907794593103878) (lf 132505178579089) (lf 14020088513050138345532) (lf 116561118134336)) (node (lf 132503030800529) (lf 105180088500219139439820828) (lf 3375413) (lf 139653412798566))) (node (node (lf 1140924423) (lf 1441187619047702576) (lf 131407143297191) (lf 3211631)) (node (lf 14698111123) (lf 7315529805) (lf 9372026984762366017710) (lf 1335363)) (node (lf 3288703013) (lf 186923151433796) (lf 3195139) (lf 15302418532)) (node (lf 170427658059798) (lf 9298154428528259072156) (lf 3350935) (lf 170427658059798))) (node (node (lf 9731956871) (lf 5704884293) (lf 136905372803301) (lf 3252619)) (node (lf 12819062935) (lf 7449731143) (lf 1085498367919390896) (lf 17046986878)) (node (lf 3154436111) (lf 123709622509781) (lf 3457297) (lf 14227955796)) (node (lf 1548349) (lf 140202833862871) (lf 3195211) (lf 1548349))) (node (node (lf 7674638256168252833928) (lf 5839052807) (lf 68726792429645) (lf 3506559)) (node (lf 303139) (lf 7583965263) (lf 2072757) (lf 105565196386356)) (node (lf 62126769446959) (lf 53332555817045) (lf 3326245) (lf 126458870415456)) (node (lf 95509714816837451367415836) (lf 193520556818524) (lf 3490135) (lf 95509714816837451367415836)))) (node (node (node (lf 10000375941) (lf 11732696719620923932718) (lf 1062977070777794724) (lf 3506533)) (node (lf 18790662152) (lf 12175328519692063703106) (lf 69826438094895) (lf 10469859356)) (node (lf 1035923583015338118) (lf 1080978823360118928) (lf 1720444884832075870) (lf 126456722931776)) (node (lf 3557187603) (lf 123709890977949) (lf 3506485) (lf 16912449643))) (node (node (lf 139273) (lf 12953575613) (lf 127558852591782) (lf 3342703)) (node (lf 1279072873654468620) (lf 5167947789) (lf 1974385) (lf 14362632278)) (node (lf 4094009381) (lf 52232641470535) (lf 3293443) (lf 1597547)) (node (lf 16711590057) (lf 53332690001999) (lf 3473729) (lf 16711590057))) (node (node (lf 11745222791) (lf 5704818693) (lf 893035) (lf 3375485)) (node (lf 999903581619568790) (lf 100949364644900102929432590) (lf 1007699) (lf 1597608)) (node (lf 7449468943) (lf 136354006221012) (lf 3473689) (lf 138552693194836)) (node (lf 33539064504349) (lf 17114603743) (lf 3359055) (lf 33539064504349))) (node (node (lf 99516339626131) (lf 127008023109831) (lf 110016824868412175078228012) (lf 98965710602256)) (node (lf 1368227) (lf 7583965261) (lf 2040041) (lf 117659824472116)) (node (lf 11215908654132681342992) (lf 51133398294557) (lf 3162411) (lf 16644833376)) (node (lf 139100906021021) (lf 123709890961617) (lf 3342685) (lf 139100906021021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18223d9c2750685 0x148a3dac55d0cb2 0xc841a247b78a06 0x144426f832e8f73) (w 0x152433285e90f77 0x107430d861d0a8e 0x1076236825d0892 0x88e11182270265)) (q (w 0x1862113c4df0a45 0x1ef632185498cc6 0x15642a785ef0691 0x6aa3e0c0a70f7f) (w 0xf9c1a647c38336 0x1f1633785ee87cf 0x15643e3c66f0b45 0x66c05181b50f93))) (q (q (w 0x1f3633186608f97 0xfdc28887cf8c0e 0x14d42b881088fa3 0x28a3e9c0030a66) (w 0x124429047d58126 0x1f663e285588faf 0x1f6e29184e10369 0x151c2a586730b56)) (q (w 0xd123eec5f30bee 0x66c0da47df89ce 0x1f8e19083308fc3 0x197c3f2c66f0cd9) (w 0x1fa63e686428fcf 0x6aa3f5c4c70a22 0x1fbe27387ed83ca 0x1fc627884f70f59)))) (q (q (q (w 0x88611082250265 0x178a3f9c40d0855 0x1c9a3fac5ef0cde 0x15aa3fbc77f01de) (w 0x30c3fcc59b0cb2 0x193c27441a7834e 0x198c2dd47fb8a9e 0x1ffe32e85d68ffb)) (q (w 0x19b4400c66f0c09 0xcca402c3fb1007 0x19642cd48078fea 0x202e114852c9013) (w 0x203631486490be9 0x1792407c7c70b2d 0x204e30388118cc6 0x20562a285990359))) (q (q (w 0xff2400c8010bdd 0x6ca40bc5450c0e 0x205c2f248198b46 0x1836307860c902f) (w 0x1ff42cc481b8b82 0x2b240fc235103b 0x147a0e7c36f039e 0x19642f3436f8a06)) (q (w 0x30c19a856b1043 0x152c2cf81ac9047 0xf641a848258bd6 0x20a626f851e904f) (w 0x153c40c482b8686 0x20b633186069033 0x148a417c5030a41 0x20ce2818831842e))))) (q (q (q (q (w 0xfe241ac5b90475 0x16e21b4c36d06d2 0x62409943f98f8e 0x56c0ab81b28313) (w 0x56e0cd81ac82af 0x1c3a41bc66f0c81 0x8ea41cc4f109d6 0x152c2b6483b87f2)) (q (w 0x20f627a875c8adb 0x654269483f89d6 0x210e33186429083 0xa7c2c386030bb5) (w 0xb7441548458256 0x150c2c442d985b2 0x8a407142dd8256 0x20ae24885248b13))) (q (q (w 0x4a423c6630b31 0x146a3a3c6cf0e8e 0x167a1d9c3b3090a 0x212e2f588498c1e) (w 0x17a2412c8250665 0xcda426c61d0c92 0x183c2f54817902e 0x2146235851a909f)) (q (w 0x148a311c66f0c45 0x139c19948538a12 0x161e2c3812a90ab 0x148441bc8370cd9) (w 0x3bc1ef858890af 0x216611383448b13 0x8e242dc38d0185 0x168c0db485d87f2)))) (q (q (q (w 0x2024332485f8a9e 0x7cc28a81ab10c3 0x19643324863871a 0x219e430851490cb) (w 0x197a434c81d0355 0x85c0d9486b8f8e 0x85c42e81b290db 0x1ff63fe866090bb)) (q (w 0x139c0d5486f8472 0xa7c3ff863690e3 0x19642f948738942 0xd0c43ac6730be7) (w 0x21e632c85cc90ef 0x21f614b887b8c12 0x19cc43fc6590b4d 0x220e32b85389103))) (q (q (w 0x1762442c0030b06 0x220e14f80031106 0xff4443c7cf0a29 0x222e26e84189113) (w 0xe8e05983a306e5 0x6ca446c2170475 0x66c0d9488f89ca 0x7fc10581329123)) (q (w 0x82e401852283ff 0x38c06e81d3045d 0x8be2a1854083a7 0xcbc2a0c4e3082d) (w 0x150e2a285e50c32 0x186633b860d07e5 0x16ac2fbc60f0bed 0x153c30283f69127)))))) (q (q (q (q (q (w 0x224244ac3430bde 0xe1c1984897842e 0x226e28185149133 0x20b61fe882d0b31) (w 0xff244ec30507f5 0x206c11c489f8f9e 0x1c72450c3f71037 0x94c14148a384ba)) (q (w 0xc41f582e90507 0x22960e086e285d3 0x1452453c1d70489 0x207411c486f90de) (w 0x79c455c1ab1153 0xc141fe48ad8336 0x1514458c607115f 0xb8424482ae9167))) (q (q (w 0x122612984d909a6 0xba621b82e90a51 0x1342443c88707ed 0x14a245ac4d9028a) (w 0x13bc3a748b787d6 0x134445a848c9173 0x58c090811c916b 0x22ee3fe851282c7)) (q (w 0x22f60cd81e710b9 0xd2445fc893036d 0x144a460c0930336 0x183c2e848c388ea) (w 0x1bf445e8716918b 0x231e08881bf0382 0x2a42b1c54d0ac5 0x1d8446386e09193)))) (q (q (q (w 0xfea463c2e909de 0x97419b430b8616 0x11b4420870a9197 0x134c385484188d6) (w 0xcba466c46b08da 0x6cc27388cf84ba 0x169c0e086f7042e 0x169e27883850222)) (q (w 0x233437b81731119 0x16f433285111082 0x179c2d348418a06 0x13c438888410a8e) (w 0x169e1c28437086a 0x1c0a420c2f307f9 0x19922d3c5a709da 0x179c46548cd9042))) (q (q (w 0xcc2468c6650a8e 0x17ac469c51509be 0x167c2a3854b0cca 0x235e3e188d58b36) (w 0x236e39588d983ce 0x14d42b8825d0211 0x6dc04780030a66 0x6b40f880f7003a)) (q (w 0x92427383250356 0x166c2f383370662 0x19942a785470b46 0xe14465459b8cbe) (w 0x237e0e0871c91bb 0x14e629d85390005 0x4ac2748583049a 0x23c07b8413020a))))) (q (q (q (q (w 0x6dc0d6821d0116 0x168c327859f0366 0x178c2f5854f0a96 0x22f40cd88df11ba) (w 0x117c28a81e103e2 0xe14088859b0a22 0x75c3e144138a06 0x104c0e088da8a77)) (q (w 0xe140df85a709da 0x231c17486f50827 0xa4c17984d08b37 0x11ac23684150dde) (w 0x151c2e586650a22 0xcdc2f285e70a8a 0x105627686e704ba 0x1444235884109a1))) (q (q (w 0x15142a386070cca 0xcdc37785e50bce 0x10761c2825d083a 0x105420e84ed0dcd) (w 0x10d4137859b0a06 0x231c2098385086e 0xb1424642e985d2 0x1362209c4d309b2)) (q (w 0x974381441585e6 0x134604480a2883b 0x16b22a3c2bd0a21 0x464099459b8a9a) (w 0x16b605880cc8b4f 0x4aa2a6c54d0b41 0x70437345a1910a 0x1b62327c71d0bcf)))) (q (q (q (w 0x21ec1fe48418382 0x22f646a81aa910b 0xcc22c1c5830255 0x105a463c511119a) (w 0x176414f48d589ba 0x81c0fe81328bb3 0x1ff63fe851883fb 0x198419784df0a29)) (q (w 0x191a2f2c5450bca 0x21ec14946478c92 0x974224887b87fa 0x97440b48db860a) (w 0xa4a470c78b11bb 0x1ea2471c25d0892 0x1e2c46d88e1082a 0x59c08e812109d6))) (q (q (w 0xc407f826f0a56 0x3fc0b184d8882b 0x1c440df86f491c3 0x1eac17988e091cb) (w 0x10543c688db11ba 0x1ec220ac03104de 0x20642e448db89d6 0x237605983729033)) (q (w 0x104c24483e587ca 0x1ea418288e28913 0x1c3c0cd88190912 0x1a9408e81bf0242) (w 0x83c0b387a10f16 0x9bc46d852b09d6 0x10d4018811101fe 0x4861c38375086e))))))) (q (q (q (q (q (q (w 0x122638781bf0de5 0x10dc21a81210829 0x10561c388168243 0x156a40cc305102d) (w 0x482470c5990cc6 0x15242e5412189da 0x23a642a81ac91cf 0x20ee10b883b10d9)) (q (w 0x157c2e7c6490b9d 0x23b6026814a91d7 0x20c2477c8eb0151 0x19b443688f189c2) (w 0xfec302854f0b46 0x21b62de823a8cdb 0x19f20eac0b103a9 0x1ed41fe48f3807e))) (q (q (w 0x2a247bc0a911eb 0x156a47cc8910f92 0x224441c48fb9022 0x14cc00145a38b46) (w 0x237435245338a6a 0xabc1dc8375070e 0xbcc162866d07fa 0x8ec0b984d309b2)) (q (w 0x1e8412985b90c0a 0x153c2d14535842e 0x10d408882170a6a 0x4843d4827f086e) (w 0x14d60e086f2886b 0x10d621a85a38e52 0x78c0ec81770b41 0x20ec01c803d0116)))) (q (q (q (w 0x66c47c87cb10ba 0x85c37981bf0e1e 0x1e7c08885350e52 0x48421a87490da2) (w 0x165a090c2e909d6 0x1f641a344358f8a 0x14d619080930faa 0x486090877104de)) (q (w 0x66c336c8bf068d 0x28a387c3210126 0x1c6242ec33111f6 0xba409048dd914a) (w 0x153c2f783468243 0x15722a7c3310bc6 0x17be2de855d8cb2 0x23f611d88f98146))) (q (q (w 0x2a419b828d07f9 0x58e07f816291ff 0x2a2090c4eb0241 0x3fc08e4901807a) (w 0x13141fd49038062 0x8f42f780a6898b 0x140c10b886e920b 0x152e2a5866890df)) (q (w 0x13ac09082e90ebd 0xba605780ca8243 0x1452483c04d00e5 0x166433081ab09c2) (w 0x21240d545458a8a 0x1662424c0a30ac2 0x66c0f981ab1166 0xd2440083fa9167))))) (q (q (q (q (w 0x23ae47580a69003 0x22f2090c4ef0241 0x11b428848bd83e6 0x11d40f885129213) (w 0xa7c3ff86009217 0xd1a1e6c3cd0fff 0x20dc26448939126 0x59c295490d8a3e)) (q (w 0x47601880ff023a 0x6e20b3c80f0355 0x14a21fcc23b07f2 0x1c02487c43707be) (w 0xee448787631182 0x6fc13781110a52 0x22dc21b8121023a 0x224413411d886e))) (q (q (w 0xccc19081b70ee6 0x198c30785a50bd6 0x79c3e185990b3e 0x97437a81c10e56) (w 0x13bc3d8878d0ec2 0x10de0cd84eb09da 0xd743b9870f0ec1 0x2394137843706b6)) (q (w 0x48408e81110f06 0x10de1708402823b 0x8f22ccc8cd065d 0xe4c45e470f83da) (w 0x22f62728418916f 0x23063f188cd0a29 0x134a487c1f30726 0x1322488c4d9058a)))) (q (q (q (w 0x138c215485790ae 0xc2414b4913868e 0x245e248851e922b 0x133248cc3930661) (w 0x19ca48dc51f106e 0x134067491d8cb2 0x2196432861a923f 0xd32490c3d50699)) (q (w 0x1fd41984923879e 0x183c31549258f72 0x7e41008132924f 0x24a61ef852c83f3) (w 0x1742495c8a30665 0x23ac14b4927924e 0x24be17584ba925b 0x2112498c8e70529))) (q (q (w 0x1912499c49b093a 0x9d42a749358cb2 0x233428b454f8642 0x196430d4937866a) (w 0x213642684168c37 0x246a48ec91d0c4d 0x1924314491b8a06 0x24e61ec84088c53)) (q (w 0x24ee18683d50811 0x101249ec3ad0815 0x144a49fc3cf073e 0x192430e494188da) (w 0x173649a85cc8c3b 0x24d6088826f087d 0x1d9a4a1c35706a1 0x1db24a2c7550642)))))) (q (q (q (q (q (w 0x174414b494784ea 0x1fa426745d18c1e 0xc2414c47e98a22 0x8be11780029293) (w 0x10b24a5c5030fd1 0xf5c1a8494d881a 0x198442184c8929f 0x170e2e285c28cc3)) (q (w 0x1da421c309099d 0x103421749518632 0x1964313495384ea 0x80c0fd81328c4f) (w 0x4b4098820c8cb3 0x83619089248263 0x152e2f5854b0a31 0x14b22f5c20f0a59))) (q (q (w 0x1e2a492c1330456 0x11a425e495584ba 0x12e623484b8897b 0xa1225bc469096d) (w 0x944135428584a6 0x946128826c84d7 0x12ea08fc0ff023d 0x119c245426d88d2)) (q (w 0x119e233848c8917 0x11fa246c469125d 0x117c23e447f88be 0x11ee22f847a88fb) (w 0x9f208bc0f9022d 0x3dc083427d8496 0x128e23084a2820f 0x1282252c4610949)))) (q (q (q (w 0x118c20744a188c2 0x42607b8108881f 0xb6225dc44512a5 0x118449942d9878e) (w 0x1f4e07b87d2925f 0xa29fc53f0005 0x14f400145378a6e 0x14f62bf812a8007)) (q (w 0x4aa2bfc5810255 0x162c0b0412b8b0a 0x7462d781d082c3 0xa7a2c0c5d5053d) (w 0x176c14f45858bae 0xa7e2ee829e8b17 0xb7a2d7c5df05bd 0x184c20742df8bc2))) (q (q (w 0x103e30a840e8bab 0x13a22ebc65109d1 0x194c27445db8caa 0x74633781d089d3) (w 0x175a2d7c66f0b5d 0x19242ab45d78cc6 0x58632481608aaf 0x158216fc64905bd)) (q (w 0x17142b745618c1e 0x14f632d853c8adf 0x14da2c0c65b0b01 0x19742bf45378cba) (w 0x161632e85848aff 0x15ea2b9c6570ae5 0x195c2e3457b8cae 0x171e32b85d48b8b))))) (q (q (q (q (w 0x4aa001c63b0005 0x180c29f412b8c76 0x162e301858a8a7f 0x16522bbc5b70aed) (w 0xa9c00945958b6e 0x16de39f8012854f 0x4a123c2470025 0xa8c009425384a6)) (q (w 0xab615680128547 0x4a2eac6df0025 0x1cbc00945dd8e6e 0x178638a80128bbf) (w 0x4a301c74b0025 0x1d0c009460f8e9a 0x185639880128c27 0x4a31dc73b0025))) (q (q (w 0x1bec00946498e6a 0x4e34b80128ca3 0xaba008c011055d 0x3415740098012) (w 0xabe36485b6801b 0x103a123c6b7048d 0x3f42e3440f81fa 0x16de35585d481fb)) (q (w 0x177a2e3c6c50bb9 0x1acc2f045d58d76 0x177e36986028bbb 0x184a2f0c6d70c1d) (w 0x1afc30a46038d96 0x184e363863a8c1f 0x194230ac6c30c91 0x1a3c009463b8d5e)))) (q (q (q (w 0x7940f386a48027 0x67c0ce85a08c93 0x3400887468b43 0x6d2328c79d0012) (w 0x210a329c6790b36 0x1c1232ac17d08da 0x9dc29c465784ea 0x196e1a283490652)) (q (w 0x1a4a32ec25d0f19 0x1002331c1e703da 0xc8c441466f861a 0xc1414c468f864a) (w 0x1ade47d83368d2f 0x221414c46bf8152 0x204442a81aa8d93 0x61c09946df908e))) (q (q (w 0x22c29c46fb831e 0x1cbe1de88528e2b 0xbe617c8301053d 0x1932180c3e30745) (w 0x26403e43a38ac6 0xfda03ec07f015e 0xddc1de872f1006 0x1cd60d181b48e63)) (q (w 0xef41fb47378116 0x14b239fc3770e77 0x89c198474387d6 0x181c30288110fca) (w 0x139c0da474b87ee 0x210e1f5880a8e9b 0x1a521bdc37b0e75 0xa6239dc68101ca)))))))) (q (q (q (q (q (q (q (w 0xf8c32845cd8b9a 0x124421543e387d2 0x442ee4853881a 0x6ca441c009001a) (w 0x342f0488589c2 0x912499c7a50012 0x23c38a49538452 0x255e3f285588e2b)) (q (w 0x18142cd87e50fb5 0xe141fe47db8c22 0x256e281894092b3 0x72c10f812b0b69) (w 0xb1c0108250843f 0x16d6232851084a3 0x1d1a4aec5070a29 0x14824afc0990136))) (q (q (w 0xcba4b0c15102a6 0x254a4b1c24d0492 0x18bc23e496581ce 0x25824b3c45f0b02) (w 0x22160a8814f110a 0x11f24b4c53d0b19 0x165414f496b827a 0x16d622f85b48b2b)) (q (w 0x11e44b6c1390a31 0x25c60ee895c92df 0x25324b9c3eb0e55 0x1a3a4bac153029e) (w 0x258c198833704c6 0xb5416d842a92c7 0x164629c859092ef 0x13624bcc3eb0f61)))) (q (q (q (w 0x103420b497b894e 0x25fe17a85d892fb 0x147a4c0c2c1082d 0x260e1e183fb05a6) (w 0x261623c81390a25 0x144a4c3c2130471 0xc1c14c498991aa 0x11e444589849317)) (q (w 0x25b609e896c930b 0x220a4c6c5610145 0x25e440548838e46 0x118c20b498f8f62) (w 0x142c290499188be 0x12a413f82f09327 0xfa61f4805d0622 0x261a4cac63f0941))) (q (q (w 0x34307498783ba 0x1dae3b580110012 0x184243ec87d07f9 0xcba4cbc3fb1192) (w 0x16f411c49998646 0x17bc054499b8aba 0x257c1f1834e8bdf 0x1f9447881b4933b)) (q (w 0x173c14c48f18f8e 0x88c295499f8abe 0x98414a42238322 0x268e3f285229343) (w 0x14a24d2c2d107ed 0x166c31649a7894e 0x26ae116852c9353 0x162a45dc8bb0471))))) (q (q (q (q (w 0x17624d6c3c3077a 0x1d2a4d7c3c3077a 0x4449949b1870e 0xfac3b049338f4a) (w 0x26d633c85249367 0xff24dbc38507ed 0xfda181c3830606 0x11b42a149b9871a)) (q (w 0x1f1c0da4543870a 0x141428849bb8b72 0x11d43fe823c937b 0x85c47847fd83d6) (w 0x21b62ae886c91e3 0x20d610b88f11069 0x204e1fb88130661 0x14b4294816d0971))) (q (q (w 0x26fe30683f682db 0x27061fb88030a3d 0xf324e1c4ad1169 0x15c03749c586f2) (w 0x262e01f898a938f 0xbd414982d507f5 0x272e01c80a69393 0x273612c8477082d)) (q (w 0x273e12582490525 0x9f6149803904f9 0xa624e8c97707f5 0x98c3dd427d84fa) (w 0x1eee3e6881108ee 0x6024d2c9a507f9 0x44c0d9496992d2 0x4540db49d3842a)))) (q (q (q (w 0x161c2c1853f0e2a 0xb4c167842a93ab 0x128a4e8c9d113af 0x5e411e44a38c6e) (w 0x18de1f0834c82f3 0xcda4ecc141020d 0x47421d49db84ca 0x144a08ec51d0872)) (q (w 0xc141f949dd83ce 0x278618383fa93bf 0x1fae24885030fd5 0x37c06e816b00c5) (w 0x5ae2eb867080c7 0x243624885031219 0x215e236850310ad 0x173618485cd0ca9))) (q (q (w 0x24da4f1c3750809 0x145a49bc4dd09c6 0x213c19a49e589be 0x145c20b84df0c3e) (w 0x129c1114335926e 0x18143e283448447 0x16c06d451787ee 0x24de3e287b881b7)) (q (w 0x10aa4f3c4930b15 0x14624f4c49304e6 0x48421d489f913e 0xbcc26b41218872) (w 0x9d41a449eb88d6 0x82e10583f693db 0x147a4f7c44d0241 0x24411749f1892e)))))) (q (q (q (q (q (w 0x176414f865b011a 0x9c416c85ae93e7 0xb663f287c5092e 0xd242d7c80d0855) (w 0x41c2b985d893eb 0x2036406842e93ef 0x245c41bc837098d 0xfc4a449f98922)) (q (w 0x1f1431189129293 0x24de49b85589227 0x14824fdc5c9052d 0x2134199491d923a) (w 0x15062a0833293fb 0xde41dd83270a2d 0x22bc3e7851893ff 0x8f23e7c38908e6))) (q (q (w 0xd1a4b6c1eb12da 0x1adc0514a018126 0x21ba501c3870d6f 0x158c0514a058726) (w 0x28262b187d4940f 0x1f72505c387066d 0x27ba506c3c1042e 0x212c0d54a0f891e)) (q (w 0x284e257852e9423 0x38a50ac319080d 0xf5421b4a1780c2 0xf6e1ed852e886f) (w 0x285a50cc2050a35 0xf7c2974a1787ba 0x28761f6852e9437 0xc3c2044a1f895a)))) (q (q (q (w 0x288e2a686209443 0xd423ecc7d90145 0xfb42964a2586b2 0x209e1ad8826944f) (w 0x8e42dd88111415 0xbac2944a29842e 0x26ee4dd82389457 0x23144e74a2d83ce)) (q (w 0xd2a4e7c42b0c56 0xd2e126824b0126 0xd42517c0f5080d 0x1f0a518c34d005e) (w 0x1ef42634a3383ce 0x3a420247bd882e 0x28de01f80a6946b 0x175a51cc1f30355))) (q (q (w 0x7b411c4a3b8336 0x28fe0cd8a38947b 0x1002520c3df080d 0xf3c1b94a4387ae) (w 0x9345088332948b 0xb942974a478492 0x7ac4614a4985c6 0x292e10b81b49187)) (q (w 0x293e0498a4d8336 0x29460be83090999 0x294e27581e70e91 0x93c1258447139d) (w 0x294c52349cf8922 0x70437c87130336 0x13bc39686dd037e 0x294e0f381a8948f))))) (q (q (q (q (w 0x10aa4dac59b1369 0x20142924927924e 0x295e027807694ab 0x23ec0524a59862e) (w 0x1cf435a896894b7 0x1cf6142834c8d6b 0x8e24b4ca470e89 0xc344e14a4783ce)) (q (w 0x1f7c0db49c38542 0x2400885d494bb 0x7523acc759001a 0x13c0644a5f8456) (w 0x60c0c44a61875a 0xb041b2829e8313 0x86c10e884494c7 0xe1428189c094cb))) (q (q (w 0x27a622389e89383 0x6d2522c39d1489 0x1f143e380930fbe 0x16862d081aa94cf) (w 0x5be0b782ef0971 0x294a177c1bf0d51 0x22a4529c0f701f6 0x167a454c6ad03ce)) (q (w 0x26fe5298385137e 0x106a4cdc99b0145 0x20a41a24a6984ba 0x29ae04981b69053) (w 0x148245fc8bf0689 0x3e45354a6d9102 0xf0428f40fb81f6 0xe143f14a6b8a06)))) (q (q (q (w 0xbbe17786cc94df 0xa0a538c30707f9 0x472539c43b05d6 0x203c07d411d894e) (w 0xbbc35680f702b6 0xb240a4848a81ef 0x203e171840a81f7 0x22a208ec4510239)) (q (w 0x26fc36048a985de 0x83c29683b907ae 0x1ae407b86bd1152 0x1b4417786ad09de) (w 0x1f1c44b40f789d6 0x1ab407c8a530b2e 0x1b4407b86d505de 0x70435840f789d6))) (q (q (w 0x235a07bc6a901ee 0x3dc36640f9870a 0x136c17284bc81ef 0xc4c26d42e589a6) (w 0x8141d942ef890a 0xcec27c82508767 0x93c07e4251819e 0x93e127840e81fb)) (q (w 0x298a207c0f314c1 0x110c429448588be 0x195622486548d53 0x270a356c38f0f75) (w 0x4dc4c242ab8556 0x1ae60bd87fc8d63 0xb622e6c4490b99 0xa7a16cc2f7078e))))))) (q (q (q (q (q (q (w 0x6b235ec3770706 0x1f1452e46c1820a 0x2341a346cd8f8e 0x106a368c2750652) (w 0x101236ac1ad1446 0x24dc05147bb86be 0x214e049854e8ffb 0x139c28a88cd1231)) (q (w 0x1ad42c848a989c2 0x10b22c8c0f70302 0x1ad60a98151111e 0x223e182846d113d) (w 0x103449bc2750855 0x26fe0468344930b 0xf2e2c286010795 0x105a300c275068d))) (q (q (w 0x11be271825908de 0x270e04a81a3036d 0x20441c78547065d 0x222c4a045478f9a) (w 0x203e407840494a7 0x297618983ad080d 0x29860a781590999 0x24a24f8c4df13e1)) (q (w 0x201448b49298452 0x14241e2851e94c7 0xf141e3884494eb 0x170c11b4a7781ee) (w 0xc3c0044a798cd6 0xad41fb4a7b862a 0x3dc4974a7d87f6 0x14ce07b8532925f)))) (q (q (q (w 0x14da001c0f70005 0x3dc347453781ee 0x8be07b822e8d1f 0x14fa29cc0f70a71) (w 0x3dc2c3453f81ee 0xb7607b82dc8b0f 0x14f22c1c0f70b05 0x3dc2bf453d81ee)) (q (w 0x4ae07b812a8aff 0x258a32dc0f70cb5 0x3dc422496381ee 0x87e07b821e908b) (w 0x275238ac0f70e29 0x3dc4f949d581ee 0x299607b8a6493e7 0x45a07bc0f70b41))) (q (q (w 0x161a2d0c53f0afa 0x13942194a7f8a7e 0x2a0618287a68867 0x2a0e33c85c30471) (w 0x1ff2542c3050999 0x3430a47fd8126 0x1dee3bd80110012 0x912543c22f053d)) (q (w 0x29b44484a8981e2 0x29b6089849d043a 0x2112240c48109b5 0x3fc2d34a8b88ee) (w 0x24c649884168b4f 0x16062c085fb072d 0x5160a381450489 0x51e1df83bb0bb1))))) (q (q (q (q (w 0x6d22fdc257150d 0x2112543c19b0126 0x112c21d4a8d83c2 0x2a4640888ce951f) (w 0x2112549c5030fad 0x139449b4a9588ea 0x1e9629587a4952f 0x175a54cc0930d99)) (q (w 0x3f42eb4a9b8652 0xf040498834953b 0x1d363a68a00906b 0xb7254fc0930f95) (w 0x32a550c1d903c6 0x236200fc0cd003e 0x28c439e4aa3870a 0x2a9e0f58844954b))) (q (q (w 0x211231fc2dd0c7d 0x7043764495892a 0x1e8627587a09553 0x11a410782170f49) (w 0x1c240f3819b1156 0x1e845548723037e 0x9d429a44698dda 0x137431189368ddb)) (q (w 0x111c1fd8a630c0a 0x1c261e08491060a 0x28343ef86530a49 0x1c8e1e08093042e) (w 0x1e8619888111161 0x19e43d2c54d1465 0x2aa610b8a9314c7 0x250426482330fad)))) (q (q (q (w 0x18a43e686410cea 0x124423686250c46 0x239c1494aab8a06 0x17bc11e4aad882e) (w 0x1f743ef8652955f 0x85c04988330ca7 0x144446688ce9563 0x21de43b89169567)) (q (w 0x19cc2718627126d 0x9d4248891710ee 0x85c0cd88aa8c4f 0x24de53c894090ef) (w 0xcca016c02d0509 0xf438a4a7984ba 0x2ade38a8582956b 0x105a55cc08b0145))) (q (q (w 0x147a4ecc41b13b2 0x1b7a55dc3c30936 0xd5c2014abd84ba 0x11e44fb4abf87b2) (w 0x9741be899893ef 0x2b0629e862e9333 0xf401c85370b1d 0xe3c28845378302)) (q (w 0x14141b285109587 0xfec1bc82f8958b 0x2441174ac787ee 0x784289408d811a) (w 0x140c48b4ac98a0e 0x7ac0bd82369597 0x133409e84c6959b 0x2b461c18844959f)))))) (q (q (q (q (q (w 0x15e2569c38307f9 0xb541494ad58afe 0x2b5408b4ad785a2 0x864109858695ab) (w 0x151e19085468427 0x10b24b3c73f12cd 0x5742164ad989ba 0x50c267442d82aa)) (q (w 0x2b6e12e81088287 0xcba234c4690f39 0x28523cec2631302 0xc8453c498187be) (w 0x2b7e23c851295bb 0x2b861cf83ad1105 0x1482571c5070a25 0xa240524ae5842e))) (q (q (w 0xc84144c333068e 0xa7c13b822e95cf 0x7d409585b095d3 0x234138829e83eb) (w 0x40c0d7424b8496 0x7ac56f45b183c6 0x2b8e0ee8ae295bf 0x2bae23284630ff5)) (q (w 0xb3e16782d7098d 0x10e2019c0570065 0x176216bc44b094e 0x912576c38f06fa) (w 0xd941cc4aef840a 0x2a3e2538a8e8733 0x4ca04ac0950e69 0x11a4110413388d2)))) (q (q (q (w 0x104e23484128443 0x7f20ffc46903fd 0x11a40fc41fd88d2 0x1cd623488b483f3) (w 0x249232cc4690cb1 0x11a400448b588d2 0x1bee23486fa8013 0x42006c4690019)) (q (w 0x11a4111401188d2 0x62623481888447 0x169a492c46914f5 0x2431d446988d2) (w 0x29ee10a85868b4f 0x177a1e5ca650795 0x343094af18022 0x19ea579c0090022))) (q (q (w 0x19ee39d80eb01ce 0x169a39dc7f50c01 0x1fd600885a7801a 0x16da01bc037052d) (w 0x284a57ac0090022 0x8b40994a13845a 0x2be60f3851895ef 0x2bc257dc4e10351)) (q (w 0x161a578c009001a 0xd1a57ec1d903c6 0x106a04bc09704ee 0x16c0374aff881a) (w 0x2bd60068af49603 0x25408bc155022d 0x204453c40959386 0x92412f85fa9387))))) (q (q (q (q (w 0x2c0e15a82928bf7 0x6a2582c4990a41 0xc3420341418282 0x2c264b08236960f) (w 0x1a52585c4990991 0x93c2eb4b0d81d2 0x2c4609f8108961f 0x10fa589c21b0b05)) (q (w 0x1732539c45514e6 0x31a2e6c25d007e 0x283c382405180a2 0x1a22063c9170a3e) (w 0x12ac21d451f807e 0x283e1cf8650922f 0x10242028a5d061a 0xc3c18a8650962b))) (q (q (w 0x297e52f8132962f 0xc8419988fb0fa9 0x20364068a0091f7 0x194258cc3190815) (w 0x1cec4674b1b87ba 0x17dc573473b8642 0x16ac4088561163b 0x9c44fd4b1f8b4a)) (q (w 0x59407149fb85b2 0x235646a890882cb 0x193252fc1fd14bd 0x1f145004b218b86) (w 0x1cea592c5e31647 0x2584585473b870a 0x6840b589929617 0xe1442e416b8a16)))) (q (q (q (w 0x2a562398a94964f 0x4223cc47914ed 0xcba594c39f075a 0x2c8411d432f909a) (w 0xccc00c8a5a909b 0x2c860ac852094b7 0x1e24595c25d11f5 0x21b40534b2d837e)) (q (w 0x8ea436c03f02fa 0x13ec5964b2f82ee 0x9e01385a0965b 0x1c0a4cfc99f014d) (w 0xa5a595cb2d1656 0xebc51a4b318b9e 0x1c342768b2a9667 0x26ac45a4b2b965a))) (q (q (w 0x283e1d68a0e9357 0x104a197c25d065d 0x12be0fc8201095e 0x169e1cf8b290b4d) (w 0x11a60998469122d 0x166c3148a970369 0x245e30085f90bea 0x201e19088070c01)) (q (w 0x8645844a9784ba 0x199441083328433 0x2c26190825d1282 0x97458484dd13f9) (w 0x7124fec46d0642 0x2c2611881c5834a 0x123c21e4b2d9656 0x2cd613a86a8887b))))))))) (q (q (q (q (q (q (q (q (w 0x9ee1e3827b13e9 0x14c2261c4c313b9 0x2b9a4fac0e302de 0x167c3e28561109e) (w 0x2cde3e18ae78b2e 0x2cda59cc55b0149 0x2cee0f38b378126 0x172c4714b3d9656)) (q (w 0x247648e894c967f 0x274a4a6c111036d 0x29942904b418b36 0x197c2a386771216) (w 0x17c42fb83c7078a 0x180431382751226 0x151e28183210922 0x29416e8b0f0ab5))) (q (q (w 0x2a1a587c21d03e2 0xdf42cd82d914ca 0x7c42f685e3071e 0xe3c1be88449687) (w 0x231c5a18332968b 0xc84236825d13fa 0x175c59c49fd8a06 0xb74091824f006a)) (q (w 0x87408881f10202 0x6dc3e1815b0436 0x2c7c573844f150e 0x151c3c989fd0f12) (w 0x66c28187450642 0x7452d424f9656 0x296e29e85710212 0x6dc59cc155043d)))) (q (q (q (w 0x2b0423d4b43950e 0x1ecc26e85ae9583 0x2aba2d7c62704ea 0x1a243d9c03f02fa) (w 0x194418983150f4e 0x102c202880f07a6 0xe4c35180e906be 0xcb43bf88d906ea)) (q (w 0x1c9c3d681e7067a 0x2cac3938aa31656 0xc4c2054b478f5a 0xf743288a0f1693) (w 0x2842507cb1507a6 0x1a8c48cc91903e6 0xc84077819b141e 0x283e196833d06be))) (q (q (w 0x14441f9848f13d5 0x27ae28183c114d6 0x254e0ca853b12a5 0xda4050824b052d) (w 0xfc1838047008a 0x1a240f980c30182 0x254c07380eb0d46 0x17b42b7854d0ac6)) (q (w 0x27ac3d785e90b9e 0x2044303884f0cd2 0xc8419885e30fca 0x654507877f070a) (w 0x1165a387ad1656 0x1f0c0da803f161d 0x2b9c58f81c90d12 0x27f42a381890326))))) (q (q (q (q (w 0x1b3c3a28321049e 0x24c595819b0a06 0x2d1c3d689290f5e 0x1e82023c0450f4e) (w 0x1e9c023877f070a 0x1163d68321008a 0x1f0a023c5ef0471 0xf7c51a40a191c2)) (q (w 0x72605980c88313 0x1f140db89351401 0x17b42f184550b36 0xc8454b892b0e3e) (w 0x11420880930336 0x296a125cb2b167a 0x56c54381b702aa 0x2b9c58f81e103e2))) (q (q (w 0x66c049824b166e 0xe62125cb2b0642 0x23ec3fe85ff0576 0x2a1c10a82dd10ba) (w 0x7940f181d9163e 0x92c3948093166e 0x93e595832107de 0x2b421ccc1f11671)) (q (w 0xeec0f181d9042a 0x2cdc3e5885d05aa 0x151e04985350ffa 0x92c3c087490e52) (w 0x92e5958321049e 0x92a0a3c57b028d 0x10f2022c0450382 0xeac328424b84de)))) (q (q (q (w 0x85453f424f873a 0x84453d443d8422 0xcf419687ba8bdf 0x17fe3bf80ef0772) (w 0x21723d0c20f114d 0x24c19085ff06ea 0x72c09f81f48bff 0x1c9c2ff87fc827f)) (q (w 0x202c3d741cb965a 0x72c3fe83b90782 0x16ba0e5cb2d0e4e 0x13ac02241f58922) (w 0x83c3e540458396 0x17fe11080de8b5f 0x4ca453c4470e3d 0x238405241d583aa))) (q (q (w 0x17e02f813291f7 0x24ae3c484490f4d 0x1e224a9c60707e5 0x2c443e149eb89e6) (w 0x283e2b889fd82b6 0x1bc2508ca3b0e0d 0x136a0e5c4eb0396 0x92a51ac2f3032e)) (q (w 0x8ac57b424b8222 0x289c25c852a8457 0x289e0bb8afc8a57 0x6aa24ac4930929) (w 0x207e0cd8217103e 0x11ba52dc3e106a9 0x3b44c0446f8892 0x1a3e126868e9303)))))) (q (q (q (q (q (w 0x22a253dc4431555 0x117c54a48a98726 0x1256230849494ff 0x189a35ac1130d69) (w 0x404a4627888e 0x7d622381f4812b 0x5aa4fdc2f713f5 0x11144c2416b8436)) (q (w 0x12be10284ae930b 0x2c6a54ac03f0151 0x26a42174aab87a6 0x2b4642f8558885f) (w 0x211231fc63f0949 0x139433645098a12 0x101a272c093101a 0x5940e9480d861e))) (q (q (w 0x3a4555840682cb 0x12744da89d283a7 0x5dc16e49b5842e 0x1efc0514ae782f6) (w 0x6bc08280f68f7f 0x84c11c40f78b62 0x2bde18784028b63 0x8ea587c7b50145)) (q (w 0x289e1098239144e 0x2c460258085019d 0x2cc06a892500e1 0xc24598855e80e3) (w 0x84a06aca95007e 0x3a4038492582f6 0x2bf407b40718096 0x76c0f4858681ef)))) (q (q (q (w 0x8e4492823c962b 0x77c0f78586924b 0xc9c23785d89637 0x2bf2596c3450cb6) (w 0x4965138925024a 0x16820bac1750475 0x92c41449258652 0xba604082e8944f)) (q (w 0x1b341a2821d1249 0x24c4b487c514ce 0x6bc09b823c924b 0x19e42914a6783c6) (w 0x72c41f4b318b36 0x28c3da88ae907f 0x2cf60148348966f 0x2ba250ac0ed1429))) (q (q (w 0x2ba614c829704b2 0x24401c82770f81 0x1b3459e89248123 0x2162492c7c50126) (w 0x85c5268a0d1102 0x70437048598782 0x14a25a3c717167b 0x29cc35543ed87da)) (q (w 0xde18480369697 0x2d361e283270689 0x25fa4dfc329137d 0xdee53e83fb06f6) (w 0x28a4bfc2dd1329 0x24c42449958142 0x12b41f64b4f8336 0x6dc271842e87db))))) (q (q (q (q (w 0x253421f442f8cda 0x1394273842e929b 0x13961e889a6885f 0x10ba50fc229143d) (w 0x59c543442f8126 0x1bbc22386e882cf 0x229e453872496a3 0x2d4e18683dd0811)) (q (w 0xe2e17e838b07f9 0x7d20a2c1450915 0x17ba0fac62709be 0x122e11e823902f6) (w 0x2cb2313c215165d 0x274c07b4b2d84e2 0x26143c740f78a7e 0x5642514b5588c2))) (q (q (w 0x2d544c284bb0b0a 0x12ee58a848a8947 0xd0613783411299 0xcfe271833f0855) (w 0x1b6a215c06102e1 0xf44d0458581de 0x244c0d88430929b 0x2cb41a441b18c46)) (q (w 0x2616480853e8863 0x26860c0853d0b19 0x139c19f89a90369 0x142c10d8522867f) (w 0x112412e85428a17 0x150e07984068a47 0xd324d4c3250665 0x27743904b2d86ae)))) (q (q (q (w 0x9744c84b558e0e 0x2d5e43883309323 0x1f9433584c30a41 0x6ac40f85970a9a) (w 0x2bda261c5030336 0xaf423d481f87ba 0x874089891c857b 0x10ec481843888f7)) (q (w 0x15844278b1c9207 0x29140688350923b 0x101441e81cb0ede 0xa1241ec4eb073a) (w 0x3b43dd4af79462 0x121c101851a8f77 0x2c7641f876e8407 0x25f25acc54912f9))) (q (q (w 0xbac26b4b5b84ba 0x1b840e586e296bb 0x1dac0e5875896bf 0xb8400682848eb3) (w 0x28861ea8a2096c3 0xcda41ec3cf1079 0x18442b180a90036 0xf925b1c6071022)) (q (w 0x7cc5a743e58742 0x7ac0ee8a7696cb 0x2da62ae80a296cf 0x28c054802512c5) (w 0xc45474b6b93b6 0xde414f4a8f85ae 0x9400d868e96db 0x28c05483370662))))))) (q (q (q (q (q (q (w 0x17944b88aa696df 0x94c1a645e58f9a 0x2dc60e085b6954f 0x24de10b8503126d) (w 0x11fe16e863508fd 0x16e231aca7b1669 0x141453f49a39346 0xdac2514b358a0e)) (q (w 0x1f1431189cd0c02 0x156c2ac82d10a92 0x10843e080a7125a 0xdae13a8445081a) (w 0x59a300c1f11519 0x11542db41678336 0x11602285b6951b 0x1602581c2bb1605))) (q (q (w 0x1ffc1e44b738582 0x275c13982928793 0x275e19283308fff 0xa122e8c5d10c55) (w 0x2134542462b85c2 0x3c0038746909b 0x2ad40544b758016 0x1b3a5bbc0a3156b)) (q (w 0x6fc2db4b7989d6 0x2c003800f16f7 0x170c52386af16fb 0x2de436986cf0c22) (w 0x16e43e38a8696ff 0x2e065bc86d3148e 0x2e0430784d11449 0x1b3c52385bd0aba)))) (q (q (q (w 0x175418283fb0772 0x1b4c5bf88af070a 0x2c007800716f2 0x2dfc5bd86ae96ff) (w 0x1b3c005800f000e 0x85c3a186d68d5f 0x16da3a1c6af041e 0x3c363874314e6)) (q (w 0x2dd407f800b000e 0x14ae29586d68d8f 0x14aa36bc4ef0ba9 0x1abc295c20f042e) (w 0x4bc3638421097e 0x1b1e13883488d5f 0x1acc3a1c1c10d55 0x254a357c6cf0d5e))) (q (q (w 0x5fa359c3850a46 0x1aca2c7c57f0b1e 0x86c4c946b3860a 0x2dd610e8a7e94e7) (w 0x1b024dec3791379 0x4144238549117a 0x14ae097852a917b 0x250a21ac4351401)) (q (w 0x3bc49c494387ae 0x236406989e296ff 0x1aec29683510c76 0xf5c36984ef09e2) (w 0x10ec21f848d09d6 0x177409780ff097e 0x1d0c0058007001e 0x4be35786c306b6))))) (q (q (q (q (w 0x4ba246c2c30809 0x2c003800f151a 0x3fe00580ff1696 0x4be332861b16b5) (w 0x1f0c2ce861d16b5 0x1c007861303ce 0x18ec27786bb0016 0x184c221846d16fa)) (q (w 0x1d0c2ee86d301fe 0x1b4e0058007001e 0x1b1636984ed0d89 0x79445546d389ea) (w 0x66c1ec8b330026 0x1d0c2ee84bf0a56 0x72c307835b01fe 0x1abc36186d30d76))) (q (q (w 0x1c005863b0d8a 0x1c0078b7b001e 0xe6c20240138016 0x14ae0bb8ab681ff) (w 0x2902357c17d0479 0x4c3a346bb81de 0x4e00780070016 0xd32361c851082d)) (q (w 0xf5c3a386c586b6 0x122c0f585ee8da7 0x4c12986d28e87 0xa9c27586508da7) (w 0x214600982ad0546 0x19424f1c19b1459 0xa8c15682a709e2 0x2a8c2ea4a2d8026)))) (q (q (q (w 0x2244cd4a4186b2 0x18ec0f38a4106a6 0x1b4c3bd8253145a 0xa9c32888510bbe) (w 0x17ac00982a3055a 0xa1c20b46d387d6 0x1f2c0df863a90a3 0x94c1dc83550112)) (q (w 0x1b4c2f082170026 0x115421c4a2d8b6e 0x1494415848f0c26 0x2da2292c01304a6) (w 0x22743bd46138112 0x1834309835306b6 0x28b429286730cee 0x94c15682170b6e))) (q (q (w 0x178400982a3054e 0x21121a9c7470da6 0x5a4136452593d2 0x220a0b4c43f0872) (w 0xa9c328835316e2 0x9b600982a3055a 0x2bea1a9c4df1211 0x10fe48581f10206)) (q (w 0x16de1828523167d 0x9b43b582af0089 0x4c15682a3054e 0x1b5c27685c70892) (w 0x9b65858844808b 0x28c2022c0450e8d 0x137c1a34613879e 0x137c26e832e868f)))))) (q (q (q (q (q (w 0x1f0a369c511065f 0x24ca21ac321086a 0x26fa3b5c30f062a 0x185a04ac095028e) (w 0x12ea0a3c2751646 0xff225dc08b130a 0x20ae17e877b8712 0xb9e03b82e700dd)) (q (w 0xd1c288488381e2 0x24ce2ad80a2913b 0x20061df82f51001 0x4544c2cad1014d) (w 0x70439549bf8072 0xec41d08008945b 0x248613f89209483 0x1b0a546c3a51691))) (q (q (w 0x1b7c19981d709c6 0xd42361c8110a92 0x4dc0d746df879e 0x13ac4f541af8272) (w 0x2b460f68876956f 0xdc417182c30fe9 0x2a6449a834885c7 0x1fd21b8c0930f8a)) (q (w 0x286a49ac315061e 0xcbc5594a99891e 0x22ec27089ba865f 0x2c8e24b8b4495f7) (w 0xa12599c3d90dfd 0xd344d38a310556 0x29ec35442ab89fe 0x29ee306861e8d53)))) (q (q (q (w 0x23d618388f51529 0xd4404d8099154d 0xc3418987f4954f 0x2d261ec8404967f) (w 0x101420583cf1269 0x28841d687f49697 0x28860798b4b073e 0xcd25a5c4ef0df9)) (q (w 0x1a4c331839311a2 0x10742e6867f1442 0x1c0c23684ef0dfa 0x234627686f71072) (w 0x24ec52e85a70809 0xaaa2d3c3d901d2 0x20e428683d709da 0x23442d3870a8557))) (q (q (w 0x102c1e78b3e8b4f 0xe4c5a54b71880a 0x198c43786931072 0x1c2c15587110b4e) (w 0xaae41c86f711a2 0x70415545a79082 0x112436c8b2b0dfe 0x47438584ed0e06)) (q (w 0xa52155c4ef0dfa 0x21443f948d184f2 0x197c33286230c36 0x1f9406347f3881a) (w 0x1acc1f987030c0a 0xc1441c8503070a 0x8361e0820c818f 0x11b4428c44312f9))))) (q (q (q (q (w 0x2106420870c96f7 0x1bf2291c5231161 0x4bc36940c7818e 0x194e32987b6825f) (w 0x194a458c0b301c1 0xdba5bec3c10126 0xc40b14b81891e 0xff2018c4390876)) (q (w 0x2bdc31b4163961e 0xf401c85388873 0xb5c54782828877 0x112423687e88507) (w 0x19fc0be84ed0e06 0xbcc59f89350e16 0x210437b850306ea 0x23023f4c70d1072))) (q (q (w 0xe6c1cf86fd0cc6 0x1bdc28183750fd2 0x1fa638688391082 0x22428a8a070cd5) (w 0xdd41cf83510cc6 0xd32460c8390a06 0x1bfc46087f505c2 0x1c3416182e30fd2)) (q (w 0x1fa61ff88410dee 0x23061908b250661 0x1c2c224846d0669 0x13b408e8703083a) (w 0x213c33488c10cae 0x1bf433183210662 0x20e41ba839b073e 0x1fa438888410dee)))) (q (q (q (w 0x21b219ac70d0e02 0x1c2c33f820f0126 0x1fd459f89351492 0x210437b82c3066a) (w 0xcd638087e90e22 0x18aa460c2e107cd 0x1fd451886370556 0x1c4419a86ff1182)) (q (w 0xb8c38083ff0fd2 0xff2155c70d0586 0xdd41d086631036 0x20443f186fc866b) (w 0x134452d46378c0e 0x53c21944d184de 0x23c2c8443393a6 0x1bdc39b843316d2))) (q (q (w 0x1c1426884bf1082 0xc6c18e89a700ca 0x123c5b186370dfe 0xb0c1f782a90a52) (w 0x181431185630b36 0x25b44b8823b0c12 0xcd437e86070f9a 0x170c171852d041e)) (q (w 0xbcc1ba83fd0c22 0x1bdc38688390556 0x123c57243359082 0x140c22d819709a6) (w 0x11ac36c88390e22 0x18143e687e50a22 0xff418d831d0c0e 0xfbc161837505e6)))))))) (q (q (q (q (q (q (q (w 0xcd438885030552 0x210437b82ab1072 0xf04558431b8e1a 0xcd61ac834c863b) (w 0xdd41fe8a090c21 0xb8419a86ff05e6 0xc6c1da82e30fea 0x143416182ab07de)) (q (w 0x382155c70d1072 0x198c43742c381ca 0xc6e04c863a85c7 0x2a22029c0530595) (w 0x8840ea42cb8332 0x7560ff8a19090e 0x7fe1e182f507e5 0xcd620482ab0809))) (q (q (w 0x20c21dacb590c85 0x140c1fb86050fca 0xc6e04d831a8867 0xf3e1e783d50fe9) (w 0x722268c4ef0e19 0x26bc1bd41c98742 0x1ce02b807286f7 0x61c37d81f90b59)) (q (w 0x25344e489f6830f 0x173c308897d0836 0x156c2af85630a92 0x226220dc40d088a) (w 0x18442a684d390e2 0x2622294c6071022 0x13222c8c5490f9a 0xed62488443076a)))) (q (q (q (w 0x8601082c704d5 0x204412e846d0a81 0xb042c5426b8a92 0x144c28a83c70426) (w 0x19ac53a836f0a42 0x140c2cb854d0fca 0xb1e21084a28427 0x180a251c4e30da9)) (q (w 0x4c3654045808a 0x113c22686f08027 0x150645488b6889f 0x1c343d688b70d45) (w 0x72c3b745ad8eba 0xe9457a46038eba 0xadc422439b8736 0x8f411c851902a2))) (q (q (w 0x150a0a8c96d12e2 0x45c0db43a58632 0xc9453c4543836a 0xf42b885330c6f) (w 0x5741b7463b8072 0x224c0dc46cb8f6e 0x2c723f4c3210126 0x117c23f481b89d6)) (q (w 0x15060f9854088ff 0x9ea418c46112fd 0x9c4400427b8936 0x61e07881869003) (w 0x1fca32dc34b0cb5 0x23c4df47f3888a 0xd2e1a584309127 0x28420a8c5b502a1))))) (q (q (q (q (w 0x2d52218c46508c6 0x7ac0bc45b588be 0x22a61ef89a682f3 0x2bc45bc0090089) (w 0xd9428a49358166 0x10ec054496d8a0a 0x2b4a4dfc9af12ff 0x2ddc2ec49f785fa)) (q (w 0x28261c18377140f 0xf401c8ab9045d 0x24c28b4a118152 0x4de09b84188a2f) (w 0x33220cc5031211 0x8840fc8a19809a 0xf5c5184a5b844a 0x85c5418ae494eb))) (q (q (w 0xd1416a83ca9507 0x1f1c3e28a01150e 0x123449c42d58126 0x11fc26343cb87b2) (w 0xebc0748b48891b 0x3fe1e980fe9273 0x22455e85a50fc1 0x253c3c5875f041e)) (q (w 0xf5c27684ef0a5a 0x16bc2974a8986b6 0x2bc22d7c3d705d6 0x3cc202893f075a) (w 0x1e2c22480d50d16 0xa1408e84ed0f52 0x28c454486490b5e 0x9bc1ad894f0112)))) (q (q (q (w 0x102206ac3d70d8a 0x34c29645af9182 0x1ca406a84888c93 0x289436f83b681ab) (w 0x14744c743b786b6 0x10ec46840d581aa 0xc943ff85d90d1e 0x23ac4a444898646)) (q (w 0x704394468b807e 0x1d7c40387708fff 0x23ae10b87ca91a3 0x3543d881c10e52) (w 0x13b441c895511a2 0x234637984ef0ebe 0x3543d888eb1071 0xd0450040d58ffe))) (q (q (w 0x178c2cd87c506e2 0xc8453c819b0bda 0x1e2c41c80d50ee2 0x13fc277875f09da) (w 0x35637988d10f2a 0x1dc21b8c089104d 0x35606a83710126 0xcfe10b833f122d)) (q (w 0x223227fc68f14f1 0xe7c1b948d182fa 0x3543d648eb8166 0x253e2538120922f) (w 0x2c7c29a83410ff9 0x1e7c19085468683 0x1ffc48b87810e92 0x20e429ac6f30f5a)))))) (q (q (q (q (q (w 0xc942fd45478f5a 0x17ee19b83310646 0x1dea3fec2110471 0xefc1dd829f05f2) (w 0xb24233477b958e 0xf0436541498292 0x119e53b836e8593 0x1b2e1c284d10df9)) (q (w 0x245e0ee81a11375 0x23f6049817711f9 0x1dea47cc09311f1 0x245c56682dd161e) (w 0x210437b88fd0126 0x23e438386f91072 0x1f1c3e2874c8ef7 0x99e133833a8e9b))) (q (q (w 0xcee36c8b2b1695 0x1cd247cc0e91279 0x116c1a684ed05d6 0xe7c3fa86d906b6) (w 0xf3c20088390a1a 0x1fd619d86ff06b6 0xedc43786490e21 0x10041ba87f50cc6)) (q (w 0x20e428683cf066a 0x1bfc1ad88410dee 0xf6420043358676 0x1fd619d8b32876f) (w 0x10041ba83ad05c5 0x1c1408e87110fea 0x13b438185a7088a 0xd6c42086f71072)))) (q (q (q (w 0xb8e19a833b0dfe 0x2dc436f80d106e5 0xc4c1558b3f079e 0xcec37f835b05c6) (w 0xe4c2a588ca81a3 0x19fc51086930cc6 0x1bf4381846d0b9a 0x210437b84ef09da)) (q (w 0x1c2c19d86ff06b6 0xd42068c83901a2 0xb1420f42ab8636 0x17b42b18a1085c7) (w 0xd4404486b68637 0x1c0441c8385083a 0x82c1dc84ed01a2 0x85c26886fd070a))) (q (q (w 0x34438088390a06 0x1cd219ac8410dee 0x18ac27682a1095a 0x20e4286834d050a) (w 0x1c2c22d811d000a 0xfac1a88089166e 0xcd438880d10e02 0x1c043658838866b)) (q (w 0xaac19a833b81a2 0x1c4219ac3eb0557 0x1bdc41c83350866 0x344380833b1082) (w 0x204a155c2ab0772 0x7740f5892f0646 0xcd628188871382 0x2da2155c2ab0db1))))) (q (q (q (q (w 0xe242c543738126 0x16f43048743115e 0x20044ff8373079f 0x1be4383877b0126) (w 0x1c0442086f71072 0xaac37f837381a2 0xc7438844338e16 0x1c1439d86fc895b)) (q (w 0xc74388811d09de 0x1c0442086f70126 0x10cc15586ff01a2 0xaae41c84ed0e06) (w 0x1bfc08e83730e15 0x1c0441c86ff095a 0xdce42086f701a2 0x11443f28b810241))) (q (q (w 0x31c4db870b0c0a 0x20e437e80d10e02 0x10ce30389f6818f 0x19c42b186ad140d) (w 0x1be43838ae50cf2 0x20e428188410dee 0x1144090848f095b 0x20e437e85230e16)) (q (w 0xcec06383bd0786 0x34438082ab06b2 0x1cdc4fb89be89a3 0x19dc2cd85630c1a) (w 0x1c1c10b8ae50cf2 0x140c42086f70df2 0x123c06887011072 0x31c268870313de)))) (q (q (q (w 0x1bf406887010e22 0x31e155837306b2 0x2cdc38a86270b05 0x18442e186b916c6) (w 0x22bc30387cd12e2 0x31c08e870b09a3 0xdcc1ac833b0dfa 0xaac41c86f90e0e)) (q (w 0x210437b80d10e02 0xcec29186fc818f 0x1c04155883906b2 0x1704446437381a2) (w 0x12b450881530ac2 0x12b642086f70df2 0x2842219c6ad0865 0x12b625685e50ab6))) (q (q (w 0x210437b831d1071 0xa7a18ec0d10e02 0xcd41e183bd095a 0xcec37e841d0866) (w 0x1c1c18e86ff06b2 0x1c0415588390df2 0x1c0c42086f701a2 0x19fa18ec0c70e0a)) (q (w 0x11ac4c58959146a 0x204455985cf0c0e 0x14144cc83230bd2 0x140441c80d10e02) (w 0x9cc43d43358556 0xcd436c44ad85ea 0xa2c40b4335888a 0x106c508428b8d7e))))))) (q (q (q (q (q (q (w 0x12b419a829f0516 0x1bf4385841d0866 0x1c1c1ac833b06e6 0x34438082ab0df2) (w 0x1c1438184451072 0x22bc163428b818e 0x173c311860b0557 0xca40a343358b92)) (q (w 0xa544a6843b13b2 0x1be438385d9066a 0x1c0422284ad081a 0x11dc556414781a2) (w 0xc9c44a432985fa 0x15dc0a343358776 0x1c1c2568329053e 0xcd4222840d0df2))) (q (q (w 0x51e06887011072 0xaaa194c0931001 0x17d43e286290c0a 0x21f4182836a8557) (w 0x23415586d10876 0x984194829f0bb2 0x1c1c19a814704b2 0x34438088390df2)) (q (w 0xfc44964147888a 0x234117843b0122 0x2443ec86d08123 0xa7c2ec8445011a) (w 0xde437c87070712 0x20e40688701028e 0x11b431182c6811b 0x253413089310b92)))) (q (q (q (w 0x103437c808d007a 0x51c1c48379088a 0xca406887011072 0x1c0414586ff0cae) (w 0x31c382870301a2 0x2762046c4ed063a 0x29e401e863b09c6 0x840a540918152)) (q (w 0xfcc15b8510818f 0x272450440d18712 0xa2e1378354828f 0x163a155c08f1395) (w 0xade26384cd027a 0xb2046c08d0e19 0x6ec046402d85da 0x7e40c38b008377))) (q (q (w 0xf043ef89ba858f 0x36c0fc42ed941a 0x7e206dc0e5018a 0x27c4532431d844a) (w 0x13044a94227844e 0xe1419888c71022 0xc1423684ca8653 0xcd637786e70de6)) (q (w 0xcee3b885470ebd 0xdae04280810089 0x8340db8aeb1671 0x1f0c0498a8703e2) (w 0x166c19083850336 0x29bc2f185ed0a9a 0x89424182e4841b 0x2a2172c2410442))))) (q (q (q (q (w 0x26ba1b9ca3911c2 0x13bc37043f38e2a 0x10763da89588837 0x2c9c2ad84e71029) (w 0xf4c47544c18146 0x44c35a816087a7 0x132e10e8157093a 0x10120b0c88502c1)) (q (w 0x2daa2a5c0f50752 0x67c54d4577934a 0x179656488448b4f 0x1d6a017c02f01c5) (w 0x29aa304c7a91546 0xd6c41e46278fca 0x9a613480088c53 0x14b231dc0d50f01))) (q (q (w 0x21844ee43d187a2 0x198e46686d28caf 0xcbe2368449065d 0x1a5a33fc1e7111d) (w 0xf413088bd0b96 0xee41a646938892 0x16de2db86b304de 0x102a1f3c27f07cd)) (q (w 0xe14197440b862a 0x1ace41b8a6a8d5b 0x213c30e86691311 0x195c0d546b58bd2) (w 0x195e0f384e709be 0x112412e86b514f1 0x11b40f3865708da 0xe4c33188ca8caf)))) (q (q (q (w 0xe14291466388da 0x178c19486268a47 0x140c1e0832114de 0x15243e68a528653) (w 0xfc4cb462788da 0x836551820c8d6b 0x28b235cc1cb0a8e 0x24742cf87c303ce)) (q (w 0x2340e585470126 0x1b2e37a8773037e 0x35432b84ed0f19 0x1bd40e0872b09d6) (w 0x1ec45518a2c8da3 0x1b4636887830dea 0x158c43c860d028d 0x25a432686450c96))) (q (q (w 0x1b4627586d0828f 0x112440b8147098d 0x236a369c30504ba 0x1bd40e0872b1546) (w 0x2c6407986a68db3 0xcdc34683750726 0x167c2ad884f152a 0x1cac0f387c3157a)) (q (w 0x1e3432e84eb01aa 0x1e0c276835b0382 0x1bd436887ab0db2 0x232365c8e50d96) (w 0x17bc59746d1837e 0x1b6629f848b15fa 0x11b42a487cd11a9 0x1b2c27787608dbf)))))) (q (q (q (q (q (w 0x173c04a8ae88d97 0x157c12c87c70f8a 0x27fc053899f0ab2 0x25604989691002) (w 0x150a363c6c713e5 0x162c2be80a30f92 0x24c400819b12d2 0xe640d5457d8072)) (q (w 0x16ac2cf8a87036e 0x26341ccc19b0126 0x23439487210126 0x99a0dfc4eb037e) (w 0x2872133c0091482 0xf9457846f78962 0x1fbc2c586a50562 0x1efc50083bf0776))) (q (q (w 0x1bdc2bc85430052 0x1e7c19d85ef0afe 0x20fc19e89690842 0x6dc3e2855b108e) (w 0x84410a820f0336 0x28c2ac87c7150e 0x17045338a330126 0x28c2ad8561108e)) (q (w 0x6fe0df86cb0126 0x1b422bcc211122d 0x55401341bf837e 0x6fe0e081be804f) (w 0x17922bfc3eb154d 0x85c26145e59216 0x1a96224826a8987 0x28ec07e8aed0bf5)))) (q (q (q (w 0xf6a368c9691022 0xdb40e843db8962 0x74616d883110e6 0x186c20b84e3065d) (w 0x4b4209432f8cca 0x2772018c0311206 0x974370412d9116 0x105e3ed84c48827)) (q (w 0x12c602d822d01c1 0xe7c262c00d116d 0x13121cfc3ad1652 0x3cc20544c58022) (w 0x11b419784188817 0xbdc1678292865f 0x1342149c6430b96 0x12c18f42cf870a))) (q (q (w 0x134600289350192 0x138e37784490dcd 0x26bc2ec849714a9 0x13c6278808c8c37) (w 0xe3c13185991211 0x85c08e86ca8b33 0x1c6c1ad87188def 0x974224832e8df3)) (q (w 0xb3a37ec385065f 0x13ac37942cf92d2 0x26444d783f68dff 0xa4430e86070876) (w 0x17a4408808b05fa 0x232c35b86bf102e 0x198a148c25d12d2 0x125c53f46638892))))) (q (q (q (q (w 0x14445ba85208e03 0x140c4b486690cee 0x178c3f2884f14e6 0x15de1c385768e07) (w 0x1b020e1c1a50385 0x10ec382c0a911c2 0x1c1e045808f0a72 0x1692382c03d0e09)) (q (w 0x14e42a183251386 0x1c2e4b4857b0e2a 0x2952251c4a31049 0x17642c182f5093e) (w 0x1584052470d935e 0x1c2c52680390b56 0x1c2e0cd89690e2a 0x6d4448808f0b41))) (q (q (w 0x167c4278a79064a 0x84455e87c30b4a 0x1c460cd896903b2 0x29442786370875) (w 0x2af43e1855b0b3e 0x764455463792d2 0x1cee1dc8a248e6b 0x1d3a3bdc0ef0795)) (q (w 0x10d437147b59546 0x73c43147d98dc2 0x23c00b80030ace 0x28c42d80c10116) (w 0x167c2b0856d0152 0x25a451c81f3071a 0x23fa3efc4f10336 0x1fbe2b0884f0c1a)))) (q (q (q (w 0x1fbc2cf87ed0b45 0x66c3ef875f070e 0x18ea3efc4f109d6 0x66c27587df06e6) (w 0x168444847ed89e2 0x15940568129039a 0x25a404787150182 0x15b42cb87c703e6)) (q (w 0x7360cd8a390b3e 0x7340db80270fc1 0xcdc19183250036 0x25a421083931232) (w 0x167c42785970f8e 0x9e278819b1472 0x1d443a783710145 0x167c2b087ed004e))) (q (q (w 0x13ac3ef863b1472 0x2992013c4f10336 0x13bc01341cd892e 0x7640f1870c804f) (w 0xa4445587310706 0x1c144b482170e16 0x115409042918336 0x26a21b8c4eb0de6)) (q (w 0x267c2ad843b1022 0x1c442c187150146 0x51c2388a8502ee 0xc1422486d3102e) (w 0xdc424784a70f52 0x1ca414887050d96 0x1e7c0cd89690842 0x13ac4aa878b09e2)))))))))) (q (q (q (q (q (q (w 0x13ac3af86f30382 0x25620a3c4ed09de 0x8745454291961e 0xdbc2908511077a) (w 0x123c365850303fe 0x25a40908371823a 0xdc64b483708243 0x176453287150fc1)) (q (w 0x144427484770646 0x166c4b4850303fe 0x213c33488110c0e 0x56c081819b0d82) (w 0xe1446585ed0a9a 0x1f94390812088e3 0x19a440886070bc6 0x7840ad8103109e))) (q (q (w 0x232c2f6854d0f86 0x115427883851546 0x1c941a986ac8da7 0x232c42786690da6) (w 0x2a8c276871d0db6 0xd4e0a384f1070a 0x1ab61a984ef0e2d 0x153430e866b0259)) (q (w 0x4b60f381a90b3a 0x166c2b189cb0a85 0x14c424784c70c9a 0x40c2c1857b0e2a) (w 0xc14224846d025a 0x1b2c4d9894f0eb6 0x83c1088217042a 0x66c38289690842)))) (q (q (q (w 0x13c2096c4f10eae 0x11540964543915a 0x13bc3a986e10a86 0x51c1a986ad09da) (w 0x40c0f08370825b 0x19a40ad87c30062 0x11442a687e50c0e 0x17b42f18811109e)) (q (w 0xe142db83370dde 0x1b9c37084130dd6 0x13bc0a384eb09e2 0x1bf437340318382) (w 0x4820adc6e10dde 0x213c3f286070cd2 0x232c37585e31022 0x3e40f081f1070a))) (q (q (w 0x56c37086e709e2 0x51c36581c10a02 0x19ea018c03109de 0x3e611880a9007e) (w 0x138c0b9848f0669 0xfac08e82450a5e 0x3e40e084eb0452 0x153432387c303ae)) (q (w 0x232c2f685e90ac6 0xc40a384f1070a 0x13b42778b3d0bce 0x2bd2018c027025a) (w 0x3d449f83cb1242 0x704372869106b6 0x2b7c0e88ae481f3 0x486419838f0432))))) (q (q (q (q (w 0x1bdc36583370a06 0x19c408e884f0cd6 0x165c2cf854d0b76 0x9743e18abd0d42) (w 0x79c27786990cae 0x108434a869f0d3a 0x4b6278819b12d2 0x10120a3c21713c5)) (q (w 0x2240a38ae1161a 0x13c41ec892106a2 0x22b20adc12d06b6 0x56c31d41d1842e) (w 0x6220adc0f909d6 0x1b2c1f3811d073e 0x3e4096835b02b6 0x130a096c4eb0c76))) (q (q (w 0x13bc3a8415b83ce 0x13c43be86570433 0xcd638d84eb0c76 0x16ec338866b0241) (w 0x2af42cb854d11ae 0x12fc27787510f86 0x1b2c2818217066a 0x1de40cd89690842)) (q (w 0x13c438d81e70eea 0x1df2090c4eb0c76 0x13c43ba8657023a 0x48410c84eb0c76) (w 0x13b407c812d0e36 0x2294013c0270062 0x123c29086ca8063 0xc6437b84d912f6)))) (q (q (q (w 0x1db426f8455032e 0x1d9432b8a790dc6 0x213c54a868509da 0x165c2cf87e50ac2) (w 0x1c640f3874f0f86 0x9c3b884f10062 0x1c62018c4ef09d6 0x74446e40f98382)) (q (w 0x13c408e86cb0243 0x4b601384eb0ee2 0x1dc4365812109e1 0x1f0a090c02709d6) (w 0xcd6289821990c2 0x87424c88371609 0x1564014885e86a7 0x23c01c80a7125a))) (q (q (w 0x291c16d83ce8053 0x1c644de84c707f6 0x1f34323860d0b72 0x16ac3e3887f0382) (w 0x6dc37185a50b52 0x1da4278819b12d2 0x1db42368449060a 0x1dc40188763025a)) (q (w 0x9c276876509d6 0x133c0a9858686e3 0x191c21f8ac9098e 0x16942d488470f9a) (w 0x10fc10f43cf88da 0x15343e687c30e86 0xfec30886070b86 0xc140ae84a505b6)))))) (w 0x1a4c4b487150c72 0x15d88da 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(8,119860593524883),(9,1966243),(15,8117414157133615939717),(16,14228693133),(19,136904701567062),(20,57179973763079),(22,15436669071),(23,8191250689517230866567),(24,136904701648982),(25,7305658333200229924999),(27,12101573076290661130247),(34,131951194325124),(35,35738289143816),(40,56825896815999337094086789),(41,71334740861516989099909253),(47,837764099563708551),(49,67102983767830900373586054),(56,68007870329103000978653317),(57,7674638256168252833927),(62,118209647976595),(70,1474612),(72,7221379702755353480213822851006516),(74,20771337627079657097625393835798495236),(75,188022327492615),(80,18858082357),(99,71334445664062866655125668),(104,114860939934234693262360653),(106,138555177050236),(109,477902286114187410320435323021),(123,3457034751262653465548172257791866849957298180),(124,1121513966301528128),(125,131957302001805),(126,218259904036963),(127,1013430327178862752),(131,1315079681447600132),(132,1315106069726666756),(139,1324114369768120326),(142,140204444623079),(143,126455515504774),(144,139654688727126),(146,122113314269304002955452469),(149,1806001728584532012),(150,136905372786774),(151,37782916828108075846828117),(152,1135011022027219100),(153,102266259734690),(155,107598382910851810972803117),(159,307041168638461097597651427356),(160,11363685274753373192237),(161,111225344837124888237309997),(162,72544293960501566989910176),(163,572025876515299350),(164,138554371768461),(168,63144820480369490933441471402446692412),(171,170427658133519),(173,572025879736623157),(174,4504922053187593648855052803921922622052802583),(176,8620969961438410949266135018946574),(177,53332488618006),(178,76774980764686125607600270),(179,47832917049397),(180,9372026980913873797318),(181,572017632392921147),(182,1148549861811667150),(183,131957436235919),(186,1441187619047596049),(188,1441220604597739537),(195,66498041319243261519470732),(196,1148541614803320989),(211,27807507699143586621923340),(215,169328347848749),(216,124825649627337670324174911),(221,12953395252),(223,9187518973138468347991),(225,12886278197),(226,16644571189),(228,8080633258976881049740),(229,16979255381),(230,2576145827664243249198766473338924),(231,155039394127890),(232,69827377504309),(233,9150598491436335333533),(234,76473450412166855875903645),(250,572019281996005463),(252,869298643609600157),(254,851279847053607069),(255,1585336894333091919),(257,1139543211641413805),(261,4686022487209388245054),(262,563003285574426677),(265,51344007512730298545539453113579569196),(268,25568968757),(272,106115691282594),(273,9408924972108614082722),(275,63473212944555885574409613688323981356),(277,140200551743650),(279,1842008532686258180),(291,80273342496835),(293,1044962114592628775),(295,1139547060267884750),(296,66498890031614532596768916),(297,896305396087570564),(307,65894427121817113412665477),(308,1031444175261311109),(309,15385147569556574478421),(310,285879952189649323800356369704677015495351146732011564),(317,38387232159456451411697686),(318,812187197062890234389511913540),(321,9408924972111030304974),(322,126457663250566),(324,103375702624076647056949270),(325,122060220317767),(328,563003285440167958),(329,15348200035464847679556),(335,15053020595190753755202),(337,923326993851793540),(339,932334193106534532),(341,2293767),(342,986377388634980484),(343,80273342496875),(347,61146779990770191806619569453269368848),(350,13429734148748914237484),(353,8191210138978240045198),(355,4462608014786254092587878518456456),(356,14093884498192760496175),(357,8892199942722308776081),(359,4612194983465907298369),(362,68623545455525960599561125613449682988),(363,1148550411634647238),(364,1860056472676393039),(366,1842030525603495980),(367,128452427041132916653998094),(369,8560320689428623818916),(370,628946386297930165079093272738),(371,7637744768020833730696),(372,8117526762517664342163),(374,38386973832963681820311574),(375,9335137996365679403184),(380,123314603042287727034376258),(384,139102919516317),(385,1585320400853245969),(389,1585329197751713809),(397,27450318914),(398,869299744127860893),(404,4686036006804564664405),(407,4686036006804833140821),(410,563017030878855221),(413,138552828133500),(415,314470019275912682452529192982),(416,8560329629549615005718),(419,1540298698364862486),(421,7221384604042931439805398318759940),(425,38387896287284599928258607),(436,1585320401255923739),(437,1080981019094589574),(439,1720444885033402462),(440,1121523306579935254),(441,562979093835128840),(445,980554901272097694701622673437),(453,193520556679197),(460,129359711841280129877147701),(461,1013431426489106600),(463,1080987620459790493),(465,3023129),(466,8892344075504718160017),(473,1139543210634780829),(474,38387564223370526038982704),(475,1013430876934693072),(484,262472306053458114634320543810),(485,1013428677844246688),(486,311992929939422362203222278210),(487,8194863516362811662362238727618613),(488,140202833830078),(489,15101288605),(493,1148544913673674942),(497,136354408882380),(498,140202431127709),(500,1085494518219399313),(502,17114734799),(505,314468810091802611547631706116),(508,292768063861080086),(517,8302025743848334139537),(519,8301958157414907936913),(521,116559507660869),(522,436895898468384797),(523,314470926228504788307146055702),(524,14020097521898996146268),(525,16711483476),(526,1265580221278101584),(533,8781582528674029494438),(534,13208337187768711503919),(535,468430991934406694),(536,229260254863442),(537,563005485268770893),(538,391859901523525685),(539,68010194893611054185111712),(540,77077507502626044578029774),(541,218257487446025),(542,262463238002884740209226858500),(543,114859316620751259287593005),(551,15638257893),(563,519972560685200637016364630313066043916332),(564,72846340961465389056073890),(567,1603343596529541197),(568,314474552821514208057456500789),(572,172884213794315999365151217887529065201710),(573,38387896273771601955954735),(574,13429788193594314162220),(575,37480722248663321169739820),(576,9335137996365947863216),(578,15053034108739421585474),(580,3992279858616762383393142519677769382013452292),(581,14906410425567597305916),(582,500916249433740747871159991840370332123180),(586,279808000370424893023302664236),(592,13503521126143398363182),(593,31435797935126603150802980),(598,3837386691425694507076),(599,5172611206156221633643797888123037),(600,9408839372927153684625),(603,1144046262788341934),(604,1080995317645164718),(605,53174799185892145231849694438059335686),(606,1144045712428351662),(608,4612122914324044087318),(610,131956026753228),(613,1052357243690982083009507115055),(616,4868323061667661521313334088073349),(617,102770058298488782059905053),(626,1148550411634614491),(628,1927607717301207090),(632,2039860),(639,841831266974903526348243910660),(644,2576170584952838601561957374214188),(645,210015244501051),(651,436900847076171858),(655,16644177929),(657,563012082607071317),(658,487303126926414804873430394193598350737452),(660,13023838211936069525533),(661,2292174748450641620131001009364996),(665,1751936540138848260),(666,1134975281657454645),(667,277318517883936931955645480969),(668,1787965337157812228),(669,20671078453),(670,1751958533056086060),(671,1823994134176776196),(672,68725181423645),(674,1878069770264739893),(675,138546787311701),(676,3416421),(677,8302034751048126046365),(678,3547445),(679,463921344993206294),(683,3481873),(686,3449113),(688,3514649),(689,3547417),(694,3514653),(695,3547421),(697,3252517),(699,871612556682229075378531115037),(700,68723839295510),(701,3252519),(702,262474119515974513422542217225),(703,1148536666665009284),(704,2150173130585465956269840052797468),(705,1783483730447679532),(706,123706333732928),(707,1819512527466643500),(708,1148541612990840974),(709,14942340130748496445506),(711,32038895664264827462058000),(712,126035128867289459990233148),(714,11252991316006586122306),(716,37783433377473435775156301),(717,3547447),(720,30830043577577798159613956),(721,138555176222784),(723,15385134050510213914643),(726,9298276022417515315250),(727,77077323035183658147897504),(728,122113314269300151913250860),(730,14020390286112150470763),(737,3547457),(738,3252551),(739,1026900988382969956),(742,4612194980716322758673),(743,3481929),(744,1616849446199934984),(746,954843394345042004),(747,1878068121400131634),(748,14610298737421724516418),(749,1945622115810689074),(750,864771401797632064),(751,1134987379439861884),(752,1143994578694602878),(754,4237311749177297981555786200275051154778791982),(757,17114579007),(759,1819512527936544812),(761,3449175),(763,3514711),(765,12544263402266236141574),(767,67102504206532578171371670),(768,2535563670948496279326199803977774),(769,139104865665236),(772,76171182027701718755057717),(774,3514721),(775,963850593599782998),(777,1013430327178879111),(778,1008886589873487968),(780,1724931989905834064),(781,65799361937179488462671738836804452414),(782,3481957),(785,3383655),(787,126035128889807458127020068),(788,1139547610023682263),(789,126457864577158),(794,38388006967746293205229633),(795,14647169704821019549718),(797,138555176222816),(799,311994441502579288907440308268),(803,3481969),(804,140202632028311),(807,136904499298368),(808,136354073264332),(809,4686035996358532907030),(810,13577366650332836798481),(811,4612194980716322758709),(812,1139516821281816738),(813,14648255077280829849604),(814,1144039658134085701),(816,14056927951404959334448),(817,563012082606972957),(822,3210102802481169088534),(823,8892344075504718643407),(831,37783101282034714921148469),(837,508963937061093393),(839,32039670540121858879045636),(841,4169450604949961875461),(843,12101573076292473487368),(850,1878069771674361941),(852,38388006967746293205090369),(855,1441214007528095761),(856,114861087508177387602190381),(857,2576175538829796663165456852115536),(858,53332622835729),(859,50583239688214),(860,53332153114677),(861,1148541614803255489),(862,123314344747336099095494722),(863,50583239688200),(864,1387164214124494853),(865,1032518465439133596885661024309),(866,1121520017173307590),(867,6936846556150277352340245331492868),(868,3837359667078345818120),(869,17047691390),(870,1860038328989302806),(872,567611759686275942132553391360188931809286),(874,31435797993673398306619428),(875,1121476580557750356),(876,53171412006145085557749892663562256388),(879,126035128889807458127282244),(886,6912925781),(892,9187455935386055524416),(893,869296994543485073),(894,4686036006804833181781),(895,16711483516),(896,2576175538829833561149505236582446),(897,844313494799597097622094692430),(898,55528894382085),(899,14647169694375189299223),(900,572019281996030039),(901,982962778350955404078921195524),(903,1441220604597764125),(906,218257487486980),(913,572017632325853249),(919,1720444883154198590),(920,572010485097603134),(922,292768064599400498),(923,20804255763),(925,1121514519010656351),(926,8486502191785355886726),(927,1585336894333083733),(929,122113314260296803700711487),(931,136349240836228),(933,4685909895569302265918),(934,1860034479557951510),(940,9335034403677772824780),(949,9371959419221404950654),(957,1013428677844246721),(974,881516070503235683983752314957),(976,869291495843684413),(978,238052656554037),(985,62126769537041),(986,64685353331873199203819573),(987,1720444885033271358),(988,1540282755446382614),(989,74961702850860256048349329),(990,279807698323500494243930701892),(991,51682885550102),(992,423386198426435592),(993,20670021685),(994,3383639),(995,3383607),(996,2547993),(997,4161183766),(998,3416445),(999,563012082338471996),(1000,4612235516962065334364),(1001,30225580658762184805892100),(1002,2293847),(1003,14093884496544566927422),(1004,7896161319032365482037),(1005,1589840493758890006),(1006,1544804497485185046),(1008,170428463489046),(1009,186923151450197),(1010,3383679),(1011,3137917),(1012,391859901523542054),(1013,314474553079800153585719410768),(1016,1482876),(1017,14056914439506230026321),(1019,136350247157824),(1020,2531613),(1021,1860053722890649650),(1022,175926223011899),(1023,1135044006637436992),(1025,3137889),(1026,210562987049040),(1027,463918596079779862),(1028,3449141),(1029,17114579137),(1030,8302034753246746378385),(1031,1013430876934627488),(1032,3416405),(1035,436899747094724676),(1036,508960090381525060),(1037,2072790),(1038,2629941),(1039,8302025743848468381841),(1040,3449173),(1041,27808430166961558508511244),(1043,136904298913942),(1044,115465033918161135642271766),(1045,193522435891277),(1046,169881056804944),(1047,1720444885033402430),(1049,1720444885033271361),(1050,572010484829003824),(1051,14130714927699797540944),(1053,571992890159792166),(1055,2072663),(1057,17114521793),(1058,262470492037476332793191841836),(1059,3416373),(1060,32988906012694),(1061,2793781),(1062,34156213156237182209867824),(1063,3514709),(1064,13134590746619634556996),(1065,56631023558741),(1066,186922681532467),(1067,314474553079809160784839688240),(1068,4685909891719199367190),(1070,50583239802902),(1073,4612235510911798231069),(1074,3121509),(1075,1391681012522254396),(1076,176475643224114),(1077,3121463),(1078,508942496181698577),(1079,572025878327337020),(1080,169330361204789),(1082,3137879),(1083,69823350931509),(1084,3449161),(1088,3137847),(1089,62569032400989367489888392),(1090,1720545490481061935),(1091,4612235510914550038588),(1092,4612235510914415722556),(1094,175930383802416),(1096,170428463489062),(1097,6912622599),(1099,1396185707835727910),(1100,1531277205324840989),(1101,1711437685778513980),(1102,940937797626638517488289628182),(1103,4612172460519632535612),(1104,3579091739246523301948),(1105,1026926273861558336),(1107,1080990367291875392),(1108,140203907670241),(1109,292768064666509362),(1110,68723839320117),(1111,193521630584924),(1112,8191340761509778399374),(1113,4612194978517769166877),(1114,1148539962448511138),(1116,136903559659604),(1117,4612235516959917588540),(1119,3468379744108309430294),(1120,1148536666665394383),(1121,14020088513050473668653),(1122,3514697),(1123,4612235516961729716306),(1124,3547144),(1125,186923755470933),(1127,1531279404817883218),(1128,1441221707330756625),(1129,14021056788618216644668),(1131,563000536660934709),(1132,563000536660975669),(1134,136903559659584),(1135,1121521662883037248),(1137,12101573074642400837702),(1139,2924873),(1140,12545173125541533229092),(1142,71333560125763489279221905),(1143,2695176),(1144,1860056471401144342),(1145,11275468809),(1146,6510313489),(1147,53332488617992),(1148,1013428677374484637),(1149,20736819208),(1151,12988039205702968508501),(1152,2293765),(1154,292766964349321224),(1155,62870636653085369849487502),(1156,14020088513050473963612),(1157,14020088513050473570349),(1158,314474553079800153585719427120),(1159,4612235505416387600413),(1160,1085498367650930864),(1161,124825649627337670324174870),(1162,12101573076290661130248),(1165,314474553079809160784370073648),(1166,235851083325462),(1167,66497856833787026402869393),(1168,1040455223477985487),(1169,1013430327178879174),(1170,15237582618118167650308),(1171,12138453053641413378118),(1172,17114603713),(1173,136355549839465),(1174,468418346409443336),(1177,3407894),(1178,8855365009064546492550),(1179,38388006967745191277461552),(1180,1139534415280136349),(1181,8892344072205848141984),(1184,14020088513050473963580),(1185,1148541614467752086),(1186,1035945576267300947),(1187,1080981565830127687),(1188,1477242807164370961),(1189,314474553079800153584981114928),(1192,72846082459336082153635976),(1194,1135032458745126981),(1195,3137817),(1196,1585335794821406800),(1197,14020097521898996146236),(1198,1711436584052031547),(1199,136353871487108),(1200,1720444884831576111),(1201,841831266974935055394060419076),(1202,1148524020469465245),(1203,479138676634410564464328488649847200038956),(1204,67),(1205,13429788193594314162225),(1206,1711436584253612092),(1207,14020088501504192159789),(1209,1004420927289540672),(1210,13208337187768912715823),(1211,13208337187768711766095),(1212,1135029716073300092),(1213,9408924972660920287408),(1214,13134568226422474448964),(1215,218271849136146),(1216,1148550411231920273),(1217,14094897809210108289103),(1218,27490341011464),(1219,1441221708136063035),(1221,1477237858892283921),(1225,1720444884026376251),(1226,4026966038),(1227,53332622835720),(1229,35738289143830),(1230,9150557956290641444996),(1231,468418346275225608),(1232,33853833920188962826453008),(1233,1445725307562344510),(1235,140203907670238),(1237,140202632118434),(1238,122408425186410819356295234),(1239,119688342092277903713206338),(1240,4685909895568832315421),(1241,1004420928631717972),(1242,4685936917165254262831),(1244,1585335794821480477),(1245,292768064666484758),(1250,20937876497285489741964483696322510914),(1251,6493974569610130817159),(1254,13134644787616005505101),(1255,572019281995890755),(1256,108211847831768195333365839),(1257,1396172513696170031),(1258,51509735027119074660946957828498800644),(1259,186923151433747),(1260,881501563393400308432514744324),(1261,1531279404817883141),(1262,14020088513050138124341),(1263,1585329197751713884),(1264,193520556818449),(1266,14020088505352483135548),(1267,1002765588071216758497387053122),(1268,1612350795918622799),(1269,16980574308),(1270,1540287703718486038),(1274,77077876473537963310186646),(1275,193520556744781),(1276,314473646385435442613838397520),(1277,4685981958660562739208),(1278,1387269220639088644),(1279,563003285842878486),(1280,188022327492678),(1281,436895897662758934),(1282,4686035991409254170653),(1283,10330654112321108541506),(1285,1531277205324726301),(1287,1747565986921750532),(1288,27449819202),(1289,140203907596463),(1290,1085491220154384529),(1291,8301967182757513920662),(1292,66497856833787026402918545),(1293,140203706294462),(1295,140203907473601),(1297,2924853),(1298,1121518367436087446),(1299,63477573957288180182837350397078986774),(1300,38386973823958132034338845),(1301,140202632405191),(1303,8302034753246813757597),(1305,169333179818037),(1307,18790662161),(1308,1387177408264028189),(1310,1441220604597878813),(1311,169333179719709),(1313,9408852908468806017232),(1314,1139534415481462938),(1316,140201759989950),(1317,1396185707835703318),(1319,1396185709312221237),(1320,13577312605488242237457),(1322,4685968444013859700798),(1323,62871706577752443885592712),(1324,72845344589573134576918664),(1325,544751955003749634081444544657),(1326,8892344075503711551645),(1327,9408654724793481052317),(1328,13577312602188096593959),(1329,210564865859637),(1330,314468809833471633322033012780),(1331,1441321209911746605),(1332,13134550210374361849892),(1334,572024229797994543),(1336,193520556802065),(1337,210015244632123),(1338,1148541614534877319),(1339,2576128491667288936085707345477676),(1340,186923755413586),(1341,2924897),(1342,193520556818509),(1343,309519165997544756919495245870),(1344,136355548766289),(1345,572024230267854908),(1347,170430141284405),(1350,8892344072205713907872),(1352,1878056576125411410),(1353,14093884498193834369086),(1354,2293777),(1355,463926292795531286),(1356,140202833592431),(1358,126045163959114853190877234),(1359,5838979125),(1360,15089914069593136472110),(1361,563003285440045109),(1362,1035949974583173326),(1363,999917878961782916),(1364,4686036006804967137333),(1365,136354543165644),(1366,32644834507279763107266628),(1367,35738154827784),(1368,572025878461734977),(1370,218271849136151),(1371,2072676),(1373,14093884496543895789647),(1374,1878056575655444533),(1375,8302025743299115614368),(1376,277331515939669825596911108140),(1377,14020088513050138288205),(1378,1711436585126060123),(1380,1711436585125765173),(1381,14093884498193834369118),(1383,13577312605488242360365),(1384,572025876515299357),(1386,32040297616812779986280454),(1387,1477237858758156356),(1388,13208422760010325221414),(1389,10773281382950808887300),(1390,186923755429973),(1391,14020088513049668362285),(1393,1711436585125814331),(1394,1720444884832075841),(1395,15089945617330784911409),(1398,119688268305299409180672066),(1399,9334921800490532733085),(1401,1035947774888738918),(1402,119860593524904),(1404,14020088505352482988085),(1405,4612172442925433061398),(1406,14905446628856040955950),(1407,13134550211474074664996),(1408,6494042131851214160008),(1409,1477237858623922246),(1411,8892344075504718569632),(1412,16643530805),(1413,945897415875457571913424764975),(1416,66498779238544706290983045),(1417,14610393321808985440300),(1418,14905446628856040898589),(1419,1117016417277452433),(1421,14905446626656480772125),(1422,16980574422),(1424,14093884496541143916583),(1425,172884213875458018691234231915361341915180),(1430,1013431976379195590),(1432,1400689311288639550),(1434,37783470270965980770877486),(1437,562997787881906229),(1440,1950115267862741039),(1441,51510140682745135012031167555195731990),(1442,2535563671855448907461402672087084),(1443,136903425425472),(1446,1540300897656692758),(1447,5838962741),(1448,131956831748201),(1449,1085491219751624864),(1451,12545173129390964834357),(1453,13134568226422474448981),(1454,8892393607403165769904),(1455,139102583947432),(1456,1035947775090065607),(1457,194069977014277),(1458,68725315641373),(1459,21104029996757999467943174895263260718),(1461,102769025321361849212117070),(1462,1010196854899879905402200621122),(1463,102769025321356900939972684),(1465,2211045119104011747347490360803356),(1468,2072739),(1469,13134644792563942072388),(1470,572025878663061566),(1471,1013428677844271297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19342e1874311b9 0xf3c448815d098e 0x10841b8808b0a7e 0x11b4349876912d2) (w 0x13ac3b881210a3a 0x13b43b284490052 0x1d8c096876d060a 0x13c40cd80270062)) (q (w 0x1b8c3d280f88243 0x9c3b884f10c9a 0x6bc56a40f989d6 0x5760cd84490052) (w 0x57410fc1e10f85 0x2b243588ad482bb 0x16742a6861d0cd6 0x1124014846d02ba))) (q (q (w 0x3e42678a610336 0xc143b484210242 0x13ac3b8846d0892 0x4b43b684ed0eca) (w 0x9c018876309e2 0x1c142be8094804f 0xc604989ff0336 0x118437586b3037d)) (q (w 0x1b7c3034095804e 0x11241c48259115e 0x108404a803081f3 0x1124236802709e2) (w 0x1c82018c0f9060a 0xcd427881e70382 0x25627884650dd6 0x96426f850505a9)))) (q (q (q (w 0x1f342c8843f1282 0x25a42ad8559108e 0x24c051844908da 0x6dc0aa8ad481f3) (w 0x1f2c05185590f8e 0x1792000c19b0002 0xa41a3846f05ee 0x2b142d08277012e)) (q (w 0x2a1c0db834b02aa 0x15243e687c70f8a 0x24c4b4855b0ab2 0x66c382844908da) (w 0x7c40f080010146 0x1084018809501f2 0x11b427880270126 0x13bc1a086e08053))) (q (q (w 0x13c40cd86e7089a 0x13c2018c0270126 0x2560138093132a 0x13b404a81e711bd) (w 0xa601484f10062 0xcd2018c8fb1471 0x21643ff409583e6 0x13c407cc6f3037e)) (q (w 0xa431d80270126 0x3e431d402989d6 0x9c04984eb09e2 0x1c940e086ee81f3) (w 0x7c40a085128243 0x17c44278288825b 0x176c2eb84e90ac6 0x118c27787570642))))) (q (q (q (q (w 0x9c27880930336 0x5763ea80268283 0x1ee404b83c70da1 0x293c5a3832114f2) (w 0x156440887c70f8a 0x1084277815d0ab6 0x140c0a0809309e2 0x47401380f90d96)) (q (w 0x79c0e08724812f 0x2474377859f0f86 0x24c04b84ef0eb6 0x13c407c8029004e) (w 0xd345158aa4804f 0xad424a402987ae 0x102a04bc4c9099e 0x7d437140f9875a))) (q (q (w 0x23208ec3b907b2 0xd6c014414189ee 0x14f4507415d804e 0x44c209825f0b3e) (w 0x7c43368807123a 0x1f64190853503c2 0x66c37586e116be 0x6fe37182750126)) (q (w 0x1efc3e583b90bd5 0x1ba413a81bd011a 0x210c3718093004e 0x143c28d86f28513) (w 0x2d6c0eb837508d6 0x20442a48abd066e 0x66c43142b5888a 0x1bd428181bd011a)))) (q (q (q (w 0xb5634886e50512 0x23cc183841d0151 0x75c17282cb0cfa 0xe140de808d11ae) (w 0x1b9414480270d56 0x106c22b86ff05aa 0x11c404642cb8dce 0x103427786e1037a)) (q (w 0x1bac37286ff0596 0xa2437a80270dd2 0xc6447982988513 0xad42e58b7f05e6) (w 0x13b4373844504ba 0x1ba419681bf06b6 0x6f40468289004e 0x2a345a98af4856b))) (q (q (w 0xd74118858501fe 0xa2614482b50dc2 0x1a4437988f306e5 0x152c1cd83a7061e) (w 0x1bd215ac4050812 0xd7415a83df023a 0x6f404681bf0336 0x1bbc01386e9067a)) (q (w 0x18aa08ec0ef0512 0x1dec3628b610c26 0x1b8c1ad8b7f07b2 0x2b2a08ec027023a) (w 0x15d44fe41bf8c32 0x22c2a682b58a7e 0x224c148861116c6 0x66c18289590a46)))))) (q (q (q (q (q (w 0x1b740de808d070a 0x47437280270dd2 0x47620d82890dde 0x41613281050da9) (w 0x295a08ec11d0dfd 0x2320ccc0f10332 0xf405241bd89fa 0xa4608981b88513)) (q (w 0x241c037802b0c55 0x542165c02d009a 0x21c046415192da 0xb561ea866e810f) (w 0x10e2172c3eb1355 0x221a1a0c2a907c2 0x2d3a1a5c50506f2 0x36452d437183ce))) (q (q (w 0x63e110818f120e 0xdce2f6866b11a5 0xe4c1b9856f0185 0x81e103808c86e7) (w 0x232085c10b0119 0x1fc04640838106 0xe6e27d808c80ff 0x2320e3c1a5038d)) (q (w 0x1fc404642098412 0x7f60fe808c875b 0x232098c1a50261 0x297c046407d80fa) (w 0xf3e0d285ac811b 0x10c21f0c1a50b69 0x215436041a5834a 0x6447443e784ca)))) (q (q (q (w 0x9c3aa440b8036 0x2c2c2f244138eba 0xb6e16d83c88837 0x107628185210f6e) (w 0x218a218c8ef0d2d 0x22c29f44398a06 0x44c0bb883a889b 0x1156275877088a3)) (q (w 0x211401e825b0861 0x1f9439b8a7313aa 0xf0c0cd84470f8e 0x12441828a55077a) (w 0x131c550848484b7 0x18143208239115e 0x5ec1e1825b0b72 0x111c228884d14aa))) (q (q (w 0x66c18282170922 0x7f448f808c84b7 0x11460748a5c8863 0x1f143668a270691) (w 0x4f409b43498fca 0x4f60e58546826f 0xcda0e5c3d70b5d 0x20445ab4457909e)) (q (w 0x27941984463908e 0x167c2a6884f0cd6 0x1f5c4c9850888e3 0x5ec17b82ff0fca) (w 0xed43de861702ee 0x1114206825d16b6 0x11b4097417b8922 0x187457f412f888e))))) (q (q (q (q (w 0x1f143f28828890b 0x130e1798162894b 0x242a267c2fd07f9 0x140c2a682130cd6) (w 0x12c04180ce8427 0x138e17b84c6819f 0xd6c49186130509 0x13de5308ad889d3)) (q (w 0x13a601382a909d1 0x2dba216c42d0a49 0x2dba159c3370566 0x54227dc5631022) (w 0x1bc20a8c2d103ce 0x1bc408e81c309e2 0x70e2878336823b 0x1312168c3871031))) (q (q (w 0xeac1ce85fb059a 0x60c08e43ab86ea 0xe9c077880e8307 0xd741ab8b1c874f) (w 0xf74406435d874e 0xf764f6876e874f 0x180c27ec1c10239 0x156c40883aa8a03)) (q (w 0x1e6c0cd8a951126 0x142627e89ea8757 0xd5422480890d15 0x6540c987a70d12) (w 0x14d634586888a4b 0x1a3c583846f0f4d 0xcdc19982ab06ea 0x20442a4856107ce)))) (q (q (q (w 0xb342d285ab108e 0xd521f3c25d0f36 0x83c3f0846f8112 0x1fdc1f38659048a) (w 0x9fc292823107de 0xf5412e811d0d9e 0x14241ae86030eba 0x464112842a8a87)) (q (w 0x9fc2928543096a 0x47412e860307aa 0x10ae284835d0eba 0x285c07080990175) (w 0x2bbc0fd865900c2 0x1861ea82a9048a 0x51434483ab0a35 0x1840ca81930486))) (q (q (w 0x1fdc30184110542 0x474367823107de 0x1e4c284835d0eba 0x17434440618856) (w 0x2661ff83ab05e2 0x11ac14c88e710a1 0x264203851b05e6 0x117425b8123006a)) (q (w 0x1b5408084110f4e 0x1e4c222825d081a 0x474120823f0856 0x66c0d98111044a) (w 0x83c3f08089069e 0x1fdc1f3884300c2 0x14243ae823107de 0x2661ae860307aa))))))) (q (q (q (q (q (q (w 0x123c2f187e514e5 0x121c1ba84d70bf6 0x2ee166830d160e 0x9bc01a89270529) (w 0x117404c84910246 0x4544ea80bb0f4e 0x6cc39b81110226 0x18410782210482)) (q (w 0x1b5408281010206 0x10ac3c9840d088a 0x1fdc42187af07ce 0x66c11883ef12d2) (w 0xf543cd86cf0822 0x1d7408e825d0c06 0x18627e850906ba 0x2bca04cc0b908d1))) (q (q (w 0x1e4a05dc651004e 0x291410186cf0132 0x111405d839d09d2 0x11040ca82ef00c2) (w 0x2d4204ccab7023a 0x1e220d9c0270382 0x6cc3d384f30892 0x70458e40998132)) (q (w 0x2a5204cc11d0132 0x1a24050c1d70142 0xf641108a15048a 0x18412782030d9e) (w 0x6540e341b39036 0x8c41f787f70366 0x13ac3fb41b389d6 0x13120e3c23107de)))) (q (q (q (w 0x7ee1ad86290ef6 0x1bc01580430559 0x51406b80d906aa 0x4c05c86fb01f6) (w 0x18dc589402b816e 0x169407180890fc2 0x8fc55e814d00b6 0xac28d81d70cb2)) (q (w 0x97408e84a30206 0xc7c52284f30f12 0x4c04c819b098a 0x71c12784070f36) (w 0x1ebc27a875d07b2 0x210c03081b303f6 0x1a24050851a8027 0x101c0098315058a))) (q (q (w 0x71c1ec81fb049e 0x13d428081b300c2 0xae0dd811c8027 0xe4424440138026) (w 0x2a44658a79007a 0x158c31188c5109e 0x111431086170c3e 0x7d2030c25d081a)) (q (w 0x1be0498491067e 0x97422284850bd1 0x2c8444840999196 0x28610e87c70fca) (w 0x47402180410e8d 0xaa4152831e816f 0x366086811c8173 0x269a07dc4590239))))) (q (q (q (q (w 0x11145ad410d87ae 0x22c0478532828b 0x6ce3048724829b 0xe2c01e871506f5) (w 0x158430680a90146 0x98c13283f28377 0x17bc11a41c79336 0x95422b859e83f7)) (q (w 0x1482101c41f0f86 0x114c08e4235906e 0x42e085811c847f 0x47208dc11b0239) (w 0xb8426c41198232 0xb5c25382830446 0x6440a542418896 0x242c2168a928297))) (q (q (w 0x1f3431187e51592 0xe241bc86430c82 0x11b420687eb098e 0x111c24883050a06) (w 0x11cc1c487ea8323 0x93e59887e08487 0x107212ac4470f25 0x48c08e42658fca)) (q (w 0x4740e087468247 0xa0e27787468383 0x47214cc96d0695 0x2de42ef42a188b6) (w 0x156c1ba86c2854b 0xaa612e80a30d6e 0x21dc162c9b515f9 0x14fc1dc83eb0bc2)))) (q (q (q (w 0xaa4044808b06aa 0x11140cd87051126 0x2ec1298247055e 0xa8c2ef82ad0eb2) (w 0xa0c2ea82a5054e 0x91e27e85dc8177 0x194427685c70176 0xa9415382a3055a)) (q (w 0x13ac06a40bb89e2 0x94e23283e081ab 0x207a133c08504cd 0xc5c0cc428381da) (w 0xa8e07683a68333 0x5b2152c90f0279 0xca409e416d804e 0xaa6230863e854f))) (q (q (w 0x11ea156c45f1581 0x85c17642af893a 0x36e18e80da85af 0xb1a176c4990e01) (w 0x39421842c781d6 0x89e126822685df 0x4720c5c18b0239 0x64c08e418d831a)) (q (w 0x6560ca811c8327 0x4720cbc1970239 0x10c08e4185830a 0x106020811c8087) (w 0x2087c10f0239 0x2ec3a340018116 0x5140e18abc8177 0x4762a4881104ba)))))) (q (q (q (q (q (w 0x70e05d8aa3048d 0x66c41380891091 0x185427e85dd03ce 0x70e3a380bb0386) (w 0x1b5a123c1e710dd 0x16c20e1c7470386 0x7042ee424d82f2 0x70c30780bb06e2)) (q (w 0x254205dc74709e2 0x12c0e0c19701e6 0x29400c81ac8387 0xca60f3899485e3) (w 0x8ac06b820700a1 0x14fa028c08301a6 0xa341b440d793ae 0x940018567015a))) (q (q (w 0xbec024400380f2 0xc4d7812707ea 0x282c44c82bf0d1e 0x1f0c2a8859f109e) (w 0x2a401285330a72 0x1e429484630ab6 0x30c3fc87c28007 0x139c41140038006)) (q (w 0x6400d8017034e 0x208440484d2802f 0x5c00180c10ad6 0xe231855b0152) (w 0x5645b583c30a4d 0x2084404889113fa 0x15a42b587c70fca 0x232c3e94017843a)))) (q (q (q (w 0x149a012c1ef1042 0xafc5b789af093e 0x8fc3c940799416 0x65408881130246) (w 0x1e42f6859b1122 0xd408080250ce6 0x2c6c10e85390152 0x960f287270a7e)) (q (w 0x167c3f2884f00f1 0xafc30d40c38b2e 0x943d382f9082a 0x87406181ad045e) (w 0x9629c853f1636 0x166c408867900f1 0x13f438f40798b4a 0x1cc401240c3804e))) (q (q (w 0x1e444881130186 0x160c10e819b03ca 0x149a012c1df03de 0x166c3f2889102b2) (w 0xdb45b785ed0bc6 0x2fc056829d0536 0x8742b28017004a 0x5e0ef81ef0b06)) (q (w 0x26bc024806907e9 0xae41fe40258aa6 0x15bc30380bf004a 0x73c19885ed1022) (w 0x7bc054801709be 0x26bc29340178aca 0x1f4c13184df02b2 0x6b450588991122))))) (q (q (q (q (w 0x211c40887c70fca 0x87400b855b0ab2 0x1c540a685830ae2 0x77c045808f0336) (w 0x9c3c7401783de 0x212c4ed40258f36 0xa024c19b0d82 0x18444c14003802e)) (q (w 0x7bc53284df0fca 0x217413185590ac6 0x1adc05188490f96 0x5e0cd80490006) (w 0x122a034c05b0585 0x2240a3407990d2 0x35441983b906a2 0xb52056c35b09e2))) (q (q (w 0x147c48a40bf86b6 0x61c03941118d12 0x51e24984e2824f 0x1e220acc3d90bfd) (w 0x28120c3c95b09f2 0x288c53441a783da 0x1dd40d4840d088a 0x42c06c81e70336)) (q (w 0x17c05d410b8202 0x37c07180af0162 0x2c602089c680bf 0xd3a0d4c2e116b9) (w 0x4405d41cf86c2 0x17ea004c009001a 0x63426d400d822a 0x1cf2008c0fb0906)))) (q (q (q (w 0xbac0efc3d714ea 0xf5c1ab8b2d0a5e 0xf6c1e884c483df 0x8be07a8a5c840f) (w 0x25ec488830d0011 0x129c272823f032a 0x135c09884bc851b 0x24ec004429b848a)) (q (w 0x3bc07fc3cb01fe 0xd5c07f40ef86ae 0xae6573829e81ff 0x50a15fcaa1053d) (w 0x94c3cf41438272 0x13c02c84c484a7 0x131202cc07300ea 0x1ce02c8315061e))) (q (q (w 0x22161c3d713e9 0x2a640d842d580ba 0x143c04b41b1841e 0xc4c004409786fa) (w 0x1340c5807685c3 0x26c019418b81ca 0xce140811b0082 0x5c201bc277006d)) (q (w 0x464116805b030a 0x1254246411b8966 0x68c19287fa845b 0xbae0eb88ec8347) (w 0x144217cc1e112b9 0xfc29b42ad855a 0x104021804485f7 0x1c00580ba808b)))))))) (q (q (q (q (q (q (q (w 0xbc1424007801e 0x12ec051400b805a 0x250c06981ee801f 0x1d2016c10d01fe) (w 0xbe0728a5905aa 0x296401783110011 0x8420f402f832e 0x8624180d90296)) (q (w 0x1d60d5813f0359 0x17a069c19d0e69 0x1c025804d0456 0x28443e489d280bf) (w 0x28c2058714827f 0x158c2a688110152 0x160c266864d0c86 0x84410a81e30466))) (q (q (w 0x64251847e8297 0x2b3c26380a90036 0x23c32385610a7e 0x1e42ce859f0116) (w 0x66c0a587c31092 0x299a00cc211042a 0xba00dc5c30a9a 0x52e01a802f81ca)) (q (w 0xf0c17a849b14a9 0x28c360871483df 0x8ae0cd85630a9a 0x4fe35e813f1089) (w 0x1a2428f8307132d 0xa162758b088467 0x67421d82b9155d 0x1d4a0cec5d9033e)))) (q (q (q (w 0xf344bb840d09da 0x1d5c308862d07f6 0x1e9422383050e5a 0x104c1bc8389067a) (w 0x2c2427783850eb6 0xe143ad84131552 0x1e20cfcb0909de 0xb560cd8849089a)) (q (w 0x64426852b0f95 0x40c16a81d9092a 0x1e2c4aa87050946 0x111c182879f0e92) (w 0x6216ac19b1126 0xc14455807913ce 0x232203cc19b088e 0x8b42c1864d0876))) (q (q (w 0x21343e581770116 0x78c0ec84950032 0x1d2416a841100f2 0x1e5422383050f3e) (w 0xe0c1bb87a9004e 0x2c24277819f0ebe 0x17ac4564019850a 0xe1427787611366)) (q (w 0x2ab203cc1d11612 0x176423e82f504e6 0x103438287150c62 0x1e7c3a4878b12aa) (w 0x31c20f419f8336 0x31e0c6848301b2 0x11140cf85eb0f95 0x12fc0eb80c70f16))))) (q (q (q (q (w 0x1d7c01387950542 0x14fc0fd419f826a 0x274c054803d05f6 0x22c3e385610b76) (w 0x21242cb859f108e 0xb9409a819f0f86 0x1d240cd889312f2 0x1ec401387950f3e)) (q (w 0x13bc3af838306ee 0x4fa0cfc007097e 0x21dc0f780d303c6 0xddc1c1819b042e) (w 0x1e7c3a484ef0ebe 0x1e40cf80270f2a 0x661428b090032 0xb8203cc0af0175))) (q (q (w 0xc4c47c40d389d2 0xd6c05f84e90012 0x67e2778751027f 0xf5c20088c102d9) (w 0xd6c554876102db 0x13bc209875b0ea2 0xdd4275863b033e 0x9942cb419f8032)) (q (w 0xcf4519821703f7 0xdf431d87330ef2 0x292116c63b071e 0x42c091803508de) (w 0x158401387770596 0x2c408f8a330b3e 0xa8401380e5009a 0x2a54343410b831a)))) (q (q (q (w 0x28cc2cf85610216 0x1c1f582e51426 0x18ec3be822d0f06 0x246c17b8a7e8217) (w 0x1dd208fc491121a 0x42c31d865709da 0x42e00c819f09d6 0x22091c9a30471)) (q (w 0x1f0a116c30f062a 0x79c3cc821703f6 0x4fc19e8aa912d2 0x7ec0ad879083f7) (w 0x1daa0fdc13f004e 0x16ec357868d09d2 0x1eac20187c3108e 0x79c0c483d901d2))) (q (q (w 0x5b209fc13f06b6 0x7ec09f416d86b6 0x18ec1be838f0216 0x641ba819f09d6) (w 0x4fe275863a8217 0x290c0c4cad10ec1 0x2fc27480090626 0x5b40c4419f86b6)) (q (w 0x4fc3a88699033e 0xe4c09f418989de 0x19bc069419f8d36 0xd6c1eb816d0802) (w 0x1a9c53180ac81a7 0x4fc1ba80d30726 0x641ba8189033e 0x12c05d40198216)))))) (q (q (q (q (q (w 0x11407982e700e6 0x1dc027800880e7 0x1140798b1700e6 0x6600c8b0880e7) (w 0x2d1a085c3070d69 0x1ca209fc01909de 0x4fc27e871b070a 0x156a09fc01909d6)) (q (w 0x2c020b6c0a9023a 0x124411a4185830a 0x8742a680748313 0x66c1fd8a550c22) (w 0x87c0f8884480eb 0x19c14b419f8f86 0xbdc13982df02fe 0x47c29e88450b1a))) (q (q (w 0x19cc43c86750922 0x1982033c4471596 0x47e23a890b035e 0x153408f821f00cd) (w 0x140c2488acb0cf2 0x19e2818a6d088e 0x47e07382250489 0x238c27f827904f9)) (q (w 0x1e6c495870504ba 0x174c2f687890f4e 0xf0c4d785c50456 0x1d143cd833d07e2) (w 0x5fe0cd87890706 0x125c308822b0bb1 0x5fc182807507f6 0xddc28687450f36)))) (q (q (q (w 0x1e9c00c83870706 0x13cc3ae87890efe 0x7520bfc13f09ea 0x6540038205023e) (w 0xe1c351837502fe 0x1c9c3bf84f50eba 0x1eba08fc019027e 0x1c9c08f817f9086)) (q (w 0x1eda08fc13f0032 0x1f94485836f039a 0x140c30386050f9a 0x1f2c0f88a64835f) (w 0x75638a81cd932a 0x1e240fdc19b0e0a 0x1e6c1e189af09f2 0x1d741bc83890e8a))) (q (q (w 0x201455d4225870a 0x2ad40e6422b85ea 0x17640cf859f0ac2 0x67e2818a6d0456) (w 0x29a0fdc1fb0bb1 0x42c1843b0e2a 0x1f94050812d0a16 0x18142b1854d0f9a)) (q (w 0xbd41fd86110c0e 0x140c382819f03f6 0x10c163419f8336 0x1c0738b110096) (w 0xba406d80c88457 0x1c0738081015e 0x13e40cf87888193 0x286206dc7450f36))))) (q (q (q (q (w 0x1d720cfc20101e2 0x8943d6877f01b6 0x1eb41c283790712 0x13c09340db8efe) (w 0x13e00380e7062e 0x36e09f811f01b5 0x47e01a81990a3d 0x6439380db02fd)) (q (w 0x11b404a40db827e 0x1d7428184f90f12 0x4c3d686a30726 0x1e9c06d80190e4e) (w 0x10fc564812a824f 0x1934321854d0f9a 0xe5c24b85fd098e 0x2a9a095c46d0b02))) (q (q (w 0x27e43c9892104ce 0x1c1ab836306ca 0x134421b834c827f 0x2a9c1ab8403010a) (w 0xd4c09f812b0562 0x140c3a2879b07de 0x100c179832d017a 0x11b407a837506ae)) (q (w 0x6439380130f5a 0x1e2449580070f4e 0x442042c3d909f2 0x1a4095c59d0b9e) (w 0x75c0fc831d0f86 0x27f200fc007003e 0x160c2a680698ae6 0x131c0f081f10c9a)))) (q (q (q (w 0x4aa09fc503066a 0x143c02987c3162e 0x24d4134813f08d6 0xb34139801f0166) (w 0x124453680670792 0x1d143cd83ef06ea 0xdf407a87a70a06 0x1c9c00987ad071e)) (q (w 0x1600a80050822 0xdf416681d515d9 0x2c8c09f4053871e 0xcd41a981e103e2) (w 0x2cc134841f08d6 0x14c0b4826f003e 0x43c0028793089e 0x1e6c1ba833d002a))) (q (q (w 0x1eb43d385030e8a 0x6439380f50026 0x1ebc04284110eba 0x97c43c8ad6800b) (w 0x7e263813f0c8a 0x29cc0888065056d 0x16743f285cf0c8e 0x7c28787c30b2e)) (q (w 0x29b403383c904e6 0x140c3a2879b0922 0xd5200fc38f06fa 0x67c031412b84fe) (w 0xa0405d80af02b2 0x113c031c12b02d2 0x144af801f0f26 0x1eb41f78375067a))))))) (q (q (q (q (q (q (w 0x1c9c07a87a70026 0x214208875d0032 0x1e2002c0070f5e 0x22438a80df002a) (w 0x19c3c981cd0066 0x1a2457683c9031e 0x14179830905ee 0x1e6c1f78375067a)) (q (w 0xdf407a87a70e8a 0x1ebc042875d071e 0x6439380130f5a 0x9a41714005800e) (w 0x33200fc0b9063e 0x12c02180b3058e 0x43c07a801f162e 0x1e6c0298a2f000e))) (q (q (w 0x2143ae87ad0e8a 0x1c9c00984410f5e 0x5400283750032 0x7c4af8062803f) (w 0x3d43d3837504aa 0x1422080190e4e 0x1c06d87af024e 0x1a9414981fa800b)) (q (w 0x1d143cd892b04ba 0x1e9c3c4846d0eba 0x1eb43ae838f06fa 0x1400c87270026) (w 0x36c3d78127010a 0x1c9c49480db07b2 0x2c8a002c0db0032 0x3bc3ae401f8932)))) (q (q (q (w 0x4c3d686a30726 0x1400c872701b6 0x18e1e9865080a7 0x14c517830d045e) (w 0x6439380db06ea 0x1606d83d9000a 0xe4c06a405389fa 0x19e27786950e2e)) (q (w 0xd6c1f789390c75 0x36c002805300ce 0x1fcc2f240678032 0xa4c3de862512ea) (w 0x103423686a5076a 0x229c276871d1146 0x1c9424887130e42 0x1cac28180270e3e))) (q (q (w 0x1c5c1c7837d01a6 0x14c033837509de 0x6606d80050032 0x13a40048313076d) (w 0x141ad8019017e 0x28a002c37501b6 0x18445b185630006 0x55c53081608033)) (q (w 0x6ac58d8499043a 0x22c29f84f31256 0x2a405182ab007a 0x192c33b859f0ac6) (w 0x6ec308860b0b56 0x1e6c0028305115e 0x5fc3d3819b0e8a 0x2172029c77f0d46))))) (q (q (q (q (w 0x12400b80030646 0x14c45987ac8007 0x1a8c3bf87a7000a 0x125427b8844802f) (w 0x11d4311864713d2 0x182c26e85050a0e 0x1f3c444889f0c0a 0x1d143cd8305115e)) (q (w 0x12c02188828093 0x39c02e80e312be 0x258c50740538326 0x23c0a6854d1022) (w 0x18443038b630786 0x1761fe807502c6 0x181c24b825709f5 0x22bc02e88170c22))) (q (q (w 0x1d743d383050e8a 0x5c05e850d09ea 0x143cd877f0462 0x1f9c17c401782fe) (w 0xf0c53288451526 0x1fac0df8475077a 0x1e6c0028a810486 0x140c3d38a6d0e8a)) (q (w 0x1763c987a704aa 0x284000897f0b05 0x18140f081f10ac6 0xc1445788890c22) (w 0x32405d40018a06 0x2033c22b12be 0x17421087450f36 0x1e9c00b87ad000a)))) (q (q (q (w 0x1202000c17f0efe 0xff43c482f301f6 0x1e6c3a280190006 0x65427a875d000a) (w 0x147a001c17f0d46 0x8a405580df01d6 0x15b405480c107d6 0x1ebc2cf80890ac2)) (q (w 0x7cc21c8a391092 0x1a8c00280030f5a 0xe000877f0336 0x121c04481a9039d) (w 0x194410782210f96 0x39c18083e3048a 0xecc102819509ea 0x5e00380030002))) (q (q (w 0x1f2a00cc8670f85 0x20aa02ec19b0e0e 0x1f2c4d6871516c6 0x7c42c385830e96) (w 0x1d6281801903c2 0x1a2428f830711ed 0xe8402b806680f3 0xf8c02980091162)) (q (w 0x13c033408581ce 0xce4033404f8762 0x3ec24180d9083e 0x2243c480b1069e) (w 0x1f2c02e82cb009a 0xf8c042820f0442 0x1d140028079009e 0x17600380e7032a)))))) (q (q (q (q (q (w 0x19e00483a100cd 0x542608adb0d6d 0x2c1a7899d0112 0x39c00283e300a6) (w 0x5b415e87d08017 0xac408f89ad0d7e 0x1d403c820f0016 0x15cc2c384bf0e8a)) (q (w 0x1743ae853d0c5e 0x1e4c53681f10b06 0x14281801903c2 0xd8442187af0f36) (w 0x29b40f8858300ba 0x140c00c81e10f26 0x400188430f5e 0x5c3d680050efe))) (q (q (w 0x130c03b400b8f36 0xd4402580430112 0x14e00383e3154e 0x9743e680a10559) (w 0x2a435f855b0ab2 0xd8402982b1023e 0x39c0ca84bf0eba 0x140c00c81f103c2)) (q (w 0xc42187af00f2 0x143bf80170f5a 0x13c03340178002 0x1e41f48033002e) (w 0x1dfc0008003000a 0x7c42c140018016 0xbf44d7400383c2 0xc44388890017)))) (q (q (q (w 0x66c53688930a72 0xf436c40178a06 0x6c05482ab0116 0x158c2e1830502c6) (w 0x71200dc8af0c22 0xbf415f40018002 0x22341fe81ff029e 0x184444b872f0472)) (q (w 0x158c3e387e50b82 0x13e10b85590ac2 0x17044d7860d099d 0x26ec11c88a10e2a) (w 0x5441fe4053842e 0x1f342e0861107ee 0x1762ad85610ac6 0x19e3d785030031))) (q (q (w 0x1e9c23682190a31 0x400987ad03e6 0x1a8c27c8789000a 0x1eb42a086a280eb) (w 0x1d43ae80010026 0x1fac011811680eb 0xbcc1b587e1036e 0x2afc128857b0e2a)) (q (w 0x28436081d70006 0x1d143cd819b0032 0x11b4495850306ae 0x19ac2a6859b0cbe) (w 0xea427c87890832 0x1eb400287a70002 0x1d400080f50026 0x1ebc1eb854a8047))))) (q (q (q (q (w 0x1d400083570046 0xc12f80688047 0x211c40880a1066e 0x140c00c855b0ab2) (w 0xcdc12f80d680d3 0x167c050884f0b0e 0x240415a40758b2e 0xaac03a80a30116)) (q (w 0x7840f8832f00d2 0x4c3d685030032 0x1e6c3a280010e4e 0x1e9c3d7875d000a) (w 0x202a011c7270046 0x4393802307ae 0x1a600381328047 0x7f203ac0070441))) (q (q (w 0x1c0fc4077800e 0x21600388b480f3 0x232055c0070445 0x1c257408d800e) (w 0x2fe003857e8173 0xbba060c00705c9 0x1c12040c9800e 0x1e0038050819b)) (q (w 0x140c3d7802d079d 0x1435181f30032 0x439380130f5a 0xa016c19b0046) (w 0x1cdc15586c10a72 0x166c2b1854d0142 0x97419b85ed0bc6 0x14628188d70336)))) (q (q (q (w 0x1e2407d802100e9 0x75c3a2879b00a2 0x5fc107875d11ae 0x1d7446b81d7048a) (w 0x1401680f501fe 0x65400080130f5a 0x658487270046 0x181c17e896712f9)) (q (w 0x204440b84ad0c3a 0x97422281030bd2 0x7fa010c0991196 0x32011cabb1006) (w 0x204410b889703de 0xff430886070b36 0x2844398829e801b 0xbd4016c217009e))) (q (q (w 0x1c5a028c00d05fa 0x1d5c39684fd0036 0x6b2069c75b00eb 0x50c27385750212) (w 0x118c323833101ae 0xe4147854d1022 0x97c30886070c16 0x22bc47b824904ba)) (q (w 0x34c01cc305102e 0x356275800081a7 0x14000835901a5 0x34c27e81b281a7) (w 0x34e000835901aa 0x1e0427e88d90df1 0xcf4069875109d6 0x41ad8359000a))))))))) (q (q (q (q (q (q (q (q (w 0x35e27e800081a7 0x1e3c3c887390035 0x36e013871f004e 0x1e8c39082170311) (w 0x1c7206fc45f08ca 0x273c12d87290322 0x37e182844701be 0x1ec43c6867f0e55)) (q (w 0x91c39240df81be 0x37c3d587a901c7 0x1406d80d509da 0x289206bc0d70002) (w 0xc140b1808912e6 0x94c4b4801a81b7 0x36c45786070f9a 0x1d200dc4fd0a3a))) (q (q (w 0x35c002801b0072 0x1e1200dc0d50002 0xfda01cc4470892 0x28c30380890e76) (w 0x1760f3805d0a8a 0x1ea442181b30e4a 0x1406a801b0e82 0x1d4200dc00101ae)) (q (w 0x2cd457c40759196 0x189433589d313d2 0x15142a684dd0b4a 0x79c0cd8a330032) (w 0x10643f987ea81af 0x1cac38f849108da 0x1e5a01cc0390e3a 0x13f401c824701ae)))) (q (q (q (w 0x18ec276802712d2 0x1eac27e80e28073 0x1c6a01cc63b0072 0x9c002877701ae) (w 0x72a06dc9690002 0x250c0ef83d70c92 0x13f401380db01bf 0x35401c863b0002)) (q (w 0x400280d30036 0x36c06f877c81b7 0x401380050072 0xe606a801b01a6) (w 0x34e38f88d90ea9 0x36e27e88d90e49 0x68c265821f13a9 0x37e31185030336))) (q (q (w 0x1c7206dc0db0eb5 0x34c06b8717025e 0x9c27684fd12d2 0x35e4258a3281a7) (w 0x34c06d40e3866e 0x1406a863b0072 0x1e5200dc01b0002 0x1d8201cc79703a2)) (q (w 0x168a069c7b11546 0xcac2eb40d589d6 0x28c17e855b03f6 0x1c1400b871502c6) (w 0x8c20689690336 0x140c53680190006 0x1427e87210e56 0x35432780010186))))) (q (q (q (q (w 0x1a5200bc00109da 0x37a011c46b05d6 0x178c2f4854d0206 0xcdc25185a50bda) (w 0x1c5c4518105023a 0x1c74206844509de 0x13f438f87210e56 0x13b4013819b12d2)) (q (w 0x1400b84eb0c76 0x75c10140178002 0x28e063848301b2 0x1f0c0a280230d01) (w 0x153430e898b147e 0x17b42f481010b96 0x11144658099023a 0x634051871d1146))) (q (q (w 0x13f438f87170182 0xa84277802701aa 0x1be4014871a8047 0xcf400b802309fa) (w 0x6c0008027000a 0x1e5c1238794802f 0x14fc1dc82c48047 0x22c01e8a2500a6)) (q (w 0x13c3e580a90112 0x224c3d8879f042e 0x8c4b4805d0336 0x14c01e80468047) (w 0x25a43ab8761042e 0x181c42788fe8053 0x1f0c231859f0ab6 0x142014c19b0052)))) (q (q (q (w 0x25a43af87b10f3e 0x9c2758022808f 0x1c2c005874a8047 0x1d5412e8705102e) (w 0x2e10b819b0f0a 0x23d4054814b0d05 0x79402786990602 0x3417e802c809f)) (q (w 0x2c01481ef009e 0x843c3400b842e 0x9c005878f0eae 0x8c4b4850d097e) (w 0x2d042c1400b89da 0x232c35b87150bda 0x19740f181d90e0a 0x1d843c680290336))) (q (q (w 0x25a400587970f46 0x2e2768023004e 0x9c12380470071 0x2e011800b01a6) (w 0x1f9446c80ad0ea1 0x360f3889b0cbe 0x343b0865d01c5 0x2c27784eb0c76)) (q (w 0x6c000800509da 0x2a8c3ca400b802e 0x20b40d5400d8eaa 0x31c00881d705e6) (w 0xa8427780c10336 0x166c2a680f68023 0x10f2010c5ed0116 0x66c4ca88ab0116)))))) (q (q (q (q (q (w 0x1d4c3af870503ce 0x8e0cd88930eae 0x232c38280210d6d 0x2a8c3c5879f12aa) (w 0x302010c19b1126 0x25a40108023026a 0x9c00884eb001a 0x6c00b800b09de)) (q (w 0x1d2006c0050002 0x18ec0ae877501ae 0x3427684ef09d6 0x40058017000a) (w 0x129432f81868003 0x46402d8171091e 0x64c12281d700f2 0x83c18580e70d12))) (q (q (w 0x1d140498653035e 0xa9c3ae83c10f36 0x43b787090f26 0xe241c686a30f4e) (w 0x1ebc41f87ad06f2 0x1602002c0010ede 0x165c2e48a391606 0x7d44898365078e)) (q (w 0x1e4c12a849104ea 0x24c0cd879b0e8a 0x2992005c0010ede 0x59c2cb847505b2) (w 0xe041ca8a39012a 0x360f9819b0a06 0x83c12281d70669 0x11b404985030ca6)))) (q (q (q (w 0x1dbc04985348023 0xdc56a40178002 0x197c2cb85c9025a 0x194c49288bf0436) (w 0xd4c2c083c506ce 0x5c18482bb04c2 0x24c0cd85030d12 0x1e6c000876f001a)) (q (w 0x11b400584210e8a 0x43b7851f13f6 0x101c18a80628017 0x1dbc15180110772) (w 0x43d380130f5a 0x1e24495800b0326 0xdd41af832d09f2 0x4c3d6800d0d46))) (q (q (w 0x1e9c3d780050efe 0x1d143cd80010ede 0x4b400f84668023 0x247433486770b3e) (w 0x2a7c1c7821d0436 0x1e6c3a284f90eba 0x4c3d685030f4e 0x24c0cd87af0efe)) (q (w 0x103a00bc0010ede 0x1cc3288081015e 0x2c0c9828307a6 0x343518375065a) (w 0x1e9c3bf80130f5a 0x1d143cd80010ede 0x106a005c92b0f12 0xa4c32186710cd2))))) (q (q (q (q (w 0xe3c1be86a5123a 0x11b4005875d04ba 0x4400b87891256 0x1e6c3a280930fee) (w 0x140c3d380010ede 0x143bf80130f5a 0x20ba002c7af0e4e 0x1eb2005ca871102)) (q (w 0x36000876f107e 0x460f3819d1471 0x1604008881d0249 0x166c52740118b16) (w 0xb044ee80138cd6 0x1d141b283c10022 0x1ebc28187a70f36 0x1eba008c0010ede))) (q (q (w 0x43b780111562 0x2aaa008c005001a 0x1a8c34487bb01f2 0xa941af87b30efe) (w 0xdd4008832d1546 0x1dbc3d781e70a06 0x1e9c002800d0002 0x9c443883428023)) (q (w 0x19cc2f980010ede 0x125c1e3821306de 0x1400681e70022 0x1ebc3d3879b0e8a) (w 0xd22002c0010ede 0x1ebc3b7844f0126 0x14033800c8023 0x299424c800a802f)))) (q (q (q (w 0x7c40f083c714ee 0x196c43a836e8017 0x87414484970006 0x44127855914ca) (w 0x1e6c3a280930016 0x1ebc28187a70ede 0x1e240f880010f26 0x9b2008c017001a)) (q (w 0x199c3f282d90c8e 0x112423689090cbe 0x1dbc3cd87450022 0x1ebc28187a7000a) (w 0x5c0f881e10002 0x25242c74011801a 0x24ac12c894b1616 0x21e432384f90f12))) (q (q (w 0x197c33286670fca 0x4423982ff0a22 0x140c3d380050f36 0x5c0f881e10f5e) (w 0xb643814011801a 0x1f8c46385e305da 0x784008875d0642 0x43b78745002e)) (q (w 0x3428187a7000a 0x24c5a640118f5e 0x43b7865f0f8a 0x17c454e8002802f) (w 0x24c1278b4d043a 0xc9c1e285030336 0x1e6c00b84190a2a 0x3428187a7000a))))))) (q (q (q (q (q (q (w 0x43b780110f5e 0x197c04989128023 0x95424885030a2a 0x43b782750842) (w 0x29fc17f87ea802f 0xf142818a6d0016 0x95400b81e1078e 0x1dbc3cd874503ea)) (q (w 0x1400884210002 0x2e3d387af001a 0x79c00280131135 0x1dbc00587af001a) (w 0x2d3c3b740058002 0xee4405400b8002 0x24c0cd8b428023 0x1400887268027))) (q (q (w 0x17dc17886c68023 0x16942d588470ac2 0xe2400dc013002f 0x860f880930336) (w 0x6e049819b0035 0x6c1588229040d 0x7c400880210efe 0x1dbc3cd87450016)) (q (w 0x439380050a3a 0x132200dc793001a 0xaa407e81730892 0x7842878003048a) (w 0x83c0aa87c303ae 0x175c3238a871216 0x17d42cd854d0f9a 0x22fc1a285f90be2)))) (q (q (q (w 0x1dbc3cd819b0126 0x3d428e87a70002 0xd941b3877f0d46 0xa741bc83810a0a) (w 0x1400687270036 0x18442cd80128007 0xf7c002401b83e2 0x6c4ef877f1016)) (q (w 0x14743d3879b0022 0x1dbc0018727000a 0xe006800b0002 0xeec1c48601169d) (w 0x17dc1a3400b877e 0x4604980190732 0x227200dc4470091 0x16942d587cd0bee))) (q (q (w 0x7840f8801314fe 0xeec1df800b0036 0x44c049879b0e8a 0x43b78275085e) (w 0x314098400b888e 0x27412281110162 0x3840c185c900f6 0x5bc25c89130b12)) (q (w 0x1aec50d8a49091e 0x3428687f70452 0x1e9c22382750842 0x43b780030126) (w 0x4e39380050efe 0xc00583b906ea 0x1e9c002851d001a 0x9d43cd80108037))))) (q (q (q (q (w 0x3400180010ede 0x4600d80050a3a 0x7cc35183a90025 0xee4005877f0022) (w 0x1e9c00680050a3a 0x14ec12240058006 0x83c351819301e2 0x173c5438a390222)) (q (w 0x17e42fa859b0a9a 0x34393800507ba 0x1dbc049819b04ea 0x1e9c00184470002) (w 0x143c0a38b44800b 0x153c32581e103e2 0x143ae891d086a 0x1d14049842f0226))) (q (q (w 0x1dbc13a800d0f36 0x1e9c00184470002 0x111c1c680488007 0x20fc19487ac800b) (w 0x43b780930006 0x5f403986888007 0x2752005c7a702e6 0x4b417884270b4e)) (q (w 0x140c0cd81b70a16 0x19dc164836f0f9a 0x17dc2cd85630a9a 0xf041ee85f90be2) (w 0x13d43d6879b0e8a 0x36000876f0f26 0xdd418c82a30535 0x64235851f041e)))) (q (q (q (w 0x7cc04a803102ce 0x1eb43d785030d46 0x43b781950336 0x1e843e140118006) (w 0x156c2ac88470e9a 0x9d428f8013814a 0xc000876f032a 0x74c08f80128033)) (q (w 0x441d480190632 0x1dbc3c98275032a 0x1dfc3fb80030002 0x1ebc27a8727001a) (w 0x47c55583a4801b 0x2d943b740118a3e 0xee43e040198002 0x194403c811f1426))) (q (q (w 0x6435183e512ca 0x43b78275032a 0x1eb40068003143e 0x36393879309ea) (w 0x6dc45f8327002d 0x344155812d15aa 0x197c2ac85970c0a 0x66c210823f0692)) (q (w 0x86c10e83c10a06 0x8fc05c401796fa 0x1ebc06680ab12ca 0x1d145b286a3002e) (w 0x20fc3d680030f36 0x1c9c00680010ede 0x11ac18c84da802f 0xc01880950a3e)))))) (q (q (q (q (q (w 0x4b456a40198336 0x211c3e680a1043e 0x29413b855b0ab2 0xea40088013130a) (w 0x1dbc3cd80190d46 0x654281819b0002 0x1eb4210823f0006 0x4001876f107e)) (q (w 0x1fdc001828d0f5e 0x1c9c00680170efe 0x1f0c0ca87a0801b 0x16ac2cf87f7150e) (w 0x1c9c001891d041a 0x1d74000876f027a 0x43b78093001a 0xd4017851e8007))) (q (q (w 0x4605b802e801b 0x144a001cb090005 0x4e281889b16e6 0x5e4ad886b1495) (w 0x1ba00cc4fd0005 0x446e401b888e 0x51c42240218006 0x7840f881130c96)) (q (w 0x24741c7837d0a1e 0x24c42984350cda 0x111c13a83210336 0xfbc40d863a8047) (w 0x59c0d885968053 0x13bc001402d8f86 0x4f4275875e8063 0xc4000800308aa)))) (q (q (q (w 0x1c5a01bc371006b 0xc27e871b0d72 0x1d8a01cc0210062 0xe41b880478f6a) (w 0xe600080350062 0x12601880190e2d 0x25a42f881a50045 0x30c13a83211402)) (q (w 0xd402480210006 0x1d9427680028047 0x1d3c01a80230cae 0x1d82027c0010062) (w 0x111c0f3815b005a 0xc013875504ea 0xd401180390062 0xd40118b3b009e))) (q (q (w 0x251c21a4023809e 0x4840f380270f22 0x43b680310eb6 0x8e0018023006a) (w 0x10c02581c9005d 0x11540e88020805b 0x22e2018c0030002 0x11c201ac0030002)) (q (w 0x260426d837508d6 0x214342818d0632 0x15841ef8a951426 0x79c1508a330b3e) (w 0x11541968021008e 0x43b980350046 0x2ea000c0030062 0x1bb438f4021805a))))) (q (q (q (q (w 0x640008003004e 0x600080370092 0x131c26482f70571 0x661c48b6c8007) (w 0xaa011c0010735 0x40a0402b8002 0xc600084f0805b 0x281a01ac0010379)) (q (w 0xac39340378e7e 0x11e01687ac8073 0x157430689f7006d 0x115201bc5bd0b82) (w 0x40434049827a 0x13e00081f68097 0x822028c001020d 0x41d640538002))) (q (q (w 0x176000807680b7 0x232031c00100f9 0x44ec40678002 0x1ce000807e80df) (w 0x33a03ac0010105 0x406440778002 0x1ee000809080f3 0x1dfa000c001000d)) (q (w 0x69c35140078062 0x1d603a80ba80fb 0x1e9a03fc0310e4d 0x10c0e140818062) (w 0x20e02b81648087 0xa52042c63b0f59 0x180a043c25f0516 0xe7a024c33b0092)))) (q (q (q (w 0x10242028689061e 0x2ac443680e90772 0xd7c25f821700fa 0x1d74301833b0126) (w 0xec04f408b8ede 0x138446185870a7e 0x1f342ae81b50e6e 0x16f408981150f8e)) (q (w 0x8ec1fc85b90b76 0x19a01dc57902fa 0x8b402f818b030a 0x15202fc0e9008a) (w 0x1c54139815f0aaa 0x21c088806d14a2 0x16fc43c85570c8e 0x1a24184823b0b7a))) (q (q (w 0x224047805f0a3e 0x18c1e9800b07ae 0x1c42584055897e 0x17c0c5895f00ce) (w 0x18c1eb8045045a 0xea02fc3d301d2 0x1e4c02f868900aa 0xee25f879b04aa)) (q (w 0x191c04b868f0661 0x95c13982791022 0x542ad855f03d6 0x29c482899f125a) (w 0x844161808912be 0x1a24184803b041e 0xf4c005805f0a3e 0x9543c9806301d2)))))))) (q (q (q (q (q (w 0x162005c79b097e 0x1dc05d809b0106 0xc0402983af045a 0x3b41ec8063008a) (w 0x181415983fc802b 0xba01dc5590bc6 0x15c02080dd0166 0x1d72017c0e50136)) (q (w 0xbc0104041806a 0x2a42010c0630096 0x82c1fb860709be 0x8ec03580a6808b) (w 0x1f6c2dc855907f6 0x1a22029c21711e2 0xc0408580118022 0x514250405580c6))) (q (q (w 0x15243f2812914e6 0x4e42ad8559009e 0x8ec11c8a1112d6 0x1af42d986330c7a) (w 0x1541e189ad006e 0x1e6c1c283830f5a 0x1e9c05e82170f12 0x255c4b0404f8046)) (q (w 0x261c14f88451422 0x8ec09c85030866 0xde10b80370472 0x1eb4180800d0d7d) (w 0x13c02283c3006e 0x1cc43cd89690f4e 0x8c3c4825d042e 0xdc37e8046806f)))) (q (q (q (w 0xde011877f0f12 0x211429f8b630605 0x1161c381db162a 0x85c4d881c71451) (w 0x23c1318a02808f 0x7a40ed8045108a 0x15743068576808b 0x16ec2de85c11022)) (q (w 0x16341688180809f 0x211429e804504c6 0x7a4027823b110a 0x1f9439b804703b6) (w 0x26c41e1803b0f8e 0x1cc401b86a3070e 0x1e6c3c4877f042e 0x1c9c01189690082))) (q (q (w 0x1d201bc02b0ede 0x29ec415403b80e6 0xc401b4045939a 0x2d341698594806f) (w 0x1f741fd818114fa 0x14c09c81530fb6 0x20d4391821705ae 0x25a41e0879b0e4e)) (q (w 0xac01880370126 0x20d420b8722808f 0x11c01b83c10126 0xac0188727042e) (w 0xe5423c4007800e 0x8c0188788806f 0x10c01780ba808f 0x10e018876e805f))))) (q (q (q (q (w 0x1a400480b50195 0x135425584a900ba 0x70452c8149009a 0x3cc0cb8319047e) (w 0x9942ac404d8046 0x1afc054837d071e 0x85c4b4800707de 0x1d7412e879b0a3e)) (q (w 0x18c1ec802e80a7 0xbe003803500a6 0x11c017807d0081 0x1afa017c03900b6) (w 0xc4017405384ba 0x1d741c98052805f 0x11dc56140538d46 0xe541c082da80ab))) (q (q (w 0x85c4378a830246 0x140c00383ef03da 0x15e35187450f36 0xbe040802f0085) (w 0x21bc45d80370245 0xbc35181ed0af2 0x140c10b87450f36 0x27345b34037808e)) (q (w 0x1d3432f86170026 0x2ac413d8275078a 0x10341578037017a 0x1d143cd800707de) (w 0x140c10b802f0126 0x13201bc32d008e 0x75c34482e9016e 0x197c2ac8013146e)))) (q (q (w 0x1eb43a2879b07de 0xea407480bd065a 0x20ba009c0070096 0x1f943a681b90496) (w 0x28f435140438f8e 0xf1402185b90026 0x8fc009cab1078e 0x85c04980370f26)) (w 0xbc19e881b0f5a 0x20ba01bc02b0e4e 0x1f943a681b90852 0x4d8f8e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1148522918877257861),(1,500914421684394363645333125108622170791994),(2,74958013011088825471434781),(3,1835135),(4,14631420108),(5,347129224992737911967820381168389140791361),(6,1117025213370048521),(7,6491064353746599759747277153083398),(8,9150670547927438606352),(9,2810231495170543550830572164505967832777342998),(10,628950013370514388451184582801),(11,314474553079768606944965050390),(12,123315045764145496264917058),(13,572019281995948097),(15,21104030014093996422269803700605632556),(16,72845971954541163428683921),(17,229),(18,876646),(19,2040039),(20,136904298905724),(21,193),(22,253),(23,8523743318),(24,249),(25,127008022601863),(26,213),(27,9150670545176645992552),(28,2031680),(29,10537312390),(32,2031700),(33,1022608598670229543490614181910),(34,4612154448320549101645),(35,100),(36,117661972267093),(37,14295474325),(38,124826276911211768623644694),(39,11843287132413880868893),(40,160531650748420),(41,9150539909451236548616),(42,14020088513049668526157),(43,9150287691929185075265),(45,124),(47,77078171666480789881856145),(48,107900540574275572928626717),(49,14429692051),(55,107605171312670936087953412),(60,9408830365177941754001),(61,881516076996503110377663922242),(63,1572928),(66,16912449632),(69,74961702814827055143592001),(93,9798992004),(95,140202229817476),(134,1148550411634614487),(141,140203236122769),(155,13134550210374361554989),(166,213859440975876),(181,572017632392921147),(186,1441187619047596049),(188,1441220604597739537),(189,21103786612797840941451959652892287038),(196,314473646385435442613838282814),(275,7748194939520982125782423545937964),(281,136349106315358),(287,16175145191),(294,1000352270494192435406595129361),(309,15385147569556574478421),(328,1396172513494818838),(332,1711436584387829820),(335,15053020595190753755202),(337,123709823770769),(341,2293767),(343,4686022491058282995759),(348,2292174755704676234238833057022001),(359,4612194983465907298369),(366,1842030525603495980),(397,27450318914),(407,4686036006804833140821),(416,1148544363515281623),(441,562996686692261900),(465,3023129),(484,262472306053458114634320543810),(486,311992929939422362203222278210),(489,15101288605),(498,140202431127709),(502,17114734799),(521,14227914836),(524,14020097521898996146268),(537,563005485268770893),(552,1085491220154261661),(616,4868323061667661521313334088073349),(651,436900847076171858),(657,563012082607071317),(670,1751958533056086060),(676,3416421),(686,3449113),(700,68723839295510),(709,14942340130748496445506),(712,126035128867289459990233148),(716,37783433377473435775156301),(717,3547447),(742,4612194980716322758673),(743,3481929),(744,1616849446199934984),(774,3514721),(785,3383655),(787,126035128889807458127020068),(794,38388006967746293205229633),(803,3481969),(810,13577366650332836798481),(817,563012082606972957),(852,38388006967746293205090369),(856,114861087508177387602190381),(859,50583239688214),(868,3837359667078345818120),(903,1441220604597764125),(974,881516070503235683983752314957),(998,3416445),(1002,2293847),(1010,3383679),(1012,391859901523542054),(1022,175926223011899),(1032,3416405),(1037,2072790),(1047,1720444885033402430),(1067,314474553079809160784839688240),(1074,3121509),(1094,175930383802416),(1108,140203907670241),(1121,14020088513050473668653),(1125,186923755470933),(1127,1531279404817883218),(1128,1441221707330756625),(1146,6510313489),(1173,136355549839465),(1177,3407894),(1179,38388006967745191277461552),(1186,1035945576267300947),(1204,67),(1207,14020088501504192159789),(1211,13208337187768711766095),(1232,33853833920188962826453008),(1244,1585335794821480477),(1250,20937876497285489741964483696322510914),(1256,108211847831768195333365839),(1264,193520556818449),(1279,563003285842878486),(1283,10330654112321108541506),(1307,18790662161),(1336,193520556802065),(1339,2576128491667288936085707345477676),(1353,14093884498193834369086),(1355,463926292795531286),(1368,572025878461734977),(1387,1477237858758156356),(1390,186923755429973),(1391,14020088513049668362285),(1393,1711436585125814331),(1394,1720444884832075841),(1405,4612172442925433061398),(1459,21104029996757999467943174895263260718),(1469,13134644792563942072388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x8dc2c9824d0301 0x2b7c3ce8b670b16 0x16e432f85e30c2e 0x11c20682af009a) (w 0xc8428182170126 0xbc55883c5078e 0x10c2f18adc80b3 0x1d7402c8793047e)) (q (w 0x24c3a2879b006e 0x206c3d68047042e 0xac393802f067a 0x1662228046806f) (w 0x24c02c80130f25 0xcf440d87ad042e 0x11040158727005e 0x108c3f44013806e))) (q (q (w 0x166c1484059884a 0x2b940b5867914ee 0x197c56f805500b2 0x85c049840d009a) (w 0x2ac419080470a06 0x154503404d805e 0x1e4c021865f0ab2 0x2ac41e383c5009a)) (q (w 0xdc22080130eba 0x85c40d87ad0a06 0x11c01587270126 0x1d143cd802f067a) (w 0x4e01887a70062 0x19c4143854916f5 0xbe3548a930312 0x89c1e485cf15ad)))) (q (q (q (w 0xccc1c8837f0abe 0x1c1f788cb00f6 0xde12e81e90026 0xda007c2ab001d) (w 0x156440885490fca 0x22340bb800f0ab6 0xd4351875d0472 0x14744688689002a)) (q (w 0x25a40098231097e 0xfbc042879b0f12 0x3e0118217000e 0xd43ae825d00f5) (w 0x16f440885490aba 0x1e244b4800f0b76 0x1e2400984490046 0xc54268400f8046))) (q (q (w 0xa8c203803b0176 0xdd41ec803300c6 0x3cc0bd832f0f26 0x1e6c25f88d10d12) (w 0x85c009878908da 0x8c00380350eba 0x1064571801e802b 0x1f943e6882f1186)) (q (w 0x11b428185b90b76 0xd43ae80150026 0x1e243cd821700ae 0xc40118969001e) (w 0x3c40d8770801f 0x7e007876e802b 0x9c3b38443005d 0x54281846d003e))))) (q (q (q (q (w 0x85c00787650026 0x15c4028400f8046 0x3c03f40158a7a 0x7400a400f8056) (w 0x3c31a8012802b 0xcf40458006803b 0x7e01a8013001e 0x3c19e8029000d)) (q (w 0x4c00d8784800f 0x6e011800f004e 0xae424c844910ad 0x85c00981dd16ce) (w 0xf141e3801d004a 0xae2014c00f1562 0xa449b80170342 0x2ac42cc83c7078a))) (q (q (w 0x740128755128a 0x3c19e80930036 0x25a428180270026 0xe401a801f000e) (w 0x8c3c440078062 0x27844e889c4801f 0x1ff2009c00714e2 0x8540ba401783ba)) (q (w 0x9cc2e889768037 0x23d43cd80190466 0xc1c0bc801b05ba 0x6600b879b00ca) (w 0x6e34480e50041 0xf941f5800d0032 0x1ebc02d840d12d2 0x1e9c00784450ede)))) (q (q (q (w 0xfac00d401d800e 0x1704311860d0026 0x1e6c4b4801d0b72 0x1034022876f0f5e) (w 0x1e9c02d800f088a 0xc1c0084013800e 0xd04031800d0d92 0x1d741b0825d070a)) (q (w 0x1ebc21087a70026 0xfbc00784450ede 0x62006c00700b6 0xb3c0204011807e) (w 0x363cd805b001a 0x268409b886512dd 0x1c3c00b8011042a 0x1e6c20689690472))) (q (q (w 0x3c0f68005088a 0x16c00686a3071a 0x26e44e883cc800b 0x188c3e6860d0532) (w 0x7b42dc85bb0b82 0x343518005000e 0x16c2068969008a 0x1600784450f36)) (q (w 0xf4c22883ed0011 0x16c00587a707ae 0xd43ae84210ede 0x143bf87af12d2) (w 0x5342b84005800e 0xe4c01e86b700de 0x14351805300c2 0x111401a875d04ba)))))) (q (q (q (q (w 0x16c20689690f36 0x2a5c0204005801e 0x160028093001e 0x1642004c11b00f1) (w 0x1ac40bb8627002a 0x1c3c00b846d03da 0x22005c7cd0a92 0xe3447a40098752)) (q (w 0x8f410a89a0801b 0x3e0f68239002e 0x2fc296800106a1 0x43401a836107d6) (w 0x1ebc3b780050f26 0x4ec0074001800e 0x13c0068373047a 0x104c00086a303da))) (q (q (w 0x1dfc01687ad006a 0x1e243cd84bf021a 0x1dbc3d780050f26 0x16a000c023000e) (w 0x43d387890a46 0x8c00280350826 0x173402f8688801b 0x343bf802d0f5a)) (q (w 0x1ebc3c480350826 0x43d3876f000a 0x104a006c0070046 0x1a8c02d80350cc6) (w 0x1e2400087a7001a 0xa7a000c023000a 0xe1421988cf0636 0x27fc1c28517077e)))) (q (q (q (w 0xcf402483210126 0x1e2400080350826 0x8c00289690f36 0x144548792801b) (w 0x1c006877f0f5e 0x19541d18a36801f 0x1ebc02580088023 0x4434480050f26)) (q (w 0x1dfc19e881b0f5a 0x24c00787a7001a 0x1c01187890002 0x14c424780028013) (w 0x16fc12c83810c8e 0x2c2c883df0a32 0x2bec10789330f9a 0x15e400486a303da))) (q (q (w 0x24c3d7879b12d2 0x206c3d6846d1256 0x343bf8001067a 0x8c3c4800f0f4e) (w 0x9ac2ad4003800e 0xcf4024892b0faa 0x1e2400280030826 0x8c00787a70002)) (w 0x1880390062 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h20 h27 h28 h36 h44 h58 h59 h64 h79 h92 h100 h122 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1540,(R Z2482 u128 128),Z3752⟩,⟨Z492,Z1811,Z2790,Z3903⟩,⟨Z883,Z2025,(R u92 Z3098 92),Z4041⟩,⟨(R Z1205 u20 20),Z2339,Z3519,Z4139⟩⟩,⟨⟨(R u65 Z68 65),(R u79 Z1582 79),Z2594,Z3783⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R u101 Z1889 101),Z2829,Z3957⟩,⟨(R u92 Z1020 92),(R u57 Z2067 57),(R (R Z3233 u59 59) u64 64),Z4073⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2362,Z3570,Z4159⟩⟩,⟨⟨Z173,(R u92 Z1637 92),Z2647,Z3826⟩,⟨(R (R Z694 u10 10) u16 16),(R u37 Z1913 37),Z2862,Z3999⟩,⟨(R u21 Z1083 21),Z2188,Z3327,Z4095⟩,⟨(R u92 Z1438 92),Z2388,Z3618,(R u92 Z1438 92)⟩⟩,⟨⟨(R u79 Z346 79),(R u36 Z1728 36),(R u37 (R u21 Z2716 21) 37),Z3874⟩,⟨(R u79 Z774 79),(R u101 Z1985 101),(R u57 Z2925 57),(R Z4023 u20 20)⟩,⟨Z1154,(R (R Z2275 u76 76) u100 100),Z3437,Z4123⟩,⟨Z1507,Z2420,Z3684,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1545,(R Z2486 u128 128),Z3760⟩,⟨Z512,(R u36 Z1822 36),Z2795,(R Z3915 u60 60)⟩,⟨(R Z906 u20 20),(R u36 Z2030 36),(R u57 Z3117 57),Z4045⟩,⟨Z1219,Z2343,Z3525,(R Z4145 u60 60)⟩⟩,⟨⟨(R u1 Z104 1),(R u79 Z1589 79),Z2613,Z3789⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R u101 Z1895 101),Z2838,(R Z3981 u20 20)⟩,⟨(R u21 Z1050 21),(R u57 Z2080 57),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4077⟩,⟨(R (R Z1310 u28 28) u58 58),Z2368,Z3577,Z4163⟩⟩,⟨⟨(R Z270 u5 5),(R u37 (R u1 Z1666 1) 37),(R u36 Z2659 36),Z3830⟩,⟨Z719,(R u101 Z1941 101),(R Z2881 u64 64),Z4007⟩,⟨(R u85 Z1112 85),(R (R Z2195 u44 44) u59 59),Z3335,Z4099⟩,⟨Z1447,(R Z2404 u15 15),Z3652,Z1447⟩⟩,⟨⟨Z366,Z1757,(R u101 (R u85 Z2742 85) 101),Z3878⟩,⟨(R u79 Z807 79),(R u101 Z1995 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4027 u20 20)⟩,⟨(R u85 Z1168 85),(R u37 Z2285 37),Z3451,Z4127⟩,⟨Z1514,(R u79 Z2426 79),Z3712,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u27 Z1554 27),Z2541,Z3764⟩,⟨(R u12 Z521 12),(R u36 Z1837 36),Z2811,(R Z3943 u20 20)⟩,⟨Z936,Z2047,(R (R Z3179 u58 58) u64 64),Z4049⟩,⟨Z1223,Z2347,Z3547,Z4150⟩⟩,⟨⟨(R u65 Z130 65),Z1606,(R Z2619 u59 59),Z3813⟩,⟨(R u79 Z647 79),Z1905,Z2849,Z3987⟩,⟨(R u85 Z1066 85),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R Z3263 u123 123) u125 125),Z4084⟩,⟨(R u27 Z1358 27),Z2373,Z3602,Z4167⟩⟩,⟨⟨Z290,(R u101 (R u65 Z1692 65) 101),Z2678,Z3835⟩,⟨(R u79 Z751 79),(R u37 Z1960 37),(R Z2906 u128 128),Z4013⟩,⟨(R u21 Z1131 21),(R (R Z2219 u105 105) u123 123),Z3372,Z4115⟩,⟨Z1470,Z2411,Z3658,Z1470⟩⟩,⟨⟨Z401,(R u36 Z1770 36),Z2766,Z3882⟩,⟨Z817,Z2009,(R u122 (R u121 Z2976 121) 122),(R (R Z4031 u20 20) u60 60)⟩,⟨Z1180,(R u101 Z2304 101),Z3488,Z4131⟩,⟨Z1518,Z2437,Z3718,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1562,(R Z2563 u58 58),Z3776⟩,⟨(R u79 Z551 79),(R (R u36 Z1844 36) u44 44),Z2815,Z3950⟩,⟨Z969,Z2057,(R (R Z3184 u58 58) u64 64),Z4069⟩,⟨Z1228,Z2353,Z3564,Z4154⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2641 u113 113) u123 123),Z3821⟩,⟨(R u79 Z660 79),(R u37 Z1909 37),Z2855,Z3995⟩,⟨(R u21 Z1078 21),Z2154,Z3321,Z4089⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2382,Z3614,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨Z333,(R u36 Z1724 36),Z2686,Z3861⟩,⟨(R u79 Z764 79),(R u37 Z1971 37),(R Z2910 u128 128),(R Z4017 u20 20)⟩,⟨(R u21 Z1142 21),Z2252,Z3432,Z4119⟩,⟨Z1501,(R u79 Z2415 79),Z3665,Z1501⟩⟩,⟨⟨(R u1 Z417 1),(R u36 Z1775 36),Z2771,Z3886⟩,⟨(R u21 (R u1 Z842 1) 21),Z2019,(R u122 (R u121 Z2980 121) 122),Z4036⟩,⟨Z1196,Z2332,Z3500,Z4135⟩,⟨Z1529,(R (R Z2459 u16 16) u64 64),Z3724,Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1541,Z2483,Z3756⟩,⟨Z502,(R Z1813 u100 100),Z2792,Z3907⟩,⟨Z901,Z2026,(R u57 Z3106 57),Z4042⟩,⟨Z1213,Z2340,Z3521,Z4140⟩⟩,⟨⟨Z88,Z1583,Z2600,Z3784⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R u101 Z1890 101),Z2830,(R Z3958 u60 60)⟩,⟨Z1038,(R u57 Z2070 57),(R (R Z3234 u59 59) u64 64),Z4074⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2365,Z3572,Z4160⟩⟩,⟨⟨Z179,(R u92 Z1643 92),Z2648,Z3827⟩,⟨(R (R Z697 u10 10) u16 16),(R u101 Z1933 101),Z2863,Z4000⟩,⟨(R u21 Z1085 21),(R (R Z2191 u44 44) u59 59),Z3328,Z4096⟩,⟨(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2390,Z3619,(R u92 (R (R Z1441 u76 76) u91 91) 92)⟩⟩,⟨⟨(R Z349 u69 69),Z1729,(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨(R u79 Z775 79),(R u101 Z1986 101),(R u57 Z2926 57),(R Z4024 u20 20)⟩,⟨(R u85 Z1156 85),Z2276,Z3439,Z4124⟩,⟨Z1511,(R u79 Z2421 79),Z3707,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1546,(R Z2487 u128 128),Z3761⟩,⟨(R u27 (R u12 Z515 12) 27),(R u36 Z1825 36),Z2802,Z3916⟩,⟨Z920,Z2031,(R u57 Z3118 57),Z4046⟩,⟨Z1220,Z2344,Z3540,Z4146⟩⟩,⟨⟨(R u65 Z118 65),(R u79 Z1595 79),(R Z2615 u59 59),Z3791⟩,⟨Z618,(R u101 Z1896 101),Z2839,(R Z3982 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2083 57),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4078⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),Z2369,Z3578,Z4164⟩⟩,⟨⟨Z284,(R u37 (R u1 Z1672 1) 37),Z2674,Z3831⟩,⟨Z720,Z1957,Z2882,Z4010⟩,⟨Z1128,(R Z2196 u59 59),Z3337,Z4100⟩,⟨(R u21 Z1449 21),(R Z2406 u15 15),Z3653,(R u21 Z1449 21)⟩⟩,⟨⟨Z372,(R Z1760 u100 100),Z2753,Z3879⟩,⟨(R u79 Z811 79),(R u101 Z1996 101),(R u122 (R u121 Z2973 121) 122),(R Z4028 u20 20)⟩,⟨(R u85 Z1169 85),(R u37 Z2287 37),Z3454,Z4128⟩,⟨Z1515,(R u79 Z2427 79),Z3713,Z1515⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1557,Z2548,Z3769⟩,⟨(R u27 (R u12 Z522 12) 27),(R (R u36 Z1839 36) u44 44),Z2812,Z3944⟩,⟨(R u27 Z954 27),Z2051,(R (R Z3180 u58 58) u64 64),Z4065⟩,⟨Z1225,Z2348,Z3550,(R Z4151 u60 60)⟩⟩,⟨⟨Z139,Z1608,(R Z2620 u59 59),Z3816⟩,⟨(R u79 Z648 79),(R u37 Z1906 37),Z2850,Z3988⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3317,Z4085⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2375,Z3603,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z291,(R u101 (R u65 Z1698 65) 101),Z2680,Z3840⟩,⟨(R u79 Z756 79),(R u37 Z1961 37),(R Z2907 u128 128),Z4014⟩,⟨(R u21 Z1133 21),(R (R Z2220 u105 105) u123 123),Z3375,Z4116⟩,⟨(R u85 Z1487 85),(R u79 Z2412 79),Z3660,(R u85 Z1487 85)⟩⟩,⟨⟨Z403,(R u36 Z1771 36),Z2767,Z3883⟩,⟨Z818,Z2011,(R u122 (R u121 Z2977 121) 122),(R Z4032 u20 20)⟩,⟨Z1182,(R (R Z2325 u105 105) u125 125),Z3491,Z4132⟩,⟨Z1519,(R (R Z2456 u44 44) u64 64),Z3719,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u27 Z1566 27),(R Z2565 u58 58),Z3778⟩,⟨(R u79 Z556 79),(R u37 Z1875 37),Z2823,Z3952⟩,⟨Z972,(R Z2058 u100 100),(R (R Z3208 u125 125) u128 128),Z4070⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2356,Z3566,(R Z4156 u60 60)⟩⟩,⟨⟨(R u12 Z152 12),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z2642 u113 113) u123 123),Z3823⟩,⟨(R Z669 u69 69),(R u37 Z1910 37),Z2856,Z3996⟩,⟨(R u21 Z1079 21),(R Z2165 u105 105),Z3322,Z4090⟩,⟨(R u92 Z1431 92),Z2383,Z3615,(R u92 Z1431 92)⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1725 36),Z2691,Z3866⟩,⟨(R u79 Z771 79),(R u37 Z1972 37),(R Z2911 u128 128),(R Z4019 u20 20)⟩,⟨(R u21 Z1143 21),Z2255,Z3433,Z4120⟩,⟨Z1503,Z2416,Z3668,Z1503⟩⟩,⟨⟨(R u65 Z443 65),Z1782,Z2776,Z3896⟩,⟨(R u21 (R u1 Z847 1) 21),Z2020,(R u122 (R u121 Z2981 121) 122),Z4037⟩,⟨Z1197,Z2333,Z3501,Z4136⟩,⟨Z1530,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3742,Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1542,(R Z2484 u128 128),Z3758⟩,⟨Z503,(R Z1814 u100 100),Z2793,Z3908⟩,⟨Z903,(R u36 Z2028 36),(R u57 Z3111 57),Z4043⟩,⟨Z1214,Z2341,Z3522,Z4141⟩⟩,⟨⟨(R u1 Z90 1),(R u79 Z1587 79),Z2601,Z3786⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u101 Z1891 101),Z2832,Z3959⟩,⟨(R u21 Z1044 21),(R u57 Z2074 57),(R (R Z3236 u59 59) u64 64),Z4075⟩,⟨Z1288,Z2366,Z3574,Z4161⟩⟩,⟨⟨Z258,(R Z1656 u128 128),(R u36 Z2650 36),Z3828⟩,⟨Z705,(R u101 Z1934 101),Z2869,Z4002⟩,⟨(R u85 Z1106 85),(R (R Z2193 u44 44) u59 59),Z3331,(R Z4097 u60 60)⟩,⟨(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2394,Z3620,(R u92 (R (R Z1443 u76 76) u91 91) 92)⟩⟩,⟨⟨Z353,Z1732,(R u37 (R u21 Z2720 21) 37),Z3876⟩,⟨(R u79 Z805 79),(R u101 Z1987 101),(R u57 Z2927 57),(R Z4025 u20 20)⟩,⟨(R u85 Z1157 85),(R u37 Z2278 37),Z3445,Z4125⟩,⟨Z1512,(R u79 Z2424 79),Z3708,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1551,(R u57 Z2490 57),Z3762⟩,⟨(R u12 Z516 12),(R u36 Z1831 36),Z2804,Z3917⟩,⟨Z922,Z2045,Z3158,(R Z4047 u60 60)⟩,⟨Z1221,Z2345,Z3545,Z4147⟩⟩,⟨⟨(R u65 Z127 65),(R u79 Z1599 79),(R Z2616 u59 59),Z3792⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1898 101),Z2840,Z3983⟩,⟨(R u85 Z1060 85),Z2117,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4081⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z2370,Z3579,(R Z4165 u60 60)⟩⟩,⟨⟨Z287,(R u37 (R u1 Z1677 1) 37),Z2675,Z3832⟩,⟨Z721,Z1958,(R Z2884 u64 64),(R Z4011 u60 60)⟩,⟨Z1129,(R (R Z2217 u105 105) u123 123),Z3339,Z4102⟩,⟨(R u21 Z1461 21),(R Z2408 u15 15),Z3654,(R u21 Z1461 21)⟩⟩,⟨⟨(R Z378 u16 16),(R Z1761 u100 100),Z2764,Z3880⟩,⟨(R u79 Z812 79),(R u101 Z1997 101),(R u122 (R u121 Z2974 121) 122),(R Z4029 u20 20)⟩,⟨(R u85 Z1170 85),(R u37 Z2291 37),Z3456,Z4129⟩,⟨Z1516,(R u79 Z2428 79),Z3715,Z1516⟩⟩⟩,⟨⟨⟨Z35,(R u27 Z1558 27),Z2554,Z3774⟩,⟨(R u27 Z528 27),(R (R u36 Z1842 36) u44 44),Z2813,Z3946⟩,⟨(R u27 Z956 27),Z2052,(R (R Z3181 u58 58) u64 64),Z4066⟩,⟨Z1226,Z2349,Z3551,Z4152⟩⟩,⟨⟨Z141,(R (R Z1627 u16 16) u28 28),Z2630,Z3817⟩,⟨Z654,(R u37 Z1907 37),Z2851,Z3989⟩,⟨Z1076,(R (R Z2142 u10 10) u58 58),Z3318,Z4086⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z2376,Z3610,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1712,Z2682,Z3841⟩,⟨(R u79 Z761 79),(R u37 Z1969 37),Z2908,Z4015⟩,⟨(R u21 Z1140 21),(R (R Z2222 u105 105) u123 123),Z3385,Z4117⟩,⟨(R (R Z1496 u89 89) u125 125),Z2413,Z3661,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z404,(R u36 Z1773 36),Z2768,Z3884⟩,⟨Z819,(R u36 Z2016 36),(R u122 (R u121 Z2978 121) 122),(R Z4033 u20 20)⟩,⟨Z1190,Z2329,Z3495,Z4133⟩,⟨Z1524,(R (R Z2457 u16 16) u44 44),Z3721,Z1524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u27 Z1571 27),(R Z2567 u58 58),Z3780⟩,⟨(R (R Z562 u76 76) u91 91),(R u37 Z1879 37),Z2824,Z3953⟩,⟨(R Z983 u91 91),(R Z2059 u100 100),Z3211,Z4071⟩,⟨(R u57 Z1242 57),Z2358,Z3568,(R Z4157 u60 60)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2643 u113 113),Z3824⟩,⟨Z671,(R u37 Z1911 37),Z2858,Z3997⟩,⟨(R u21 Z1080 21),Z2170,Z3323,Z4091⟩,⟨(R u92 Z1433 92),Z2385,Z3616,(R u92 Z1433 92)⟩⟩,⟨⟨(R u79 Z335 79),(R u36 Z1726 36),(R Z2694 u100 100),Z3868⟩,⟨(R u79 Z772 79),(R u37 Z1974 37),(R u57 Z2923 57),(R Z4020 u20 20)⟩,⟨(R u21 Z1144 21),Z2261,Z3434,(R Z4121 u60 60)⟩,⟨Z1504,(R u79 Z2417 79),Z3670,Z1504⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1791,Z2777,(R Z3900 u20 20)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z2022 36),(R u122 (R u121 Z2982 121) 122),Z4039⟩,⟨Z1202,Z2335,Z3505,Z4137⟩,⟨Z1532,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3746,Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1543,(R Z2485 u128 128),Z3759⟩,⟨Z504,(R u36 Z1819 36),Z2794,Z3909⟩,⟨(R Z904 u20 20),(R u36 Z2029 36),(R u57 Z3112 57),Z4044⟩,⟨Z1216,Z2342,Z3524,Z4142⟩⟩,⟨⟨(R u1 Z91 1),Z1588,Z2607,Z3787⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u101 Z1894 101),Z2837,Z3960⟩,⟨(R u21 Z1046 21),(R u57 Z2076 57),(R Z3237 u59 59),(R Z4076 u60 60)⟩,⟨(R (R Z1309 u10 10) u28 28),Z2367,Z3575,(R Z4162 u60 60)⟩⟩,⟨⟨Z262,Z1659,(R u36 Z2653 36),Z3829⟩,⟨Z718,(R u101 Z1938 101),(R Z2880 u64 64),Z4004⟩,⟨(R u85 Z1111 85),(R (R Z2194 u44 44) u59 59),Z3333,(R Z4098 u60 60)⟩,⟨(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2399,Z3645,(R u92 (R (R Z1444 u76 76) u91 91) 92)⟩⟩,⟨⟨Z359,Z1756,(R u101 (R u85 Z2736 85) 101),Z3877⟩,⟨(R u79 Z806 79),(R u101 Z1988 101),(R u57 Z2928 57),(R Z4026 u20 20)⟩,⟨(R u85 Z1166 85),(R u37 Z2281 37),Z3446,Z4126⟩,⟨Z1513,Z2425,Z3710,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1553,Z2511,Z3763⟩,⟨(R u27 (R u12 Z520 12) 27),(R u36 Z1834 36),Z2806,Z3942⟩,⟨Z925,Z2046,Z3178,Z4048⟩,⟨Z1222,Z2346,Z3546,Z4148⟩⟩,⟨⟨(R u65 Z129 65),(R Z1601 u91 91),(R Z2618 u59 59),Z3810⟩,⟨(R u79 Z645 79),(R u101 (R Z1904 u69 69) 101),Z2841,Z3984⟩,⟨(R u85 Z1065 85),(R (R Z2138 u44 44) u58 58),(R (R Z3261 u125 125) u128 128),Z4082⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),Z2371,Z3589,(R Z4166 u60 60)⟩⟩,⟨⟨Z288,(R u37 (R u1 Z1678 1) 37),Z2677,Z3833⟩,⟨Z723,(R u37 Z1959 37),(R Z2885 u64 64),(R Z4012 u60 60)⟩,⟨(R u21 Z1130 21),(R Z2218 u105 105),Z3341,Z4114⟩,⟨(R u21 Z1467 21),Z2409,Z3656,(R u21 Z1467 21)⟩⟩,⟨⟨Z400,Z1765,Z2765,Z3881⟩,⟨(R u79 Z813 79),(R u101 Z2000 101),(R u122 (R u121 Z2975 121) 122),(R Z4030 u20 20)⟩,⟨(R u85 Z1171 85),(R u37 Z2296 37),Z3458,(R Z4130 u60 60)⟩,⟨Z1517,Z2435,Z3716,Z1517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u27 Z1560 27),(R Z2562 u58 58),Z3775⟩,⟨(R u27 Z532 27),(R (R u36 Z1843 36) u44 44),Z2814,Z3948⟩,⟨(R Z959 u20 20),Z2053,(R Z3183 u58 58),Z4068⟩,⟨Z1227,Z2351,Z3563,Z4153⟩⟩,⟨⟨(R u36 Z148 36),(R (R Z1628 u28 28) u64 64),Z2639,Z3820⟩,⟨(R u79 Z657 79),(R u37 Z1908 37),Z2854,Z3991⟩,⟨(R u21 Z1077 21),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3319,Z4088⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2380,Z3613,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1723 36),Z2684,Z3854⟩,⟨(R u79 Z762 79),(R u37 Z1970 37),(R Z2909 u128 128),Z4016⟩,⟨(R u21 Z1141 21),Z2250,Z3395,Z4118⟩,⟨Z1500,Z2414,Z3663,Z1500⟩⟩,⟨⟨Z405,(R u36 Z1774 36),Z2770,Z3885⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2017 36),(R u122 (R u121 Z2979 121) 122),Z4035⟩,⟨Z1191,Z2330,Z3496,Z4134⟩,⟨Z1525,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3722,Z1525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1577 u15 15),(R Z2590 u113 113),Z3782⟩,⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R u37 (R Z1888 u5 5) 37),Z2826,Z3955⟩,⟨(R Z988 u91 91),(R Z2060 u100 100),(R (R Z3232 u59 59) u64 64),Z4072⟩,⟨(R u57 Z1245 57),Z2359,Z3569,Z4158⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u92 Z1633 92),(R (R Z2644 u113 113) u123 123),Z3825⟩,⟨(R (R Z693 u10 10) u16 16),(R u37 Z1912 37),Z2859,Z3998⟩,⟨(R u21 Z1081 21),Z2181,Z3325,Z4093⟩,⟨(R u92 Z1435 92),Z2387,Z3617,(R u92 Z1435 92)⟩⟩,⟨⟨(R u79 Z343 79),(R u36 Z1727 36),(R u37 (R u21 Z2710 21) 37),Z3873⟩,⟨(R u79 Z773 79),Z1983,(R u57 Z2924 57),(R Z4021 u20 20)⟩,⟨(R u21 Z1145 21),(R (R Z2273 u76 76) u100 100),Z3436,Z4122⟩,⟨Z1506,(R u79 Z2418 79),Z3680,Z1506⟩⟩,⟨⟨Z491,Z1808,Z2778,Z3901⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2023 36),(R u122 (R u92 Z3093 92) 122),Z4040⟩,⟨(R Z1203 u20 20),Z2336,Z3517,(R Z4138 u60 60)⟩,⟨Z1536,Z2472,Z3749,Z1536⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
