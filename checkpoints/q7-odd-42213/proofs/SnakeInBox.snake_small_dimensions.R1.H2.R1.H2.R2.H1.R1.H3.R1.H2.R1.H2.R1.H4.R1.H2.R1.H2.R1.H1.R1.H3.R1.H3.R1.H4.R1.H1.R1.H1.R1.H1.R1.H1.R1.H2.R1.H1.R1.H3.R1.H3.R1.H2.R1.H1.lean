import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (lf 22542605918217) (lf 5839118407) (lf 69826438094895)) (node (node (lf 92919001325701) (lf 10469900316) (lf 92919001325701) (lf 92919001325701)) (lf 11879702671) (lf 16040714439) (lf 68727732019261)) (node (node (lf 99516339626117) (lf 15772155968) (lf 99516339626117) (lf 99516339626117)) (lf 20804157478) (lf 1810525) (lf 3457297)) (node (node (lf 15100813457) (lf 139654889193596) (lf 15100813457) (lf 15100813457)) (lf 9298023808194401632412) (lf 1062977070778040516) (lf 3293511))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (lf 128105521160329) (lf 4765294601) (lf 13577312605488510795824)) (node (node (lf 9731956871) (lf 15301640227) (lf 9731956871) (lf 9731956871)) (lf 62126769446957) (lf 123709085573265) (lf 1153060608667254972)) (node (node (lf 10268893321) (lf 2031683) (lf 10268893321) (lf 10268893321)) (lf 1116998273120665752) (lf 16980386013) (lf 3309861)) (node (lf 1368227) (lf 17114325167) (lf 9076870068535266394278) (lf 3359063))) (node (node (node (lf 4764803079) (lf 138548129792016) (lf 4764803079) (lf 4764803079)) (lf 1532067) (lf 1794243) (lf 2056371)) (node (node (lf 7674638247921714299016) (lf 105564391079976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 797232803100295312) (lf 1728661) (lf 141304359002361)) (node (node (lf 10478164998020038557708) (lf 15033262176) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 68723570860085) (lf 17114587355) (lf 3326251)) (node (lf 95119098552453) (lf 106115557171377) (lf 876643) (lf 3490145))) (node (node (node (lf 1140924423) (lf 10201464856) (lf 1140924423) (lf 1140924423)) (lf 12684992677) (lf 15906611405) (lf 16712016057)) (node (node (lf 29138736029701) (lf 123157382692916) (lf 29138736029701) (lf 29138736029701)) (lf 1387137825643986964) (lf 1761433) (lf 3195139)) (node (node (lf 12819062927) (lf 16644882534) (lf 12819062927) (lf 12819062927)) (lf 139101174472891) (lf 17248821409) (lf 3522871)) (node (lf 2751782919) (lf 680003) (lf 110016824881924623630434348) (lf 3539303)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 1333088032240467976) (lf 6912794631) (lf 140203773452495)) (node (node (lf 86321394720901) (lf 11274616867) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 8781650092566125265038) (lf 1711436586065559612)) (node (node (lf 10268893331) (lf 139650862661696) (lf 10268893331) (lf 10268893331)) (lf 106115288703129) (lf 68725987057741) (lf 3277077)) (node (lf 106113677893777) (lf 4362592303) (lf 1062977070777794724) (lf 3457353))) (node (node (node (lf 9463472261) (lf 85771570872336) (lf 9463472261) (lf 9463472261)) (lf 8560118005452542083208) (lf 180324605132808) (lf 1007699)) (node (node (lf 13892722831) (lf 1925155) (lf 13892722831) (lf 13892722831)) (lf 62126769446929) (lf 123159329751184) (lf 1720444884832075838)) (node (node (lf 50029725442067) (lf 17047249022) (lf 50029725442067) (lf 50029725442067)) (lf 12819341499) (lf 16980353229) (lf 3309863)) (node (lf 29140078370853) (lf 1441187619047702576) (lf 9076870067985174806694) (lf 3490135))) (node (node (node (lf 10134560903) (lf 10939990040) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 5436448837) (lf 1126035161941164210)) (node (node (lf 1204243) (lf 125355600674856) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 120960373522580) (lf 141304358969537)) (node (node (lf 8117288054694580748428) (lf 138553498501216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311925) (lf 17114587343) (lf 3326257)) (node (lf 125905424130181) (lf 141300197728417) (lf 1925347) (lf 3309923))) (node (node (node (lf 1677795333) (lf 10469269532) (lf 1677795333) (lf 1677795333)) (lf 15906349229) (lf 1695823) (lf 8389615707)) (node (node (lf 86321931657363) (lf 15772057652) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447589) (lf 1843353) (lf 3293443)) (node (node (lf 999887088542466190) (lf 1925232) (lf 999887088542466190) (lf 999887088542466190)) (lf 106115557138605) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 6912598055) (lf 1728707) (lf 130307497500845) (lf 3244399)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (lf 101716168335525) (lf 127008023109831) (lf 1144045712696983758)) (node (node (lf 112710479126669) (lf 12885426211) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 62128917192783) (lf 139105067180221)) (node (node (lf 14429642887) (lf 15033983072) (lf 14429642887) (lf 14429642887)) (lf 136901614280857) (lf 12839366271999406604316) (lf 3473689)) (node (lf 123708011454617) (lf 8523341871) (lf 1612349146651181094) (lf 3195211))) (node (node (node (lf 10000375941) (lf 105562780467216) (lf 10000375941) (lf 10000375941)) (lf 876591) (lf 12175328519692063703106) (lf 679987)) (node (node (lf 13892968591) (lf 1335408) (lf 13892968591) (lf 13892968591)) (lf 106114751783081) (lf 5839151123) (lf 141304358985951)) (node (node (lf 14698127515) (lf 14362173526) (lf 14698127515) (lf 14698127515)) (lf 12819325083) (lf 9298167940976811278492) (lf 3457321)) (node (lf 55528088969221) (lf 175926223011888) (lf 136904835899561) (lf 3244381))) (node (node (node (lf 11208351879) (lf 10201096216) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 7315628109) (lf 17114783975)) (node (node (lf 14161240211) (lf 11275206696) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 188022327492678) (lf 141304224555201)) (node (node (lf 8117414157133615890572) (lf 15772450916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 33538661785629) (lf 23623114844) (lf 3473717)) (node (lf 125906229436549) (lf 9445602264933595545776) (lf 62129722662989) (lf 3457381))) (node (node (node (lf 2751602697) (lf 105563585773596) (lf 2751602697) (lf 2751602697)) (lf 3288719399) (lf 5302181903) (lf 17114833147)) (node (node (lf 10537312403) (lf 139650057355316) (lf 10537312403) (lf 10537312403)) (lf 846777897163571364) (lf 6241869907) (lf 3416479)) (node (node (lf 999903581216882830) (lf 16913358972) (lf 999903581216882830) (lf 999903581216882830)) (lf 139101174472877) (lf 59930162274341) (lf 3473729)) (node (lf 127005338443943) (lf 5167947781) (lf 1957999) (lf 3375473)))) (node (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 1035945575865442498) (lf 62129856716849)) (node (node (lf 112711552966797) (lf 14362001443) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446959) (lf 7584096337) (lf 1153060609606910172)) (node (node (lf 18790686740) (lf 1925187) (lf 18790686740) (lf 18790686740)) (lf 136901614182553) (lf 16980353243) (lf 3391773)) (node (lf 319523) (lf 12953575599) (lf 128108608413863) (lf 3342667))) (node (node (node (lf 13221798021) (lf 126453501706256) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 1925325) (lf 2023635)) (node (node (lf 10035389090457605734408) (lf 16912769148) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 97318390276241) (lf 14698602707) (lf 9445881521099733975230)) (node (node (lf 33537050976269) (lf 138552827412566) (lf 33537050976269) (lf 33537050976269)) (lf 35738222026805) (lf 15101321423) (lf 3195179)) (node (lf 88255274378863047984037892) (lf 141300197744829) (lf 136355080077480) (lf 3375457))) (node (node (node (lf 13356032135) (lf 125354526933016) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 15906513101) (lf 16712130793)) (node (node (lf 29138736029715) (lf 105565196386356) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834789) (lf 122609976533143) (lf 1157564758855778496)) (node (node (lf 14966595739) (lf 139653278580836) (lf 14966595739) (lf 14966595739)) (lf 95507501207548606221221916) (lf 15101321437) (lf 3408183)) (node (lf 8412526037914533249156) (lf 9445602263833815416992) (lf 62129722466349) (lf 3408231))) (node (node (node (lf 92918464454791) (lf 125354795368476) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 14966989007) (lf 17114816699)) (node (node (lf 10537345173) (lf 123158187999296) (lf 10537345173) (lf 10537345173)) (lf 846777897163456660) (lf 14832853203) (lf 3547567)) (node (node (lf 15100813469) (lf 16912449648) (lf 15100813469) (lf 15100813469)) (lf 139100905971869) (lf 1603340847750348836) (lf 3178821)) (node (lf 1035923583082487970) (lf 13758931077) (lf 69826572574799) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (lf 26940786663433) (lf 6912860231) (lf 110620845065368920025317422)) (node (node (lf 92919001391241) (lf 16644276252) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 13893165199) (lf 68726792364093)) (node (node (lf 10537312389) (lf 12885819456) (lf 10537312389) (lf 10537312389)) (lf 20804255782) (lf 68725987057755) (lf 3490065)) (node (lf 15101075617) (lf 1564735) (lf 1062977070778040484) (lf 3375433))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 5436399625) (lf 1657386792661942320)) (node (node (lf 96216999387271) (lf 15302156388) (lf 96216999387271) (lf 96216999387271)) (lf 35737416572945) (lf 123709085556881) (lf 2089087)) (node (node (lf 12416393367) (lf 2031811) (lf 12416393367) (lf 12416393367)) (lf 1531963) (lf 15101304989) (lf 3326245)) (node (lf 1466531) (lf 1144019871287689390) (lf 8781695141208057757862) (lf 3408215))) (node (node (node (lf 2617368583) (lf 139647641436176) (lf 2617368583) (lf 2617368583)) (lf 1925307) (lf 1925339) (lf 1859795)) (node (node (lf 7674638256168252850316) (lf 13087604776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 1810629) (lf 141304359002337)) (node (node (lf 88521223397525) (lf 15772418144) (lf 88521223397525) (lf 88521223397525)) (lf 68723570860061) (lf 140202699579599) (lf 3391789)) (node (lf 125905692598437) (lf 106115557171361) (lf 1007723) (lf 3514795))) (node (node (node (lf 22541666164743) (lf 16644243480) (lf 22541666164743) (lf 22541666164743)) (lf 11611185293) (lf 14832738445) (lf 1153058410315186360)) (node (node (lf 29139004465157) (lf 125356405981236) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136010772) (lf 16711950551) (lf 3227907)) (node (node (lf 14966841499) (lf 138553901154406) (lf 14966841499) (lf 14966841499)) (lf 103916399665309) (lf 9445746397716005126304) (lf 3178813)) (node (lf 6912548903) (lf 811075) (lf 110016824868412175078228012) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (lf 1333091880732508168) (lf 56630687948871) (lf 140203773452463)) (node (node (lf 95117487743109) (lf 11275624488) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 1712209) (lf 14020088513050138345532)) (node (node (lf 10268893319) (lf 14362001475) (lf 10268893319) (lf 10268893319)) (lf 136902151184565) (lf 53332555702301) (lf 3375385)) (node (lf 123705863938193) (lf 8523358271) (lf 1892455) (lf 3490121))) (node (node (node (lf 10000343173) (lf 10939924496) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123400) (lf 180325276237832) (lf 1007667)) (node (node (lf 113811198713999) (lf 1335403) (lf 113811198713999) (lf 113811198713999)) (lf 91880723694654925561987088) (lf 123159329734800) (lf 210015244730430)) (node (node (lf 1270064576834265106) (lf 123159664394326) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 12685107379) (lf 14832738461) (lf 3375401)) (node (lf 55528357437477) (lf 175926223028284) (lf 136904835916005) (lf 3539287))) (node (node (node (lf 11208302727) (lf 92369177608216) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 6241787981) (lf 17114800375)) (node (node (lf 12013707411) (lf 126455112319016) (lf 12013707411) (lf 12013707411)) (lf 483379) (lf 1761367) (lf 141304358772929)) (node (node (lf 8117414157133615939732) (lf 139653010145376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221912093) (lf 9371954918371161194702) (lf 3375413)) (node (lf 99517413499013) (lf 141300197695665) (lf 2056427) (lf 3375461))) (node (node (node (lf 2751537157) (lf 10940022812) (lf 2751537157) (lf 2751537157)) (lf 15906218125) (lf 5436465223) (lf 8389615675)) (node (node (lf 99516071190675) (lf 12080513076) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447573) (lf 2039961) (lf 3318163)) (node (node (lf 999903581619568790) (lf 2031723) (lf 999903581619568790) (lf 999903581619568790)) (lf 106115557138589) (lf 15504023779) (lf 3375425)) (node (lf 6912532487) (lf 1859779) (lf 139104127393965) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (lf 92919941079177) (lf 118211393151111) (lf 1076488969238724782)) (node (node (lf 112711552868493) (lf 12886237248) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 6510223437) (lf 141304224653533)) (node (node (lf 963853893275631750) (lf 15302418532) (lf 963853893275631750) (lf 963853893275631750)) (lf 106115288604825) (lf 12839492372788972978204) (lf 3490073)) (node (lf 123708011454609) (lf 11732696719620923932718) (lf 1612345298024710182) (lf 3244363))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 1695949) (lf 1666398938913718322)) (node (node (lf 927837190414786694) (lf 2031651) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318524493969) (lf 1761491) (lf 141304358953199)) (node (node (lf 12550627475) (lf 15772336214) (lf 12550627475) (lf 12550627475)) (lf 12550824091) (lf 140202833862875) (lf 3506473)) (node (lf 55528894341157) (lf 106115691421881) (lf 136355080093924) (lf 3277149))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 100344827939109294114897932) (lf 17114783959)) (node (node (lf 7748434236364146507923) (lf 16644374568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 22951944262) (lf 141303956119745)) (node (node (lf 10805797015) (lf 15301738596) (lf 10805797015) (lf 10805797015)) (lf 68723570810925) (lf 193520556802128) (lf 3506485)) (node (lf 6641602578041397330052) (lf 9445602264933595545760) (lf 62129722662957) (lf 3506533))) (node (node (node (lf 2751668233) (lf 13087506460) (lf 2751668233) (lf 2751668233)) (lf 4228259887) (lf 7449731087) (lf 16980599003)) (node (node (lf 12147925139) (lf 12885450816) (lf 12147925139) (lf 12147925139)) (lf 846777897163571348) (lf 8255152219) (lf 3449251)) (node (node (lf 10805813401) (lf 17046683755) (lf 10805813401) (lf 10805813401)) (lf 139101174472861) (lf 1603340847750594628) (lf 3506497)) (node (lf 127004935774343) (lf 6778560517) (lf 69826572574823) (lf 3408241)))) (node (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (lf 128105521160357) (lf 963883583311200390) (lf 1657386792662171728)) (node (node (lf 774704907479523460) (lf 14362632278) (lf 774704907479523460) (lf 774704907479523460)) (lf 35737416605737) (lf 6510223377) (lf 1153060609606910140)) (node (node (lf 153933305774088) (lf 1597547) (lf 153933305774088) (lf 153933305774088)) (lf 864792845361676440) (lf 14832853149) (lf 3522845)) (node (lf 417827) (lf 140200686117039) (lf 127008828350631) (lf 3457357))) (node (node (node (lf 7231862348606289805445) (lf 15771762704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433763) (lf 1695939) (lf 2023603)) (node (node (lf 97316511015053) (lf 17046683683) (lf 97316511015053) (lf 97316511015053)) (lf 106114751766673) (lf 14430134419) (lf 9445881521099197104318)) (node (node (lf 51129237020685) (lf 139652339056726) (lf 51129237020685) (lf 51129237020685)) (lf 35738222026781) (lf 17114603743) (lf 3244331)) (node (lf 88255274414891845003001860) (lf 106115691389105) (lf 1925227) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 126454038577176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 14027432077) (lf 16712130745)) (node (node (lf 29139004465171) (lf 12080144436) (lf 29139004465171) (lf 29139004465171)) (lf 33538661720085) (lf 9076798001593970114710) (lf 1157563659344150720)) (node (node (lf 14966595735) (lf 15435915366) (lf 14966595735) (lf 14966595735)) (lf 95509714830349899919622172) (lf 15101321425) (lf 3424567)) (node (lf 8412526040113556504708) (lf 1597507) (lf 68726792429645) (lf 3424615))) (node (node (node (lf 92919001325703) (lf 126454307012636) (lf 92919001325703) (lf 92919001325703)) (lf 7449600047) (lf 16040730831) (lf 16846119099)) (node (node (lf 99516071190661) (lf 125357211287616) (lf 99516071190661) (lf 99516071190661)) (lf 4228276263) (lf 14832853147) (lf 3383707)) (node (node (lf 10805780625) (lf 17046683760) (lf 10805780625) (lf 10805780625)) (lf 139100905906333) (lf 130307766132933) (lf 3227973)) (node (lf 1035923583015338118) (lf 15369543813) (lf 69826572574767) (lf 3506545))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 6912925767) (lf 110621361578709332567638062)) (node (node (lf 756688309476966532) (lf 138548935098396) (lf 756688309476966532) (lf 756688309476966532)) (lf 12819226791) (lf 16040845519) (lf 1711436586065690716)) (node (node (lf 12147990677) (lf 16644571200) (lf 12147990677) (lf 12147990677)) (lf 170428463464486) (lf 53332555816989) (lf 3178773)) (node (lf 88521223381137) (lf 4362592315) (lf 1044961022799544484) (lf 3408201))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123428) (lf 5436383241) (lf 1657386792527724592)) (node (node (lf 113809185431687) (lf 15435874339) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446953) (lf 123159329751244) (lf 69827243663423)) (node (node (lf 12416393353) (lf 16913031292) (lf 12416393353) (lf 12416393353)) (lf 4228358203) (lf 139103322218701) (lf 3211559)) (node (lf 1859747) (lf 1581121) (lf 9076843046387410583718) (lf 3424599))) (node (node (node (lf 4765048839) (lf 85772107743256) (lf 4765048839) (lf 4765048839)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 7674638256168252850312) (lf 117659019165736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 434227) (lf 1810581) (lf 141304359002305)) (node (node (lf 103914386186381) (lf 15033303136) (lf 103914386186381) (lf 103914386186381)) (lf 35738221977645) (lf 14967038159) (lf 3178801)) (node (lf 99517145063557) (lf 141300197728441) (lf 1941739) (lf 3539297))) (node (node (node (lf 1677795335) (lf 138548666662936) (lf 1677795335) (lf 1677795335)) (lf 15906218149) (lf 15906480269) (lf 2056315)) (node (node (lf 10182728842672787832836) (lf 126455917625396) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 101716973740197) (lf 16711868569) (lf 3252619)) (node (node (lf 14966513807) (lf 139653412798566) (lf 14966513807) (lf 14966513807)) (lf 139100906021045) (lf 1859683) (lf 3277117)) (node (lf 56627600613383) (lf 1614019) (lf 139104127590605) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (lf 1333091880732491784) (lf 56630687883271) (lf 131407143362735)) (node (node (lf 112709673787525) (lf 12080021539) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 6510223439) (lf 1711436585126035516)) (node (node (lf 14429659287) (lf 14362894422) (lf 14429659287) (lf 14429659287)) (lf 101716973658265) (lf 68725987057693) (lf 3408153)) (node (lf 123708011454621) (lf 69823350956079) (lf 61029808136231) (lf 3539273))) (node (node (node (lf 11074084997) (lf 92368640737296) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034107016) (lf 180325276221448) (lf 811091)) (node (node (lf 11745222791) (lf 1925283) (lf 11745222791) (lf 11745222791)) (lf 91882494582086001678942224) (lf 1728595) (lf 210015244632126)) (node (node (lf 10537361555) (lf 125358687682646) (lf 10537361555) (lf 10537361555)) (lf 12685107355) (lf 16980353181) (lf 3408169)) (node (lf 29139809902597) (lf 1441187619047702576) (lf 128108608659625) (lf 3359067))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (lf 3288702989) (lf 6241755205) (lf 16712130791)) (node (node (lf 10403111059) (lf 11275165736) (lf 10403111059) (lf 10403111059)) (lf 417811) (lf 188022327492678) (lf 141304224751841)) (node (node (lf 8117414157133615939724) (lf 126459138850916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311917) (lf 1843297) (lf 3391797)) (node (lf 125906229502117) (lf 141300197695649) (lf 1941613) (lf 3391845))) (node (node (node (lf 22541666230281) (lf 92369446043676) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 7449747535) (lf 8523833435)) (node (node (lf 10268876947) (lf 16644472884) (lf 10268876947) (lf 10268876947)) (lf 101716973625493) (lf 136354475983000) (lf 3326211)) (node (node (lf 999903581619568782) (lf 2031851) (lf 999903581619568782) (lf 999903581619568782)) (lf 139101174472885) (lf 8634112179769926238370) (lf 3408193)) (node (lf 88859811084653856798556166) (lf 1613893) (lf 1067481769849749676) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (lf 101716705222823) (lf 127007486173319) (lf 1144045712696787118)) (node (node (lf 95118293049477) (lf 1335363) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622121) (lf 7583965261) (lf 141304224653501)) (node (node (lf 1253401) (lf 15435874371) (lf 1253401) (lf 1253401)) (lf 136902151184553) (lf 15101305051) (lf 3522841)) (node (lf 8265006124671490523280) (lf 12953575611) (lf 1612349146650951718) (lf 3260747))) (node (node (node (lf 13221601413) (lf 117657408552976) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 1679555) (lf 2056439)) (node (node (lf 1187857) (lf 2031779) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 1794259) (lf 9445881521099734106334)) (node (node (lf 981886983818403986) (lf 14362214486) (lf 981886983818403986) (lf 981886983818403986)) (lf 9224227824150620029082) (lf 15101321435) (lf 3522857)) (node (lf 55528894275589) (lf 106115691421873) (lf 128108541542568) (lf 3342685))) (node (node (node (lf 11208417415) (lf 117657945423896) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 14027432133) (lf 16577781975)) (node (node (lf 1220629) (lf 138549740404776) (lf 1220629) (lf 1220629)) (lf 837768498751226002) (lf 14967038151) (lf 1157564759124410592)) (node (node (lf 10805797007) (lf 16644866148) (lf 10805797007) (lf 10805797007)) (lf 68723570810909) (lf 23623114832) (lf 3522869)) (node (lf 8412526040113757855906) (lf 9445602264933595480224) (lf 68727060930637) (lf 3539301))) (node (node (node (lf 79790579942186610048679940) (lf 117658213859356) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449485359) (lf 12322920481182758518798) (lf 16980598971)) (node (node (lf 86321931657349) (lf 13087801408) (lf 86321931657349) (lf 86321931657349)) (lf 828761849185206420) (lf 12765696388745191374874) (lf 3482023)) (node (node (lf 10805813393) (lf 17047576702) (lf 10805813393) (lf 10805813393)) (lf 103915996946589) (lf 1603340847750594596) (lf 3522881)) (node (lf 127005338427527) (lf 11953940561512599404548) (lf 62129856897103) (lf 3441009)))) (node (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (lf 128104447385737) (lf 1035941177349128326) (lf 1657386792662171696)) (node (node (lf 918828891648401540) (lf 15033172003) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695672361) (lf 7583965201) (lf 1153060609606779068)) (node (node (lf 18790686728) (lf 917571) (lf 18790686728) (lf 18790686728)) (lf 1116998273120764056) (lf 139103053766813) (lf 3178789)) (node (lf 811043) (lf 17114341567) (lf 131407143297191) (lf 3490125))) (node (node (node (lf 1105927) (lf 9664593936) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 1794255) (lf 2056419)) (node (node (lf 6493974569610265067656) (lf 17046986878) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751733905) (lf 1810643) (lf 9445881518900173848766)) (node (node (lf 51131384569877) (lf 125359358771296) (lf 51131384569877) (lf 51131384569877)) (lf 68723839311931) (lf 140202699612375) (lf 3260715)) (node (lf 88255274414894044026257412) (lf 106115691389089) (lf 893035) (lf 3440993))) (node (node (node (lf 1122313) (lf 10201423896) (lf 1122313) (lf 1122313)) (lf 11879686285) (lf 15906480325) (lf 17249018089)) (node (node (lf 15944596496389) (lf 13087703092) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136125476) (lf 1843415) (lf 3162371)) (node (node (lf 10403111055) (lf 15772467302) (lf 10403111055) (lf 10403111055)) (lf 106115557187765) (lf 17248821471) (lf 3473719)) (node (lf 1368103) (lf 565315) (lf 68726792429613) (lf 3457383))) (node (node (node (lf 84122371432581) (lf 10469859356) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 14027448463) (lf 9372081034554964132026)) (node (node (lf 10268876933) (lf 126456722931776) (lf 10268876933) (lf 10268876933)) (lf 170428463464486) (lf 14967070875) (lf 3211529)) (node (node (lf 12953329817) (lf 16913465468) (lf 12953329817) (lf 12953329817)) (lf 7084401006900703232156) (lf 128108474179749) (lf 3293509)) (node (lf 1384489) (lf 1026932878448541828) (lf 69826438291535) (lf 3539313))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 1333091880732508196) (lf 5839052807) (lf 110621361574202983892762670)) (node (node (lf 9887652997286160605188) (lf 139648446742556) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 11745419407) (lf 16040714383) (lf 1711436586065690684)) (node (node (lf 12147925125) (lf 138551351017536) (lf 12147925125) (lf 12147925125)) (lf 106115288703145) (lf 68725718605853) (lf 3227925)) (node (lf 106113677893785) (lf 69823350956091) (lf 1062975421309026468) (lf 3424585))) (node (node (node (lf 4630814725) (lf 83572547584016) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 180325276237892) (lf 1007715)) (node (node (lf 11745239183) (lf 15436374118) (lf 11745239183) (lf 11745239183)) (lf 62125695639569) (lf 114912791199888) (lf 210015244730478)) (node (node (lf 6789122479188201341064) (lf 17046683715) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094124083) (lf 139103322218653) (lf 3227943)) (node (lf 1351717) (lf 35738356260913) (lf 9076870068535266164902) (lf 3473751))) (node (node (node (lf 9597689991) (lf 10200834072) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 1679437) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 123156577386536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 1613973) (lf 141304358969569)) (node (node (lf 6936696433977169445004) (lf 16644833376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221977629) (lf 17114587351) (lf 3211569)) (node (lf 125906229469349) (lf 141300197728433) (lf 1958123) (lf 3228003))) (node (node (node (lf 22541666164741) (lf 139648178307096) (lf 22541666164741) (lf 22541666164741)) (lf 12684992653) (lf 8707854109071898083468) (lf 8523849851)) (node (node (lf 10182836931262867980292) (lf 12080472116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103915996995749) (lf 2040033) (lf 3260675)) (node (node (lf 855771900466610318) (lf 917611) (lf 855771900466610318) (lf 855771900466610318)) (lf 139100906021021) (lf 6913040483) (lf 3277119)) (node (lf 3154436103) (lf 1630403) (lf 139104127590573) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 98531217821735768159698950) (lf 140203773255855)) (node (node (lf 95118293082253) (lf 12080930868) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 7583965263) (lf 141304224768189)) (node (node (lf 14429642899) (lf 15033172035) (lf 14429642899) (lf 14429642899)) (lf 136901614280873) (lf 68725718491165) (lf 3424537)) (node (lf 106113677861009) (lf 8523341883) (lf 1612349146651181126) (lf 3162443))) (node (node (node (lf 13221568645) (lf 98965710602256) (lf 13221568645) (lf 13221568645)) (lf 876589) (lf 745551) (lf 811059)) (node (node (lf 13892706439) (lf 917539) (lf 13892706439) (lf 13892706439)) (lf 91882494649641645491191824) (lf 6107619411) (lf 141304358985967)) (node (node (lf 12550643867) (lf 126458199326806) (lf 12550643867) (lf 12550643867)) (lf 16845873339) (lf 139103053652125) (lf 3424553)) (node (lf 55528894308389) (lf 175926223028272) (lf 136904835915945) (lf 3178845))) (node (node (node (lf 10134610055) (lf 105563317338136) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 7315497029) (lf 16712130775)) (node (node (lf 12013756563) (lf 15771959336) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 22951944274) (lf 141304224751809)) (node (node (lf 8117414155484147122316) (lf 15301697636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311901) (lf 193520556802128) (lf 3424565)) (node (lf 125905692565637) (lf 7121298999747529801888) (lf 68727060930661) (lf 3424613))) (node (node (node (lf 1677860873) (lf 98966515908636) (lf 1677860873) (lf 1677860873)) (lf 1433647) (lf 7449731143) (lf 8523833403)) (node (node (lf 99516339626131) (lf 138550545711156) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 1794139) (lf 3350935)) (node (node (lf 999903581619536014) (lf 16912449643) (lf 999903581619536014) (lf 999903581619536014)) (lf 106115557073053) (lf 1876069) (lf 3440961)) (node (lf 96218610196615) (lf 6778626117) (lf 1135037413930401964) (lf 3342703)))) (node (node (node (node (lf 873787397950718084) (lf 3539325) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335497) (lf 127008023044231) (lf 62129856946225)) (node (node (lf 112710479093893) (lf 1597603) (lf 112710479093893) (lf 112710479093893)) (lf 62125695688745) (lf 62128917192781) (lf 141304224522429)) (node (node (lf 153933305774088) (lf 15436636262) (lf 153933305774088) (lf 153933305774088)) (lf 136902151184537) (lf 123709890977949) (lf 3293467)) (node (lf 303139) (lf 140200686117051) (lf 13208364209366475784230) (lf 3293515))) (node (node (node (lf 11074183301) (lf 123154966773776) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 1794253) (lf 2023651)) (node (node (lf 10035389090457605750792) (lf 16912449571) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751766697) (lf 1728659) (lf 9445881521099734106302)) (node (node (lf 1286173) (lf 16644751446) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 140202833862863) (lf 3162411)) (node (lf 88253503491431971867082756) (lf 106115691421857) (lf 136355080093864) (lf 3318163))) (node (node (node (lf 13355901063) (lf 123155503644696) (lf 13355901063) (lf 13355901063)) (lf 90673421238059478307602444) (lf 14832771277) (lf 17249018103)) (node (node (lf 15944596496403) (lf 139649252048936) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 16577650887) (lf 1157564759124213952)) (node (node (lf 12819112091) (lf 138553766936676) (lf 12819112091) (lf 12819112091)) (lf 68723570745373) (lf 193520556802128) (lf 3359031)) (node (lf 8412490009117514285188) (lf 9445602264933327044768) (lf 68727060930605) (lf 3359079))) (node (node (node (lf 84122371432583) (lf 123155772080156) (lf 84122371432583) (lf 84122371432583)) (lf 4228243495) (lf 14027448519) (lf 17114816731)) (node (node (lf 99516339658901) (lf 117660629778496) (lf 99516339658901) (lf 99516339658901)) (lf 846776247694688404) (lf 14967087323) (lf 3514795)) (node (node (lf 12953329821) (lf 2031728) (lf 12953329821) (lf 12953329821)) (lf 139100905971885) (lf 1603336999258325028) (lf 3547567)) (node (lf 783718705347707014) (lf 15369609413) (lf 62129856897071) (lf 3457393)))) (node (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (lf 128105521225897) (lf 5436399685) (lf 13577312605488510795824)) (node (node (lf 918828892453707908) (lf 15033720928) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605713) (lf 62128917192721) (lf 1139548160517701820)) (node (node (lf 153933305774088) (lf 1597552) (lf 153933305774088) (lf 153933305774088)) (lf 1116994424494424216) (lf 15101305037) (lf 3227941)) (node (lf 1351843) (lf 17114325179) (lf 9076870068535266394310) (lf 3359055))) (node (node (node (lf 2617319431) (lf 16644177936) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 1925327) (lf 2056403)) (node (node (lf 7674566190327676371080) (lf 98967321215016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 864788446912544936) (lf 1728709) (lf 9408965512754617893054)) (node (node (lf 10478020865789331144716) (lf 126458870415456) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 33539064504349) (lf 14967070935) (lf 3309867)) (node (lf 99517413531813) (lf 141300197744817) (lf 909419) (lf 3473761))) (node (node (node (lf 13745036271623) (lf 15771828248) (lf 13745036271623) (lf 13745036271623)) (lf 15906250925) (lf 13758931085) (lf 17249018041)) (node (node (lf 29139004497941) (lf 117659824472116) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136125460) (lf 2040023) (lf 3187075)) (node (node (lf 14966546583) (lf 15435956326) (lf 14966546583) (lf 14966546583)) (lf 106115557187741) (lf 17248821457) (lf 3506487)) (node (lf 3154452519) (lf 581699) (lf 68726792233005) (lf 3506535))) (node (node (node (lf 92918464454789) (lf 15771861020) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 14966972615) (lf 2072701)) (node (node (lf 12147957909) (lf 12885778496) (lf 12147957909) (lf 12147957909)) (lf 20804255794) (lf 9224371956933029675162) (lf 3293453)) (node (node (lf 12953329809) (lf 17047683198) (lf 12953329809) (lf 12953329809)) (lf 9298023808194401697964) (lf 130307497435301) (lf 3342661)) (node (lf 26940786663461) (lf 1630279) (lf 69826438291503) (lf 3359091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x220a4c1c4050999 0xcdc1a3869f0a5a 0x1c3c40287bc930b 0x4040e282f8930f) (w 0x262e33386aa9313 0x26361308263028d 0xe5e1cb839b0489 0x12224c7c6290d55)) (q (w 0xa0c29c816f00ae 0x203c3e6499184fe 0x134a4c9c7f30f9b 0x265e37d89958f42) (w 0x266e08e89998e16 0xbca4cec45f0139 0x26861b5899f8612 0x1e0c4d1c81b0f41))) (q (q (w 0x164c3178300934b 0x1bd437b87dd0ebe 0x1bd626987a70f52 0x26a620289a783c6) (w 0x1c2c4d5c81b0ead 0xb1408c82ff135b 0x26c6407880c935f 0x26d634289b38f76)) (q (w 0x176c28489b78aa2 0x18c03380049373 0xe440ef82fc9377 0x1c7439d81b90466) (w 0x1b7437186df0dca 0xa3c05949bd800a 0x18ec32285a08167 0x27062f986a8937f)))) (q (q (q (w 0x133c4e1c9a30e15 0x1aac31582fe938b 0x1bdc40f875f138f 0x27263d287a90de6) (w 0xbfa4e5c631099d 0x19c434c49cd858a 0x274640d8818939f 0x26c43f949d39016)) (q (w 0x275e30d868513ab 0xd1c4ecc0df05bd 0xc6446049db8c62 0x1b044e749dd920a) (w 0x23b447788f113bf 0x1b3c36688f893c3 0x2524369890693c7 0x18d434c49e593c6))) (q (q (w 0xe541cc824493cf 0x27ae2b3858e93d3 0x1a7238cc80f0e31 0x24124f6c6710d8a) (w 0x1db24f7c9470306 0xc5c4ee49f1901e 0x1b24360890693e7 0x2604367890893eb)) (q (w 0x20243c849f793ea 0x27cc18988d293f3 0xe740b3431393ba 0x27ce338869c93bb) (w 0x1ee24fdc36d13d9 0x27fe40c89fd9036 0x1ffc3194a018aaa 0xc4446947ff8df6))))) (q (q (q (q (w 0x20143a74a03861a 0x25fc36289048e9f 0x1e9a502c9f712fa 0x1d2a503c7dd0ff2) (w 0x18b42bb4a099356 0x28364fe87a09417 0x1f0c3e04a0f899a 0x1554508c7730f83)) (q (w 0x1d321d6c3ad1427 0x1f042a94a1593e2 0x213c18a88628aa7 0x1a9a50bc3131096) (w 0x286e2668a198c52 0x23b24eec17d13b9 0x280e50188bf0632 0x91250ec6710d35))) (q (q (w 0x67c0df81c712a2 0x28861c586aa943f 0x27ca511c81b0ed5 0x26ac3b54a258d86) (w 0x28a60df8244944f 0xbca515c0ff10dd 0xadc1224a2d8c76 0x28c60b98168945f)) (q (w 0x28ce28085cd0d3d 0x28d6325864f1275 0x1f5c51bc81b0fe1 0x28ee07f88ec9473) (w 0x189251eca27075d 0x1ee42aa4a3f9326 0x1e5a521c6fb1483 0x8cc218873f0f6e)))) (q (q (q (w 0x291e16882f2948b 0x3cc00b4a4981e6 0x11c42398a1a9497 0x11ce0df82f888e3) (w 0xf5a50dc36d0d39 0x1a72526c17d073a 0x1bbc3a04a4f866e 0x263c26647418466)) (q (w 0x294e317857694a3 0x91252ac3790d39 0xe0c1d74a578cea 0x28ae07c8a2a94b3) (w 0x296e2aa8a11075d 0x1d3252ec2590489 0x248c00b4a5f901e 0x4b400b4923916a))) (q (q (w 0x288e511881894c3 0x298e32586c10cc5 0x8a2532c30f0cc5 0x1a82533c19f0342) (w 0x206c3eb4a698b9a 0x1aaa536c7cb14d7 0x19cc27f4a6f8cda 0x29ce0be812694e3)) (q (w 0x1bac39fc73f0465 0x148451246eb848e 0x28de51b881894eb 0x28dc3544a778c46) (w 0x29ee0f9822a94f3 0x8b253ec52714a9 0x133a53fc2b7037e 0x1e8440c8a81931e)))))) (q (q (q (q (q (w 0x14340a04a838df6 0x2a1e51383aa950b 0x2a2637d87570601 0xb7c3a7c74f1021) (w 0x37c28683550d12 0x2a3640288109517 0x292a547c74f0d11 0x14343444a4b820e)) (q (w 0x2a4e06288349523 0xbf254ac5831259 0x2a1c17e4a978716 0x27c44064a998716) (w 0x1cb254dc3ab13e3 0x1dba54ec74d101e 0x17ba54fc72f100a 0x13f42a54aa188ba))) (q (q (w 0x13f60b7816708fe 0x27e621889f90fcd 0x2a961c68aa38c06 0x1bdc40f87a914a1) (w 0xbf43ad875f0de6 0x20143d24a518716 0x2aa6266881f154f 0x294431586311442)) (q (w 0x2aae402878694a3 0x2abe2158aad8f7a 0x19c435a4ab18aaa 0x1d6e402875a9567) (w 0x1aac17e8ab5903e 0x2ae65448a40956f 0x1b8a55dc071104d 0x12645204abd9006)))) (q (q (q (w 0x26565218994957f 0x9942f74a438932 0x8b2560c5810b0a 0x2b0e2f7825f04ca) (w 0x2154562c3ff1485 0x131c17c4ac789be 0x71c2c185850d2a 0x2b2e1bb82449593)) (q (w 0xbe432386970991 0x20143974acd85ea 0x1322567c7f50e5f 0xd945654ad18a02) (w 0x1455e87929597 0x11342a74abd8862 0x2b563e0855495a7 0x153a563cac710c1))) (q (q (w 0x203434449b5936a 0x26cc3444ad78de2 0x1d5a56dc55715b3 0x28a417a4add93fa) (w 0x2b7e1fd8ac09453 0x15d2570c2c505b9 0x147427f4ae38c4e 0xb3c1224ae58262)) (q (w 0x2ba61c583ae95cf 0xbf2575c5e50b05 0xdec1224aed858a 0x27fc355436786ce) (w 0x1bb637786ec95df 0x8b42c2825f1541 0x1bbe18781c70b06 0x1ea2550c5531045))))) (q (q (q (q (w 0x2bc63af87a98f86 0x1a22523c0ef148d 0x12642aa4af38cce 0x2bde4d9855695eb) (w 0x154457cca110755 0x283e507855095f7 0xeaa54dca9b0d11 0x2bfe16f8afd942a)) (q (w 0x1542580c4990aad 0x28342a84ad995b2 0x17342e78a949607 0x1bc44068687152b) (w 0x237c1a483ab0eda 0x7dc47b830f0422 0x19941c18285073a 0x106c23f86b50d7a))) (q (q (w 0x6841f384df0cc6 0x1d5c5764b0580b2 0xd241d5876b0df6 0x2c2604780c0960f) (w 0x1bc1a7882f10de 0x1c2c3b5811d0756 0x2c1c18187570df6 0x1bc58488309617)) (q (w 0x21c437d870b023a 0xb141818a8b0eae 0x85410b8b0b11b2 0xe7412281f7061e) (w 0x199433c8383050a 0x11dc23f86b50d7a 0xf9c20d843f0906 0x132c02c81dd0342)))) (q (q (q (w 0x312582c663160a 0x166c5824b0982ea 0x2c1632685990b3a 0xc3c4818b0711d5) (w 0x6840fb81dd0cc6 0x11fc20d4b0b80b2 0xa141ce8b0a961b 0x2c3435e4b0b8706)) (q (w 0x132c02c83e71616 0x2c142ce85990c9a 0x19e41224b0b958e 0x2c3e26f8934961b) (w 0x2c165638b051616 0x2a62585c9f10d0d 0x23dc588c2c50692 0x7dc187831511be))) (q (q (w 0x237a589c1dd0342 0x160c185892d035e 0x82415281a711ee 0x1e2c37b87330416) (w 0x17bc03984990856 0x8d40f888c5126a 0x24cc20d84331626 0x7741ff83e71276)) (q (w 0x166433f859b00b2 0x12640398ab08def 0x2bc41804b1387fe 0x2c5e16284d3162b) (w 0x2c4c45f4b1987fe 0x2c5c4754b1b9632 0xffc1858b1b163b 0x29444814b1f83ba))))))) (q (q (q (q (q (q (w 0x2302591c3ff1643 0xffc5918a511626 0x175c3434b2583ba 0x2ca614983b0964f) (w 0x2cae37b8b1f1649 0x2cb639987c30f15 0x1264597c20b0856 0x1cc4bd8b31854a)) (q (w 0x2c7c59588d71212 0x2c7e37b81dd07fe 0x1a1a591cb2312f5 0x2c5c46c4b2b8c2e) (w 0x2c244434b3394a2 0x1bc06f8b359086 0x1bec385811d0232 0xc0424184770eae))) (q (q (w 0x2ccc47882c50836 0xc3c18a8215042e 0xffc1f386f7163e 0x1c5237bc05903ba) (w 0x137c37b47158df2 0x27a237bcb05158e 0x5dc1ec83d706de 0x2c7e24f8554960b)) (q (w 0x166432686f70cc5 0x2cde0bb83d28def 0x2ce637286e30009 0x2cee142827d07a9) (w 0x254c598c0731661 0x5aa59ec8c911f6 0x1b408e4b3f825e 0x2d0e03984289683)))) (q (q (q (w 0x1cd25a2c44f0d09 0x1be43b047358df2 0x2d1e16880168ec3 0x9125a4c2f31312) (w 0x173c4684b4b83e2 0xe0c3544b4d9192 0x2d3e1498617079e 0x1cc5a8c4990855)) (q (w 0x2d56097814c96a7 0x155a3aac6f90ea9 0x12642134b57955a 0x1cee39d823296b3) (w 0x15ca5adc62f05f9 0x1e4c2184b5d8c4e 0x2d7e1ae82448f27 0x2d861ba83630489))) (q (q (w 0x2d1a5a4c30f1692 0x2d1e17c82f3038a 0x28a24f8c9f10d19 0x28a62e58641065e) (w 0x2d8e24c807311a1 0x1efc3fbc7f90fed 0x155c5b3c62516cb 0x12645ab8b5096d3)) (q (w 0x2db6360897896d7 0x190417b4b6f92f6 0x150409884fe96e3 0x17408f4b738cee) (w 0x1d34407870c96eb 0x2de63e6878496ef 0x1dd431286f90ff9 0x2dee01680848df3))))) (q (q (q (q (w 0x198a5bec26105e5 0x2a5a5bfc6cf062a 0x2e0e1c58b81947a 0x1c443c4c7f90f11) (w 0x33e06782d4970b 0x28825c3cb85023d 0x206454b8b898c56 0x15543dc86fb0eae)) (q (w 0x2e2e04481509033 0x20b25c6c76f075d 0x2d425c7c07300de 0x155a5c8c073170e) (w 0x2e5608f8b93930e 0x1b8e37286e31375 0x472372c5e70b05 0x1b7400249bb935a))) (q (q (w 0x4b40b546dd8dbe 0x1cc63fc87308dbf 0x2c542684b978e22 0x2c325cdc2c51733) (w 0x2d240fb4b0d8b96 0x5fc1e74b498342 0x1c3e402870e973b 0x2e8608c8b9f8ede)) (q (w 0x19c435b4ba3875e 0x137c59288f6974b 0xf9c20d4ba79212 0x231459889349753) (w 0x2eb61ff84111757 0x2eb45d7c4df1751 0x2ec6563805903ba 0x2c945d9cb3111ad)))) (q (q (q (w 0x2c8c592c1dd07fe 0x7c45d28ba71762 0x2b1c2ce81dd050a 0x2ddc1704b238c9a) (w 0x47a5dac11f1763 0x2ee60708bb780d2 0x1645ddc1a103ed 0x2c725dfcb23177b)) (q (w 0x1bc59a4b1d87fe 0x1c2c3a5811d13b6 0xb1418087570df6 0x2ccc48488f11736) (w 0x120c23b847f1566 0x132c1ff83e70836 0x2efc1878215042e 0x2b1c2ce805903ba))) (q (q (w 0x2cce2cc864d0cc6 0xd1c41a8b0910e9 0x24ec5c18a990552 0x11dc23f82c51566) (w 0x23dc5d488df0906 0x167402c81dd09be 0x85c10a830f1666 0x2c3c2cc864d0cc6)) (q (w 0x68459181f71666 0x2c7449a421580b2 0x2d445448782842f 0x231446f82c500e6) (w 0x2c3e16283009533 0x137c10b8b1b1531 0x8545bf830b07fe 0x16640ee864d0cc6)))))) (q (q (q (q (q (w 0x2eac47b4215958e 0x24045288932842f 0x2c6e30c85549533 0x24d258ec4991031) (w 0x294440c8b238932 0x2c5c47b481987fe 0xffc26f881911b2 0x206610a86cf03ba)) (q (w 0x2c5c599c4df1275 0x1b0447881dd07fe 0x2d1a40cc2151032 0x6840f8830f1596) (w 0x2dbc4ba8bb3166b 0x19fc0ee83ff13ee 0x68402c8a4b0d82 0x2c4c5904b7f87ce))) (q (q (w 0x104410b81dd07fe 0x1b3c0ee83ff175e 0x85440c8b7f00b2 0x2342589c1fd158e) (w 0x2c860ee88c1163a 0x2c8459a84df1531 0x20645258b7f1626 0xffc1f382150d9e)) (q (w 0x2b1c02c81dd0342 0x13240178016842b 0xbd4116864705a2 0x292c5a381bf04b6) (w 0x71425b80169033 0x2b9c52582f50c92 0x10fc5a485311032 0x137c20d8433087a)))) (q (q (q (w 0x7c41878b471452 0x292c2cd85990c9a 0x20661f381a100b2 0x1bec4058b4d0d0d) (w 0x5c33387a103a2 0x12b425b88d7099a 0xffc1f386490d7e 0x1bc584882c9453)) (q (w 0x2a6637d870b023a 0x2a643ab4ae78f42 0x2b9c26886310602 0x28a433e86c90702) (w 0x292c1ff82f516f6 0xcdc46788d507ce 0x23041e4816e9453 0x1e94379881f1442))) (q (q (w 0x44c46b866709a6 0x28a432082d10d7e 0x120c21e88d507fe 0xf9c20d847f08ee) (w 0x1ee42a846f3918a 0x134c2808b028f4b 0xb4400b80390992 0x1bcc17982f90c8e)) (q (w 0x8d411e828504fa 0xffc26f88c5177a 0x166c2ce81dd0c9a 0x68402c8a4b158e) (w 0x206446a86f707ce 0xc02379c2150a9a 0x1bca514c4d10c62 0x206446a86f70cbe))))) (q (q (q (q (w 0x1af2379c54d042a 0x1674326867d0cbe 0x106c23f843d042a 0x161254cc05907ce) (w 0x2c944bc4ae787f6 0x85c37b8ba71613 0xc2c54c86bf0dae 0x16740ee864d07fe)) (q (w 0x153410a8819158e 0x106c23f8285047a 0x2a6602c823f07ce 0xdac1e4813502d9) (w 0xb4435f8b138dae 0x292c2a682f50c82 0xf9c20d847f087a 0x12dc5894b218cc6))) (q (q (w 0x11fc21e86490d7e 0xb9c33183e70836 0xa1c1428a991642 0x166c10a854d047a) (w 0x68402c85990b3a 0x18c42684b138c9a 0x1d5c3d08a289643 0x2cd6039811c964b)) (q (w 0x2c9437d8b478e16 0x2c4c33e86c9042e 0x19341ff8a990cc6 0x2064563859903ba) (w 0x8f4379854d042a 0x8fc1f3841b087a 0x2eb233ec4df00b2 0x1bdc35e8ba71612)))) (q (q (q (w 0x16740ee864d0cbe 0xf9c20d847f042a 0x1b5a379cac700b2 0x198c17986410d7e) (w 0x16742cc864d0de6 0x85440c81a11496 0x11fc33e82850a9a 0x1641f384df0836)) (q (w 0x13240bb85308de7 0x191c16880170072 0xc2c1e782f305f2 0x106c219843d0de6) (w 0xa1413e867d09be 0xf9c0d080591496 0x47220dc54d042a 0x1cc33ec3b1173e))) (q (q (w 0x206420d81f68de7 0x85402c81a10a9a 0x199c1c58a9a8837 0x2a66070811e9497) (w 0x24e254dc1af0411 0x1645d44b09962e 0x1a1c0d38a949627 0x1bc5494a9585ba)) (q (w 0x1894215829300ba 0x4b40a54a938b9e 0x130c26380171693 0x2a4c4968ac115be) (w 0x1fc44058a95066e 0x1d5c37d874b0f06 0x120c23b84990602 0x5dc49a8b130866)))))))) (q (q (q (q (q (q (q (w 0x2a2c49988f710ea 0xf9c1628b171622 0x166c2cc80590342 0x85426f8b090cce) (w 0x1d5e1ff81dd158e 0x1a22549c08f0185 0x1d3440682df0c56 0x137c589474d8de2)) (q (w 0x2c942088b22952b 0x1bec37887bb0aae 0xffc344880b101a 0x160c2e78b3c8de3) (w 0xa4c2e6822d11a2 0x1a1c02e81a7040a 0x202c08e82dd0762 0x1bec385874b0ed6))) (q (q (w 0x20361a482c5164a 0x7c43cb86eb1619 0x226449882170862 0x140c32f880d1216) (w 0x1afc33286f10a12 0x2c1c1c18389070a 0x7740d0864d07fe 0x2b1c2cd859d0b32)) (q (w 0x11fc20884690692 0x8542a68a950dae 0x2242c183fc842f 0x132406280bf041e) (w 0x197c28081751586 0x1bc2ab88d51082 0x120c23b84991662 0x1744428a950866)))) (q (q (q (w 0x46408e89db01aa 0x1bec385874b0f72 0x24e45cd84ad164a 0x85c4b88b6f09be) (w 0x16640ee83ff07ce 0x1d5c10a8ac70b36 0x1942848abc841f 0x46408e855701c2)) (q (w 0x52c0448a60842f 0x1bae26384c302a2 0x23da378c1dd1631 0x83e10786f109be) (w 0x126459289fd0aad 0xffc54a84111276 0x1ee410b46f183ba 0x12c459286fb0e16))) (q (q (w 0x104449d8b9b0932 0x1bc42818a9508d2 0x25cc56381dd07fe 0x27dc4bd89271176) (w 0x1d5c10783a50d92 0x85e5c2811c841f 0x283a378c073023d 0x34a37dc503095e)) (q (w 0x290c4754757825a 0xe7c35f480d91be 0xffc107880c93fb 0x2c22107c4110836) (w 0x83c37b88ef03ba 0x106c10a83ff0822 0x83e2758059175e 0x2d4210aca110aad))))) (q (q (q (q (w 0x1f405f441b934a 0x203640d872a8def 0xb72530c1310295 0x173c3424abd95fa) (w 0x175c1a98686958f 0x2bf6506854e95bf 0x27f21bfc32d06fd 0xd5443849fd8cf2)) (q (w 0xc1457884d0960f 0x2c261b48b5e860b 0x2c463538a370c39 0x2eba58cc5fb052e) (w 0xa1435e8b2388fe 0x7de02c81a103ee 0x17342e785831279 0x2c9440d880b0d0e))) (q (q (w 0x24ac47088f90692 0x2cc61ff84e7050b 0x252259ec4e71289 0x2cf45988b4d89ce) (w 0x2cc60ee86650ce2 0xc0a504ca0905bd 0x1ad2513c3af144e 0x299402c8b311646)) (q (w 0x83c0fb8211062a 0x19342cc859b0b3a 0x1664326866309be 0x1676273894a83ef) (w 0x160a0fbc20f03ee 0x83c2ce4b2388ba 0x2d7e567820a9663 0x82c395881b1649)))) (q (q (q (w 0x774208892b00e6 0x23e44a282a507fe 0x1b1c27588570d92 0x2dee10781f71662) (w 0x2a525bfcba10761 0xd3c1d84a9596f6 0x18a40d3828496f7 0xd241628b9b05ba)) (q (w 0x206c3a588f911c2 0x77440c892b164a 0x1b242cd859907fe 0x231c3608949128a) (w 0x7dc59886c7152a 0x1f2a0fbc4df041e 0x18bc2ba42859036 0x47a2cdc2e10b33))) (q (q (w 0x2066039820b172e 0x187254ac0730415 0x18b42c74a7994f2 0xad45844b2589a2) (w 0xe5a598c3d707a6 0x2e0e1e983d90576 0x1a6c320825905e1 0x12742154b9b84be)) (q (w 0x2eae06a8116974f 0x3125d6c0b102d9 0x17cc3534bb3814e 0x29de53b86a6977b) (w 0x16925dfc805103d 0x2f0632685ab0ad6 0x9125e1c08f02a1 0x2a343e74bc58c16)))))) (q (q (q (q (q (w 0xf6412c82f8951b 0x2f2625a8134978f 0x2f2e1b689711611 0x9125e6c7c30fbd) (w 0x1ae25e7c35f06de 0x2f343c54bd18a76 0xb3c0eb82f08f17 0x2e1c2154bcd846e)) (q (w 0x2f56240861497a7 0x5425ebcb790851 0x18b42c94bd984c6 0x2f7640287f497b7) (w 0x188a5efc7db0c3a 0x2f7c2c84be18fe2 0x159c2f985cf17bf 0x2f964c9861c97c7))) (q (q (w 0xbd25f3c6270b1d 0x20143e74be981fe 0x2fae54685748f9f 0x1f6a5f6c7c30fa5) (w 0x199c53b4bbf977e 0x1f763fc87dc94ef 0x1a1a3ebc80d0fad 0xffc2d4480d8b9e)) (q (w 0x2fc6212857897df 0xbca3e8c7f90fa1 0x2f743c34bf381fe 0x2f7621686250f0f) (w 0xf5a5fac071093a 0xda458489e904fa 0xf6415d89e897ef 0x29c1484bf987a6)))) (q (q (q (w 0x2c245fb89e9056a 0x16925fbcbf906d2 0x13425fdc1dd07fe 0x4bc19a4bdb97b6) (w 0x2ffe29086a097fb 0xbe2600c3ed0aed 0x52a015c02b005a 0x101449a4c03825e)) (q (w 0xa1614287a0980b 0x16923d0c27f14b9 0x27543124a5d809a 0x18f435b4c078d0a) (w 0x302e32885a91813 0x10b2606c64505e1 0x12742164c0f87da 0x304e32282f49823))) (q (q (w 0x27a60ac2830d6d 0x1bb40024c1788ca 0x301e3338c068ddb 0x10b260cc25f0b0d) (w 0x2840624c1b80e2 0x307e11e8380983b 0x1ada610c1d105e9 0x288c3564c238be2)) (q (w 0x188c3c3842a984b 0x1642613c49d0be6 0x2df417a4c298ace 0x1dd63bb877496fb) (w 0x164a615c49d0c49 0xafa616c4050ace 0xa9c4304c2f84b2 0x2fb43894c31904e))))) (q (q (q (q (w 0x60c4f483d697db 0x1f6e40287da9867 0x20160cf81a317d1 0x91261ac2831619) (w 0x258261bc37106c2 0x26942154c398b52 0x30ee12f8582934b 0x161a61ec775075d)) (q (w 0x310634c8c3f8c7a 0x1aee35d86350d79 0x1af6019826303ad 0x2672059c4870165) (w 0x67c35e499d806a 0x7e60d081f88d7b 0x184216ac1a305a9 0x171c30946118b8e))) (q (q (w 0x10661f384188c27 0x15b220ec3e70839 0xf941fe456d87d6 0x7ee0d081fa87fb) (w 0x17b230ac5c70c29 0x17142f745ed8b8a 0x75e0cf81d68bdf 0x7620e9c19f03a5)) (q (w 0x67c0ed41d9833e 0x7560cf81d483b7 0x1e82067c333019d 0x171c5ea4333833e) (w 0x268607b89a08f43 0x17822f1c5bd0bc5 0x6640f645e18b7a 0xfd61ee83f483db)))) (q (q (q (w 0x6da207c3df081d 0x16fc30241b7832e 0x181e2df86068c0b 0x15a2301c5bf0c05) (w 0x65c0dc45698b82 0x6f60cb81bc8373 0x29fa0ddc1970375 0xddc5cd4a7f860e)) (q (w 0x2b0e2e28ac29737 0x2fe2120c2411799 0xa9c5fa4bcd82fe 0x2fd60bf8bf697ab) (w 0x1baa4c8c2811321 0x65c4de46eb87ca 0x1ba63748004937b 0x12370c6e10009))) (q (q (w 0x1cdc11940058dce 0x1cde39c82328dcf 0x95a119c73d0465 0x1e3c21842578e86) (w 0x1cf63c884308e73 0x10c23a1c7950861 0x1e64218478f8f2e 0x1e463ce84528863)) (q (w 0x11d2229c79b08a5 0x1eb427a44758f3e 0x1e563e3856889eb 0x18ca2b4c7c90ad1) (w 0x206c23a46339002 0x13d640d84f488eb 0x18ca12bc80f04ad 0x1fe43804633901e))))))) (q (q (q (q (q (q (w 0x114e3fc84528e03 0x1c4a381c7c30e05 0x1f0c3c847138f86 0x1c6e3bb871a8f23) (w 0x1ce2373c8070dcd 0x20243704739900e 0x1cde40487368dc3 0x1c1a39ec8090e79)) (q (w 0x200c38f47079006 0x1c9e40187268e3f 0x1e523bbc8030ef5 0x1fac002477b9006) (w 0x8ce3f58232800b 0x1bfa3a1c7eb0e85 0x1edc38b46ff8f6e 0x1df63db877c8e2f))) (q (q (w 0x1ba23c0c7b70f01 0x1edc3c746e98f6e 0x1c8e3b487228f1f 0x5a3a4c7690e91) (w 0xfa400b443b8876 0xf961f2801687d3 0x5a3b4c91b002d 0xf9c00b43db87b6)) (q (w 0xfae1f5801687cf 0x5a21ac435002d 0x230c00b44418882 0x1e5e48980168f2b) (w 0x5a3ccc8f5002d 0x24a400b479b924a 0x1e7e48f80168f3b 0x5a3d6c90d002d)))) (q (q (q (w 0x214c00b47b7922e 0x1f1e48880168f87 0x5a3e4c8dd002d 0x21cc00b47eb9066) (w 0x5600a8444802f 0x11123fcc8970889 0x44222400b8016 0x111645687f88023)) (q (w 0x33a2b6c1a50ad9 0x22ac3b440cf8346 0xf6e44a83da8ed3 0x15a21f5c1a507d5) (w 0x6743bd4569833a 0x1e5644587948ef7 0x1e623cbc8a30f2d 0x22e43cd47999126))) (q (q (w 0x1e7645e879c8f37 0x1eb23cfc8b10f3d 0x229c3db47ad9136 0x1f0e42487c28f6f) (w 0x1f223e3c89f0f8d 0x20ac3f547c9911e 0x5e43580168fd7 0x1baa377c5b10ddd)) (q (w 0x6bc2cd46eb82ea 0x1fe60d785788b37 0xbd45be802d03ad 0x4400a89229003) (w 0xb72401c96d0016 0x20443aa87cf0b32 0x6bc2e78687102e 0x20263b082fe900f))))) (q (q (q (q (w 0x9a434e480f904a 0xbca415c5ed1037 0x190433c8b7d0702 0xaa42e78c2a9067) (w 0x21ce20288e490a7 0x134c25884071671 0x71417a4897899e 0x20ae4158698915b)) (q (w 0x834461cacf0c49 0x23d6036849f11bb 0x1aec486c25b1869 0xe741eb83d30d72) (w 0x23d2488c6530a8e 0x1f442ba48f5854e 0x201c16e86270ea2 0x1a72489c5cf035e))) (q (q (w 0x18ac48949178a5a 0x17c43544807900e 0x244e31e86650b52 0x246e13f828b0179) (w 0x904167803705e1 0x1fdc24c86248483 0xa942e783b10ee2 0xbe435e8150923f)) (q (w 0x15d43138684924b 0x10b2494c7cd1362 0x2d5c2164bf78932 0x15c439a820c96af) (w 0x2c045ab8b690f8a 0x2fe624c8073054a 0x1184615c2650bd9 0x1a6c34e82f1186b)))) (q (q (q (w 0x295a621c6350c76 0x295e350869d04be 0x75a622c6710d71 0xbc4179803704ca) (w 0x311e350869d0c82 0x906167824105e5 0x312615d82b50489 0x1642625c383079d)) (q (w 0x31362b385f303c6 0x313e24884970861 0x1a7a628c66d0d4d 0xbdc2f68c538c82) (w 0x54435e808f0122 0x315e2e8861a98ab 0x316630c8c51189d 0x313c354866f0e81))) (q (q (w 0x47a30cca6f0c32 0x28cc3124c5b81ba 0xb3c5fe4a338aae 0x317e15283b098bb) (w 0x31862de85bf0c39 0x318e0cc8197040d 0x19cc29f84b915c9 0x2b9638a87fc8973)) (q (w 0xb4425d810f01a5 0x20fa25dc0ef025a 0x319645a896d1892 0x1552633c7150239) (w 0x1f8c2f14c698f8a 0x18c37645e38f1e 0x27fc2a84c6b80ce 0x1d0416582fe98db)))))) (q (q (q (q (q (w 0x83410581ab03be 0x31c616682fe98df 0x31ae6388c6b18dd 0x29a2637c6531889) (w 0x11842f64a698a02 0x31d629e880298e7 0x194c5d28c6f090a 0x31de31882fe98df)) (q (w 0x5ba63cc6750d39 0x9ac4ce4c7b8142 0x1a7c0a884c918aa 0xbda62ac52d020a) (w 0x14b408281510d7a 0x31f43208c5498fb 0x16002870898ab 0x75a384c5050aa1))) (q (q (w 0x117c04f4c7d84b2 0x20c40ba887098ff 0xbdc01c83fc9903 0x1a84264864108ba) (w 0x12cc29681050d3a 0x321606b81189907 0x1b8e63386e30e75 0xd2c1d783850712)) (q (w 0x1cd463187750762 0x164a643c715190a 0x1cd46354c8983c6 0xe3c3714c6b8ec2) (w 0x29bc63584308dc7 0x1c544e88c850dc6 0x17e42aa87c50f72 0x188c2e985d10bf6)))) (q (q (q (w 0x24844b588b30c4a 0x1cc63346e392aa 0x321656a87fa98d7 0x10b2371c4990dc6) (w 0x6243c6883f093e 0x7f462a807318ce 0x14b408284c907da 0x320c36c84b31106)) (q (w 0x15344bf86e31106 0x320e230869c8dc7 0x31be3388a1d18de 0x1a7423085191005) (w 0x10b2645c671143a 0xfb45ee4c8d8f0e 0x41434f84c90b9a 0xe746374c8f8a5a))) (q (q (w 0x19fc6438905140a 0x321e351892112d6 0x321c3e287fd1465 0x1cc24c8c8f1106) (w 0x1b8e25986e30ce2 0x28ce2a2853f1005 0x1ba2371c6e3126d 0x17cc2c74c8781ae)) (q (w 0x2b9430f4c8f8ace 0x4400a87989923 0x15c43124c938016 0x1cc24c842d041a) (w 0x2aac3fb8955192b 0xec43b787710e5e 0x1b8c19b836d120a 0x325e31582fc8dc7))))) (q (q (q (q (w 0x1e7264cc1e10601 0x326e4ba800b0022 0x2f263dc11118f5 0x15d44504c9d811e) (w 0x1d0264fc197033a 0x186662c8619071e 0xe3c17e82030239 0x1d043b087150596)) (q (w 0xa5c30c8c4f104a 0x22cc3848555053a 0x1f12101c92112d6 0x62462a461998d6) (w 0x18641014c5586da 0x1d844e889c68407 0x220a4e3c7c50f72 0x24dc2598c550406))) (q (q (w 0xa9448282a7107e 0x212101c1fd0dc6 0x3041de80490056 0x120424384db0186) (w 0x150c1358ab308f6 0x31bc64585290bda 0x281432989ed143a 0xdb4259820312fe)) (q (w 0xa9449b8905107e 0x19fc3718293054e 0x25ba101c1fd022a 0xef62de85c30d0e) (w 0xd62371c6671019 0x8cc3b343598ec6 0xff21c9c3250726 0x1d8e264845f006a)))) (q (q (q (w 0x1a223b3c10502a2 0x31661a18c558cd6 0x1d9a635c6530d7d 0x472637c36b0966) (w 0x1eec38a8929040a 0x25542e78b010f8a 0x31ba650c20312fa 0x140428688830312)) (q (w 0xa9441f89051942 0x80c4be8937054e 0x328624c8b6898df 0x328e08781111245) (w 0x25f44aa85cf1941 0x2f72652cc6f0406 0x13241f680730932 0x143444184b3020a))) (q (q (w 0x173c6378ca50a02 0x80c4aa893712fa 0x9cc13a86a88407 0x31be3628a1c97bb) (w 0x2f72652c9e907a9 0x325e1398271192e 0xabe15786e70e89 0x1782653c0250af1)) (q (w 0x17042ba4ca9849e 0x171c1448aca9957 0x9c41814cad8342 0x9cc17e4caf84e6) (w 0x32ce125868c9963 0xcf462a4cb58bba 0x1600280e698ab 0x25d4421817f1949))))))))) (q (q (q (q (q (q (q (q (w 0x159c2b94ca5917a 0x32e60398208996f 0x1e4a653c1b1194d 0x190434e4cbb891a) (w 0x32fe1b68cbd85ee 0x16f465487410fc9 0x170c2df86a68fcb 0x330625984c89953)) (q (w 0x1a9a661c0730855 0x32aa662c55508da 0x92c3434cab8b7a 0xe1c1d54cc78bba) (w 0x332e5ae86869993 0xf92666c48d0855 0x2b8c6634ccf8072 0x443cb4cc78bba))) (q (q (w 0x32ca668c00b002a 0x41c3cd4cb3849e 0x47c5cb820c99a7 0xdb445c8bca99ab) (w 0x335e0c487669797 0x336625981050991 0x324a667c19f199d 0x1fa43014c939202)) (q (w 0x1fa633786a88c07 0x332266dc9870239 0xa6c39f4cc9867a 0x443d64cdd852a) (w 0x337e49980150016 0x2ab62aa8aad0859 0x33863b589d10d55 0x338e1d78a9f0415)))) (q (q (q (w 0x18642a84ce58712 0x33a631e86be99cf 0x136a675c7750755 0x2abc2ab4ced8966) (w 0x33be67083aa955f 0xfb438a8bab1981 0x15545568bab8f8a 0x1c3c3b783aa99e3)) (q (w 0x80e101897699e7 0xeba67acb9f023d 0x14744014c25984a 0x2e2417f4cf78a5e) (w 0x10b25c4c9ab13a2 0x1a2a67cc7110f12 0x92412585750c4e 0x33ee4d887cd049e))) (q (q (w 0x10a22a9c5530fbd 0x14a44014cfd87e6 0x34060f1820899ff 0x15ca681c9bb0605) (w 0x176c2248685151a 0x341e2f886a69a0b 0x262a197c32f0481 0x137c1014c6d98da)) (q (w 0x342e1f684289a13 0xff2686c66715b1 0x1d843f04d0f8016 0xeaa689c2fd1a23) (w 0x5464d4b0b9616 0x20943564c9b92ea 0x345e3608a1c9a2b 0x82c5cbcb970239))))) (q (q (q (q (w 0x346e2e786249a33 0x1cbc55587f71929 0x155264ac76f0ee2 0x11dc2524d1d99b6) (w 0x2cc41468b089a3f 0x2fd60bf8bcd17ea 0xbc2690c50d0aa1 0xbd2691c1a3033e)) (q (w 0x261c2aa4d258c82 0x1ff2694c11f1a4f 0x26d2633c62518ce 0x41c00b4d2b8cce) (w 0xdac17c4d2d820a 0x25a45fa883c9a5f 0x54008879e9a63 0x26ac17f4d3392d2))) (q (q (w 0xeac3158d358ed6 0x34e633486849a6f 0x175c4f8c9f10761 0x3cc6964d3b869a) (w 0x2e261c58b889a5b 0x16942cf82891775 0x2e363878b8c9a7b 0xeba2b6c5c90ad9)) (q (w 0x34fe1c58b890ed6 0x184a358c6b10c91 0x320c68b4d41851a 0x15444ff86a69a87) (w 0x351e33386a69a8b 0x34725f5cbeb0d19 0x2440a84d4980e6 0x353624c8d1c9a97)))) (q (q (q (w 0xa946a7c5cf18cd 0x1b0449a89390932 0x29c0614d5180e6 0x12640398d4e9aa7) (w 0x27cc49c4d4f854a 0x14041d883371a9e 0x24d41528bf9192a 0x24b447b82031aa2)) (q (w 0x2d841794bf99a12 0x32545744d4f820a 0x2fe449d8935054a 0x2fe668488f7125a) (w 0xbda64ac0a10179 0x181a6a8c6bd0c8e 0x2fd441a4d5583c6 0x20d43238cd69aaf))) (q (q (w 0xdac08282a705e6 0x1404286887518ce 0xc2c03984991a56 0x24d42e7820317f2) (w 0x1b2449d8d09125a 0x319e684820317f2 0x1d9c47a81891069 0xbcc17c8647034e)) (q (w 0x143443a836b020a 0x80c5fc830b0a02 0x342449689350b9e 0x32841538d5699af) (w 0xc2c44d893319ae 0x24d42e7820317f2 0x319e6338d09125a 0x24d40398cdb1601)))))) (q (q (q (q (q (w 0x1b3c1b68c470a02 0x2fe41858c671272 0x80e0fe82031a12 0x15ca5fcc0650239) (w 0xff22edc3ef0bb6 0x1942074c6788ba 0xbf2650c42d084e 0xc0266bc38903d2)) (q (w 0x1cfc3748cdb83d6 0x18163f386049a13 0x168214fc29f0761 0x1a8c3f3c59f03ee) (w 0xd243434d578c96 0x11fc26c8ba89ab3 0x14344db44d980ae 0x35762bf84c89ab7))) (q (q (w 0x30c0628029013d 0x17cc33389d68053 0x17cc3338b1093af 0x173c3338a789abf) (w 0xe5c1b48bc694f3 0x32344294bc78d96 0x173c6654c8d893a 0x309e2028c269ac3)) (q (w 0x358252ec04b14b9 0x18a42674d618692 0x283650684ce9ac7 0x17342b94d658aa2) (w 0x35a63628ba49acf 0x18926b5c0a702cd 0x127c5b44d6d893e 0x100c2c74d6f8552)))) (q (q (q (w 0x2d942ab4d718bea 0x75a6bac6231ae7 0x1a326bbc0390afa 0x18a46b24d79951a) (w 0x13646054d7b95b2 0x2bde57b868c9817 0x29126bec5e70d3d 0x1aac23785fb0cde)) (q (w 0x268c4e884cd0d5a 0x360625a84c89aff 0x198a6c1ca390b29 0x83c2d04d858c9a) (w 0x15ac2c1420f8b3e 0x36264d184ce9b0f 0x362e07a807d024d 0x36362d5856b0b01))) (q (q (w 0x10142694d8f8b9a 0xd7c6248b049b23 0xdcc29689ec86bf 0x3656149861c9b27) (w 0x83a577caef0aa1 0x365e32685ab0ad6 0x366632685ab0cc5 0x1e4a6cdc5f90d4d)) (q (w 0x11c423a4d9d912e 0x27444d185f90802 0x11d6503858e88e3 0x31241ec4d9f89a6) (w 0x28dc30d4da18312 0x368e2f98bbd146f 0x2f3a1afc35f1799 0xe741e986bb0506))))) (q (q (q (q (w 0x31126d2cb0502ee 0x31241e74da78c96 0x69c4944da982fe 0x36b60378c269b57) (w 0x2c926d7c06f1821 0x10aa592c9a314d6 0x2efc3544db18f06 0x36d60378ba69b67)) (q (w 0x5226dbc5670ae9 0x35920adc15b02be 0x36e6281815f895e 0x36ee58089b30d19) (w 0xec26dec5090baa 0x66c17e4cb39966 0x15ac3244dbf8332 0xbcc1688cce9b83))) (q (q (w 0x37c08c4ccf85f2 0x333e66784c89b87 0x24726e2c38b1391 0xf741ef84270932) (w 0x17c46cb43dd8f12 0x1aec147816e9b8f 0xa841a283b09b93 0x373629b86ba9b97)) (q (w 0x1a826e7c26503a5 0xdcc34e4dd186e6 0x375629d86ba9ba7 0x1a6a6ebc52d0d3d) (w 0x37662f3867106e2 0x270e26889c30231 0xf7626683dd0f4d 0x369a6edc30b05e5)))) (q (q (q (w 0x13ac4904da78d82 0x1d443e885769bbb 0x34d669a83aa9bbf 0x158a6f0c6671441) (w 0x11742f64de3831a 0x379e08884da9bcb 0x37a62b989930c35 0xf726f5c5e903a5)) (q (w 0x139c48783e107be 0x18f46ab43dd9216 0xf7626f83dc9bdb 0x1ae26f7c06f0239) (w 0x192c6a0c6b51a82 0xf841ef84d09be3 0x37d616282de9be7 0xf3a209c41309b5))) (q (q (w 0xf744904df793d2 0x6341b5814a87bb 0x37ee29d85629bf3 0x16126fec26b0bdd) (w 0x1b4450d4dff8ad6 0x380e048814c9c03 0xbfa593c34d164d 0x17ba702c2c50716)) (q (w 0x2aac3b74e0784d2 0x382e15286229c13 0xb72706c7f70c41 0x1d8468a4e0f8692) (w 0x384650086ac9a2b 0xbd2528c1e314a1 0x198a709c585098e 0x71c6c34e158616))))))) (q (q (q (q (q (q (w 0x16146e785809b0f 0x17343124dcf8c86 0x386636189ce9c2f 0xe0c61e4e1b8a42) (w 0x71c07582f49c3b 0x4ce09983349c3f 0xeaa710c4c70b09 0x272c1804e238692)) (q (w 0x31761cf8c5c9c4b 0xbc2713c2830c29 0x28ba714c1c7059e 0x19545d44a2f8562) (w 0x2912715c5a10b46 0x74a716c38f0722 0x60c4884e2f8072 0x543e149118d96))) (q (q (w 0x38c642f800b0022 0xbfa719c3310269 0x38d64d189ab1396 0x9a471bc3290489) (w 0x34ca71cc69d0d32 0x146c699c9690016 0x38cc0b44e3b8a56 0x199c1aa8a909c67)) (q (w 0x38f62f485869523 0x1ba438f8c990371 0x184a71fc73f0e76 0x2a02720c28f090e) (w 0x173c2ba4e438716 0x164c3eb8c629c8b 0x22944578405054a 0x1f5e0ce81990b56)))) (q (q (q (w 0x383a723c4e71139 0x134a707c1970336 0x39262028c2d140e 0x392e286834f15b1) (w 0x16bc726ce491149 0x33cc08c4e4f8332 0x394626f889899e7 0x164a729c4eb108d)) (q (w 0x39560ce8199080a 0x22942d58e451141 0x2a343424e459caa 0x395e45085cf193e) (w 0x39660cb81991971 0x1322456c1071159 0x28642674e5b9802 0x3976036811e9433))) (q (q (w 0x1a62631c2a518c5 0x191c17a4e5f8a42 0x14942f6869a9cc3 0x398e27388b28a4b) (w 0x39360cc864d1c99 0x39367268e4f0cc5 0x198c31b863b1c25 0x393445085b1038e)) (q (w 0x1b92709ce51061e 0x1c4c59a4e4d839a 0x32e2727c3010ebe 0x664180875d0e62) (w 0x32e644481970336 0x384e4598e531c26 0x394e70986c11165 0x22ba732c6cf1165))))) (q (q (q (q (w 0x1d743ee85910be6 0x6740cd8199152e 0x2a5a732ce651122 0xe2c0cd81991a2a) (w 0x2a5e70986cf1122 0xe2c0cd81991701 0x1b3c4488c9f0c2e 0x17c46cb8e13115e)) (q (w 0x2a5e731889d152e 0x2a5c3ea87611b7d 0x384c36788910716 0x22ec73288a51166) (w 0xff254bce131ca6 0x2ad43544b81800e 0x192c3638662956b 0x1f343ee8e449a2b))) (q (q (w 0x6740cb87590eba 0x66c0cc83009b7f 0x2a5c45b8dbf1c27 0x384a6dfc4df1132) (w 0x36fc4574e458ec2 0x394e3b083009b7f 0x173c2ba8e450fa9 0x2a5c45b8197033a)) (q (w 0x398e3338bbc9c8b 0x192c32688bb114a 0x17460986ee9ccb 0x1c4c08c811d01aa) (w 0x2a5c4548e130ebe 0x2292377c1c7061e 0x22a63538bbd1b8e 0x228427586ef108d)))) (q (q (q (w 0x394c41246ef9c8a 0x3852733c19b0332 0x12643114e698d92 0x318c39a87fd1cd7) (w 0x22ec7348891054a 0x1bbc4448dbf1a8e 0x139c44e8e671cca 0x3952736ca97116e)) (q (w 0x2244631872b14d6 0x36fc2f988bb1cd2 0x399c73286ef1112 0x2a5c45b84df1132) (w 0x391445046ef9cda 0x17c437788a51b2e 0x22bc273889d1cda 0x226628685568ddf))) (q (q (w 0x155a377c6ef1165 0x11dc7154a978936 0x5f46fb4c638b46 0xc1c1ae8e289b7f) (w 0x38a62408ba89bef 0x13ac4594e2b8b42 0x153c4ff88a89c8b 0x17c430d4e579cae)) (q (w 0x20846cb87f71ccb 0x327c6d188a9114a 0x22ec24c8e570d06 0x173c45748a9915e) (w 0x395e2d888a1193e 0x383e3778e0f1119 0x139c36488a91139 0x222418a8e570cc6)))))) (q (q (q (q (q (w 0x3954452864d1cb2 0x1d743ee87311166 0xb740cd81990602 0x39144238e0f1122) (w 0x1bbc44681970336 0x383a454c7cd14be 0x16ac4524e0f94be 0x1a044d18c9f1306)) (q (w 0x211c72c82dd0e56 0x22340cb819b09d6 0x395c44486290dde 0x3916544872a8d03) (w 0xc5442388891cb2 0x1b24340866309d6 0x6643258e0f1122 0x1f3433388bb0336))) (q (q (w 0x1a0645488b314be 0x1a0634087591c25 0x17b2454c75505b9 0x21a2707c46504d6) (w 0x32e44234e578a5a 0x2c5a65cc317062a 0x19344528b17880a 0x1bbc44681990cc6)) (q (w 0x1a0445b86cf1972 0x1a7419b82dc9973 0x14b472188bb0ce2 0x209408c80df10d2) (w 0x1d8452f87130f52 0x66c70987590ebe 0x22dc377888d032e 0x224427588470d02)))) (q (q (q (w 0x18fc2644e139972 0x21a42968dd71ccf 0xcdc1a380d510d3 0xb7417083ed0b9a) (w 0x65c0cd85770aea 0x1d54377888d033a 0x39b63dd87cd0f8a 0x22ec45781991639)) (q (w 0x1a0445b8e130d82 0x139c44e8cb91122 0x22ba3ebc7d7113b 0x228473685550932) (w 0x391c34088b70fae 0x17341f688688faf 0x15dc06a80df066e 0x1f3417082dd193e))) (q (q (w 0x30b43f087d90eaa 0x16c42d788a1114a 0x6740cb819b0332 0x1a0445b86ef111a) (w 0x395c3504199913a 0xb742e680df066e 0x16ac450857505c2 0x1f345358e55114a)) (q (w 0x3964396872b14be 0x22243eb88910d9e 0x6740cb819b0332 0x1a0445b86ef111a) (w 0x65e2758847113a 0x13320ccc2b31765 0x65c459419b8c52 0x2efc5de41979ca2))))) (q (q (q (q (w 0x65e0cb88b2833b 0x15a2340cddd10a1 0xf8c3bd456987c6 0x1bbe2328dfc87c7) (w 0x39a23bdc6c51bb1 0x193410747d78c96 0x211e3268dc0841f 0x20ca186c30d1c3d)) (q (w 0x19c46a148338ce2 0x178e2de85e290a3 0x34c2434c44b1a09 0x18d448948899162) (w 0x22461248cc6911b 0x12a244ec2a11a75 0x169a254c4ab0866 0xc32255c5a30c6e))) (q (q (w 0x1b04428430d85a2 0x11c624784708b47 0x65c1a08353055d 0x65c06e8c868b4f) (w 0x32f431f8d5c90a3 0xde4296869d0d42 0xe463348a1820a 0xe6350863f0992)) (q (w 0x4141bc8a55197a 0x1cc55d48a58a5a 0x22ce7078150915f 0xb1472948b78d42) (w 0xb1472248bb83c6 0x10842bb491383c6 0x244c10488bb0faa 0x6bc2b381e30b26)))) (q (q (q (w 0x244e0da82e09177 0x266a52ac6c31565 0x268c7124abb880a 0x12c42684b1d9356) (w 0xb82643c405177f 0xc9c17e4c9f9bbe 0x2d6c2c842fd864a 0x12642e78af696b7)) (q (w 0x163e202858e9973 0x25446684cc78ace 0x2c0449487ba99a3 0x17442b94d058b9e) (w 0xc02698c62d07de 0x4d269dcc2d1a22 0x350e0b7817102e6 0x181a6aec2cd0601))) (q (q (w 0x1c740de4dd984f2 0xf5c4b68a2e837b 0x15242a088029bbb 0x377436a86bf1bbf) (w 0x27a26fec36d0012 0xa241114e1392da 0x387e2e38b09145e 0x18ec01d83f91bf9)) (q (w 0x384c1678e1f0c82 0x71417c8369115a 0xa1c0b64dfd8012 0x110c27b84fb1612) (w 0xd426484630a62 0x37741e382231bfa 0x22b470982cf0c8e 0xbe41b4836d06d6)))))))) (q (q (q (q (q (q (q (w 0x13ac0be8009038a 0x377618480ff0102 0x11041f285310991 0x16cc1144dfd886a) (w 0x37f402a80570b52 0x68c32382d11c3e 0xdb417a8c130c76 0x37f2709c36b06ba)) (q (w 0xdac1b6810b0212 0x13ac0908e13033e 0x387e07f83091bba 0x387c25b810b07d1) (w 0xc2407f8e13033e 0x384e09084eb1bba 0x68c323810b1bf9 0x384c18681c705ea))) (q (q (w 0xdb46ee830901fe 0x1ec5394e1386d6 0xbd40d186471bfa 0xc2407f830d038e) (w 0x384c1b5836d1bba 0x29ce275896c861b 0x12aa20cc41900b5 0x1abc3244ddd8c16)) (q (w 0x32e44aa46af8d66 0xdb419b897712fa 0x37f61b588828d67 0x1acc6fe850d12f9) (w 0xc36275836d061a 0x36fa359c60b0d7d 0x6fc691823f0562 0xc2407f830d05f2)))) (q (q (q (w 0x37f44b682449bfb 0x6fc17982cf1a46 0x3fc186830905f2 0x71c49e430d89d6) (w 0x2b8e571880c9bfb 0xc34709c4eb128d 0x35e66bc8db6861b 0x2f1270fc5f10521)) (q (w 0x2f1632885a90b8e 0x4400580150fd5 0x1b0455947eb9076 0x9c413c86229c8f) (w 0x366e3148d9a9ca3 0x166a729c39d17a1 0x93c2f14e558f9a 0x2ef22f1c61b0c46))) (q (q (w 0xe845d64e579402 0xa2c1338e36975b 0x5ac51881490296 0x113c2e98a448517) (w 0x28c60cb85770aea 0x154271bc6430991 0x1b7272cc5550896 0x65c37046dd832e)) (q (w 0x1bb60cb86ec8dc3 0x1ba259cc1971671 0x65c39f46e9832e 0x1d060cb87408e7f) (w 0x1b9a39dc1970e75 0x65c39b46e7832e 0x8ce0cb82328e6f 0x291244bc197112d))))) (q (q (q (q (w 0x65c66e4a45832e 0xabe0cb82ae99bb 0x1f92002c1970009 0x65c1c947e5832e) (w 0x34260cb8d088727 0x36726bfc1971afd 0x65c7164d9d832e 0x65e0cb8e3e9c5b)) (q (w 0x231271fc48d1489 0x138449b4e6989be 0x13ac42a4e6d90c6 0x39c67368e6f89be) (w 0x2182739c3ef0ae5 0x3d44914e7589d6 0x1ca40f64e7781d2 0x1d0c3d94e798dd2))) (q (q (w 0x1ece374873e8e87 0x39ee49681af1189 0x1c82675cceb1049 0x391a73ec1b90dd2) (w 0x19344b24e7f8c96 0x443e34e818c96 0x3a0e4a180150016 0x3372742c6ed0861)) (q (w 0x3a1e1d583b1070a 0x311427b84851c61 0x27ec23086c51ad2 0x218a744c36d18de) (w 0x3a261ce8e890c96 0x5660a7815902a1 0x892745c1af05c1 0x542746c22b005a)))) (q (q (q (w 0x2d2a747c26b04d2 0x3a462558b4b8342 0x2f225ebcbd70ae5 0x1ebc28840d181a2) (w 0x8c73e4bc98e72 0xf5273ec2dd05be 0x1322749c26904be 0x7745f74e95820e)) (q (w 0x14344e3854e97df 0x10e42738e830932 0x3a5e1c18443087e 0x25c474b810510fd) (w 0x25a42e285cb0d36 0xeec1da82f9077e 0x2eec5d785a89d2f 0x171c11c81d7000e))) (q (q (w 0x10fc32685c9047e 0x38c41018e82975f 0x10e426584e509c6 0x25d2272c443087e) (w 0x2ebc74b8e99873a 0xeec70a8d990b5e 0x237274bc64d077e 0x12642e78073035e)) (q (w 0x33442d78969119e 0x36147188e8312e2 0x13ac273869b1b32 0x10fc21c85cb0526) (w 0xefc1dd85c50886 0x237674b88e9076a 0x3a5e2e285cb0d35 0x171c6618bef1529)))))) (q (q (q (q (q (w 0x1345d44e9b8b92 0x3a7e0d7820c9d3b 0x167a46ec8dd12d9 0x171c750c5a100b2) (w 0x105c6f34ea38b92 0x3a9633389c09bcf 0xa4c74c85f314f1 0x29e646e895d0706)) (q (w 0x25a2753c4df19bd 0xed474b897114f2 0x2ad44e64a79877e 0x23a44ba86670be6) (w 0x160c3318a1f0c96 0x90c11f85b112d2 0xeec1c185c90b8a 0x3a5c4b888dd12ba))) (q (q (w 0x29e44a883bf076a 0x26ac18143b592da 0x78c1ddca950e56 0x38c41da88cf0706) (w 0xa4c46e895d14e6 0xed6221843f0872 0x160c1dfc65d12d9 0x17242e28207034e)) (q (w 0x78c46748dd919e 0x23764a8829311ba 0x3a0c4ba85f31cd5 0x1ff44b686d30d92) (w 0x10e414988dd0e6a 0x23764b48443087e 0x29e6149849914ed 0x29e255ac5d71489)))) (q (q (q (w 0x250a53cc9690be6 0x25b453c8ea989ce 0x172c2e28e5e94f3 0x39ac24c8d729cbf) (w 0x110c21f84391d06 0x1a642f98e5f0a02 0x29e44b885cb0b8a 0x29e646e89690526)) (q (w 0x25d46b9c64b0d6d 0x23744b68a791d57 0x23761da85c70b96 0x25b453cc6c91ae5) (w 0x35ce2e585c7076a 0x3ab63958a6b1175 0x3a9a757c6cf1d2d 0x3a9e21c843f0886))) (q (q (w 0x1b3c4b48be312e1 0x25c45e58e969d63 0x13ac42f4bcb847e 0x2f2c5f189689d67) (w 0x233c14981e31d62 0x25b46b9897511ba 0x3ac6039820c97c7 0x6bc0f18ead040d)) (q (w 0x23741498be311d2 0x14844a148dd919e 0x137c613893297c7 0x25b45398e3100de) (w 0x10fc15e87eb0526 0x35cc4ba84390886 0x109a3f5c8dd12d2 0x2aac74d48dd880a))))) (q (q (q (q (w 0x18943fe87f50e6a 0xf4c0c98942984f 0x203431283370932 0xed414986670b9e) (w 0x1cd43fe872d1362 0x83454e82dc9ae7 0xcdc54ec1af058a 0x25c45e58eaf11d2)) (q (w 0x13944cd89329d37 0x6bc2d488e907fe 0x35cc105820d03ba 0x1cc330865d1d36) (w 0x25a466888cf0582 0x8e414985ab0b5e 0x110c21f8439047e 0x1fac4ae864d0b92))) (q (q (w 0x171c1da8a7912ea 0x138c4a143b58b96 0x167c751820f1752 0x172421f85c7076a) (w 0xed63f5895d0c9a 0x303a272c6510d6d 0xed44b647eb80e6 0x110c21f84391c62)) (q (w 0x38bc2c043b594e6 0x171411c84438b06 0xf8c3194a738b92 0x2241fd803a981f) (w 0x3a6e1fd85869ae7 0x350a756c6511ad1 0x146006805500a2 0xafa6a1cdc509a5)))) (q (q (q (w 0x3abe1da823f0472 0x25b275ac5af12d9 0x17242e38eb5041e 0x160a75ac9431d5e) (w 0x90c11f8951143e 0x134250fc5c90b8a 0x138c5d44eb798ee 0x19342d78ea30b3e)) (q (w 0x172421f85c712da 0x2912757ceb51d5e 0x8c0db4eb58712 0x3aee25784cc9d73) (w 0x1a64532852d06f9 0x172c11c8d170d82 0x192c1da85c50486 0xec45088af48487))) (q (q (w 0x3af61da89010526 0x69c3238ad11a09 0xbe4179856f07fa 0xc3c50f81051312) (w 0xd241a788e910fe 0x90c4b88439066e 0x25a475e83b51202 0x10e613d8a448487)) (q (w 0x25b4754824312d9 0xce41a287408487 0x24041498d3e943f 0x90e1218975076a) (w 0xc60a680310295 0x338a50aca150751 0x10145ed4ce380e6 0x3af42a389329d7b))))))) (q (q (q (q (q (q (w 0x2f6e2068bda9d7f 0x3abc4ae81e31d7d 0xafa75fca6b1346 0xed411f82390486) (w 0xebc75f876a8473 0xe0c1da89010526 0x172c32586b70d6a 0x25c2121c96d0b8e)) (q (w 0x1fdc68b86250b9e 0x15541d687bf066e 0x1adc4b483830932 0x25b42d8864b12a2) (w 0x171c2e58243119e 0xed448082930b8a 0x90e11c83bf0472 0xafe0db871f0e75))) (q (q (w 0x90c4a186c712d9 0x192c29d86b4877f 0x90c4a183bf12da 0x2092121c5c70b96) (w 0x101452843bf9152 0x25d4757895d1202 0x3a9c1da88cf0486 0x39ac61e87fc9153)) (q (w 0xa4c271894314a3 0x25a42f983b51202 0x3abc4ae824312ea 0x25d41da89010716) (w 0x1b3472f43b58486 0x18744a185cf12e2 0x163c53587f11cd6 0x16c44a885670526)))) (q (q (q (w 0x8e445489690be6 0x3abc4ae824312ea 0x8e41da89328473 0x90e31d82f08473) (w 0x3af211cc23912d9 0x1fba1dac9a314d6 0x16420e44e38e82 0x22a62fb8a4480b3)) (q (w 0x240261ec2db0761 0xe0c1d9894315f6 0x192c72386b70ab2 0x140474b83370b8e) (w 0x391e2e585c50d32 0x19342d08ea31775 0x29ac626895d1cbf 0x37c0d782e30e96))) (q (q (w 0x233c42f887f12a2 0xc5c1b988e914e6 0x172411f8bcb062a 0x3a5c19b85c712d2) (w 0x3a8e4b88e4712ea 0x1f045f18b0112d1 0x3a5c19b83ab0ee6 0x172c2e286990a02)) (q (w 0x25d475189010716 0x22ea723c9711c8e 0x22ee0d78db714da 0x172411f85c71cbd) (w 0x25442e788ba847f 0x8fc4ae88bb94e6 0xc2c18a88e9119e 0x29ce54389cc94db))))) (q (q (q (q (w 0x172c1c1838b1d55 0xd245398a878b8e 0x29b4480830f11d2 0x23a272fc9691c8e) (w 0x338a45dc8cf1176 0x22ec188885f054a 0x233c11f895d03c6 0x29b44808a871cbe)) (q (w 0x46211fc9691c8e 0x10142f98b250e16 0x193c06f89751266 0x198c43f895d0c96) (w 0x3a5c1b988e91b0a 0x8fc4b489711796 0x207c5538d908623 0x25d449985f31a8e))) (q (q (w 0x193e331864b0c9e 0x25a42e4820f12ba 0x217c188823f0b8e 0x2bea188cea909d6) (w 0x3a5c34c83370a02 0x240454385c50b96 0x193c4b843118622 0x1724107895d0622)) (q (w 0x3aa411f85c712d2 0xc463e08af4847f 0x193e2f98d471046 0x1b244ba86cf12e2) (w 0x17242e3820f12ba 0x8fc369894312d2 0x189c535858e9177 0x12642aa8e570f72)))) (q (q (q (w 0x203c3564a6d8be6 0xe2c6e289cb150f 0x83c536895c9797 0x25d44b485c90b8e) (w 0x8fc36689430d82 0x268c4c14e479d4e 0x126420289949cbf 0x257426f89331d47)) (q (w 0x250c2e485c71aae 0x1b1e11f89690d8e 0x22ec11f84e70dad 0x2ada11fc6c71c8e) (w 0x37146a189cb0b1a 0x3aca363c38b1796 0x1c4c08c48bb81be 0xb7c6a1c753156f))) (q (q (w 0x12f432482c31c8f 0x21fc45d85c90b96 0x23a419b84eb10be 0x1a6474b837306da) (w 0x196436785cb0b8a 0x3a6427244bd847e 0x22ee2e385cb12ea 0xdac0828baf05f1)) (q (w 0x199c4da850d10fe 0x173c2d7856f1176 0x25a424c84bd12e2 0x62443f48bb847e) (w 0xcdc1aa883b07b2 0x23a40d7880711ea 0x8e4275885f1176 0x25a42e785af119e)))))) (q (q (q (q (q (w 0x197425e8971047e 0x3a6453c4239847e 0x20ee2e385cb12ea 0x25a42e784991b45) (w 0x12f44b8883b0cce 0x164211cc23912ba 0x1f343ed8db703fe 0x8e611c8ea890ff)) (q (w 0x2aac2758b5310bd 0x20ec2f98d47103e 0x25742d888cf080a 0x8e44a889690b56) (w 0x3a9c25e8971047e 0x18b42c742399d52 0x2bec4a144bd9306 0x37c435b83830ab2))) (q (q (w 0x240421f85c70c96 0xcdc11f85af0472 0x171434c85011d2e 0x2c045f1443f8b96) (w 0x140466387df0f82 0x10fc4ba8ea70be6 0x25742e285cb0d32 0x25a42d889510b5e)) (q (w 0x12bc6ce443f847e 0x17d426f89331306 0x176c2b9861b07e6 0x1efc3e689a30fee) (w 0x12642aa87bb0f72 0x25742b389190b76 0x254421f89710b9e 0x8fc2d789690b62)))) (q (q (q (w 0x28e42c7443f9d52 0x15cc5bc84268ab3 0x233c32e843e8b77 0x107c30d443f847e) (w 0x2e941c18a5a8b97 0x309a41dc64b0d82 0x7f42b785b50b9e 0x1cd40d3820c90bf)) (q (w 0x15541f687c50b0e 0x25442e485c5155a 0x192c41d897110be 0x1264152823f0b8e) (w 0x240421f807312d2 0xa9469f45c58472 0x240421f85c512ea 0x8e675989690472))) (q (q (w 0x10fe2e985d11489 0xec22e2cb250e15 0x8e475445c799ea 0x27244e5880e8473) (w 0x203e1c58de10b93 0x163a41dcaa91779 0x20ec40f862d0fb6 0x20ee20285f3177a)) (q (w 0x8e611f86610471 0x83211fc1af05b9 0x2c0242fc3b1153e 0x284c1d848bb8f82) (w 0x23a6029841c919f 0xb7a480c0d91a11 0xb1c16e4919866e 0xabe2d382af058f))))) (q (q (q (q (w 0x3aea2d3c5fd0d4d 0xa6c1064933880a 0x2b4c21649438356 0x1b843a349518926) (w 0x2576156806900ca 0x10b24b4c3571489 0x78459c497180e6 0x140c62749758e76)) (q (w 0xf4254fc5510aaa 0xd043434aa9873a 0x2bee5228ad38cd6 0x16ea5d7c5fb0e75) (w 0xa841d44be387de 0x93c30d4c27869a 0x114430d4cf58c46 0x3a5e1f784269a13))) (q (q (w 0x28a6020803f1451 0x3a660f687370e49 0xe1e1c683870e7d 0x270211cc23912d9) (w 0x37421c6c5f317ce 0xc0a4b6c6d10a4e 0xd40a84be783ba 0x3aa61ce8dd49d4f)) (q (w 0x2ef4755c6270b21 0x78c1da4eaf8be6 0x3aee13d86229d67 0x39636e870501c9) (w 0x1892382c1eb17b5 0x1b4106425584aa 0xdb43688c4680db 0x3af6335868697b7)))) (q (q (q (w 0x189275fc61b12cd 0x8cc3b24ec18552 0xb2c39f423386b6 0x1d9619e8ebc86b7) (w 0x3b0e1b686d107b1 0x21344328e8910cd 0x11ac237861a9d13 0xb140d489bc88d7)) (q (w 0x28402d49bd835e 0x19bc19286aa9d8b 0x82c13c861e9d8f 0xa5c39d461f852e) (w 0xd041634ec9853a 0x3b2e3158684858f 0x2952766c30905f1 0xf4a52ac6510c16))) (q (q (w 0x8e41848191178e 0x2f1e2f381d28323 0xe5a767c13d0755 0x8e412243978472) (w 0x27a611c89e8848b 0xd9a582c2391609 0x8e45b043678472 0x2b0611c8ac096c3)) (q (w 0x2f3a584c2391611 0x8e41994bcf8472 0x2f3611c8bcc8667 0x30da619c2391865) (w 0x8e45654c378472 0x2cc611c8b309597 0x2e0a005c2390015 0x8e452b4b838472)))))))))) (q (q (q (q (q (w 0x312611c8c4894af 0x52008c2390021 0x8e468740158472 0x353e11c8d4e9a1f) (w 0x36a25fac23917e9 0x8e41af4da98472 0x369611c8da486bf 0x38e26d0c2391b41)) (q (w 0x8e45174e398472 0xa2e11c828a945f 0x3a426dfc2391b7d 0x8e45a54e918472) (w 0x2d2e16587fe8473 0x186c30382970c49 0x2d2e3358b4a9da3 0x1f22769c293079d))) (q (q (w 0xa943124ed58016 0x3b661c4873e9daf 0x17b21acc6e706b1 0x54434f84651d1e) (w 0x3b7600a879a9db7 0x3b7e1bc86711db5 0x1ad2770c0f702e6 0x5dc4144ee38c7a)) (q (w 0xe5a414cc8102fe 0x60c43b4c8186d2 0x19ac1ac4ee582ee 0x540088ed486b3) (w 0xf6415b83969dab 0x1842154ee787a6 0x27a451783ce80c3 0x2c00a87949dd3)))) (q (q (q (w 0xe5c51783d69dd7 0x1b14773837106c2 0x37dc33a85249dcf 0xac45cd8a2f14ae) (w 0x912292c36d1d86 0x38cc0b74b9b8742 0x1a326fbc10b015e 0x18ac16e4e338692)) (q (w 0x37fe2d68dfe9d87 0x3b7600580111db9 0x3bb619c83450e7d 0xbd2777cec30d11) (w 0x37220d1c1a3033e 0xe8435d4dc98742 0x19441d086b29de3 0x3bce2f886ba8d67))) (q (q (w 0x15e277ac7ef0c0d 0x71c6ff4ef78b9e 0xd9c15980bc9bff 0x2240a4815102ba) (w 0x3bee05380bc9df3 0x91202fc05f0239 0x52c0478efd825e 0x6e277fc36702a2)) (q (w 0x3a244274f018e3a 0x3c0e2f889ea9d13 0x3c160f780ad00b5 0x2c00a8011002d) (w 0x3c1e13086a0802f 0xa2a784c1a70ae9 0x2b2c34e428b825a 0xd140d982dc9e17))))) (q (q (q (w 0x3bae0088eea9e1b 0x300e1b38c030489 0x31c4787c27703d9 0x4bc7744d5d9aba) (w 0x272788c14b1dd3 0x51c1e78463057a 0x118e77489e91e22 0xa2a292c6d10a49)) (q (w 0xadc4f4428b8212 0xd845178c329dd3 0x348c2924f1386e2 0x3c562fd86a88a4b) (w 0x2702145c0130515 0x94c16e4f178c4e 0x3c6e2fd861c9e33 0x2f3a78ec44b084d))) (q (q (w 0x38ac2d24f1f8562 0x1682790c5af1c57 0x127c6ba4f238f42 0x6c0128bf69e4b) (w 0x27ce36089f29e4f 0x1ea43ee88231d5d 0x3a741154f298f4e 0x3cb62d78d849e57)) (w 0x2ef43538dc711c9 0x177b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(20,515044718053547161499015979150),(21,846777897163235461),(24,8117414157133615939717),(28,633901773933497792719784026260),(40,67103426624814251550908551),(44,126457663250599),(47,153933305749511),(48,1477224662940393479),(54,10920688686960572833809),(89,131401304367238),(103,12081062043),(104,116010960257179),(114,19948309149407446254534660),(153,9224227824150620029075),(172,8228238752157111845004),(173,8228238735114278961292),(175,53332488708183),(200,5192928275964061815782284467576980),(203,421967749281312230811522467259221696200708),(204,7674633757517434462344),(205,188024743452742),(206,1616862093402579047),(209,101167217795220),(219,10773132750418941878276),(220,10773348923201055662084),(221,10773348927599102173188),(222,14315123789751604518916),(233,810742502202318980),(234,1026919682631073957),(235,1026915284316102788),(236,1026919682362613892),(237,1026919682631049348),(246,10847144907794660253702),(251,1121523314164293758),(252,126455515512999),(253,126455515504774),(257,8412530502476195242009),(263,9187550532977523703905),(266,176478126571600),(267,22079021064),(281,307041168638452088749129302044),(284,1040433780048076967),(287,11363649245956354228265),(288,8412562077158187901096),(289,1112492474403037348),(290,102266259734690),(298,13577312588992682000429),(299,126034501461787381667758092),(322,2924887),(325,67103500276666613709832339),(335,1441187618913361937),(343,419248647505922664539475915849179544715280),(351,262460819671553603842240454660),(355,1387177408666705956),(362,102266662445202),(382,170428396429350),(386,3210102802481974493222),(390,1008912431551160473),(392,28790628449),(393,101715093749800),(407,9261292448533922095272),(409,105015844151461),(428,2535605765745018684318307206922268),(429,1819512526996881452),(431,9445602261633315610769),(435,1139514621251829917),(447,9298023808193998979227),(451,14905541226988472623148),(454,115465624213973144219205694),(457,38085074315869460290191404),(459,1148524020670759074),(470,3579028674008131797040),(474,227056064061478),(477,279249567927812121),(478,208924121587772),(479,1724911646188912676),(493,80273342496835),(494,67),(497,218259904036963),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(506,1459221259950268420),(510,125358017388676),(519,12027736550504854511622),(521,74357129229057803783684231),(524,569517103203430547493825347719),(525,1544796801105182728),(526,126457663250566),(536,15053020595190753755202),(538,923326993851793540),(540,2251609936497372893390938420232236),(541,932334193106534532),(543,2292182188181463838263381710028846),(544,986377388634980484),(545,71335183677961894102401192),(546,119860593524899),(553,128452353245149422426816524),(561,32071438946930506450836585654825156740),(565,1657386792527716423),(568,1860056472676393039),(569,6936804533563641110676),(570,1544795152240623686),(596,15034097808),(597,1071984270166769830),(604,139102919516317),(605,118209647976595),(606,1612476690469806167),(620,14966907031),(625,1652879341253935148),(626,9445881521099197178046),(634,15237560094622271291418),(638,628941247698974383220416757902),(658,626465669077045732339084501152),(681,197368847499344),(684,1661888742552256599),(692,222108194734179),(694,15436906723),(711,1612349146651181143),(716,1603340847750209572),(717,107605761626495690282967060),(718,139654687866976),(721,1148557009912176828),(723,1720444884832018511),(733,3984951637365066612804),(738,1265571975343562822),(739,2398346971949840891912),(740,210565000257598),(741,13577312605488510722117),(749,1603350193599430733),(752,13429788193594314162220),(753,61147003104704680988997221355635703874),(758,130307430383788),(759,138554371571884),(769,14610325770565971460142),(770,14462814868921438027822),(771,13503584176538181550126),(776,139654017630414),(777,131407076245678),(778,139654017433774),(780,23689764889),(783,911213333594141958286417928200),(793,1878068121400131634),(807,572025879736934497),(830,292766964349345800),(832,548888),(855,9482775003198496850098),(856,77682892857727284460273842),(857,1148555359436914863),(861,1153061708313116862),(862,125355601207437),(867,572024229798273089),(878,1751936540138848260),(879,8191210140627708854419),(880,1769950938648330244),(881,14020097521898996146236),(882,9335097462319832473764),(883,1751958533056086060),(884,1823994134176776196),(885,7268863930842488119430),(886,1842008532686258180),(887,16913375373),(888,153934379556884),(889,292766964349476889),(890,56630687875110),(891,62870046267194771252543621),(892,1445717610041311280),(893,563003285842878534),(895,3318029),(896,3481873),(897,3514641),(898,1612476689999912967),(899,3252501),(900,193520556793885),(903,3449113),(905,3514649),(906,3547417),(907,3318043),(908,3416349),(909,3547421),(911,3252517),(913,3350821),(915,3252519),(919,3449129),(920,3481897),(922,3547433),(923,1769972931565568044),(924,14352044320389790793794),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(929,12876304794493026664514),(932,3350833),(934,15385147558008749203476),(935,3121461),(938,3547445),(939,7748434238013413949587),(941,3449143),(944,3547447),(945,1026941675413602445),(946,1711436585125814331),(947,68916889231285583149793437),(948,80273342496875),(954,3547457),(955,3252549),(957,1148557008569901229),(958,3318085),(960,3318087),(963,3023177),(964,3481929),(965,2941257),(967,14942340130748496445506),(968,129661279064764051601522700),(969,14610298737421724516418),(970,756685010740740136),(971,1026900988382969956),(972,864771401797632064),(973,1134987379439861884),(974,1143994578694602878),(975,80273342496880),(976,139654017376430),(978,27649646684),(980,3514711),(982,963850593599782998),(985,262463237744553761983627837444),(987,1035908187637710950),(992,3514721),(993,684627416702812184),(995,1008886589873487968),(996,810728206269186100),(998,3416421),(999,3449189),(1000,3481957),(1003,1148554809747972277),(1005,3449191),(1006,3481959),(1010,307042983687456031321362907180),(1011,75264709141079201391853694),(1012,1720444884026376251),(1013,1477288985041903641),(1019,3481969),(1020,13134568224770857803817),(1023,1860053722890649650),(1024,68915560935102388437680265),(1025,136354073264332),(1026,101167217795225),(1027,4612194980714644938793),(1028,29058646066),(1030,14020088513050473963580),(1031,69827377684545),(1036,216195324652494868),(1037,9445872513899875238061),(1044,88514981232656),(1045,9445872513899271258316),(1049,77078282130749907755303060),(1053,572024230469492823),(1059,9224493560170953719986),(1064,14942159953224739758086),(1065,13577366650332836798481),(1071,2398346971950914764808),(1076,4612235513113841639501),(1081,1035926876180766772),(1087,8539926918379562255679575762018345),(1092,9445602261634590310416),(1094,115461677079162465094197310),(1096,14021128846212858257453),(1099,1788117074393448452),(1100,1585335794821365789),(1102,563012082002829357),(1104,1153060608197173405),(1106,1153060608130064541),(1108,18777597050402363529304283675741339692),(1110,828761849185247365),(1111,83572547723273),(1113,71637267518359673010102420),(1115,633901773084911518938060529812),(1117,235852828254300),(1121,1337631218984419376),(1127,436893148682616880),(1134,1477237308465479748),(1140,126457663250575),(1146,34156139337704901708029969),(1152,3456759802610970293228242346074146392454111236),(1158,9408970012502665863330),(1160,9408852905718483189922),(1161,11363649242107861958661),(1163,1153060609606516893),(1164,1387212592636117012),(1165,7047444454062500708488),(1167,37783101282034713109168169),(1169,136349240836228),(1170,4624934140076169162931527503552660),(1172,15385147566807594008612),(1177,188023401308247),(1185,10920927390935567114248),(1192,1585447395251560456),(1198,18610530701354691351287750754771795977),(1204,20771337592410081520240228794521468957),(1206,1139540463197888669),(1208,1477224662806372377),(1210,2150098843603384418182525842767876),(1217,188023401275474),(1218,76473782579684604398510133),(1219,2892057),(1220,6936804533563372576901),(1221,210015244755006),(1222,6383316631413488566420),(1223,210015244410942),(1224,68009752131199995640807559),(1225,3023205),(1226,53332153073734),(1227,27716673606),(1228,18858303558),(1229,47833453633544),(1230,108313439240333),(1231,7121289988699581522068),(1232,869294245831483545),(1233,3383639),(1234,188571613446152),(1235,56630687875113),(1236,6912925737),(1237,3383607),(1238,2547993),(1239,34088417435668),(1240,3416445),(1241,3121505),(1242,4612235516962065317968),(1243,563017030879158364),(1244,563017030409396301),(1245,20871061512),(1246,421971238626495623837709520239032994414596),(1247,1071984270166614182),(1248,14093884496544566927422),(1249,391858252255797268),(1250,18858303570),(1251,23690469438),(1252,23019380798),(1253,22951944243),(1254,20804255797),(1255,1153061709319864540),(1256,3383679),(1257,3137917),(1258,3121521),(1259,38388006967749042118557776),(1260,11363464594523139842073),(1261,11363568183911840456729),(1262,9408708756992618053774),(1263,1148557009912430812),(1264,8707854093673433104436),(1265,1157564209166024768),(1266,1157562001754161216),(1267,1153060609405583580),(1268,106115691282594),(1269,1612349146651205702),(1270,1148557007965921468),(1271,136350247157824),(1272,4612172457769041362992),(1273,1148557009912299708),(1274,1157565308677881920),(1275,1157562001888608320),(1276,13540387581146570522690),(1277,1148557007965921461),(1278,1148553160883421371),(1279,3137889),(1280,25703489616),(1281,101715093651496),(1282,141295700901952),(1283,2941271),(1284,1400652473018236948),(1285,1603336998251692068),(1286,23690141778),(1287,436899747228958790),(1288,2892097),(1289,21542740048),(1290,1391648023146627120),(1291,101709120864280),(1292,1720563082667606103),(1293,9445872513898734166197),(1294,1153061709319864508),(1295,15089914069593136472110),(1296,210015244730433),(1297,3137857),(1298,1148557008301686972),(1299,35738289045542),(1300,1540401502701559815),(1301,84122639171612),(1302,1112492474403037332),(1303,869296994543542434),(1304,484580867991042345405566264820243863289892),(1305,136354408882380),(1306,136905774579798),(1307,1724940787072729168),(1308,3023207),(1309,136349710721076),(1310,170978420703280),(1311,1607847196626649136),(1312,27649646672),(1313,62128917241926),(1314,262470492037476332793191841836),(1315,846777897163399315),(1316,103366442524819),(1317,572025878327337020),(1318,9445881489759491457177),(1319,1153060609606778941),(1320,4169459609948045951024),(1321,1603336997244919844),(1322,9408979015306290380975),(1323,77380587498732848208527522),(1324,175934678769712),(1325,436893148682633264),(1326,9076843046387410083975),(1327,3416373),(1328,8117553784115428565140),(1329,1148557009912398008),(1330,9445854497302006636713),(1331,1044936279962443912),(1332,1153060605445120093),(1333,3383655),(1334,572019281996030039),(1335,210015244476478),(1336,9335052421375286984858),(1337,35738289143861),(1338,140204712927420),(1339,4686036006805437022256),(1340,9408965514403885097150),(1341,70126220762169645747732615),(1342,9445872513899069612189),(1343,8560158544446727987336),(1344,1720563082667417662),(1345,227057674674238),(1346,85838345315539249942134796),(1347,69826370846770),(1348,27716370470),(1349,37783433305389451108917273),(1350,3121509),(1351,1391681012522254396),(1352,14020097521897922011165),(1353,62870636653085369849487502),(1354,1333091880732508185),(1355,193520556802065),(1356,1261037034399662085),(1357,10920927384338228887560),(1358,3726512548007251353608),(1359,123323420671532150286983234),(1360,210562987032656),(1361,2271904730338006202848682145497134),(1362,172882053839387668386208036979474164097087),(1363,3449175),(1364,9445881489759759958192),(1365,3449161),(1366,53331683213320),(1367,436899746759098376),(1368,53331683229704),(1369,9445881522749001547998),(1370,20771479616327491572077834781940203566),(1371,28789907476),(1372,53331683065894),(1373,56630687506440),(1374,2398355985748044693540),(1375,27649777761),(1376,9298203974172413624516),(1377,76171071437359852419358856),(1378,109408991060055),(1379,14020088513050473963612),(1380,636377653311096785366513262761),(1381,1139514621721690274),(1382,77682818845547915690410132),(1383,3023145),(1384,115461875466333),(1385,1711436585125765173),(1386,28790497360),(1387,1878069772278267964),(1388,563017030140919868),(1389,4612235510914415722556),(1390,2892087),(1391,14020088513050473570349),(1392,169328817643556),(1393,940942028867029695485570416676),(1394,3023129),(1395,1044961022799282309),(1396,175930383802416),(1397,9335097462319832735908),(1398,170428463489062),(1399,572024229395660862),(1400,2810167),(1401,1711437685778513980),(1402,23623245921),(1403,4612172460519632535612),(1404,194068164886588),(1405,517249969098023311461261407400700556984364),(1406,188572754477136),(1407,2398355985748044693524),(1408,193521630584924),(1409,23019135068),(1410,9445602261634255175837),(1411,7084252354570109820981),(1412,869298644079460514),(1413,4612235516959917588540),(1414,1148555905367113890),(1415,20804182054),(1416,4686022496006555140144),(1417,117661570228391),(1418,23018749990),(1419,56630687735846),(1420,4686022496006420422697),(1421,1585329198691262513),(1422,27716673574),(1423,193521630584849),(1424,188022327394355),(1425,8560320698774472663204),(1426,1860047126156468294),(1427,14020088513050473668653),(1428,175933739245628),(1429,114852565098909483380736049),(1430,2695465),(1431,2951794330158475034632),(1432,633883637795502616463772221585),(1433,139654687866966),(1434,18790817817),(1435,9445602264933595545757),(1436,1787965337157812228),(1437,9445602263833211363488),(1438,16711024736),(1439,8191210155471317213334),(1440,153934379556881),(1441,1477219165248233497),(1442,14020088513049064480837),(1443,27649187865),(1444,8117414157133615890579),(1445,1860055372158091323),(1446,138555176222816),(1447,63474551769304308966083993069517905969),(1448,1477242806694625288),(1449,12101573072442370629657),(1450,8117414171977224265868),(1451,436899746759081992),(1452,1477242806694625348),(1453,13209264933140576059430),(1454,1603349094557589572),(1455,1661854653530554376),(1456,851279847053607069),(1457,756658069148213257),(1458,3023201),(1459,1589832798117167152),(1460,4169450602750603296816),(1461,508960090381402120),(1462,1157565308677881968),(1463,1157562001888608368),(1464,1130506872711053460),(1465,1148538865957093533),(1466,153940822007828),(1467,2531609),(1468,2924873),(1469,1441220604597764125),(1470,828761849185280148),(1471,292766964349345812),(1472,125358017388679),(1473,633902376256405123706014400657),(1474,2695449),(1475,180871340654600),(1476,27717001281),(1477,66497856775238581375606917),(1478,154485746286640),(1479,92368640614409),(1480,4169401048307872243732),(1481,154487894016080),(1482,3579082725447514095624),(1483,19931537416),(1484,391858252256002086),(1485,1148522920823586978),(1486,7121298999747529801873),(1487,2629913),(1488,21542150164),(1489,292768063860973588),(1490,9445881522749001547966),(1491,1477242804882251784),(1492,117661570228358),(1493,13024392226159095652360),(1494,9408839390520346411162),(1495,119688342123810798424244268),(1496,1265540635704983572),(1497,7674638264415596716168),(1498,1955580071587468181512),(1499,153933305774085),(1500,153935184863237),(1501,95668787273862),(1502,7748497031952146794153035915075636),(1503,188022327394323),(1504,1121523316177813670),(1505,66497856833787026402869393),(1506,631419243840446821342454792354),(1507,76473302878739515617616004),(1508,262472305979671133941301526556),(1509,69826371051585),(1510,9445602263833815302289),(1511,869298643609600157),(1512,9445881521099733999806),(1513,360326454774497288),(1514,508966136084504593),(1515,3984951637364395507720),(1516,66497856833789775383339156),(1517,626466576952146184164456439976),(1518,1720444884831576111),(1519,34156213174254881468710950),(1520,1855545176266244144),(1521,3984951637365066670150),(1522,1607847196761096240),(1523,20805115966),(1524,828761849185206425),(1525,37782916814594527581405220),(1526,2924825),(1527,9076870067985173766183),(1528,13134568224771730079753),(1529,846777897163571353),(1530,9445602261634590720145),(1531,1477242806694608904),(1532,18790686727),(1533,9076843046387409543207),(1534,9224227824150620029085),(1535,1153060608667295932),(1536,1603389776018030628),(1537,626464157218722869561577939092),(1538,117655261208647),(1539,38388006967749041380261936),(1540,9445881518900173889726),(1541,633902377916805766566206816407),(1542,1022420481855627428),(1543,126045163959114853190877234),(1544,1477242804748034056),(1545,1022418282630906004),(1546,77380661420849018577494191),(1547,1067447680156934276),(1548,8449626707038779580580),(1549,1477224662806372369),(1550,7674638256168252801159),(1551,9298023808193663434908),(1552,8449437547608159715461),(1553,9445881521099733713007),(1554,572017630178164784),(1555,11806479219254303899693),(1556,1612349146651205670),(1557,130307430383781),(1558,1612345298226176038),(1559,864788446912512165),(1560,684626311486185496),(1561,77379554359465331444252834),(1562,130307430523045),(1563,1139516821281816738),(1564,74962477686172243348209766),(1565,8560320698772593418404),(1566,11806208970290171781141),(1567,1130533264211607716),(1568,77380587570812985120686244),(1569,77380587620352029118365877),(1570,9445881522749001416894),(1571,633901773084911518939671339176),(1572,869296994543485073),(1573,7121289990348714803263),(1574,13208440776058035019817),(1575,123314603042287727034376258),(1576,210015244632155),(1577,1139540462862303411),(1578,1711436584052072507),(1579,13577312605488041033805),(1580,1711436584052023325),(1581,1261023840260128773),(1582,9408965480865357799581),(1583,1441214007528095785),(1584,202317723689008),(1585,71939646596776409890603142),(1586,1116998822943662096),(1587,130307430326404),(1588,28991823952),(1589,9408965508355497582782),(1590,572025878663102526),(1591,1148557009039663292),(1592,20804255763),(1593,130307430523052),(1594,9408956492909435797708),(1595,20804427838),(1596,1153060607593251003),(1597,8191322747111268819079),(1598,1026918033095172228),(1599,887303695062114436),(1600,9408708777335999340706),(1601,9445872513899875115196),(1602,24763965520),(1603,188023401275411),(1604,1612345298024710185),(1605,9445881522749135503548),(1606,37783101282018770190213128),(1607,13208440776058035019846),(1608,10367579136663048814640),(1609,981897982156210240),(1610,6493974569610130817159),(1611,1720545490481061935),(1612,170427658084359),(1613,1144034165945630846),(1614,53199119357155448965939336),(1615,30528992813381748808515604),(1616,812187196989031197201966596121),(1617,136353871487108),(1618,633902074024950215651345022992),(1619,13134568224769045602309),(1620,25636626539),(1621,195720251220004),(1622,1139542110049312935),(1623,20804149295),(1624,1396143375564267558),(1625,114859759342597481028878381),(1626,14020088501504192159789),(1627,1603340847884836932),(1628,4612194980717128286268),(1629,119687567288490562035482690),(1630,77380587498732848476881044),(1631,77380587498735597255950484),(1632,120960709066900),(1633,1477224662940590105),(1634,14094897809210108289103),(1635,1612349146651205719),(1636,1441221708136063035),(1637,114861087508179586625601596),(1638,1477234009393643528),(1639,66498668558093459783843974),(1640,1026940575633997924),(1641,9297974246605583335548),(1642,1771072098453726330888),(1643,1396172513696170031),(1644,990910128676315293),(1645,170431214927879),(1646,14905446628855839596585),(1647,981902380337037398),(1648,176480140083262),(1649,2398355979150169522201),(1650,2398292928205630521352),(1651,53332488298521),(1652,9408947493957323702462),(1653,210560839303228),(1654,1108007568553853078),(1655,572024227247931452),(1656,8117535719683770228744),(1657,292768064666279956),(1658,1657386792661942317),(1659,1139547059999326365),(1660,154486752968712),(1661,15385147562958698979373),(1662,1477236207812411397),(1663,1139547059999424718),(1664,1333122117302255624),(1665,34087410802696),(1666,4612194980717128286244),(1667,210022760964218),(1668,13577312605487504162893),(1669,180333127974920),(1670,572025878663102524),(1671,1026940575633998021),(1672,2941239),(1673,197366498344998),(1674,1148554809748234424),(1675,1148557009912430780),(1676,216195324652494856),(1677,13577366650332836921392),(1678,53331682861064),(1679,123159329734855),(1680,193522435891229),(1681,103366442524835),(1682,1130504673687797908),(1683,18858385488),(1684,436893145997934600),(1685,4686036004055785635920),(1686,99515802632220),(1687,7121271974300132548756),(1688,1603343596529541197),(1689,119860593524848),(1690,35738289143858),(1691,67624327692348),(1692,1711436585126035547),(1693,463926292795244582),(1694,74357498236005667501834374),(1695,8523358256),(1696,77380661420849021262217422),(1697,20736843796),(1698,572024230268117084),(1699,210015244755054),(1700,53331682992153),(1701,66498484090639526938181777),(1702,62128916733960),(1703,6789217068525882196125),(1704,68916557090809215412502669),(1705,7674638264415596716172),(1706,110621361574187586971574311),(1707,9408961004756541432034),(1708,14020088513050138124341),(1709,563017030879158301),(1710,11438305440068146454534),(1711,4686036006805302992944),(1712,940942028867029691635065167925),(1713,22952239191),(1714,53332488675410),(1715,1603411766250586180),(1716,9408979023553499766974),(1717,7010550965915685666961),(1718,13577312604388260708369),(1719,4169450602750603173905),(1720,1612350795918622799),(1721,69217054412140212074381445),(1722,4169459609949858037808),(1723,1049447026616762533),(1724,37782916823603376103587876),(1725,563003285909987388),(1726,9335178527112722612397),(1727,562167573939998182885985502073618254250028),(1728,120960977502356),(1729,1661888742552027174),(1730,1153058409375654072),(1731,8707908164913420738729),(1732,27716673618),(1733,55616491367525793297211525),(1734,1121526065091354820),(1735,1121523316177797229),(1736,22952075351),(1737,140204712665245),(1738,1657421977235603564),(1739,1121527164602982497),(1740,1153058409308528824),(1741,1720444884227874895),(1742,846783026726225685025485504516),(1743,495452590436966470),(1744,633883637721724649017456173201),(1745,4686022496006420881488),(1746,77380661294719091550208157),(1747,1148557009912316094),(1748,58337681405932864185581713),(1749,15385327720139007500380),(1750,38387564200843728251985937),(1751,1477242804748099601),(1752,226504764604424),(1753,1616862093402554430),(1754,1477242804882317329),(1755,1603340847884836900),(1756,68725987041367),(1757,4612194984565418983484),(1758,563012082338471996),(1759,58337607600936672474448025),(1760,9224480049372071608498),(1761,153935184896025),(1762,23019380801),(1764,9445881505701805949078),(1765,1441214007528038445),(1766,9445881514501254799550),(1767,70126147096801536703266948),(1768,9445872506202152771741),(1769,9445872513898734166173),(1770,1153061708313141438),(1771,1139548160517439645),(1772,13503584176538181550119),(1773,9187347846801680384148),(1774,9408884439712303276198),(1775,140204377366732),(1776,210015244755009),(1777,77379554490089513994952861),(1778,130307430326444),(1779,9076838537839242788999),(1780,34156213174253781957345348),(1781,71637304344289428509073540),(1782,9408970018003512787175),(1783,18790686737),(1784,77380661420850670529659086),(1785,22951944259),(1786,169328817643540),(1787,549711271537550547573542109319),(1788,68010194790009567702106260),(1789,9445881507354093682848),(1790,8264956589474239512672),(1791,1040457421158785193),(1792,9335178524913699397813),(1793,66498484090639526938230929),(1794,170432825663541),(1795,138554371571901),(1796,2695489),(1797,13577312605486631624745),(1798,15680241429891399680048),(1799,15906668685),(1800,572017632325795902),(1801,15033639008),(1802,9445854497302006735029),(1803,1657454962584191024),(1804,1148557009039925468),(1805,140204713017569),(1806,238057085739056),(1807,7010555477762455486575),(1808,1044961022799282325),(1809,1441220604597878837),(1810,188037292810278),(1811,139654017433777),(1812,131406002446470),(1813,74357498236005668575559814),(1814,314468809833471633322033012780),(1815,887308094182588581),(1816,981897982155882520),(1817,14020088505352482988085),(1818,27716673598),(1819,124809335308436),(1820,77380587633858430155210914),(1821,121509860581488),(1822,8449626711987856973988),(1823,2150175605558518084890695901233196),(1824,16040902799),(1825,1720563082667417665),(1826,19931742246),(1827,270245118056013844),(1828,56631627538470),(1829,563017030140698653),(1830,9335097462319832539309),(1831,27490542469145),(1832,1657386790648406055),(1833,9445881521099733999809),(1834,126041880375618785197236244),(1835,4686022496006085288016),(1836,23623114829),(1837,107602515458931721138618404),(1838,1261030437329993745),(1839,227056064061522),(1840,950360688592978068),(1841,1720444885033427047),(1842,1657456062096048208),(1843,138003474841748),(1844,136900472651816),(1845,1657386792662081584),(1846,16643702808),(1847,16710811672),(1848,704536),(1849,1603340847750594637),(1850,16711024664),(1851,1116979029519540358),(1852,252559716987521837668862312452),(1853,8412679160296561352741),(1854,51177306242105847302383458256748167174),(1855,1148557009912447198),(1856,136905774579814),(1857,1008926177124515936),(1858,262470492037476332790507159556),(1859,14906410421716555104297),(1860,5608377720134768689176),(1861,11363649242107862130708),(1862,8560118009301034123397),(1863,8744747577974843482260),(1864,71939646596761015184359593),(1865,9445800424966601416864),(1866,990907379897245829),(1867,1477236208484065350),(1868,262474118076930293647676858374),(1869,1062975421308764293),(1870,117661570228361),(1871,10920927384338698674184),(1872,9076870068535266394247),(1873,62129319977047),(1874,14093884498193834369086),(1875,66498188942734347585355909),(1876,1153061708313141441),(1877,1612356293946564646),(1878,9408979019154983493822),(1879,14094924830807268581414),(1880,1333091880732491801),(1881,227056064061481),(1882,2150158270771006118245676999983148),(1883,1540401502702059582),(1884,10773132750418941878293),(1885,13577312588992816218159),(1886,1711436585125773371),(1887,1657385143260504144),(1888,13577312604387119996945),(1889,1387176309222187044),(1890,7305658333200229924999),(1891,210015244230715),(1892,14610330271413866733609),(1893,1711436585126035507),(1894,7121289988698641997972),(1895,11806335077677747380245),(1896,7464832944337904382840132212473897),(1897,7121298999747529670705),(1898,981897982156111924),(1899,13577312604387119996969),(1900,14905446628856175214636),(1901,626473226154834526316784754836),(1902,1135026966690889852),(1903,631425893006340754539971584148),(1904,77078356079875580388155545),(1905,9445881518900173889758),(1906,106113677393948),(1907,77078355922229801415622816),(1908,869299743322611874),(1909,981897982156013608),(1910,14905446628856040955950),(1911,114859316620739711664037924),(1912,1153061708313116847),(1913,1153061707239112815),(1914,15053110678729783885870),(1915,13134644792563807584292),(1916,344402312522002174164126464620489035808901),(1917,6494042131851214160008),(1918,783720904035377307),(1919,626464157218677832465591206033),(1920,14315123785353289572356),(1921,1612420065151197254),(1922,7305698876042572267655),(1923,9445872506202152607909),(1924,1603372184301772898),(1925,77380587633858429484122274),(1926,11363649248705133297709),(1927,10847144917140509089798),(1928,36557684854659762982692931045606793364),(1929,633901772974109457857230741666),(1930,14093884496544566591535),(1931,14093884491596093481022),(1932,11363685274753373192237),(1933,13577375657532561162287),(1934,1477231810236170308),(1935,7121294490099581730973),(1936,616568497025439369822693802118),(1937,628947897455209185316324098214),(1938,4169459609949857775633),(1939,1477242806694223877),(1940,1544804498760589350),(1941,574468863360720706075104714918),(1942,1153058409308160169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fa6e3c1c30dc9 0x42c4914f2f80de 0x11cc2314f318212 0x200a231c36b1312) (w 0x3172239c4a10946 0x1fc262ec245161a 0x14e44014f33964a 0x1a6422c85629e6b)) (q (w 0x19c4361853b1056 0x3ce62a081349e6f 0x3cee23884011b61 0xf3a79ec5e70489) (w 0x2d745634f3f8312 0x16bc3058d5696bb 0x160c22e85ee9e83 0x3dc5b082f89e87))) (q (q (w 0x3d163ba87fc81ef 0x17b62d185ed1a2d 0x345e0f882b30449 0x16ea7a3ca07198d) (w 0x3c6a7a4c4990b9e 0x1b045324f1b97ba 0x6fc1224f4b8c96 0x3d3617982f9059e)) (q (w 0xf43744f4f96c2 0x1b244b247c78f8e 0x7a42c84f5191fa 0x175455a45918bee) (w 0x3d4e52e8f20956b 0x1fd40378aab1821 0x3d5e13c86a89eab 0x11b6312846d0c39)))) (q (q (q (w 0xaa45c6cb8d0239 0xa641d74f5980de 0x2b7656e8b009eb7 0x15247aec60f0d7d) (w 0x18ec3238b731006 0x33e667c811c9ebf 0x26927b0c7890855 0x14dc4014f6380ca)) (q (w 0xb3c12245378a66 0x3d9e032811a9ecb 0x323a7b4c5f10955 0x102c6cf4f6b880a) (w 0x5bc72086be9edb 0x70c61d82269edf 0x3dc62038e849877 0x3c227b9c6370b09))) (q (q (w 0x28441d84f098f9e 0x36cc6144a118aae 0x36ce0d38db69853 0x3ad27a3cf471305) (w 0x9f40fd4eb5870a 0x3dde0ee83009eeb 0x17cc2028b251b61 0xe4e13b83929ef3)) (q (w 0x260a7bdc9cd0602 0x363a57ec49915fa 0x11d26c7c61b07da 0x20ec20289830c4e) (w 0x127c2ab44758be6 0x2cfe1cf8b3e9efb 0x171e03782a90b8d 0x198a7bfc1310291))))) (q (q (q (q (w 0x19347904f818b62 0x3da61ff8f689e43 0x18927c1c2a9075d 0xacc1224f858fee) (w 0x284c7c14f878572 0xa841d84f89893e 0xe141c487b29f17 0x3e3e5d485a89f1b)) (q (w 0x3b627c8c2a91ad9 0xe845d24ed9870a 0x2aca7c9c6510c16 0x1e846cb4f958c12) (w 0x3e661b3869c9f2f 0xf4a7cdcc850c35 0x5dc5828ee99dd2 0x341e683820e9f3b))) (q (q (w 0x3c4c774cee907b1 0x60c7744f138306 0x26f60d689bc9dd3 0x295a58acb15099d) (w 0x17347c24f9f84fe 0x1dee3bd83969f43 0x1c45a84fa38d72 0x1adc2428c449f4b)) (q (w 0x38a469e4fa78ce2 0x3ea64f483d49c53 0xffc7d5c1dd1781 0x3ebe2f8820e9f5b) (w 0x9127d8c9bd05c1 0x13dc4014fb3815a 0x30dc50e89ed08c2 0x31147568fa70c16)))) (q (q (q (w 0x3ede2fd8a449f6b 0x2f1e2c08bc70b09 0x8aa7dcc0550b49 0x3ab2533ca67145e) (w 0x182c2d04ead8c16 0x3ef679185a49f77 0x30dc1b883971d59 0x3efe5bb82e29d5b)) (q (w 0x194412282391f75 0x4c404c88029f77 0x74a7e0c14b02a2 0x27443534fc3800e) (w 0x3f1e0ee8f689f8b 0x3f125cdc39f1735 0x9ac0a34fc58be2 0x18f43328d069f93))) (q (q (w 0x3f2e3098ba49a0f 0x3bb25f2cbe51b6d 0x19d479e4fcd8dd2 0x179429786989e7b) (w 0x17cc6cb885a9f9f 0x18f42214fd18be2 0x365c47144438d32 0x1cc6944fd38be2)) (q (w 0x1a747c983669fab 0x3f6622c882a9faf 0xd9c34e8f3d0d41 0x3f2e7d38fca9e7b) (w 0x3f527eccfd90d31 0x173476b4fd58932 0x293e3328a4e9fb7 0x3c1e2f38f070dc9)))))) (q (q (q (q (q (w 0x1704630855912b5 0x2f044b245598b7e 0x20641ff840503ba 0x3b5a2e0c2a51722) (w 0x17e45f049939326 0x2f1a5c8c48f08e2 0xa647764be187da 0x2cb65968bf698c3)) (q (w 0x22a2293c5271e79 0x6a416e48a98bea 0x3d607a8b8a9fbb 0x2e2e0a5810b1ced) (w 0xb141c58a1505bd 0x2b41478f8e942b 0xd463f40b18162 0x2eb62a48bac98ff))) (q (q (w 0x1f92729c6cb1ca5 0x2d8462e47e5849e 0x1496183852498bb 0x3d320d1c1a31e9d) (w 0x1b2c0c84d239a46 0x37de0068df68323 0x2ad2231c30708c5 0x16f421f4ab58b7a)) (q (w 0x22a62df88a8887f 0x3572058c2870161 0x123c79d4d5d8006 0x3c460bb8f109e77) (w 0x3be27a6c6411ebd 0x32ac5184ef98012 0x3d3e1bc8a469463 0x15fc667800718cd)))) (q (q (q (w 0x190434f86470992 0x41417c852d05e6 0x22844524f5f86f2 0x14961b685249143) (w 0xa2a452c43d1bed 0x5dc23140e981d2 0x118e3688f128517 0x3be26fbc3a11e99)) (q (w 0x295471c4ef982ea 0x11dc2cf4f13988a 0x3e3e70e87c49e9b 0x200a7efc06f023d) (w 0x14d479a4fe18c1e 0x21e04384529e6b 0x2872229cd110b25 0x19447ca45939906))) (q (q (w 0x3446544870a9907 0x1d02271c4e30c0d 0x397c4b04f958712 0x3f961b282409fc7) (w 0x3bc2596cb2d0419 0x3bc645a8c5d1bbe 0x3d762a483a11eb9 0x15ac2d586091aad)) (q (w 0x326c30687e69fcf 0x3fa625085628fcf 0x1d727f5c5fb1849 0x3aac4e04fed8fee) (w 0x3fbe71a876a9383 0x268c3878a290239 0x1dac3b78ff19356 0xa8414c87409fe7))))) (q (q (q (q (w 0x3fde5658d229feb 0x9127fcc2791cf1 0x1a7263ccacb18f2 0xce43f24ffb8c7a) (w 0x1f14171859b12a2 0xa5452f87cd0f12 0x335438687110e2a 0x166e03981af023e)) (q (w 0x263c3538cc51549 0x1f144128e591952 0x23821f0c3e10c52 0x6bc5da47e589ce) (w 0x4625dac073154b 0x350c17049c5938a 0x1cfa164c2c9198b 0x27127f5c3871fd6))) (q (q (w 0xd147f549c58962 0x12dc3ab43398672 0x26664cc81188eaf 0x395219ccc610671) (w 0x6bc66a4c6194be 0x25ec4ac82a500e6 0x3f542cd89529cab 0xce41c383aa8b37)) (q (w 0x3fae273893c870f 0x139c4634ffd92aa 0x19c43608fd69fff 0x400e2738856a003) (w 0x25da685c3ff1a15 0x14a477550059faa 0x32143114eeb8a32 0x1264804c5f1200f)))) (q (q (q (w 0x2c02805cd97054a 0x23aa806c7c50a02 0x139c47c500f9faa 0x404e4c38118a023) (w 0x27b26e8c52d1ba1 0x132c27650159d5a 0x295a80cc54d202f 0x273a52bc3d5056a)) (q (w 0xfd240dc6711036 0x245c422501b889a 0x10e62378438922f 0x407628c85291c61) (w 0x407e044810302a1 0x2a40b784790189 0x17941fb8586a043 0x94c1248624a047))) (q (q (w 0xf4c7cf83d884a7 0x3a3413281da9f3f 0x2bd44bb41db844a 0x33fe28c8cfea04b) (w 0x25da13fc27f0489 0x17c450c50278932 0x1ee425589a313a2 0x40a64ca855507fe)) (q (w 0xce61c383391f15 0x12641f043878dd2 0x1f142678555095e 0x1c2c38a89a31f17) (w 0x40b624a861aa057 0x1c427c2cf850e21 0x3f7c037849d1ec2 0xc543678f2c9ec3))))))) (q (q (q (q (q (q (w 0x146429480169fbf 0x3be603f8ef8a05f 0x40c62b581c915cd 0x40ce31e81a51c71) (w 0x38e48198f231119 0xd2c39f488d8706 0x12543c84f238676 0x40b23c8c5d107de)) (q (w 0x40b662884310ba2 0x40ce19f83510e7d 0x6d448983f314a5 0x12bc698879294a7) (w 0x11c4698c4cf112e 0x11541fe50359346 0x1b0c29d8f1287fb 0x40a2789c6710ca2))) (q (q (w 0x148478950298932 0x40e62588e78a06f 0x134c58e8fc71431 0x40ee1ce8fa69f8f) (w 0x24125a4c0f11691 0xe4481c503d89ce 0x268c71a8b1d099e 0x14c27e503987ba)) (q (w 0x3da450c503f80ae 0x77448285af09a6 0x268c4e883011c0a 0xb1408c870b1356) (w 0x22d4789897e9ed3 0x410629084e71e27 0x251a800c52d2001 0x46438a87c5204a)))) (q (q (q (w 0x168a812cf692082 0x3e9c2a08e831232 0x24664a586c11b4e 0xd1417182490761) (w 0x7b40008896a087 0x61ee873b0e4e 0x410c0008af512cd 0xe1416283010b16)) (q (w 0x193448c89cd0712 0x7b64e68383058a 0x268c3b987c5204a 0x1c4c38a8a5f1356) (w 0x7f408c870d0e16 0x3f5a812cf692082 0x2bd44814fd78a5a 0x23e408c87150f8a))) (q (q (w 0x3da67b49041204a 0x3f1e4d189d11f8d 0x40963b088250d55 0x5b2820c3151e59) (w 0x11ec23c82911dfa 0x255448990389dfb 0x2c7426985ad008a 0x1c2c52f89a31f8e)) (q (w 0x7f42c581190e1a 0xe0c4d75045858a 0x194480a8cff1f4e 0x22d48228a0512fe) (w 0x19fc7b483a51fbe 0x1f1457a88ea9ed3 0x139c47081190e2a 0x1bc27b4cf6911da))))) (q (q (q (q (w 0x234c3af90458e26 0x14847028f12a08f 0x40144a35047a08e 0x411e4698905208e) (w 0x273470283831231 0x1c343858a5f1356 0x231c3788919858a 0x16ac2cd50498c9a)) (q (w 0x170472a459b8cfe 0x166c3318a6316de 0x297c326867f03da 0x1c4c3b989a30e1a) (w 0x26ac70287150f8a 0x139c82481190e16 0x7b67b4831b208e 0xffc5e08e8b11f5))) (q (q (w 0x1e241808b5303ba 0x1c2c3888a5f1356 0x240c16286f10e1a 0x139c0f688c111f2) (w 0x3ec20f6cf69208e 0xf741c784cf0962 0x166e162830103c2 0x28144bf86511f69)) (q (w 0x268c4e683830b36 0x1c343858a5f1356 0x22d44b583a50cfe 0x7b47b488d30232) (w 0x40e22e0c4e70b37 0x16ac02288c914a6 0x268c7e38b1d09a6 0x1c343858a5f0f9a)))) (q (q (q (w 0x2c02529c58b0232 0x395608c8987930e 0x235c80a850111a2 0x294e44588c714a6) (w 0x2ea4214800717c1 0x2f042d083ff0902 0x193449e856b0b56 0x3ec644b873a97c3)) (q (w 0xc940d481ad129e 0xffc16f82e11782 0xc040ee827709a6 0x26ac4d18e8b139a) (w 0x1bc4386870b14be 0xb147b483dd14a6 0x7b62e0859b03da 0x22fc273900f11c1))) (q (q (w 0x7b67b481ed11da 0xe7480a8fa72039 0x1ba43938d5c8b37 0x7b443145c18e76) (w 0xcdc1a3891694a7 0x3da63b08e04922f 0x1ea47214fb5904a 0x4076702900f8ebe)) (q (w 0x1f044308af510ad 0x2134427901d1046 0x40760f68a5309ce 0x69c34e84c30b09) (w 0x341c16f82e1066e 0x3a2c42c856b0b56 0x18b41f98c9ea08f 0x1d2c4d184cf206a)))))) (q (q (q (q (q (w 0xb141ee87510fa2 0x411c42e8861035e 0xb143678fdf1096 0x2c0468485e2993f) (w 0x2184628849908e2 0x19fc42c8d970be2 0x1d443fb874b07ba 0x212c82387530f82)) (q (w 0x215c80e86cf1fbe 0x21341628a5309ce 0x139c42b8c9f03da 0x7b4529901d109a) (w 0x173478384428bc7 0x1264580861b0a02 0x16ac6cb85f110c2 0x1f0474588590ad6))) (q (q (w 0x208441187550fee 0x1b3c42585e3104a 0x2134162901d1fbe 0x7b452984e710ae) (w 0x178e2968f988887 0x1f042aa849910c1 0x213c48b82df0ea6 0x1b04338884d058a)) (q (w 0x139c42b844310ce 0x1eea64fc1ed14a6 0x3f9c2a7885918c2 0x218471885cd0932) (w 0x140428c85290d36 0x3f7c80a8ead1096 0x219c33886c1193e 0x294c27388570886)))) (q (q (q (w 0x7b60f6884d1092 0x168424080111751 0x132411c83f70b4a 0x18d431f86750ce6) (w 0x110e29085ad0ad6 0xf92529c0df1105 0xfdc2228011002a 0xfa42644c9f87f6)) (q (w 0x440058d0f002a 0x18c1c34d09888a 0x22da031c0d901c2 0xfb471b4d0f82ea) (w 0x10ac1f78f709f33 0x11bc3014f71885a 0x180e2698a19112e 0x40764d187cd1a61))) (q (q (w 0x266a823c76b0eda 0x110a824c065080e 0x63434e88b70bce 0x12543f5444392da) (w 0x12b425787930992 0x3e7a3f5c4cf112e 0x9ec4c7496d831a 0x180e3018a19099e)) (q (w 0x38143b08825201d 0x412e4768905201f 0x65e0d781a9032d 0x14b41b986d10885) (w 0x40e402284d28353 0x405a221c9a3163a 0x25b20d4c4cb0352 0xc7c80b83730da2))))) (q (q (q (q (w 0x22d4441852d0352 0x7b406f904b01aa 0x101c1c341a991da 0x2e5c1064387a08e) (w 0x30f661e820c92db 0x1c4438987310ee6 0x6bc5f05039823a 0x231c54a820d03ba)) (q (w 0x23441c388c897c3 0x40e21c3c3df1182 0x1dcc1f08063054a 0x32a459a87130e2a) (w 0x12bc26983df13a2 0x34c2031c9a3099e 0x23ec29687eb16f2 0xe1c03188711206))) (q (q (w 0x36407080df01aa 0x286423783df1952 0x365c4d184d313a2 0x268c2c58a190be2) (w 0x2d243e3406393a2 0x250419b8eed203e 0x3bfc1378a7302ea 0x3547ac883702ea)) (q (w 0x227c1ee80d901c2 0xe2c06f88770a5a 0x2f821c3cfdf11f2 0xa943ae87310f12) (w 0xf7e46380731c0a 0x3a3c4f48a571339 0xdcc44f8ee502a2 0x1a7431f84c910ee)))) (q (q (q (w 0x23e44f283731ba2 0x35433f84cb07be 0xe1c06f88770a5a 0x139c4a281ed0352) (w 0x110c55f43878352 0x3e2a1efc58b03fa 0x240c7028dc50ec2 0x3f7c070858b07be)) (q (w 0x26f4764820c87bf 0x1eac4e48761071e 0xf8620387eb1672 0x1e0c0398b531e76) (w 0x18c460852d0e56 0x35447f88711206 0xf7406c80e101be 0x2d4a031c3df201e))) (q (q (w 0xf74395878307c2 0x2cd21f0c0731e76 0xf844d187eb170a 0x1cc79d887d07ba) (w 0x16ac43c43e190da 0x1ee43e68fc7206a 0xf842808b010f76 0x22da1f0c3dd10fa)) (q (w 0x3f1c2d587c782ee 0x14b452083730d9e 0x37c06a849907c2 0x18c1ef80d901c2) (w 0x268c4e8860280c7 0xf84385811c87c3 0x162c03188d100e6 0xe1c1ef83dd01c2)))))))) (q (q (q (q (q (q (q (w 0x12031c1ed0352 0x133c20384b11e4e 0x1ee44d188db132a 0x12642aa87bd1556) (w 0x40d47e98a18870f 0x27444d188db11ce 0x139c1c388e087bf 0x1ee43e683de870f)) (q (w 0x37424c85550f76 0x23ac27388e1070e 0x18e03181ed0352 0x21da0d4c52d1e25) (w 0xe1e443886b206e 0x65e1ee82c5032d 0x18c1c381a9128d 0x3f5a0d4c1ed01be))) (q (q (w 0x40640d443878ce2 0x1dd439a8c3c8353 0x1cc24c82a518d2 0xe0c77e84a487bf) (w 0x3bb405e8a730122 0x9bc159819903e2 0x5d477f80a7046a 0x19403786e91086)) (q (w 0x249c4b988bd00ba 0xe246e580008c07 0x1dcc4e68301070a 0x1c2c38989ab1346) (w 0x25cc2c58603023a 0x24240fe897b058a 0x629684e71fbe 0x11942d587e71e79)))) (q (q (q (w 0x3fec0a888b70ce6 0xdcc0bb8dd10d3a 0x193433f89f71212 0x235c1ef852d117a) (w 0x364070897b0002 0x3540d484e71296 0x18c0f680df110e 0x21dc44f83868003)) (q (w 0x1ee473c8b1c8c07 0x29cc82485550712 0x1f9e338869d066e 0x1fae30485491cfd) (w 0x405443883df0fcd 0x21ac4408499205e 0x36407080df0b16 0xf7c44547e787ba))) (q (q (w 0x69444988b11e42 0x364c1c3800f0342 0x1b0430184cb0fce 0x43f580df09ce) (w 0x3b52000c1a903da 0x447641a98a52 0x2e942f88f9a8c07 0x278471c85cd0fcf)) (q (w 0x23c4338888f0cfe 0x14640d4486b8932 0x1fac7c988eb10d6 0x238447886c10ca2) (w 0x18c000860309ce 0xd401780be80c7 0x18624e80608353 0x392301c4af099d))))) (q (q (q (q (w 0x17645d740e58d02 0x3b2424a86250c46 0x12c426745d98f26 0x224e0ba8efe90d7) (w 0x39642aa87091975 0x2de6031886293c3 0x213a5c2c40709a5 0x2ebe4338fdf201e)) (q (w 0x1a7445b85ab1a0d 0x1b3c296817706e6 0x1ab41c785d897c3 0x30f642c8fd118a2) (w 0x40b411f85fb2065 0x1efc3aa87f7187a 0x1ba459c85550f8a 0x126442e86810dda))) (q (q (w 0x2c7261ec0e3058a 0x2f844228c3d03c2 0x268c4e8847110d6 0x215c430900f109e) (w 0x212c52080d509ce 0x215c24c8867175e 0x21340f6886109ce 0x2bb25d7cb7900c6)) (q (w 0x29125f0c39103be 0x1b142cd4c3d8a16 0x233a2cdc6511092 0x3ec2628c499054a) (w 0xec41c283890542 0x1ee43ba89a30756 0x211407185550f8a 0x212434089172002)))) (q (q (q (w 0x1264426867110ba 0x7b4273885710c2 0x18c5bc8baf0d82 0x7b42cd884e83db) (w 0x251a031c063175e 0x28405f41ed89d2 0x36c07186e88b37 0xb1411f40dba066)) (q (w 0x219c18b8908922f 0x3ab481d8c8a96f3 0x6e25d7c8b50ca2 0x2ddc6fa4cbb8042) (w 0x37c7234d078232 0xb7a73fc2c51b97 0x1c2c52f89a31396 0x26942694ead8e1a))) (q (q (w 0x3ab67568118934b 0x396a74bc4931d2d 0xbc272dc4ad0c5a 0x192276ac307037e) (w 0xc547c04ee5896a 0xe7e1cf82d49dfb 0x192426480cb05a9 0x19c41d08e388197)) (q (w 0x3c4e06f8bb49dff 0x47a793d0450ea5 0x1c3408e4f3d9f7e 0x374e2968dd29f17) (w 0x372a10bc2170855 0x114a6e5c2c5068e 0x114e5cc83010c5a 0x1a6a7dfc2bd1085)))))) (q (q (q (q (q (w 0x376c17c86411856 0xc2c6238529098a 0x326406d4c2b86da 0x3f460f18c2c81b7) (w 0x85a4cfc0ff133d 0x38d43854fd3880a 0x15da7ebc073023a 0x3a0a800c1b107e6)) (q (w 0x1eca80cc5190a52 0x17c425e47b38596 0x5b40668134897b 0x10542d440cd82de) (w 0x3a12817c60d03ea 0x321c6b88e85895e 0xe0c77950379306 0x389c2d04ef3964a))) (q (q (w 0x28244e6503987aa 0x41167c98c789413 0x246606f89190231 0xbfa5d8cbb10de1) (w 0x3f5c46350479c5a 0x13147ae8ff6a097 0x227c48c88e1061e 0x3e9c1c1904b0ce2)) (q (w 0x14b443b88f90c96 0x37c08f4919a032 0x111622283e8a033 0x26ac4d183ff1d6d) (w 0x4740ee870b0956 0x17c46cf504b9a06 0x14e029816ea09b 0x155a827cf231d0d)))) (q (q (q (w 0x414e24990518a16 0xa561c48295075d 0x99c014504fa09e 0x35c59c42678186) (w 0x20ec3148474a0ab 0x415e07f84c89077 0x5446eb863f0ec5 0x14b407c81871166)) (q (w 0x2dc46eb476386e6 0xf340a888b30d7a 0x3b621e6cf5f020a 0x22ce1d883ab0542) (w 0x3b7a5b8c49720a1 0x54276fc52d020a 0x144a6a8c7671aa2 0x1dc09347438e86))) (q (q (w 0x1ac1f98bf6a0a3 0x3b6e2968edaa0b3 0x268c6f990592069 0x316a654c9d11952) (w 0x102c4f54c5b80ce 0x14b41e6505b8bea 0xa6c1d843cd86e6 0xb3c6d4505d8696)) (q (w 0x16242b585b6a0bf 0xfb42e681a70b0e 0x1c460d8625041a 0x1b743bc4c1b854e) (w 0x418e2498430a0c3 0x3d6a072c02301c9 0x22cc7918f5b8712 0x34c2833c78f20cb))))) (q (q (q (q (w 0x28342aa4d318802 0x16fc663895a941b 0x16f42df8ebea0d3 0x1cf413c86049d7f) (w 0x9e68348cc7185a 0xfd2302cf231165 0x41a62158427003e 0x1d437e8bbf0dc1)) (q (w 0x1c14213842b003e 0x419a03ac681080a 0x36437646fd96e2 0x108c269470581c2) (w 0x41414544238aaa 0x108e211811c8517 0x1602835c06310b5 0x129422ac45908aa))) (q (q (w 0x2d0e2028b42a0db 0x3c8a837c6e91e45 0x12d45b9507190a2 0x41ce63b898296e7) (w 0x336e76c8cdb0dd1 0x33f283ac1070f85 0x942144cfd80d2 0x4644288604804b)) (q (w 0x274478b858e8c0b 0x364278bc5f314d6 0x21445db50779346 0x2ede39287290dc2) (w 0x27a423f848302d9 0x72e00381cb1a7a 0x5b2036c2a700d9 0xe0c2d48487090a)))) (q (q (q (w 0xc0417f813503ba 0xb0c32282d1059e 0xaf45ce447f8c76 0x167c58985a0973b) (w 0x34c669884d29627 0xdb465f80391c01 0x40e201cc5210da2 0x2cee59d902f0732)) (q (w 0x3a6a65fc49d17a5 0xa0c1134e0183a2 0x40e61498b7e9d37 0x25da83cc83b1205) (w 0x23f283dc9611076 0x264c6db5079a0f2 0x41f606f89989327 0x1f1e29683730f8d))) (q (q (w 0x3f5258bc1e3162d 0x1b9c3a2507f87be 0x2182841c2ad2103 0x139c431508594da) (w 0x234a844c4e9210f 0x20ec4bf508b89ce 0x423e27388eca11b 0x424620289a711a5)) (q (w 0x10144638a4311a1 0x390a521c405134e 0x257a721cdc513a2 0x216c6a6c0731a9a) (w 0x232c49f896109d6 0x37146b14a439486 0x1c2c30246c78d8e 0x13a443150938ed6))))))) (q (q (q (q (q (q (w 0x42468488960a12b 0x424284bc9a912c1 0x2882521ca4309ce 0x1dd44e883ab149e) (w 0x293e1c587c50f72 0x13d2815d02b0239 0x10fc25881290a0a 0x416476b8b390d4a)) (q (w 0x1fdc39d83af170a 0xcec3ba89a31556 0x1ef43df85fb0696 0x401c62887c50f72) (w 0xa945c884990aaa 0x126452785548253 0x255409488830a5a 0x13d64bb892112d6))) (q (q (w 0x1a96338900909c9 0x3bfc1d785010429 0x85645a86a50706 0xa9410a84f512fd) (w 0x40d210ac9770932 0x13d63dd87b90f9a 0x293e2aa8fc70f71 0x40264bb8eff8932)) (q (w 0x24148048baf12fd 0x251c52185b9042a 0x11a4303421591a6 0x1d0434f87ef19fe) (w 0xd2c19d85cd04f6 0xec476b8e0b066e 0x1efc3ba87f7075e 0x19c4152896b0f8a)))) (q (q (q (w 0x12642c5855512fe 0x3b7c0b984ec975f 0x2ebc44150358996 0x19fc502897f206a) (w 0x40b25d7c8d3128e 0x17c443590590dda 0x268c4e88aab0fee 0x1ee43de87bf0b3e)) (q (w 0x33fc5808469082a 0xf4132869f0a02 0x25ac490892303ae 0x72a0ebc8d312aa) (w 0x146467f813502fa 0xb440eb8007199e 0xbe432086450c8e 0x28ec4cf8fe5145a))) (q (q (w 0xdb416b88b50612 0x15541f984f48397 0x218c0ebc073155a 0x1a8c36c83cd0396) (w 0x25544b58921175e 0x251c4bb849911a6 0x1e243e88ca88397 0x36a1e6c74b0ea2)) (q (w 0x3a2c3e2876117c2 0xb141e68af5047e 0x1a8c36c87631106 0x25dc4b58921128e) (w 0x36e4aa88ed00c6 0x133a1e6c34718a1 0x268c3e884f59cb6 0xcdc16e874b0ea2))))) (q (q (q (q (w 0x19c40d781731db6 0x255416280f90a5a 0x28144bf83cd1106 0x72c03188ed01b6) (w 0x290c33f89770b72 0x36e10a88d3128e 0x40aa0e5c38b12fd 0x15c4106421580e6)) (q (w 0x12641528bf71dae 0x1cc44ac897b079b 0xf322b8c7f70f12 0xf363fb87890e62) (w 0x168c34e85191a65 0x22c43f58f931596 0x1f142b88af50ce2 0x1cc08e87110e2a))) (q (q (w 0x15547c786a48ec7 0x21844338499054a 0x3baa352c0630ec6 0x206c82247638fd6) (w 0x222c46b87630fd7 0x290c06d80630d4a 0x252c48c87ea8d4b 0x18c352889f10ae)) (q (w 0x13ac1d28a4301b6 0x13ac03146a581b6 0x1ee23f5c8a10ec7 0x234424c85551c86) (w 0x217409488449117 0x854094c86110b2 0x13ac445821587ba 0x36c3f586a50b16)))) (q (q (q (w 0xe2c5c647eb9486 0xa9442b80731117 0x13ac48cc8c7128a 0x1a9606d86a50fd6) (w 0x24643f5c4eb01b5 0x36c35286c11296 0x15c4388811c9233 0x197c7af4215842a)) (q (w 0x85481588d68ae3 0x212c0948866842b 0x110c520412987ba 0x1cc0348b6311ae) (w 0x18c2b88129042a 0x13ac3608a430b16 0x4a606d86a51232 0x12643f581d7109d))) (q (q (w 0x23cc47d88ff1206 0x19fc36789f71182 0x1c2a0ebc12901b6 0xfcc200870d203a) (w 0x1cc67c8217023a 0x23fc481884f0932 0x30ac46088f311f6 0x36c0eb812900c6)) (q (w 0x75e06d84eb1486 0x278c47c8c2b0ec5 0x290c06d812903ae 0x2232094c4e701b7) (w 0x31e4749838317ce 0x1c2c59d89ab13a2 0x22d448286f113de 0x3fec031886311a6)))))) (q (q (q (q (q (w 0x75e34e863512fe 0x2ffc0eb83a50641 0x41c1758923144a 0x14842a680d501e6) (w 0xe419041d780c6 0x18c2dc80db03ae 0x19f201cc1291486 0x241419b81d7854a)) (q (w 0x1cc01c8bdb188e 0x1484521806310c6 0x4a44bb88d301b6 0x241201cc0db09d2) (w 0x218c03988631116 0x25dc4698905054a 0xe436886c312fe 0x36c27480db0252))) (q (q (w 0x19bc1c786aa8073 0x4a61f78a4481b7 0x8564b384991d7d 0x32aa352c1071841) (w 0xd5456c46ab8f9a 0x77c4ba47eb8a1a 0x1aa430b8d589117 0x1d2c3aa89d1102e)) (q (w 0x199c16282df142a 0x24662868cb8911b 0x36dc66381b31151 0x1e8c3d387cd0fba) (w 0x3af4314866909a2 0x176c20285cf0d0e 0xc024bac80b0f96 0xb1406c80e11116)))) (q (q (q (w 0xe440f48c2893c7 0x18d431d8bfc942b 0x290e29d8da4944b 0xe8a57acf450c41) (w 0xdc435043a3851a 0x206615388189677 0x24da5c6c4e7126d 0x9c41064baf89ba)) (q (w 0x2f6e0d780731536 0x1ab25f3c7cd196d 0x146c5b94c298bf2 0x30ae1aa8e7e96e7) (w 0x311e2eb85cf1cf9 0x31e608e801b0231 0x10360f5840d0de9 0x217e14d834d10bd))) (q (q (w 0x1c3c6388c790dd9 0x32a63b5876f1356 0x1a8434f86710db1 0x32ae0c980c48d43) (w 0x357c40e887f103d 0x173c2b38e630be6 0x19d41b0813290ff 0x8dc11e82c08267)) (q (w 0x331e1a98fdc996f 0x333e0e88c1315cd 0x4626d2c5030861 0x127460d4e4381aa) (w 0x125e24b8c569837 0x2ad262bc5ab0b09 0x31643448e5b8cd2 0x19ac72d4e938a1a))))) (q (q (q (q (w 0x360e6c18e6a9cb7 0x2b0a4bac56712e9 0xb145044ac3805e 0x268c4ed89829413) (w 0x464386870b14be 0x2c2469149db81be 0x80c4624ebf860e 0x39e27a2c8df1dd7)) (q (w 0x3e5c5e04f8f8046 0x22d211dc23b0342 0x1b047e54f9389d6 0x3e4c4244f978c96) (w 0x6840078e2a9f27 0x113478e4e2b834a 0x7ac20485949e3b 0x3f7624c88989f97))) (q (q (w 0x201644783091009 0x134a7f2c4df0f59 0x39942d4501d8802 0x12640d281a10c9a) (w 0x229c2e889232057 0x101420087f30f26 0x225c3e684af07fe 0x4c69884cf09a6)) (q (w 0x22ac44a800f0012 0x22ae4d18abe912b 0x3c01c8f211169 0x69626581a50342) (w 0x22d43e687f32055 0x69445c85cf0ae6 0xffc20283f3114e 0x133c26988950c5a)))) (q (q (q (w 0x2ea20d2c56f1156 0x3c11d8bc11fce 0x3a8c3db41a18342 0x2400981a10477) (w 0x69445184cb001e 0x3c00480131246 0x69684082aa8343 0xd04312861b04ea)) (q (w 0x6847f248958b9e 0x22d400780130012 0x1d263a482aa8343 0x248a451c2750c35) (w 0xe3c3f448a789be 0x3f962818d389157 0x297c3e685991225 0xa9466a4599836a))) (q (q (w 0x40ae51e82fe99ab 0x6860d084e7113d 0x248a81ac2a90761 0x3c00980090342) (w 0x1b2c0c18dfa8013 0x37ee16d8ef68343 0x3b6277bc03f0235 0x34d2822c8b3069a)) (q (w 0x15ca840c2c50692 0x1943d95091883e 0x47463c8c7105fe 0x18523d9c70f0eb6) (w 0x42662d2859f0512 0x3bf42d886cf1581 0x1f744128eaea137 0x2f3a757c75d0ec2))))))))) (q (q (q (q (q (q (q (q (w 0xccc1ec509d814e 0x23c0a3509f87a6 0xd4c0d98ec2a143 0x34b42644ec395be) (w 0xc02696c5010a1a 0x3a0c1618d2d15ba 0x298c68a86af0f36 0x167c84c8d8503ba)) (q (w 0xfac790864d0b5e 0xc3c1f483e707ca 0x110421a843b114e 0xe9c3d94add8012) (w 0x268c53590369a2b 0x428e2738e82a06f 0x428a852c5b11581 0x42a63ce90a794da))) (q (q (w 0x1edc2738ea31d05 0x10ec4538cdf15ba 0x2b760048441086a 0xd62721c9871c85) (w 0x2b1c34681ab0c3e 0x24a439887f7079a 0x126438687111362 0x14c409b811d0b9e)) (q (w 0x1e6c6968e431a12 0x34f42d587970072 0xb5c1f3876907d6 0x1f0c56e879500e6) (w 0x337c1f283e909d6 0x10ec2738e83114e 0x19340048441086a 0x14c64d487b686b3)))) (q (q (q (w 0x10ec4538cdf06b2 0x1e540048441086a 0x3634668435995ba 0x2f6256ec5cd0b9e) (w 0x2f66747858704c2 0x225260cc2591831 0x1ee44ba8353163e 0x260c3d389a30fee)) (q (w 0x1e5c74187b70932 0x1b2484d84e72082 0xf6c3b483eb0c96 0x10ec4538cdf07ca) (w 0x7f40048441086a 0x22561d283590f92 0x1edc32685af2131 0xfac44a879d214e))) (q (q (w 0x10ec4538cdf07ce 0x22560048441086a 0x18cc6db82d90d0d 0x3dac3ec87cd1362) (w 0xb662b385cf0cce 0x26c43fb85cb1ac1 0x2e643ac875d0f9a 0x167c16285f10602)) (q (w 0xf9c79085af03ba 0x110421d88a719be 0x1e5c2e783590f92 0xf9421a867f214a) (w 0x22543cc83eb0012 0x1edc72f89748b97 0x337c1ed864b0b96 0x1e5c220843b114e))))) (q (q (q (q (w 0xf9421a867f214a 0x1e641a483eb0012 0xf6e1ac87c9112a 0xb643db864d0b95) (w 0x42943cb83db0f3a 0x337c1f283eb0cfe 0x110421a843b114e 0xb661ac87c90012)) (q (w 0x3e04415850115f9 0x11d43ce86710d82 0x1d8c3db84e71d06 0x10ec4538cdf06b2) (w 0xf6e0048441086a 0x3e5c338823d0195 0x381429683830f3a 0x276c3b08017139a))) (q (q (w 0xc543cc84d10f56 0xfac27587c307b6 0x10143e483e907ca 0xb643cd87630f6e) (w 0x10ec4538cdf06b2 0xf6e0048441086a 0x1edc1ed864b2151 0x337c16c879b0ec6)) (q (w 0x110421a843b114e 0x337a16cc3590012 0x139c74188a71d46 0x2422084350876) (w 0xc047f6861a87b7 0x17c42738e830932 0x3c842d781dd0b3e 0x173c1ed87b70c9a)))) (q (q (q (w 0xfac3cd90a50f2e 0x10ec45383e707ca 0x18c40048441086a 0x1d8c11d42d985b2) (w 0x229c66f835905b2 0x2422084350876 0x10d421d84412146 0x3f543e1423b8012)) (q (w 0x140426484eb01aa 0x1e6c3338add136a 0x193484c85ab0072 0xfac3ce8a6d0f6e) (w 0x1e541f483e707ca 0x12644538cdf0476 0x10d421d84e71d06 0x1bc216cc0090882))) (q (q (w 0x3e463087c30e1a 0x1e541ac87c901aa 0x101477a43db8476 0x2d4430d87410802) (w 0x1cb43c287f30c3e 0x14043e1892900e6 0x5c1ed84c909d6 0x201c1aa83530682)) (q (w 0x337c1f483e50ed2 0x139c7418499114e 0x2422084350876 0x1f240d782d90d46) (w 0x173c11d879506b2 0x2b042d58530802f 0xfac33f801719a2 0x1e544538cdf07ca)))))) (q (q (q (q (q (w 0x110421d84350476 0x8f416a40178012 0x19242d5839f1f2e 0x1e6c01c8671178e) (w 0x8ec16c864b002e 0xfa41f283eb06b2 0x10d421d88a719be 0x163a00bc0090882)) (q (w 0x3c6c522423b8be6 0xd6629184c885b3 0x3b9200bc0171245 0x1c54302439f8cee) (w 0x12bc5a543db8eea 0x337476c83ae87cf 0x36437043eb869a 0x297c4d88eee886b))) (q (q (w 0x3640d782c88883 0x11d62e88be28593 0x14c6320868f05e5 0x40da2e5c50d1a09) (w 0x11d6202856708ea 0x252c318cea312f5 0x1a3e26f893b09ce 0x46434f8fa10e21)) (q (w 0xd9433a80d5098a 0x25ec36b84991fee 0xa4c7c382b3057a 0x252c18788bd0456) (w 0x3fdc36b436589ce 0x34744a546e19d7e 0x1e5624c897a8ed3 0x29ea3b4c94b0ed2)))) (q (q (q (w 0x1743b4479780f2 0xbbc37081f106ca 0x3cb443384e7117a 0x210c4bf85af061e) (w 0x1e40f983648dc3 0x210c3708a490f3a 0xc3c7968867038a 0x34721b2c97f0b5e)) (q (w 0xd94370c49b00de 0x139c4a5868f12ca 0x25fc275886711e2 0x1cc3ca8d1c86cb) (w 0x235c4bf84e71296 0x26a44b2468f90ce 0x1c5480684c88ed3 0x1e5667c811d07da))) (q (q (w 0x266a3ccc2a512d9 0x14242ab479b8802 0xd9434744938926 0x2c3a1b2c97f09d6) (w 0x173c494468f83c6 0x1f261628bb08f6f 0x1da21efc3df19a9 0x7640e982651b1a)) (q (w 0x24ec16b8037098e 0x25ea0ecc8d709be 0x139c4a5807307be 0x235c43381a71212) (w 0x31c23e80bc87bf 0x3cf244ac18908fb 0x18c3b448a786aa 0xb8c1aa898114f7))))) (q (q (q (q (w 0x37c08f870d14be 0x2b76433807305ae 0x1c2c4d589e30f91 0xd041a9892712e6) (w 0x2d2e4c08073023a 0x110658084410f75 0x2e665708b770239 0x2b025a5c0731696)) (q (w 0x2d2a5d8c5ab0ad6 0x69c56e88870a5a 0x235c43384df1276 0x235c5d887689697) (w 0x5425d8c4df1276 0x9841318bc782ee 0x2f3a5d8cbb11c5e 0x62480f80c7056a))) (q (q (w 0xcc2e688f51086 0x373c2c0906d005a 0x25ec4a581a7117a 0x16ac3b4402d91ae) (w 0xfdc2648e37005a 0x219c46b8bb10866 0x2f1a016c4df1276 0xb435e81d504c2)) (q (w 0xb5c0d38add110e 0x137c49d84e711ae 0x29ec5a583df03b2 0xb5c4bf84df1276) (w 0xa94103402d91ae 0x7661a48abc83ab 0x114a1efc2a514a1 0xb2229c1e3080a)))) (q (q (q (w 0x25fa016c97f09d6 0x3c444844a7b89d6 0x2af645e83370692 0x2af457089970e95) (w 0x13242bf89e71302 0x15fe0e18639034e 0x268c40b819b0d09 0x24224f3c74b0eaa)) (q (w 0x2b8419b83491f3a 0x16044c085cd13ce 0x15fc28084c30a5a 0x15fe31b81a7117a) (w 0x260424c847512e9 0x24242f1897b1dda 0x1ba442182bd0566 0x7a402e806f0456))) (q (q (w 0x34ec55d840d03ba 0x384443857f12b2 0x331406a80d901be 0x101432c84e71296) (w 0x69c4938973117a 0x28d41628e810c6a 0x331223ac8670cb6 0x219c0d3857f858a)) (q (w 0x252c751893a8bc7 0x25ec4b284e709be 0x12344ca46598b5e 0x7ac688811c8cb7) (w 0x9d42cb497580ca 0x1d74815862d0fba 0x7a466b8389060a 0x1d2c73c8a88860b))))))) (q (q (q (q (q (q (w 0x2e64570838900ca 0x18c4c0834903b2 0x24ec484863112ca 0x198c26f894b062a) (w 0x364070865909ce 0x249c23a82c50bc6 0x219c0fe82d7034e 0x2c1478f8f9c88eb)) (q (w 0x1c2c4d58f7a8b2f 0xb145cc811d06a6 0x25cc15e884300de 0x178e4848867034e) (w 0x3540a885011a09 0x2732318ca5f05c2 0xb144ac86310eb2 0xe0c4f481c304c6))) (q (q (w 0xc540d388bd079e 0x11d44bd86d31296 0xc443a9463182ee 0xcdc32ccae10623) (w 0x252c0d385e30c62 0x11d4484897b0da6 0x221c1aa86588bc7 0x1b4c4a581a70bc6)) (q (w 0x281423a890912f6 0x25fc0168a7b08ea 0xb74315880c8bc7 0x1f543e887551026) (w 0x39e2318c5cf1b6e 0x18a44c1465981b2 0x22cc1278b6f1ab2 0x28a473c86e919b6)))) (q (q (q (w 0x46408e8c7901b2 0x268c4d582c50602 0x205c3a987130e96 0xeac1d882730eaa) (w 0x25cc5708a5f0eda 0x69c5998867124e 0x29ec2f1847503fa 0xb64bf8365005a)) (q (w 0xc1406c80e11f99 0xb142028975198a 0x137c49d806312ca 0x178c01683491302) (w 0x25fc0d3892712e6 0xd9453d886705ae 0xc164f48ed2805b 0x34f21b2c0731a01))) (q (q (w 0x2e5c54d44759f72 0x146c00545e380e6 0xd0444549278a56 0x145628a8d8093cf) (w 0x2af61ab85d70d19 0x1ba43a3805f0559 0xeac139873f0e6e 0x5cc074405f8762)) (q (w 0x5241bf815081d3 0xdfe22483f484e7 0x327a224c56b18ad 0x12c4742453f8a7e) (w 0x15dc31981b115bb 0xdb470345778f9a 0x92c12482e29697 0xb1406f8afe9763))))) (q (q (q (q (w 0x31fc2328588978f 0x3eac58e4be3813e 0x15544ca87b907fe 0x2c745fd84d298af) (w 0x126462b4bfb9346 0x331669b8b0a98af 0x2382668cee30b51 0x239266ac4e71d46)) (q (w 0x23ac4778cd50ec6 0x1f4a3b1c4df11be 0x3abc71247d38f82 0x2d6a477c1e31e52) (w 0x27aa3edc7610fb6 0x204453587cf2122 0x2b0a4f5c5671016 0x7242c1858508ba))) (q (q (w 0x2b1c5de88e29587 0x1eec3dc89b113a2 0x2d6e3b186671602 0x238c1f980690859) (w 0x11c45558bbd1b3a 0x1ee43de89a313a2 0x126433388e711b6 0x1d8c5ad85030a12)) (q (w 0x13ac46f884d0aaa 0xf5a5adc49909be 0x1e2c2ca4bbd82fe 0xe7459b459596a6) (w 0x21323c5c8ed0d92 0x22fc24f84eb1a92 0x2c1441782b111d6 0x2f3c84788e106be)))) (q (q (q (w 0x23b4364888f0f16 0x2d0424f8d268f17 0x238c8008d30905f 0xffc31688e51782) (w 0x134c26781dd03c6 0x1ee43e689a3163a 0x223e47388db0f76 0xfcc82c85770f09)) (q (w 0x1004314862d1b3a 0x134c4e584cf03c2 0x3b422bbc9a3163a 0x1fc45a8846b13f2) (w 0x238c2e785770f06 0x1cc4d488e518ae 0x140c3b188e711b6 0x1d8c351854f0a12))) (q (q (w 0x22fc24c88ed111e 0x23b418b884d062a 0x83a2bbc78b11be 0x1f923c5c64b1812) (w 0x222a2bbc8ed0aee 0x15dc475488f8596 0x23b22bbc8ed09be 0x6dc68249f989be)) (q (w 0x1b747c0871d11c6 0x2abc00f88bf00ca 0x21cc46e8c871986 0x268c24c88db11ca) (w 0x2c043de8aab0f72 0x19a46ce48738ec6 0x25c456383ef0802 0x22fc4718c5b16a6)))))) (q (q (q (q (q (w 0x236c4398f2d1b32 0x1c5424c88df11ce 0x2aac3dc89a30f8a 0x1eec4d88abd0f7a) (w 0x2384286884d1602 0x2cd445f48738ec6 0x1f1438a8873062a 0x27e4364864b1602)) (q (w 0x139c47087630a1a 0x13ac426857710de 0x207a2bbc8eb11da 0x1f6e35488250fb6) (w 0x21be28683371a19 0x2d1a2e4c5c91315 0x4c40b648739f8e 0x238e14e8624917f))) (q (q (w 0x15dc4788b5b11d9 0x15de47687e511d6 0x28aa3f2c12f028d 0x404c2ab48e5826e) (w 0x1a40328b3891e3 0xf3c84e816c93f3 0x2abe1c586a89457 0x3e9a59bc17502d9)) (q (w 0x99a5a3c6530ef6 0x99e15a817f014e 0x2d4e36286531f45 0x103a5a3c6c5168d) (w 0x106213842d0082 0x173c207cbe70fe5 0x146c7bf4b5b90a6 0x30261fc8cc097cf)))) (q (q (q (w 0x2d5262bc0a10185 0x2d5615a8c49179e 0x350262dc06f042d 0xfec6604cd58cee) (w 0x38e41468ab299b7 0x104a680c6710d72 0x27e43c944138222 0x1faa688c0d71a1b)) (q (w 0x135c35f47eb8cce 0x26c466544d589aa 0x186c3f984d78f9a 0xa3430a4ccb8b9e) (w 0x17cc207861c9a3b 0x15ac2d68dc6881f 0x235418c88649a6f 0x10d607084349a77))) (q (q (w 0x9fe194825b04fd 0xca642a80df10e9 0x162c13c4d6191be 0x360607982f684f3) (w 0x371e2c28ae707c9 0x7443cfc0170f3d 0x244584dc79b8e 0x406080803a8013)) (q (w 0x42458c1cd1c79 0x16021cfc609073e 0x373e2f48581993e 0x327c2c08deb0891) (w 0x36326f5c5ab0ad6 0x41d2712c46508be 0x3f44914e2f81e6 0xa040664e3d81da))))) (q (q (q (q (w 0x2cea066ccb70582 0x19e47dd42818bd6 0x42c82845eb8c7a 0xbcc16880169677) (w 0xc0a721c2f903a2 0x1c1c59c80e71dee 0x15542818e3e81cf 0xc02383ce590aa2)) (q (w 0x1a1a71fc2ff1e1e 0xea61a683a9049e 0x9ee4c5827b1a8d 0x40c2742c12f02d9) (w 0x3fc7174ed38b5a 0x3d60c280f49c5f 0x333a76ac3691da9 0xe540994ccf820e))) (q (q (w 0xe560818d728267 0x196a2fec5fd1ed9 0x6245aa465b8802 0x225e6f9889696ab) (w 0x34c26a8c1051aa1 0x10f423f4d319be6 0x306e0fe8c1a88ff 0x35ce3778e8f04e5)) (q (w 0x378a6f9c34d053d 0x2c3cf4de38d96 0x3b96098812d1dc7 0x15d260fc235183d) (w 0x1f3c3128eed8492 0x18b440987f71022 0x3bd63338ac69ddf 0x2762103ccb1040d)))) (q (q (q (w 0xc9417f49d986aa 0x3ec7664327864e 0x2f3c047814c81f7 0x2aba658c39913d2) (w 0x222a675c38b19d6 0xb2c31582fb0752 0xe2c17f8303059a 0x38dc2c242fb87ba)) (q (w 0x3bde1b38dd68753 0xdfe215837f0851 0x2e1e0378b871b5d 0xdfa787c60b1619) (w 0x2ea484c4f11a0c2 0x4c428b84fe9e3f 0x145e2c68a1889ff 0xc1c1158a7f0471))) (q (q (w 0x2ea402b84fc8b1b 0x1e8424080b1051a 0x29fe5d48d3c89fb 0x150633b85410d71) (w 0x25f269eca6d12c5 0x5ec59d4f2989d6 0x3dae2968cd89e7b 0xbd419b81a71af1)) (q (w 0x27c26bcc5cf05e6 0xa6e14d834d0bba 0x17762e78fe5189d 0x173c24a8a3f0bb5) (w 0x28fe2008ccc93e3 0xb2e19e82cb1a69 0x313e3e08ca9153d 0xebc513877303ce)))))))) (q (q (q (q (q (q (q (w 0x313c3b941e78532 0x31c463c80e6989f 0x2a7c3e287610e2a 0xeac39d8741069e) (w 0x23640f382cb184e 0x239c46d87630aee 0x1dbc7f88c4e81cf 0x236c47380e70ed6)) (q (w 0x268c75b40e78ec6 0x342c2244ccd9356 0x3ac40ee81a71782 0x1cc555872f0416) (w 0x1a341d38b689a17 0x126458087bb1362 0x1e3c1a680869d6f 0x26c4822868d0dfe))) (q (q (w 0x1eec3df877507b6 0x2ad424c8b010f8a 0x31e46f78389070a 0x12043c11d00ca) (w 0x194043850d10d6 0x1c3c08c811d18f2 0x196c46d88e7154e 0x139c47087631b72)) (q (w 0x1e3a043c57711b2 0x1ef48228b010a12 0xd3c48c43db8ede 0xd3c2868a108dff) (w 0x1eec3148ad69423 0x14345df800495af 0x47475b842100ca 0x1c3c043811918f2)))) (q (q (q (w 0xe241ed8ab5154e 0x39c32d8db9070a 0x23843b188db11ce 0x21e2bb88d909ce) (w 0x17c47058d0b0fe9 0x39e15284991b2e 0x213426f808711bd 0x1004558408789d6)) (q (w 0x21c4754577891a 0x1d8e82486ec810f 0xec4312825117e1 0xa42128c2a10ba6) (w 0x12b4266484d8c16 0x236633886da899b 0x1b9a46dc48d0aa9 0x175c47148df8712))) (q (q (w 0x1fb46aa82fc91c3 0xbf6522878f1d7a 0x7ea473c26b182d 0x10f466a48eb8096) (w 0x188c12781a4977f 0xc9c39d4c178c36 0x23b266acc7113f2 0x120c4744087810e)) (q (w 0x51c0978da88907 0x129423c88a491d3 0x1dc06280bd08b6 0x1cd410340778142) (w 0x21a103c1df0ec2 0x399c6e948a59612 0x35561b6808691db 0x37d25a2c44d1689))))) (q (q (q (q (w 0x2c245e780871ac2 0x382e19b81151136 0x2c2475f8a4919a5 0x7cc0f883071172) (w 0xda415d83d49173 0x194433b86b899a7 0x3af624c8d489d6f 0x25f4273894912f2)) (q (w 0x2526794886511aa 0x38866068e2105f1 0x3db65e78b551df5 0x264625089910189) (w 0x2162530c51b14c1 0x35ac5e74f7f89d6 0x2c026b5c175028a 0xe645e74f9d95f2))) (q (q (w 0x263c6cd8e2c9f43 0xaec4f48e849b37 0x150c63a4fa39892 0x20ce419808698eb) (w 0x2ef2166c2cd111d 0x417c6ed488f9892 0x2efa5dec10506d6 0x3c43cf4bbf8a7a)) (q (w 0x331c1574fab8206 0x1cd43aa8b41041a 0x2ddc80c42af8e2a 0x5dc4224b4193b2) (w 0x35943148aee9f73 0x13fe29a84fe95df 0xbe229ac76118ed 0xdb463789fb186a)))) (q (q (q (w 0x30d6079879e86db 0x1122637cf2910c9 0x16ac2b58c779e86 0x9a47e44d6583a6) (w 0x5ba4c6c98d0b06 0x2bd41d84f4380ae 0x2a9c59082dc95eb 0x351c412881f0eaa)) (q (w 0x3eee45d88229643 0x17c424c8d8f17ed 0x363e2d5856b041e 0x3f2616f80d91cf9) (w 0x12927e6cdeb1c61 0x373c6494ff188f6 0x363a33bcb0d0cee 0x207c4108aab0fee))) (q (q (w 0x14ce2998eb69b9f 0x9ca75bc4e71255 0x13e4423427382f2 0x98411244f98cf6) (w 0x2c0c269426184b6 0x2c0e0f88ddc8cf7 0x5e80f8b49002d 0x41026eec3491971)) (q (w 0x3643b1500d8d92 0x1e145fb476381c2 0x1a41f980e10b32 0xf343888b348b33) (w 0x230c03643cd80e6 0x2c6452248c3854e 0x26de33489b69633 0xd5c1a182971489)))))) (q (q (q (q (q (w 0x26dc5b483ef0802 0x14345ab8b6b15ee 0x26de2e780730932 0x351a815c3ed15a1) (w 0xd343a05031946e 0x1d8e3b18118a06f 0x1e4a822ca3f1ee1 0x414606c89f90cb6)) (q (w 0x2a7c1d88ad31fe9 0x1d543e0876d102e 0x417e1a4875314be 0x4186208854509b5) (w 0x21a83ac4cb1ce1 0x1cc3cc508f8406 0x358436787c68f33 0x1f1e06a88f71272))) (q (q (w 0x3ee26b0c18f0ded 0x21127dcc5570a1a 0x26c457150918dfe 0x215a571c5cf0f9a) (w 0x137c495509b89d6 0x30063e68c00a147 0x2dd2853cb6102a1 0x29743ce4b7581aa)) (q (w 0x36061688d808f3b 0x252c0398bf712f5 0xb5c03186d6a153 0x1e76017879ca157) (w 0x8a4116825b0471 0xbe416782d10f3a 0x42ac0438c1305ea 0x16bc275802d0cbe)))) (q (q (q (w 0x36f4828479d8c9a 0xa4c33e8b7f12f6 0x36e41a4897307ba 0x364124805ea15b) (w 0x37d416e8c790762 0x297c389876b07b6 0x1d643af89ab0eb6 0xe146dc865b07ba)) (q (w 0x1d6e16283491a6a 0x9243e28e591489 0x47433e8b990e2a 0xc040ee822700ba) (w 0xe241c290ad0eb6 0x26041a48db91a6a 0x29940438063058a 0x13ac433865b0f3a))) (q (q (w 0xf7432688d70b5e 0x24ec484802d12e6 0x1e764a584c709be 0x19f44d581ff0601) (w 0x4741a4870b1732 0x219c03180731302 0x42a272cc087058a 0x1cc08e87110f12)) (q (w 0xfb43ce84eb10ce 0x1fbc768479d89ce 0xc2c69747ef8e82 0x219c0398cf89a5f) (w 0x139c4a5849909d6 0x8b2854c97b07da 0x3efe02e806f1f7e 0x252c24c83ed19f1))))) (q (q (q (q (w 0x3efc4bd90410da6 0xb43ce831510ce 0x8923cec5af09d6 0x235a856c1f10562) (w 0xaba3ced0a90f3a 0x2d72157c2c5040e 0x2d762e787cd1362 0x1fba854c0391301)) (q (w 0xd0439687f317b6 0x6bc403892906a6 0x25cc1858b79010e 0x210a3f7c5cf074a) (w 0x21c0d788c306be 0x13ac26288671a5e 0x12642e784690fde 0x14ac4a589811936))) (q (q (w 0x162c291852d0a36 0x256482088d7117a 0x1404016879d0892 0x24ec4db90a88fdf) (w 0x13ac26f894b10ce 0x235c4ac897309ce 0xf743f7888716f3 0xb43ce84492082)) (q (w 0x4bc6248ca48fdf 0x210c0a8814b011e 0x1f2447a833701aa 0x173c45e81af100e) (w 0x41469748bd82ee 0x22f45edc08711eb 0x2de44a58867110e 0xe44c084e709d6)))) (q (q (q (w 0xf743f784df1276 0xb43ce844912b2 0x13d23f7d04111ae 0x1f543d587c901aa) (w 0xabe03981af055e 0x338a27ac7ef12f5 0x291476c8cdd03be 0x36e462a89510f1e)) (q (w 0x26c43c487c50536 0x1c3438887151302 0x7f40398b350072 0x196c4ac897307ba) (w 0x219c1e6859c8537 0xf364bd895909d6 0x14244e68f0d1d69 0x1d6c32d8db920be))) (q (q (w 0xb144c085cf1bba 0x219c04380631296 0x16bc2758a6509ce 0xf7432683cd11ae) (w 0x1e74224895912e6 0x25ec27a8909005a 0x1cc0eb43cd9666 0xfbc17e44f5869e)) (q (w 0x238430d861f1fca 0x25ec24c85cf17ee 0x1cc43c487f7147e 0x1c2c38889b11356) (w 0xf7406a86f10e1a 0x1cc273894b12e6 0x2604275886711ae 0x256426f893b0072))))))) (q (q (q (q (q (w 0xbf6016879d0892 0x3644458e451535 0x201c3e483530682 0x21c16281af0b32) (w 0x173c4db888711ea 0x1cc4b983dd12f6 0xa6c7308ad08b3b 0xbf42ce89091cb2)) (q (w 0x256446b80391302 0x24ec016879d0892 0x252c1e6865f09be 0xa6e275886709ce) (w 0x1f1458085050df9 0x46438987150ee6 0x15c4566888701aa 0x196c043897b0dae))) (q (q (w 0x25cc1ee83a52156 0xf3432f802d0f3a 0x13ac43384e71296 0x261a17ec4df1276) (w 0x23d4443811d0a1a 0x1e244358f708b3b 0x47438587111346 0x187e1ee865b1b72)) (q (w 0x25cc2ce80870b32 0x219c7df84df1276 0xa6c32f865d09d6 0x173c273894b0932) (w 0xbf4502890912f6 0x1e742248959079a 0x304c7a0429b805a 0x388217ec1050346)))) (q (q (q (w 0x160c22483f71c0e 0xacc79543cd8ad6 0x17ac0f88b031eba 0xbf408281bf0346) (w 0x16762d780090c9a 0x153a2f5cded0d7d 0xcac0a6475b8f76 0x914260812f0c92)) (q (w 0x389429582651ae6 0x324c2c084491bfe 0x3f9c7a08677193e 0x16bc004864d0ad6) (w 0x3672132c29b16e6 0xc3c2ce4677a03a 0x4644d68e3e8b3b 0xf743c790510e52))) (q (q (w 0x1e76032865b058a 0x14241f78b5d0eb5 0x173c2cc861f0f3a 0x36e424c81fd0b16) (w 0x15ac5fd87b88eb7 0x21c441482648fdf 0x23ec3f785570a1a 0xb5c00089070eb6)) (q (w 0x45447f85af0c9a 0x3b2a132c9030932 0x2edc3c98e3f0baa 0x47406b806513f2) (w 0x1d8438a89b10232 0x14342ab87c50f76 0x241c4388db90cb6 0x9940438f4b0b3a))))) (q (q (q (w 0xf742c589030932 0x23fc14d85af03fa 0x99637088310996 0x9243a08a9f00bd) (w 0x1dac16e83bd0762 0x297c4d887130f82 0x3643ac875f1356 0x266a124c34901c2)) (q (w 0xfe73c803f008a 0xe241c282490602 0xb141ee834914e6 0xfa124c0e101b2) (w 0x7f407080d907ba 0x1ba201fca730712 0x1dac08e88b300ca 0xc043af89ab0e26))) (q (q (w 0x36416283dd007e 0x7f4124896f01c2 0x45416b80010b16 0x7f4132824912f2) (w 0x45416b80010b16 0xc0402180b6807f 0x1c4437489ab0e02 0x3d646f78ed90e16)) (w 0x10e24c83dd00de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76473081297118850762317849),(2,19949194611137382822494212),(4,163),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,66497856775238581174190193),(18,1477219162093846533),(20,515044718053547161499015979150),(21,846777897163235461),(22,17047003262),(24,8117414157133615939717),(28,139103523110999),(31,338959622806274104774492764418970027761685),(32,99143944944950097314693188),(33,153825244086763014493424259347397715566596),(40,67103426624814251550908551),(41,8191250689517230932103),(44,126457663250599),(47,29233155003409966641638077603936292865329275748356),(48,1477242804882251783),(49,1139537711398584407),(54,10920981420936351916049),(58,7261949488229886841417074185797648),(59,67706339872994892100804743),(67,1474612),(88,9076838540038198648975),(89,131401304367238),(101,619044376919515665840421159092),(102,4503234731298306613724630406627472),(103,12081062043),(104,116010960257179),(109,25636626491),(114,1365185175439622160390),(115,616563963479319867582147010585),(116,999920074092650643),(122,8117414155484079988869),(123,55617266207344130883035289),(125,7121289988698641997957),(128,59244043621148172366184581),(148,2150185509078721655943255445323820),(153,1139516821147631763),(172,8228238752157111845004),(173,8228238735114278961292),(175,53332488708183),(200,631417429234187251788138356884),(203,6287809437951726278513988089298948),(204,7674633757517434462344),(205,188024743452742),(206,1616862093402579047),(208,1148541614803255489),(209,6789217066326523355284),(210,262462633281657466569179332624),(212,7674732831760427630725),(219,10773132750418941878276),(220,10773348923201055662084),(221,10773348927599102173188),(222,14315123789751604518916),(229,139654620258367),(233,810742502202318980),(234,10920981434130827100196),(235,4169256927622238248968),(236,4611978786491584626724),(237,586853704731351957705168593062),(243,2535581006945450484346820091043865),(246,16644251744),(251,1121523314164293758),(252,126455515512999),(253,126455515504774),(257,8412530502476195242009),(259,1950086129596571684),(263,9187550532977523703905),(266,24696938593),(267,43985162936328),(281,307041168638452088749129302044),(284,1040433780048076967),(285,13208440776058034995287),(287,11363649245956354228265),(288,8412562077158187901096),(289,1112492474403037348),(290,102266259734690),(292,41873217420994394130642378583133331477),(296,911231475118410753784009826313),(297,1657386790648389669),(298,13577312588992682000429),(299,126034501461787381667758092),(304,8560140531697485947046),(306,5050891977642090689755868381577241),(307,62871669760841434258440337),(313,5111724359635903807229822470619276),(316,59485508672314747789346716269643661378),(317,210015244754991),(319,105016045478050),(320,9445872497405053116589),(322,2924887),(325,869294245227544733),(330,175926222905385),(333,139654688727166),(335,1441187618913361937),(343,36556305462616252024436808059493621785),(351,262460819671553603842240454660),(355,1387177408666705956),(356,454892702174224403),(357,68723839320123),(358,32038969419713175794016260),(362,102266662445202),(364,34897455101275552221723189660698893114725278105644),(381,7708108024709214460612606094024708),(382,631424684191039474767072886941),(386,58337607600934472780087345),(390,1008912431551160473),(392,20737564769),(393,101715093749800),(403,20804247611),(404,7895909108658213396501),(407,9261292448533922095272),(409,105015844151461),(412,122113314269304002955452469),(428,1013425378033901716),(429,1819512526996881452),(431,9445602261633315610769),(434,1333122117302255641),(435,1139514621251829917),(438,77078356079860737182703764),(447,12102523333613012975620),(451,9445881522747994292381),(454,115465624213973144219205694),(457,38085074315869460290175015),(458,8449347462419258081413),(459,1148524020670759074),(463,631423777792034362898391646343),(465,1144045709878091962),(468,8560320695475333529748),(470,3579028674008131797040),(474,227056064061478),(477,279249567927812121),(478,208924121587772),(479,1724911646188912676),(486,623997043992432376836869496996),(493,69787005359715028778042311022960189503),(494,67),(495,4169459609948045951017),(496,124826276852664423712047108),(497,218259904036963),(498,887298196832829572),(499,15237573608719688327227),(500,950348591616016516),(501,1000352270420319868178580062249),(506,1459221259950268420),(510,125358352932996),(518,6912925703),(519,38387564223370526038982704),(521,9076798001593970188423),(524,569517103203430547493825347719),(525,1544796801105182728),(526,126457663250566),(529,12988048212902223208473),(536,15053020595190753755202),(538,14499438108649850052614),(540,2251609936497299083896645445173292),(541,932334193106534532),(543,279807395833728110513388732462),(544,37783101264017565485015076),(545,15237582618117697503236),(546,65894242622850078675615876),(548,1121523316177797284),(553,56630687711273),(554,1044961022799651021),(561,9335065917328412975266),(565,1657386792527716423),(566,1657386792527716400),(568,1860056472676393039),(569,1117016417277452433),(570,74357498236005667501834391),(574,7637744768020833730696),(575,767592647460862374032086139036),(577,15436669071),(585,193522435891277),(587,13577312605488041173069),(596,15034097808),(597,1071984270166769830),(604,139102919516317),(605,118209647976595),(606,1612476699126849623),(614,188030649032774),(618,9408965508355027689662),(619,15385147566807593812028),(620,14966907031),(625,311994441502579288907440308268),(626,9445881521099197178046),(634,4612194960922160373785),(636,75264155698218545339392178),(638,5152341178068693830450674648277152),(639,1126023616599310493),(650,123709756571796),(651,115465033918157286881681447),(658,9335065917328211648672),(659,77380587539285585618550941),(664,9482766002593493065876),(665,9445881510652964200638),(666,29058818110),(667,1148554259522642124),(671,1031446924644434117),(672,1153061708849963198),(681,197368847499344),(684,1035890043883544624),(692,222108194734179),(694,15436906723),(696,1157564209166721181),(699,53332153065480),(703,29139474259988),(704,8707908163813708087502),(710,574474000815780173888225616008),(711,1612349146651181143),(712,1612350795918622767),(713,9445881522749269713084),(714,279807698139001511263187812377),(715,9445602261633785413789),(716,34156139355750087683940357),(717,7674566190327542120583),(718,631424684191174582755893944465),(721,1148557009912176828),(723,1720444884832018511),(733,3984951637365066612804),(736,551308944146944954005249222221244913467396),(738,1265571975343562822),(739,4169256927621164466193),(740,69827377684542),(741,4612194980717127827485),(748,65804250032558405567460275649184743465),(749,1603350193599430733),(750,8276163990502839726534314276036674),(752,13429788193594314162220),(753,454892702174330905),(757,631424684744685019399945175230),(758,9408979025202096079020),(759,138554371571884),(766,572013784102264911),(769,22951977047),(770,53174799185892145231849694438059352070),(771,13503584176538181550126),(776,139654017630414),(777,131407076245678),(778,139654017433774),(780,23689764889),(783,2535563674273743309088521063563268),(792,37783101291044111051563044),(793,1878068121400131634),(807,572025879736934497),(812,16948995716527066676862577939511820292),(813,6510272591),(827,103367068692166221182287876),(829,53332488675398),(830,292766964349345800),(832,548888),(839,170431214952489),(848,76473708738658527365038268),(850,1031425481885761669),(853,229255355867172),(855,9482775003198496850098),(856,77682892857727284460273842),(857,1148555359436914863),(861,1153061708313116862),(862,125355601207437),(867,69825901289537),(878,1751936540138848260),(879,8191210140627708854419),(880,6509764625),(881,14020097521898996146236),(882,9335097462319832473764),(883,1751958533056086060),(884,1823994134176776196),(885,7268863930842488119430),(886,1842008532686258180),(887,16913375373),(888,153934379556884),(889,292766964349476889),(890,56630687875110),(891,62870046267194771252543621),(892,1445717610041311280),(893,563003285842878534),(894,58492522465415955934092620724578033693),(895,4612194980717128065053),(897,3514641),(898,15089733919008555704326),(899,871547570499917299768749309996),(900,193520556793885),(903,3449113),(905,3514649),(906,3547417),(907,3318043),(908,3416349),(909,3547421),(911,3252517),(913,3350821),(915,3252519),(919,3449129),(920,3481897),(922,3547433),(923,1769972931565568044),(924,14352044320389790793794),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(929,307041169708493860410606764060),(932,123615026459538941398024208),(934,15385147558008749203476),(935,3121461),(938,3547445),(939,801727055402270867),(944,3547447),(945,15090697708023262388249),(946,1711436585125814331),(947,68916889231285583149793437),(948,1144040757645729833),(954,3547457),(955,3252549),(957,9408979014204631015586),(958,3318085),(960,3318087),(963,3023177),(964,3481929),(965,633902378322665666335762530401),(967,14942340130748496445506),(968,15827815377532200001548),(969,14610298737421724516418),(970,63474066274973939275079688),(971,70126220762169645747806343),(972,508942494772527129),(973,47834057613320),(974,17614339990117279448739560192091561993),(975,9798992004),(976,139654017376430),(978,27649646684),(980,3514711),(982,963850593599782998),(985,127243353521455010417049625),(987,15385147569556373078052),(992,3514721),(993,684627416702812184),(995,5050884556651352930832734709350421),(996,238713322655129620),(998,3416421),(999,3449189),(1000,3481957),(1001,2924897),(1003,1148554809747972277),(1005,4686022494356817559590),(1006,3481959),(1010,6936818032816577216652),(1011,5192928284428497916926314138050640),(1012,1720444884026376251),(1013,572025878662783005),(1019,3481969),(1020,13134568224770857803817),(1023,1860053722890649650),(1024,68915560935102388437680265),(1025,136354073264332),(1026,106113812078644),(1027,4612194980714644938793),(1028,29058646066),(1030,14020088513050473963580),(1031,69827377684545),(1036,4169148829135479668753),(1037,1153061709319733421),(1045,9445872513899271258316),(1047,508960086958481425),(1049,77078282130749906077515828),(1053,69826572509271),(1059,9224493560170953719986),(1062,77077544251975361669415054),(1064,14942159953224739758086),(1065,13577366650332836798481),(1071,4611978777144930369544),(1076,4612235513113841639501),(1077,22951944211),(1079,851250156950790173),(1081,8560329651539981705241),(1087,4686036006804967432233),(1092,9445602261634590310416),(1093,262463237744544753136515039236),(1094,314474553079606475709112295444),(1095,77378373754334915199254673),(1096,14021128846212858257453),(1097,76472675441733133644497041),(1098,62569032400989367489888392),(1099,218276010057732),(1100,1585335794821365789),(1102,563012082002829357),(1104,140754468380829),(1105,13577312604387119865903),(1106,869298643609600052),(1107,37780887379974506103865352),(1108,279808000370424893023302664236),(1109,210015244632123),(1110,828761849185247365),(1111,83572547723273),(1112,8449626711987857039533),(1113,14906410425567597305916),(1115,633901773084911518938060529812),(1116,76170849900777937046921340),(1117,235852828254300),(1119,8191340761509778399374),(1121,34156139261143708042731537),(1127,436893148682616880),(1132,9482775009797043126464),(1133,23623114831),(1134,1477237308465479748),(1135,14352044306644888666156),(1136,13577366650331427348521),(1137,13577312604387119833129),(1138,86321931657268),(1139,130302598029444),(1140,32071479521656860587655893754984931468),(1141,126455515504777),(1142,77380587498737247328641172),(1143,572019281995948073),(1144,436899746758729748),(1146,1121502422235381917),(1152,3456759802610970293228242346074146392454111236),(1158,9408970012502665863330),(1160,9408852905718483189922),(1161,11363649242107861958661),(1163,1387164214594281513),(1164,4612194980717128024093),(1165,7047444454062500708488),(1167,37783101282034713109168169),(1169,136349240836228),(1170,4624934140076169162931527503552660),(1171,121509860581509),(1172,15385147566807594008612),(1177,188023401308247),(1185,10920927390935567114248),(1188,16912810108),(1192,1585447395251560456),(1198,18610530701354691351287750754771795977),(1204,20771337592410081520240228794521468957),(1206,216195324518277128),(1208,1477224662806372377),(1210,56628204478471),(1217,188023401275474),(1218,76473782579684604398510133),(1220,6936804533563372576901),(1221,210015244755006),(1222,574473397570296917097165570196),(1223,210015244410942),(1224,557135586046667262227242877063),(1225,279807093676109723846278717476),(1226,53332153073734),(1227,27716673606),(1228,47833453633556),(1229,47833453633544),(1230,108313439240333),(1231,869298094323679385),(1232,869294245831483545),(1233,3383639),(1234,47834125090824),(1235,56630687875113),(1236,6912925737),(1237,3383607),(1239,34088417435668),(1240,3416445),(1241,3121505),(1242,4612235516962065317968),(1244,563017030409396301),(1245,20871061512),(1246,51510160965148391581751650419803832326),(1247,1071984270166614182),(1248,945894393560868001294238335014),(1249,391858252255797268),(1250,47830433693715),(1251,23690469438),(1252,23019380798),(1253,22951944243),(1254,20804255797),(1255,1153061709319864540),(1256,3383679),(1257,3137917),(1258,3121521),(1259,38388006967749042118557776),(1260,11363757328498918924313),(1261,3800421128089433776153),(1262,9408708756992618053774),(1263,1148557009912430812),(1264,14611406631727425667101),(1265,6287809440369762416710830461755413),(1266,1157562001754161216),(1267,20771337532983820851159295846537904132),(1268,106115691282594),(1269,14056914439506230026321),(1270,1148557007965921468),(1271,136350247157824),(1272,4612194980717195272240),(1273,1148557009912299708),(1274,1157565308677881920),(1275,1157562001888608320),(1276,1787965337627672585),(1277,1148557007965921461),(1278,1148553160883421371),(1279,3137889),(1280,25703489616),(1281,101715093651496),(1282,141295700901952),(1283,2941271),(1284,34088887427092),(1285,1603336998251692068),(1286,53332153090128),(1287,436899747228958790),(1288,4612122911576070422557),(1289,21542740048),(1290,4686022494356817879087),(1291,101709120864280),(1292,1720563082667606103),(1293,9445872513898734166197),(1294,1153061709319864508),(1295,15089914069593136472110),(1296,210015244730433),(1297,3137857),(1298,1112493574183149725),(1299,35738289045542),(1300,1540401502701559815),(1301,36889991858557752255602830202845216913),(1302,1112492474403037332),(1303,869296994543542434),(1304,59152937974807478921969944492704645156),(1305,136354408882380),(1306,136905774579798),(1307,1724940787072729168),(1308,3023207),(1309,136349710721076),(1310,170978420703280),(1311,1477234009930588168),(1312,27649646672),(1313,77380661308229890432319645),(1314,262470492037476332793191841836),(1315,846777897163399315),(1316,103366442524819),(1317,572025878327337020),(1318,9445881489759491457177),(1319,8560329651540653170768),(1320,4169459609948045951024),(1321,1116978473051824149),(1322,9408979015306290380975),(1323,5192923322692747408753945948192913),(1324,175934678769712),(1325,436893148682633264),(1326,9076843046387410083975),(1327,3416373),(1328,986391683225854100),(1329,1148557009912398008),(1330,9445854497302006636713),(1331,70124818818631641123307656),(1332,1153060605445120093),(1333,3383655),(1334,572019281996030039),(1335,210015244476478),(1336,9335052421375286984858),(1337,35738289143861),(1338,140204712927420),(1339,4686036006805437022256),(1340,9408965514403885097150),(1341,17046904958),(1342,9445872513899069612189),(1343,609136625549358436973670629510),(1344,1720563082667417662),(1345,227057674674238),(1346,85838345315539249942134796),(1347,69826370846770),(1348,27716370470),(1349,37783433305389451108917273),(1350,3121509),(1351,1391681012522254396),(1352,14020097521897922011165),(1353,62870636653085369849487502),(1354,1333091880732508185),(1355,193520556802065),(1356,1261037034399662085),(1358,3726512548007251353608),(1359,123323420671532150286983234),(1360,210562987032656),(1361,2271904730338006202848682145497134),(1362,30527332525343722908581896),(1363,3449175),(1364,9445881489759759958192),(1365,3449161),(1366,53331683213320),(1367,1720444884832075841),(1368,53331683229704),(1369,9445881522749001547998),(1370,309519165997544756919495245870),(1371,28789907476),(1372,53331683065894),(1373,56630687506440),(1374,14020088508101261893661),(1375,27649777761),(1376,9298203974172413624516),(1377,76170886956420411069636741),(1378,109408991060055),(1379,14020088513050473963612),(1380,636377653311096785366513262761),(1381,1139514621721690274),(1383,3023145),(1384,115461875466333),(1385,1711436585125765173),(1386,28790497360),(1387,1589839394113216572),(1388,563017030140919868),(1389,4612235510914415722556),(1390,262469585527588075255755751428),(1391,14020088513050473570349),(1392,169328817643556),(1393,15385147569556372815908),(1394,3023129),(1395,1044961022799282309),(1396,175930383802416),(1397,9335097462319832735908),(1398,170428463489062),(1399,572010485164728382),(1400,2810167),(1401,1711437685778513980),(1402,34156213174242234870497328),(1403,4612172460519632535612),(1404,194068164886588),(1405,517249969098023311461261407400700556984364),(1406,4169428084752466501714),(1407,2398355985748044693524),(1408,193521630584924),(1409,9408884439712303276201),(1410,9445602261634255175837),(1411,7084252354570109820981),(1412,869298644079460514),(1413,4612235516959917588540),(1414,1148555905367113890),(1415,20804182054),(1416,4686022496006555140144),(1417,74357719601440902302318798),(1418,47834259144742),(1419,56630687735849),(1420,1416263396679288190627311359769991481307529257),(1421,1585329198691262513),(1422,27716673574),(1423,193521630584849),(1424,314474552969025094856703647780),(1425,8560320698774472663204),(1426,1860047126156468294),(1427,14020088513050473668653),(1428,175933739245628),(1429,114852565098909483380736049),(1430,34155733378734739530481672),(1431,2951794330158475034632),(1432,633883637795502616463772221585),(1434,18790817817),(1435,8191210138978240045198),(1436,1787965337157812228),(1437,6789122479188067098759),(1438,16711024736),(1439,9408839379524223475862),(1440,4611924736697375596552),(1441,12101528030948404568089),(1442,1711436586065436741),(1443,77078356084376432981581986),(1444,990895282853224595),(1445,1067465274826399925),(1446,138555176222816),(1447,63474551769304308966083993069517905969),(1448,1477242806694625288),(1449,631425893818038048723517841570),(1450,66498041319243261519470732),(1451,436899746759081992),(1452,1477242806694625348),(1453,37783101291044111588532241),(1454,15385147569556373078084),(1455,1661854653530554376),(1456,851279847053607069),(1457,756658069148213257),(1458,3023201),(1459,1589832798117167152),(1460,4169450602750603296816),(1461,508960090381402120),(1462,1157565308677881968),(1463,1157562001888608368),(1464,1585329197751574557),(1465,17114554525),(1466,153941628231705),(1467,2531609),(1469,1441220604597764125),(1470,828761849185280148),(1471,292766964349345812),(1472,125358017388679),(1473,633902376256405123706014400657),(1474,22951944199),(1475,508944142966095889),(1476,27717001281),(1477,614084757342323854931743940759),(1478,15101247574),(1479,92368640614409),(1480,572019280922140720),(1481,154487894016080),(1482,3579082725447514095624),(1483,19931537416),(1484,270245117116489736),(1485,140200551743650),(1486,7121298999747529744529),(1487,2629913),(1488,21542150164),(1489,292768063860973588),(1490,9445881522749001547966),(1491,1477242804882251784),(1492,117661570228358),(1493,13024392226159095652360),(1494,1148531716178313370),(1495,16644841558),(1496,1387137825576951828),(1497,7674638264415596716168),(1498,3726481021160122425364),(1499,89168609670513698986409990),(1500,153935184863237),(1501,95668787273862),(1502,616552477245507292615184457873),(1503,9445881518899636953303),(1504,1121523316177813670),(1505,66497856833787026402869393),(1506,631419243840446821342454792354),(1507,2398355985748044521497),(1508,262472305979671133941301526556),(1509,69826371051585),(1510,9445602263833815302289),(1511,869298643609600157),(1512,9445881521099733999806),(1513,360326454774497288),(1514,508966136084504593),(1515,3984951637364395507720),(1516,567044850418962585529831628948),(1517,1121502421094473780),(1518,1720444884831576111),(1519,34156213174254881468710950),(1520,1396185707030372393),(1521,70126146921143557438939268),(1522,34156213174254881670037540),(1523,986376289861664908),(1524,828761849185206425),(1525,37782916814594527581405220),(1526,2924825),(1527,9076870067985173766183),(1528,13134568224771730079753),(1529,846777897163571353),(1530,9445602261634590720145),(1531,1477242806694608904),(1532,18790686727),(1533,15238118617951275597911),(1534,9224227824150620029085),(1535,1153060608667295932),(1536,1878109353287630884),(1537,626464157218722869561577939092),(1538,117655261208647),(1539,38388006967749041380261936),(1540,990910129280024709),(1541,633902377916805766566206816407),(1542,1022420481855627428),(1543,126045163959114853190877234),(1544,1477242804748034056),(1545,1022418282630906004),(1546,77380661420849018577494191),(1547,61146779990770190921103793021832724496),(1548,1031448572636569773),(1549,911223011752837792163388792849),(1550,7674638256168252801159),(1551,1135012671898640540),(1552,8449437547608159715461),(1553,9445881521099733713007),(1554,572017630178164784),(1555,11806479219254303899693),(1556,1720444884227842110),(1557,68723033743385),(1558,1612345298226176038),(1559,864788446912512165),(1560,684626311486185496),(1561,77379554359465331444252834),(1562,99515802632324),(1563,1139516821281816738),(1564,74962477686172243348209766),(1565,70126147164342885991891080),(1566,17614238568165740544017971682778382365),(1567,1130533264211607716),(1568,77380587570812985120686244),(1569,77380587620352029118365877),(1570,9445881522749001416894),(1571,419248647526212502388084480795719975976966),(1572,869296994543485073),(1573,7121289990348714803263),(1574,13208440776058035019817),(1575,6510963001938073101898144953868294),(1576,508960088569380905),(1577,1139540462862303411),(1579,7674638256168252833927),(1580,1711436584052023325),(1581,43985162936337),(1582,9408654724793481052317),(1583,1441214007528095785),(1584,15385071001762416369684),(1585,71939646596776409890603142),(1586,1116998822943662096),(1587,130307430326404),(1588,28991823952),(1589,9408965508355497582782),(1590,572025878663102526),(1591,16912449560),(1592,20804255763),(1593,130307430523052),(1594,1148554259388358860),(1595,623997043992432376839687995556),(1596,18790686725),(1597,8191322747111268819079),(1598,1026918033095172228),(1599,108313439338637),(1600,9408708777335999340706),(1601,9445881522747994783951),(1602,24763965520),(1603,188023401275411),(1604,1612345298024710185),(1605,9445881522749135503548),(1606,37783101282018770190213128),(1607,13208440776058035019846),(1608,10367579136663048814640),(1610,6493974569610130817159),(1611,1720545490481061935),(1612,170427658084359),(1614,53199119357155448965939336),(1615,125908712800453),(1616,812187196989031197201966596121),(1617,136353871487108),(1619,13134568224769045602309),(1620,15090882344062843822086),(1621,68009752068149049088393352),(1622,1139542110049312935),(1623,20804149295),(1624,544751955003749634081444544657),(1625,114859759342597481028878381),(1626,14020088501504192159789),(1627,102816216842384),(1628,4612194980717128286268),(1629,10773348923201055662093),(1630,77380587498732848476881044),(1631,4169279426377512263688),(1632,120960709066900),(1633,1477224662940590105),(1634,563009331411796028),(1635,11363757328498919055401),(1636,1441221708136063035),(1637,37783101322569309785456700),(1638,227054990180414),(1639,1044961019980849285),(1640,633902378211985201343145492646),(1641,77378373754332165681971345),(1642,6287809440369910026693316870086665),(1643,1396172513696170031),(1644,990910128676315293),(1645,1031445275376517253),(1646,14905446628855839596585),(1647,981902380337037398),(1648,176480140083262),(1650,2398292928205630521352),(1651,53332488298521),(1652,9408947493957323702462),(1653,572024230267854908),(1654,1108007568553853078),(1655,572024227247931452),(1656,8117535719683770228744),(1657,292768064666279956),(1658,1657386792661942317),(1659,1139547059999326365),(1660,43985028718600),(1661,15385147562958698979373),(1662,1477236207812550661),(1663,139104865722574),(1664,77380661434359819607441570),(1665,34087410802696),(1666,4612194980717128286244),(1667,32988905807892),(1668,8412706209390170570900),(1669,127248630033445839220056089),(1670,262470492037476332790977019913),(1671,633901773084911518937859129489),(1672,2150158270771006118225883240243209),(1673,197366498344998),(1674,8539156906375356124217553421959193),(1675,70126220762169095992148113),(1676,216195324652494856),(1677,13577366650332836921392),(1678,139654017433791),(1679,123159329734855),(1680,193522435891229),(1681,6936804533563708219540),(1682,1130504673687797908),(1683,18858385488),(1684,436893145997934600),(1685,4686036004055785635920),(1686,63475837468670134038831197),(1688,107607016027613452670001156),(1689,119860593524848),(1690,35738289143858),(1691,1139537714687090857),(1692,1711436585126035547),(1693,9298280511169976664088),(1694,76170812710020874381303895),(1695,8523358256),(1696,77380661420849021262217422),(1697,20736843796),(1698,572024230268117084),(1699,210015244755054),(1700,53331682992153),(1701,66498484090639526938181777),(1702,1035883995898126361),(1703,6789217068525882196125),(1704,68916889132202542184530077),(1705,7674638264415596716172),(1706,139101174472756),(1707,9408961004756541432034),(1708,14020088513050138124341),(1709,563017030879158301),(1710,1396277519539568659),(1711,4686036006805302992944),(1712,62871263752303636082950277),(1713,22952239191),(1714,623997043955529854551355359364),(1715,1603411766250586180),(1716,9408979023553499766974),(1717,477902286114187410320435323021),(1718,13577312604388260708369),(1719,4169450602750603173905),(1720,1612350795918622799),(1721,623993416772076007855203000468),(1722,4169459609949858037808),(1723,1049447026616762533),(1724,3732411555168788437774706762621020),(1725,563003285909987388),(1726,9335178527112722612397),(1727,562167573939998182885985502073618254250028),(1728,103366241058963),(1729,34156213151733582917926950),(1730,1153058409375654072),(1731,8707908164913420738729),(1732,27716673618),(1733,55616491367525793297211525),(1734,1121526065091354820),(1735,911223010018767288041026101256),(1736,22952075351),(1737,140204712665245),(1738,1657421977235603564),(1739,1121527164602982497),(1740,1153058409308528824),(1741,7748194939520982107764176275914796),(1742,846783026726225685025485504516),(1743,495452590436966470),(1744,633883637721724649017456173201),(1745,4686022496006420881488),(1746,1010196854899879905402200621122),(1747,1148557009912316094),(1748,58337681405932864185581713),(1749,15385327720139007500380),(1750,38387564200843728251985937),(1751,1477242804748099601),(1752,226504764604424),(1753,1603372184301789285),(1754,1477242804882317329),(1755,1603340847884836900),(1756,68725987041367),(1757,4612194984565418983484),(1758,563012082338471996),(1759,58337607600936672474448025),(1760,9224480049372071608498),(1761,153935184896025),(1762,23019380801),(1763,70126147164347283568476294),(1764,9445881505701805949078),(1765,35737684910105),(1766,9445881514501254799550),(1767,115763834747106866422882312),(1768,1153060608667033757),(1769,1153060609606557853),(1770,1153061708313141438),(1771,1139548160517439645),(1772,13503584176538181550119),(1773,9187347846801680384148),(1774,37783101282034714921148469),(1775,140204377366732),(1776,210015244755009),(1777,77077323035185856701276317),(1778,130307430326444),(1779,9076838537839242788999),(1780,34156213174253781957345348),(1781,5050891988826462662457761843183748),(1783,18790686737),(1784,77380661420850670529659086),(1785,1441220604597739537),(1786,169328817643540),(1787,77078171576397250046582941),(1788,68010194790009567702106260),(1789,881451091072472774498098520085),(1790,8264956589474239512672),(1791,1040457421158785193),(1792,1062975421308903557),(1793,66498484090639526938230929),(1794,170432825663541),(1795,138554371571901),(1796,2695489),(1797,93095184186088637749444633),(1798,15680241429891399680048),(1799,15906668685),(1800,572017632325795902),(1801,15033639008),(1802,9445854497302006735029),(1803,1657454962584191024),(1804,1148557009039925468),(1805,140204713017569),(1806,238057085739056),(1807,7010555477762455486575),(1808,8560320677882342318244),(1809,1441220604597878837),(1810,1121523316177870989),(1811,139654017433777),(1812,609138741206458775317888958598),(1813,1108013067185864867),(1814,314468809833471633322033012780),(1815,99515802632216),(1816,981897982155882520),(1817,14020088505352482988085),(1818,27716673598),(1819,124809335308436),(1820,77380587633858430155210914),(1821,121509860581488),(1822,136349710721158),(1823,11438305440068817715206),(1824,16040902799),(1825,69217939977471082215030897),(1827,270245118056013844),(1828,56631627538470),(1829,563017030140698653),(1830,9335097462319832539309),(1831,27490542469145),(1832,1657386790648406055),(1833,1148555360443572417),(1834,508960090381033492),(1835,4686022496006085288016),(1837,37783470270965980770877486),(1838,1261030437329993745),(1839,227056064061522),(1840,950360688592978068),(1841,1720444885033427047),(1842,1657456062096048208),(1843,138003474841748),(1844,136900472651816),(1845,1657386792662081584),(1846,16643702808),(1847,16710811672),(1848,704536),(1849,1603340847750594637),(1850,16711024664),(1851,1116979029519540358),(1852,252559716987521837668862312452),(1853,8412679160296561352741),(1854,51177306242105847302383458256748167174),(1855,32988905840665),(1856,136905774579814),(1857,1008926177124515936),(1858,8191210155471317213326),(1859,14906410421716555104297),(1860,5608377720134768689176),(1861,11363649242107862130708),(1862,8560118009301034123397),(1863,8744747577974843482260),(1864,71939646596761015184359593),(1865,63140865380791356107833936900438474781),(1866,990907379897245829),(1867,1477236209624916038),(1868,262474118076930293647676858374),(1869,72241877799447149084442760),(1870,117661570228361),(1871,10920927384338698674184),(1872,9076870068535266394247),(1873,62129319977047),(1874,14093884498193834369086),(1875,66498188942734347585355909),(1876,1153061708313141441),(1877,1612356293946564646),(1878,391846156487041044),(1879,1400689310684733478),(1880,1333091880732491801),(1881,227056064061481),(1883,136903559741526),(1884,10773132750418941878293),(1885,13577312588992816218159),(1886,62128916865049),(1887,7121258459653295325332),(1888,13577312604387119996945),(1889,114859316620751259287593005),(1890,7305658333200229924999),(1891,210015244230715),(1892,14610330271413866733609),(1894,7121289988698641997972),(1895,11806335077677747380245),(1896,7464832944337904382840132212473897),(1897,127008962322565),(1898,869294245831614633),(1899,13577312604387119996969),(1900,1819512527936544812),(1901,76473782489586229948162196),(1902,1135026966690889852),(1903,9408979013654069641373),(1904,77078356079875580388155545),(1905,981897982155833478),(1906,927853683961716870),(1907,77078355922229801415622816),(1908,77379554359467531004354722),(1909,68916667739741308687400985),(1910,13134568224772871036973),(1911,115154353768898377913335853),(1912,633902378285772162791825047709),(1913,1022615853111018776673693253695),(1914,14020097521898996146268),(1915,9335178530957926088861),(1916,626464157034187868781952508037),(1917,6494042131851214160008),(1918,9445854497301805408425),(1919,8560329651541726994519),(1920,14315123785353289572356),(1921,1612420065151197254),(1922,7305698876042572267655),(1923,77380587552798587014054061),(1924,1896106160080855138),(1925,77380587633858429484122274),(1927,9408970012505484394658),(1928,812118891499541243854078394372),(1929,3726481021160122458137),(1930,14093884496544566591535),(1931,15237582624166085582910),(1932,11363685274753373192237),(1933,115465993148859566883962927),(1934,180326148710470),(1935,628947897455209185317330993286),(1936,75264155684703894810968198),(1937,14905446628856040898589),(1938,4169459609949857775633),(1939,169877298159636),(1940,16912687228),(1941,574468863360720706075104714918),(1942,1153058409308160169),(1943,136349105725449),(1944,136349710737540),(1945,1661888742552166470),(1946,136354543165644),(1947,9408979013657022922912),(1948,9408843882573826580626),(1949,572019280922140680),(1950,828746454008995975),(1951,58337681405931764137042065),(1952,9408961000907847622825),(1953,8191250689517230866567),(1954,68916667681155480130322457),(1955,495452590638293074),(1956,37783101282035265012547652),(1957,9408979025202364457129),(1958,74357719601440902302277839),(1959,1139511872942481555),(1960,9482747976646218530880),(1961,5050929127934815293999836757803145),(1962,1661890389470289937),(1963,14093884496541143916583),(1964,508942496181723153),(1965,175929444278319),(1966,1148555360443424943),(1967,139100570427549),(1968,508945242477723665),(1969,1544778657351016455),(1970,815249950523097250),(1971,153933305774087),(1972,238052790771765),(1973,1139528916379541661),(1974,4462608014786254092587878518456456),(1975,631424986976103888759909777558),(1977,1112516666678870180),(1978,126455716831366),(1979,20805115954),(1980,4685981958110806933512),(1981,767560909431251638797698744364),(1982,1585329197751697425),(1983,136904499298328),(1984,9445854497301805334697),(1985,1441214007528112145),(1986,1265573624946491440),(1987,837766848812695697),(1988,508960088569397265),(1989,27917492232),(1990,262463238002884740209226858500),(1991,2068969201561778894193766430818310),(1992,13577312604388260847633),(1993,1335320),(1994,15089914069593270730796),(1995,9408979025202230313134),(1996,124809334915141),(1997,508967238280945744),(1998,4169401060404111065148),(1999,633901772789642016570379354272),(2000,869299744127860893),(2001,549703714644382321117173522574),(2002,12101573072442370629649),(2003,9445881522749001294014),(2004,77378373745322217581068448),(2005,10537312390),(2006,1121523316176773159),(2007,9187523510829667180641),(2008,846783026615450633993923690500),(2009,837764099563708551),(2010,210565000077365),(2011,21103786620225480697445307646606786604),(2012,871568124268240326990485913624),(2013,210564060815452),(2014,76775866388575340004229286),(2016,614084758006532751171349880980),(2017,810742502202318983),(2018,227065191194746),(2019,1860114204956024919),(2020,51177306242105847302383458256748224518),(2021,196819964190727),(2022,41376907172466382130741388430533492760),(2023,9445872513899338244253),(2024,1612345298226176041),(2025,463918595743883272),(2026,508960086958481428),(2027,47832916893721),(2028,9445872513899271258321),(2029,13577871053489693007913),(2030,1585335795895246877),(2031,1139547610426122409),(2032,9408956501705730130095),(2033,1860123000981610578),(2034,1711436585126076507),(2035,1148554809681158351),(2036,77379554490089513927573649),(2037,136904499298400),(2038,3023159),(2039,21542658110),(2040,131406673617100),(2041,176477454934023),(2042,15089945617330784911409),(2043,76471347307691621823561876),(2044,274853518764904977228000968708),(2045,1153060608063275196),(2046,15301640288),(2047,136900472733736),(2048,1603336999258103813),(2049,136899398991896),(2050,1116946036653498388),(2051,508967237542608944),(2052,9150630022675604185175),(2053,75264155698159163523211305),(2054,1148554809680863401),(2055,69824827367477),(2056,136902083346496),(2057,23689633812),(2058,9408979015305954599074),(2059,136354475475031),(2060,1261037034668236808),(2061,1459221261091119108),(2063,8117414157133615865989),(2064,62568921720526574835605640),(2065,1139536614974398628),(2066,170982581944382),(2067,16643792977),(2068,70126220681077910661767255),(2069,115458653790277),(2070,67798376576661560934468369624605507650),(2071,9076838540037728886919),(2072,4686036006805437251664),(2073,14905446626656480772125),(2074,1441214007528095761),(2075,123617277219031559224901678),(2076,797172872199217172),(2077,9445881522749001294017),(2078,15101067328),(2079,76775054650753708889211015),(2081,11807303351597028188180),(2082,446468079719978971739744572108268592234500),(2083,6287861445941851303056969931571244),(2084,5838675975),(2085,71939646596699983966314504),(2086,1076416942367760454),(2087,14906410421716554948637),(2088,17614238560737193540154000016475856905),(2089,193520556679197),(2090,119988322697587809748828164),(2091,990907379897245849),(2092,12101573074643205824517),(2093,13208377720165559361615),(2094,1441187617906696221),(2096,9076838533990616522902),(2097,123314344747334449559617602),(2098,14906410425567597305885),(2099,6490650879657268016648745269075997),(2100,12102523333613684621382),(2101,9334863232799689334808),(2102,8560320698775747829966),(2103,2150098845719558013830938960642052),(2104,2150098845719558013830939430526982),(2105,1540401503775940670),(2106,1761304),(2107,27716804695),(2108,1035933475935019072),(2109,136354877923415),(2110,391851654045212697),(2111,4169401045559898611737),(2112,68723839320117),(2113,277330607474187983474303238160),(2114,5608382212191738847256),(2115,15100739608),(2116,1843224),(2117,15100870696),(2118,1144050652378095703),(2119,8412152194057900466201),(2120,386283236050378982394293657624),(2121,8356632563192336193373064015323142),(2122,16644841496),(2123,136354877595689),(2124,76775866388575340004491462),(2125,136904230830104),(2126,7121294481852439077007),(2127,77378373745327715944538272),(2128,56825896815999337094086801),(2129,136904230830166),(2130,76171514145718918536790185),(2131,544748327599101491687795622028),(2134,70126220802706440843501732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba40ba803d002d 0x2de4b783dd1db2 0x2102380ca3d1399 0x10e4b780b70086) (w 0x193430485490bd5 0x25e42958042816f 0xe0c5b980b71dba 0xb5c00082c50e02)) (q (w 0x5d46a54043822a 0x3b74154852b1082 0x17ae5b980b712f2 0x2640a88157029d) (w 0x2a464e41578a56 0x25e4154884102ea 0x17ac5cd81571dba 0x174149800916e6))) (q (q (w 0x27343af8713023a 0xcdc1a28043074e 0x36406a85af007e 0x994124888501c2) (w 0x37c2c581fd0536 0xfe08a82d70002 0x1c9471f80451331 0x7f42c5896f0e6e)) (q (w 0xc0408a82d70002 0x27341c28389058a 0x10e08c870b1356 0x10c124c3491be9) (w 0x1c4c52f87732086 0x99401f81190e1a 0x2a7c24d82ac807f 0x1b9c3a085550e8a)))) (q (q (q (w 0xe2438a87c507ba 0x1c4c3b983ab070a 0xab60e383cc8087 0x170c4b3880d129e) (w 0xc3c2d781fd0086 0x2dfc021c70d1362 0xe240f343a78232 0x17ae1ee8a9f0e82)) (q (w 0x68c17986451e81 0x17aa380c30f020a 0xcf4380888110fa 0x3d2c1d38337069e) (w 0x46438a87c50b5e 0x2a142ce8880874f 0x2dfc150824d107a 0x1dcc1d3834d053e))) (q (q (w 0x46438687130e32 0x1dcc659429f8996 0xd3438687131362 0x1a344d99052874f) (w 0x4744fc87930bbe 0x8bc28680d7074e 0x2e7c6f743a7869a 0x167441e45df9be6)) (q (w 0x196c1d388810bbe 0x21c6dc84cb07ba 0x2a7c43586ec874f 0x3fcc00d89a30f82) (w 0xec433e876b0ee6 0x8bc1a683a70542 0xe142f5401b87ba 0x1dcc7f98c4f0f82))))) (q (q (q (q (w 0xe14165422f87ba 0x79c66a83aa8597 0x1c5408e822f07ba 0xb2c2f587c50ec2) (w 0xe242e08ed883cf 0x47463c8a2903ce 0x1ee43b087151346 0xb2c1ee85eb0f8a)) (q (w 0x68c5628b0283cf 0xc3c2d780d710fa 0x10c33e422f81aa 0x1c040348c79066e) (w 0x3d2c1ee887d000a 0xe9e043801b0b5e 0xe9c286834f1b75 0x7f400d81e70b7a))) (q (q (w 0x101c10b43a78b16 0x8bc24c83a700ca 0x7f4043801b03ce 0xd3c7ce422f8b16) (w 0x142433d43a78a1a 0x9bc5818a4507fe 0xc3c2d783dd0346 0x191417945c19b72)) (q (w 0x16bc7a58f41183e 0x10c02f45df861e 0xb2c0fe83dd0762 0x1f04211404392ce) (w 0x1dbc3b989a30e1e 0x37406b80430ed6 0x17044404043869e 0x8bc4b3865b0086)))) (q (q (q (w 0xa7c06a801b0596 0x6e04385af1e96 0x68c58183ff1329 0xc3c4bc8499020a) (w 0x22ca021c5af1e96 0x177c4288d23066e 0x46408e80d500ca 0xc3c1ee87750e2a)) (q (w 0x1264021888518d2 0x3d2c00d896f12f2 0x16bc132803f010e 0x6e14d900d0536) (w 0x3ec201fc2a9119d 0xe241c282a10046 0xeac1d882df05ba 0x1ee43ba87551346))) (q (q (w 0xb141ee85550f8a 0x2b6a021c85d0932 0x39d202fc5030cd2 0x403442783490086) (w 0x2112021c29b0036 0x2d84380422f9132 0x37fc42c86ff108a 0x1a8c02142658012)) (q (w 0x3d242808f988087 0x2c0c19b83ff0d1a 0x21146a781050e02 0x19142b285cf0dfe) (w 0x246cb8d5710b2 0x361a14fc30f0b5e 0x1bfc34688590b9a 0x348c42283370a1a)))))) (q (q (q (q (q (w 0x182c13284c70346 0x99618785af053e 0x167442c8853104d 0x1f0411782fd038e) (w 0x99440988150fee 0x12640218087061e 0x10e806884f0996 0x8be14d880f109d)) (q (w 0x17c40d383bf0d4d 0x21642b58d970b06 0xb1433385cd0b9e 0x1a1c56a881484cb) (w 0x99624c866704ca 0x1fc41e782930c41 0x38b423885f902ee 0xa7e42e83dd0706))) (q (q (w 0x142414f8a011315 0xa6c33389b50a06 0x1ee214fc8450932 0x21642a78d971f8a) (w 0xd5414f85cf0d06 0x199c132833706a6 0x1a9a132c4990536 0x21646cb85f11f76)) (q (w 0xefe33385cf0d06 0x299a211c1c71c41 0x7c43e1864514ba 0x68c4c482f3047a) (w 0x26d42868845020a 0xc5413280871492 0xcdc1df8499045e 0xa6c33385af0c9a)))) (q (q (q (w 0x14341458844877f 0x199c24c85cf136a 0x3f7c14d8c6f10c2 0x139c42b8849201a) (w 0x2154021822e8517 0x139c42b822f89be 0x15947398d7e8b3b 0x27441078a6f131e)) (q (w 0xa842f886170f9a 0xeb470887bb0f72 0x1b0414d838b0aaa 0xf7424c859d18de) (w 0x16bc26f885510ba 0x213c27388571e5a 0x381a145c8610516 0x108c1fb85830d2a))) (q (q (w 0x21642b58dff038e 0xa2e79685af0516 0x21542ce804304c9 0x139c42b85af09be) (w 0x21c031886510c2 0x10e26f88550516 0x39ba132cfb51bc1 0x8bc69d428b80c6)) (q (w 0x7f418a88610516 0xc648018319061e 0xa2e01186e8845f 0xe94275859d10c1) (w 0x29bc0d38a308633 0x1f344e88565181a 0x17e43dd87b9041e 0x38442aa85f10bf6))))) (q (q (q (q (w 0x216424c88450676 0x108c43085710716 0xcdc031829b10ae 0x219442a86c109ce) (w 0x13ac26f8f2d0086 0xc6411785af07ba 0xeb656f8afa8633 0x27443ff8eef1b35)) (q (w 0x83c2b283ad1016 0x40c42f885fb0bf2 0x12644da85030a12 0x173c33382c507ba) (w 0x21841df88648847 0x1b4c3648fdf10ae 0x3cb4021884f10aa 0x8bc18c84eb09be))) (q (q (w 0x8be1c5888c8087 0x189c3f889d1155d 0x211a18ccde90c36 0x16821dfc67505a6) (w 0x15c611c82451d36 0xc0a2cec4e72135 0xb361ee82ff059a 0xe22e0c6091b99)) (q (w 0x11dc66846178b56 0xb1440447458c12 0xf741a989e68eb7 0x3b245c847c385ba) (w 0x21ac06d8b390bb2 0x1ff44129059170a 0x1fbe1ee878d0f56 0x1ffe5c18c811661)))) (q (q (q (w 0xfdc7dc8ff11839 0xa4c6188d8d0f82 0x351c53b85cd1046 0x17c4427854d2062) (w 0x132c6cb8e2914ba 0x126432685ab0ad6 0x167402184eb1096 0xe7c21b8dea9013)) (q (w 0x20c611b82d51053 0xa6c7f387d71aca 0x13ac427867f1012 0x365c7148007001a) (w 0x15ac26580430b3a 0x18a404c64d0b56 0x211e32686cf1c2a 0x211c432880910c1))) (q (q (w 0x2026275884f0b56 0x15d430d85651f5d 0x1d643ae87cd0fee 0x329c4358b38910b) (w 0x1f3463089a30e76 0x1ff43f987f1040e 0xe743c585f10c36 0xd4c36488851932)) (q (w 0x108c403829b0682 0xf7443084990b9e 0x21942ce884f10ba 0x21c0d782c50072) (w 0x13ac425880910b2 0xa4c5b342078086 0xe741e983d11f72 0xcdc1aa8353053e))))))) (q (q (q (q (q (q (w 0x218424c85cf100e 0x21c10386610cba 0x2194425859d109e 0x202442c80430072) (w 0x21ac822420789d6 0x26c44d18aab1fca 0xfcc3f987f10fea 0x30c44578bd50c4a)) (q (w 0x21741ee87ff104e 0x173c24c830b1092 0x5fc618429f90c2 0x3ee43df87f70c4a) (w 0x108e43085cf0932 0x1434422836b1aa1 0x1b2414f48498a02 0x34ac14d429f8846))) (q (q (w 0x173c2118849053e 0x219410388610932 0x212c40488590072 0x1674275884f0086) (w 0x2dcc7e642079cde 0x12640038a11108a 0x366436b860914fe 0x153432682d70636)) (q (w 0x81c152867f074a 0x16ac2b580431096 0x38c214fc59d1b2e 0x7342c185e916e6) (w 0xa6c304860b18ba 0x1fc442289d11bc2 0x3e4c24c8e6b1422 0x10c4258207054a)))) (q (q (q (w 0x365c2f885ab0ad6 0xa7e14f80870b3a 0xebc54f834d1f29 0x1d9415283dd123e) (w 0x1fec3ba89b10f82 0x126476b87fd0fe6 0x167414f88590b9e 0x10c103884b10ba)) (q (w 0x1aba14fc4eb10c2 0x1122211c60b1eca 0x6bc0ec46af9646 0x3fc04341d9858a) (w 0x1fee76c82fe81ff 0x38c214fc4df053d 0x9142d182cf09f2 0xc6c7268acb1e16))) (q (q (w 0x19c43608a630c16 0x15ac2d58d971fce 0x10c275885910ca 0x81c1d28f930b3a) (w 0xf7c430431b853e 0x17c4425829b0716 0x81c021859d1b2e 0x81e275831b10b2)) (q (w 0x340218dc1f51789 0x14b443a43df8d82 0x219401c8e7089f3 0x15bc14f804309d6) (w 0x271c58d4043840e 0x29c1d0816c840f 0x31745b090a0853f 0x3be077812d053e))))) (q (q (q (q (w 0x2bba222c00b0889 0x259c66e459d8716 0x2342404c3b118be 0x202640488cd1166) (w 0xc6a3d2cfc70f49 0x3c5b0837506c6 0x55c0ac86b8801f 0x23440f388d48637)) (q (w 0x412a424c8cd118a 0xd3c43a484b80e6 0x97404f488591ee 0x3b8a04fc0c5017e) (w 0x3bac49540bf8022 0x22be5c4870a911b 0x2fa45ec9b31de9 0x11ac2134015802a))) (q (q (w 0x109e3f98785091e 0x223449a80e711ed 0x17e4708446b8086 0xc0c7d684d0911b) (w 0x209440f8761154e 0x2092268c38b155e 0xe2c55784d10a6a 0x16ac2b586ae89a3)) (q (w 0x134633384d08a6b 0x1abe30485431565 0xbec46bc62f2001 0x1d843e689b105fe) (w 0x24f4412881d0eea 0x199c4a084d1155e 0x235c16642fb8716 0x150474142cd85fe)))) (q (q (q (w 0xe0c14d8aeb1f4e 0x25b41d78ae9034e 0xa942b58d0b0ede 0x1984463803900e6) (w 0x21c326830f0cbe 0x139c26f892b11f2 0x3882268cb3d0086 0x25b433e81a7066e)) (q (w 0xe430b8073054a 0x2cf426f892b118e 0x139c47c808709a2 0x15ac56448d78086) (w 0x1e7c0f98fbc923f 0x2b2c08380f3181a 0x3fda4b7cd171fee 0xa4c1598ba301aa))) (q (q (w 0x1594600876c930f 0x1a5c32483ab1c6e 0x3cc5248531066e 0x1e5c3cf82d1096e) (w 0x25bc0d381c5130e 0x3d6441b891f1ffa 0x29947a5829b0716 0x193426888d70b5e)) (q (w 0x139c47c889f010e 0xeaa268cb3d0086 0x3e2a298c34f1fde 0x24f40d3805d15c6) (w 0x10c5e082250456 0x20346fe46978b5e 0xc04161862b05ea 0x1c3438589b11356)))))) (q (q (q (q (q (w 0x25be571893c91af 0x18140d381c70eda 0x47402e8065045a 0xf7434b81dd11ae) (w 0x16bc59e8941010e 0x139c47c834f0086 0x21da34bc4d1169a 0x1c0619b834f0e02)) (q (w 0x1f440cd88131019 0x173c57185750f46 0x2c0c49e856507fe 0x68c0d381c71e82) (w 0x1c0426f892b05fa 0x16bc3268a650dae 0x23e42688b4d167a 0x181217ec08709ce))) (q (q (w 0x1db438688d797f2 0x71c4b7498787ba 0x7dc34b4989834e 0x355c211826104b6) (w 0x261c4c48c131cc2 0x177c2988d230712 0x250444f82fd10ee 0x1a8c02184df1256)) (q (w 0x193453286d70e02 0x13445a68b3d0b5e 0x7de04384e711f2 0x1e7c41b90390f2d) (w 0x35408380f30b8e 0x299436b870103ee 0x23e4043864d0b5e 0x2d3459e804309ce)))) (q (q (q (w 0x108c6ab41f789a2 0xbe46098e6106ea 0x75c59e42619b0a 0x10c0fb88c700e6) (w 0x25b217ec4e711f2 0xbf419b82f9034e 0xa9427a8877020a 0x21c0fb88c700e6)) (q (w 0x2cf402184e711f2 0x25b20fbc4d1169a 0xbf6152804300e6 0x317429580990635) (w 0xa6c5b9860b1d06 0x168424085f105f6 0x2e5c54a81dd0b4a 0x69c17b86410c8a))) (q (q (w 0x227c326833705fa 0xa9403986610cbe 0x231c27a8877020a 0x2cf447c81f7061e) (w 0x2d3402184df1256 0x75c04384e709a2 0x7dc18788c700e6 0x10c27388f9167a)) (q (w 0xa9c4b641f7810e 0xa9c7c28dee85f7 0x173c5fa8837093a 0x231c30b8949127a) (w 0xc2c2d785ab0cba 0x21c0fb89450012 0x268c69842fd8086 0x1c34385831b8f9a))))) (q (q (q (q (w 0x24f40d8811d0847 0x250418581a7079a 0x10c0398115108e 0x21c0fb894505fa) (w 0x169427e85a08363 0x8245fd872a879b 0x1cc26583cd03ba 0x15d45f6811c8413)) (q (w 0x15942b5893d0b9e 0xbec41b817f0412 0x10c4a280730362 0x193470a83a513ca) (w 0x21c0fb82fd0fae 0x82678488108363 0xcdc58486e31a2e 0xc6a17dc5cf173a))) (q (q (w 0x33e4386870b07e6 0x20dc037849d1bde 0x159476a89e905f6 0x167a17dc9410c8a) (w 0x1c441ff87f71cca 0x1bc24e8def042e 0x3afc0838c348637 0xaf43cb8f2103e2)) (q (w 0x173c17d831b106e 0x132c4a280090616 0x193470a89e50086 0xbf43eb829b074a) (w 0x6c4463808703ee 0xbec156893c85f7 0x21c18581b1118e 0x4540fb82fd108e)))) (q (q (q (w 0xc2c15641b18086 0x7cc3cf41f7810e 0x3afc7de810701e6 0x42b45848c0d0012) (w 0x141c52242fb8012 0x6c60d890a285fb 0xc6e14e81ab1d61 0x351a0d8c4e70361)) (q (w 0x137c4a489351b9e 0x1f5c36785f10536 0x1cc2d58d991b2e 0x6c402181fd0406) (w 0x80e73480870616 0xac43228a5d0b19 0x3afc6ed879f047a 0x241b58105148e))) (q (q (w 0x16bc80682fb038a 0x21d2268c64d0616 0x24b40d384d10b96 0x7dc17d89351272) (w 0x16bc8068fdf09be 0xc2c0d8864d0406 0x3f1c3e54203810e 0x17c410785650aea)) (q (w 0x6c424c85cf2062 0x35141c88aa289fb 0x36e432d89b915de 0x13f44b388810a1a) (w 0x13441ee858b0cce 0x403417d81a70036 0x6c402182030b5e 0xbee32680870616)))))))) (q (q (q (q (q (q (q (w 0x13f64bc88b92051 0xe441c78ab51369 0x14346dc865b15de 0xbec4a988790932) (w 0x7dc26884fd0cce 0xf742d78fdf0036 0x6c40218203010e 0x21b45de882c83ef)) (q (w 0x37bc6908b350616 0x172438587b90706 0x211c14d89491f8e 0x80c04380090fae) (w 0x10c0fb81b1022a 0x126c5c98dee85f7 0x13f60d8804309a3 0x1c5459a8bf51059))) (q (q (w 0x13f44448b010f8a 0xbec32e80090616 0x21c0fb81b10086 0x1fdc3f68ed089fb) (w 0x1c4438a87ef0f1e 0x2cd424c85cf0f36 0x220443e887900e6 0x1424281850d10da)) (q (w 0x16ac1ee858b09fa 0x80c17d86171292 0x80e0fb81b10086 0x14c61c189bb05fd) (w 0x96427e8d7715a1 0x36845c7853107a2 0x376c12082c30c8e 0x80c1b5810511ea)))) (q (q (q (w 0x7dc17d85ab0cba 0x21c021830b0012 0x80e24d883c83ef 0x133a120c5571602) (w 0xe2416642fb895a 0xb2c4a18db9148a 0x240c4bc88d112a6 0x2fda27ec65b07ba)) (q (w 0xbec27e8b012056 0x1fdc3e28951042a 0x26ac4d187310f12 0x1c2c38887150f9a) (w 0x7dc6cc811d0e1a 0x79a298c0430362 0x1dd43e687f704a2 0x1cc3e287bb0f7e))) (q (q (w 0x16363c7880884a3 0x235446482510aa9 0x2d8c46088cd11a2 0x162c6cc853100e6) (w 0x94602181f70362 0x17c415085d70c41 0x1e2c4688b631092 0x230446a880f0536)) (q (w 0x1c2c3f88b35023a 0x132c0fb81b10b16 0x91c0f345318086 0x230446688d518ba) (w 0x12643ca808700e6 0x21c45081050b16 0x327c22384fc83cf 0x15043e687311a66))))) (q (q (q (q (w 0x2cd4264870d0e22 0x259c4688e3b00e6 0x1e2c305860903ce 0x38ac0fb8fc70536) (w 0x268c17d89ab0c9a 0x41412886610a62 0x6c402184cb1142 0xc9c57141e7810e)) (q (w 0x363c4a888fb148a 0xa743c487f70f8a 0x1c343888715052e 0x23040398b3512da) (w 0x7dc1ee88ff1206 0x10c0d88db90cb6 0x17ac1ed8c2684a3 0x1c4c3b9870f07ba))) (q (q (w 0x1fdc10a87150f8a 0xa8446743278e22 0xc9c59a8849069a 0x36e432d84cb0932) (w 0xfac74343278596 0x34cc3b984470f1e 0x2cd405b8b730e26 0xb2c193896711a2)) (q (w 0xf742c58db904a2 0x69c4d58f5f0cb6 0x4147e3829b04c2 0x38ac32f81b10086) (w 0x132c32681e70cba 0x1e644834251810e 0x69c12888d512f2 0x7dc7e3829b04c2)))) (q (q (q (w 0x193432e8e2b020a 0x21c0f3865f1ebe 0x1632128c0430996 0x2fc4248447069a) (w 0xa6c06480b716e6 0xb2c6dc880f000a 0x230446688d500ca 0x46459a811d18f2)) (q (w 0x3d7c128876b0e16 0x79c32e865f0cb6 0x7dc04383dd0b16 0x6c402184cb026e) (w 0xc6c56788e2816f 0x140c33489b4817f 0x3d7c32f88a083cf 0x6c35186d684a3))) (q (q (w 0x7dc32685af14ca 0x6c42a6804304a2 0x21a05bc0b7010e 0x137c235426184a2) (w 0x6c40fb854d010e 0x68a18dc0b71cd2 0xde436b43db820a 0x105c7a7879e87d7)) (q (w 0x16941158e9d0dae 0xa0c306860b1d1a 0x11ae08281a303e2 0x68c179860b07d5) (w 0x15342358645020a 0x21c532830f03ee 0x6c418d85af0c9a 0x13f6082808687d7)))))) (q (q (q (q (q (w 0x12642aa8ae30f75 0x135449a8939125a 0x3a4419b83790dae 0x2df4179823d034e) (w 0x191427e81a31826 0x15341f5820f0c7a 0xc3c05b81f70362 0x16bc326808714ca)) (q (w 0x11ac6cb40b78636 0x7dc0d8854d0ad6 0x19340438a65061e 0x2de05b831b0b5e) (w 0x1b5a18dc28d07b5 0x68c17983790742 0xc6c10784fd0c8a 0x19342d7830f14ca))) (q (q (w 0x7dc0d8854d010e 0xc9c46a41a3816e 0x412c039820f91a2 0x212c460431b8b16) (w 0x137c1288eeb0636 0xe0c0d880871b2e 0x7dc02181a3016e 0x1d843e682cc8637)) (q (w 0x2fc30d87fd0fe6 0x23ec48384990b9e 0xb3647f88c11206 0x2e6c5b981570029) (w 0xa6c30481578012 0x94477582cd1796 0xe0c0d884df020a 0x17c40fb80430346)))) (q (q (q (w 0x21c05b828d16c2 0x4140ab42cd8012 0x24043828d16c2 0x55e18d80b70c12) (w 0x5a40ba8b8f1a05 0x121c242847503ba 0x34743d08fbd0662 0xb342b581570746)) (q (w 0xe0c326831b051a 0x7dc02181a3016e 0x3f5c10788c082af 0x16ac26f82511dd6) (w 0x6c4043858b02ae 0x10c0d180b70706 0x4422240b783ee 0x6c475e80428023))) (q (q (w 0x414c301878e82af 0x240c4b38881209e 0x268c3b987c502ae 0x1e6c38587130e2a) (w 0x2dc1ee8073166a 0x55e02181b103ee 0x23041ee86fd11a1 0x1f143898773119a)) (q (w 0x35744fc811d0e2a 0x6c41ee858b1356 0x2dc43681f70086 0x35c4fc41698e4e) (w 0x5a43858119023a 0x233402183dd0f26 0x57a0b4c0b710da 0x272c71f415f8a0a))))) (q (q (q (q (w 0x47406b8065176e 0x1d8438a89a30232 0x5a482987c50f72 0x55c436865b02be) (w 0x10c05b83dd0b16 0x402c49a41578362 0x55c77588f7118a 0x7dc0d880870086)) (q (w 0x3bfc481415789be 0x3b3c08c416991ee 0x3f1c3d2876b0e16 0x27e45ab41a38716) (w 0xcec28583ef0e76 0xeac83382a10532 0x26ac63883dd15d2 0x29044e88a6f1852))) (q (q (w 0x472107c38b0932 0x2dc43c9825193f2 0x1dbc3b9870f0f82 0x31c46148a6f041e) (w 0x126452089ab13a2 0x68c4968931126a 0x22020d1c38b07ba 0x5a40d188751dfe)) (q (w 0x7dc0d8804309be 0xa6c0ab85af016e 0x6c42a686d7123e 0x21c532830f03ee) (w 0x5a60ab85af0c9a 0x16bc043830f0559 0x24d437f892c8347 0x83e49c887511ee)))) (q (q (q (w 0x3d2c00d81a309be 0x55c2d781690d46 0x7dc0d880870086 0x17e455a40b7816e) (w 0x914305829a82af 0x5a62f883231156 0x168c34e84f70029 0xf320d1c6710d82)) (q (w 0x5dc7fd8f9f0cc2 0x3c4c43a852d06e6 0x7747ef86cf118a 0x1934702830111ee) (w 0x4351889b058a 0x4542a680b705ae 0x1f1c55241b18086 0xe94496867f058a))) (q (q (w 0x47ef88c500e6 0x10c08a80b705ae 0xa361a38bc683ef 0xb5c00081b11259) (w 0x3adc0218115016e 0x10c08a82d70002 0x475b41b1816e 0x10c08a80b705ae)) (q (w 0x1d0c2268ca0855b 0xce45808c290f02 0xa3453789350932 0xf742c588f70716) (w 0xb5c00089310cfe 0xa360218115016e 0x3f7c46287c71d15 0x2094156828d074a))))))) (q (q (q (q (q (q (w 0x297c3c487c10ed6 0x1d743af89ab0ec2 0x19fc16281b10eb2 0x2dc16b8001125a) (w 0x21d20d8c043022a 0x40fb88f71b96 0x10c08a80b705ae 0xb5c000889b070e)) (q (w 0x1b040218115016e 0x2eea0d8c1b10536 0x7de5e082111f86 0x1a4c240860d1b32) (w 0x36342248cdf0bce 0x365c26185190a52 0xb5c00084e71256 0x6c40218115016e))) (q (q (w 0x120430681f6851b 0x29fa0fbc0b705ae 0xab62b580071da6 0x68c2f2832b073d) (w 0x91430a89df1a02 0x16ac2b58f070c9a 0x12d43398dc0859b 0x16042f28cde8637)) (q (w 0xb3411e82d50636 0x74c1088f21001a 0x366478381f7055a 0xb5c000889b0c9a) (w 0x15ac0218115016e 0xa2479541f78b56 0x84630a8e272132 0x7cc21d84b7077d)))) (q (q (q (w 0x12043068bc1048a 0x231469b81c90422 0x1b3c36088f701ce 0x226c32681f70cbe) (w 0x24d46cb85ab0ad6 0x40d884e71256 0x10c08a80b705ae 0x25c446240e7851a)) (q (w 0xf943ae81f30f12 0x9140ee83bf161e 0x226c240860d1782 0x24ac49a84991b2e) (w 0x2dc16b800109ce 0x1b945738043022a 0x12fc1f6856b0b56 0x7de0d880e70892))) (q (q (w 0xb5436783610d39 0x29fc805800d11ee 0xb5c000864d118a 0x15ac0218115016e) (w 0x68c30a42898b56 0x15c2166c23d0656 0xa2416682391ea6 0x19cc18d80cf14e2)) (q (w 0x1b9425f81f719be 0xa3407385350892 0x139c4958d97126a 0x226c0d8856b0b56) (w 0x2dc16b80010c9a 0x52067c043022a 0x244a073c51d0a5e 0x6c60348a9916ee))))) (q (q (q (q (w 0x6c2067c4df019d 0x7842f141b181c2 0x1464294801483ef 0x2a92144d0150473) (w 0xc02033c0e100ce 0xb143b087550f86 0x10c61580b6851b 0x137c0678939059b)) (q (w 0xc9e32f8ac28637 0x7dc06c885f1f19 0x1cc5da81af03b2 0x76616281b107ba) (w 0x388a0fbc349045d 0x199c1c58aaf1446 0x31c5ba8d72845f 0x1d4c41a871302ea))) (q (q (w 0x2bd416e82930552 0x389429585cd034e 0x2dcc66f85810a6a 0xc6c43a82c505ae) (w 0x3f9c8368349074a 0x24d424c856b0b56 0x365c2f8822f0536 0x10c05b80cf1272)) (q (w 0x8be26f84e71256 0x15040038deb19bd 0x1b24806839d1c52 0x2dc16b864d1fce) (w 0x24ac6cb85ab0ad6 0x137c11788f709ce 0x77481f8bc08657 0x26ac4e683010706)))) (q (q (q (w 0x23147148b350e16 0x10c05b82c50c9a 0x24ac6cb85ab0ad6 0xc6c43a817709ce) (w 0xcac26f822f11ee 0x1eb42618b488663 0x18340f990a5179e 0xc9c10883cd0866)) (q (w 0x33c3268efd062a 0x365c2d5856b1136 0x21d40bb84e71256 0x137c11788f70636) (w 0x37d2108c3310656 0x3c52117c6870e9e 0xc6e1c885fb146e 0x85c38580451511))) (q (q (w 0x1d7a193c065023a 0xb1455c432b95aa 0x24ac49a8499016e 0x1cfa198c4df09ce) (w 0x2b4c30d862504ea 0x297c4d887f71d86 0xe1e2e787590eba 0x1ff419882770eb5)) (q (w 0x2cd474c439f816e 0x26c47618ad3073e 0x1ff43f987150eaa 0x24e42e789310b16) (w 0x8444968327019e 0x139c49589350932 0x10c05b82c509be 0x2fc4f1439f8662)))))) (q (q (q (q (q (w 0x2fe16283dd176a 0x3a6473c80d91761 0xb1419383dd017e 0x245c32c8df48747) (w 0x173c1ee83a30682 0x3a621d1c2c5064e 0x205c5698891017e 0xe8c3a887550fa2)) (q (w 0xcac16283270b9e 0xcc41cf86251ca2 0x166424c89310b16 0x24b406789390b9e) (w 0x24ac05b89350422 0x2fe26f804309ce 0xb140d8879d0c3d 0x40c400d42119b72))) (q (q (w 0x2fc02185bf119a 0x2c045ae87ba864f 0x842195c50907de 0x2fc05b858b064e) (w 0x10c19584990b9e 0x84602184991a92 0xd0444586ab0e19 0x178c164811d06a6)) (q (w 0xf7403981af100e 0x3ba2164c2c50362 0xd2447f86d3062a 0x39e2193c0b7066e) (w 0x1d8438a830117f2 0xef4117881701b2 0x8c44a088cd064e 0xb141ee858b0b86)))) (q (q (q (w 0x8c602180b7019e 0x1d641c3842509ad 0x10d437487251c7e 0xf7408e811900ca) (w 0xcae16281b10b9e 0x26c440686291b11 0xcaa198c70d0e16 0xb24198811901b2)) (q (w 0xc0413b8e988657 0x26bc08c870b1356 0xe162800301b2 0xcc616281b10845) (w 0x1d641c387cd17e1 0x10d437487251c7e 0x47408c806505b6 0xd4c1a080030662))) (q (q (w 0x84416482310656 0xb141ee858b0362 0x2dc0048043017e 0x120441441b18b9e) (w 0xb5411a8bc11f7a 0x33c0038d65046e 0x38a400680b705ae 0x15ac05f84cb0b56)) (q (w 0x293c00d42118c9a 0xb2605f80430b5e 0x464580850920a1 0x1d7c38987c1023a) (w 0x365c10881dd0602 0x36e416488c9119a 0x2dc16283dd0932 0x84602180bf0362))))) (q (q (q (q (w 0x37d40b483530e6d 0x1c343858a5f13a2 0x30ec39284350232 0x168401e8a5d1c7e) (w 0xc040ee82771e42 0xf74326858b139a 0x2fc26580b7058a 0x5a62b585af0086)) (q (w 0x8b41e781c313d1 0x23e415e8189062a 0xcdc2d78877106e 0x3bf216ac0b70692) (w 0x139c16a432b8da6 0x69c63b42d58012 0xb5473e8ae1048e 0x174037806501b2))) (q (q (w 0x1c4c4ec811d0232 0x5a43ac875f14be 0x2406782c507ba 0x8447ff85af0086) (w 0x5a62b580b70362 0x8c419380e1045d 0x2dc2de85c31282 0x5a47f542318086)) (q (w 0x241088fff0462 0x6b444b41698362 0xf7439d89e30f92 0x26ac18081df1346) (w 0x139c4a04211858a 0xf9c2884215842a 0x1bb43d88569153e 0x175406c8b390dd2)))) (q (q (q (w 0x2b4c68381ad0d12 0x8441a082c70cd6 0x27646638c99042a 0x26c44d587f70f8a) (w 0x1c2c388871514be 0x5a4039811d0e1a 0xb141ee858b0362 0x5a605b8043017e)) (q (w 0x6c606f8355045d 0xa343d587d51a61 0x2ed403381af01b2 0x344184215858a) (w 0x3f9c1568a7f1aca 0x2d3424c82c88463 0x2352146c0cf02d2 0x5a45a6828d1d7a))) (q (q (w 0x25e20b4c043019e 0x225a146c169019e 0xf7439d89e315e2 0x5a4378896701c2) (w 0x331c02180bf016e 0x2dc162870b0e96 0x19c1f042ad851a 0xab47e385ab12a6)) (q (w 0x5a416283dd0b16 0x2fc2e48391071e 0x19e021828d016e 0xab60b485af11a1) (w 0x2f3c16e81a72159 0xc5441e8b9d066e 0x240c44088d11bde 0xb3405b8169058a))))))))) (q (q (q (q (q (q (q (q (w 0xab4715828d0086 0xb2605f84cb0c9a 0xb561a98f190d0d 0x3f1c385874b0591) (w 0x17241c18067055a 0x19e14680bf101e 0x8461628cc70421 0xf7466389e31be9)) (q (w 0x19c14d42c9858a 0x152430486ba80cf 0xabc1ce86c91c76 0x22040ecc1d91206) (w 0x259c4a980731682 0x2dc16285ab055a 0x2fc033828d02d2 0x259c0ec429b8086))) (q (q (w 0x6c46882cd1102 0x10c05b80670d46 0x7660b4828d017e 0x254c2b582311b2d) (w 0x33c16b864d03b2 0x2dc14d81690996 0x19c35180430036 0x6e0b48b3d017e)) (q (w 0x1b8a021c30f010d 0x38b2033ce6313a6 0xe2c57f40b78baa 0x6cc5f240bf858a) (w 0x752067c2a10ba6 0xe1446f416983c6 0x20943f0838c83ab 0x8c61b5808683b3)))) (q (q (q (w 0x2b6a146c30b010d 0x2a84731429b8a1a 0x18942fb82aa855b 0xda417842af8c36) (w 0x1d8457642cd839a 0xc3e248854e8617 0xe742a3810f0dbd 0x40c604410f82ee)) (q (w 0xcc66968086864f 0x34221b5ccaf1d75 0x330466d83f917ce 0xe360ba89270112) (w 0x34821cfcd79010d 0x34321d1c7730f82 0x50c0b743bd990e 0xb44043414382e2))) (q (q (w 0x19a42818ad882e3 0x232c75188d085a3 0xefe26f88c50036 0x9fe0b6827f0179) (w 0xf361d58ccd0ed5 0x21a082c105214d 0x58465843098612 0x5864f482bb1526)) (q (w 0x21a15dc375010d 0x268404341bf837e 0xbc6178808686eb 0x21a17ac2f5010d) (w 0xd7404342f385e6 0xda61b4808686bb 0x21a17bc2f7010d 0x3ac04342f985f2))))) (q (q (q (q (w 0x3ce079808681d7 0x21a175c2eb010d 0xbb40434107820e 0xc1e183808685db) (w 0xdf20e2c1c5010d 0xb94043437d85ae 0xb9e173808685cb 0x21a167c2cf010d)) (q (w 0x71c043436386c6 0x7360e68086838f 0xc7a0e8c1d1010d 0xb5c18e431f85ae) (w 0x74e16b81d2863b 0x21a174c2e9010d 0xde404342ef85de 0xdde1bb808686f3))) (q (q (w 0x21a1edcb61010d 0x2b2c043402b8056 0xf96610808687c3 0x21a1f3cc0d010d) (w 0x12ec04343eb9826 0x109662180868847 0x21a21dc801010d 0x1d9c043444599b2)) (q (w 0x11ae4fd80868893 0x21a23accbd010d 0x353c0434487995a 0x12ee53e80868923) (w 0x21a27bcbf5010d 0x376c0434519924a 0x14be6fc80868a3b 0x21a298ca1b010d)))) (q (q (q (w 0x2fa40434535915a 0xc3618680868ae3 0x21a2c6c8a1010d 0x3a5404345998fae) (w 0x90e12180868b3f 0x21a0c8c191010d 0x149404345a198ba 0x168e77080868a4b)) (q (w 0x21a2d2ca2d010d 0x3d7c04340f781ee 0x16be72680868b57 0x21a2decef1010d) (w 0xb5c00045c3933e 0x32e16b80ca8003 0x76a2e5cff7010d 0xb5c83541db85ae))) (q (q (w 0x11fe23f80868bbf 0x21a2f1cedf010d 0x333c04345eb9c02 0x187e78580868c2f) (w 0x21a031c2d700c5 0x2fcc04346219d9a 0x196682b80868c9b 0x21a32ecb4b010d)) (q (w 0xcbc043465f9492 0x4060808086865f 0x21a330cdc7010d 0x38bc04346979162) (w 0x1b5e72180868d57 0x21a352c6a5010d 0x3dac04346df9a4a 0x1c0673080868dfb)))))) (q (q (q (q (q (w 0x1f1a07dc0fb010d 0x334c043472585ae 0x1cde71080868e4f 0x9ca3a7cd81010d) (w 0xdb4043427385ae 0xdb63ff808685af 0x21a077c0ef010d 0xb34043400f801e)) (q (w 0x21e0828086859b 0x4161058bef0855 0x523adc06f2031 0x1ae228dc51b0a56) (w 0x19c43bd8fa70346 0x1b3c44d893b146a 0x1e2e1c789bc8ecf 0x1e561628a890e95))) (q (q (w 0x24bc0f182c51c9d 0xc54462828d0036 0xdcc19482de8f2f 0x4541e98799866e) (w 0x20d23cec6cf0f2e 0x5dc0bf83291032 0x6c49781e3022a 0x24ec7578b0e8f43)) (q (w 0x6c49781e30d92 0x1e6475289388f4b 0xa4c1eb83d90706 0x1d843988825152a) (w 0xb1408a8b0f0eba 0x1e8400d892f03c6 0x382a3aec7970f4a 0xe6e1eb83d90736)))) (q (q (q (w 0x290c41a8b1f1255 0x2a5439987c106be 0x276443a839b0526 0x1e721afc2c51136) (w 0x24ec1af89390ef6 0x226c3d087a50eba 0x24bc0f182c50f2e 0x24d40fe8e7b0036)) (q (w 0x2bb41c1879c86bf 0xd943d0872b1356 0x6c49781e3058a 0x278a1cdc93506be) (w 0x24c41b2872b1356 0xb8400d892f1216 0xe6c49c8cc7058e 0x3bf2163c2c506be))) (q (q (w 0xca43928dd30c6a 0xd7e49c86cf074a 0x140430d8b650481 0x1a6c34e8bcd0b9a) (w 0x139c49584990f32 0xb143cb81151136 0x28d42f986350d9e 0x24aa120c01b125e)) (q (w 0x90627382410622 0x24bc0f18795058d 0x195c2cb43118036 0x1e5c44d8311118a) (w 0xe6e3338a8a86cb 0xe6c49c82411269 0x28d4162836510ea 0x1a0c15642419d6e))))) (q (q (q (q (w 0x398c41287551f92 0x3f2c311861b049e 0x126416287dd0fee 0x208473143658be6) (w 0x1b2449c893b06ca 0xcac7c0892b0d9e 0x24b449a8311118a 0x1e5c00d892f1216)) (q (w 0x108464742418482 0xd7c38a8a6b023e 0x186c6f487fd0fe2 0xc4424c8567118a) (w 0x139c49581150482 0x17cc70842418be6 0x1aea188c4990716 0xcae32886bf11b2))) (q (q (w 0xd7e33c82cf0c91 0x146417c85011b55 0xd9419b8ae286cb 0x2f0c2d043658b9e) (w 0xd8c17b439b87b6 0x99c4524363859e 0x10861f5858484cf 0xb9c26484610b0d)) (q (w 0x33b2230c3f70c8e 0xe744bf45198ca6 0x1c9619e90368caf 0x6ce1a981b30c61) (w 0x4740328f5b0c09 0x2c043e287750e2a 0xa641528e988c63 0x41cc19d834b080e)))) (q (q (q (w 0xeac1818ccd075e 0x1824195475d9346 0x113c7c880748f2b 0x101446e862d1912) (w 0xe0c3ca89611306 0x24844b590670eba 0x268c4bb8499074a 0x251c32d815f14d6)) (q (w 0x1dd43dc8cff0a92 0x1ef455587c50ec2 0x12642ab87bf0fee 0x25ac49089770c62) (w 0x251c280859d12fe 0x35e06b89c4889f 0x3bb22cec6291c95 0x9c15f424f849e))) (q (q (w 0x26c44948b5d18b2 0x18ec17a42bf8b9e 0x20fc6328c9c8c63 0x18fc2244237846e) (w 0xde427e852d1db6 0xb141a38d348ebb 0x34d43158cea8f33 0x22bc08c462b8716)) (q (w 0x13e449c479d81aa 0x215227cc349068e 0x24da18bc797062e 0xf3a3cbc92f0036) (w 0x39ba0c7c2b5031e 0x39c23d2c937022a 0x2d6c41a47ad822a 0x1f0e0ea8f008f63))))))) (q (q (q (q (q (q (w 0x1a6c0738f5d06cd 0x2942073c6710d32 0x39bc49b47c78552 0x1d5e0b887568f93) (w 0xea3e8c17105e5 0x73e0e7858704d6 0x1d32135c4f911ed 0x30f227cc3550a1a)) (q (w 0x12d400847d78a0a 0x145c2214011896e 0x27444d18b1d09a6 0x145e31b8ce8896b) (w 0x28623f7c3970d6d 0x2c923ffc9a313a2 0xb8a400c5f50816 0x1c6452f813f0042))) (q (q (w 0x4fe2f987fe8043 0x1cfa38cc1cd05ed 0x352a404c6e901b6 0x126470848198a56) (w 0x422c1df88c69053 0x192c1ef43bf91a6 0x20b6247861a87bf 0x3aaa418ce511d55)) (q (w 0x1a7a423cbdd04e2 0x212633286271ace 0x122c2398f2f17a5 0x25842028f350ac6) (w 0x10f421989370002 0x1374368852109d2 0x3fa2425c18309ce 0x364449b485f8a72)))) (q (q (q (w 0x54442f899c90db 0x23b46e883731d1e 0x60c42580d514a6 0x421c368852109ce) (w 0x22d4231484b89d2 0x28bc4f78fa888c7 0x19d427389370072 0x15345ff869d0bca)) (q (w 0x14841408009074a 0x20ec4b042818da2 0x139c031907a9113 0x76c1e18f36913f) (w 0x1bd42d98a2f03ba 0x386c4d485e5077e 0x1484004889f12fe 0x18c4b0840506c2))) (q (q (w 0x76e5c6828109ce 0x122c2f88f330c35 0x423429b85630d76 0x10144bb83c30766) (w 0x26a41df846312c2 0x17345c6806312c2 0x54339869d0d32 0x1b44290884b03b6)) (q (w 0x76e27484dd09ce 0x24da140c47b1e99 0x2ffc2f383c38072 0x60c27384dd0a4a) (w 0x118e36881db1aaa 0x14e400a85e50785 0x27a41ea8a57019a 0x2426e84e708c6))))) (q (q (q (q (w 0x19cc6aa8bff0b1a 0x149436885210a62 0x52066c1db0306 0x32bc83741838bca) (w 0x248c5d18cf3007a 0x11d43a7859f01aa 0x15cc0d3802707da 0x31c417f862f0aea)) (q (w 0x25ac34e863f07ba 0x41c201ec58d1106 0xeac5748bdd00ca 0x1dac4128119023a) (w 0x1d7c4d587610e26 0x41c20edc38b07ba 0x2ba408c8bf9192e 0x1dd438a89d10756))) (q (q (w 0xe2c1ee87d50f96 0x220c1c581db007a 0x25ac482895512fe 0x173434e86650b1a) (w 0x3342908bff14ea 0x235a01ed08909ce 0x2a020edc3dd0e2a 0x1ecc40f81db0f56)) (q (w 0xeac574834b0532 0x3fe20edc38b07ba 0xc0c638902d18f2 0x11c478b870f0fee) (w 0x3fcc65489ab13a2 0xf743b5876f0ee2 0x220c0ed83c38716 0x3d6441f81810eba)))) (q (q (q (w 0x25544bf89770716 0x24dc431896b120a 0xf436686c309d2 0xeaa01ec1fd019a) (w 0x25fc4bb838b0786 0x218c4b5890512aa 0xf0e273897683b7 0x34c2231c4e71105)) (q (w 0x1dbc4d1870f18f2 0x3cda292c96b0ed6 0x149481a883f0302 0x25540ed89870f9a) (w 0x33429084e712d6 0x241f0826f03fa 0xcdc23190870786 0x33481e803d06f2))) (q (q (w 0x76201ec4e9171a 0x7661c58e050ec2 0x7644bf81791e6d 0x1014441852112ee) (w 0x18c431896113b6 0xf45c684e709d2 0x2e3201ec0cd207a 0x21b20ecc03d0072)) (q (w 0x5ec03b41db9346 0xa4c154883f08c7 0x297c3b683b112ee 0x35416284e905be) (w 0xd1c07e80ed1246 0x3f651d80f91106 0xfa400884771e09 0xff479884c9096e)))))) (q (q (q (q (q (w 0x66405e80890122 0x29c01c80830566 0x66629688b51126 0x25fc31f86b312c1) (w 0xb1480784c908a6 0x56c1bc83fb077e 0x22407a81991df2 0x3f445a852d1126)) (q (w 0x6a20ccc17b1e62 0x132421e8437094a 0x4d611e80d1026a 0xcc26481230e01) (w 0x25fc48d900f18fe 0x1f40bd829f02da 0x5b605382351e62 0x142c3c98dc5112d))) (q (q (w 0x57c32d838b15de 0xa0c13e8c388353 0x132405e8ea30c72 0xfe404689771c6e) (w 0x13640d4897f1bbe 0x25ac490813502da 0x1f400c810901fa 0x5ec27489471e62)) (q (w 0x113c05381991106 0x4260cc888309d2 0x132209ac4e9089d 0x22c0468c7f0022) (w 0x15243ca8fe28023 0x1e644bf8abf0706 0x48c2568701201e 0x31fc01980110992)))) (q (q (q (w 0x251c79883a50116 0x25fa008c9771106 0x7144fe808da01e 0xe9445a8c2f1f0e) (w 0x3e1c4fe86d882db 0xec1fd80391fb2 0x22d431c863f02da 0xcb413f416d874a)) (q (w 0xae433a8de50d3e 0x13241fd80391f0e 0x2f423c847b02da 0x5ec45a80a90dee) (w 0x594538407d80fa 0x2c25286f702ba 0x5960bd84c907f2 0x1f40b284ad1419))) (q (q (w 0x4d44bb84990022 0x251c0cc88830212 0x4679880fd09d2 0xe203ec19d191d) (w 0x31cc34e40fd8106 0x383c0a641098d36 0x19d42968dd7025e 0x27447ab8aec826b)) (q (w 0x248a0b2c3911356 0x5b61df807f00f2 0x66614982a5017a 0x24da0cec1030719) (w 0x2702008c10d0022 0x4362f98a6b13a2 0x16e20d4c1d50e39 0x167c32385350d4a))))) (q (q (q (q (w 0x1c78f801b07f2 0x190c31c8cc10866 0x9fe08383f90b3e 0xa94086876b15d1) (w 0xe2c00d892f126a 0x14b40bb8f9e821b 0xc5c367889b06e6 0xcb624f8e56853f)) (q (w 0x19941968bcd1069 0x226c4f6869d1276 0x1b3c49a801b125e 0x2b94311432d862e) (w 0x20d4153849f1cba 0x24ec2f989e9111e 0x1e9442a889b0ce2 0x1b3c00d892f126a))) (q (q (w 0x90449d438d862e 0x6c49789350cfe 0x2152120c7a510aa 0xefc49a87a50f42) (w 0xe5c6b4828307ae 0x1a642e682410c96 0xd8461b8329071a 0x24ac19683711aaa)) (q (w 0x1b3c1df87a51136 0xb1a120c29f062e 0x1e9442a83291e4e 0x20d41538f24858f) (w 0x3d143b385f309ee 0xefc44d82c71aaa 0x1b3c00d892f126a 0x215414f892b062e)))) (q (q (q (w 0x2e3412085010f4a 0x226c29d83de8483 0x24bc0f1810d1276 0x90447b83bf0036) (w 0x3af442a410d8a42 0x43449583bf0f4a 0x3f3c1be410d926a 0x8d411e81a3002a)) (q (w 0x3e5c7d38da70a82 0x1b0432586710036 0x3e6c2e680e68483 0x1d6a073c3a506fa) (w 0x215416282df16ee 0x20d443a83290f4a 0x23dc18b888f160a 0x2f44495849901ce))) (q (q (w 0x8d449a87a51136 0x1adc14185f1047a 0xcdc00d8f970ce2 0x192c7d38da70346) (w 0x8f61c180e78d82 0x226c1d085211c71 0xa7e33880e70d82 0xa7c495826b1f39)) (q (w 0x39c1d08e390a02 0x19c449a889b074a 0x40ea11ec23d0d82 0x8f447b86c10c96) (w 0x68c1db80e684d7 0xc5c773826b1be2 0x6c44d823d11ee 0x39e3608671021a)))))))) (q (q (q (q (q (w 0x277c0d1c5cd1f35 0x8f635b82390be2 0x24d424c86711f4e 0x1b047c0803d1256) (w 0x43407380430c96 0x187c26285ca807b 0x39c021803d0742 0x43444d86710d82)) (q (w 0x139c414892a807b 0x24d401e893b0be6 0xe0c073c01b125e 0x10940e3824284d7) (w 0x23dc1c58828853f 0xf449d85f31aaa 0x24ac49a801b125e 0x28dc35442c789ce))) (q (q (w 0x28bc33a8108865b 0xe2c47b83d1056e 0xb1c14f8f8101ce 0xf449d889b04d6) (w 0x2a1a073c10d0086 0x17cc3ce82f30586 0x10c00d892f126a 0x43401e893b0716)) (q (w 0x1b3c47b87a510aa 0x125c522410981ce 0x2f943e682a10fe6 0x1fa4614843f1462) (w 0x9ae2b385f314de 0x294418c82a10251 0x9aa094c43f0932 0x24b41c583ab1446)))) (q (q (q (w 0x242c49881a7038e 0x23dc49d801b125e 0x9ae13783371256 0x24b214fc5b10b05) (w 0x2744614829f0252 0xeac336866f0ed6 0x24c41f5838b19d6 0x6c49785f31216)) (q (w 0x30a4094429f8086 0x19b4337876b13a2 0x17cc1c58ceb0756 0x16c426385888253) (w 0x242c4988129125a 0x9ac14f801b125e 0x1a5444d83e104de 0x1b344958109066e))) (q (q (w 0x24ec07386cf11ee 0x42649a810d007a 0x24d400d8311125d 0x349a094c03d1276) (w 0x223a135c9350932 0x9ac3ad883513d2 0xd841b883170d9e 0xdcc43a81091136)) (q (w 0x1e9442a812911ee 0x29a458041299d6e 0x1c543fb87c50c36 0x20d43ad84990e22) (w 0x226c2cb8bcd10ea 0x17cc08687a510aa 0x24bc49a803d1276 0x1b3c09481090036))))) (q (q (q (w 0x4265c6892b062e 0x24ec084831111ed 0x24d401e801b125e 0x1274760403d9d6e) (w 0x43611683be8213 0xbca094c23105f1 0x1914179422d9aaa 0x71e0e383be84d7)) (q (w 0xa7e47282310c41 0xb1e075817105e9 0x3ea101c4990405 0xb3c19940fb83a2) (w 0xa7c1ba83d907a6 0x1f4214fc309030e 0x40bc28d40eb81d6 0xfb475984c912c2))) (q (q (w 0xc662a78b570f72 0x14040a8899d0cb1 0x25dc24f80710632 0x251c1e7818f18ca) (w 0x239445a82450f5a 0xa7c36a8397030e 0x3ec07589230cfe 0x191c13585a5116a)) (w 0xc7c30905e6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9335092916379678318617),(1,262474118076961818845068337171),(2,19949194611137382822494212),(4,163),(5,119860593524869),(7,631419243840446822990715346996),(8,9335169478127395151937),(10,14631420108),(11,66497856775238581174190193),(13,2040039),(16,126032730542820661523546117),(18,1477219162093846533),(20,515044718053547161499015979150),(21,846777894210412596),(22,17047003262),(24,8117414157133615939717),(28,139103523110999),(30,139104932773974),(31,4169401053807041282065),(32,99143944944950097314693188),(33,136901614182452),(40,67103426624814251550908551),(41,8191250689517230932103),(44,126457663250599),(47,563003285842821180),(48,1477242804882251783),(49,1139537709519003701),(51,4686036006804967432252),(54,10920981420936351916049),(58,7261949488229886841417074185797648),(59,67706339872994892100804743),(62,4686022496006085320774),(67,66497340275413366634283060),(70,1144050650632953909),(79,515044717463179285298995593348),(88,9076838540038198648975),(89,131401304367238),(91,21104030014093391959346481738845511724),(95,571992890830921748),(101,619044376919515665840421158965),(102,16980385985),(103,34156213151735781605679149),(104,116010960257179),(107,47830702170131),(109,25636626491),(114,1365185175439622160390),(115,9445872513348574822452),(116,999920074092650643),(117,846777895284269108),(119,631416521395998294261552521268),(121,10000425012),(122,8117414155484079988869),(123,55617007907890002828402740),(125,8449478083851418902580),(126,9335079406134445023319),(127,10268876852),(128,59243416400315122732539956),(130,54504352029562670621589363097424175112),(131,10000310324),(132,1657386792527601681),(134,8560118009300698333224),(135,1148536115432759443),(148,7121271964953813876788),(153,1139516821147631763),(154,9335079425378717270173),(159,1860056472676524119),(161,8191210138977971642510),(171,2576175538829833561149505236582446),(172,8228238752157111845004),(173,8228238735114278961292),(175,53332421566493),(176,544756488549490770724594622609),(178,1860056473280094255),(180,10920981455023158665252),(182,1116972981668618280),(184,12013690932),(193,1139541013222342862),(199,22655829118879299188619566276193469010913234681897),(200,631417429234187241342173872180),(203,6287809437951726278513988089298948),(204,5030433766649328198130347169816625),(205,188024743452742),(206,968387180119597189),(208,1148541614803255489),(209,1067415241476546640),(210,262462633281657466569179332624),(212,1319612969298419756),(216,4612235516959112011801),(217,4612194981816908029997),(219,10773132750418941878276),(220,10773348923201055662084),(221,10773348927599102173188),(222,14315123789751604518916),(223,95119098552372),(226,92919806599220),(227,125905154768936),(229,139654620258367),(230,125905692565556),(231,69219341984059481622904965),(232,125905155432500),(233,774711505958502453),(234,1751958533525987372),(235,4169256927622238248968),(236,139103523578070),(237,227065795887207),(243,563009333559517264),(246,16644251744),(251,4686036006802416902164),(252,126455515512999),(253,126455515504774),(257,9664471121),(259,4685981962509524385841),(260,1715962174986035298),(263,76170739314895133405356118),(264,8377397775155182643885397751701529),(266,309519165886913837020068782105),(267,43985162936328),(278,9334921797192131969076),(279,4612235516959581970452),(280,106115556941876),(281,307041168638452088749129302044),(283,614076596539639133972722679824),(284,16980353230),(285,13208440776058034995287),(286,348491518001475305788168711197196873900112),(287,11363649245956354228265),(288,77078356174456121103728693),(289,1112492474402897972),(290,102266259734690),(292,1387177409069359124),(295,1603336999258169389),(296,1788082988123365394),(297,1657386790648389669),(298,13577312588992682000429),(299,126034501461787381667758092),(304,139104932306996),(306,69827377504309),(307,515044718680813022298317660212),(309,1022420481855356980),(313,5111724359635903771192778510401589),(316,59485508672314747789346716269643661378),(317,210015244754991),(319,76775312932195636719165492),(320,9076843046387410673871),(322,2924887),(324,9408979015305015074978),(325,14942159957622517809158),(326,136902151184436),(330,175926222905385),(333,4612235510913610252317),(342,38388006967746292936835152),(343,61150653938432733937399144193888419856),(349,103915459944500),(351,567611759503734255397161606097245829398557),(355,828752501658509364),(356,6288309585979060468621640930238489),(357,8389140539),(358,8449478081654073696308),(359,12550823988),(360,68725987041340),(362,114859316620756203868667949),(363,77078356079860737182433332),(364,34897455101275552221723189660698893114725278105644),(370,101716839407668),(371,103915862663220),(372,103916265316404),(373,103916265185332),(374,101715899752500),(375,103914923008052),(376,846777896962129972),(377,846777896961998900),(378,828760198978109492),(379,846774597487591476),(380,846777896022474804),(381,22952960087),(382,20771337599837721755952508793843449885),(386,58337607600934472780087345),(387,106115288604724),(388,106115288473652),(389,238048428597286),(390,1008912430745722932),(391,1585329197751697487),(392,572019281996030017),(393,101715093749800),(395,1121513967912951894),(397,4686022496006420693039),(398,1116998273120534581),(399,1116994423688986677),(403,990910129280098437),(404,7895909108658213396501),(405,631424382218050680967256342718),(406,38387896287285699708321854),(407,9261292448533921988660),(408,63475837256996001871011892),(409,105015844151461),(412,122113314269304002955452469),(428,1013425378033901716),(429,1819512526996881452),(430,106115557187636),(431,9408947487359112798260),(433,842263300809064500),(434,4650015741987918564943622785448766734730690596),(435,1139514621251829917),(436,106115557072948),(437,13578199816262491037743),(438,633902376256387097212742672436),(443,139100905906228),(444,139100905775156),(447,12102523333613012975620),(451,1000349550337257283003001471029),(457,38085074315869460290175015),(458,8449347462419258081413),(459,1148524020670759074),(461,5172559195142712144406017662394420),(463,3732404118460760474107254697328692),(465,176480005660701),(467,4612194978515957301277),(468,8560320695475333529748),(470,4237311749177297981555786200275051154778791982),(474,227056064061478),(477,279249567927812121),(478,56826647010265992777517147403539652617),(479,1376296),(481,1843312),(486,391851654850789436),(493,851275997957562420),(494,67),(496,1139514621251829812),(497,218259904036963),(498,8449437545956878884916),(499,1022420481855488052),(500,950348591616016516),(501,1022418281489924148),(506,1459221259950268420),(518,6912925703),(519,38387564223370526038982704),(521,9076798001593970188423),(524,569517103203430547493825347719),(525,1544796801105182728),(526,126457663250566),(528,70126147029240944149037108),(529,118208037281844),(531,1873559574641500228),(536,15053020595190753755202),(538,14499438108649850052614),(540,2251609936497299083896645445173292),(541,68915560921586090655162420),(543,279807395833728110513388732462),(544,37783101264017565485015076),(545,15237582618117697503236),(546,990910128676118580),(548,68916889231285581740482612),(553,56630687711273),(554,1044961022799651021),(560,69219342024600676442734644),(561,8264934064328472141959),(565,1148557007965921332),(566,1657386792527716400),(568,1860056472676393039),(569,1117016417277452433),(570,77380587498732847335899188),(574,7637744768020833730696),(575,767592647460862372931299409972),(577,15436669071),(579,1139542110049198132),(584,6789203555527171481652),(585,193522435891277),(596,15034097808),(597,1071984270166769830),(602,1860056470931177476),(604,139102919516317),(605,9445872513899069415476),(606,1612476699126849623),(614,188030649032774),(616,53332488167441),(618,9408965508355027689662),(619,15385147566807593812028),(625,311994441502579288907440308268),(626,9445881521099197178046),(634,4612194960922160373785),(635,9445602261633315512372),(636,15385147560757058314260),(638,10537312308),(639,1126023616599310493),(650,123709756571796),(651,1148548762098712766),(652,1148539965200187542),(653,14832746653),(654,9187347846801478811700),(659,77380587539285585618550941),(663,68010194789996373361197108),(664,9445872513898734166068),(665,9445881510652964200638),(667,1148554259522642124),(671,1031446924644434117),(681,197368847499344),(684,1035890043883544624),(692,222108194734179),(694,15436906723),(696,828760198978150452),(699,53332153065480),(703,29139474259988),(704,8707908163813708087502),(710,140754468184116),(711,1612349146651181143),(712,1612350795918622767),(713,9445881522749269713084),(714,279807698139001511263187812377),(716,1148554809747972148),(717,7674566190327542120583),(718,563003285305827357),(720,9408623198495906701364),(721,77078356079875578777509940),(722,1112492474402766900),(723,1720444884832018511),(725,139100570230836),(727,9335097462319832473652),(733,3984951637365066612804),(734,633902378285772162791220944948),(736,9445881510652964102334),(737,869298094122147892),(738,1265571975343562822),(739,4169256927621164466193),(740,69827377684542),(748,65804250032558405567460275649184743465),(749,1603350193599430733),(750,8276163990502839726534314276036674),(751,9334737104521325355032),(752,13429788193594314162220),(753,9408979013652660330548),(757,1062975421308510260),(758,9408979025202096079020),(759,138554371571884),(766,572013784102264911),(769,22951977047),(770,53174799185892145231849694438059352070),(771,13503584176538181550126),(776,139654017630414),(777,131407076245678),(778,139654017433774),(779,1044961019980455988),(780,23689764889),(783,77380587633858429014261812),(784,7121289979352054923316),(789,69826370871356),(792,1112490274037334068),(793,1878068121400131634),(806,846777896962039860),(807,572025879736934497),(811,136352395419774),(812,990907379897016372),(813,6510272591),(814,1067465274826399796),(815,103366442246196),(816,70126147164336837134172212),(827,103367068692166221182287876),(829,53332488675398),(830,292766964349345800),(832,548888),(839,170431214952489),(843,8449626711987856973876),(848,76473708738658527365038268),(850,1031425481684066356),(853,81922609283096),(855,77380661434359820211380431),(856,77682892857727284460273842),(857,1148555359436914863),(861,1153061708313116862),(862,125355601207437),(867,69825901289537),(875,69217939977452939333476404),(878,1751936540138848260),(879,1130504672546816052),(880,6509764625),(881,14020097521898996146236),(882,9335097462319832473764),(883,1751958533056086060),(884,1823994134176776196),(885,7268863930842488119430),(886,1842008532686258180),(887,16913375373),(888,153934379556884),(889,292766964349476889),(890,56630687875110),(892,1445717610041311280),(893,563003285842878534),(894,1139528916379344948),(895,4612194980717128065053),(896,950360687451996212),(897,3514641),(898,15089733919008555704326),(899,871547570499917299768749309996),(900,193520556793885),(903,3449113),(905,3514649),(906,3547417),(907,3318043),(908,8449455560357066211380),(909,3547421),(911,3252517),(913,3350821),(914,15089999660526313381934),(915,77378373754327766762922036),(919,3449129),(920,3481897),(922,3547433),(923,8560320677882342178868),(924,14352044320389790793794),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(929,307041169708493860410606764060),(930,633902378211953671197079232678),(932,123615026459538941398024208),(934,15385147558008749203476),(935,103365100068916),(938,3547445),(939,707147614802567220),(944,3547447),(945,15090697708023262388249),(946,1711436585125814331),(948,1144040757645729833),(954,3547457),(955,3252549),(957,9408979014204631015586),(958,3318085),(960,3318087),(963,3023177),(964,3481929),(965,51510160965148391766219091156899348486),(967,14942340130748496445506),(968,15827815377532200001548),(969,14610298737421724516418),(971,14362132566),(973,47834057613320),(975,9798992004),(978,14362550358),(980,3514711),(982,1253462),(984,4340792219695872951287995519500353),(985,127243353521455010417049625),(987,15385147569556373078052),(992,3514721),(993,262473513872351464558688509956),(995,4169459609948045950993),(996,14362001432),(998,3416421),(999,3449189),(1001,2924897),(1003,2150175606465101724096830399414301),(1005,4686022494356817559590),(1006,3481959),(1010,6936818032816577216652),(1011,5192928284428497916926314138050640),(1013,572025878662783005),(1015,633902378359595186576185196706),(1019,3481969),(1020,13134568224770857803817),(1021,14906365385720281317420),(1023,227057674862679),(1024,1860048775423909967),(1025,136354073264332),(1026,106113812078644),(1027,4612194980714644938793),(1028,7748194937403885985732850482200580),(1030,14020088513050473963580),(1031,69827377684545),(1036,7564011834922329342097),(1037,1153061709319733421),(1044,572019282465792062),(1045,9445872513899271258316),(1046,1657386792662171727),(1047,508960086958481425),(1048,911232072313303401007386591279),(1049,77078282130749906077515828),(1053,69826572509271),(1059,115465624213971494951591983),(1060,107603732989098573951705156),(1062,77077544251975361669415054),(1064,14942159953224739758086),(1065,13577366650332836798481),(1071,9445746396615620690065),(1076,4612235513113841639501),(1077,22951944211),(1078,188033133101159),(1079,851250156950790173),(1081,8560329651539981705241),(1087,4686036006804967432233),(1090,7896071240446439505981),(1092,1117019159948828759),(1093,262463237744544753136515039236),(1094,4685981954811802279998),(1095,77378373754334915199254673),(1096,14021128846212858257453),(1097,76472675441733133644497041),(1098,62569032400989367489888392),(1099,218276010057732),(1100,1585335794821365789),(1102,563012082002829357),(1105,13577312604387119865903),(1106,869298643609600052),(1107,37780887379974506103865352),(1108,279808000370424893023302664236),(1113,14906410425567597305916),(1115,633901773084911518938060529812),(1117,235852828254300),(1118,13023973341918680359004),(1119,8191340761509778399374),(1121,34156139261143708042731537),(1133,23623114831),(1134,1477237308465479748),(1136,13577366650331427348521),(1138,86321931657268),(1139,130302598029444),(1140,32071479521656860587655893754984931468),(1141,126455515504777),(1143,572019281995948073),(1144,436899746758729748),(1152,3456759802610970293228242346074146392454111236),(1158,9408970012502665863330),(1160,9408852905718483189922),(1161,11363649242107861958661),(1164,4612194980717128024093),(1169,136349240836228),(1172,15385147566807594008612),(1177,188023401308247),(1185,10920927390935567114248),(1192,1585447395251560456),(1198,18610530701354691351287750754771795977),(1204,20771337592410081520240228794521468957),(1206,216195324518277128),(1207,1032510909800429540232978202660),(1208,1477224662806372377),(1210,56628204478471),(1217,188023401275474),(1218,76473782579684604398510133),(1219,125732454681499390244528153),(1221,210015244755006),(1222,574473397570296917097165570196),(1224,557135586046667262227242877063),(1225,279807093676109723846278717476),(1226,53332153073734),(1227,27716673606),(1228,47833453633556),(1229,47833453633544),(1230,108313439240333),(1233,3383639),(1234,47834125090824),(1235,56630687875113),(1236,6912925737),(1237,3383607),(1239,34088417435668),(1240,3416445),(1242,4612235516962065317968),(1244,563017030409396301),(1247,1071984270166614182),(1249,391858252255797268),(1251,23690469438),(1252,23019380798),(1253,22951944243),(1254,20804255797),(1255,1153061709319864540),(1256,3383679),(1258,3121521),(1259,38388006967749042118557776),(1260,11363757328498918924313),(1261,3800421128089433776153),(1262,9408708756992618053774),(1263,1148557009912430812),(1264,14611406631727425667101),(1266,1157562001754161216),(1268,106115691282594),(1269,14056914439506230026321),(1270,1148557007965921468),(1271,136350247157824),(1272,4612194980717195272240),(1273,1148557009912299708),(1274,1157565308677881920),(1275,1157562001888608320),(1276,1787965337627672585),(1278,1148553160883421371),(1279,3137889),(1280,25703489616),(1281,101715093651496),(1282,141295700901952),(1283,2941271),(1284,34088887427092),(1285,1603336998251692068),(1287,436899747228958790),(1288,4612122911576070422557),(1289,21542740048),(1290,4686022494356817879087),(1291,101709120864280),(1294,1153061709319864508),(1295,15089914069593136472110),(1296,210015244730433),(1298,1112493574183149725),(1299,35738289045542),(1301,36889991858557752255602830202845216913),(1303,869296994543542434),(1304,59152937974807478921969944492704645156),(1305,136354408882380),(1306,136905774579798),(1308,3023207),(1309,136349710721076),(1311,1477234009930588168),(1313,77380661308229890432319645),(1314,262470492037476332793191841836),(1317,572025878327337020),(1318,9445881489759491457177),(1320,4169459609948045951024),(1322,9408979015306290380975),(1323,5192923322692747408753945948192913),(1324,175934678769712),(1325,436893148682633264),(1326,9076843046387410083975),(1327,3416373),(1328,986391683225854100),(1329,1148557009912398008),(1333,3383655),(1334,572019281996030039),(1335,210015244476478),(1336,9335052421375286984858),(1337,35738289143861),(1338,140204712927420),(1339,4686036006805437022256),(1340,9408965514403885097150),(1341,17046904958),(1343,609136625549358436973670629510),(1344,1720563082667417662),(1345,227057674674238),(1350,3121509),(1351,1391681012522254396),(1352,14020097521897922011165),(1354,1333091880732508185),(1355,193520556802065),(1358,3726512548007251353608),(1363,3449175),(1364,9445881489759759958192),(1365,3449161),(1366,53331683213320),(1368,53331683229704),(1370,309519165997544756919495245870),(1371,28789907476),(1373,56630687506440),(1374,14020088508101261893661),(1376,9298203974172413624516),(1379,14020088513050473963612),(1385,1711436585125765173),(1387,1589839394113216572),(1389,4612235510914415722556),(1390,262469585527588075255755751428),(1391,14020088513050473570349),(1392,169328817643556),(1393,15385147569556372815908),(1394,3023129),(1395,1044961022799282309),(1396,175930383802416),(1398,170428463489062),(1401,1711437685778513980),(1403,4612172460519632535612),(1404,194068164886588),(1406,4169428084752466501714),(1408,193521630584924),(1410,9445602261634255175837),(1411,7084252354570109820981),(1413,4612235516959917588540),(1414,1148555905367113890),(1416,4686022496006555140144),(1417,74357719601440902302318798),(1418,47834259144742),(1419,56630687735849),(1420,1416263396679288190627311359769991481307529257),(1422,27716673574),(1424,314474552969025094856703647780),(1426,1860047126156468294),(1427,14020088513050473668653),(1428,175933739245628),(1429,114852565098909483380736049),(1430,34155733378734739530481672),(1431,2951794330158475034632),(1434,18790817817),(1435,8191210138978240045198),(1436,1787965337157812228),(1437,6789122479188067098759),(1439,9408839379524223475862),(1440,4611924736697375596552),(1441,12101528030948404568089),(1442,1711436586065436741),(1443,77078356084376432981581986),(1444,990895282853224595),(1446,138555176222816),(1447,63474551769304308966083993069517905969),(1448,1477242806694625288),(1449,631425893818038048723517841570),(1450,66498041319243261519470732),(1451,436899746759081992),(1452,1477242806694625348),(1455,1661854653530554376),(1460,4169450602750603296816),(1461,508960090381402120),(1462,1157565308677881968),(1463,1157562001888608368),(1465,17114554525),(1469,1441220604597764125),(1471,292766964349345812),(1472,125358017388679),(1474,22951944199),(1475,508944142966095889),(1477,614084757342323854931743940759),(1478,15101247574),(1480,572019280922140720),(1482,3579082725447514095624),(1484,270245117116489736),(1485,140200551743650),(1488,21542150164),(1489,292768063860973588),(1490,9445881522749001547966),(1491,1477242804882251784),(1492,117661570228358),(1493,13024392226159095652360),(1494,1148531716178313370),(1495,16644841558),(1497,7674638264415596716168),(1500,153935184863237),(1501,95668787273862),(1503,9445881518899636953303),(1505,66497856833787026402869393),(1506,631419243840446821342454792354),(1508,262472305979671133941301526556),(1509,69826371051585),(1510,9445602263833815302289),(1511,869298643609600157),(1513,360326454774497288),(1514,508966136084504593),(1515,3984951637364395507720),(1516,567044850418962585529831628948),(1517,1121502421094473780),(1518,1720444884831576111),(1519,34156213174254881468710950),(1520,1396185707030372393),(1521,70126146921143557438939268),(1522,34156213174254881670037540),(1525,37782916814594527581405220),(1531,1477242806694608904),(1534,9224227824150620029085),(1537,626464157218722869561577939092),(1538,117655261208647),(1539,38388006967749041380261936),(1541,633902377916805766566206816407),(1543,126045163959114853190877234),(1544,1477242804748034056),(1546,77380661420849018577494191),(1547,61146779990770190921103793021832724496),(1548,1031448572636569773),(1549,911223011752837792163388792849),(1551,1135012671898640540),(1553,9445881521099733713007),(1554,572017630178164784),(1557,68723033743385),(1558,1612345298226176038),(1561,77379554359465331444252834),(1563,1139516821281816738),(1567,1130533264211607716),(1568,77380587570812985120686244),(1570,9445881522749001416894),(1571,419248647526212502388084480795719975976966),(1572,869296994543485073),(1573,7121289990348714803263),(1574,13208440776058035019817),(1576,508960088569380905),(1577,1139540462862303411),(1579,7674638256168252833927),(1581,43985162936337),(1583,1441214007528095785),(1585,71939646596776409890603142),(1586,1116998822943662096),(1587,130307430326404),(1589,9408965508355497582782),(1590,572025878663102526),(1591,16912449560),(1592,20804255763),(1594,1148554259388358860),(1596,18790686725),(1597,8191322747111268819079),(1598,1026918033095172228),(1599,108313439338637),(1601,9445881522747994783951),(1602,24763965520),(1603,188023401275411),(1604,1612345298024710185),(1605,9445881522749135503548),(1606,37783101282018770190213128),(1608,10367579136663048814640),(1610,6493974569610130817159),(1611,1720545490481061935),(1615,125908712800453),(1617,136353871487108),(1621,68009752068149049088393352),(1623,20804149295),(1626,14020088501504192159789),(1627,102816216842384),(1628,4612194980717128286268),(1629,10773348923201055662093),(1631,4169279426377512263688),(1632,120960709066900),(1633,1477224662940590105),(1634,563009331411796028),(1636,1441221708136063035),(1637,37783101322569309785456700),(1638,227054990180414),(1643,1396172513696170031),(1645,1031445275376517253),(1648,176480140083262),(1650,2398292928205630521352),(1651,53332488298521),(1655,572024227247931452),(1656,8117535719683770228744),(1658,1657386792661942317),(1659,1139547059999326365),(1660,43985028718600),(1661,15385147562958698979373),(1662,1477236207812550661),(1663,139104865722574),(1666,4612194980717128286244),(1667,32988905807892),(1671,633901773084911518937859129489),(1672,2150158270771006118225883240243209),(1673,197366498344998),(1674,8539156906375356124217553421959193),(1676,216195324652494856),(1677,13577366650332836921392),(1678,139654017433791),(1679,123159329734855),(1683,18858385488),(1684,436893145997934600),(1688,107607016027613452670001156),(1690,35738289143858),(1692,1711436585126035547),(1694,76170812710020874381303895),(1695,8523358256),(1696,77380661420849021262217422),(1697,20736843796),(1698,572024230268117084),(1700,53331682992153),(1701,66498484090639526938181777),(1702,1035883995898126361),(1705,7674638264415596716172),(1706,139101174472756),(1708,14020088513050138124341),(1709,563017030879158301),(1711,4686036006805302992944),(1712,62871263752303636082950277),(1713,22952239191),(1717,477902286114187410320435323021),(1718,13577312604388260708369),(1719,4169450602750603173905),(1720,1612350795918622799),(1722,4169459609949858037808),(1725,563003285909987388),(1726,9335178527112722612397),(1729,34156213151733582917926950),(1733,55616491367525793297211525),(1737,140204712665245),(1738,1657421977235603564),(1742,846783026726225685025485504516),(1743,495452590436966470),(1745,4686022496006420881488),(1746,1010196854899879905402200621122),(1748,58337681405932864185581713),(1750,38387564200843728251985937),(1751,1477242804748099601),(1752,226504764604424),(1753,1603372184301789285),(1754,1477242804882317329),(1755,1603340847884836900),(1756,68725987041367),(1758,563012082338471996),(1759,58337607600936672474448025),(1760,9224480049372071608498),(1761,153935184896025),(1764,9445881505701805949078),(1765,35737684910105),(1769,1153060609606557853),(1770,1153061708313141438),(1771,1139548160517439645),(1772,13503584176538181550119),(1774,37783101282034714921148469),(1775,140204377366732),(1776,210015244755009),(1777,77077323035185856701276317),(1778,130307430326444),(1779,9076838537839242788999),(1783,18790686737),(1786,169328817643540),(1787,77078171576397250046582941),(1789,881451091072472774498098520085),(1793,66498484090639526938230929),(1794,170432825663541),(1795,138554371571901),(1796,2695489),(1798,15680241429891399680048),(1799,15906668685),(1800,572017632325795902),(1801,15033639008),(1803,1657454962584191024),(1804,1148557009039925468),(1806,238057085739056),(1807,7010555477762455486575),(1809,1441220604597878837),(1814,314468809833471633322033012780),(1817,14020088505352482988085),(1818,27716673598),(1819,124809335308436),(1822,136349710721158),(1823,11438305440068817715206),(1824,16040902799),(1827,270245118056013844),(1828,56631627538470),(1833,1148555360443572417),(1834,508960090381033492),(1835,4686022496006085288016),(1837,37783470270965980770877486),(1839,227056064061522),(1841,1720444885033427047),(1843,138003474841748),(1845,1657386792662081584),(1846,16643702808),(1847,16710811672),(1848,704536),(1850,16711024664),(1851,1116979029519540358),(1852,252559716987521837668862312452),(1855,32988905840665),(1856,136905774579814),(1858,8191210155471317213326),(1860,5608377720134768689176),(1861,11363649242107862130708),(1863,8744747577974843482260),(1865,63140865380791356107833936900438474781),(1867,1477236209624916038),(1868,262474118076930293647676858374),(1870,117661570228361),(1871,10920927384338698674184),(1872,9076870068535266394247),(1873,62129319977047),(1874,14093884498193834369086),(1875,66498188942734347585355909),(1876,1153061708313141441),(1878,391846156487041044),(1881,227056064061481),(1884,10773132750418941878293),(1886,62128916865049),(1890,7305658333200229924999),(1891,210015244230715),(1895,11806335077677747380245),(1900,1819512527936544812),(1901,76473782489586229948162196),(1906,927853683961716870),(1913,1022615853111018776673693253695),(1914,14020097521898996146268),(1915,9335178530957926088861),(1917,6494042131851214160008),(1921,1612420065151197254),(1927,9408970012505484394658),(1928,812118891499541243854078394372),(1933,115465993148859566883962927),(1934,180326148710470),(1937,14905446628856040898589),(1940,16912687228),(1943,136349105725449),(1944,136349710737540),(1946,136354543165644),(1948,9408843882573826580626),(1949,572019280922140680),(1950,828746454008995975),(1951,58337681405931764137042065),(1953,8191250689517230866567),(1955,495452590638293074),(1956,37783101282035265012547652),(1960,9482747976646218530880),(1962,1661890389470289937),(1964,508942496181723153),(1966,1148555360443424943),(1968,508945242477723665),(1969,1544778657351016455),(1971,153933305774087),(1972,238052790771765),(1974,4462608014786254092587878518456456),(1975,631424986976103888759909777558),(1977,1112516666678870180),(1978,126455716831366),(1979,20805115954),(1980,4685981958110806933512),(1981,767560909431251638797698744364),(1982,1585329197751697425),(1983,136904499298328),(1985,1441214007528112145),(1988,508960088569397265),(1991,2068969201561778894193766430818310),(1997,508967238280945744),(1999,633901772789642016570379354272),(2000,869299744127860893),(2001,549703714644382321117173522574),(2002,12101573072442370629649),(2003,9445881522749001294014),(2005,10537312390),(2009,837764099563708551),(2011,21103786620225480697445307646606786604),(2016,614084758006532751171349880980),(2019,1860114204956024919),(2024,1612345298226176041),(2025,463918595743883272),(2026,508960086958481428),(2029,13577871053489693007913),(2030,1585335795895246877),(2032,9408956501705730130095),(2038,3023159),(2042,15089945617330784911409),(2050,1116946036653498388),(2051,508967237542608944),(2052,9150630022675604185175),(2055,69824827367477),(2056,136902083346496),(2057,23689633812),(2058,9408979015305954599074),(2059,136354475475031),(2061,1459221261091119108),(2063,8117414157133615865989),(2064,62568921720526574835605640),(2065,1139536614974398628),(2066,170982581944382),(2067,16643792977),(2073,14905446626656480772125),(2074,1441214007528095761),(2083,6287861445941851303056969931571244),(2084,5838675975),(2086,1076416942367760454),(2089,193520556679197),(2090,119988322697587809748828164),(2093,13208377720165559361615),(2094,1441187617906696221),(2096,9076838533990616522902),(2097,123314344747334449559617602),(2098,14906410425567597305885),(2099,6490650879657268016648745269075997),(2100,12102523333613684621382),(2104,2150098845719558013830939430526982),(2106,1761304),(2107,27716804695),(2108,1035933475935019072),(2109,136354877923415),(2110,391851654045212697),(2111,4169401045559898611737),(2112,68723839320117),(2113,277330607474187983474303238160),(2114,5608382212191738847256),(2118,1144050652378095703),(2119,8412152194057900466201),(2120,386283236050378982394293657624),(2121,8356632563192336193373064015323142),(2122,16644841496),(2123,136354877595689),(2124,76775866388575340004491462),(2126,7121294481852439077007),(2127,77378373745327715944538272),(2129,136904230830166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25f4118886f1105 0x248a14fc97f1aaa 0xe218ccb3b0cbe 0x28ec1868b3b0dae) (w 0x22d427b89770daa 0x1eb4184817d0a9a 0x9f42d44375853e 0x17c41ff8dbf048a)) (q (w 0x401c5588961039a 0xa9c0388a6d0072 0xc34167849f077e 0x188445a822d12ee) (w 0x1534184826b0b4a 0xdd441f87ad12fe 0xb3c36a909e8073 0xc24310817d0b86))) (q (q (w 0xe64a380390a9a 0x3ac4ee8f3902dd 0x32dc36b8047031e 0x3cc418c8c7d024e) (w 0xf3c12c830d077e 0xe741e986c51e52 0x5f401c89770612 0x5746b040478c42)) (q (w 0x122c167832f066a 0x3df4312883f18ca 0x143449487bb0fe6 0x5f418483cf0526) (w 0x3ae07d89550b9e 0x23a43f98d6d107d 0x173c075888306ca 0xac0198955024e)))) (q (q (q (w 0x251c4bb804701f6 0x18840cf830d034e 0x1b1479483cf0526 0x5f4184839d07a6) (w 0x1904179402b8072 0x91460a83d0808f 0x64401540eb872e 0xae2758621033e)) (q (w 0xac27484eb0071 0xe61848a4c8057 0x1434346830f1d25 0x3e942378e9281f7) (w 0x26c4555868d1aea 0x127c7be87bb0f7a 0x220c41f89770a1a 0x45434084eb128e))) (q (q (w 0x35547948231066e 0xefc149826f09d2 0xe41ae8a2f1892 0xe60158805114a) (w 0x13a470984eb053d 0x251a01cc02b0072 0x13a4186418f853e 0x25542e78bea8323)) (q (w 0x154c644419f92ee 0x67c2b58961080a 0x15941f581a70932 0xefc19b83090f5a) (w 0x8c4441850d0322 0xac4bb8d551e52 0x5bc06886b0833f 0x34632880b102ce))))) (q (q (q (q (w 0x1e244d887bf01f5 0x25842028b510f0a 0x3cc4093805d01a2 0x132c08a868107ca) (w 0x20fa068c88304de 0x3df432880b1017a 0x2b8c1cf87bb12c2 0x3444aa86bd0876)) (q (w 0xcdc26581a705ce 0x258205ec8830a1a 0x1dc7e885b914fe 0x29ac3e08f7d107e) (w 0x173c346880b102a 0xefc19b84cb12aa 0x1b7c7ae88830a1a 0x25dc0cf80bd0c62))) (q (q (w 0xf1c1dc83c90322 0xd746aa8f290072 0x229418487ad0462 0xac274818f100a) (w 0x160c35985b680ef 0x1dc230865d1bbe 0x67c05e86df0ae2 0xd7411883090f5a)) (q (w 0xee41e38d551e52 0x201445281910792 0xac274818f12ee 0x13a470984eb0072) (w 0xe603d83be8057 0x2cba015c0ff0055 0x1b244a5407783c6 0x13e43dd407b8da6)))) (q (q (q (w 0x34611483be817b 0x31c27d84570015 0xf2c0a88147112a 0x25da005c089078a) (w 0x273207dc97f1052 0x13f40a84147a04a 0x63e338859282cf 0x64629e85430029)) (q (w 0x248a0cfcc3f0d3d 0x6c7a8422989d6 0x608a8000845b 0x362a099c2d30265) (w 0x194c5df4259830a 0x9f632886ae84d7 0x290a14fc18110bd 0x19c45a942d38d96))) (q (q (w 0xc2623c874485cf 0x72a186c5bf09c5 0x17fc50a41cb8036 0xc660048660861f) (w 0x3e8a00bc175002d 0x2ac4c8432f82ee 0xcd67d08d6a8157 0x211a009c01301dd)) (q (w 0x6c19540ef84ea 0x55e2fd815684eb 0x99a010c0e30041 0x5fc7b642678462) (w 0xfe24f803e8657 0x65a1b2c1750735 0x5fc5154197835a 0xdd60ba88e8835b)))))) (q (q (q (q (q (w 0xefa15bc2b7077d 0x7041df42b98572 0x6fe0df83be8383 0xefa158c2b1077d) (w 0x16c41df42bd857a 0xe362d683be86fb 0xefa18ac315077d 0xacc1df4307860e)) (q (w 0x87e10f83be8567 0xefa10cc219077d 0x2041df40838106 0x1fe03f83be8103) (w 0xefa03cc079077d 0x8841df41c5838a 0x86e10d83be8443 0xefa0f7c1ef077d))) (q (q (w 0x7cc1df41f183e2 0x70e0e183be83e7 0xefa0e4c1c9077d 0x84c1df421d843a) (w 0x10e02183be8427 0xefa112c225077d 0x8ac1df42238446 0x89e11383be8457)) (q (w 0x2eea0fcc1fd03f1 0x7f40e9439b83fa 0xc860fe832083a7 0x16e2160c1fd0581) (w 0x7f42db439f83fa 0xefe0fe85b48773 0xc7a042c1fd0109 0x151c28c41fd83fa)))) (q (q (q (w 0xf1e0e38584863f 0xd620fdc1fb044d 0x2ee473c4359896e 0xb82022c045080a) (w 0x76070811b003a 0x22c15c807f018d 0x218c73f88828237 0x182c13a43c98692)) (q (w 0x6c4ad43cb8742 0x29c59b43d992d6 0xf96275885a87bf 0x12647ed43fd8036) (w 0xe944a389770d42 0x2e609c80b8884b 0x140429687b712f9 0x174c76382328273))) (q (q (w 0x22dc502862517c2 0x220c09c8d1b12fa 0x1ff474580d50172 0x297c4d589d10e06) (w 0x1cac3998735066e 0xa9c74f8a9d0e5a 0x126c03882c512d6 0xc9a05cc1af0ade)) (q (w 0x1fba09cc43319ee 0x8ec2c7897f0be2 0xb141704327916a 0xc9c3f0875501aa) (w 0x159431e8637126e 0x10f6365908c8877 0x3cbc5d3444f92c2 0x113c21d4457907e))))) (q (q (q (q (w 0x16042c48e370386 0x24dc4b084370866 0x25dc28f83f709ba 0x229a230c4e708ca) (w 0x26404988831e5e 0x1a6406a897d0876 0x13a4431863d1c6e 0x25dc28f83f709ba)) (q (w 0x30ca04cc4e708ca 0x161c10d82190386 0xfdc4b088b50132 0x26623084e708ca) (w 0x26210dc49d107d 0x137449b8961087a 0x32fa04cc4e712ee 0x24c41f843b9e5e))) (q (q (w 0x25fa049c0d510c6 0x25f44108e630342 0x113c1938c410fba 0x18dc2b28e370126) (w 0x2640d38587187e 0x13a4232845b12ee 0x137449b8961080a 0x24e273851f07ee)) (q (w 0x128c4bb81a12119 0x139c28f84dd126e 0x24cc07783ac8133 0x25fc3338dad1e76) (w 0x11642f2897d0342 0x24844b584470b9a 0xeb67bc896081df 0x25fc6ea85f11649)))) (q (q (q (w 0x3bc233855f075a 0x258420288b513d2 0x274453589a3093a 0x350411d897e81df) (w 0x157c2ad86370aca 0x70c2338587187e 0x26c453580ef0bd2 0x10cc22b87850f06)) (q (w 0x3cbc41f8961080a 0x28c03c8caa81df 0x3cc158809b0f3e 0xb3435288a50462) (w 0x161c32283e707d6 0x119c04981c7060e 0x139c45a83f70a3e 0x159416683268127))) (q (q (w 0x161c61f86370c8a 0x1e0c0e3830714d6 0x11cc22d845701de 0x218c21b80930abe) (w 0x24dc4b0840509d2 0x25dc28f83f709ba 0xeb44bf409389ce 0x20fc797849d0342)) (q (w 0x25dc04984590132 0x218c28f84dd126e 0x24e273896109d2 0x24a04ccb5518ad) (w 0x258426e89371352 0x9c788409389ce 0x321c54a820d03ca 0x1cc2028aa70e5e))))))) (q (q (q (q (q (q (w 0x24da04dcaab1686 0x139c26e80efa12e 0x218c6a182e283cb 0x115c70490348477) (w 0x220c04882cd907e 0x71c1a4823b01be 0x8ee2028863034e 0x268c592819b1655)) (q (w 0x464386870b1362 0x3542028ba10762 0x20fc0488883069e 0x161c71b80d51ec2) (w 0x101427488630476 0x794482893712c2 0x147c1fb84dd12ee 0x8ee273897d0126))) (q (q (w 0x122c2398f2f042d 0x8ec70c908c864f 0x10144bb832708ce 0x24dc274886312c2) (w 0x139c28f83f709ba 0x41dc405423b886e 0x10f61c28904875b 0x1df430d878720d1)) (q (w 0x291439f88a9091e 0xeac1508299087a 0x24844b5856f16f6 0x25f44828883069e) (w 0x113e2fa882c887b 0x27e408f80dd06fd 0x321c22787930eee 0x268c555870f0fee)))) (q (q (q (w 0x10f43b5876f0ee2 0x1014490896b0ade 0xeb434685071106 0x25f44828883069e) (w 0x266c0608f2e875b 0x87c08083e9015a 0x9141e387010442 0xd8c71b84c906b2)) (q (w 0x22d46ac81c709fa 0x13a443184dd126e 0x202a080c66909ce 0x101425781011cbe) (w 0x40627384dd126e 0x27e408f802506fd 0x321c22787930eee 0x1c544d18aab0fee))) (q (q (w 0x205c40588111026 0x123c8344025880a 0x27e437687930efe 0x59a10fc06900ca) (w 0x59e3468e33066e 0x87c215848f1792 0x25ac2a684570316 0x59a10fc1371242)) (q (w 0x113c41f8bc90316 0x24844b5854d0212 0x321c10f4167826e 0x1fc43fa89a31556) (w 0xeb4080802502ce 0x218c490896b0ade 0x137449b840509d2 0x96273897d120a))))) (q (q (q (q (w 0x92080c2b31aa5 0x17342f286ef0bd2 0x10dc22383270476 0x258420284e910c6) (w 0x139c4bb81e5126e 0x24c28f83f709ba 0xf2406a8272804b 0xd241d288631a0e)) (q (w 0x179437785e912fa 0x10cc1c68581078e 0x9421b851f0ad6 0x24e1fb84e709d2) (w 0x44be834903ad 0x220a0b3c86300e6 0xbe44be84fd09ea 0x19f40d383372046))) (q (q (w 0xa940b3832112da 0x24dc1d2809300e6 0x15ac274886309ba 0x24e273802512ee) (w 0xb3c17f8c491895 0xc144b641678586 0x22d40b382f1034e 0x64c08e870b1356)) (q (w 0x75e17d84c882cf 0x47438589a305de 0x2f1413f808483cb 0x30c74e80a3050e) (w 0x7942c386ef018e 0x59c1ae88a51892 0x15ac34b88b50866 0x24c4828193019a)))) (q (q (q (w 0x1fdc60d883f0946 0x1c443c4873112ee 0x137449b8025023a 0x218c039851f07ee) (w 0x16a2042c4e709d2 0x18e474e828f050e 0xf0426480c70186 0x354a051c2eb114a)) (q (w 0x25a43434167856a 0x77c2678629095e 0x315c1498d1908da 0x220c17b81070f3e) (w 0x9140438323059e 0x25f449088b512d6 0x268c38689b1019a 0x47438887f70e16))) (q (q (w 0x28c0b3874f0326 0x10cc2c385cd0dde 0x15ac34b88b5088e 0x24c4828193019a) (w 0x1fdc60d883f0946 0x1c443c4873112ee 0x137449b8025023a 0x218c039851f07ee)) (q (w 0x21e04284e709d2 0x21404382ed03ad 0x24dc08e870b1346 0x1cc28f83f709ba) (w 0x21627384e910c6 0x21e35d8f0f0d71 0x27341c782d312fd 0x1c2c52f89ab0422)))))) (q (q (q (q (q (w 0x2d0408e88830e1a 0x22d44b582c503fa 0x25f44318073126e 0x21449b88630002) (w 0x13742748093120a 0x2e62000c02509ce 0x54404c83371e5e 0x220c25b83e9031a)) (q (w 0x15fc06a80df0992 0x179437781a70392 0x160422a83c70b0a 0x24c4828001071a) (w 0x147c1fb88b50866 0x10dc27384e910c6 0x74a000c0250ad6 0x161c23382630066))) (q (q (w 0x21627e8128804b 0xf42049c7010991 0x2b9a04cc3cf0ac2 0x28e1c6856b0392) (w 0x342094c1ef0445 0x1e7a0b3c10d1eea 0x5bc096812f1f66 0xac4122416b82d6)) (q (w 0x874163879e83a7 0x2b8a0ebc0390102 0x1e464a41e5834e 0x87e64389f8843b) (w 0x432110c41d0a31 0x7bc0258245037e 0x8ee02682268097 0x8e429e8183139d)))) (q (q (q (w 0x32a0c1cb4705ce 0x273c34e845d06c2 0x32e338846b1056 0x912131c27d0511) (w 0xf5433c860b056e 0xdb2139c6b90d76 0x26a44b1427d8326 0x21ac02284d284ff)) (q (w 0x17042998014808b 0x12e0258224850f 0x1e7a0e1c1c30b05 0x10c2040c0390102) (w 0x92c12a42899fea 0xad60df80f684ab 0x31404880a50029 0x128400a40a598ae))) (q (q (w 0x29605280c58946 0x2ca163cd711569 0xad42d040b38216 0xac42d042b59406) (w 0xe740bb83cf056e 0x19e415b81d285a7 0x24420e9c6b907aa 0x17c463542e78012)) (q (w 0xadc1588e6b161a 0xef2176c3cf0526 0x200446e842b168a 0xbee4d184050932) (w 0x2bb415c81dd0445 0xc1600483831736 0x52191c6710975 0x1b145a3826b031e))))) (q (q (q (q (w 0xaf479f43278012 0x8c418382d286b3 0x9b422c84a485a7 0x9b604780c708fa) (w 0x9b21b1ce1310ad 0x182c750437f8572 0x1e40888ec4875b 0x1821dec41703e6)) (q (w 0xacc1484061880e 0x182c0f883a1014e 0xf2622e8e068783 0x38620c2c1851a95) (w 0xaec38c43e98bca 0x21e1ce80868577 0xaea191c6c30645 0x6f220bc6b50c82))) (q (q (w 0x104c00b41bd83aa 0x12cc3298f5d06ce 0x257221ec52d0ce2 0x1fc3cf445580de) (w 0x6fc1bf445980f2 0x241d08b9b07b6 0x1e7c048821c86ff 0x136a230c19d002a)) (q (w 0x118202ac05900aa 0x3d0c20e446582ea 0x7241ca441d8906 0x69c0e3896e8393) (w 0x5c432f82f5066e 0x1b14131446781e6 0x55406042638012 0x40c66d41558236)))) (q (q (q (w 0x47e16d811e88db 0x32a0c2c0f90309 0x1b1413181830ada 0x2425986530a52) (w 0x98e64f8cc08197 0x39aa16dc349160d 0x3eda237c5fb052e 0x5aa23cce11111a)) (q (w 0x24044808f1736 0x2094138830a892f 0xe2c30086ad184a 0x155450f8af884e3) (w 0x144c24682710f6a 0x33c2138c38b0e86 0xc2e41f8f2f0936 0x294441f829308c9))) (q (q (w 0x98c4aa44658f8e 0xe0c0ea8143019e 0x884241800d08ca 0x5409c8ca30a32) (w 0x25842fa854716e6 0x1ebc234897712d6 0x17946338cc0801b 0x5477b8fab0272)) (q (w 0x151c5b983cb1bce 0x12cc2a683a5001a 0x2423486710ca6 0x19fc28087430a26) (w 0x36490896b026e 0x10f441f8f550211 0x13844318b73002a 0x11440048c7512ee)))))))) (q (q (q (q (q (q (q (w 0x25fc0068447089a 0x8741998304801b 0x8847b78b3f00f2 0x67400a8ca30122) (w 0xc742a3843d02ea 0x194c4bb84e1074a 0x1d84067c0090ce2 0x25dc24c85550f8a)) (q (w 0x42627088630616 0xf046f38fab1125 0x2432984b30a8e 0x218c18581090273) (w 0x34277897f09c2 0xc444b0400d8a02 0x20fc19b8d0e8213 0x328c7ac8d350146))) (q (q (w 0x547d5841109b6 0x111c51984b91bce 0x1404162838b04e2 0x24844b581370cfe) (w 0x3435186d90966 0x1384431854d074a 0xc2a0eac65512ee 0x7540844271877a)) (q (w 0x3eaa0eac00d12ee 0x1041f68cc1077a 0x1dd455583390f02 0x395c3e287bd12c2) (w 0x10bc33685550616 0x1404265849903aa 0x25dc270886312d6 0x220a006c4df001a)))) (q (q (q (w 0x404c2aa40419b96 0x25dc24c81d581be 0x132c0208e70860b 0x2552006c4df001a) (w 0x98c020c3ed1996 0x1ae42f886091cce 0x388a188c6530d76 0x3eac18883831426)) (q (w 0x126425983491bce 0x151c5b9865312ee 0x16cc141822a8623 0x98c3098059009a) (w 0xc7c0a184810442 0x166720854716e6 0x3eac66d80411ccd 0x17c402c81111946))) (q (q (w 0x194c4bb86bb0d72 0xe0c84040418a8e 0xe9418e83110082 0x4544bb84990692) (w 0xe342c14041a0ea 0x50e72b896080b3 0x1b6c020826512fd 0x14044be850d1106)) (q (w 0x36006854d074a 0xe1415080231201 0xec466b8ae10492 0x1dd43b087551c46) (w 0x198a011c2c50692 0x137c006404186fa 0x8ae2a2853e801b 0x25da132d07f12ed))))) (q (q (q (q (w 0x994006431198a2 0x151c1e5400da0ea 0x1efc3fb842484cb 0x15346288555066e) (w 0x3218ec9770932 0xdc136400d89be 0x87409684590f3e 0x8d40ba8893029a)) (q (w 0x2404782b906f6 0x53626e8946806f 0x1e7a006c4df001a 0x62c23e80a50112) (w 0x24400a40a588b2 0x62c23980a5018e 0xacc77d40a588b2 0x62e2f9832c818f))) (q (q (w 0x186a136c06f182d 0x104c3cf432d95ca 0x5bc6be89e88667 0x1e7c20980af0c6a) (w 0x2d241158ca304c6 0x330466d81770972 0x12cc280900501aa 0x24006890506e6)) (q (w 0x28cc0b18e0286f7 0x5c09a8de71b52 0x258441f81770caa 0x29ac3988c4d00da) (w 0xdcc259874b0ea2 0x244aa81af12ee 0x1fe40c48b4e80db 0x1f344e8883f1092)))) (q (q (q (w 0x2cb43c28783054e 0x33041f6807317ee 0x6bc0368e8b01aa 0x7f4162837b12aa) (w 0x24144a3850106e6 0x137c006897710c6 0x220c06f8fd480db 0x218c4a3897700da)) (q (w 0x9c44b0406d89be 0x408423041359cae 0xaf422c803713d2 0x5dc1b98b490972) (w 0x44418581638012 0x33020fec9470a02 0x9c67d5879f1d4e 0xdcc0bb8b4903fa))) (q (q (w 0x7f600689050a02 0x251a1bdc02707e9 0x1b40fe8883060a 0x20aa036c4df10c6) (w 0x281433881830196 0x2414280806d12fe 0x2433f84df001a 0x379c051879e80db)) (q (w 0x38b2065c4b30caa 0x60e68389af06a6 0x26c44d582d5208d 0x474386870b14be) (w 0x199c0c180d913f2 0x28042d341fd858a 0x1c140c14305891a 0x199c4ba83050862)))))) (q (q (q (q (q (w 0x7f43c94183858a 0xc128873a83fb 0x59416a80db0007 0x1c543aa89b113a2) (w 0x15543e287bb0f72 0x199c0c181fd091a 0x1fc1954183858a 0x240bb901f0112)) (q (w 0x2d2419a8148860b 0x240bb80f1025a 0x24844b5818281e3 0x140c284897d128e) (w 0x379a0c1c94712fa 0x12346a4432b8caa 0x140c490896b03fa 0x1b44be81830a12))) (q (q (w 0x60e26f894710c6 0x17c41f68e670d7d 0xc147978f9b155a 0x25fc3298547073a) (w 0x24144bb84990206 0x173c0c18863001a 0x220c236897712aa 0x251c036897d0a1a)) (q (w 0x14620fec50109be 0x5dc651879f00a6 0x14e2a3839d021e 0x220c0c1897f03fa) (w 0x251c036897d0a1a 0x7f626f800d120a 0x230c19b8017107d 0x25542e781af100e)))) (q (q (q (w 0x1264029800708da 0x2414280897d12ee 0x25f42868883001a 0x60c4bf886303fa) (w 0x137426f894700da 0x26484e80c2801b 0x245aa818d02c2 0x1cc43c4810480db)) (q (w 0x41d2061c7110133 0x360068105822a 0x25dc0c1c0df1caa 0x6be4a388631106) (w 0x7f654888bb1029 0x35c445488311489 0x19ac2eb8a6b0fee 0x1ee43df86270cd2))) (q (q (w 0x2c046de8adb15ee 0xcd6490896b0932 0x3cbc7be8bab16ad 0x9c40888163107e) (w 0x340bb84991692 0x251c296837312ee 0x22403f88948223 0x5dc054816f1946)) (q (w 0x4444314089857a 0x409c1564111835e 0x58e4b08977001a 0xd4c38a81650005) (w 0x2b6c3e287b90682 0xe33384991602 0xc1465180f10f3d 0x328c03f823681e3))))) (q (q (q (q (w 0x2a404484db13d2 0x14ac28d8a330822 0x5dc41f83bd01e2 0x1fe00484b30caa) (w 0x24844b5800d0005 0x58c2c5886312ee 0xe4a3811112fa 0x37bc41f84590015)) (q (w 0x74c38a87f705da 0x2c0419b87c50f7e 0x5dc0298103066a 0x25dc2a3839d021e) (w 0x258400680090ca6 0x251c088897d035e 0x2e001897f10c6 0x32e46828715023d))) (q (q (w 0x1bc7be89550f8a 0x151c087807f0196 0x25fc4bb8863001a 0x25f40d780030016) (w 0x37d2001c9470222 0xd4c39d400b951e 0x37c72a40538682 0x25dc0c1886280ff)) (q (w 0x1c546f7883e8113 0x32e4bb8b010f8a 0x14b425c8139019d 0x1d84702897f0196) (w 0x24144bb8b010f8a 0x388a065c00d128e 0x377444e84410f86 0x384065897d0692)))) (q (q (q (w 0x2c043e287751caa 0x24144bb896b001a 0x218c0448883128e 0x339a001c9470006) (w 0xc4a38863001a 0x241cb400389ba 0x2260048244801b 0x2c12065c00913d1)) (q (w 0x2458640cf8012 0x40e004836681e3 0x1baa087c00907b5 0x2445241118012) (w 0x4e60048bce823f 0x30da0b1c0091799 0x241f041658012 0x6be0048c488307))) (q (q (w 0x36a211bc0090921 0x242d042458012 0x3de00480f684e3 0x300a156c0090a4d) (w 0x243bd42ed8012 0xd9e0049014860b 0x3e7a1cbc0091125 0x2452b43bd8012)) (q (w 0xf86004861e87b7 0x2e6a0d6c0090359 0x2448643f58012 0xdd600483748823) (w 0x582197c009065d 0x2427b41618012 0xdb6004836c884b 0x99a1b2c00906c9))))))) (q (q (q (q (q (q (w 0x2444742678012 0x3ae00480ea887b 0xb4a0b5c00902d5 0x2415a42d38012) (w 0x74e00481d2856b 0x12a139c00904e5 0x2413e404b8012 0x26004808684fb)) (q (w 0x39aa001c1050005 0x21e2f981e316be 0x4165f08fed08dd 0xf4a220c2bd0445) (w 0xa9c04344618196 0x964491446580e2 0x1f9404442599e7a 0x262081c0c70206))) (q (q (w 0x2a5c6ba87bf0be2 0x11b6152849900e2 0x33c0bb82b708c1 0xa6e1aa829a88c3) (w 0x11be18a86c90081 0x2e92240c5e707e9 0x1f142f8877514b2 0xa246c5571aea)) (q (w 0xe4c17f400389be 0x3bd44f589d68727 0x432248c5f30b9e 0x13b2112c22511d6) (w 0x12ee00184a38a9a 0xc26cc889126d 0x175c2388e2c89b7 0x27640d88a090e96)))) (q (q (q (w 0x199c06f85070a1e 0x3d0c5d441b1858a 0x426468e8615051e 0x2d22140c2811626) (w 0x7c444189230272 0x3cbc2558b4103e6 0x25f414f847b08ee 0xa3e1c680a3019a)) (q (w 0x327a0d8c3550361 0xa04147863509fe 0xe342b580030ac6 0x4e41ef899c8503) (w 0x26340a581490196 0x22474781c28297 0x105405784890c1a 0x4bc098879f1006))) (q (q (w 0xa042af814b025a 0x2b0479a84c7097e 0x15ac051838d0002 0x3842214131819a) (w 0xcdc371822f1016 0x199c2e4838307aa 0x37ec26b414b8b9e 0x30445c387850f9a)) (q (w 0x70e2e7883f1e5e 0x1e0c16a80611d31 0x2c541c7880b0e96 0x2f2427885c90886) (w 0x127422683f30636 0xb14333883f0386 0x25ac00189370362 0x173c26d858b1242))))) (q (q (q (q (w 0xc49b8f2f1e76 0x25f40a5893680c3 0xaf40018977019a 0x29405088be8297) (w 0x2964bb8b49002e 0x1b40a2c1450359 0x157c0b080a5078a 0x18415e814b0aba)) (q (w 0x136c2c5813112aa 0x6c444182c50a02 0x12ec4a380cd12fa 0x24dc431897712fe) (w 0x27bc490896b0006 0x45a030c9050976 0x29b44a3406d9e5e 0x24dc03180cd12c2))) (q (q (w 0x2b4c10840a58006 0x1e143c187551362 0x113422589710f1a 0xf8c029411788a2) (w 0x1d843aa86330592 0x1eac3d18391071e 0x2f2427886030b92 0x199c16281b1022e)) (q (w 0x15bc2c580731e76 0xc49b897712fe 0x136c25d892112d6 0x25fc48280a512fa) (w 0x45e431806112ee 0x199c28185091631 0x58610a89548297 0x184052897d022e)))) (q (q (q (w 0x25fc4bb886312d6 0x1864828003126e 0x1f6333840b00f9 0x1362052c83b126d) (w 0xc49b897d00c6 0x203c49b411792fe 0x25fc03081170006 0x18c444406192ee)) (q (w 0x24dc4bb897f12fa 0x3846fa41178006 0x268c40b87551b3a 0x202c238896b1242) (w 0x25fc33380610d12 0x25dc001893710c6 0xe347e341ad822e 0x20220d8c97f126e))) (q (q (w 0x23844b8840707e2 0x3c6c43581b11986 0x27444d1896b1242 0x1fdc4088aab1016) (w 0x25fc33386891026 0x12542ea8003126e 0x2a0e1c95512ee 0x1941558747086a)) (q (w 0x1fe46d7842d049a 0xfbc3c88f1b180e 0x6b42ea84950386 0x274443189611242) (w 0x20443e78aab1016 0x1a2440a88130fee 0x1844bf81170cce 0x77c1dd41ad92ee)))))) (q (q (q (q (q (w 0x10b20e1c2970722 0x1cd4555820d06f6 0x85631187fd0fea 0x55c247826d1e75) (w 0x51c3428e2d0722 0x24840d8880b0fe2 0x199c4bb893712d6 0x1d8a0d8c00312fe)) (q (w 0x10c413d88250e2a 0x6c40398f3b148a 0x25fc49b896b1242 0x2554001896112ee) (w 0x18443183530682 0xb620d8c1ad022e 0x204c4e884710fee 0x6c42e78ac71016))) (q (q (w 0x18449b896b1242 0xc4bf866712ee 0x45c0d683530682 0x63416281308363) (w 0x25841aa88830a46 0x202c1a0896b0422 0x2c044a388170eaa 0x175434288150f82)) (q (w 0x24dc4bb897f0cce 0x45c03088630006 0x36bc3fc81a48263 0x25541f78c071e36) (w 0x2aac3e787f70262 0x202c408881313a2 0x6c42ea84950d0a 0x199c4bb806112d6)))) (q (q (q (w 0xd04431890512fe 0x4c608b81ad06a6 0x202c0d2c9a30c05 0x14a0d6c003126e) (w 0x180c1c887a3181e 0x12bc33382c5028e 0x25ac0d68ef50d12 0x45c333897700c2)) (q (w 0xc49b813112fe 0x14c00180a480a7 0x205a029c97712fe 0xd240308af31ed2) (w 0x14e029897f022e 0x14044f683371cfd 0x251c03f8d931106 0x25f46c980cd1106))) (q (q (w 0x218c482805312ee 0x1aec305813880c3 0x1944365818d04e6 0x112052c39d00ff) (w 0x2c743fb871306d6 0x1d443a989ab1346 0x1166fa8a090e96 0x37c022848b0341)) (q (w 0x45e00189371242 0x134c0228f630e09 0x1444200848f0f6a 0x25ac49081171792) (w 0x251c00189370a02 0x14c4bb84bb008b 0x123c4d2411790c6 0x2d042518bc90802))))) (q (q (q (q (w 0x25ac490811700e6 0xb14030890512ee 0x45e001893710c6 0x1d7c34387a91ac5) (w 0xe0c71a89cd1016 0x14244a386cb050e 0x14c08b844708a2 0x24dc4b08061120a)) (q (w 0xb147bd41178006 0x1ea400e86768263 0x1d643af8a5f0e26 0x14240d0c131003b) (w 0x6820d6c353058a 0xe7414341a1858a 0x1b2c0d084470363 0x45c1a981ad128e))) (q (q (w 0x1a8c49b896b1242 0x218c001890500a6 0x255208bc96100c2 0x36520d0c80d0002) (w 0xd0434183d5061a 0x9dc14381a1066e 0x1fdc4e68adf0706 0x1e8c3d387611362)) (q (w 0xb1458a84cf0f56 0x1a8c4bb8003126e 0x220c0c686cb12c2 0x141c33484f1128e) (w 0x241408b842f0a06 0x58208bc05300c2 0xe74143807f0002 0x24dc4b58e7f1106)))) (q (q (q (w 0x13b203fc9770006 0x1e8c6b141618006 0x34c2005c74d0016 0x202c40889a30f9e) (w 0x44aa85cf0d1a 0x1fc29b800b01c2 0x25dc4b581610d96 0x2584030890500a6)) (q (w 0xc49b8863022e 0x1c2c52f82108017 0x25ac05286f10e1a 0x6c203fc003126e) (w 0x1fc06a815108b6 0x1d84098407f9bc6 0x14a052c3530f8a 0x148c0c6807f0a76))) (q (q (w 0x29458089470d96 0x14c351897712d6 0x218c08b8961120a 0xd544418341066e) (w 0x112005c0610016 0x1a343438f1d09e6 0xcdc6fa80d9188e 0x3a8c4a386cb07aa)) (q (w 0xe0c44182bd0312 0x1e244e689d908ae 0x1e9c3b087551362 0x248443687ab0f46) (w 0x1014030890500a6 0x24dc20689a9058a 0x25dc00588630006 0x11628683348017))))))))) (q (q (q (q (q (q (q (q (w 0x196c21887051d59 0x15ac02c4061a092 0x26ac0398e3e80b3 0x22cc150876b0cfa) (w 0x2ce4374873b0e52 0x38406c83892092 0x24841658e472102 0xc49b82c512d6)) (q (w 0x18c4be89770692 0x24dc005886312c2 0x2dcc7f040638006 0x76444182ad07d2) (w 0x3754001893713b6 0x1b0c290881b07ea 0x1eac3ba88b280ff 0x36443680a58dd2))) (q (q (w 0x25ac4908e4701c2 0x24dc2068349058a 0x1fc4be89770006 0x14c005886300c6) (w 0xec2005c4bb128e 0x33427640538df2 0x5dc09c83ce80c7 0x45e32280b080ff)) (q (w 0xb742588f8f1639 0x272c26785fb05be 0x1ee43aa89a30ffe 0x26542aa84070f8a) (w 0x24dc490897f14da 0xf4a098c4990006 0x5f41ce82b102ca 0x4c40b0c6c5149a)))) (q (q (q (w 0x25f4482800b0626 0xb74258878a8263 0x27444e584cf1502 0x1ee43b087551346) (w 0x26542aa84070f8a 0x24dc4b5892112fe 0x25520c4c4990006 0x272c7d3823f060a)) (q (w 0x19443aa89a319fe 0x25843e287b906ce 0x6243628ea30aaa 0x24dc4be89050262) (w 0x1e7a098c4990006 0x7c40f980890266 0x28c2b584ab0dca 0x6d46984133871a))) (q (q (w 0x25ac0d3813312aa 0x6264bb8003126e 0x12ac7988213024d 0x5f41c680a30266) (w 0x68651889548267 0x8a2098c13112ed 0x4cc25580ed03e6 0x21b2076c0a3071a)) (q (w 0x2584347875f0f52 0x6b628681fc8267 0x33c23082b10271 0x1b540d68883019f) (w 0x153433f86a30363 0x7c442641b592ee 0xadc04441fd8562 0x4bc0fe807f0423))))) (q (q (q (q (w 0x2c20aec39d02ba 0x2c632886b30c7a 0x24dc4bb8ea312c1 0x358c34441fd8006) (w 0x1eec3dc89b11346 0x2eb440142139602 0xc40a48139012e 0xc60be815d1e62)) (q (w 0x4e44ee811701a5 0x20425b8b49025a 0x5f45b98031024e 0x2c07c86510006) (w 0x140428688830063 0x24dc4bb81fd0426 0x24140da897f0006 0x34e00583130262))) (q (q (w 0x13240a4836f1339 0x45e09684b71692 0x4b656f89d511c1 0x3cec5c882051641) (w 0x4b471685f90802 0x1724109805f0a12 0x84a096c4990cce 0x24dc4bb88830a1a)) (q (w 0x2bc3cf41498006 0x2240a88fc1012a 0x2cfc0b780b10272 0xe740be80e90246) (w 0x385c2c3409581f2 0x1fdc57081a703fe 0x133c3d587a70eaa 0xfdc26484ad162a)))) (q (q (q (w 0x140407c80951bbe 0x25842b589770932 0x24dc00582c508a6 0x80404c40e98006) (w 0x1d541808ae103fe 0x1a2440b88130ec2 0x194416286bf0cca 0x255407482128133)) (q (w 0x25dc096897f100e 0x24844b58003126e 0xecc5e140e98292 0x24840964149801a) (w 0xc49b897f12d6 0xc099412d92ee 0x4e45fe80888267 0x132473386470d66))) (q (q (w 0x182404c415d873a 0x73c0ae85010a36 0x3e40938f3107f6 0x25dc40389550ad6) (w 0x2c0be839d0266 0x4b407489770932 0x22412e81508133 0x2cfc058813900fe)) (q (w 0xe740be812102de 0x2c41cd415d81f2 0x16a4028812102de 0x20445558b5107fe) (w 0x145c35f86650d12 0x140428d860913fa 0x5f44bb8b7302ba 0x14602e8651073a)))))) (q (q (q (q (q (w 0x377c0ad80971e61 0x4b40748099024e 0x4ca04cc00b02fa 0x2c074800300a2) (w 0x106c4364051825a 0x186a058c937080a 0x376431987f71cb6 0x2c543d187a703be)) (q (w 0xfdc26484ad099e 0xb1440389550ad2 0x1fb400189371242 0x1e3c0288ddf0162) (w 0x3e404c805d0aee 0x1404284850d1106 0x25ac490805f0426 0x126400189370016))) (q (q (w 0x34c09686a312ee 0x25f2028c9050262 0xac40b2409982c2 0x49a058c3d307ae) (w 0x34e04184631c7a 0x25fa074c081024d 0x25dc33f854d0362 0x153c56b8afc825b)) (q (w 0x20c08b41318932 0x220c07c81270102 0x2c0be85010a1a 0x173480d8bd48103) (w 0xfec36e819f0ef2 0x27208bc0190066 0x13920adc5e50bce 0x5641e281390c16)))) (q (q (q (w 0xfdc0128e670dde 0xe7400180951bbe 0x962b5800b01f2 0x1c42028eb31b61) (w 0x196c3c741398936 0x566819850b0a0a 0x1fdc1c782550465 0xe5a0aec7a71392)) (q (w 0x2bc02d883f03ea 0x11443cf880317aa 0x4941f6803508be 0xffc20084c90e86) (w 0x180c26784d3095a 0x29845a4815102ba 0x14040ac888301f2 0x14419b896b1242))) (q (q (w 0xc4c082849902fa 0x25f44bb8a6d12c2 0xc49b800b120a 0x38c119405b92fe) (w 0x954445819705c2 0x2c743fb838f10d6 0x271c3b087551346 0xb143e287b90f7e)) (q (w 0x2c04091805a815f 0x1444b58921015e 0x41424c8003126e 0x2c189897f12ee) (w 0x48e341814a80b7 0x26d43dc81a502ad 0x2e4453b81231602 0x1b541c183d50526))))) (q (q (q (q (w 0x199c1a083530b92 0x25ac490805b0cfe 0x15340be8051066e 0x2414001893712fe) (w 0x2c18989770932 0x1e3c23887b880b7 0x40cc28585050aaa 0x45c41f41238932)) (q (w 0x2554280892101ea 0x45c05c883e822f 0x2c07c815101ea 0x3d62808051066e) (w 0x200c04b8f3102d5 0x38b4234854b1f82 0x25fc4b589210706 0x140c28485c902a2))) (q (q (w 0x3e453083530a02 0xcdc00583551106 0xc49b897f0a9a 0x14141c88478812f) (w 0xcfc1a881230a16 0x399c76d41178932 0xd60a880a3006a 0x3e45a48f3101d1)) (q (w 0x61c07c80350016 0x248428081171106 0xcdc482800b12d6 0x29b44b0805b00a2) (w 0x25fc001893712ee 0x62407681a0806b 0xe442f8862d07fe 0x1ffc30184cf09a6)))) (q (q (q (w 0x258400589211506 0x36c4bb847114da 0x268c001893713a2 0x16c3dc87bb0f9a) (w 0x25dc01a8b01120a 0x4b44be403592fe 0xd602d8905006a 0xfb42288bd5107d)) (q (w 0x3cc4264874304b2 0x134c07a84ad0802 0x21ac5c28603099e 0x41424c805b02ba) (w 0x220c5a480f912fa 0x5f4490896b022e 0x140401a800b120a 0xc49b8051066e))) (q (q (w 0x2bc58040ed92fe 0x1444b5892101da 0x41424c8003126e 0x271a01ac03512fe) (w 0x1b5458083d30706 0x25dc01a867f012e 0x5f402d8051066e 0x2c482897f0a9a)) (q (w 0x377c6418132806b 0x63c005831300b7 0xcdc3518a051916 0x25e01a897d00a2) (w 0x2c04b805b0131 0x1a8c5028c8b031e 0x24144be8051066e 0x2e2c040405b806a))))))) (q (q (q (q (q (q (w 0x220c0c383370a02 0xc4c482805106aa 0x2cc74240818016 0xc204bcb3f0d7e) (w 0xc43689610a36 0x152458087b91346 0x4bc5128081012e 0xac415b80f10112)) (q (w 0xcdc1ce83cf06b2 0xd544418187006a 0xc4c482805100b6 0x252018c9770016) (w 0x944aa40818a02 0x61441f84a90172 0xc28080811bbe 0x19fc01a83370a9a))) (q (q (w 0x16c1aa8883030e 0x2414018897700a2 0xe4c58e40258016 0x2c043e287b90ec2) (w 0x25ac4d48961004a 0x16c1a980350d46 0xc449b897700a2 0x65a012c2c50006)) (q (w 0xa9c106820b03be 0x146c0c2408180e2 0xfb460c82c0812b 0x1a0c5228bd504de) (w 0x25dc4b589210a12 0xdd204bc56b107e 0x2cfc02780bb1cee 0xe741e78245065e)))) (q (q (q (w 0x140c04b404f830e 0x268c4358080812f 0x1f143dc87610e6a 0x18943c38a3e8103) (w 0x2045808683012e 0x2e409c895512c2 0xd044b5883f00e2 0xd54441818706a6)) (q (w 0x2c482805100b6 0xc424c8003126e 0x252018c29312ee 0xc40278ddf0a92) (w 0xd419b839d079e 0x16c1aa8883030e 0x94005890500a2 0xc0468936804b))) (q (q (w 0x14b418e4031804a 0xec1fc84a4806b 0x46c04581c108fa 0x14140a0403b8572) (w 0x1c7c1718cbb0256 0x1cec07189130042 0xe241c282a10dd2 0xec44358b850e2e)) (q (w 0x1c6c4d188b30756 0x1eec3dc87750eaa 0xd1c24c85550f8a 0x25ac4908977058a) (w 0xc440018937004a 0x283a010c025068e 0x40a027c50d0b3a 0x4401b80f9092e))))) (q (q (q (q (w 0x14604181730a5a 0x3b6c374801902b5 0xd144c28ed902a2 0x20fc01f8f89066e) (w 0x940b9896b1242 0x24dc5c2886b12ee 0x3e401886710a5a 0x2c01088830006)) (q (w 0x377c0488102807f 0xfc0418051006e 0xc42a6852d01f2 0x84441802502e6) (w 0xa2c45940318016 0x25f41a4824915c2 0x268c4358b850062 0x1f143dc87750eaa))) (q (q (w 0x24dc4b589210aaa 0x944bb84990006 0x8401a88828063 0xc2010c0250062) (w 0x25f41a4897718a2 0x392010c0250042 0x2a012c86b170a 0x1da005c02103da)) (q (w 0x3344824021880a 0x29b44c0403192fa 0x6c49c897912c6 0x160c15b85ee806b) (w 0x395c43d4037821a 0xd4333829b1102 0x2c00d80030406 0x1bc24e8f78807f)))) (q (q (q (w 0x251449f892b00a3 0x6c001803f06c6 0x30ac443403f8016 0xfe01f88671302) (w 0x221a02dcdc307f9 0x1de440887b14da 0x25144a58051127d 0x370c430405186c6)) (q (w 0x1f1438a805b14da 0x29b441b40818aaa 0x20d441e88391086 0x1bc06f8d288107) (w 0x1dc101808110ce 0x20c01f803d00a2 0xfe001800b0036 0x24d449d81ad10e9))) (q (q (w 0xfe0bf803e80a3 0x2422040d00f20f1 0x204433896513b6 0x20ec49f408180ee) (w 0x2044a2894b0117 0x2c00d8003007a 0x23dc19480be811b 0xd404082db1276)) (q (w 0x206005801b0006 0x21dc5a680df03ed 0xd8c4a2894b11f2 0x2c01f808d0102) (w 0x2594098897a807f 0x1dc1aa850d0fd6 0x2c00d800300a2 0x14602889388103)))))) (q (q (q (q (q (w 0x6c0408d3d12f1 0x20600180510016 0xfe00584eb007d 0x29b424c81d50bbd) (w 0x2460058003007a 0x257c4308c0520f9 0xf400d8091012f 0xf403b800b0006)) (q (w 0x246005801b0006 0x26bc18a83830161 0xfc04686cf1352 0x259403b886701be) (w 0xc01e801b0122 0x17146e1403f8016 0xd8c4a284050be6 0xf44a5801b127e))) (q (q (w 0xfc43b800b0006 0xd46158866807f 0xfc02880770102 0xd6005801b0006) (w 0x252c495801b0115 0x2c0018035128a 0xfe275800a806b 0xd2028d0791211)) (q (w 0x349c02d4035807e 0x29ac25e8a7880b7 0x15543dc839d1346 0x16e24c867100b6) (w 0x6c2ef8dcb11f9 0x6c04b8ea300b6 0xd4001800b007a 0x21ec7518880806b)))) (q (q (q (w 0x2c001803d0036 0x41f201ac03f006a 0x21dc00d893f080a 0xc01e803506c6) (w 0x2f444c40358016 0x1e9419489390932 0x258a01fc003126a 0x4c202dc85b1856)) (q (w 0x41f443283550a1a 0x13ac00d805b080a 0xfe01a803f0016 0xfc4bc8c2b1ce9) (w 0x21ea01fc00b006a 0x21d400d805b9d46 0xfc440800b0006 0xd46158b4c807f))) (q (q (w 0xfc005836310ee 0xfe2758866806b 0xd601a84e70015 0x33a01ec03d1271) (w 0x2363678081862a 0x24600d896311fa 0xdcc29681770779 0xf45368b4d13ca)) (q (w 0x25c4fb80ce812f 0x6c0288091062a 0x27d40404051807a 0x186c1fa8c22812f) (w 0x126432589970fe2 0x206c2e68671080a 0x23e4483852d13be 0x24402889f5012e))))) (q (q (q (q (w 0xc005803d006a 0xe0c1ed808280a3 0x25940bb8147105e 0x1b3c6e98d930cca) (w 0x258c1fe83730a5a 0xc01a801b127e 0xf2041c00b00a2 0x2c02880031352)) (q (w 0x26a447e40838106 0xf400d80830123 0x14602880030016 0x240c4bc89a90119) (w 0xd400d805112be 0x146001800b007a 0xce44358bb90dd1 0x1ee43ba87151346))) (q (q (w 0x126482485550f8a 0xeac1c187e68107 0x17342aa87c50eea 0x1b044f989df066e) (w 0x12640418e8112ca 0xf9400d895b122a 0x6c49f89630a5a 0x20a046c83b0107)) (q (w 0xc01e80511d46 0x2660058097806a 0x1f745d28f031279 0x134c3d383f50482) (w 0x101432586c11036 0x14b404680991296 0xd40288083074a 0x20e001800b007a)))) (q (q (q (w 0x2c04180971699 0x2364d4893e8107 0x12b47a340978036 0x17c44a98de50992) (w 0xe0c06a8ba50482 0x206c19b8a731d5a 0x2dbc32589f313be 0x257c1d286c712f6)) (q (w 0x14b402889790036 0x2c01e808312f2 0x20c73a80350006 0x14600584e70016) (w 0x24ec041c6c9019d 0xc5c02880350c9e 0x2c00d892f11ee 0x266001892b0006))) (q (q (w 0x11ec24281450201 0xc040ee82910c22 0x17c1098509003a 0xd6403f8337014e) (w 0xe0c41c8177057a 0x1a8c16285c90dc2 0xc5424c895b122a 0x2c00d893f11fa)) (q (w 0x20ec0288099006a 0x8b4040401d8132 0x74751801b11fa 0x1fe00580350132) (w 0x1fc47c807b0101 0x760058035003a 0x12642aa80230f89 0x6c4858931125e)))))))) (q (q (q (q (q (w 0xc00e80510016 0x24544ad80608047 0x36f4011800b0036 0x14400e834905a2) (w 0x113a011c0231d46 0x1ee82d80619472 0x134c07080d90149 0x41244a0890f1a0e)) (q (w 0x6c49f84050692 0x24ac028801d0016 0x418a00ec0230006 0x25d432d89950e0a) (w 0x247437d82c51332 0x301400d895f12ce 0x2c00d895f00a2 0x744a28003126a))) (q (q (w 0x24aa011cebd003b 0x2c0018023012e 0x269c4af4023803a 0x6c4af8c050036) (w 0x8c00189350016 0x20c427401d803a 0x216c5368867142e 0x9416f40238036)) (q (w 0x1e0c3aa89a315c2 0x2b82012c2c50f1a 0x1d2c3f88cf50372 0x1ce439188010bea) (w 0x41a400f87790efe 0x4dc0128b590856 0x17c202885d0d02 0x216c09885090932)))) (q (q (q (w 0x1f2400d80230692 0xd4028800306c6 0x7e00e800b09d6 0xb143c783870ff5) (w 0x7c2e781b300f6 0x126402f885d0d02 0x8c1a481310a12 0xd8c3e4801b10b6)) (q (w 0x13ac01a80510006 0x216a00fc01d0016 0x2c275801b162e 0x7c001801d0f92) (w 0x139c005801d1cea 0x192c23740038016 0x76273893e8017 0x39246cf81dd1c3d))) (q (q (w 0x333200fc567080a 0x9c5fb40239de6 0x32c21e402580d2 0xd60b1836106e2) (w 0x842028c5450825 0x1b2c754405f8562 0x1fe195879e80d3 0x186c30e848f0511)) (q (w 0x20e4fc89e08103 0x414c38488db0f1d 0x2663168a30812f 0x327c66d822b0665) (w 0xacc5d940a58966 0x2c62848da4815f 0x2ce3a08a451a72 0x2e653088190029))))) (q (q (q (q (w 0x2ee00183791bad 0x17c41c681f1137d 0x29b41c58e1112c2 0x75c11140bd8932) (w 0x1a5424382830b06 0xfd46ef8c450d7e 0x60c1bb8a03038e 0x60c05e897f0006)) (q (w 0x13ac4bb81ed0006 0x18c41f586df2046 0x71c50182f505f2 0x296a05ec00301fe) (w 0x126453689610396 0x1a8c05e8977054a 0x377c24b40bf89d6 0xde440c81510022))) (q (q (w 0xc0bd80ff0a5a 0xd2c19d87d68023 0x5a2066c05316d2 0x1cd41d7905d037a) (w 0x14042ab87c50eea 0x20fc0088883063a 0x15bc010806b00e2 0x2f424c82a512d6)) (q (w 0xc05f897f12ee 0x1f1470e82748023 0x8e42ab8ddf0c12 0x258418e85010a52) (w 0x25fc15284990022 0x153405e802b12ee 0x13ac00187a5017e 0x442748e128023)))) (q (q (w 0x4427589048023 0xc0158f2909c2 0x20640a482868023 0x1a446e0406b8a46) (w 0x2f600181710e9e 0xe340f98a5d01a1 0xbdc31d80a4817f 0x12e429684fd0dfa)) (w 0x6cc0030e9e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15369773261),(1,53),(2,19949194611137382822494212),(4,77380661402826375878418604),(5,1148554809546645544),(6,140200686117036),(7,631419243840446822990715346996),(8,15369183356),(9,77077212075463598836686900),(10,14631420108),(11,8117414155483543027825),(13,2040039),(14,136904633532512),(15,57430470473816838589161559),(16,3800421136335435538440),(17,124831036756716159261925446),(18,12101573072440155906053),(20,515044718053547161499015979150),(21,12953264180),(22,17047003262),(24,136354542354496),(26,1153060605781278865),(27,41875387953297747012661548580955291688),(28,84121834545192),(29,554649429545173411922241953832),(30,136903559970902),(31,139654687866904),(32,9445854497301805334568),(33,136901613223976),(34,74958013011088825471434781),(35,1130506872912248884),(37,574460400068223070638363279400),(39,4612122915424696803357),(40,1108003719927685255),(41,4169450593402942357552),(42,609136020754357694537387008135),(44,1062976521021718568),(45,8486204897577180782620),(47,106115355779112),(48,1616854395881578575),(49,1139547059529457816),(51,4686036006804967432252),(52,140203706294465),(53,348491517555200380578766301347171739533457),(54,1261144244769464340),(58,7261949488229886841417074185797648),(59,9371981903127164674076),(60,79723788034088),(61,4169450606049742217295),(62,38388006967746293205229647),(63,8523395679382683140228),(64,61146779990770796343361395656575426618),(65,871541827770093105021769105417),(66,869295894159401012),(67,38387564200849225810255880),(68,12483674284),(69,8486511150049497186391),(70,1035951066040688681),(72,1035933473250476073),(73,8117450199125244149812),(74,7600981899656576573585),(75,14943448025054197596189),(76,59152937974805060812076298202421510180),(77,1042376646607885932362908114969),(79,515044717463179285298995593348),(81,127008962027560),(82,609135718449129328132312170642),(85,68009715093587312283549831),(87,7674633752568625430568),(88,123315045764145496264917058),(89,517249969098023313576881591726301948264492),(91,21104030014093391959346481738845511724),(92,7600905323069748445329),(93,139105000063133),(94,626472017561105867153626923155),(95,609136323244116540526045487144),(97,5699966237065057476914417160757256),(98,123709689569425),(99,6457081081462711713832),(101,12953575596),(102,153825576576382884385822334307607022780445),(103,1153027619828244520),(104,8560118003803140194344),(105,41210611584698743130936717151176892456),(107,47830702170131),(108,9335083943821818757277),(109,25636626491),(115,9445872513348574822452),(116,55616491349509745386078248),(117,5192928283521803565767378060378284),(119,136354878636073),(121,10000425012),(123,6789185535630768283700),(125,1144050652176719934),(126,9335079406134445023319),(127,10268876852),(128,7674633752568625463336),(131,10000310324),(132,9150620958300805275713),(134,8560118009300698333224),(135,103915527053364),(136,887312491222278278),(143,106115557081140),(148,55617081744406991669878824),(154,337596666116507387925784946367904568639513),(159,1860056472676524119),(161,74961886890405145694969936),(166,16644759648),(170,4219177004745136744132275436822568),(175,53332421566493),(179,70126183868674899044253736),(182,1116972981668618280),(184,12013690932),(193,139100905914420),(197,38387896287284599861149758),(200,140202699579596),(204,5030433766649328198130347169816625),(205,188024743452742),(206,968387180119597189),(207,76473265985273360310304932),(209,1067415241476546640),(212,1319612969298419756),(215,106115355779217),(219,10773132750418941878276),(221,10773348927599102173188),(223,95118829191208),(225,572019278237474841),(226,90718635196456),(227,125905154768936),(228,8449315930624192716840),(230,125905692565556),(232,125905155432500),(233,5192928282311992302438310472843304),(236,139103523578070),(237,227065795887207),(242,15385327720139343044668),(243,563009333559517264),(246,16644251744),(247,96218475716648),(248,127005338427432),(249,127004801294376),(252,126455515504681),(253,574473697957081919180745261096),(257,9664471121),(259,4685981962509524385841),(260,1715962174986035298),(263,76170739314895133405356118),(266,6571780519281169461847835686543368),(267,43985162936328),(268,128104984256552),(269,136349106446417),(270,6493974569610130808872),(271,119998505633616957727252489),(272,77077507502623844883153030),(273,6789194543930004275240),(274,70126183868681498664402984),(275,8560081975006121230376),(277,125909048418501),(278,1157562001888428096),(280,106115556941876),(283,828760199649271860),(284,16980353230),(285,70125040134514633423773736),(286,348491518001475305788168711197196873900112),(289,1112492474402897972),(290,7121298999747664085137),(295,1603336999258169389),(296,1788082988123365394),(297,1657386790648389669),(299,126034501461787381667758092),(304,139104932306996),(305,8449599697538193670292),(306,9408879932265526198447),(307,7674764375102713897012),(309,1153061707776221399),(312,1148513574035103796),(316,59485508672314747789346716269643661378),(318,77380661308229890432180276),(319,1135033558256771113),(322,2924887),(323,9445881510652964077758),(324,2292174755704676234238833057022001),(326,136902151184436),(330,175926222905385),(343,61150653938432733937399144193888419856),(344,106114751782952),(345,97318524297256),(346,9408623190248964653096),(347,106114751766568),(348,97318390079528),(349,8449410521610939695156),(350,106114751537192),(351,567611759503734255397161606097245829398557),(355,59485488392382837678799481556271841326),(357,8389140539),(358,74958713987345482345054233),(359,12550823988),(360,68725987041340),(361,1148524018388074536),(363,77078356079860737182433332),(370,101716839407668),(371,1148541614467588280),(372,103916265316404),(373,103916265185332),(374,76472675441738631404036244),(375,103914923008052),(376,846777896962129972),(377,846777896961998900),(378,828760198978109492),(379,846774597487591476),(380,846777896022474804),(381,37729248601662889456968688040139439198548542373913),(382,20771337599837721755952508793843449885),(387,106115287646248),(388,77380661402826375006118054),(389,9150575970685123567641),(390,38085258954455229361668140),(391,572024229798387759),(396,8560320698770512724020),(397,4686022496006420693039),(399,140202162569366),(400,1116998273120534569),(401,1148557008301170740),(403,77078356088887729727217852),(405,1040453574143393927),(406,1265573625080938576),(408,63475837256996001871011892),(410,74958013011088825471696956),(429,1819512526996881452),(430,106115557187636),(431,9408947487359112798260),(433,15033171992),(434,77077138351537698848776244),(436,106115557072948),(438,77380661164109752943386676),(443,139100905906228),(444,139100905775156),(446,136904835899432),(447,5172569103800887360316699251736616),(454,128108608659496),(458,8449347462419258081413),(463,136355080077353),(465,176480005660701),(467,4612194978515957301277),(468,8560320695475333529748),(470,77078097843478997297913991),(474,227056064061478),(476,136355080093737),(477,279249567927812121),(479,128108541542441),(480,1148544910317723688),(481,1843312),(483,8560320698773867495464),(484,138554371514557),(485,9408879932265995960495),(486,391851654850789436),(492,876646),(494,67),(496,9445872513898734010420),(499,1022420481855488052),(500,9408979014206778736845),(501,1022418281489924148),(506,17114325164),(510,16710942744),(518,6912925703),(519,38387564223370526038982704),(520,1148555909729329329),(521,9076798001593970188423),(523,42540468488704677973162778158857093172),(524,569517103203430547493825347719),(526,8486502186286723874976),(528,70126147029240944149037108),(529,118208037281844),(530,1153027619828146228),(531,1873559574641500228),(540,2251609936497299083896645445173292),(541,74958713987345479660371985),(543,279807395833728110513388732462),(544,58337459945912690623447080),(546,990910128676118580),(548,68916889231285581740482612),(554,2271793298505211346592743012057097),(555,12102181084233474818073),(556,80274080735272),(562,4685981958111477702673),(563,8458319457476358025191853509738536),(565,1148557007965921332),(566,4990044759104938979264979693543441),(569,1117016417277452433),(570,77380587498732847335899188),(575,767592647460862372931299409972),(576,1148557009107067071),(577,15436669071),(579,1139542110049198132),(582,42540468506038252094589711676367970352),(584,4686036006804967432284),(585,193522435891277),(587,77077212075463599038013581),(593,136353804386401),(597,1071984270166769830),(602,1860056470931177476),(614,188030649032774),(616,53332488167441),(618,9408965508355027689662),(619,15385147566807593812028),(626,9445881521099197178046),(634,4612194960922160373785),(638,10537312308),(650,123709756571796),(651,1148548762098712766),(653,14832746653),(654,9187347846801478811700),(663,68010194789996373361197108),(664,9445872513898734166068),(667,1148554259522642124),(684,1035890043883544624),(694,15436906723),(696,828760198978150452),(699,53332153065480),(710,140754468184116),(712,1612350795918622767),(714,279807698139001511263187812377),(716,1148554809747972148),(717,7674566190327542120583),(721,77078356079875578777509940),(722,1112492474402766900),(725,139100570230836),(727,9335097462319832473652),(733,3984951637365066612804),(734,633902378285772162791220944948),(739,4169256927621164466193),(740,69827377684542),(748,65804250032558405567460275649184743465),(749,1603350193599430733),(750,8276163990502839726534314276036674),(752,13429788193594314162220),(753,9408979013652660330548),(757,1062975421308510260),(758,9408979025202096079020),(759,138554371571884),(766,572013784102264911),(769,22951977047),(770,53174799185892145231849694438059352070),(771,13503584176538181550126),(777,131407076245678),(779,1044961019980455988),(780,23689764889),(789,69826370871356),(792,1112490274037334068),(793,1878068121400131634),(806,846777896962039860),(811,136352395419774),(812,990907379897016372),(813,6510272591),(815,103366442246196),(829,53332488675398),(830,292766964349345800),(832,548888),(848,76473708738658527365038268),(853,81922609283096),(857,1148555359436914863),(861,1153061708313116862),(867,69825901289537),(879,1130504672546816052),(880,6509764625),(881,14020097521898996146236),(882,9335097462319832473764),(883,1751958533056086060),(887,16913375373),(888,153934379556884),(889,292766964349476889),(890,56630687875110),(893,563003285842878534),(894,1139528916379344948),(895,4612194980717128065053),(896,950360687451996212),(899,871547570499917299768749309996),(903,3449113),(905,3514649),(906,3547417),(914,15089999660526313381934),(915,77378373754327766762922036),(920,3481897),(923,8560320677882342178868),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(932,123615026459538941398024208),(935,103365100068916),(939,707147614802567220),(944,3547447),(946,1711436585125814331),(948,1144040757645729833),(955,3252549),(964,3481929),(967,14942340130748496445506),(969,14610298737421724516418),(971,14362132566),(973,47834057613320),(975,9798992004),(978,14362550358),(980,3514711),(982,1253462),(984,4340792219695872951287995519500353),(985,127243353521455010417049625),(992,3514721),(996,14362001432),(998,3416421),(999,3449189),(1001,2924897),(1005,4686022494356817559590),(1019,3481969),(1030,14020088513050473963580),(1031,69827377684545),(1036,7564011834922329342097),(1037,1153061709319733421),(1047,508960086958481425),(1049,77078282130749906077515828),(1053,69826572509271),(1060,107603732989098573951705156),(1064,14942159953224739758086),(1065,13577366650332836798481),(1076,4612235513113841639501),(1081,8560329651539981705241),(1087,4686036006804967432233),(1090,7896071240446439505981),(1094,4685981954811802279998),(1096,14021128846212858257453),(1099,218276010057732),(1100,1585335794821365789),(1102,563012082002829357),(1105,13577312604387119865903),(1118,13023973341918680359004),(1134,1477237308465479748),(1136,13577366650331427348521),(1138,86321931657268),(1139,130302598029444),(1143,572019281995948073),(1144,436899746758729748),(1164,4612194980717128024093),(1169,136349240836228),(1172,15385147566807594008612),(1185,10920927390935567114248),(1192,1585447395251560456),(1206,216195324518277128),(1208,1477224662806372377),(1210,56628204478471),(1217,188023401275474),(1219,125732454681499390244528153),(1221,210015244755006),(1225,279807093676109723846278717476),(1227,27716673606),(1229,47833453633544),(1233,3383639),(1236,6912925737),(1237,3383607),(1240,3416445),(1244,563017030409396301),(1249,391858252255797268),(1256,3383679),(1264,14611406631727425667101),(1271,136350247157824),(1272,4612194980717195272240),(1275,1157562001888608320),(1279,3137889),(1281,101715093651496),(1283,2941271),(1285,1603336998251692068),(1288,4612122911576070422557),(1289,21542740048),(1294,1153061709319864508),(1296,210015244730433),(1299,35738289045542),(1306,136905774579798),(1309,136349710721076),(1314,262470492037476332793191841836),(1317,572025878327337020),(1320,4169459609948045951024),(1322,9408979015306290380975),(1326,9076843046387410083975),(1329,1148557009912398008),(1333,3383655),(1334,572019281996030039),(1335,210015244476478),(1336,9335052421375286984858),(1338,140204712927420),(1340,9408965514403885097150),(1341,17046904958),(1344,1720563082667417662),(1345,227057674674238),(1350,3121509),(1364,9445881489759759958192),(1365,3449161),(1371,28789907476),(1373,56630687506440),(1374,14020088508101261893661),(1379,14020088513050473963612),(1390,262469585527588075255755751428),(1393,15385147569556372815908),(1394,3023129),(1396,175930383802416),(1408,193521630584924),(1413,4612235516959917588540),(1416,4686022496006555140144),(1427,14020088513050473668653),(1428,175933739245628),(1434,18790817817),(1444,990895282853224595),(1446,138555176222816),(1460,4169450602750603296816),(1461,508960090381402120),(1462,1157565308677881968),(1465,17114554525),(1469,1441220604597764125),(1471,292766964349345812),(1472,125358017388679),(1478,15101247574),(1482,3579082725447514095624),(1489,292768063860973588),(1495,16644841558),(1509,69826371051585),(1513,360326454774497288),(1514,508966136084504593),(1515,3984951637364395507720),(1516,567044850418962585529831628948),(1517,1121502421094473780),(1518,1720444884831576111),(1519,34156213174254881468710950),(1521,70126146921143557438939268),(1522,34156213174254881670037540),(1538,117655261208647),(1541,633902377916805766566206816407),(1549,911223011752837792163388792849),(1551,1135012671898640540),(1558,1612345298226176038),(1570,9445881522749001416894),(1576,508960088569380905),(1577,1139540462862303411),(1581,43985162936337),(1583,1441214007528095785),(1585,71939646596776409890603142),(1587,130307430326404),(1590,572025878663102526),(1591,16912449560),(1592,20804255763),(1596,18790686725),(1597,8191322747111268819079),(1599,108313439338637),(1602,24763965520),(1606,37783101282018770190213128),(1608,10367579136663048814640),(1611,1720545490481061935),(1615,125908712800453),(1617,136353871487108),(1623,20804149295),(1626,14020088501504192159789),(1628,4612194980717128286268),(1632,120960709066900),(1634,563009331411796028),(1636,1441221708136063035),(1638,227054990180414),(1643,1396172513696170031),(1645,1031445275376517253),(1648,176480140083262),(1650,2398292928205630521352),(1655,572024227247931452),(1660,43985028718600),(1661,15385147562958698979373),(1662,1477236207812550661),(1663,139104865722574),(1672,2150158270771006118225883240243209),(1673,197366498344998),(1674,8539156906375356124217553421959193),(1676,216195324652494856),(1677,13577366650332836921392),(1679,123159329734855),(1683,18858385488),(1688,107607016027613452670001156),(1695,8523358256),(1698,572024230268117084),(1700,53331682992153),(1702,1035883995898126361),(1706,139101174472756),(1709,563017030879158301),(1711,4686036006805302992944),(1719,4169450602750603173905),(1720,1612350795918622799),(1725,563003285909987388),(1726,9335178527112722612397),(1729,34156213151733582917926950),(1745,4686022496006420881488),(1753,1603372184301789285),(1754,1477242804882317329),(1755,1603340847884836900),(1756,68725987041367),(1764,9445881505701805949078),(1772,13503584176538181550119),(1775,140204377366732),(1776,210015244755009),(1777,77077323035185856701276317),(1778,130307430326444),(1783,18790686737),(1787,77078171576397250046582941),(1795,138554371571901),(1798,15680241429891399680048),(1799,15906668685),(1801,15033639008),(1814,314468809833471633322033012780),(1824,16040902799),(1828,56631627538470),(1833,1148555360443572417),(1843,138003474841748),(1846,16643702808),(1847,16710811672),(1848,704536),(1850,16711024664),(1856,136905774579814),(1860,5608377720134768689176),(1867,1477236209624916038),(1873,62129319977047),(1874,14093884498193834369086),(1884,10773132750418941878293),(1886,62128916865049),(1890,7305658333200229924999),(1895,11806335077677747380245),(1906,927853683961716870),(1937,14905446628856040898589),(1943,136349105725449),(1944,136349710737540),(1946,136354543165644),(1949,572019280922140680),(1950,828746454008995975),(1956,37783101282035265012547652),(1964,508942496181723153),(1966,1148555360443424943),(1971,153933305774087),(1975,631424986976103888759909777558),(1977,1112516666678870180),(1979,20805115954),(1982,1585329197751697425),(1983,136904499298328),(1985,1441214007528112145),(1997,508967238280945744),(2025,463918595743883272),(2030,1585335795895246877),(2052,9150630022675604185175),(2056,136902083346496),(2059,136354475475031),(2065,1139536614974398628),(2086,1076416942367760454),(2089,193520556679197),(2090,119988322697587809748828164),(2096,9076838533990616522902),(2098,14906410425567597305885),(2099,6490650879657268016648745269075997),(2104,2150098845719558013830939430526982),(2106,1761304),(2108,1035933475935019072),(2109,136354877923415),(2113,277330607474187983474303238160),(2114,5608382212191738847256),(2119,8412152194057900466201),(2120,386283236050378982394293657624),(2121,8356632563192336193373064015323142),(2122,16644841496),(2129,136904230830166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12cc1fd822b00fd 0x306060819480ff 0x355417881a318a5 0x25f206fc003038e) (w 0x137c4bb40e189be 0x25842f980fa81c7 0x3961c586a30caa 0x137c482810901c5)) (q (w 0xf1c05e807e81db 0x3b42b5838d00b2 0x24140e384b301ca 0xc26f80e101c6) (w 0xc0e380d881cb 0x31142408a1c81b3 0xa0c11d831e81db 0x15ec651892300aa))) (q (q (w 0x330466d8f5d0d7e 0x179c349808907ea 0x194c26f81c70966 0x1a8202ac0030ce2) (w 0x3b402a85870986 0x191416790230322 0x1d3c329854d05ee 0x15600184df038e)) (q (w 0x107430982830181 0x1354241804d1a3e 0xc7c2f288e707ea 0x328c209819f1afa) (w 0x248c2a384c7098a 0x1d3c06c8055020e 0x15340e384b30022 0x3944bf86710ca6)))) (q (q (q (w 0x15600184df01c2 0x3dbc110804d0181 0x31fc65184a5063e 0x98c6608cdb086e) (w 0x1afc72084df0022 0x3062a3865307ea 0x248c1118079107d 0x3cc08382eb0b8e)) (q (w 0x121c14180c101aa 0xfd47ae86bf19fe 0xde41bb81830a8e 0x15340e38055066e) (w 0x194c482907501c6 0x137c072897f0ce2 0x248a02ac00301c2 0x1b9405e8089075a))) (q (q (w 0xe3402c80a306be 0x25fc32980550ad6 0x71c07084b301ca 0x37a02ac00309be) (w 0xc9c4bf85f3098a 0xbe44bb849912c2 0x71c6aa84df060e 0x41c49180bf0006)) (q (w 0x1d3c1f3824305f2 0x38402a8d55060e 0x53400184df038e 0x3af44bb405589be) (w 0x137c0a6907500aa 0x2f632a906080ab 0x1b1c4b0838d2011 0xbb422c80aa817f))))) (q (q (q (q (w 0xde45a481110172 0x2ae00181810a42 0x1164491855f0b35 0x14840e3874f08ea) (w 0x318a060c0030302 0xacc08085f1043a 0xcdc0c1862b03e2 0x71c0558be30182)) (q (w 0xe342d783c70146 0x2ae00181810ad6 0x2f8c49180a10331 0x35427e80f31746) (w 0x16bc05181c70156 0x20fc0c0856b071a 0xc4bb838b1eb2 0x218c05f894720f6))) (q (q (w 0x25f402a89370022 0x15400884a28147 0x103401190928157 0x9bc52a8961080a) (w 0x60c44189770a6e 0x29d4361832307d2 0x25fc05589470a42 0x218c490896b0146)) (q (w 0x25f402a89370022 0x19f2011c003120a 0x220c0f08ba320e2 0xe2c0e185ab0776) (w 0x25f4490896b0642 0xa94008886300e6 0xc482802312ee 0x1dbc04d89608147)))) (q (q (q (w 0x60c29b8c5f14aa 0x25fc53a83e9066e 0x14844bb82a50146 0x241401180ab128e) (w 0x4443189210ade 0xc4be8055126e 0x154008897d00c6 0x77402e80d08047)) (q (w 0x26e37a821700c7 0x258c4bc8499080a 0x10c0e38b4d0036 0x15401e800306fa) (w 0x28e011801110ca 0x6c02a827f0079 0x219a051c0a30046 0x139c5318363210a))) (q (q (w 0x6c42d804306fa 0x29b442d40ab8006 0x6c842885a817f 0x139c1b18011007a) (w 0xfd2060c0550046 0x17c428086b71036 0x101424c8d83091a 0x19c40f18861054a)) (q (w 0x219c744864b0d82 0x216c05583630182 0x15401e801b0022 0xc051802309ce) (w 0x266c3dc80828023 0x10144b384d31346 0x20e06b83dd1076 0x1ee438a8c790969)))))) (q (q (q (q (q (w 0x257c24c85550f8a 0x1de35180770106 0x1dc041c08b1289 0x4400d80430b56) (w 0x8c2738055007a 0x3532045c0030146 0x22c046801b1352 0x15401e80110036)) (q (w 0x26a045c02309ce 0xdf4531897b0932 0x10144d481c70086 0x28c008808b0006) (w 0x2360118055007a 0x26a4020c0430081 0x2344a5864b0d82 0xf4051808b09ce))) (q (q (w 0x156001802300aa 0x3524020c0030081 0x24fc4af86c10932 0x22c02a89651d02) (w 0x6c05184e70022 0x42541b140118046 0x15601588628047 0xe52045c0030ead)) (q (w 0x42046c00303a2 0x218c3d68905101e 0xc11880b88137 0xc02a809a8147) (w 0x1641e4858480ab 0x71c008867f071a 0x146c32c409b8006 0x2dcc07b8f5d193e)))) (q (q (q (w 0x3fc36f87010c62 0x5ec06940ab8006 0xaa42f5883f1e62 0xe04508825b04d2) (w 0x25fc24c80ab1106 0x384c167890512ee 0x280c2b883eb05f2 0x4433f81c709d2)) (q (w 0xc01580ff00aa 0x182c1d084e48157 0x327c28d810f1cce 0x3060018b730172) (w 0x126c03882a30041 0x206468f8ec481a3 0x125c08781f90b36 0xea206bc0031b92))) (q (q (w 0x2541fb852b05d2 0x1e7c06b8ddf0a92 0x234798808b024e 0x841dc883f00ba) (w 0x1b6c07f858b01a2 0x284444181730cfe 0xa940088e130932 0xc015890512ee)) (q (w 0x376467286068043 0x1e3c3bb87ed042a 0x15dc28485030f26 0xa941ee807108da) (w 0x105c2de40718932 0x30421985490c12 0x15ac3288071107e 0x220c0b9802112c2))))) (q (q (q (q (w 0x25dc15284991422 0x19fc2b78e130db6 0x24144b580ff0022 0x13a4001897f0056) (w 0x8602a80ab1ce2 0x4c1b28459015d 0x60429d84fd0a46 0x15c00740558006)) (q (w 0x1acc0b780470226 0x4c1b283a1014e 0x60429d84fd0a46 0x19a4593400f8006) (w 0x1aa009c7930e76 0x9f40c984fd0462 0xd6a02bc0030d96 0x1ae18182ff03be))) (q (q (w 0x1fa010c02110c5 0x3cc17a40718e9e 0xc1c042408d82e2 0x26c03883c6810b) (w 0x212038c56b071a 0x66c17d40858006 0x2ae0628054812b 0x2be24c86670285)) (q (w 0x15ac1c6807f078d 0xe9c4418423015e 0x251c4bb80110716 0xdfc0b7407f8006) (w 0x151c0ba8ca30142 0x140e480c91246 0x31e402e80651e5e 0x25fc1ee811d0232)))) (q (q (q (w 0xc010888300fe 0x111421180a4800b 0x1c543e28b010a02 0x1b6c4a3826b000a) (w 0x25dc008867f074a 0x13f403f897f0ca6 0x1c2002c0031106 0xcd2038c003038e)) (q (w 0x2584002850d069e 0x251c4bb801100e2 0x88c1618f76800b 0x3cbc06a82bd05ea) (w 0x1c5408e811900ba 0x220c44c87c50ec2 0x144828307010a 0x444a389770932))) (q (q (w 0x137400181c70042 0x45480b4005926e 0x232038c021000a 0x127467c407f8006) (w 0xd941f6883f1e5e 0x1bbc3228df70b0e 0x4433f815105ee 0x23600184fd12ee)) (q (w 0xcdc166847300a9 0x45b98179011a 0x1c40e388830a46 0x84202883b12fe) (w 0xc4b08977000a 0x29ac163868680ab 0x1c2c314862d095e 0xb2c1ee81191386))))))) (q (q (q (q (q (q (w 0x95a038c34f080a 0xa8455e85d70276 0x2144390873f0376 0x261c4d8807101ba) (w 0x1bd40f48055069e 0x15bc4b0840d080a 0xb2c4bb896b07ba 0xc01080050022)) (q (w 0xaa42f88e0c80ab 0x20fc2558711093a 0x17422c804d023a 0x97c18c81f3044e) (w 0x173422e85ef0e9e 0xe3402c809b078e 0x4433f80550ad6 0xc4bb8021038e))) (q (q (w 0x115c02e844080ab 0xc1c3858783023a 0x1bd40ee81db0006 0x1762658961080a) (w 0x11741218a5d006d 0x16404d83c70632 0x4433f856b071a 0xc0e3830700fe)) (q (w 0x154482897700ba 0xc01081c7000a 0x12243068088800b 0x2a40978415011e) (w 0x5c0a885390942 0x8c429180a30a5e 0x5e001819309fa 0x12640028d490041)))) (q (q (q (w 0x13744a3803792ee 0x4542514055926e 0x182406140598996 0x20fc00a849d1bde) (w 0x25fc328800f16e6 0xe941528321101e 0x25842658073022a 0x38b202ec9771352)) (q (w 0x1d844d182ff0c06 0x2f543c687830baa 0x2f6416183ed12e2 0x27424e82470576) (w 0xf7479d8017107e 0x17ac4bb807312d6 0x148c11881510dde 0x402e8905031a))) (q (q (w 0x19fc01b894709fa 0x26a44b0856b0022 0xc002802100aa 0xa9c0ee83ba802f) (w 0x20fc25383090706 0x1b2c02b8de3050e 0x5c4bf86510a6e 0x44bb805d120a)) (q (w 0x4401b89470a46 0x1544d489610ad6 0x258200bc0050042 0x1402a89a910e6) (w 0x91c01440378042 0xbfc0d780a11c5a 0x1d3c16182cf1246 0xf741fd857d05ee))))) (q (q (q (q (w 0xdc4f78f3b12d6 0x1c2c4d186031356 0x1cc2458267092a 0x306c41f84f5120a) (w 0x1c4439887890fee 0x4475e89470002 0x15400b888312ee 0xde0018021000a)) (q (w 0x7344b682930051 0x2a423f82f7034e 0x99c01b8515002a 0x33e4214848b07fe) (w 0x27bc48289a912c2 0x3af44a3800109ea 0x1c2c4d580171106 0x443fb8c1b107e))) (q (q (w 0x1c44398878912ee 0x1540028073023a 0x186a014c0030042 0x12242f886a9016e) (w 0xf7410b88e107fe 0x1fdc38589d10cce 0xde039811d0e22 0x2a401b841f09a5)) (q (w 0xfb428a8473002a 0x180c60d883f0052 0x268c39887890fee 0x25ac08e870b0e22) (w 0x1cc0008f351e76 0x25dc0088ebd128e 0xa6010800500aa 0x38b42ec83f1112d)))) (q (q (q (w 0x25c44708a81071e 0x180c0398f3b07ba 0x32c123806a806f 0x1e3c024816f0706) (w 0xdc2458495013e 0x20fc05080011e6a 0x1e243fb86031836 0x26ac4d189d10e62)) (q (w 0x1bc4491870b0e22 0xa406a80f3020e 0x3cec75e894713de 0x2414039896b07ba) (w 0x14008897709ea 0x8402a80171106 0x414340298006 0x3f744a386cb0cae))) (q (q (w 0x1cc08e87150f8a 0x13d448289a912c2 0x220c002801112ee 0x25fc0108055002e) (w 0x2aac04a40018052 0x1ee43de89b11346 0x10140af8fdd0f76 0xc365827c800b)) (q (w 0x867378000802f 0x160a014c4df0001 0x10841f583f71c0e 0xde00180110cfe) (w 0x307c50882930449 0xdc27e88750093 0xdf439b89350932 0x4433f81c70086)))))) (q (q (q (q (q (w 0x139c49583a50036 0x15600180290002 0x1cc49a82a51a31 0xa4497805503c6) (w 0x15601080010036 0xd7408f82b10095 0x185c3cf87370097 0x10c1be807f11ee)) (q (w 0xc00081c709be 0x21d44288b9480af 0x1cfc3a082310162 0xa4c14e817f079e) (w 0x21c41a84030812 0x24c424c84650b2a 0xe441c7838300e6 0x199c0f185f30fb6))) (q (q (w 0xb3c075405d8006 0x8c40e6851d008e 0x1b2414684fd17b6 0x3f72035c0030002) (w 0x28d403588750c32 0x139c495805d1276 0x24bc47b8935051a 0x8402a80570052)) (q (w 0xf74000801b0022 0x12442240218006 0x218401b849909fa 0x6c008867f06c6) (w 0xdf40e3873709d6 0x41d284e70086 0x1dcc59440298006 0x46460f8713044a)))) (q (q (q (w 0x19fc01b80d509fa 0xa419b801b0022 0xdf41d281c70e6e 0xa600180010086) (w 0x8427589a910b5 0x12601480010036 0x15601089a90051 0x257c2738ebd127d)) (q (w 0x400d804900aa 0x29b401f40298052 0xff4275884f0016 0x1ee47be40498002) (w 0x10941da850d104e 0xa3403586c9108a 0xfc32584eb109e 0x39d402481e314da))) (q (q (w 0x4010801107fa 0x25ea008c0030052 0x2f4a005c9030016 0x2c24c86f500c6) (w 0xa400d840500ee 0x13f406a80210022 0xdf40218737006e 0x2e0018001038e)) (q (w 0x10400580770459 0xdc27e84c71ee6 0x71c021837d0e6e 0x4401480010036) (w 0x82005c0030042 0x353400580219352 0x400d80110016 0x1e7c02588f88017))))) (q (q (q (q (w 0x1fc39b861709ce 0x40e3804306fa 0xa400580210006 0x400d800b003a) (w 0x2e1298a448003 0x4600184251081 0xbd200ec00305e1 0xc17940218006)) (q (w 0xde001828c8053 0xbe201fc00306d1 0xc27e40418006 0x12e00180f28093) (w 0x6da02ac003020d 0xc17240578006 0x18e00182ce80bb 0x3552035c00305dd))) (q (q (w 0xc1bc40878006 0x23e0018a3a811b 0x47a04ac003021d 0xc0c1409b8006) (w 0x27e00183e6813b 0x20ca050c0030845 0xc22440a38006 0x2a6001846a814b)) (q (w 0x8da057c003211d 0xc29840b78006 0x30e001858c8183 0x90a062c0030b31) (w 0xc74440c98006 0x35e001827081a3 0x169206cc0030b45 0xc2f140df8006)))) (q (q (q (w 0x38e00183e081c3 0x1932072c00304c1 0xc19840ed8006 0x3ce001865e81e3) (w 0x1b7a07ac0030d55 0xc37e40f78006 0x4060018bda81f3 0xb5a081c0030e4d)) (q (w 0xc2d541058006 0x3fe00180fe820f 0x2392084c0030849 0xc118410f8006) (w 0x44e001836c8223 0xd9208bc003057d 0xc1af411b8006 0x10e0018042823f))) (q (q (w 0x280a015c0030055 0xc18341238006 0x39e00180e6824b 0x712023c003008d) (w 0xc0df41278006 0x4b600182d28257 0x24a097c0030569 0xc75c40938006)) (q (w 0x4ce001837e8263 0x24da001c00308cd 0x44401441379352 0x4ee5a6897c8273) (w 0x1d843e08caf0e0d 0x92c4c588251046 0x25ac57483ab1992 0x199c1c58ce10716)))))))) (q (q (q (q (q (q (q (w 0x2940ba830a8283 0x44be84b30a5a 0x325c22a811c8287 0x92c3b0871518e2) (w 0x5161c583ab15d2 0x1d7c55b81310ae9 0x17845ee8c970c4e 0x414c39087e31e46)) (q (w 0x5143e287d5012e 0xe2c1d58ae90496 0x2adc76785508263 0x220c09888230f82) (w 0x5044aa896b0286 0x41c583ab066e 0x25f404681428263 0x1f0412889e08287))) (q (q (w 0x5140a18882828b 0x1dcc4d5870f18e2 0x504098876b0ede 0x2bc1ee896b0716) (w 0x241449b80011ce2 0x1543cf4131928e 0x31c40a2404b8096 0x1dbc3b989ab0e1e)) (q (w 0x1ecc3de41418ed6 0x41941508299012e 0x25e1c5814115d2 0xd3405888bd0e0d) (w 0x2c2c18d8725067a 0x30c4be86670b9e 0x126444680971106 0x25ac4aa838b1ce2)))) (q (q (q (w 0x4c41ee86a30db2 0x25e48289470002 0x2c62aa89ff01b5 0x4440bb80cb079d) (w 0x30e03180890562 0x49415b812b0445 0x4c6093804081b7 0x3d607980f50f3e)) (q (w 0x1563cf80550261 0x152098c0490271 0x1f4c249405581e6 0x49406741398bb6) (w 0x20543e08f7c819f 0x14340848ac7107e 0x25dc36a80cf1106 0x25f433389550d46))) (q (q (w 0x2bc0008125128e 0x25c0158863128e 0x37c02840cf8002 0x14625984c50472) (w 0x15d42fd85f90015 0x1a7c1f785cd1f36 0x1994313866d1092 0x1efc3fb87bb0f9a)) (q (w 0x2c409a84990aaa 0x12644aa896b1242 0x21c000805500a2 0x25dc0158863024a) (w 0x25c0678937128e 0xac4a38863015e 0x137c005c001012e 0xb0c66b870680a3))))) (q (q (q (q (w 0xd343b087c10052 0x20944118337067a 0x242c0218de119de 0x1e5c01e86671262) (w 0x23dc00580490716 0x1434525409780a2 0x23dc01e8875110a 0x428c005809700a2)) (q (w 0x14449a40978016 0x1f346d98100819f 0x186c28687f310ea 0x17cc2e784990922) (w 0x1e5c496892b019e 0x2c04b8051007a 0x2bc42a400b8002 0x144495800b0f4a))) (q (q (w 0x44aa400b8002 0x25e091886280a3 0x240a067ce7512ed 0x6c005895f0d8e) (w 0xac431413592ee 0xc941ab84388283 0x26e46368d450cf6 0x199c286815f1af6)) (q (w 0x2c01590168287 0x4ac0204145826a 0x25e40728076828f 0x20e203bce750036) (w 0x26a437086cf006a 0xdc00d807704fe 0x4d40a2800b1cea 0x176c67e8adc806b)))) (q (q (q (w 0xb0c3e687890c66 0x7ac09887a30f4e 0x392444084d30bfa 0x257c0a18c050ace) (w 0xf74265896712a6 0xdc00d80010cce 0x4d40a280351cea 0xfbc14440358016)) (q (w 0x189c21f86250ae6 0x27443fb8a2114de 0x1eec3dc87bf0f9a 0x22342aa80b10bf6) (w 0x1444b5849901f6 0xe2c1ee80350d46 0x81c5e54077920a 0xe2c01a800b1a7e))) (q (q (w 0x1dc00d800b20f2 0x6c536894c80ef 0x13ac05f40fb8002 0xfcc50540bf8036) (w 0x2aac69884cf004a 0x1ee43de87cd1346 0x25ac24c85550f76 0xd4005886300a2)) (q (w 0x26209ac0770056 0x34c42678391004a 0x1f344d18a831556 0x2c43dd87b90f7a) (w 0x57c24c865b0aaa 0x25344ad80e510f6 0x6c1ee8a6d12c6 0x2c09a8001017e)))))) (q (q (q (q (q (w 0x92c3a44025806a 0x357c405849f0bba 0x19c187813f1b46 0xf74333887d10f6) (w 0x4ac06140998b9e 0x356c04c81010262 0x6c33380fb0b9e 0x91204cc3a5006e)) (q (w 0x21ec088813100c6 0x20bc0a183831072 0x23bc4a6895b0b92 0x2fc00d83dd0132) (w 0x9409a8001006e 0x9603b80350016 0x1c2c0f490710231 0x333437a83cd081a))) (q (q (w 0x6c0414035880a 0x2e012800b128e 0x39c49b402589ba 0x2c0128b8c806f) (w 0x1de00081d8804b 0x2c2a681d90275 0x9440780010996 0x26632380a48107)) (q (w 0x296422802b10e1 0x404a8099016d 0x2de0a089048163 0x44429180990261) (w 0xf0c00540998002 0x30e7b38604817f 0x3ee373871d00ad 0x3ea09ac87f017d)))) (q (q (q (w 0x63404c40fb804e 0x25e02180968133 0x4fe00584e70061 0x17cc20780fb17c9) (w 0xbf408b4141817e 0x3a940c5881d10d2 0x50414983cf0706 0xcdc1a1835713de)) (q (w 0x25ac1ee800b0a9a 0x1f42e78905024a 0x25541878567004a 0x20c09f8667017e) (w 0x255405f80670002 0x19e0008083027e 0x127403685f10659 0x5b406a85a9107e))) (q (q (w 0x10404f80c9009a 0x49405f812b01b6 0xffc21d404d83e6 0x20fc0f980bf0956) (w 0x1f42f88b1080fb 0xa400e80d50432 0xa4c15e805f00c6 0x199c02680cb079e)) (q (w 0x2fc4aa85cf024a 0x15407989ef0002 0x2dc09f854d066e 0x264441806712c2) (w 0x2c0418905024a 0xf3c02680ca80fb 0x136092805501e6 0x34c405380dd00d9))))) (q (q (q (q (w 0x25ac05f85f10522 0x1a9c000802512aa 0x13404d81f10732 0x2fc4aa85cf0cce) (w 0x2c09280991106 0x86c312404d8002 0x173c0268293057a 0x27bc00080bf12aa)) (q (w 0x268c4e887cf0fee 0x202c40888130e2a 0x258403e86e3102e 0x153404c888300ce) (w 0x255409f80bf0016 0x20c4828125016e 0x13600584e70002 0x21ca033c083027d))) (q (q (w 0x9409a8961073e 0x2dc0338955009a 0x2c27380010106 0x7bc7ae84188017) (w 0x18c0958089015a 0x37c020810b0072 0x96091805501da 0x31c08680331e61)) (q (w 0x20fc0bd80fd01a6 0x41c27482930552 0x1322019c0010246 0x155c1f68501099a) (w 0x268c55587c111ba 0x12643b5876f0ee6 0x27401983b1080a 0x25dc2d98025066e)))) (q (q (q (w 0x25fc08380a3128e 0x218c091808f09d2 0x162c1d28e6d0996 0xce005800118de) (w 0xbc11a825f03f5 0x1746338de5000e 0x408380f90176 0x164469386048073)) (q (w 0x335c061404d8932 0x1343f087610e2a 0x284c4ba906510a2 0xb0c24c80391106) (w 0x19244bb85b3128e 0x162c2b684b309ba 0xcc028856707ba 0x194c4be867112d6))) (q (q (w 0x4005897f126e 0x251c75189768067 0x25f401984cb03b2 0xe141d540338002) (w 0x14041854039867a 0x35a026c0b509a2 0x1e7c0ce803b0c1e 0x5d40998c7b0d76)) (q (w 0x2842a3804908b2 0xec026883e8077 0xcc33f83a50db6 0x39c42a6897f126e) (w 0x2a3465a405d8016 0x1341c49083049e 0x159c1d58b7b0072 0xd3c022893712d6))))))) (q (q (q (q (q (q (w 0x220c2868e7100a2 0x220c1d1803300ba 0x24dc0a6803300ba 0x3cc40938166808b) (w 0x13643180970216 0x92027c40b009d 0x22c0744025808e 0x13202ec173021e)) (q (w 0x218c02e81210b66 0x1a22026c001012e 0x1f7c4d887a90336 0xb4409c82790fb2) (w 0xcdc286804f0dfe 0xf7402680251106 0x162c26580330ace 0x1014028809712fe))) (q (q (w 0x2c43180ff008a 0x2aea012c86303da 0x164012404d80de 0x2ac4a3404f808a) (w 0x20fc4bf8b73009e 0x2c0228025009a 0x1c40139054809f 0x2b8c26b85db0026)) (q (w 0x261c03d87cd1362 0x220c1a789770b9e 0x25ac2b382cb009e 0x101437a81e9081a) (w 0x1440198045004a 0x302c1e5401387ba 0x1741d0860b03e2 0x46a012c6db025e)))) (q (q (q (w 0x3ec26b40278782 0xd3c448829915c6 0x1f345bd80390b9e 0x148c01340339362) (w 0x54c05e8ee4804f 0x319c22e814f000e 0x3e405d808d1c1e 0x258433880e10a5a)) (q (w 0x24dc02484b30026 0x1e005800112fe 0x35bc64683ed01e1 0xcac01d883f1e5e) (w 0x25f436d85cf0a8e 0x12cc26e8947000e 0x25844bf8955074a 0x25dc73689370026))) (q (q (w 0x3e0a003c00b0002 0x15e441f80570352 0x12943e68a7102aa 0x97c00c802f002a) (w 0x11742348427048e 0x383c1f68de518ce 0x1a7c26490670b9a 0x2554280850b0a0a)) (q (w 0xe94132809d0ce2 0x151c259832b0096 0x220c4be84dd128e 0xf744b58977000e) (w 0x24dc009896112fe 0x214200ac00b0002 0x1c54478811d00ca 0x419400a8b010f8a))))) (q (q (q (q (w 0x1c441896b07ba 0x13744a384991cda 0x12645098977126e 0x24dc4bb84dd128e) (w 0xd3c48c8954802b 0x540a680011106 0x1e49b8977000e 0x25fc1d281070049)) (q (w 0x218c04b801312c2 0x419a00ac00b0a9a 0x3cf407a40199426 0x35bc359883f013a) (w 0x111c28585d11bbe 0x4c4b0897f12aa 0x2c43180ff012e 0x57c00c40258002))) (q (q (w 0x25ac01284990cb6 0x255437f897d07ba 0x218c07f83a50146 0x54441809712fe) (w 0x2c0008977000e 0x2da414c8d14802b 0x12642e78cb9113a 0x1a00ccb010f7a)) (q (w 0x5408a854d202e 0x37ba011c023002b 0x9a012c85315ca 0x4c4b0897f0092) (w 0x7644be8025107e 0x25dc00a89470996 0x44aa8023000e 0x17c404040278016)))) (q (q (q (w 0x141c33287f70d7e 0x1a34406877107de 0x26c401984d70a76 0x33141c18389130e) (w 0xb2c0138883069e 0x2584328896b07ba 0x173c011897f0026 0x1c26581d912fa)) (q (w 0x25544bb8015128e 0x13ac003c00b0002 0x5600588670027 0x402181470bd9) (w 0xe847ae823c8047 0x9e36086710c96 0x27407184c50045 0x215c24c8023804e))) (q (q (w 0x218427386710d82 0x3d7428d4027800e 0x18c04484c9005f 0x104014812b0c8e) (w 0xce3258043008e 0xbe07b802f0125 0x1f643f9885300e9 0x69c57187850f46)) (q (w 0xcc19b8095005e 0x1bfc7a4884507da 0x216c2b38e6f080a 0x9c63788590036) (w 0x218432588570932 0x1c02180150026 0x124848402f8002 0x9c6378857005e)))))) (q (q (q (q (q (w 0x4c42c801510c2 0x4e00384e70002 0x2dfa00ac4df000d 0x8400e80d5066e) (w 0xacc15c808900c6 0x77422c82230526 0x101402686f51086 0xb403f80151276)) (q (w 0x1c021801b12ca 0x3442013c00b0026 0x1e0c08c811d1d2e 0x265c32d815f0e16) (w 0x251444080e7180a 0x2db4273810709be 0x254c4af896712f2 0xbe00083dd0036))) (q (q (w 0x18c12d82b30111 0x10c01080410446 0x6c75189628043 0x10c01784df007a) (w 0x8a01cc013000e 0x126401c86710d82 0x10c0098027005e 0xe248494023800e)) (q (w 0x10142068035132e 0x24ac49f894110ee 0x2d3426f84e701ca 0xf7400d802f0046) (w 0x1c02180270026 0x20645c080328047 0x5d4024804300aa 0x281c10f402f8002)))) (q (q (q (w 0x196c55d879304f2 0x137c49a8c050df6 0x257c4b385670272 0x2c1ee801b12a6) (w 0xfb43d840358002 0x24bc4968033005e 0x402480070036 0xa240308d708067)) (q (w 0x32e402985030596 0x159c09c8033066e 0x24c4497820f0b9e 0x19fc1ee83a5125a) (w 0x8c01a84990036 0x540038013004e 0x3a8c4a640158002 0x14a019c0010036))) (q (q (w 0xbc28483370512 0x3a8c4ad88390032 0x6c01985cf004a 0x1c01380350932) (w 0xb2c6dc865b07ba 0x660098023002a 0xce4a6800510f1 0x16a01cc001129e)) (q (w 0x1c00d80390dfe 0x64009802307ba 0x1c0098035002a 0xacc00f40158046) (w 0xbc04a83a1014e 0x139c49e801b127e 0x35401040198002 0x2b8c0388459034e))))) (q (q (q (q (w 0xd3c4c389b10006 0x7740f4801910ee 0x101401286f5106e 0x24f44a084df1256) (w 0x542738945127e 0x10c01380130036 0xe0008023000e 0x4b4003c00b12fd)) (q (w 0x3aa009c003120a 0x21432080158256 0x6609281310222 0x7e08284c50151) (w 0x86000890512fa 0x33ec3fb88a3022d 0x14345b487bb0f7e 0x842e780239fba))) (q (q (w 0x126400380131106 0x2414092895512d6 0x4e4bb80010006 0x864d88abd022d) (w 0x9e19b81a70081 0x394c1eb841103a5 0xbe29d839d00d2 0xd6037849d1fa5)) (q (w 0x7940494039907e 0xee06a8501027a 0xec49480270d19 0x9e06a89b10b9e) (w 0x1b2c09289ef005d 0x1c0018905128e 0x24dc01c89610ca2 0x251c092801705ce)))) (q (q (q (w 0x4c4bb80b7120a 0xda009c0070006 0x27dc48384df1d46 0x4c481801b11fa) (w 0x4a00bc00b0006 0x13ac009402f89be 0x260c1428db6806f 0x132404984ad034e)) (q (w 0x10c00d88fd11f6 0xe600080030026 0xaba01dc06f16d5 0x1f2c3f88db704a6) (w 0xe4280803b132e 0x1cf43a38037109e 0x79c7a483ed07de 0xbc47b840500f6))) (q (q (w 0x159c47f88f30092 0x173c24c801b11fa 0x240c47c801711f6 0xe600080030026) (w 0x23dc01b8005109d 0x5c01c8871005e 0x6c47e88ff11e6 0xc47c80131206)) (q (w 0x302002c01309ce 0x10400e84c50c82 0xc4fb8981010e 0xb400280130086) (w 0x29ac2c840178016 0x3f743dd87b90042 0x25ec00b80218a1a 0x25944ac856712e6))))))))) (q (q (q (q (q (q (w 0xb408088870036 0x40058013000a 0x7a00bc00b1296 0x400280130086) (w 0x4c40318018803f 0x14364864b0086 0x18c00a40198026 0x10c0148041008e)) (q (w 0x4c00286c90c96 0x4c8268a78802b 0x80c62d4029800a 0x137c6028109107a) (w 0x6c430895f128a 0x5c36480430056 0x24b2016c0050026 0x3dfc4ab893d0066))) (q (q (w 0x137c1ee801b129e 0x5c00c801f0026 0x17c554402f8002 0x15b400a84c1023e) (w 0x10c364864b0036 0xce00080050026 0x143401983371971 0xac00180d1014a)) (q (w 0xe0058019000a 0x44202849918b5 0x1b2400d893912c6 0x4c021800509be) (w 0x5c0178003003e 0x24c401088748007 0x4c26f8ea30ace 0x8c43d40118032)))) (q (q (q (w 0xc2e7801107b2 0x64009801b0932 0x1e12001c02f002e 0x1bc6da8bd3004e) (w 0x399c1db80288023 0x20da010c005002a 0x16ec1f680110212 0x215c00c88770d92)) (q (w 0x24ac20285670056 0x24fc021800509be 0x4c09d85cf0036 0x87a008c017003e) (w 0xfb426b8bd70f46 0x159c00a8021066e 0x344c6164021880a 0x36c00e81dd0586))) (q (q (w 0xf441c1800d0256 0x4c00286c90086 0x26c0358128801b 0x360258079001a) (w 0x20dc15e81130042 0x1ec3c98011093a 0x6c49f89410d92 0x215c02184df1256)) (q (w 0x14042e780050056 0x6443b850f0a0e 0x5c00f80130276 0x3dc104868a8023) (w 0xcdc1db80290cca 0x4c0028043002a 0xaf4089800d0ace 0x173c0088035106e))))) (q (q (q (q (w 0x215c495813b080a 0x7c0178003127e 0xac021801b09be 0x4c00280170d92) (w 0x4c273802d07ba 0xc00080ae8007 0x3614a8002800b 0x219a008c0950171)) (q (w 0x25fa009c00b14f6 0x4c05787690036 0x4001800b1296 0x25440068a448027) (w 0x1e243b987c51286 0x1c4438987150e62 0xb2c6dc83d9129a 0x1cc4d48b350f36))) (q (q (w 0x360008003015e 0x5649f89a92145 0x2ba00bc0910005 0x6600080031352) (w 0x46304860b0021 0x644af801b12ed 0x3ba00cc945019e 0x145a00ec00309ce)) (q (w 0xf0c00c401f8742 0x8621f80cc8033 0x8e000852d01b1 0xc32013c9a90005) (w 0xa945288a2703be 0x82014c00b0006 0x196c0af80290712 0x1264152833b0696)))) (q (q (q (w 0x3144010c003004e 0xa6441800312d6 0x39b443180510046 0xf7400c8947000e) (w 0x9c42d402398de 0x6c26f84eb0f92 0x41c01440238046 0x251c4aa897d015e)) (q (w 0x4541ee83a50642 0x428a013c0010006 0xa60018001015e 0x2534379802110f5) (w 0xa942ac89a9127e 0x9fc07280010006 0x8c013801b0052 0x86001801907ba))) (q (q (w 0xc00080af128d 0x25546428d1a8047 0x251c24c8021054a 0x9e00080030032) (w 0x17d42fb87650165 0x27c45ef81ab1362 0x159c0f189930fe6 0x217442d85cf1a36)) (q (w 0x126434082a510b2 0x13ac42b80010006 0x6401080270036 0x541ee800c8053) (w 0xa401380030036 0x7c058400d8042 0x14ec0c08523001e 0x5684a800c801f)))))) (q (q (q (w 0x4ea007c011001d 0x15345d784cb00ee 0x1240bc800e8023 0x13d40128883107e) (w 0x1c4aa813712c2 0xc840088baf0996 0xe9400c8015022a 0x1e0008003001a)) (q (w 0x1e00384e70019 0x405c011400d816e 0x37ba007c00d022a 0x20fc149849d1922) (w 0x17c401f810307aa 0x14ec034839d0012 0x153400e865113de 0xc44aa85cf0d96))) (q (q (w 0x1c482897f09ba 0x2c0068019001e 0x1480840098002 0x167388009000e) (w 0x24ec006c3bf0189 0x14004801b09be 0x1600580030002 0x24003801b002d)) (q (w 0x139c0044005800a 0x1400d800c800f 0x600180010012 0x80070025) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h11 h16 h27 h28 h36 h44 h47 h52 h58 h59 h64 h79 h91 h106 h108 h120 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,Z992,(R u36 Z1770 36),Z2826⟩,⟨⟨Z181,(R Z3957 u120 120),Z181,Z181⟩,(R u85 Z1158 85),(R u101 Z1996 101),Z3167⟩,⟨⟨Z502,Z4074,Z502,Z502⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2329,Z3395⟩,⟨⟨(R u79 Z812 79),Z4167,(R u79 Z812 79),(R u79 Z812 79)⟩,Z1550,(R Z2588 u122 122),Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1035,(R u36 Z1822 36),(R Z2883 u64 64)⟩,⟨⟨(R u79 Z331 79),Z4001,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1197,Z2046,(R Z3210 u122 122)⟩,⟨⟨(R u108 Z600 108),(R Z4097 u60 60),(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z1445 u91 91),(R u106 Z2367 106),Z3495⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1599 79),Z2642,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3916,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1069 85),(R u101 Z1898 101),(R u121 Z2941 121)⟩,⟨⟨Z402,Z4019,Z402,Z402⟩,(R Z1231 u120 120),(R u108 (R u106 Z2147 106) 108),Z3291⟩,⟨⟨(R Z697 u16 16),Z4135,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1507,(R u79 Z2424 79),Z3525⟩,⟨Z921,Z1643,(R u37 (R u21 Z2719 21) 37),Z3762⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z3936 u120 120),(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1107 85),(R u101 Z1939 101),(R u108 Z3098 108)⟩,⟨⟨Z473,Z4041,Z473,Z473⟩,(R (R Z1312 u28 28) u58 58),(R u108 (R u106 Z2253 106) 108),Z3319⟩,⟨⟨(R u79 Z764 79),(R Z4151 u60 60),(R u79 Z764 79),(R u79 Z764 79)⟩,Z1530,(R u108 Z2480 108),Z3579⟩,⟨(R u27 Z944 27),(R u37 (R u1 Z1677 1) 37),Z2777,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1013 u28 28) u52 52),(R u36 Z1775 36),Z2849⟩,⟨⟨Z284,Z3981,Z284,Z284⟩,(R u85 Z1168 85),Z2009,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z539 79),Z4078,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1432,Z2343,Z3417⟩,⟨Z817,(R u27 Z1558 27),(R Z2593 u122 122),Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3896,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1039,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z335 79),Z4006,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1202,(R (R Z2062 u100 100) u120 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z625,Z4102,Z625,Z625⟩,(R u85 Z1475 85),(R u106 Z2372 106),Z3505⟩,⟨Z894,(R (R Z1628 u28 28) u64 64),Z2646,Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3921,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z406,Z4026,Z406,Z406⟩,(R u57 Z1245 57),(R (R u106 Z2168 106) u122 122),Z3297⟩,⟨⟨Z719,Z4139,Z719,Z719⟩,Z1513,(R u79 Z2428 79),Z3551⟩,⟨Z925,Z1648,(R u101 (R u85 Z2745 85) 101),Z3773⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3941,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1111 85),Z1958,(R u57 Z3111 57)⟩,⟨⟨Z486,Z4045,Z486,Z486⟩,Z1325,(R u108 (R u106 Z2262 106) 108),Z3325⟩,⟨⟨(R u79 Z772 79),(R Z4155 u120 120),(R u79 Z772 79),(R u79 Z772 79)⟩,Z1537,Z2511,Z3613⟩,⟨(R u27 Z954 27),(R u101 (R u65 Z1703 65) 101),Z2798,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1017,Z1808,(R Z2853 u120 120)⟩,⟨⟨Z288,Z3987,Z288,Z288⟩,Z1180,Z2019,Z3193⟩,⟨⟨(R u79 Z556 79),Z4086,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1436,(R Z2351 u42 42),Z3436⟩,⟨Z822,(R u27 Z1571 27),(R (R Z2616 u52 52) u59 59),Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3903,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1052 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z346 79),(R Z4010 u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1213,(R u57 Z2080 57),Z3240⟩,⟨⟨(R u79 Z648 79),Z4127,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u85 Z1487 85),Z2379,Z3512⟩,⟨Z899,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2688,Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3926,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z450 65),(R Z4030 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3306⟩,⟨⟨Z723,Z4143,Z723,Z723⟩,Z1517,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3568⟩,⟨Z929,Z1654,Z2765,Z3780⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3946,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1130 21),(R u37 Z1971 37),(R u121 Z3132 121)⟩,⟨⟨(R u106 Z492 106),Z4049,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1336 u122 122),(R u37 Z2281 37),Z3331⟩,⟨⟨(R u79 Z776 79),Z4159,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1541,Z2560,Z3617⟩,⟨Z969,(R u36 Z1725 36),Z2806,Z3826⟩⟩⟩,⟨⟨⟨⟨Z35,Z3880,Z35,Z35⟩,Z1028,(R Z1812 u100 100),Z2869⟩,⟨⟨Z293,Z3997,Z293,Z293⟩,Z1191,(R u36 Z2028 36),(R Z3205 u122 122)⟩,⟨⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),Z4092,(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44)⟩,Z1440,(R u106 Z2361 106),Z3452⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1587 79),Z2630,Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3911,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),(R u101 Z1892 101),(R u121 Z2937 121)⟩,⟨⟨(R Z379 u16 16),Z4014,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1220,(R u121 Z2102 121),Z3260⟩,⟨⟨Z688,Z4131,Z688,Z688⟩,Z1501,(R u79 Z2417 79),Z3519⟩,⟨Z906,Z1636,(R (R Z2699 u100 100) u120 120),Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3932,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),(R u101 Z1934 101),(R u108 Z3086 108)⟩,⟨⟨Z462,Z4035,Z462,Z462⟩,Z1293,Z2214,(R Z3315 u120 120)⟩,⟨⟨(R u79 Z754 79),Z4147,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1521,(R u108 Z2462 108),Z3574⟩,⟨Z933,Z1658,Z2769,Z3786⟩⟩,⟨⟨⟨Z173,Z3953,Z173,Z173⟩,(R u21 Z1142 21),(R u101 Z1986 101),(R u121 Z3144 121)⟩,⟨⟨(R u106 Z498 106),Z4070,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1340 u122 122),(R u101 Z2307 101),Z3339⟩,⟨⟨(R u79 Z807 79),(R Z4163 u120 120),(R u79 Z807 79),(R u79 Z807 79)⟩,Z1545,(R (R Z2567 u52 52) u58 58),Z3632⟩,⟨(R Z984 u91 91),(R u106 Z1756 106),Z2814,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,Z995,(R u36 Z1771 36),Z2829⟩,⟨⟨Z184,(R Z3958 u60 60),Z184,Z184⟩,(R u85 Z1159 85),(R u101 Z1997 101),Z3178⟩,⟨⟨(R u106 Z503 106),(R Z4075 u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2332,Z3397⟩,⟨(R u79 Z813 79),Z1553,(R Z2589 u122 122),Z3652⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1036,(R u36 Z1825 36),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z332,Z4002,Z332,Z332⟩,Z1199,Z2052,Z3211⟩,⟨⟨(R u108 Z601 108),(R Z4098 u60 60),(R u108 Z601 108),(R u108 Z601 108)⟩,Z1447,(R u106 Z2368 106),Z3496⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1601 u91 91),Z2643,Z3718⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3917,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1073 85),(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨⟨Z403,Z4021,Z403,Z403⟩,Z1235,(R u108 (R u106 Z2154 106) 108),Z3293⟩,⟨⟨Z698,Z4136,Z698,Z698⟩,Z1510,Z2425,Z3528⟩,⟨Z922,Z1644,(R u37 (R u21 Z2720 21) 37),Z3763⟩⟩,⟨⟨⟨Z149,(R Z3937 u60 60),Z149,Z149⟩,(R u85 Z1108 85),(R u101 Z1940 101),(R Z3100 u122 122)⟩,⟨⟨Z476,Z4042,Z476,Z476⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2255 108),Z3321⟩,⟨⟨(R u79 Z766 79),Z4152,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1532,Z2485,Z3598⟩,⟨(R u27 Z945 27),(R u37 (R u1 Z1678 1) 37),Z2778,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1014 u28 28) u52 52),Z1782,Z2850⟩,⟨⟨Z285,Z3982,Z285,Z285⟩,(R u85 Z1169 85),Z2011,(R Z3183 u58 58)⟩,⟨⟨(R u79 Z543 79),Z4083,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1433,Z2344,Z3432⟩,⟨Z818,(R u27 Z1560 27),Z2594,Z3658⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3899,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1040,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2925 57)⟩,⟨⟨Z336,Z4007,Z336,Z336⟩,Z1203,(R (R Z2063 u100 100) u120 120),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4124,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u85 Z1478 85),(R u106 Z2373 106),Z3508⟩,⟨Z896,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2675,Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3922,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R u121 Z3026 121)⟩,⟨⟨(R u65 Z440 65),Z4027,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2170,Z3300⟩,⟨⟨Z720,Z4140,Z720,Z720⟩,Z1514,Z2429,Z3563⟩,⟨Z926,Z1650,(R u101 (R u85 Z2746 85) 101),Z3775⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3942,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1112 85),(R u37 Z1959 37),(R u57 Z3112 57)⟩,⟨⟨Z488,(R Z4046 u120 120),Z488,Z488⟩,Z1326,(R u108 (R u106 Z2265 106) 108),Z3326⟩,⟨⟨(R u79 Z773 79),(R Z4156 u60 60),(R u79 Z773 79),(R u79 Z773 79)⟩,Z1538,(R u121 Z2516 121),Z3614⟩,⟨(R u27 Z956 27),(R u101 (R u65 Z1704 65) 101),Z2799,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1018,Z1809,(R Z2855 u120 120)⟩,⟨⟨Z289,Z3988,Z289,Z289⟩,Z1182,(R u36 Z2022 36),Z3198⟩,⟨⟨(R Z562 u91 91),Z4088,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1437,(R Z2354 u42 42),Z3437⟩,⟨Z823,(R Z1577 u15 15),(R (R Z2618 u52 52) u59 59),Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3905,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z349 u69 69),(R Z4011 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1214,(R u121 (R u106 Z2093 106) 121),Z3242⟩,⟨⟨(R u79 Z656 79),Z4128,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u85 Z1490 85),Z2411,Z3514⟩,⟨Z901,Z1633,(R (R Z2694 u100 100) u120 120),Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3927,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),Z1931,(R u121 Z3037 121)⟩,⟨⟨Z455,(R Z4031 u60 60),Z455,Z455⟩,(R u121 Z1280 121),(R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59),Z3309⟩,⟨⟨(R u79 Z751 79),(R Z4144 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1518,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3569⟩,⟨Z930,Z1655,Z2766,Z3782⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3948,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1131 21),(R u37 Z1974 37),(R u121 Z3137 121)⟩,⟨⟨(R u106 Z495 106),Z4065,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1337 u122 122),(R u37 Z2284 37),Z3333⟩,⟨⟨(R u79 Z804 79),Z4160,(R u79 Z804 79),(R u79 Z804 79)⟩,Z1542,(R (R Z2562 u52 52) u58 58),Z3618⟩,⟨Z972,(R u36 Z1728 36),Z2811,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1030,(R Z1813 u100 100),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z294 u69 69),Z3998,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1193,(R u36 Z2029 36),(R Z3206 u122 122)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4093,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R Z1441 u91 91),(R u106 Z2362 106),Z3458⟩,⟨(R u21 (R u1 Z847 1) 21),Z1588,Z2636,Z3675⟩⟩,⟨⟨⟨Z87,Z3913,Z87,Z87⟩,(R u85 Z1065 85),(R u101 Z1894 101),(R u121 Z2938 121)⟩,⟨⟨Z382,Z4015,Z382,Z382⟩,Z1222,(R u121 Z2106 121),Z3261⟩,⟨⟨Z689,Z4132,Z689,Z689⟩,Z1503,(R u79 Z2418 79),Z3521⟩,⟨Z907,Z1637,Z2700,Z3759⟩⟩,⟨⟨⟨Z139,Z3933,Z139,Z139⟩,(R u85 Z1104 85),(R u101 Z1935 101),(R u108 Z3088 108)⟩,⟨⟨Z465,Z4036,Z465,Z465⟩,Z1305,Z2222,(R Z3316 u120 120)⟩,⟨⟨(R u79 Z757 79),Z4148,(R u79 Z757 79),(R u79 Z757 79)⟩,Z1524,(R u108 Z2466 108),Z3575⟩,⟨Z934,Z1659,Z2770,Z3787⟩⟩,⟨⟨⟨Z175,Z3954,Z175,Z175⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R u121 Z3150 121)⟩,⟨⟨Z499,Z4071,Z499,Z499⟩,(R u27 Z1352 27),(R u101 Z2311 101),Z3341⟩,⟨⟨(R u79 Z808 79),(R Z4164 u120 120),(R u79 Z808 79),(R u79 Z808 79)⟩,Z1546,Z2579,Z3635⟩,⟨(R Z988 u91 91),(R u106 Z1758 106),Z2815,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3861,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,(R u36 Z1773 36),Z2830⟩,⟨⟨(R Z191 u100 100),Z3959,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1166 85),(R u101 Z1998 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u106 Z504 106),(R Z4076 u60 60),(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2333,Z3412⟩,⟨Z814,(R u27 Z1554 27),(R Z2591 u122 122),Z3653⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1037,(R u36 Z1831 36),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z333,Z4003,Z333,Z333⟩,Z1200,(R (R Z2058 u100 100) u120 120),Z3226⟩,⟨⟨(R u108 Z611 108),Z4100,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u21 Z1449 21),Z2369,Z3500⟩,⟨(R u85 (R u65 Z875 65) 85),Z1606,Z2644,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3918,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨Z404,Z4024,Z404,Z404⟩,(R u57 (R u27 Z1239 27) 57),(R u108 (R u106 Z2156 106) 108),Z3294⟩,⟨⟨Z705,(R Z4137 u120 120),Z705,Z705⟩,Z1511,(R u79 Z2426 79),Z3545⟩,⟨Z923,Z1645,(R u101 (R u85 Z2736 85) 101),Z3764⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3938,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1109 85),(R u101 Z1941 101),Z3105⟩,⟨⟨(R Z481 u42 42),Z4043,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1316,(R u108 Z2259 108),Z3322⟩,⟨⟨(R u79 Z768 79),Z4153,(R u79 Z768 79),(R u79 Z768 79)⟩,Z1533,Z2488,Z3602⟩,⟨Z946,(R u101 (R u65 Z1692 65) 101),Z2796,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1015 u28 28) u52 52),Z1785,Z2851⟩,⟨⟨Z286,Z3983,Z286,Z286⟩,(R u85 Z1170 85),(R u36 Z2016 36),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z545 79),Z4084,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1434,Z2345,Z3433⟩,⟨Z819,Z1562,Z2613,Z3660⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3900,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1041,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z343 79),Z4008,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1205,Z2064,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u79 Z645 79),Z4125,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u85 Z1481 85),(R u106 Z2374 106),Z3509⟩,⟨Z897,(R (R Z1630 u16 16) u64 64),Z2677,Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3923,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1079 21),(R u37 Z1910 37),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z443 65),Z4028,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 (R u27 Z1251 27) 57),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3302⟩,⟨⟨Z721,Z4141,Z721,Z721⟩,Z1515,Z2435,Z3564⟩,⟨Z927,Z1651,Z2753,Z3776⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,Z1128,(R u37 Z1961 37),(R u57 Z3117 57)⟩,⟨⟨(R u106 Z489 106),(R Z4047 u60 60),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1328,(R u108 (R Z2274 u100 100) 108),Z3327⟩,⟨⟨(R u79 Z774 79),(R Z4157 u60 60),(R u79 Z774 79),(R u79 Z774 79)⟩,Z1539,Z2537,Z3615⟩,⟨Z959,Z1712,(R Z2802 u120 120),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1020,Z1810,(R Z2856 u120 120)⟩,⟨⟨Z290,Z3991,Z290,Z290⟩,Z1187,(R u36 Z2023 36),Z3199⟩,⟨⟨Z565,Z4089,Z565,Z565⟩,Z1438,(R u106 Z2356 106),Z3439⟩,⟨Z829,(R u79 Z1582 79),(R (R Z2619 u52 52) u59 59),Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u101 Z1890 101),(R u121 Z2935 121)⟩,⟨⟨Z353,(R Z4012 u60 60),Z353,Z353⟩,Z1216,(R u121 (R u106 Z2096 106) 121),Z3258⟩,⟨⟨(R Z669 u69 69),(R Z4129 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1496,(R u79 Z2412 79),Z3515⟩,⟨Z903,Z1634,(R (R Z2696 u100 100) u120 120),Z3749⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3930,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u101 Z1932 101),(R u121 Z3039 121)⟩,⟨⟨Z459,Z4032,Z459,Z459⟩,(R Z1282 u91 91),(R u108 Z2201 108),(R Z3311 u120 120)⟩,⟨⟨(R u79 Z752 79),(R Z4145 u60 60),(R u79 Z752 79),(R u79 Z752 79)⟩,Z1519,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3570⟩,⟨Z931,Z1656,Z2767,Z3783⟩⟩,⟨⟨⟨Z162,Z3951,Z162,Z162⟩,(R u21 Z1133 21),(R Z1983 u47 47),(R u121 Z3138 121)⟩,⟨⟨Z496,Z4066,Z496,Z496⟩,(R Z1338 u122 122),(R Z2299 u47 47),Z3335⟩,⟨⟨(R u79 Z805 79),Z4161,(R u79 Z805 79),(R u79 Z805 79)⟩,Z1543,(R (R Z2563 u52 52) u58 58),Z3619⟩,⟨Z981,(R Z1737 u42 42),Z2812,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1031,(R Z1814 u100 100),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z296 u69 69),Z3999,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1195,(R u36 Z2030 36),(R Z3207 u122 122)⟩,⟨⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R Z4095 u120 120),(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44)⟩,(R Z1443 u91 91),Z2365,Z3488⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1589 79),Z2639,Z3677⟩⟩,⟨⟨⟨Z88,(R Z3914 u120 120),Z88,Z88⟩,(R u85 Z1066 85),(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨Z400,Z4016,Z400,Z400⟩,Z1225,(R u108 (R u106 Z2144 106) 108),Z3262⟩,⟨⟨Z690,Z4133,Z690,Z690⟩,Z1504,Z2420,Z3522⟩,⟨Z908,Z1638,(R u37 (R u21 Z2710 21) 37),Z3760⟩⟩,⟨⟨⟨Z141,Z3934,Z141,Z141⟩,(R u85 Z1105 85),(R u101 Z1937 101),(R u108 Z3095 108)⟩,⟨⟨Z470,Z4037,Z470,Z470⟩,(R (R Z1310 u28 28) u58 58),(R u108 (R u106 Z2250 106) 108),Z3317⟩,⟨⟨(R u79 Z761 79),Z4149,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1527,(R u108 Z2467 108),Z3577⟩,⟨Z936,(R u37 (R u1 Z1666 1) 37),Z2771,Z3789⟩⟩,⟨⟨⟨Z178,Z3955,Z178,Z178⟩,(R u85 Z1156 85),(R u101 Z1988 101),Z3155⟩,⟨⟨(R u106 Z500 106),Z4072,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2317 101),Z3352⟩,⟨⟨(R u79 Z809 79),(R Z4165 u60 60),(R u79 Z809 79),(R u79 Z809 79)⟩,Z1547,Z2583,Z3639⟩,⟨Z989,(R Z1761 u100 100),Z2823,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u52 52),(R u36 Z1774 36),Z2832⟩,⟨⟨(R Z268 u5 5),Z3960,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1167 85),(R u101 Z2000 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4077,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1431,Z2339,Z3415⟩,⟨Z815,Z1557,(R Z2592 u122 122),Z3654⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3895,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z334 79),Z4004,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1201,(R (R Z2060 u100 100) u120 120),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z612,Z4101,Z612,Z612⟩,(R u21 Z1452 21),Z2371,Z3501⟩,⟨Z883,Z1608,Z2645,Z3721⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3920,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,Z1905,(R u121 Z2944 121)⟩,⟨⟨Z405,Z4025,Z405,Z405⟩,(R u57 Z1242 57),(R u108 (R u106 Z2158 106) 108),Z3296⟩,⟨⟨Z718,(R Z4138 u60 60),Z718,Z718⟩,Z1512,(R u79 Z2427 79),Z3546⟩,⟨Z924,Z1647,(R u101 (R u85 Z2742 85) 101),Z3769⟩⟩,⟨⟨⟨Z155,Z3939,Z155,Z155⟩,(R u85 Z1110 85),Z1957,(R u57 Z3106 57)⟩,⟨⟨(R Z484 u42 42),Z4044,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1319,(R u108 (R u106 Z2261 106) 108),Z3323⟩,⟨⟨(R u79 Z771 79),(R Z4154 u120 120),(R u79 Z771 79),(R u79 Z771 79)⟩,Z1536,(R u57 Z2490 57),Z3610⟩,⟨(R u27 Z953 27),(R u101 (R u65 Z1698 65) 101),Z2797,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1016,Z1791,Z2852⟩,⟨⟨Z287,Z3984,Z287,Z287⟩,(R u85 Z1171 85),(R u36 Z2017 36),Z3188⟩,⟨⟨(R u79 Z551 79),Z4085,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1435,Z2349,Z3434⟩,⟨Z820,(R u27 Z1566 27),(R (R Z2615 u52 52) u59 59),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3901,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1048 21),(R u37 Z1879 37),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z344 79),(R Z4009 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1206,(R u57 Z2076 57),Z3239⟩,⟨⟨(R u79 Z647 79),Z4126,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u85 Z1482 85),Z2375,Z3510⟩,⟨Z898,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2682,Z3742⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3925,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1080 21),(R u37 Z1911 37),(R u121 Z3028 121)⟩,⟨⟨(R u65 Z449 65),Z4029,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1268 121),(R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59),Z3303⟩,⟨⟨Z722,Z4142,Z722,Z722⟩,Z1516,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3566⟩,⟨Z928,Z1653,Z2764,Z3778⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3944,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1129,(R u37 Z1970 37),(R u57 Z3118 57)⟩,⟨⟨Z491,Z4048,Z491,Z491⟩,Z1331,Z2276,Z3328⟩,⟨⟨(R u79 Z775 79),Z4158,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1540,Z2541,Z3616⟩,⟨Z968,(R u36 Z1724 36),(R Z2803 u120 120),Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3879,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1023,Z1811,Z2863⟩,⟨⟨Z291,Z3992,Z291,Z291⟩,Z1189,Z2025,Z3200⟩,⟨⟨(R (R (R Z587 u11 11) u16 16) u44 44),Z4090,(R (R (R Z587 u11 11) u16 16) u44 44),(R (R (R Z587 u11 11) u16 16) u44 44)⟩,Z1439,Z2359,Z3447⟩,⟨(R u21 (R u1 Z836 1) 21),Z1583,(R Z2620 u59 59),Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R u101 Z1891 101),(R u121 Z2936 121)⟩,⟨⟨(R Z378 u16 16),Z4013,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1219,(R u121 (R u106 Z2100 106) 121),Z3259⟩,⟨⟨Z671,(R Z4130 u60 60),Z671,Z671⟩,Z1500,Z2416,Z3517⟩,⟨Z904,Z1635,(R (R Z2698 u100 100) u120 120),Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3931,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1102,(R u101 Z1933 101),(R u108 Z3084 108)⟩,⟨⟨Z460,Z4033,Z460,Z460⟩,Z1288,(R u108 Z2204 108),(R Z3314 u120 120)⟩,⟨⟨(R u79 Z753 79),Z4146,(R u79 Z753 79),(R u79 Z753 79)⟩,Z1520,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3572⟩,⟨Z932,Z1657,Z2768,Z3784⟩⟩,⟨⟨⟨Z172,Z3952,Z172,Z172⟩,(R u21 Z1140 21),(R u101 Z1985 101),(R u121 Z3143 121)⟩,⟨⟨Z497,Z4069,Z497,Z497⟩,(R Z1339 u122 122),(R u101 Z2304 101),Z3337⟩,⟨⟨(R u79 Z806 79),(R (R Z4162 u60 60) u120 120),(R u79 Z806 79),(R u79 Z806 79)⟩,Z1544,(R (R Z2565 u52 52) u58 58),Z3620⟩,⟨(R Z983 u91 91),(R u106 Z1755 106),Z2813,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1033,(R u36 Z1819 36),(R Z2882 u52 52)⟩,⟨⟨(R Z298 u69 69),Z4000,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1196,Z2031,(R Z3209 u122 122)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4096 u120 120),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R Z1444 u91 91),(R u106 Z2366 106),Z3491⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1595 79),Z2641,Z3680⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3915 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨Z401,Z4017,Z401,Z401⟩,(R Z1230 u120 120),(R u108 (R u106 Z2145 106) 108),Z3263⟩,⟨⟨(R Z692 u16 16),Z4134,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1506,(R u79 Z2421 79),Z3524⟩,⟨Z920,Z1641,(R u37 (R u21 Z2716 21) 37),Z3761⟩⟩,⟨⟨⟨Z146,Z3935,Z146,Z146⟩,(R u85 Z1106 85),(R u101 Z1938 101),(R u108 Z3097 108)⟩,⟨⟨Z471,Z4040,Z471,Z471⟩,(R (R Z1311 u28 28) u58 58),(R u108 (R u106 Z2252 106) 108),Z3318⟩,⟨⟨(R u79 Z763 79),(R Z4150 u120 120),(R u79 Z763 79),(R u79 Z763 79)⟩,Z1529,(R u108 Z2478 108),Z3578⟩,⟨(R u27 Z941 27),(R u37 (R u1 Z1672 1) 37),Z2773,Z3791⟩⟩,⟨⟨⟨Z179,Z3956,Z179,Z179⟩,(R u85 Z1157 85),(R u101 Z1995 101),Z3158⟩,⟨⟨(R u106 Z501 106),Z4073,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2325,Z3378⟩,⟨⟨(R u79 Z811 79),(R Z4166 u60 60),(R u79 Z811 79),(R u79 Z811 79)⟩,Z1548,Z2586,Z3641⟩,⟨Z990,Z1765,Z2824,Z3833⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
