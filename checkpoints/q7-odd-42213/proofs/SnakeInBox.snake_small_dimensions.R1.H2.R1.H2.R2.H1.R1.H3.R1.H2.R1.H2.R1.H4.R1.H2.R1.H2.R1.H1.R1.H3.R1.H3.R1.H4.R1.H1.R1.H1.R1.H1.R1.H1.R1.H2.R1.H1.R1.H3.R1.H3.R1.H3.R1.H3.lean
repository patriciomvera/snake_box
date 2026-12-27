import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2728679 : Store4 := (node (node (node (node (node (lf 57349) (lf 1482805) (lf 1071984270166769830) (lf 3219847)) (node (lf 112709673787525) (lf 1728707) (lf 132507192107185) (lf 12080021539)) (node (lf 6789122479188201341064) (lf 5302181903) (lf 3252619) (lf 14362001475)) (node (lf 127004935774343) (lf 1810525) (lf 3408201) (lf 127004935774343))) (node (node (lf 2483200005) (lf 846777897163456660) (lf 909419) (lf 92368640737296)) (node (lf 7674638256168252850312) (lf 56630687948871) (lf 2056419) (lf 1925283)) (node (lf 1269911) (lf 7583965261) (lf 3277079) (lf 1032259)) (node (lf 876603) (lf 123709890863261) (lf 3424599) (lf 876603))) (node (node (lf 4764917767) (lf 35738222026805) (lf 139104396091621) (lf 98966247473176)) (node (lf 10268876947) (lf 647235) (lf 16980599003) (lf 126455112319016)) (node (lf 1859747) (lf 6107619411) (lf 3326247) (lf 16644833376)) (node (lf 15906218149) (lf 9445746397716005126304) (lf 3539297) (lf 15906218149))) (node (node (lf 1677860873) (lf 139100905971869) (lf 69826438291535) (lf 92369446043676)) (node (lf 10268893331) (lf 6241787981) (lf 210015244730478) (lf 131953475846196)) (node (lf 125905424130181) (lf 188022327394326) (lf 3473717) (lf 16107044971)) (node (lf 62126769446953) (lf 1062977070778040484) (lf 3342701) (lf 62126769446953)))) (node (node (node (lf 1106053) (lf 1387137825643986964) (lf 128108608659625) (lf 3441021)) (node (lf 95118293049477) (lf 6778560517) (lf 9445818464107210014896) (lf 1335363)) (node (lf 33537051025429) (lf 16040730831) (lf 3326211) (lf 15301640259)) (node (lf 1333091880732508196) (lf 68725987057741) (lf 3539273) (lf 1333091880732508196))) (node (node (lf 10000343173) (lf 1466535) (lf 1958123) (lf 117657408552976)) (node (lf 7748434236364146507923) (lf 127008023109831) (lf 1859763) (lf 2031779)) (node (lf 15100813469) (lf 7583965201) (lf 3408153) (lf 126458199326806)) (node (lf 15704883362) (lf 16980353181) (lf 3359067) (lf 15704883362))) (node (node (lf 13355786375) (lf 68723570860085) (lf 139104396091565) (lf 117657945423896)) (node (lf 99516071190661) (lf 1695949) (lf 1711436586065690716) (lf 16644374568)) (node (lf 29139809902597) (lf 1728659) (lf 3457321) (lf 15301697636)) (node (lf 8707709976289488437388) (lf 15504023779) (lf 3424613) (lf 8707709976289488437388))) (node (node (lf 92918464454791) (lf 175926223011888) (lf 110621361578709332567638062) (lf 13087506460)) (node (lf 1237127) (lf 7315628109) (lf 141304224751857) (lf 548928)) (node (lf 6641602578041397330052) (lf 2040023) (lf 3375425) (lf 16912449643)) (node (lf 132503030833321) (lf 1892455) (lf 3375473) (lf 132503030833321)))) (node (node (node (lf 1597575) (lf 103916265447589) (lf 136905372803301) (lf 3383707)) (node (lf 9731956871) (lf 15369543813) (lf 9445818463007429755056) (lf 15033172003)) (node (lf 6936696433977169445004) (lf 13893165199) (lf 3547567) (lf 1925187)) (node (lf 128105521225897) (lf 12839492372788972978204) (lf 3260747) (lf 128105521225897))) (node (node (lf 13221601413) (lf 12416622745) (lf 68727060930661) (lf 131951059927056)) (node (lf 29139004465171) (lf 5436399685) (lf 17249018041) (lf 1335422)) (node (lf 1335331) (lf 132505178595473) (lf 3522841) (lf 16644751446)) (node (lf 7315267629) (lf 15101321423) (lf 3342685) (lf 7315267629))) (node (node (lf 7305658333200028598407) (lf 35738221912093) (lf 8855504637150434525356) (lf 10201423896)) (node (lf 10537312389) (lf 1695939) (lf 141304224768221) (lf 12080144436)) (node (lf 55528894275589) (lf 1810629) (lf 3244331) (lf 138553766936676)) (node (lf 1450033) (lf 1603340847750594628) (lf 3359079) (lf 1450033))) (node (node (lf 92919001325701) (lf 175926223011888) (lf 1974385) (lf 126454307012636)) (node (lf 1253401) (lf 15906480325) (lf 141304157634800) (lf 15301640256)) (node (lf 8412526040113556504708) (lf 1843353) (lf 3506497) (lf 16644964464)) (node (lf 131953275011240) (lf 1612345298024710182) (lf 3482023) (lf 131953275011240)))) (node (node (node (lf 1089541) (lf 846777897163571364) (lf 1080992019110461608) (lf 3506559)) (node (lf 10035389090457605734408) (lf 6912860231) (lf 811091) (lf 15435874339)) (node (lf 8117414155484147122316) (lf 6510223439) (lf 3178773) (lf 2031683)) (node (lf 8560118005452542083208) (lf 139103053766813) (lf 3440975) (lf 8560118005452542083208))) (node (node (lf 1543577607) (lf 16711622809) (lf 68726792429645) (lf 85772107743256)) (node (lf 29139004465157) (lf 180324605132808) (lf 8389615707) (lf 13087604776)) (node (lf 811043) (lf 132506252353681) (lf 3326245) (lf 126458870415456)) (node (lf 11879686285) (lf 193520556802128) (lf 3440993) (lf 11879686285))) (node (node (lf 2751537159) (lf 68723570810925) (lf 62129856897103) (lf 138548666662936)) (node (lf 47830433718291) (lf 1925339) (lf 1153060609606910140) (lf 125356405981236)) (node (lf 95119098552453) (lf 1761367) (lf 3309875) (lf 131956831289446)) (node (lf 35737416605737) (lf 125909316706469) (lf 3506535) (lf 35737416605737))) (node (node (lf 756688309946753156) (lf 680003) (lf 1657386792662171696) (lf 138548935098396)) (node (lf 153933305790484) (lf 1695823) (lf 3162371) (lf 16107044928)) (node (lf 10846892702916925472774) (lf 6241869907) (lf 3293509) (lf 2031742)) (node (lf 11289668610479358230546) (lf 131407143297191) (lf 3391859) (lf 11289668610479358230546))))) (node (node (node (node (lf 155653) (lf 33538661720085) (lf 1071983720075411622) (lf 3375485)) (node (lf 95118293082253) (lf 1859779) (lf 141303419363505) (lf 12080930868)) (node (lf 10537361555) (lf 7449731087) (lf 3260675) (lf 14362894422)) (node (lf 15503515783) (lf 68725987057755) (lf 3424585) (lf 15503515783))) (node (node (lf 4630683653) (lf 12416606375) (lf 876643) (lf 98965710602256)) (node (lf 7674638256168252833928) (lf 47834057990151) (lf 2056403) (lf 16107044899)) (node (lf 999887088542466190) (lf 62128917192781) (lf 3293463) (lf 1597566)) (node (lf 10994736881380318609442) (lf 139103322218653) (lf 3473751) (lf 10994736881380318609442))) (node (node (lf 4765048839) (lf 35738222026781) (lf 132507057823949) (lf 10201071640)) (node (lf 10537312403) (lf 745551) (lf 138555311341786) (lf 11275165736)) (node (lf 1351717) (lf 5839151123) (lf 3375401) (lf 138553498501216)) (node (lf 12684992653) (lf 1859683) (lf 3162467) (lf 12684992653))) (node (node (lf 2751602697) (lf 139100905906333) (lf 69826438291503) (lf 98966515908636)) (node (lf 1253527) (lf 7315529805) (lf 210015244730478) (lf 16644472884)) (node (lf 125906229502117) (lf 14430036119) (lf 3506485) (lf 16108052592)) (node (lf 62126769446929) (lf 1044961022799544484) (lf 3211631) (lf 62126769446929)))) (node (node (node (lf 1335429) (lf 1387141674136010772) (lf 136905372803303) (lf 3506557)) (node (lf 112711552966797) (lf 11953940561512599404548) (lf 8892402629997261095088) (lf 1597603)) (node (lf 51131384569877) (lf 14027448463) (lf 3350935) (lf 15302418532)) (node (lf 1333088032240467976) (lf 53332555702301) (lf 3162443) (lf 1333088032240467976))) (node (node (lf 11074084997) (lf 1368215) (lf 1925347) (lf 123154966773776)) (node (lf 1220629) (lf 127007486173319) (lf 1728691) (lf 16912449571)) (node (lf 10805780625) (lf 62128917192721) (lf 3424537) (lf 14362173526)) (node (lf 1417261) (lf 139103053652125) (lf 3178845) (lf 1417261))) (node (node (lf 13355835527) (lf 35738221977645) (lf 132507057627309) (lf 123155503644696)) (node (lf 10268876933) (lf 1679555) (lf 1711436586065690684) (lf 138549740404776)) (node (lf 55528894308389) (lf 14698602707) (lf 3506473) (lf 15772450916)) (node (lf 3288719399) (lf 8634112179769926238370) (lf 3457381) (lf 3288719399))) (node (node (lf 92919001325703) (lf 21475369020) (lf 132507192058063) (lf 117658213859356)) (node (lf 14429642887) (lf 14027432133) (lf 141304224751841) (lf 1597504)) (node (lf 8412526040113757855906) (lf 1761433) (lf 3408193) (lf 16913358972)) (node (lf 132503030833297) (lf 61029808136231) (lf 3408241) (lf 132503030833297)))) (node (node (node (lf 1335443) (lf 103916265447573) (lf 132506789388457) (lf 3408255)) (node (lf 113809185431687) (lf 1026932878448541828) (lf 1007715) (lf 15033720928)) (node (lf 8117288054694580748428) (lf 16040845519) (lf 3383707) (lf 1597547)) (node (lf 6789194545579406164104) (lf 15101305051) (lf 3293515) (lf 6789194545579406164104))) (node (node (lf 11074183301) (lf 16711622837) (lf 62129722662989) (lf 16644177936)) (node (lf 15944596496389) (lf 5436399625) (lf 140754200363192) (lf 98967321215016)) (node (lf 303139) (lf 132506252353741) (lf 3440925) (lf 138552827412566)) (node (lf 7315234853) (lf 14967070935) (lf 3318163) (lf 7315234853))) (node (node (lf 1122313) (lf 68723839311917) (lf 9298240007368015970476) (lf 15771828248)) (node (lf 12147990677) (lf 1794255) (lf 141304224653533) (lf 13087703092)) (node (lf 88253503491431971867082756) (lf 1810581) (lf 3309867) (lf 15301853284)) (node (lf 35737416622121) (lf 1603340847750594596) (lf 3408231) (lf 35737416622121))) (node (node (lf 92919001391241) (lf 1597507) (lf 62129856946257) (lf 10469859356)) (node (lf 13745439023113) (lf 13758931085) (lf 141304157634784) (lf 15435874368)) (node (lf 1368103) (lf 2039961) (lf 3522881) (lf 138554572243056)) (node (lf 1466419) (lf 1612349146650951718) (lf 3506545) (lf 1466419)))) (node (node (node (lf 1409359877) (lf 846777897163571348) (lf 1117024664621449384) (lf 3539327)) (node (lf 6493974569610265067656) (lf 6912925767) (lf 811059) (lf 15436374118)) (node (lf 8117414157133615890572) (lf 7583965263) (lf 3277077) (lf 2031811)) (node (lf 8560118009301034123400) (lf 15101305037) (lf 3457359) (lf 8560118009301034123400))) (node (node (lf 4764803079) (lf 136901614280873) (lf 68726792429613) (lf 10200834072)) (node (lf 10182728842672787832836) (lf 180325276237832) (lf 8389615675) (lf 117659019165736)) (node (lf 1351843) (lf 1080987069898670284) (lf 3211559) (lf 15033262176)) (node (lf 15906250925) (lf 23623114844) (lf 3473761) (lf 15906250925))) (node (node (lf 22541666164741) (lf 68723570810909) (lf 62129856897071) (lf 10201579544)) (node (lf 47830433718279) (lf 1053962173398220994) (lf 1153060609606779068) (lf 126455917625396)) (node (lf 125905692598437) (lf 188022327492678) (lf 3375413) (lf 16644882534)) (node (lf 62125695672361) (lf 128108474179749) (lf 3539303) (lf 62125695672361))) (node (node (lf 1155085) (lf 811075) (lf 1657386792661942320) (lf 10470015004)) (node (lf 1261021641035644936) (lf 5436465223) (lf 3187075) (lf 2031680)) (node (lf 10847144907794593103878) (lf 12765696388745191374874) (lf 3342661) (lf 16912466044)) (node (lf 1482931) (lf 1071984270166999238) (lf 3252619) (lf 1482931))))) (node (node (node (node (lf 155655) (lf 1387141674136125476) (lf 132506789404901) (lf 3391869)) (node (lf 112710479126669) (lf 1613893) (lf 141303419347121) (lf 524323)) (node (lf 14698127515) (lf 12322920481182758518798) (lf 3293443) (lf 15033172035)) (node (lf 1384489) (lf 53332555816989) (lf 3457353) (lf 1384489))) (node (node (lf 4630814725) (lf 1515687) (lf 1007723) (lf 9664200720)) (node (lf 1543675923) (lf 56630687883271) (lf 2056371) (lf 16107462768)) (node (lf 10805813401) (lf 7584096337) (lf 3326231) (lf 123159664394326)) (node (lf 1417379) (lf 16980353229) (lf 3490135) (lf 1417379))) (node (node (lf 10134560903) (lf 68723839311931) (lf 132507057823917) (lf 10201096216)) (node (lf 12147925139) (lf 745539) (lf 2072701) (lf 15771959336)) (node (lf 29140078370853) (lf 1761491) (lf 3408169) (lf 15033417824)) (node (lf 15906349229) (lf 6913040483) (lf 3375461) (lf 15906349229))) (node (node (lf 2751668233) (lf 138551150149804) (lf 69826438094895) (lf 10469507100)) (node (lf 10268893319) (lf 6241755205) (lf 25636626554) (lf 138550545711156)) (node (lf 125905692565637) (lf 999917328870719638) (lf 3522869) (lf 2031723)) (node (lf 91882494649641645491191824) (lf 1062975421309026468) (lf 3285391) (lf 91882494649641645491191824)))) (node (node (node (lf 1597573) (lf 103915996995749) (lf 132506789404841) (lf 3539325)) (node (lf 918828892453707908) (lf 15369609413) (lf 9445818464107209818288) (lf 14362001443)) (node (lf 10478020865789331144716) (lf 14966972615) (lf 3416479) (lf 15435874371)) (node (lf 1333091880732508168) (lf 68725987057693) (lf 3195211) (lf 1333091880732508168))) (node (node (lf 13221568645) (lf 101167016493206) (lf 2056427) (lf 125353990062096)) (node (lf 15944596496403) (lf 127008023044231) (lf 137454121795762) (lf 16912769148)) (node (lf 15100813457) (lf 132506252353743) (lf 3473689) (lf 15772336214)) (node (lf 3288703013) (lf 9298167940976811278492) (lf 3277149) (lf 3288703013))) (node (node (lf 13355901063) (lf 35738221977629) (lf 139104127590573) (lf 125354526933016)) (node (lf 12147957909) (lf 1794253) (lf 1711436586065559612) (lf 11275321384)) (node (lf 55528088969221) (lf 1728709) (lf 3522857) (lf 131956697071716)) (node (lf 7449485359) (lf 1876069) (lf 3506533) (lf 7449485359))) (node (node (lf 84122371432581) (lf 175926223011888) (lf 131957436268750) (lf 123155772080156)) (node (lf 1761431) (lf 15906513101) (lf 141304224686305) (lf 14362001472)) (node (lf 8412490009117514285188) (lf 16711950551) (lf 3440961) (lf 1032299)) (node (lf 132503030800529) (lf 1612349146651181126) (lf 3441009) (lf 132503030800529)))) (node (node (node (lf 1597587) (lf 101716973625493) (lf 136904835899561) (lf 3441023)) (node (lf 13892722831) (lf 1630279) (lf 1007699) (lf 15301640227)) (node (lf 8117414157133615939732) (lf 16040714383) (lf 3293453) (lf 16107044931)) (node (lf 8560118009301034123428) (lf 16980353243) (lf 3342667) (lf 8560118009301034123428))) (node (node (lf 13221798021) (lf 12416524441) (lf 68727060930637) (lf 138548129792016)) (node (lf 29139004497941) (lf 180325276237892) (lf 2056315) (lf 11274813480)) (node (lf 319523) (lf 123709085556881) (lf 3522845) (lf 14362329174)) (node (lf 11879686309) (lf 14967038159) (lf 3375457) (lf 11879686309))) (node (node (lf 22541666164743) (lf 68723839311901) (lf 1957999) (lf 131951596797976)) (node (lf 12147925125) (lf 1925327) (lf 141304224522429) (lf 117659824472116)) (node (lf 88255274378863047984037892) (lf 1613973) (lf 3326251) (lf 15435915366)) (node (lf 62125695688745) (lf 1603336999258325028) (lf 3424615) (lf 62125695688745))) (node (node (lf 756688309476966532) (lf 565315) (lf 62129856946225) (lf 131951865233436)) (node (lf 1261021641035644936) (lf 15906480269) (lf 141304157569248) (lf 876608)) (node (lf 56628003282983) (lf 136354475983000) (lf 3547567) (lf 16107159664)) (node (lf 3959857203) (lf 128108608413863) (lf 3539313) (lf 3959857203)))) (node (node (node (lf 2483101701) (lf 828761849185206420) (lf 1925227) (lf 85771570872336)) (node (lf 7674566190327676371080) (lf 5839052807) (lf 679987) (lf 1925155)) (node (lf 1319067) (lf 62128917192783) (lf 3211543) (lf 16912449603)) (node (lf 8560118009301034107016) (lf 16980386013) (lf 3359063) (lf 8560118009301034107016))) (node (node (lf 1543626759) (lf 1116994424494424216) (lf 110016382146554406048989228) (lf 10939990040)) (node (lf 10182836931262867980292) (lf 180325276221448) (lf 8523833435) (lf 123156577386536)) (node (lf 1368227) (lf 1008921229322190992) (lf 3227943) (lf 15772418144)) (node (lf 12684992677) (lf 23623114832) (lf 3490145) (lf 12684992677))) (node (node (lf 1677795333) (lf 103915996946589) (lf 69826572574799) (lf 10469269532)) (node (lf 1252013892092182534) (lf 1679437) (lf 1139548160517701820) (lf 12080472116)) (node (lf 99517145063557) (lf 188022327492630) (lf 3391797) (lf 138553901154406)) (node (lf 62126769446957) (lf 130307497435301) (lf 3178861) (lf 62126769446957))) (node (node (lf 9887797121270329483268) (lf 1614019) (lf 1657386792527724592) (lf 11274616867)) (node (lf 153933305790472) (lf 7449747535) (lf 3195139) (lf 16912449600)) (node (lf 11342766215) (lf 16846119067) (lf 3293511) (lf 11342766215)) (node (lf 12148170899) (lf 1071984270166999206) (lf 3449251) (lf 12148170899))))) (node (node (node (node (lf 9518817198302440767492) (lf 1387141674136125460) (lf 136904835916005) (lf 3416479)) (node (lf 112711552868493) (lf 6778626117) (lf 9445818464107210014928) (lf 1335360)) (node (lf 1286173) (lf 14027448519) (lf 3318163) (lf 15033983072)) (node (lf 10920688686960707141640) (lf 68725718605853) (lf 3490121) (lf 10920688686960707141640))) (node (node (lf 9463472261) (lf 1515671) (lf 1941739) (lf 13087408144)) (node (lf 1812127763) (lf 98531217821735768159698950) (lf 1859795) (lf 2031651)) (node (lf 10805813393) (lf 6510223377) (lf 3375385) (lf 125358687682646)) (node (lf 1925293) (lf 14832738461) (lf 3539287) (lf 1925293))) (node (node (lf 11208302727) (lf 33539064504349) (lf 139104396091597) (lf 13087473688)) (node (lf 10537345173) (lf 12175328519692063703106) (lf 68727731888189) (lf 131952670539816)) (node (lf 55528357437477) (lf 1794259) (lf 3424553) (lf 126459138850916)) (node (lf 15906218125) (lf 106993846205060452603936802) (lf 3391845) (lf 15906218125))) (node (node (lf 84122371432583) (lf 138551150084252) (lf 110620845065368920025317422) (lf 10469531676)) (node (lf 1237139) (lf 7315497029) (lf 25636626542) (lf 12080627764)) (node (lf 125906229436549) (lf 1843415) (lf 3350935) (lf 2031851)) (node (lf 97318390276241) (lf 1062977070777794724) (lf 3342703) (lf 97318390276241)))) (node (node (node (lf 1335431) (lf 99517816152213) (lf 136904835915945) (lf 3359103)) (node (lf 43433863536647) (lf 13758931077) (lf 9445818464106941382832) (lf 14362632278)) (node (lf 10478164998020038606868) (lf 16040714439) (lf 3449251) (lf 15436636262)) (node (lf 1333091880732491784) (lf 12839366271999406604316) (lf 3244363) (lf 1333091880732491784))) (node (node (lf 11074117765) (lf 12416622761) (lf 1941613) (lf 126453501706256)) (node (lf 29138736029715) (lf 963883583311200390) (lf 17249018089) (lf 1032227)) (node (lf 123705863938193) (lf 123709085573265) (lf 3490073) (lf 131955757547606)) (node (lf 4094042157) (lf 15101321435) (lf 3293533) (lf 4094042157))) (node (node (lf 13356032135) (lf 68723839311925) (lf 130307497500845) (lf 126454038577176)) (node (lf 99516339626117) (lf 1925325) (lf 1711436585126035516) (lf 12080119860)) (node (lf 55528894341157) (lf 1728661) (lf 3162411) (lf 16644866148)) (node (lf 7449468967) (lf 59930162274341) (lf 3539301) (lf 7449468967))) (node (node (lf 92918464454789) (lf 21475369008) (lf 131407344877774) (lf 125354795368476)) (node (lf 14429642887) (lf 14832738501) (lf 141303956250849) (lf 15033172032)) (node (lf 8412526037914533249156) (lf 2040033) (lf 3473729) (lf 1925246)) (node (lf 97318323159184) (lf 1612349146651181094) (lf 3457393) (lf 97318323159184)))) (node (node (node (lf 873787397950718084) (lf 103915996881045) (lf 136905372803241) (lf 3473791)) (node (lf 13892706439) (lf 5839118407) (lf 1007667) (lf 15302156388)) (node (lf 8117414157133615939724) (lf 1712209) (lf 3522833) (lf 16107724912)) (node (lf 8560081976655523119240) (lf 14832853149) (lf 3359055) (lf 8560081976655523119240))) (node (node (lf 1105927) (lf 16711622825) (lf 68727060930605) (lf 9664708624)) (node (lf 29138736029701) (lf 1477224662940811272) (lf 8523849851) (lf 11274838056)) (node (lf 417827) (lf 132505178579089) (lf 3309861) (lf 125359358771296)) (node (lf 12685025453) (lf 1843297) (lf 3408225) (lf 12685025453))) (node (node (lf 1677795335) (lf 33538661785629) (lf 69826572574823) (lf 16644243480)) (node (lf 1237015) (lf 1794243) (lf 1153060609606910172) (lf 123157382692916)) (node (lf 99517413531813) (lf 120960373522580) (lf 3178801) (lf 15772467302)) (node (lf 62126769446959) (lf 1603340847750348836) (lf 3457383) (lf 62126769446959))) (node (node (lf 756688309946753158) (lf 581699) (lf 1657386792662171728) (lf 16644276252)) (node (lf 1261021641035644936) (lf 8707854109071898083468) (lf 141303889133792) (lf 1925184)) (node (lf 56627600613383) (lf 1794139) (lf 3178821) (lf 16913465468)) (node (lf 3557187603) (lf 127008828350631) (lf 3359091) (lf 3557187603)))) (node (node (node (lf 4630585349) (lf 846776247694688404) (lf 893035) (lf 10939924496)) (node (lf 7674638256168252850316) (lf 6912794631) (lf 1666398938913718322) (lf 1335403)) (node (lf 1319063) (lf 6510223437) (lf 3227927) (lf 16913031292)) (node (lf 483373) (lf 15101304989) (lf 3408215) (lf 483373))) (node (node (lf 2617434119) (lf 1548349) (lf 110016824881924623630434348) (lf 92369177608216)) (node (lf 99516071190675) (lf 630851) (lf 8523833403) (lf 125355600674856)) (node (lf 1466531) (lf 1728595) (lf 3309863) (lf 131956428636256)) (node (lf 11611185293) (lf 193520556802128) (lf 3514795) (lf 11611185293))) (node (node (lf 2751537157) (lf 139100905971885) (lf 69826572574767) (lf 10940022812)) (node (lf 1252047976952643590) (lf 5436448837) (lf 1153060608667254972) (lf 15772057652)) (node (lf 125906229469349) (lf 1540278906820018198) (lf 3424565) (lf 15436071014)) (node (lf 35737416572945) (lf 1062977070778040516) (lf 3309933) (lf 35737416572945))) (node (node (lf 86321394720901) (lf 1630403) (lf 141303419363565) (lf 11275624488)) (node (lf 153933305774088) (lf 7449731143) (lf 3227907) (lf 1032256)) (node (lf 15503532199) (lf 9224371956933029675162) (lf 3375433) (lf 15503532199)) (node (lf 1466515) (lf 1044962122311188646) (lf 3187075) (lf 1466515))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd6a3bec29b06b5 0xea433b477f8542 0x1e0611f824d09ba 0x1e0e29585fd0b71) (w 0x12dc27247858776 0x1e2624a84e48f0f 0x17ac3c5c6070b8d 0x144c2ce83608bd7)) (q (w 0x16723c6c0fd0a4e 0x1e462bf878f8c22 0x16dc3c9c6070c09 0xeec3cbc4c90f2b) (w 0x1e6e21c83890f33 0x138a3cec4a907f9 0x1e3c293479f88ae 0x12741ae47a186ba))) (q (q (w 0x1e96308860e8f47 0x9343d3c0b5040d 0xf141f647a9893a 0x157c2fe85328f57) (w 0x1eb6303856a8a67 0x16d23d7c6010b19 0x1ece30787b18c22 0x17dc24f47b5877a)) (q (w 0x17f42af45f78a26 0x175c2f885a28abf 0x1ec63d8859c8f6f 0x16fc2de47b986b6) (w 0xef43ddc5710b7b 0x1efe3d6855c8f7b 0xd6c3e0c49509c1 0x1f1630385b68f87)))) (q (q (q (w 0x55c0af874b0351 0x18442b447c78276 0x1f2e28e80dc8f93 0x137a3e6c6110bd1) (w 0x141c29147cf8882 0x148e2da83bc8a0f 0xb1c2a985b30b25 0x7f410d47d18346)) (q (w 0x31400b47d3818a 0xc0418187c28fab 0x68c28585548603 0x155624d83d48607) (w 0x147a3e1c26109b5 0x1eec137451f8bf6 0x14923ecc3bd0faf 0x6d40d445258a16))) (q (q (w 0x1f76303855c8fb7 0x1c6e354871b002d 0x10023efc5bf0ac5 0x98410d47e182fe) (w 0x183a3f1c0d303f6 0x1f9613787c98f92 0x6623f3c7bf04e1 0x137a3f4c13b027a)) (q (w 0x18442e847eb885e 0x13923f7c5c50fdb 0x12ac11647f1897a 0x154e2a981a28fe7) (w 0x11ec3e6c7cd0c1d 0x1fde069821a8feb 0x1fe622481e90921 0x8b23fdc7c90f3d))))) (q (q (q (q (w 0x18223fec13d027e 0x1334103855f8abe 0x1ffe05a838d04b6 0x1332400c5fd0c11) (w 0x3543ea455f8abe 0x7843f3820a8fab 0xe3426647e78296 0x8e411986409007)) (q (w 0x201e2b4826a900b 0x9ac3d6c7ad0c09 0x151c2fe856c9013 0x157e2af82049017) (w 0x178a406c25b071a 0x1ebe23382c70f5e 0x1854407c5fd0b41 0x160a409c35b1023))) (q (q (w 0x205e2dc88158bfa 0x206e1de88198576 0x1c2a885fb09fd 0xf8c0e08452903b) (w 0x130c256481f87be 0x208e12f81a89043 0x88425584d506ad 0x127410444ab843a)) (q (w 0x14342ce855d06b6 0x6242a185450a26 0xcc0b444d58296 0x19341ef83e3089a) (w 0x2ac3ea864109aa 0x135631f829504fe 0x17b4412c5fd0a8d 0x50c23e8189104f)))) (q (q (q (w 0x20a61ef83e3085e 0xcfc415c38106ad 0x16742dc835b0772 0x150c2a385130a1e) (w 0x52c2558640905b 0x20a40c4864d0286 0x20a6411821a8957 0xa5426a882d0955)) (q (w 0xfd40278173027a 0xedc23884f507ee 0xef2255c63f03c2 0x13562c1850f0b72) (w 0x5fc2558285056a 0x89425983250c86 0xda432483f5052a 0x20b630a87868957))) (q (q (w 0x208632982291041 0x2082417c42f0995 0x143c2d0835b067e 0xb941dc4821905a) (w 0x1684287882c9063 0x192414a88208b43 0x16f41de48218cb2 0xabc1698820905b)) (q (w 0x1954274804f04fe 0xda411284b30956 0xee2255c3f507ee 0x181426647978f2e) (w 0x1e5426648218a1a 0x207a41ac3bf1067 0x124c1e948378522 0x20ee0fd821c9073)))))) (q (q (q (q (q (w 0x672255c4ab0cb5 0xe641bf483d80de 0x8fc10d437f820a 0x210613181a8907f) (w 0x1392421c14b07a9 0x142c28448458f66 0x142e0fe80a88a13 0x87410d81bd0351)) (q (w 0x5941f1484783f6 0x16962df85a482cb 0x1572424c4b70999 0x50c10447c58f8a) (w 0x213619283bc9097 0x9aa427c795077d 0x214e1dd88518f76 0x13323dcc7b90775))) (q (q (w 0x1efc13548559012 0xefa42cc20710af 0x20cc1dd485b864a 0x21763d883ba9067) (w 0x206a42fc7ad0995 0x10dc265486180ca 0x161e2df858690c7 0x63415d88658a96)) (q (w 0x14c2433c1e1064a 0x21a607f85318a22 0xef2435c0d701f9 0x894259432b8656) (w 0x1a436c3f5044b 0x1406280886f89fe 0x2a2438c78501fd 0x194433487386fa)))) (q (q (q (w 0x21de03282b890eb 0x21e618b842f0915 0x20fa43dc0d701f1 0xc5c245487d8156) (w 0x2206032866090ff 0x6a2441c1fb0431 0x14442a64885827a 0x221e0fe80168a9b)) (q (w 0x194444c3250575 0x144628885649117 0x20ea2b2c81d0345 0x205c1df481d8466) (w 0x15462a881a2911b 0x6a2447c58f058d 0x574443489184ba 0x17ba443c2210436))) (q (q (w 0x224e2dd85ef8be2 0x2256192888d1111 0x225e1df88170569 0x22663bd84e90ee9) (w 0x226e2ae86070a51 0x151244ec78b0b01 0xcc10d489f8f16 0x228e0de821a9143)) (q (w 0x14b42c2c5f10b09 0x220a453c0ff114b 0x15b413748a98466 0x19445388889157) (w 0x3fc3c183be914f 0x22be22683e0915b 0x1a458c49709c9 0x152227cc4fb09f2))))) (q (q (q (q (w 0x152629684fb8be2 0x50c0a583e30de1 0x14ae2fe852a9167 0x9bc07c88b58ada) (w 0x22e613f82ae916f 0x22ee35d88750e5d 0x1b3245ec3691171 0x226c10448bf90ea)) (q (w 0x17407f48c181fe 0x2222462c0b71187 0xd6a26ac32509aa 0x22262ce860f0f12) (w 0x222245dc8bb0dd9 0xef42da88898a26 0x232614a8325118f 0x20c465c1270235))) (q (q (w 0xe0433a86311082 0xeec05580b5064e 0x149c2da80ff077a 0x1b8403288851112) (w 0xb5445d88c90d8e 0xa5413f8369055e 0x13a40278173027a 0x22260bf84ab10da)) (q (w 0x1bfc44c817f117d 0x12ac0b982951112 0x221a444c86d098a 0x22fc09e823b1046) (w 0xa5437f88990ede 0x13c3ea84c502e6 0x20a211dc27f027a 0x1f54258813d03f6)))) (q (q (q (w 0x222413f813d009e 0x21d43b1482990da 0x5cc14a88290dee 0x20a643684e90956) (w 0xc9415488c71175 0x5cc14a86c7117a 0x8ec414817f009e 0x12ac43684e91112)) (q (w 0x20a614883e28477 0x3f2436c06501f9 0xb540d44875916a 0x86c0de8369055e) (w 0x1f5411981fb103a 0x1f56027813d04fe 0x21e2443c0b701fd 0x9c41de84cb03a2))) (q (q (w 0x21e62b485b50c06 0x22e2444c14b0315 0x40c08a48bb809e 0x22fe041809e822b) (w 0x81c463c4970999 0x2326286855d0c0a 0x1f7e29787df040d 0x1e32466c3690dd9)) (q (w 0x1ec41de48cf80ca 0x229407e48d186c2 0x1ffc24e87b891a7 0xf7a3ffc4b7071a) (w 0x1bc41428885088a 0x151c2c18889056e 0x5cc1de85b90a1e 0x160e0bf86b50dee))))))) (q (q (q (q (q (q (w 0x224442c1eb013d 0x48c08181a9002e 0x160c1938625024e 0xc1c186878d01ae) (w 0x9fc15780650622 0xfd4027813d052a 0x1ad437b84ab07ee 0xedc11d84f502fe)) (q (w 0xa543ff86650dda 0xda437686ff0956 0x1d42091c23b0dfa 0x144c2a1888902ca) (w 0xd341ad80170b3a 0x6a4256833f0692 0xa5413f82290986 0x1dac0278173027a))) (q (q (w 0xfd416980650e66 0x5fc36584ab07ee 0x1ea41ad41658476 0x144c286859d0aba) (w 0xaba114c5270a52 0xda4027827f02ca 0xabe21684c282cb 0x8ec1b488bb05a6)) (q (w 0xc461db84f4861b 0x52c261c3e30ea5 0x12dc10286cd0286 0x122c21784cb092e) (w 0x15a4301827103a2 0x130a289c24f0ab6 0x151c10288890286 0x15b4286850f0aba)))) (q (q (q (w 0x20bc24b826b0ad6 0x151c444875307be 0x15b430385fd0c0a 0x9ac032824f0ad6) (w 0x130e12781730d9a 0xd5a286c06501fd 0x9aa287c2070156 0x1944444547849e)) (q (w 0x183c3c384c28b07 0xfd427a85130c22 0x8ec1db83f907ee 0x130e0b284ab060e) (w 0x1d4a289c5b70775 0x50c1f086cd1086 0x124c25b842f040a 0x181426684cf092e))) (q (q (w 0x144c303855d0b8e 0x59412783f707ea 0x12b2289c4c3050a 0x22222aec34903fe) (w 0x1676032887710ca 0x17ec06c80db10dd 0x1c9c163858f0f1a 0x167434a87090e92)) (q (w 0x183c3c3459d80ca 0x12dc43c85c78c22 0xa4400c859d0d9a 0xc34188855d002e) (w 0xa1428983890706 0x5cc0b2824f0986 0x13c13f8295027a 0x8ec1fc83f707ea))))) (q (q (q (q (w 0x59625582a905f2 0xe0c186c3410f71 0xfde42283ba8623 0x40c05443f9896e) (w 0xd240ff80a98186 0x1c00c80170987 0xb1c2c785fb09fe 0xfe41c683890cc6)) (q (w 0x35c06c80db0622 0x1acc03286e70f1a 0x1b9434086d10dba 0xa5409e81650daa) (w 0x8ec255804f04fe 0x6615482f90faa 0x1f5400c81230d9d 0x5fc35a401982fe))) (q (q (w 0x2d411480fe8247 0xfd400c822482cb 0x89643485c08033 0xdcc02780191179) (w 0x8ee3dd83be8033 0x812255c6110a85 0x10c426444ff90ae 0x163e3d883b88a27)) (q (w 0x99a2cec1df04e1 0x1f3423c4605837a 0x1f3622f81d509c2 0x1d0a3eac36f0e7d) (w 0xdbc3a247ff86de 0x21a611984b290af 0x9c2413c8270319 0x18442e2486f84aa)))) (q (q (q (w 0x22ee24d83d290f3 0x152407f48d58412 0x63246bc065031a 0x12641f648d980ca) (w 0x237619482ba91b7 0x1382307c8790c1d 0x17f430a47f58fea 0x237e1e483fe90f3)) (q (w 0x20042e448e1880e 0x228445448018996 0xa141f248a183f6 0xaec45280f691c7) (w 0x134027822c914b 0x239e187846c91cb 0x1f42474c89d0571 0xfc2475c46108c6))) (q (q (w 0x124c1f648ed8932 0x23c6066821c91df 0x17322e4c5fd0b91 0x21e42ea48f38b7e) (w 0x1fd625b87f490f3 0x17422ebc5f10bad 0x10c426544ab8956 0x23d614a84028ba3)) (q (w 0x35c11648f788aa 0x17c42e548f982e6 0x874302821a8b97 0x23ee066821a8c0b) (w 0xf5247ec39d09bd 0x110426c48ff850a 0x240e14d872e9203 0x1a482c04907fd)))))) (q (q (q (q (q (w 0x60c11645098a12 0x24260b3821c920f 0xfba485c7c909cd 0x228c10e490d878a) (w 0x243e22b84789147 0x9b42b9c5750ae5 0x244e017811a9223 0x245614d83c507e1)) (q (w 0x10bc48bc4b509b9 0x23ce479852e9233 0x21e427343d787ae 0xfce14d845707e6) (w 0xfea2eac5fd0ba9 0x15cc13745fd8792 0xbc0df816c9237 0x10a4237491d8276))) (q (q (w 0xf2e14183ca88df 0x11b2149c27d0525 0x109c228446d8852 0x114e213845288a3) (w 0x5a20b6c13b02d9 0x4ec0b741698276 0x5c609d817082df 0x1f6a0b5c13b02d5)) (q (w 0x10a447347db8276 0x10fe20f843e91cf 0x5e221ec41f0879 0x4d40bd4179826a) (w 0x7e609b81f882f7 0xa9a145c2750515 0x4cc0a942a784ee 0x11a6210846882a7)))) (q (q (q (w 0xf1a233c42108cd 0x4cc0aa43c78846 0x228611988a082ab 0x1a475c42111d5) (w 0x13f400345058a0a 0x1e281800689fb 0x7e20d1c54f0345 0x162c16341f98ab2)) (q (w 0x153e2c682c68a07 0xb1a2acc591058d 0x1654163458b8b26 0x16362cb8304858f) (w 0xc122c8c59b0609 0x16a41bd43058b32 0xf1e2e183c686f7 0x163224fc5f9093d))) (q (q (w 0x18441bd458d8c22 0x127e303849e86f7 0x14ba2c8c5f10b21 0x15d429a452f8b7e) (w 0x145e2ba85168a6b 0x140a0d1c5ff0345 0x17fc1e345038bfe 0x13f630084fc878f)) (q (w 0x14f22a7c6010a9d 0x1794003453d8bf6 0x15662f28558800f 0x15e228ac5b30a29) (w 0x16cc2be45758b66 0x15f62d985ae8af3 0x162a282c5b30a09 0x159c29c458b8b66))))) (q (q (q (q (w 0x15062b385408a73 0x5a168c2d1002d 0x9f400b42818502 0x159e389801684fb) (w 0x5a139c273002d 0xa0c00b427f84fe 0xb2e16580168507 0x5a16bc2d7002d)) (q (w 0x1c2c00b45938d72 0x165e37580168b2b 0x5a2ccc71f002d 0x1c5c00b459b8e46) (w 0x16be38180168b53 0x5a2d9c70f002d 0x1c1c00b45bf8c8e 0x179636980168b87))) (q (q (w 0x5a2f8c627002d 0x5416d40178cd2 0x17e634582da802b 0xb6a006c00d05b5) (w 0x1a842fc40118022 0xf2e0a083ca85b7 0x9ca2b3c69f0acd 0x50414142738d12)) (q (w 0xf1e09c83c68507 0x16522c9c67f0b25 0x1a1c2cb45958d2e 0x166635685988b2f) (w 0x16a22cdc6b10b35 0x1a3c2d745a98d4a 0x16ce34d85b28b5f 0x170a2dfc63d0b7d)))) (q (q (q (w 0x1a0c2f245c38d26 0x17c630f85f08bcb 0x235200bc65f002d 0x155410245f98296) (w 0x7d42b245fb8296 0x81c0a485ff83ee 0xac0b646018416 0x17ea303c21d1146)) (q (w 0x1c6a2fdc7dd0f16 0x1d9c0068011002a 0x187e45d82048c23 0x183430485110b92) (w 0x189e0a584310996 0x1f42323c17f07fd 0xf5420f81b105ce 0xa6c36d42e787a6))) (q (q (w 0xd0c14e85008cbf 0xf4a334c35d06c2 0x81424985610b96 0x1a26218814b0c4e) (w 0xd5a345c3a909bd 0x125c344469f850a 0x8fc13846278c4e 0x1a8601982188d13)) (q (w 0x132235cc91d0235 0x1e2c3c983d30926 0x1bae19282bc8da7 0xf52381c88d0579) (w 0x70422847078286 0x5d40bb85648e17 0xcc0e0816c8acb 0x136c25282190436)))))))) (q (q (q (q (q (q (q (w 0xc8c163470f89be 0x12f42704323863a 0x1c5e05980fe8e27 0x62238fc1e104e1) (w 0xdfa0c4c1350266 0xd2e26083b30696 0x14821bfc5c10779 0xfc290c0df000e)) (q (w 0x2ac0a1821e8e47 0x1e003851a911b 0x1c8a28dc3850775 0x3f40c680ad0166) (w 0x1c8e2a6853101fe 0x235631281270cc9 0x184248fc82d0be5 0x14121dac3b50766))) (q (q (w 0x115c1f64921815a 0x542cb4923878a 0x166a492c00d0022 0x249e3b7800d0022) (w 0x24a604880830135 0x4cc09c83d30d29 0x20ae055882a9257 0x1c2438e843107a1)) (q (w 0x1742496c27504f6 0xc4149492f896e 0x34c08d835705e6 0x24c60e684e285e7) (w 0x3fa499c1cd09cd 0x7ec10f49358156 0x3f401f818a926f 0x24e62a6853100aa)))) (q (q (q (w 0x107c28185dd087d 0x68c2ab493b8362 0x6c421f41e583ca 0x155e01180fe887f) (w 0x24f613b827510ed 0xf4a292c525058d 0x4cc0c5493f8846 0x1c05e4941826a)) (q (w 0x2f60a18936800f 0x155a4a1c04107e1 0xfc4a1455780b6 0x2516032818a9287) (w 0xe424a3c319111d 0x156428085ad015a 0x129426d4949911e 0xc0c2f0494b843e))) (q (q (w 0x138221fc41f087e 0x13924a6c4250842 0xba41e8494f897e 0x254e1e2894292a3) (w 0xa144aac34506ad 0x256621784d692af 0x37a4adc0650575 0xf140bd853f0a0e)) (q (w 0xbf4270450787aa 0x107c49f495d877a 0x10ec0d784ca927f 0x258618c82ba92bf) (w 0x9f24b1c0a5000d 0x141c0c54965806a 0xe001805b0aae 0xbca283c3270579))))) (q (q (q (q (w 0xbce1a28261024e 0x15449c888d01fd 0x840c545578a62 0xbce1d482f2911b) (w 0x3400a80110b29 0x53402d818e9273 0x3fc01f896292cf 0x25a60c4818d01fa)) (q (w 0x63a4b5c0d50b31 0x25724b6c0ff0a92 0x2ac05e496f8926 0xd5a4b8c0ff031e) (w 0x24da4b9c34501a6 0x4ec4b246b98d72 0x25a64b3896892cb 0x25c6298854d12e1))) (q (q (w 0x138a492c6f71249 0xcc404f4975897e 0x177c21e4977812a 0x179c23345df8b16) (w 0x25ee122826a92f3 0x25f60e981d90aa5 0x5400680110b5d 0x50c001497f8e5a)) (q (w 0x155c49b81d3000e 0x1e2c2a6820112e2 0x3f407f80a50b02 0x18ca001c5890a62) (w 0xc15e8327024e 0x1c6435381850d72 0xa140fd86fb0e9e 0x19dc069806512e6)))) (q (q (q (w 0xe3988381071a 0x155e1de88170579 0x139240bc57312f5 0x26062b489738f4a) (w 0xe3433b88910005 0x632001c7670d52 0x16d24c1c26f1016 0xfe43bc49858b8e)) (q (w 0x1a244b840038006 0x20641df46898ae6 0x25c64c0826a9033 0x12fc1c889878486) (w 0x262628187d10b56 0xe14179c2f30ced 0xb8418c89891317 0x14c449a89549313))) (q (q (w 0xef42ab85c1050a 0x1d943538989131b 0x18cc1c087770e32 0x1de40e981d903be) (w 0x25224c4c6fb00ca 0x3fc4b3818d007e 0x15b4295882501fa 0x1a9c4c5806504de)) (q (w 0x1d3c3bb87190eca 0xb8419383190c66 0x262434485c1077a 0x14824a4c6fb00ca) (w 0x1c0c40c82890082 0x14c407e80ff014a 0x1c0e03283bb0b82 0xdea4a7c94f0fa1)))))) (q (q (q (q (q (w 0x15cc3c4826b0212 0x19429880ff0f4a 0xc7c4a782f3097a 0x76431987030632) (w 0x1a243d281df03a6 0x25241dd85c10b6a 0x1c643b286a70ef2 0xc3bb86fb0e62)) (q (w 0x9aa001c0650e9e 0x3fa084c52b0ada 0x242c13742f3916a 0xeac1cc861086f7) (w 0xeae14482b88733 0x1842344c3a50c21 0x115427047038982 0x137c22481a8916b))) (q (q (w 0xeb4093809c9217 0x252616980950662 0x3fa4b3c3690005 0xa1415c48f391e6) (w 0x262e25b88329313 0xa4a4c7c01112c9 0x95442a4991801a 0x217c1354855871a)) (q (w 0x250444f83d490bf 0x249a44fc1330272 0xeea493c76f002a 0x152407e49938f76) (w 0x14ac435822c8a93 0x9bc4c1856d02e6 0x260e1c083ba90d7 0x8624cac38d0775)))) (q (q (q (w 0xef24cbc13f0276 0x5a4ccc0ff0f06 0x13224cdc0d301aa 0x1eb4138499d8972) (w 0x266e062899a933f 0xf2a455c52b1155 0x1a8410d43cb8856 0x26862de83ba8d43)) (q (w 0x1fee25b87fb04dd 0x1ece1dd87b309c1 0x86a4d1c4b709c1 0x21524d2c0d31122) (w 0x269433549a7896e 0xc0fd8233134e 0x1cd4376868f0e5a 0x8cc42349a792ce))) (q (q (w 0xd4c411870e9353 0x1ccc27489a91357 0xc0c28233134e 0xe4b3868f0e5a) (w 0x14c42a6872312d1 0x1cbc19281e106fe 0x1a3410080650006 0x259c37687270e02)) (q (w 0x1c8e11f87f68007 0x141a3fbc0910135 0x10e41e8450780c2 0xbc41494967850e) (w 0x9dc13a82b492d3 0x26a623483ec934f 0xef417e82fb07d9 0x1a4037859685fb))))) (q (q (q (q (w 0x11a62f18468935b 0x132a0a9c1b302a5 0xc9c1de41b3849e 0xf761ee8356935f) (w 0x27c05080270119 0x26c627684d6811b 0x11ea4d9c44109ad 0x11c48249b58bde)) (q (w 0x241614d881a808f 0x1ec61dd87b106b9 0x139a4dbc4951065 0x224c1df49b988ae) (w 0x213c267489388f6 0x26ee451816c909f 0xd1c1ab49bd843a 0x23b6476877c937f))) (q (q (w 0x2706222816307c1 0xff24e1c40b0965 0xf8200cc3fb0032 0x104425949c58792) (w 0x101c1e483de938f 0x23824e5c42f1393 0x13a44e349cd8306 0x101c1e48018938f)) (q (w 0x274620384b2939f 0x19a406c80db0a11 0x16324e9c88f058e 0x1e3c22e82970602) (w 0x1edc1f643018f4a 0x27562bf82ba8b1b 0x1ec24ebc3c507a5 0x133a3d8c3830682)))) (q (q (q (w 0xe2421a885b0f2a 0x276e1e484ac93b3 0x1c124eec24f0c4d 0x11544e749df86de) (w 0x13b419c83c093c3 0x9ec13a884293c7 0x279e0e0816893cb 0x13724f4c29106ad)) (q (w 0x14cc08749eb8752 0xdcc38c410f840e 0x15842e583d48a67 0x27be075836493db) (w 0x24b24f8c44107c1 0x9d413b82b5113a 0x27ce10883e0925b 0x1df24fac06101f9))) (q (q (w 0x27aa2d2c5d90b4a 0x128c26b49f7885e 0x218e129886293f3 0x15b2229c1c508a5) (w 0x78423d49fb902a 0x27fe127820493fb 0xc943be8791134d 0x1ed427349a784f2)) (q (w 0xcdc04280a29403 0xf8c4f383de9407 0x28160bf819893cf 0x12ca503c4ed0f9d) (w 0x5fc1164a0989d2 0x28362058a089417 0x5a2507c53d02f5 0x2140894a11837e))))))) (q (q (q (q (q (q (w 0xd40b443a18742 0x28561ef81bd1427 0x1f3c26b84a107c2 0x5e250bc4e90882) (w 0x5e61f683f1039e 0x87250cc3c90c8d 0x286e0fd823301a6 0x3400880150b7d)) (q (w 0x3142854a1d8ca6 0x17fc103450b8692 0x12dc12d88028bff 0x5640f381969007) (w 0x113c1f24a1f80de 0x28662048a18889f 0x622510c43107a5 0xa6c0f083f10956))) (q (q (w 0x101c20886990d46 0x1a420c4c139026a 0x4dc4ff4a2386de 0x4c442349ff8266) (w 0x26842b14a258d3a 0x1a641f986a29343 0xfce09a840f082e 0x289607f80ab1449)) (q (w 0x1940c5854b0a5e 0x4cc09a83f30cfa 0x8cc51243f38466 0x14b427d8940944b) (w 0x26924a0c065144a 0x8cc0fd869d0262 0x4c442a865c8263 0xef2098c6ab096e)))) (q (q (q (w 0x28243518325108a 0x1a6234ec23307e6 0xd743be80d71416 0xc941de85b50f1e) (w 0x282433e84950d46 0x7ec1f989410d3a 0x3e2098c1310466 0x4c435741098212)) (q (w 0xdbc34883690d1a 0xda434641318d0a 0x1a361b9863a87e7 0x4e409a829b07e1) (w 0x4c6098868c8d3b 0x211609981351289 0xd5a098c1310d4d 0x1f041ae48ff91fe))) (q (q (w 0x25061f886988f83 0x1e7a4a2c8450cf9 0x278434c4a25896e 0x11ea513c4e10f3e) (w 0xc9c40d4a29864a 0x28b619383be9457 0x28be1fe830f1171 0x27fe09889ff0d01)) (q (w 0x1a12518ca2f0c8d 0x1a124ffc7dd13fe 0x15ac09886810a8e 0x144410249ff93fe) (w 0x1fae11f87ea9467 0x71c2284a359256 0xd444e442f585ea 0x285c51a8204946f))))) (q (q (q (q (w 0xeec19283810d46 0x1f743c585bd077a 0x8dc4a285450a96 0x4dc25983730c76) (w 0x1aac09886810266 0x28d61b7869113fe 0x27ac51cc4a306ad 0x2ac32ec65d0752)) (q (w 0xa14217823f049a 0xf541e982050412 0x1a0409c8133026e 0x1e2c2e085110262) (w 0xa541ad49eb8b6e 0x289c50c84951477 0x1a7434c89eb0d2a 0x1abc27486a30d0a))) (q (q (w 0x1a444ff86ab146a 0x1e943f6878f06de 0x17042a689450b6a 0x13a43518325077a) (w 0x1a444ff86ab146a 0x624346c68d06de 0xac43f689408313 0x1a8c44f85430816)) (q (w 0xef41928065108a 0x1a544f58139026a 0x27fc355868d0312 0x62651183730c76) (w 0x8fc21782850cb9 0x24ac1ea80ab016a 0x14443c58209040a 0x1a6448a85db0ba6)))) (q (q (q (w 0x4d420a840f0d2a 0x1a0409c8133026e 0x1a344ff86ab0262 0x19f40c486848263) (w 0x4c61b9863b0262 0xd6a099c2e10721 0x4d64ae82fb092a 0x1f02098c1310d4d)) (q (w 0xfca09bc36111ee 0xc2423741318262 0x124209cc4890922 0x21fa0c4c4470666) (w 0x4c4353430988aa 0xfce29986448263 0xfca13dc27b078d 0x4bc1d043c7927a))) (q (q (w 0x14ce16489488743 0x1de03b800900f1 0xc0203cc411142d 0xf1442143018636) (w 0x4c405989208c77 0x252c25183dc8c8b 0x9841d484db09be 0x544c743dd81a6)) (q (w 0xd5c01a89688cbb 0x1f0c4a584df0946 0x19f61d480d304c2 0x137c17ac2f50235) (w 0x1a160a882088d03 0x1a360bb80550315 0x1242348c2370965 0x137a34ac44903d6)))))) (q (q (q (q (q (w 0x26ac423469985e2 0x104437b86870466 0x86a34ec41709d2 0x21a2351c70f06a6) (w 0xd7a34ec4e90d3a 0x1a9e14d834301b2 0x822355c4170d21 0x10540ca46af93da)) (q (w 0xc94218884e8f87 0xfb614d83ec908b 0x1d2c49c484f878a 0x112412f84de90ff) (w 0x23de06c835c913f 0xf42490c29b06bd 0x24ae24c82870866 0x24e606689bb11e1))) (q (q (w 0x1d0249ec8390ba1 0xe8c26e494186e6 0x72c0e7847a928b 0x252e3da879e9293) (w 0xeea4c7c4a706ad 0x23aa4d5c3bd05c2 0x4c430048eb8262 0x159609885648c03)) (q (w 0x13e2173c13105cd 0x4c427e44f98262 0x1426098850889fb 0x1412280c1310a01) (w 0x4c42a945058262 0xc0e09883028aa7 0x68a2a8c1310aa1 0x4c433441a38262)))) (q (q (q (w 0x148609885208cd3 0x1f424a7c131129d 0x4c44be47d18262 0x79609881e492fb) (w 0x258a003c131000d 0x4c421f49638262 0x26ee09889d2887f 0x1f42098c1310bfd)) (q (w 0xdac39845ff8632 0xdcc32449d38cae 0x274e4e989eb86d2 0x1aaa4f6c3730ca9) (w 0x15642d649ff89d2 0x1962099c1330ab3 0x1e7411645ad9412 0x5fc20483fc942f))) (q (q (w 0x52c35d4a238792 0xc9c31a4a278e4e 0x28f6237848a946b 0x5560aa85050a6d) (w 0x5400680110b85 0x142416345378e7a 0xbbe1778698947f 0x65234cc14b0411)) (q (w 0x46a520c19b0056 0xf420e3c1c7038a 0x16ac1c748e991d2 0x840aa438f8a06) (w 0x1f2a0aac205040e 0x8bc44145ab89fa 0x119e0e684668f97 0x290e06482311211))))) (q (q (q (q (w 0x1362522c0d506ad 0x22e2523c427085a 0x13c1fd40498092 0x13e215842907fa) (w 0x1daa4f7c2ad13dd 0xda44bf4a47948e 0x292e20a86909493 0x1cf2471c14311c5)) (q (w 0xb645244a4d86de 0x194a167c2cf05aa 0x1940c742d986e6 0x293e1ce873c9493) (w 0xf7a528c29b0569 0x69c529c3e11426 0x127a52ac42b084e 0xa441f2449f8686))) (q (q (w 0x13bc19c848694af 0x109c21480190e7a 0x29543a544878856 0x7bc243876694ab) (w 0x23c20f7c1a703e2 0x24e2243c1fb0462 0x291a478c1fb0462 0x1d9a49cc23f049e)) (q (w 0x69c0f881ef0816 0x7be2078766834f 0x10a40f780190ecd 0x7be39e81a70856) (w 0x109c3a587c707c1 0xdb445c41f18856 0x1d9c207804f07f6 0x69c21582d50852)))) (q (q (q (w 0xd041ad404f83de 0x7be3dd884c834f 0x92c18142d584e2 0x1e243be436d8482) (w 0x15a43e3c78f0f4a 0x7441b4872d04de 0x1d9c02787570dee 0x7dc2b2404f8ede)) (q (w 0x20b42a54a4783ea 0xa6c4764a59831e 0x28a448d85f491db 0x1e3c3f688ec94b7) (w 0x2976101827091db 0x297e215842707c1 0x13ec2b7893904e1 0x13c244876303c2))) (q (q (w 0x78452484270852 0x10a402784890ec6 0x1b7c37b814b084e 0x1b1411c865310d2) (w 0x21a411b8a55046e 0x16f442644898966 0x124c3f683ec9273 0xc941de894b0b6a)) (q (w 0x643ab8a5588ae 0x13a43b1842b0852 0x1224275873d0ede 0xa6c4684a61859e) (w 0x141429f4a63864a 0x364533c17914cb 0x15c02e80650fda 0xa6c48285b511a2))))))))) (q (q (q (q (q (q (q (q (w 0x1d5c18b83bd078a 0x13d439680190916 0x10a41b783690e7a 0x13c388842b084e) (w 0xdcc3298a610912 0x19418b855694d3 0xdbc39e84f50916 0x122402784270852)) (q (w 0xa141b9865314c2 0x1d2c0f883df0d8a 0x7c6215842714d2 0xc5c1de87c50409) (w 0x13d4256848b03e6 0x10b41b7834d0e7a 0x93c244804f0852 0xf7c37b8a610ed6))) (q (q (w 0x297c0a184270856 0x7c436f8a690e96 0x10ae1c188ea83e3 0x17543be849907d9) (w 0x12264d18615101e 0x17642de885b149d 0xb3c22b8381109e 0x109c21684d70ede)) (q (w 0x10543a5840f0eae 0xb3e0f884170ec6 0x1cb43be83411375 0x11dc144845906d2) (w 0x1e3c2f7896707a2 0x16dc2da85bb0f16 0x1c4420e8325077a 0x1dac2188757078a)))) (q (q (q (w 0x1d8c20a874b059e 0x29340f8840f082e 0x227415a42cf85b2 0x12bc167441d87a2) (w 0xb62167c1f10d8a 0xb3c2dc881512b6 0x10a42468317077a 0x1cb414d804f084e)) (q (w 0x7c43b1840b0eae 0x7c42578369149a 0x7c64c98270809f 0xb6619281e10fb1) (w 0x13e02786f7059e 0x2932167c2f304e1 0x204c3cf404f809e 0x12642ea83ec884f))) (q (q (w 0x115c3cf84270c2a 0x52c10244278536 0x10b6405818e8853 0x16f442d465384e2) (w 0x1b7e3de82708d8b 0x1bde1e2814b1441 0x54e1ea815307a1 0x8121e8c0af147d)) (q (w 0x1184270471183ea 0x69e14d81a68e5b 0x63a2eec1a30bb9 0x2a239ec14703b2) (w 0x2a61a481ff01ce 0x1d2e18f88310579 0xefa3abc02107a9 0x1d8e18f828712a2))))) (q (q (q (q (w 0x1dae07f805b0a09 0x14023b7c0650579 0xe0c19147c58686 0x14223ecc3bb077a) (w 0x132a418c0d901b6 0x1d9a44ec4bb0492 0x181c080404f809e 0xfbe24983ee8c0f)) (q (w 0x1d9e27c85190175 0x23ae02a80db01f5 0x20c428482a506bd 0xd6c17f89a2854b) (w 0x9841d186b892a3 0x288621d84ca9327 0x62c0c781cb02f5 0x293e021818a949b))) (q (q (w 0x1d8252fc4bb0995 0x14140fc4a6188ee 0x92c0a7820a83f3 0x28861298a2094d3) (w 0xffa507ca0f0aa1 0x6c4464a6b8306 0x6c010818e911b 0x109421185f694db)) (q (w 0x29be29d8a4c8bef 0x29c60a2824b0415 0x142539c4bd058d 0x7542a84a758122) (w 0x9243884a7783b6 0xb1c2a0817a8e23 0x293a53cc2970536 0xe40c54a4f8076)))) (q (q (q (w 0xd7e527835f007e 0x82a508c02f1421 0xae2527c14504ae 0x43253dc29d00b2) (w 0x12841ef407d80fa 0x29f620283de821b 0x29f253fc44d02d1 0x13c0d44a7d8792)) (q (w 0x20de02788368353 0x2102423c04f108d 0x13c4484841809e 0x207e027881e9123) (w 0x208a3edc04f0fb5 0x13c0064823809e 0x460278010801b 0x242a00ac04f0029))) (q (q (w 0x13c4c8490b809e 0x269602789a49323 0x16aa027c04f0cb9 0x179232ec3f3014a) (w 0x78423e4a81801a 0x264e09489929507 0x2a02542c0150b31 0xf82540c0150022)) (q (w 0x2a1e209815b088a 0x104c0ad844507cd 0x2a2e4a181789513 0x2a12546c4970409) (w 0x154a542c00d0022 0x1982547c2410496 0x2a342664a9184aa 0x4fc09d821c951b)))))) (q (q (q (q (q (w 0x494095861c9527 0x2a560f481a88c3b 0x2a5e08d80830351 0x57c3e54a999082) (w 0x2a6e1e281788f97 0x5a0e3c1c709b9 0x5e00680150022 0x170a22dc45b08f5)) (q (w 0x288a54ec0e701d2 0x71a54fca1911ce 0x71e25081a91082 0x191c550c8e707f9) (w 0x4fc505869a9547 0x436220810c954b 0x1c6a553c2e10569 0xffa554c0e901ce))) (q (q (w 0x2aae2078a2f945e 0x2ab600d80230dd5 0x6a40f480490335 0x1e7432388e7061e) (w 0x12611684a9081e 0x1e7c27089e10db5 0x1e7e0ad88ae89c3 0x18424f0c0610c65)) (q (w 0x1842557c32f066a 0x1a44944ab18762 0xc0414b89d49253 0x2ace22681a893ab) (w 0x6a23dbc7b7109d 0x24a255ac22102ae 0x22ac07e492983ce 0xaea55bc06103c6)))) (q (q (q (w 0x15c07d4ab98b0a 0x5fc0244abb81b6 0x248e14d8922957b 0x28fa55fc831058d) (w 0x5fc5554ac1853a 0xefc3dd82709557 0x2b1644d80f89587 0x9fa3dbc7b70ef9)) (q (w 0x3a42cc4ac791ca 0x177421e4ac981ce 0xc942c7877c8bbb 0x11dc14289ca8b1f) (w 0x1df4249858c9397 0x124e22b84270536 0x163603081e3059d 0x8b2565c2f304d5))) (q (q (w 0x41408940e181c2 0x2b360ac81a88227 0x2b3e09d813d0329 0x1e7a568c01d0571) (w 0x17bc23e479f8942 0x2af611b8abc95a7 0x136a56ac8411215 0x247c23b4ad79082)) (q (w 0x22d645a801895b3 0x2b6e39c89d10e6d 0x2382514c5ef1451 0x29da56ec29502e6) (w 0x29de526818f0a7a 0x180256fc23f0415 0x1fac2fc4601949e 0x1a7436747eb8416))))) (q (q (q (q (w 0xf7c53f83e2949f 0x2a8655083fe94ff 0x82a570c45109b9 0x77c216489b9136) (w 0x249e2358926885b 0x22c2571c8b10411 0x6d41f04ae58f92 0x10144e24ae794a6)) (q (w 0x128425a88b4938b 0x2534307893e916b 0x15142cf835e8c1f 0x2bae55984dc95d3) (w 0x1b62576c05501f9 0x2662577c455139e 0x2acc26f4af180ca 0xc945784ab39082))) (q (q (w 0x2bd62178a8295e7 0x22e257bc065059d 0x11b41fe83fb0306 0x29fe1428a7e95f3) (w 0x1baa57dc1d7151d 0x6c5368afd90ca 0xe8e1d18ab28037 0x216257fc1450409)) (q (w 0x17bc5414ae595ca 0x19e033871a9603 0x622521c1fb1485 0x6c421f418989da) (w 0x10fe1f985aa8363 0x211a2d5c9971569 0xc6c4ea4a939526 0x29e614e8a7893ab)))) (q (q (q (w 0x24a21eec3dd0cf9 0x9dc53c467d824e 0x29e64208aea9253 0x25b20e3c141038d) (w 0x18407f4ab580ca 0x28ee51d864695d7 0x1b221d7c3af1561 0x1f745714ab18a1a)) (q (w 0x2c0e0a4820895c7 0x15ac571c7a515c5 0x2b941354b058ad2 0x2c1e2fd854495cb) (w 0x63a0c3c97d030d 0xcbc1e04afd95fa 0xdee22f837a8783 0x8c40fd80e30c0d))) (q (q (w 0x2c260eb83028c0f 0x208c2d541dd83ba 0xf2450a89c48b57 0x100422a84e6942b) (w 0x1e3c3d2835b052a 0x2c36074859a9617 0x4400a800d0505 0x2c4625084da961f)) (q (w 0x1d2c0d8c2410361 0x16142e0820b0bf2 0x14c40e987dd0f16 0x3fc4b685290a5a) (w 0x1b9c2fcc0650296 0x2b52589c6cd0ea6 0x1ea44404b158752 0x2206298851101fe))))))) (q (q (q (q (q (q (w 0x2b9258bc61b0f11 0x3fc0328661049a 0x8fc45882069633 0x17041dd83811216) (w 0x149c29887dd0f4a 0x253a58ccb190a52 0x1cf40c6851b03a6 0x2c2c27d85c102e6)) (q (w 0x149c29685310f4a 0x2bc407f8319063e 0x1b64368866300ca 0x2c5458c86b30dba) (w 0x3fc03286b29633 0x2c5458b85311102 0x13142388b131632 0x14a457185269103))) (q (q (w 0x1940a580ff15c7 0x13a437186c90e9e 0x11c42628b131102 0xd7c0fa8a0e9103) (w 0x1e3c27d82091112 0x14b40e981d90fba 0x3fc4b685290a4e 0x1cdc39d80650296)) (q (w 0x1f7456f4b138d7a 0x1d3c294890b0296 0xdbc558839d0d92 0x2c4e1f48b1315bf) (w 0x1b8c58cc36f0dad 0x2302589cb131637 0x1b5c460c0650296 0x1b8a58ec6bd0e6e)))) (q (q (q (w 0x127458e836f15be 0x13b43a04adf9626 0x220456f84e91627 0x1f743c587ea9103) (w 0x14a455847eb8296 0x1d04276839d0fd6 0x1b8c364874f0bf2 0x11c426288810816)) (q (w 0xdbc2fc86929103 0x1aa433f86970d06 0x220623884c51102 0x5cc1de82b31111) (w 0x2c2c27d85bd06b6 0x156c2b085630f1e 0x2c5431c824d0416 0x2c5a56fc14b0c7a))) (q (q (w 0x2b7c24e82090a22 0xdbc325865b0296 0x18fc326840b09d2 0x220644086570c82) (w 0x9ba3d0c7a101f1 0x2b141044adf960a 0x2b8a562c1f701b2 0x25f456f4ae38296)) (q (w 0x2b94582c14b0482 0x3fc475805b0a0a 0x2b1438a876115c6 0x9341c84ae38296) (w 0x9e415f82c50f72 0x16c2be850504ee 0x183c4b68b0500aa 0x2b1457181e10fce))))) (q (q (q (q (w 0x154a02ac4c50296 0x3643d042bf86f6 0x92c15f42c58686 0x544098437b8482) (w 0xdea098ca690416 0x52c4b6437b95f6 0x1d32307c1e100ca 0x17e62628af30bf2)) (q (w 0x14143d0c37b04d5 0x3fc06d805d0fcf 0x17042b9853101f2 0x1adc36682c5077a) (w 0x17e436383250d86 0x14b422a89b48bf3 0xa5407f81730802 0x229c032832511ae))) (q (q (w 0x17e437086b303c2 0x1f543b849b59102 0x2c161b7873695c7 0x183c5714b1d8e9e) (w 0xdbc35e460f963a 0x183c58d4b1d8d92 0x183e44089b5163a 0x17e43708af30d65)) (q (w 0x1f540f08ab48bf3 0x17e420d8b050296 0x17e458d85f9163a 0x2b7a2fcc8810c1e) (w 0x196c307c1e10296 0x190431f864d0caa 0x1e22fcc8810bf2 0x139a440c441146e)))) (q (q (q (w 0x19407f85270f4a 0x273c22a8775136b 0x229c56e88d6946f 0x28de4408a3703c2) (w 0xf8c4c4c2951311 0x5cc0a1858511c2 0x3fc46b896d0a5a 0x78403284070792)) (q (w 0x17e451b888115c6 0x26d41848af0946f 0x10142208ae70ef2 0x2bcc3b843098792) (w 0x285450343098612 0x2ac24dac4050882 0x26d43b881e11156 0x28dc1848741073a))) (q (q (w 0x280436643098bf2 0x220422a86c7064a 0x1b242038b1d0032 0xc262fc83c90612) (w 0x115423dc91f08f5 0x19544e781e1064a 0x18fc1b788810c96 0xc262fc83090cae)) (q (w 0x14c43f585c11305 0x19427480ff0a52 0x26622fcc6f90de2 0x2bcc2fc491f864a) (w 0x1bba2fcc3090d9e 0xc242fc89b586de 0xef43c180f88bf3 0x26d448f86f8940f)))))) (q (q (q (q (q (w 0x17e444086b500ca 0xc2432183090d6a 0x247e1ac83748bf3 0x17e437d4a37876e) (w 0x4d41de43098612 0x9dc13c835a826b 0x9ac57d826e84f3 0x2ad63fe81a88bf3)) (q (w 0x2b7603f80d10235 0x1bec33b824d10a5 0x2bee207869095bf 0x1fa40244adf95be) (w 0x1fa60bf840f046e 0x1fa437d878104d5 0x15cc29880ff00a6 0x8dc55280488fd3))) (q (q (w 0xeea552c17f07d2 0x134426987e90b82 0xe041ac80d715be 0x1e1407c44d18752) (w 0x1dc2268c38109a2 0x139422486191272 0x8dc35487790352 0x12d425280d71416)) (q (w 0x1e3c3d2813689a7 0x2bec3bc80f90a4e 0x2c4426f84db09a6 0x134323413782fe) (w 0x5c2269c40f1556 0x5c60ca8a410382 0x13740b881bb0351 0x134c25081410792)))) (q (q (q (w 0xd642078237154a 0x1274425417182fe 0x203c0458a3b0392 0x139418786150c22) (w 0x12d4260864707fa 0x93426e86770942 0x2b94224840d152a 0x5fc0d4877909ee)) (q (w 0x5c437d86a9026e 0x1a2209bc30909a2 0x2b943bc4171872a 0x6a2224c6fb0377) (w 0x65426981b70282 0x5fc2078237154a 0x8fc10581430892 0x4de1848359026e))) (q (q (w 0x2a92224c23f04d5 0x14bc1ba835910f6 0xc241ac81370ac6 0x2a7450f81a8826f) (w 0x35c55b862b0d26 0x27fc11b8ae30092 0x1d0434986ef081e 0xc240bf8359026e)) (q (w 0x35c1928a06826f 0x27fc11b86e10092 0x4dc37186830dae 0x126184817f06b2) (w 0x1e3c3d284550f81 0xef414a85b50802 0x134606b813791a2 0xe044d04689864a))))) (q (q (q (q (w 0x212e2758afa8fd3 0x135c0c4832d0e05 0x6a40e281e90ff2 0x62642586a91216) (w 0xcb60bf8b111545 0x8fc381c84b0375 0x1bec1ce8189065a 0x221a0c4c84b0dc6)) (q (w 0x141430d805d0a62 0x12d40dd837b09ca 0x6ea196c7190eca 0xcb426d87f9847e) (w 0x10343b88779073a 0x1b8c06c80db0312 0x28c20c4c84b0df6 0x13943bc487b82fe))) (q (q (w 0x149c3d284db096a 0x11da485c0f9073a 0x1fe448549398642 0x212c37186fb0312) (w 0x3440e3887a8313 0xa241eb41c78012 0x10bc02e8151110e 0xcb41bd87810a0a)) (q (w 0x14b2196c7190eca 0x2bac0f1832915a6 0x6a4217867d0c66 0x19dc35484a10f02) (w 0x71c38d8aa3049a 0x93433b81290986 0x1dc41ce86e302fe 0xbd43c041c79096)))) (q (q (q (w 0x21ec06884a10792 0x19dc0748aa90252 0x212c371824d038e 0x1b8c1ac8703073a) (w 0xbca0e3c84b09da 0x1c0c37142f380a6 0x212c37d81c7047e 0xdee55c852c838f)) (q (w 0x1de406c80db0659 0x10243a784ed0ee2 0x2240d4432d9096 0x6a21ebc0d10236) (w 0x2adc31947038d52 0x19dc3b887030cfa 0xcb41eb871b049a 0x93433b81290986))) (q (q (w 0x212c276839d0d52 0x28e2196c84b0376 0xbd408d84dd0062 0xc61ce812901a2) (w 0x6ee33b824d0375 0x13b41968aa90062 0x1bec3fc884b0812 0x212c37181c71096)) (q (w 0x12618480490312 0x2c2a0c4c24d04d5 0x191a0e3c7a50f12 0x2a8a196c28304fe) (w 0x28121ebc17f0282 0xcb411381a902b2 0x154a113c0e901ce 0x24e233ec24304a2)))))))) (q (q (q (q (q (q (q (w 0x10ce38982c70866 0x91e12382570aa5 0x54434282890aa9 0xd04495888e84af) (w 0xc042aac35d0cd2 0x1e241ae47138f1e 0x21ee3c787a50ff3 0x1e2422a88f506b5)) (q (w 0x1a2432d48f589ce 0x212c32a8aa50c96 0x5fc32b840f13fe 0x1261ac83090092) (w 0x9c208ac0c30229 0x6b6125820b035a 0x22e415c800914fd 0x23841fe8295061e))) (q (q (w 0xc2639b83c9080e 0x19da344c3a915ad 0x2104340484b816a 0x1a061ce86a90252) (w 0x187a485c12d13c5 0x2ac340461f8296 0x5413e46819096 0xa4414682db0022)) (q (w 0x1a0435483a29257 0xa041ab43a39096 0x440068991002a 0x1aa456a468185b6) (w 0x2d41d18677073a 0x71a1d1c7410092 0x28dc1d1484b82fe 0x24e6206884a8747)))) (q (q (q (w 0x2bc05b80db0fcd 0xaec1438ac09323 0xa4c51c49a1857a 0xbd408d808b128a) (w 0x4a442081a90062 0x22e073832c8063 0x1aa41ce80ab0061 0xbd654f80b50cee)) (q (w 0x15ac3c7878b0aa9 0xa743c645558ad2 0xbd4024494580ae 0x14217ac3a309ee) (w 0xaac04b818301d2 0x20c495827d00ee 0x46c08a83570112 0x21040d484a30982))) (q (q (w 0x2ac094803114f2 0x2d433b86a9073a 0x1241d184f705ea 0x1de0a58a4c8063) (w 0xc61d18b130061 0xc64044c7f11375 0xc651b8030812f 0x170208ac4fd14dd)) (q (w 0x19f204cc0990a2e 0xbd6219826b08be 0x25121d1c0db15d9 0xc4371443381b6) (w 0x155414e87e68063 0x145e207884a88bf 0x89a0f7c1ef1321 0xf5c55280fd00a6))))) (q (q (q (q (w 0x35c018840f06b2 0xd6428b8527154a 0xf5e01889ff0062 0x63a28bc549031d) (w 0x13ec2b8855594ba 0x19407e852d0a5e 0x1f9e1b7873f03c2 0x63c0b9814b0611)) (q (w 0x205441286bd11b2 0xd6407989910ada 0x1cec38280310092 0x1af43f386bd03c2) (w 0x1241b7873f0dde 0x2c52184c3d70062 0xdbc3f3c66d0d26 0x2d4018830909d2))) (q (q (w 0x117c35f43098092 0x117e13b86b50d8e 0xd744368531162d 0x2bc05b845f0f1e) (w 0x1e943e082ff129a 0x11544e7878f06c2 0xbfe3d2878f0f82 0x1adc35a81ef0d8d)) (q (w 0x17042b9899083df 0xc942ab83bd04ea 0x117e3d2894d01e6 0x16f43a580970779) (w 0x9aa3a5c94d0b0e 0x15c42a58a4d0406 0x2bc27e853b0e96 0x117c38a8945816e)))) (q (q (q (w 0x36c3d2878f07d2 0x101c378445f81e6 0x263c526814b1166 0x155c2e082850a9a) (w 0xea4192853b077a 0x1ba433286f909fa 0x2ac1f481ef08be 0x253405780b7016a)) (q (w 0xbfc07980db0f4a 0xbfe0938a9883df 0xc9435286750c62 0xeec1de8381064e) (w 0x2d405581ef0b6a 0xc241eb80310092 0x1fe406d894483df 0x1a24332866100ca))) (q (q (w 0x71c13c88b5027a 0x2d41f4878f0f4a 0x19fc56a866088bf 0x3f41c080b500ca) (w 0x1a540d446898776 0x188633f86210ff3 0x18b634b87f90c59 0x18b41e38a6500ed)) (q (w 0x3cc1f489af0c42 0xef4344831701b6 0x149c2a1857f0b6a 0x13a4205888108be) (w 0x2dc018830903de 0x1de1eb8049015e 0x7be43d852701f9 0xa741a18aad000d)))))) (q (q (q (q (q (w 0x1e3c36888d106ba 0xef42dc88150b6a 0x8c3b74007864a 0x36c55289630d66) (w 0x16e440a800701ae 0x1b441ac8325077a 0x1f02003c36f0dae 0x1b4436e871315de)) (q (w 0xafa184c7a50f1e 0x9ac0f082510486 0x191435986cf057f 0xc2406b80db154a) (w 0x16dc2da85730f16 0xd6419283bd0b82 0x1c05986d10dba 0x2c52003c36f0dae))) (q (q (w 0x1c37084e90d06 0xc2603b80310092 0x1e943a5857104d5 0xf5e40380650f1e) (w 0x90c1dd897d0fad 0x36c32283d70216 0x1b3c359806503de 0x13a436886dd0d56)) (q (w 0x198c05980070dc2 0xc41b786d70612 0x2812003c0770092 0x166c4c78035005a) (w 0x2a9407384d301d2 0x155203bc40f046e 0xdfc085c5730a9a 0x90e032832503c2)))) (q (q (q (w 0xd6403b86cd0dfe 0x19ec1d4836f0e8a 0x1dd203bc0ab016a 0x131403b889915aa) (w 0x1ac405a867b0752 0xc600380490062 0x1de1ca83a51501 0x1e00380310dcd)) (q (w 0x1d9a184c9f906ad 0x146c4a3437f87e6 0x195a1ebc9ab077a 0x5fc268445f800e) (w 0xc941ac840f154a 0x219a268c36f0c96 0xa7402c8361007e 0x19741a1835c8aab))) (q (q (w 0x8c00d462186fe 0x188412686de8037 0x6c192878f0aaa 0x1954192852303c2) (w 0x192c268863f0c86 0x196c320865506de 0x6e003804908be 0xd6c0c5854d162d)) (q (w 0x5cc21f829d00b2 0x201c3c781c710f6 0x18e405c80b1049a 0x190c326814b162a) (w 0x19044ff863f1102 0x13a432d80490c7a 0x117c00d80070816 0xc940f086de800f))))) (q (q (q (q (w 0x1261b887408037 0xaac201831500a1 0x71e048809c80a3 0x1fac2fd80ab0d3d) (w 0x117e1818978862b 0x81a268c4411389 0x149c3ee878f0f46 0x1802291c0f90a52)) (q (w 0x19407f85290fba 0x101450a4555816a 0xcfc24c88fe8c03 0x1a2624e835a8c5b) (w 0x14321bdc37b01fd 0x143610585630a5e 0x2d42aa81d312d9 0x1e3406d814b049a))) (q (q (w 0x222234fc0650536 0x19ea36fc9150956 0x1db4358869f162a 0x1e2c12b469f8e42) (w 0x91c29485050fba 0x2d42aa82c501fe 0x5dc37486f50cca 0x91e03286df02ea)) (q (w 0x2d412bc89b01fd 0xd441ef4555849a 0x1d9e46982ba8e27 0xd4449584c11365) (w 0x11044e789c908d6 0x1e8e1a883e68edf 0x13623e0c89f0351 0x129611084a50e16)))) (q (q (q (w 0xf52189c3130919 0x2452385c14d0512 0x1e3c3f6836111f2 0x52c2aa47d78536) (w 0x1e425089f28ff3 0x11044d989c70f9e 0x2d407f47cf8822 0x22061b9864290cf)) (q (w 0x66a16dc2db0501 0xe2c1df489b83da 0x74c13743bf863e 0x33409586069167) (w 0x135c0558a388c0f 0xb143b544d78fd6 0x70c046476b8c8a 0x1254249408d813e))) (q (q (w 0x265c3414427884e 0x187c25189588927 0x211a18ac78b062a 0xe4230fc0cd0462) (w 0x16c41845598ab2 0x1c5e02d8716916b 0x4d2469c05b110d 0x204a09ac7a50f1e)) (q (w 0xbee1de895d05f6 0x204e12881d904e1 0xd8247cc4f90aed 0x1df414d84991516) (w 0xeec1c2832291ff 0xc7c1634323877a 0x14f4396888e928b 0x1df447f84950682))))))) (q (q (q (q (q (q (w 0x1e944a687ed0f1e 0x251e4a9813091ff 0x2566210884f0ea9 0x257620f842114c1) (w 0x24542a781cf08d1 0x14220e7c959109e 0xd82234c0b7015e 0x14124bcc3bd0566)) (q (w 0x3142cd4991910e 0x27160738b0c932f 0x10fa4f1c29b10ed 0x141433e49f38686) (w 0x264e069899293f3 0x23da502c05d0755 0x1a9c53348f78686 0x21e41f64a078536))) (q (q (w 0x1144177835690f3 0x1412177c1c10946 0x2292228c6451186 0x59c52b43298652) (w 0x230e27486fa914b 0x285637984270df1 0x28c64618a1f8dfe 0x1b3251bc3730df5)) (q (w 0x28e636086c7084e 0x27ca51dc7c70b89 0x174c3be836112a6 0x135e14d84d70b3e) (w 0x9341ab80ab15c9 0x118449d89108ba7 0xd6c3db83850b4e 0x1ede213829b0f72)))) (q (q (q (w 0xcfc10287e90ba5 0xfcc12687b7093a 0xdfa19fc14b01e2 0x82c48a81f702ee) (w 0x1e0428885d70852 0xd6c25185a70b46 0xea4063862d06ae 0xa1c217833f0cee)) (q (w 0xf5438589d7050a 0x52c14d87791476 0x1b243ad86e3078a 0x3c426287410e9e) (w 0x24ea19fca3706e6 0x1edc17c81f10682 0x190c58a82468ba7 0x1be2123c6f10d0e))) (q (q (w 0xcfc12386ff14aa 0x1bcc37786b51462 0x1fb450342478d9e 0x1742da862d8f1e) (w 0xa6c40d83bd00ae 0x229a3dbc3250f03 0x112426d47e98486 0x156440781a68893)) (q (w 0x9ac272824d0c2a 0xeec1c08449096a 0xc7c47f85690b6a 0x1b341e287810632) (w 0x1b0c35f86b70c7e 0x174a224c4c50d82 0xe9431c8a1d049a 0x135c1c083a9072a))))) (q (q (q (q (w 0x1c2c2178285050e 0x52c51d89d707aa 0xfcc326865b078a 0x6c44eb44d7898a) (w 0x15a42e2826b04de 0x1b7c0ba814b0f8e 0x19414d881b063e 0x1314238869f0363)) (q (w 0xa2c2bf82b88ba7 0x524418857b0f8e 0x19ba34fc0650536 0xc7c34f8555162a) (w 0x1a5c3a9881b0f1a 0x135c03285d30e12 0x19c226bc4710536 0x52c0328555162a))) (q (q (w 0x135c34d87470c9e 0x295432a44498892 0x1dd22e9c65b09af 0x13140d8c74d0362) (w 0x1a5e14d85d30fd2 0x193c3ac824300a9 0x28e434b87470ebe 0x1fe43f340558892)) (q (w 0x12ac0c7444980ca 0x1a5e57181e11246 0x192c0a580650892 0x1ce439b86bd0e8a) (w 0x15619f824700aa 0x112632b84e90ba5 0x174e1ac84e906e9 0x174c51c87e90361)))) (q (q (q (w 0x91c262829b0892 0x183a0d8c055067e 0x13a43af87590486 0x1d6c3a386c10c9e) (w 0x15419f82470362 0x13a434b87448363 0x1d04325814b00ca 0x6c439c87370d7a)) (q (w 0x15619f824700aa 0xb1c1a083850f71 0x149a059c0b31062 0x2cc07f81b18f8e) (w 0xc6418f8b150cc6 0x13a4373881b0f1a 0x1b4434186dd0dc6 0x91e32086b300ca))) (q (q (w 0x19412384d50dc1 0x190436b86b30cbe 0x15619f80550db6 0x1541b8836f0cad) (w 0xcfe1b786c8848f 0x1bec3fc8ad50ced 0x1941b786a90e9e 0x1541ce84ed067e)) (q (w 0x109c3bc4247848e 0x91c1b784d58ee2 0xdbc3ad424780aa 0x1b8a123c055048e) (w 0x15602a824706de 0x1b24123c3730c7d 0x183e3eb88068ba7 0x7ec3508697847e)))))) (q (q (q (q (q (w 0x195c37d88f10462 0x1f0234fc0550e9e 0x1f5c2da83bb0702 0x193431e880503f6) (w 0x80434f83730c96 0x1c2c04b469f80aa 0x149c3c5878f0f4a 0x1e3405980ff0a52)) (q (w 0x1de440d8319063e 0x1b2433b83c500ca 0x1d0438c87650e9e 0x1a7c02a83dd0536) (w 0x16d44c1870e812f 0x7ec3eb860f047e 0x1a7435e86bf0466 0x1f041a988468c1f))) (q (q (w 0x1e3406b82330ffa 0x183c03280550536 0x25e02a80970d3e 0x1d043b88a550ef1) (w 0x176641685d88c1f 0x25c20c88690c1d 0x1a5c10d409780aa 0x7ec3a780cd0462)) (q (w 0x1541ac84e906ea 0x25a307c0971462 0x192a34bc60f09ee 0x2cc07f44498892) (w 0x149c38a87610cea 0x1f5c18c831f064a 0x1a7e14d881b0f1a 0x206c34f83250e99)))) (q (q (q (w 0x19411981fb0fc6 0x109c3a2469f8536 0x112434f86a18e7e 0x183c34b8a3906e6) (w 0x211a04bc055012e 0xc644a744498156 0x1cf4459851b0c1f 0x1e9427d85710b82)) (q (w 0x14b42978531063e 0x112407f89990a4e 0x1c3434e82330ebe 0x1ce43a3869b0eaa) (w 0x193c03283dd0ce2 0x1a5e360875b06e6 0x15434b841910d1 0x20fa34bc0970eb6))) (q (q (w 0x6c055823303f6 0xdcc192864f15e2 0x1a5c51884e90eb2 0x25c3ad87390d82) (w 0x11244cc409780aa 0xe7435487c08893 0x135402a80970d2f 0x15604b836f0eb6)) (q (w 0x9a4271823f122d 0x17a430b8479085e 0x176c3f685d70ae6 0x1de40f084571246) (w 0x1b243ad86fb0ee2 0x15427584ed0e9e 0x296202ac097073a 0x144418a409780c6))))) (q (q (q (q (w 0x11e62e085b7062b 0xa741588b071499 0xc542cf469b8296 0x28cc58b43158b4e) (w 0xacc34d469f893a 0x14f418a869f06b6 0x52c23c83bd07ae 0x1fc44a742b3849a)) (q (w 0x17ec3d28287062b 0x74c0ec85b70b6a 0x5c40f883bb05f2 0x1c6412682b30702) (w 0x2c5433b41718eca 0x1b8c35483e902e2 0x15437d87790e9e 0x1aa430f41718d92))) (q (q (w 0x1dac33e88528567 0x17042b985311166 0x36c3e083810776 0xacc32b806503de) (w 0x1d9438c86fb0ef2 0xf7433b86c90d52 0xb643b8417182e2 0x1b243a081710df6)) (q (w 0x25a0f7c4f702e3 0x1a6204bc1df064e 0x144412688b10c42 0x16d43d2878f0b82) (w 0x82a159c05900be 0x16443d82b30cba 0x14442da814b00be 0x1fc449442b38b82)))) (q (q (q (w 0x155c40d8889050e 0x15342b988b30566 0xace2da87a50b82 0xef223cc0c705fd) (w 0x76418a42b38566 0x15cc48d87a51166 0x11e229ec5c10b6a 0x14f41dd83810d52)) (q (w 0x3c41598319063e 0x25c31987190eca 0x804003874f0296 0x25f40fa84fe88f3) (w 0x17ec158835a89ff 0x9c448d856b0b4e 0x146c34f858b09fe 0x14f423c8677049a))) (q (q (w 0x1c641598319063e 0x80400380f10eca 0x1b2402a874f0296 0x18cc05e80968563) (w 0x34c13086b9024e 0xc5205ec6c90752 0x9862b987a51166 0x17042da8287052e)) (q (w 0x155c40d81470567 0xc9c0318097077a 0x155c159881a812f 0x9842da4147877a) (w 0x19f413542618b82 0x18ca18ac8b30567 0x1d3c36480970c0e 0x183a04bc7190eca)))))))))) (q (q (q (w 0xefc1de851b03a6 0x20942de818f0e7a 0x15a42b685710f4a 0x146c2c5831488f3) (w 0x51c18c831f04c2 0x1de2130c813028f 0x5343a54097812e 0x15c423c878f0f4a)) (q (w 0x9840a6c0650ad2 0x19dc04b865700ca 0x1d3c3b28719017a 0xac437187790d92) (w 0x5c40f788c30ef2 0x21a400340978e82 0x25c274840b06e6 0xf3c0c740bd80aa))) (w 0xc940f086eb1506 0x13ec3a9877502e3 0xf7c5ef0b0a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(3,1139537711398584407),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(12,9187550532977523703905),(13,508960088569380905),(24,76473081297118850762317849),(35,1044962122310688903),(36,16644251744),(39,981897982156251301),(40,69823804943402543954854023),(42,1139537164864127063),(51,9150274191577006022788),(59,1139532215585505332),(60,76473745654667421699965096),(62,47193029724323313617874886896212115460),(68,63477573697282991525232945968101662724),(69,70126220694607953547804804),(70,515044718533180521813973803150),(75,9335169519363980329047),(76,13023761630398553096200),(84,1286291),(89,144295842228689577749427052519764405706773),(94,9335137994166588735575),(112,828760199112368275),(132,292766962805817364),(133,130868618288730361684992008),(134,9335183037310225391812),(135,27807507699143586152136724),(137,8117553768722064375948),(138,6003845802397697481859374094794756),(145,127004800712744),(152,51177428023221085793878941840464576518),(153,2515281262251981717995589676318748),(154,15238595941778422685775),(155,574473999819390235344433184790),(156,9445818463007429935280),(163,3568292112821615247091922645815942812730105864),(166,436943662771103583821129212030305828053017),(169,881501563282706316697627066372),(170,51177306242105847302383458256748167174),(178,26296719413551618670665736),(180,810742502202318980),(181,1026919682631073957),(182,1026915284316102788),(183,1026919682362613892),(184,7464738912274265996033032626446344),(188,108209708004949294739423238),(189,1324114368627269638),(195,8194826372417464354146006098804744),(196,175926222954525),(209,1751958533056086060),(211,188023401308247),(212,1409186),(214,11807303351597028188180),(216,154489907372119),(217,14020088513050138124341),(221,1116978473857359892),(227,7674566190327542120583),(231,487322567291523635773375323645597236953154),(238,15089945617330784911409),(242,277330607695589446404865884176),(247,1052321577354032915910018539528),(248,436899745752383536),(252,19949416080169151068422148),(274,194065480187912),(275,8560329674634759954568),(276,84930248876684236585934873),(285,176478126571600),(289,34155733365226689427349525),(291,136900472274968),(299,2213847999418284015624),(313,80273342496835),(316,22951944259),(317,213861857525859),(318,887298196832829572),(319,896305396087570564),(320,950348591616016516),(321,124804368744580),(325,1459221259950268420),(329,125358017388676),(338,8296352310013454361379438493581316),(339,12027736550504854511622),(343,16913490138),(345,14906410421716554989597),(351,1000352270494138392211066527773),(354,47830433693715),(355,15053020595190753755202),(357,923326993851793540),(359,2398346971949840891912),(360,932334193106534532),(362,508960088569380912),(363,986377388634980484),(364,62128917061673),(365,65894242622850078675615876),(371,59152694578462176571797440854736879652),(375,42540427936265475820760492945653932180),(377,176480810377236),(378,37272797022480735233754175846124858267058357936157),(381,106390158148574576292544591),(382,13209454080476299665487),(383,9335043382286033780881),(384,1860056472676393039),(385,1842030525603495980),(386,15495760461860801396750),(388,9445872506202152796308),(390,436899747497435206),(392,563003285842878534),(393,77380144848951916751347888),(401,123323420617485105863606301),(404,34154737060885680177160200),(405,193521630584849),(406,70126220694607953212260484),(415,15100870696),(421,139102919516317),(431,103374078441400680801665031),(438,15089914069593136472110),(445,360326454774497288),(447,1033125766064871882756),(455,262472305979671133941301526556),(460,1139547059999326365),(464,8301958157414907936913),(465,1261055727171215367),(469,1477236207812411397),(471,136354543165644),(474,136354408882380),(479,193520556679197),(480,77379554490089513927573649),(483,22012256297),(485,15436906723),(488,17614096554156082120614521895129235460),(491,14611406631727425667101),(494,140754468380829),(502,1612349146651181143),(503,1612356293946564646),(505,548888),(507,69827176439900),(508,69827377766492),(526,3984951637365066612804),(531,69826572509271),(532,11363649245956354228265),(533,21104030009139818081447655068085469228),(534,11843102451839715647496),(537,5838675975),(542,13429734148748914294828),(543,108099036648620036),(548,55617266153264096211050504),(551,8449626711987856973988),(552,122414069709916001290829830),(553,1135039063399170237),(557,13577312601638340788271),(559,277332120402588641210264829996),(563,13503521126143398363185),(564,15089733919008555704326),(566,16108085454),(567,16040902862),(573,508967237542608944),(579,12148048025),(580,572025879535607895),(585,103366442377268),(591,15385134050510213890067),(594,42540427909027166961358010368744906900),(597,2941225),(609,10537320595),(616,1139543212379906212),(617,9187519004480455909527),(618,136355548815447),(619,72541157559089942221217816),(624,7748497031952146794153035915075636),(636,1751936540138848260),(637,3481897),(638,1769950938648330244),(639,1000287590675154024491852832804),(640,1787965337157812228),(641,14352044320389790793794),(642,1823994134176776196),(643,1477234008655077393),(644,1842008532686258180),(645,99516138307731),(646,2213848002167801323540),(647,93095405623582556569378866),(648,3547445),(649,14020088513050473963612),(650,3318029),(651,1771072098453726347272),(653,193520556793885),(655,3252503),(656,3173137230899041058820),(657,3210003713941840248852),(658,10293760624173689438274),(661,3449113),(663,3514649),(664,3547417),(665,623994625845600194305648066696),(666,3547421),(667,1008926177124515936),(668,3350821),(672,3350823),(675,175930249584693),(676,163279154626568),(678,3547433),(679,14499618272979467206722),(680,1783483730447679532),(681,1819512527466643500),(682,2398315440155648008200),(683,53331683213320),(684,307041169708493860410606764060),(686,16779067539),(687,37783433282875301464260644),(690,2150190453584585897409895756611588),(691,80273342496875),(697,3547457),(698,3318085),(700,3318087),(702,3318109),(705,10920927384338228887577),(706,3481929),(707,3514697),(709,14942340130748496445506),(710,4169256927621164466193),(711,4169428084752466501714),(712,15680227902597896912910),(713,756685010740740136),(714,1026900988382969956),(715,80273342496832),(716,1134987379439861884),(717,80273342496894),(718,1441187618913329169),(720,23019380861),(722,197369250111570),(724,1080944183911415920),(725,9334881263145614327956),(726,75264524646590472950611992),(727,963850593599782998),(729,1035908187637710950),(734,3514721),(735,684627416702812184),(737,1008886589873487968),(739,27717001341),(740,3449189),(741,3481957),(744,14020088513050473963580),(745,11274616856),(746,3449191),(747,3481959),(748,24092876880),(750,277331515939669825596911108140),(751,2271899778577775274351287710793772),(754,810728206269186100),(757,3023205),(759,3481969),(760,657604719426961424),(763,227056332455986),(764,14906410425567597305909),(765,15385039458423552778281),(766,1071984270167023814),(767,2150175605558518084890695901233196),(768,72846488535441619373424808),(770,9297987774998799155348),(776,136354073264332),(782,88520953921552),(783,12148031641),(784,103366367436633605014601732),(787,4612194980714644938793),(790,8376890211578125284713651559776260),(797,13134545706772720951337),(802,14942159953224739758086),(803,1044962122311188649),(809,2398346971950914764808),(814,108099036849946628),(815,1035926876180766772),(820,14648255073431129866244),(832,8412706209390170570900),(834,11363649242107861958661),(836,188022327394355),(837,1153060608666992797),(838,10920936384940078211079),(840,140754200363177),(842,77380587593332631719485585),(843,9445872512800632086709),(846,1139547611097112640),(848,1080987062784229463),(849,633901773084767401552370876584),(851,1540287703248216083),(853,140754200436905),(855,30528992813381748808515604),(866,235852828254300),(873,15385147566807594008612),(879,31133566489221897969254408),(885,1477242806694608904),(891,107599010140683813456879657),(897,2031788),(899,1603372183831986244),(901,1603336999258103813),(903,633901773084911518939671339176),(904,1387177408666705956),(905,1062977070778040541),(907,1261030437598470149),(909,136349240836228),(911,1441214007528095785),(913,828761849185148989),(918,1720444884832018511),(926,10920927390935567114248),(939,13134536697924198506501),(945,13135667103081949831245),(947,360326454774513672),(951,77380587629366378084737121),(958,188023401275474),(959,1540287703248683087),(960,255045270354429102496128761881),(961,2892057),(962,18858385500),(963,25636626557),(964,25636626515),(965,3416421),(966,391851652166107144),(967,3383639),(968,2810185),(969,3416445),(970,3121505),(971,4612235516962065317968),(972,563017030879158364),(973,563017030409396301),(974,1071984270166614182),(975,9335183032362221281449),(976,122113314269304002955452469),(977,1062977070777999524),(978,3383679),(979,11363464594523139842073),(980,11363568183911840456729),(981,1612349146651205702),(982,3121473),(983,2271904730338006202848682145497134),(984,563003285842878486),(985,572024230268117084),(986,25703489616),(987,279805582334349754272563134489),(988,436899747228958790),(989,2892097),(990,21542740048),(991,2629941),(992,9445872508950931742882),(993,75264081708555524902273188),(994,14647106653327127003140),(995,227057674805335),(996,3137857),(997,125906699329705),(998,4686022496006420422697),(999,77380587629366377950445736),(1000,262470492037476332793191841836),(1001,103366442524819),(1002,136905304703072),(1004,123323420671532150286983234),(1005,1450149),(1006,3416373),(1007,1265544484197122068),(1008,1071984270166769833),(1009,139100570427549),(1010,25703227440),(1012,34155733387751285439406105),(1013,1032519373351505834276999733268),(1014,3383655),(1015,2941285),(1016,25636626523),(1017,116010826121366),(1018,4686036006805437022256),(1019,6493974569610130817159),(1020,30527775260712291088408584),(1021,4686036006804967137328),(1023,138555176222816),(1024,1607853794636169276),(1025,14020097521897922011165),(1027,27649384508),(1028,25569009724),(1029,2629929),(1030,37783433305389451108974621),(1031,3449175),(1032,3137879),(1033,1441187617906696221),(1034,3449161),(1035,238052656554043),(1036,436899746759098376),(1037,53331683229704),(1038,136901345706132),(1039,76171182117838041390874820),(1040,1878069772278267964),(1041,139100905971874),(1042,3449129),(1043,1661854653530554376),(1044,1044961022799282309),(1045,115461875015701),(1047,1711498158918287420),(1048,15089828501747556081668),(1049,563017030140919868),(1050,4612235510914415722556),(1051,76171182117838041390874757),(1052,1603349094557589540),(1053,101167217803412),(1054,70124486732194071404748933),(1056,139100905816221),(1057,13134536697924198768681),(1058,4612194980717128286268),(1059,101167217787028),(1060,1711437685778513980),(1061,15238055567002575036503),(1062,23623245921),(1063,1612349146651205719),(1064,23689961532),(1065,53332488495164),(1066,563017030140698653),(1067,16711139424),(1068,292766964685094932),(1069,193521630584924),(1070,23019135068),(1071,563017030878896188),(1072,436893149018005529),(1073,14020088513050473668653),(1074,2695465),(1075,1261037034668236808),(1076,140754200363189),(1077,55617155035923549446676488),(1078,153934379556886),(1079,1441220604597764125),(1080,436899743067701256),(1081,75868175800576053846638739),(1082,176473294159880),(1083,1477219165248233497),(1084,1724939137335443543),(1085,227057674674198),(1086,828761849184362517),(1087,1026940575633997924),(1088,16710631448),(1089,103366442524836),(1090,72845455256526777146785932),(1091,1261037034399662085),(1092,10920927384338228887560),(1093,12101573072442370629657),(1094,1333088032240345093),(1095,14610298737421724516418),(1096,103915996856477),(1097,4169459609949858037808),(1098,508960090381402120),(1099,436899746759098436),(1100,1157562001888608368),(1101,72846340749786860317974664),(1102,1711436585125765173),(1103,9445872508950931742893),(1104,136901815607429),(1105,828761849185280148),(1106,1062975421308903557),(1107,4169401048307872243732),(1108,136901815607460),(1109,18858123312),(1110,3579082725447514095624),(1111,9335097462319832473764),(1113,175926222905385),(1114,123615875086324775648419849),(1115,292760365736050708),(1116,117661570228358),(1117,1603340847750209572),(1118,136903023714438),(1119,62870636653085369849487502),(1120,3726481021160122425364),(1122,153935184863237),(1123,1711436584052031539),(1124,15385147558008749203476),(1125,8117414155483744444556),(1126,16710811712),(1127,391851653239873558),(1128,436896997980028950),(1129,1261037035473543173),(1130,88514981232656),(1131,216195324652494868),(1132,1333091880732508185),(1133,1612349146651058246),(1134,1477242804882251784),(1135,1044962122512515238),(1136,1121523316177813670),(1137,1062975421307985957),(1138,109413756452999),(1139,16108085447),(1140,3984951637364395507720),(1141,10330568516986596392967),(1142,227056064061478),(1143,1612356293946564678),(1145,196264503443464),(1146,115465034386599273395380311),(1147,188022327025683),(1148,1463706163987136516),(1149,846777897163571353),(1150,1153060608667295932),(1152,9445872513900143747260),(1153,1080981565830127687),(1154,463924093772234760),(1155,1040432680938946695),(1156,8449437547608159715461),(1157,9335137992517187502225),(1158,1612349146651205670),(1159,13577375657532561612848),(1161,66497856797758229383905413),(1162,1612345298226176038),(1164,1139531664621265005),(1166,125355601207437),(1167,136354475475031),(1168,1540287703248683030),(1170,119860593524800),(1171,8892407130847169839230),(1172,32039855025575894637199399),(1173,125908712800453),(1174,1135032458006888515),(1175,14020097521898996146236),(1176,1720444884831576111),(1177,210015244132399),(1178,153941627314184),(1179,103366241058964),(1180,15238096099399221370967),(1182,940942028867029695485570416676),(1183,195720251220004),(1184,15033639008),(1185,1612345298024325127),(1186,123314344747334449559617602),(1187,3992252636027388420945029496366954374639050772),(1188,1657386790648406055),(1189,4686022496006085288016),(1190,25636626539),(1191,7748194937404771573581172024131628),(1192,115465033918169381509677135),(1193,1612345298225651719),(1194,120960709066900),(1195,120960708673605),(1196,1612415117617307735),(1197,1477224662940590105),(1198,202326246514768),(1199,14020088513049668231213),(1200,1477234009393643528),(1201,19949194611138482535448580),(1202,108312969494662),(1203,1603350193599430733),(1204,130307430326404),(1205,9297974246605583335548),(1206,1771072098453726330888),(1207,14094897809208564785231),(1208,69827176177724),(1209,27717001338),(1210,210015244632123),(1211,8892262985418631422092),(1212,12988048112296237645833),(1213,175930249584699),(1215,981902380337037398),(1216,21542985850),(1218,23690469501),(1219,572024227247906845),(1220,180333263233032),(1221,572025878663102524),(1222,8117535719683770228744),(1223,124809335308436),(1224,1002816059063739968965534875654),(1225,9335079445719279796381),(1226,193522435891229),(1227,815233455163998334),(1228,436893145997934600),(1229,99515802632220),(1230,1711436585126035547),(1231,209461327659056),(1232,446468079719961639672241948649216935002116),(1233,210015244755054),(1234,828761849185190045),(1235,508963389251969091),(1236,7424248318089935559899494610419758),(1237,23623114829),(1238,761188611106349120),(1239,23623114769),(1240,9335178533710866424028),(1241,9445872513900143747292),(1242,16710893632),(1243,563003285909954620),(1244,210015244656743),(1245,6936846554941240811728777253167108),(1246,68915560935102388437680260),(1247,120960977502356),(1248,8892375604550803300525),(1249,1153058409979633848),(1250,10134519934),(1251,1139547611097505976),(1252,1121526065091354820),(1253,911199133069738041490151178309),(1254,1121523316177813639),(1255,1121527164602982497),(1256,1153058409308528824),(1257,704536),(1258,572019280922140680),(1259,1603340847884836900),(1260,563012082338471996),(1261,1126026915805282482),(1262,4612194980714980483113),(1263,16710893635),(1264,136349105725449),(1265,12101528030948404568089),(1266,1603336997177827369),(1267,70126147164355531113824388),(1268,1031445275040972933),(1269,16710811672),(1270,136905304703000),(1271,1040453574143393927),(1272,9335137996365948010660),(1274,153933305790481),(1275,1139548157295960173),(1276,2150098845719558013830938960642052),(1277,2695489),(1278,13577312605486631624745),(1279,139104932995241),(1280,69826371133520),(1281,72845344589573134576918664),(1282,1477236207812550661),(1283,59489889650504704169129979344263888900),(1284,1139547611097530552),(1285,1040432680939102358),(1286,1139547611097522360),(1287,32040297616812779986280454),(1288,98967322140813),(1289,887308094182588581),(1290,1080990362929651776),(1291,8781695141205238923414),(1292,127008962560169),(1293,136901345706141),(1294,981897982155882520),(1295,131956831084608),(1296,14020088513049668362285),(1297,130857387729065),(1298,1720444885033427047),(1299,8412679160296561352741),(1300,1914091971422199856),(1301,53331011706888),(1302,193520556802065),(1303,8560329705974331129990),(1306,1134986279256858705),(1307,1253440),(1310,72846488539945770031890608),(1311,262470492037476332790507159556),(1312,8560118009301034123397),(1313,125906229338245),(1314,990907379897245829),(1315,2150190453584401461496005454520324),(1316,1333091880732491801),(1317,140754200338601),(1318,89471357796387604540751878),(1319,1139547611096154164),(1320,1477237308465479748),(1321,71335183677961894102401192),(1322,572019281996030039),(1325,508967237542486064),(1327,1711436585125773371),(1329,508963389251969046),(1332,11363649248705133256724),(1333,1044962122311188615),(1334,1333091880732368901),(1336,11363487112520941248532),(1337,123315119627687931564097602),(1338,7305658333200229924999),(1339,6003873049170070558240544252821510),(1340,9335178527112722399389),(1341,1477228511097069575),(1342,1085497268072390852),(1345,13577312604387119996969),(1346,1135026966690889852),(1347,1085493419445690537),(1348,1085493417432424617),(1349,108209708004949294739423255),(1350,114859316620739711664037924),(1351,14905446628856040955950),(1352,6198808639032118452264),(1353,12349513876),(1354,132503030800546),(1355,66497856784247430501793937),(1357,108209708004950944006864902),(1358,123155436830816),(1360,1080991469421740198),(1362,1121523315170943126),(1363,1477231810236170308),(1364,16644235396),(1367,1117016417277452433),(1368,1261144246380077076),(1369,9445872502353861820573),(1370,12349440150),(1373,1261055726097432583),(1374,9187518997880366186646),(1375,2150158273491163044391430960373764),(1377,3579082725450198777904),(1378,3209972179398599802899),(1379,7342632901535245418628),(1380,138548599619708),(1381,292766962805800968),(1382,92919806836869),(1383,1044936280432255139),(1384,1477219165248200709),(1386,9445872508950931587229),(1388,508967238280945744),(1389,77380439942792452984569952),(1390,8117414157133615865989),(1392,626473226597592430477972045996),(1394,571992890830921748),(1395,71335183677961894102442152),(1396,15348082927576656674823),(1397,153933305774097),(1400,436893147071717396),(1401,508960086958481428),(1402,13577871053489693007913),(1403,2398346971950914674708),(1404,8855482117502896095438),(1405,140754200354985),(1406,34155733378734739530481672),(1407,11363464594523139973161),(1408,15680241428790008881193),(1409,11363433067675876753413),(1410,136904499298400),(1412,123616834497173789994262572),(1415,124809201172684),(1416,1153060608063275196),(1418,1153060609002324125),(1420,136901278040116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728679,get4 s2728679 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728679 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc2c284fb02e1 0x8fc1c0870e82e3 0x15bc2dd827110b6 0x8cc3ba81e103de) (w 0x1b34003865b00ca 0x1d1402a80bd012e 0x1a0f7c09706e6 0xac61ee826186e6)) (q (w 0xc5602a8261012d 0x174282850905e9 0x23dc119844900ae 0x1e3c3d283010bde) (w 0x17042da85bb0ae6 0x174c3308325077a 0x1afc35b867f0d8e 0x8fc00d42f58d86))) (q (q (w 0x12921e7c1fb0d46 0x1c3c35183a506a6 0xf3c3528822874b 0x15415883a505ea) (w 0xb6616c86548563 0x7bc18a82330561 0xe920f7c097017a 0x1a4c00382331046)) (q (w 0x15404b81ef06e6 0xdcc04b41ef817a 0x8cc0fd886a8563 0xac4003864b00ca) (w 0x15435e873f03c2 0x1f8a17ac097017a 0x5340a343158962 0x1c543b0874d0cea)))) (q (q (q (w 0x19443581e103b2 0x194435414785b2 0x51c44c865b03c2 0x23dc0eb89f8828f) (w 0x15cc3c7826f04d6 0x15c02e85c10b6a 0x18fc1928449077a 0x1adc33f86c70cc2)) (q (w 0x7ec11981470d86 0x1542628007062a 0x7bc05e82f506e6 0x1e9404440bd812e) (w 0x16d414382890f1e 0x1941de89d50aae 0x1be419282b10c86 0x1ad437486f10dea))) (q (q (w 0x982044c0bd0dfe 0x22437741478d3a 0x15404b80bd028e 0x2be204bc36f0113) (w 0x11c0c18aa900a2 0x354109871b1622 0x1c1ce8359018a 0x136c177893680a3)) (q (w 0x144411839d11fa 0x1c20d86a90112 0x2ad2028c09700aa 0x15b429580fd01ae) (w 0x8fc12f81e104e2 0x194028870f0df6 0xe7402a80070cae 0x25c3b886c90112))))) (q (q (q (q (w 0x1a028c08906e2 0x25c02a83710d2e 0x208a028c0510112 0x78445540bd8d52) (w 0x13ec2b782be828f 0x24dc3228143031e 0x2ac407e80ab01b6 0x1d9438c80bd028e)) (q (w 0x1bec0f0865700ca 0x19da05ec0070d92 0x13b43b880bd1326 0x22404b80510ef2) (w 0x2241b88055000e 0x1d84192895c80a3 0x2f61b4872a80ab 0x1d920a6c0d51211))) (q (q (w 0x1e4c0d940bd817a 0x1b740d986f483df 0xac63e484e28427 0x1dba15fc46b0bf9) (w 0x1fbc49f42d989d2 0xbbe210814b0f56 0xbd61c6825b1065 0x211218ac42f0365)) (q (w 0x239445c43a5871a 0xffc116846b06c6 0xe407f43cf87fa 0x4fc0a084ac8893) (w 0x12961b7873088f3 0x63a26dc36f0d51 0x52c03288890396 0xc3e187848c8a7b)))) (q (q (q (w 0x174e1f081bf14a5 0x17f60ec82530ca5 0x2bfa303c4f709bd 0xe0c163460f84b2) (w 0x194e20383e28c8b 0x2a4a33ec29b0f19 0x290233fc0ff0156 0xbac51e4697952a)) (q (w 0x1ea449046998592 0x14a429387dd0f1e 0x279a34dc0b501f2 0xdcc354469d8822) (w 0x1a8e12782688d3f 0x28ba31ec69f0c79 0x1a7e0a0813d001e 0xf8235cc2e5154d))) (q (q (w 0xf92387c1410276 0x1d2e0a0813b0882 0x9ba3b5c7a51449 0x1dbe0f0888b13f6) (w 0x3c009800b0e35 0xa543b785928faf 0x4c1fe8403081e 0x50409e800f0016)) (q (w 0x139c35841418c7a 0x1ac20a0c14108aa 0x1e940a085b31372 0x2c00983bd0b6a) (w 0x5063548325001e 0x124c10e80d304cd 0x139e1b4869e8927 0x124a3b7c3690fad)))))) (q (q (q (q (q (w 0x4fc0d286830466 0x50434347d78276 0x1f9e1b4871a8283 0xe0c4ce47ef8b5e) (w 0x1e2c45d86848ffb 0x25b2342c1510fba 0xdbc349480583c2 0x69424941418282)) (q (w 0x4fe341813b027e 0x1c6a0d2c1e304e1 0x3c009800b0282 0x78e207832c8283) (w 0xd5a249c46d07f5 0x20b61c0838d1336 0x14da0f1c14103c5 0x29542cd483f86de))) (q (q (w 0x1f9c4bf81e30b66 0x50416b82cb05a2 0xb5c16582d1107e 0x272443f41e38282) (w 0x16fa41fc42f0862 0xd5c1b980ab15e6 0x12dc41f87970702 0x124c20380510b32)) (q (w 0x11c42cd8a550b66 0xa0413f827d0506 0x1f9c4bf81e30b26 0xb441b78537064a) (w 0x1c6c0a082d70596 0xf8c202845283c7 0xa440b388a5126e 0x58c38144538792)))) (q (q (q (w 0x1e5e3e780968b27 0x10a241fc0af09f9 0x21ae3ee8793118e 0x21fe3ee87931519) (w 0x22c6057814b1589 0x1d9c2bf80db0c59 0x298a45dc29b0576 0x1d7c1e288bb01e6)) (q (w 0x1cd41928031016e 0x1c841b983690cb6 0x13ac3a284c51132 0x281450344eb8dce) (w 0x17343c787ed0b0e 0x22ee14d83c50b8a 0x226a461c9c50459 0x15c316489b882e))) (q (q (w 0x1ac40d4462d80ba 0x23963738157118f 0x84410b86b1108d 0x12b425a88548423) (w 0x1bfc04483cb0ef6 0xd3c33d81a902c6 0x7ec119821b01a6 0xdbc3a286b107d2)) (q (w 0x230a10bc3690e6a 0x854107859b0306 0x86a107c0c501aa 0x1d7c107823303f6) (w 0xa5c3c6420f842e 0x85e15482be842b 0x4e60da81c10271 0x1b9c4728211041d))))) (q (q (q (q (w 0xf6c0b7420f8ef2 0x93c43f4211806a 0x155433d83a90ef6 0x90c40242bf8702) (w 0x211e127825687b7 0x19ec3bd88991565 0x1bfc2aa88a7108e 0x7044e4875f0536)) (q (w 0xd4c1aa816f02d2 0x50c35880ab0066 0x1cd41b787450402 0x1b3432d806506d2) (w 0x1dd4208813891cb 0x1a2c3bd88470486 0x1940a185550cf6 0x151a478c1bd0382))) (q (q (w 0x22644c782bf0ad6 0x23c425787e907be 0x50c4e4875f0536 0x196c03283690e6a) (w 0x15cc2ce44af8382 0x278c09385890c6e 0x41449348fd8cb6 0x23f43af8019020b)) (q (w 0x1d14262824f09ea 0xf6c44c48fd8dfe 0x155433d874511fa 0x23f632d80650dfe) (w 0x211c12181050ee9 0x1a2c478877b0032 0xa3408d811911fa 0xa141a8821107b2)))) (q (q (q (w 0x7040de81bf095e 0xdbc3a2820102d2 0x19ec47283690e6a 0x1940a186ff0aaa) (w 0x1672082c6cd0cb6 0xcc404e4211885a 0x84431b8127012a 0xd1c1ef8443001a)) (q (w 0x196c0328357131e 0x18da04ec4110522 0x15ac006859d0a66 0x27415f8397074e) (w 0x211c12782430eea 0x155433d8745098a 0x1dd204ec65b00ca 0xea403c806507b6))) (q (q (w 0xac017809d0ef6 0xdbc3a28201020a 0x1bfc2aa867b11ca 0x1b3432d80650286) (w 0xe9c299800c805f 0x18dc465809d872e 0x277412787750422 0x5bc3bd81bd0056)) (q (w 0x1d4c48e808902d6 0x1bfc2aa867b005e 0x1cd41b782010286 0x1b3432d806506d2) (w 0xc2c04d402f91ca 0xbc3bc40898146 0xc9c11d859c805f 0x5ae0f086a2820b))))))) (q (q (q (q (q (q (w 0xbe3bc8373005d 0x230a0b7c3730ef1 0x1eda108c6b1159a 0x1dd43a28735078a) (w 0xdbc1b4875f0ea6 0x1c8457d8a4b0d56 0xc64468423b830a 0x8ee11d865a8487)) (q (w 0x1d7c4eb8475109d 0x156c3f68201000e 0x1cd413785610b96 0x50c23884f506d2) (w 0x1bfc42b83b70476 0x1d4c3bc802f02de 0xafe3ee856b041e 0x15ac15f85471131))) (q (q (w 0x5bc37f823b0fba 0xafe3bc820f005e 0x19ec0be84c30b35 0x82c0f9824d045a) (w 0x7cc10842098412 0x93c2cd820502fa 0x13ac33d877b0986 0x50c11b8209016a)) (q (w 0x1d4c4e281850402 0x8ec35882bf159a 0xbc0b786ff0cb6 0x231a0b7c779041e) (w 0x83c017816f02b6 0x15c01f80fc805f 0x1942a4888882df 0xe9c1cb800c8413)))) (q (q (q (w 0x846132811a841f 0x194a11dc2df0515 0x5cc3f942658792 0x98613086da857f) (w 0x271c16fc6e114aa 0xb7a185c6e50dce 0x1b9c185809713fe 0x2cc11242df8dca)) (q (w 0x21843c683bb063e 0x190433182f900ca 0xdcc1c083a900ee 0xa6c37084e90f9e) (w 0x1b9c36e86d114aa 0x98437280510d66 0x1de16f82370dca 0x1dc112c3690da9))) (q (q (w 0xd8c4738a1680ef 0x1de03b8b1884c3 0x1e9428984e10db1 0x216c2db85b50f26) (w 0xaf216fc077096e 0x26ec36c828900ba 0x1e94180881509c2 0x1b442da85b90f1e)) (q (w 0xe2419284b70dba 0xb7e03b82df0706 0x11f217cc3690dc5 0x110c53e41db83b6) (w 0x24d41ab43019256 0xf6607683648617 0xf6e02e80570a01 0xa9a10bc405042d))))) (q (q (q (q (w 0xee15a82bd0076 0x11843be87c5111d 0x44e1cb8112854f 0x27a15ac28f12a9) (w 0xb44aa409f8122 0xaf61488954805b 0x268a216c4b705e9 0x20fa23ac55b0f4a)) (q (w 0x6dc0d444af816e 0x192405a866a836f 0x73a270c6d50987 0x254c15341cf87d2) (w 0x1df41b082890682 0x203c2ea896707aa 0xf1430986150f16 0x2b421eac4890536))) (q (q (w 0xfc1a082a70512 0x1df4427836112ce 0x1e2c14d83d5122a 0x175440a880f0c26) (w 0x256401fc3c50c2a 0x18542ea83f307d2 0xd6c24c8a8a854f 0xf563f6878f06c2)) (q (w 0x206147808105ed 0xf840e280c5043d 0x7ec1e481a902c6 0x134435244eb8026) (w 0x144e356813b0282 0x1a7c1e489c10351 0xf8c414827c8a93 0x60c13f81670ca7)))) (q (q (q (w 0x13ac1e483fd07f6 0x78c2d446a38d3e 0x1aae32981670b53 0x1aac0c188e707fd) (w 0x1a8c34f84eb0792 0x11fc434871a8d47 0x15262a486a28d5b 0x9fc1ef86ad07f5)) (q (w 0x194c355816712ca 0x1aa20b3c3c909d6 0x1c3c1fe847f10d2 0x59c09e81410d4a) (w 0xab453541678792 0xf242a4816709d7 0x5060a086a482cf 0x1c7a2a4c80b1491))) (q (q (w 0x384563465390ea 0x3860fd8a430462 0x6a213fc0e704fd 0x101c3b846a382c6) (w 0xae2352c167080a 0x1b24032826913f6 0x78436442698cae 0x7141f2828504d2)) (q (w 0xf2411f81a902c6 0x38414a8409080e 0x59c202814107ea 0x50435141c58d4a) (w 0x3fa134c167080a 0x51e10f80ab028e 0x195c364806504d2 0x102420381fb038a)))))) (q (q (q (q (q (w 0x10140a083f501c2 0x101c37d86a502ce 0x97c10f40e182ce 0x5040d441c582c6) (w 0xaba134c167080a 0x142c1be8269038a 0xf242ae80c503f6 0xb4c23643f581ce)) (q (w 0x58c227450b855e 0x113e1e4828d04d2 0x7ec2c98823028d 0x10143b880650282) (w 0x59c20384090d92 0x12dc3f284e2828f 0x1de40f081470eee 0x102437d86c90ee2))) (q (q (w 0x60c2018455080a 0x59c20380e10792 0x3860b384070cae 0x8c4072c0e5120d) (w 0x9a2070c1fb01c2 0x3544528453089a 0xf2422780e10b52 0x3861fa8167080a)) (q (w 0x21ba0a3c92b07bd 0x1f74214416783be 0x1c5c1d1850084d3 0x29144cb835687eb) (w 0xe0c2ff44038dce 0x113e4d583bb077a 0xe4e1c9839b0c21 0x117a229c74b0281)))) (q (q (q (w 0xbc434c445f8842 0x90e14b824285e3 0x2b12271c2790cd1 0xb840994593815e) (w 0xb86032862c8267 0x284410881bd0235 0x84e20f82128bff 0x20c40fc85f7058d)) (q (w 0x6840d980db01b2 0x20c4163841f084a 0x7e600685a88343 0x1e9a212ca7309c9) (w 0x2a1c0d445f784b6 0x8ec15c462d8952 0x3a4483423b8576 0x1a6647c823a8cd3))) (q (q (w 0x124a351c2331525 0x1bc56446a59172 0xf3e0bf83ce8d57 0x149c29885c10269) (w 0x1b961b987768d5b 0x21c2387c1fb0459 0x22d407f474b80ca 0x267c52f47a781f2)) (q (w 0xa5c4b047b7848a 0x23844c482648f8b 0x63452481730286 0x1f960328815104a) (w 0x3fc43680b312c5 0x1b5c36886dd0746 0x253a059c06506de 0x1e944598a2112a2))))) (q (q (q (q (w 0x16d42b987930f1e 0xe8e25b85c10b6e 0x253c3e888170c35 0x7644cf8a208fe7) (w 0x1f24459480b84a6 0xbec3f988178f0e 0x1b741fc83830746 0x12dc405879b0da2)) (q (w 0x1dc367836f0dae 0x20fe3e4878687f3 0x15a42b885bd0269 0xe9612a83a4826b) (w 0x211e12a838d1585 0x20862db84951041 0x11544fe87e50bd9 0x1f960f08325139e))) (q (q (w 0xdbc36b82df1099 0x840bd818685bf 0x15043d3881712f6 0x134c55e40018002) (w 0x26ec1ed80010d66 0xc64163858b111e 0x203c2de88f7077a 0xe242b985310a9a)) (q (w 0x186c30a86190706 0x6422a89a30f66 0x12dc16f86e10816 0x1b7434186d50dce) (w 0x1b5c32080770da2 0xda41f486cf06de 0x1b5416f86e68003 0x861b9864106d2)))) (q (q (q (w 0x7b414487070329 0x223c311880f09c6 0x1e6c2e283270c2a 0x212c09b87870f62) (w 0x35c3738243096e 0x1a0c11b817f157a 0xdbc36b86d10dba 0x4de36a840b00ee)) (q (w 0x5ee18c82971035 0x1e6c1a081878fe6 0x12dc1fc88171016 0x1b5c03b86d10dba) (w 0x1b9c03286cf06de 0x1b6432081370d66 0x841b486d50dc2 0xdcc00083c30792))) (q (q (w 0x1b5401f87868003 0x1dc36886dd05f2 0x8636c80010db6 0xfe18c8299112d) (w 0x16ec09bc85b039d 0xbe62bf85850fda 0x281402b88bb02a5 0x1b4417c89e30572)) (q (w 0xdbc36b803f078a 0xc7c21c841c82a7 0xb1c29c815285f3 0x1b4436e803f05f2) (w 0x1b5c03b830d078a 0xb842da403f86de 0xf1418c83bb1032 0x175c2da813682a7)))))))) (q (q (q (q (q (q (q (w 0x19f209bc5a30f1e 0x20c409b86a707b6 0xa240a982c7111e 0x1b74186803f050e) (w 0xfe1b786d70da2 0x2a6a09bc4330a11 0x168c29885d70166 0x4dc00286a70b4e)) (q (w 0x1b741c482c70a82 0x1b5c01f83830da2 0x73a002c07706de 0x23a42bf84310fda) (w 0x1402e8a050512 0xe241c183c50da2 0xdbc36b8077007e 0xc644308780800b))) (q (q (w 0xda436a865f000a 0x1b5c1b986410da2 0x1b6c36c83c506de 0x278a002c0210002) (w 0x15fc05980ff0046 0xc643e380650a4e 0x1acc032881b063e 0x861b786d70c82)) (q (w 0xe342f280a90cc5 0x8b414883f702fa 0x1a0c0d4862d1512 0x1dc25b836f0dae) (w 0x7b441e4023846e 0x179419381610c46 0x35c07480e711a2 0x10441b786d70046)))) (q (q (q (w 0xb7c3708021046e 0xdcc320865f0dce 0x89400280010db6 0x1604188848003) (w 0xef2010c05f0755 0xb8c26440238632 0x76a01fc3890772 0xe242a7405f886e)) (q (w 0x2ce3cf84dc80ef 0x2032000c0010dc5 0x3144b54153896e 0x76e1b48732839f) (w 0x2492112c3730c99 0xa9c3c342918602 0x26f405f85a8854f 0x34406185a8817f))) (q (q (w 0xb861b4872e85bf 0x2b9a171c0af0ac9 0x7dc24f42f98902 0xeae30f8000861b) (w 0x170a1fcc6e50cb1 0x26ac2ac441d818a 0x10ae1c4842a886f 0x8121e8c0b707a1)) (q (w 0x1854288880f0d12 0x1baa240c9a30c36 0x6422a83251396 0xc0a24fc4070792) (w 0x109453889751166 0xc7c3ee87a50ae2 0x14a4293852f0d5a 0x132603280ff15e2))))) (q (q (q (q (w 0x14e64598a8f04d5 0x1e942de89ab0849 0x14e42b48571026a 0x2dc05785050a12) (w 0xda439984330992 0x1154264c7690e3a 0x101c1e480190ef6 0x153e36580e10002)) (q (w 0x8dc1e7c62d079d 0x144c1b986590a9e 0xf3a289c3c9080e 0x8dc5258483159e) (w 0x151a1e7c3c9080e 0xf8401784b70562 0xf2400c845508fe 0xac60708001080e))) (q (q (w 0xd541a688730ab9 0x259417580e7009e 0xbe423583e10922 0xf2400c80e1079e) (w 0x11140d4404f880e 0x19aa027c04f08ff 0x50c01781190902 0x10bc1f086010ba6)) (q (w 0x12d41be885f10aa 0xd441a6892b13b6 0x13ac4e6829506aa 0x93c2358455009e) (w 0x101c1e48019079e 0x13e15880e10002 0x13e027847f1391 0x54c04d81270cd5)))) (q (q (q (w 0x13ac023804b0902 0x50c01782eb067a 0xf8424885d312ca 0x2384222829507be) (w 0x7cc0ff82230352 0xedc15889d1009e 0xbe4127846b08aa 0x101c1e48019079e)) (q (w 0x101c27380e10002 0x1f9435d404b8a26 0x81c0578154809f 0x54e1b986588137) (w 0x15720aac4d31549 0x27320f9c3c90a16 0x640f985a911ce 0x7ce02584070792))) (q (q (w 0xf2416483690d49 0x7cc004804b080e 0x12c20383c9106e 0x9840aa404b83e6) (w 0xf2411b817f1432 0x1cbc0278155880e 0x38402580070c92 0x12c16c837306d2)) (q (w 0x1a741aa8a968097 0x20bc300404f95ba 0x189446a804f047e 0x16f433289af072e) (w 0x184c30c82f50f26 0xa4434384551346 0x4203801908d6 0x1bfc16c86fd096e)))))) (q (q (q (q (q (w 0x641e780e10792 0x13e02584070792 0x185c40a85ef093d 0x268c37f41f38c2a) (w 0x55435a806503e6 0x101c1e4801908aa 0x3c400386fd0df2 0x12c466888101c2)) (q (w 0x24352404b809e 0x207c0e081690592 0x101c1e489c904ca 0x1c9400384f4809f) (w 0xd3415789da83e7 0x88c45e804f05a6 0xfa41b784f515b6 0x60c1fd80e1079a))) (q (q (w 0x13e1e4840707fa 0x207c285834d0959 0xffc24982230592 0xdbc27a8adb11ce) (w 0xf241e683e9009e 0x13e0258369080e 0x1c111c36f0e49 0x3841b4804f06e6)) (q (w 0x1c4c3e7404f8096 0x101c1e484e90882 0x17fc08e811884c3 0x174c0a185550cda) (w 0x6a422283e10c02 0x194349835506a2 0x1bbc32583c90d7a 0x4203837304c2)))) (q (q (q (w 0x84208cc36f01c2 0x16743158127013a 0x1554306866d0ae6 0x2844019802b0366) (w 0x1a7421784450286 0x19408c89c904ca 0x192c3a2824f096e 0xdcc1b786bd0dde)) (q (w 0x1ffc1e480e10002 0xae025804f04c2 0xac51183cf02a9 0x1bb452d872e8057) (w 0x12e27a81f3000e 0x8641a981b515c1 0x50427a804b0b56 0x5040db836f03a2))) (q (q (w 0xb2422a8691046e 0x191c25484a108da 0xda4207802b11ce 0x66c022808a8097) (w 0x5fc0a0804b1482 0x239c32384a91416 0x282c0718237081e 0x8dc47386470952)) (q (w 0x138445b404b881e 0x2d4194404f8c92 0x190c37c86650c4a 0x13d4003804e8117) (w 0x444000808b06de 0xa403780271146 0x89c0d48ac700a6 0x6dc0738121023e))))) (q (q (q (q (w 0xa54348814103a2 0x8dc1b180e301ae 0x290413f4027881e 0x5fc11b8141004e) (w 0x285c3ce804d081e 0x8dc0bf804b0fc2 0x21741b04027881e 0x12e12788448053)) (q (w 0x13605b80af026d 0x2dc34285810dd5 0x4c2027c05d0512 0x10c445408b9576) (w 0x15142c0888914ee 0x1f4204ec14b00ca 0xfd2088c9d50f9a 0x12e43cc411991ee))) (q (q (w 0x16d43c789ba823b 0xc9440d83bd052e 0x8e4321411f80ca 0x4c612983028243) (w 0x19a209bc1431039 0x22a0aac1fb0466 0x78457b408b83ae 0x2fc0648a92836b)) (q (w 0x7ec119865501ca 0x3264d28674817f 0x2fc36380030e7d 0x12dc42a80c8817f) (w 0x7ec119873f0282 0x25c3b986f90eea 0xe0c0c340bf817e 0x12dc4c588170f36)))) (q (q (q (w 0x1942fe87750193 0x52c3b08715049e 0x1cfc37c87730e9a 0x1b1c1b780bf0002) (w 0x27b40158027012e 0x13602687a6817f 0xb9a05fc0bf05c1 0x1f1429e8a490936)) (q (w 0x209438884290706 0x1f743c5886b102a 0x1940a5856b0ada 0x61e12780e58a8e) (w 0xef20f9c24f0035 0xc9403281710b76 0x27da0f9c1f30ea2 0xd5c23e823f0946))) (q (q (w 0xa142fa83a90e3e 0x42c05584e10ade 0x194402817115fa 0x1c5138727064a) (w 0x42e00081e103e6 0xe2426381110dfd 0x2743c986d30ffa 0x189c218824904b2)) (q (w 0x52c03280310dfa 0x1bc437a86e90dda 0x2fc01383e90216 0xac11980010472) (w 0x27740038658813b 0x27432681210c92 0x411c80bf0056 0x1f144d0409d8466))))))) (q (q (q (q (q (q (w 0x16242b985468223 0x2bc3ef80f482e3 0x5c408880d903ee 0x10c4027824f064a) (w 0x1f6207ac04b0706 0x170444e847d1612 0x14b429887930bde 0x90c44741718a52)) (q (w 0x7ce05780f307b6 0x15cc288808b04e1 0x3e441887d90b82 0x22e218804f049e) (w 0x14a40b887dd14d1 0xe0c07a81f30116 0x93c218804b13b2 0xc9401886cb0097))) (q (q (w 0x1afc31f86b50d76 0xac04e86c30d6e 0x411c80bf004e 0x274a045c3690466) (w 0xc000409d86b2 0x72c0218a0e81eb 0x1943b382090a2e 0x1bc2021c14b064a)) (q (w 0x8041b480f10216 0x5c60158027017e 0x161c49f87fd0221 0x15142a5878b0f26) (w 0x36c282853f149a 0xfa4376806501b2 0xac262892d06d2 0x52c218804f064a)))) (q (q (q (w 0x964021404f817e 0x24fa021c6270492 0x13c021895d0bd6 0x2fc192814b07d2) (w 0x80401886fc8087 0x5c402186ed01e2 0x8041b480f10216 0x10e0158027017e)) (q (w 0x1cca027c05113d5 0x54a085c6ed13ba 0x9c027888113ba 0x89402180bf0056) (w 0x1aea021c02b0086 0xc94025404f80a2 0xef43ca892e8097 0x1ad2088c3250d9a))) (q (q (w 0x1b0c1b9863f0096 0x13c36586bb0d6e 0x10c35f80bf06d2 0x1982021c0270056) (w 0x1b2c1d281110e46 0x7ec35d86bf00a2 0xe0c08f404b8d6a 0x155c3cc879b0512)) (q (w 0xc940328431096e 0x1bc437a86ff0dfa 0x21f400d404f8dd2 0x7ec027832515e2) (w 0x2c04321404f80a2 0xc9421883bd0b76 0x144027864d07f2 0x3140aa81e2809f))))) (q (q (q (q (w 0x13a088c1fb137a 0x274a027c04b06e6 0x4025804f0006 0xac04583690086) (w 0x24f2001c0bf004e 0x10e218878b0f26 0x10c12a89a50cd9 0x7840fd8a490a8a)) (q (w 0x1cdc08880d5026e 0xdcc325404b8d7a 0x1bbc0a0804b009f 0x12c04b87428097) (w 0x1bba025c3690e4a 0x12c00086bd13ba 0xc39b80bf004e 0x1c92045c36f0056))) (q (q (w 0x4463a1800706d2 0x2fc02583730116 0x9c1b780030056 0x44ee81108097) (w 0x12c11c82330dde 0x2fc00187370d7a 0xe015802706de 0x1443ff824f0b39)) (q (w 0x63c27d856f030a 0x1cdc0a581df00c6 0xf0c25786ae804f 0x283c1ff853b03ea) (w 0x21dc53d8295149a 0x62c0b9853d07d2 0x452025c14b00ca 0x22e07d88eb01b2)))) (q (q (q (w 0x22e4107898f07fd 0xdc2e1807f12ee 0x22c05580af022a 0x2a402582850512) (w 0x1cf40e88173024e 0x15142c08a490316 0x1cec38283e90a52 0x12e03287250296)) (q (w 0x14dc0f58095117d 0x49c03f80810422 0x6a40dc80a08103 0x170c0488047038e) (w 0xd1c21781270102 0x263c1ab81b30692 0xe0414284970156 0x21fc2fd84290416))) (q (q (w 0x1a4c02587dd0f26 0x9c315814b0402 0x93c20583730c96 0xc39b80510ffe) (w 0x61401583690e4a 0x14dc05589be808f 0xcdc1058381050a 0x1f7443f85fb0662)) (q (w 0x1554336804b008e 0x192c3ff8065049e 0x9c315837300a2 0xc20583690e4a) (w 0xac39b814b030a 0x1a5c54e40278dde 0x1a4c2058369157a 0x9c35e823702fe)))))) (q (q (q (q (q (w 0x283430240278006 0x35444881fb0466 0x43498a9d1142 0x1072023c003004e) (w 0x8cc549890701aa 0x9c000804703f6 0xe8c17d402786de 0x5ec05b8a3e808f)) (q (w 0x2061278ae48097 0x142416381350a8d 0x1e6c04080b7015e 0x262c1c18433096e) (w 0x171c3014081849e 0x2fe03089988117 0x1942fe88b3089d 0x1fe458a866a81f7))) (q (q (w 0x1c9c376864900ca 0x401580070d76 0x8e457d840b10d2 0x1092088c0031386) (w 0x1e942de85090ec6 0x150c2a580b70f16 0x164c524896d0a8a 0x1940bd84330296)) (q (w 0xc5c2578af0823f 0x744233848f0bc6 0x115400c83c3023e 0xfa4264843302f6) (w 0x1da438e800108e2 0x19401587510e66 0x1bf40a98afb0d96 0x102c34f88690222)))) (q (q (q (w 0x1dec013800306d2 0x102c1b4869f0222 0x15c42a341118006 0x5bc08a41378a5e) (w 0x151a0a0c0651112 0x4dc0a084fb0ade 0x19412b80af016e 0x1c0451386ed049e)) (q (w 0xac1f486bb0e4e 0x21a4000811115f6 0x27ac1b480030816 0x45432e897882e3) (w 0x2ba430485c90e16 0x13342a2859f0b6e 0x52c10583f310fe 0x7dc24e849b092e))) (q (q (w 0xc1208ac24f0852 0x1f140478455102a 0x140c0d180190632 0x16414e8519131e) (w 0xdfc05d82850876 0xfcc385884307a6 0x52c10580ab0e22 0x93c21481f70936)) (q (w 0xe0c1c683890702 0x19343288121022a 0x2bec11c863f0056 0x21a400089c302e2) (w 0x4441f480030816 0x74c4944059804e 0xdfc536888d0042 0x1e2c2a6858715d2))))) (q (q (q (q (w 0xe0c02c85cf0b9a 0x7dc08a8389071a 0xfa41058429093a 0x484127814b0ca2) (w 0x44420588690002 0x2bec31f802b0c9a 0x270c11c8171004e 0x1e1c32d40218006)) (q (w 0x8e4010855b0f4a 0x8608880031386 0x141202cc61309c9 0x154c3e880b70546) (w 0x1e4c388820b0426 0x1e6c1c180590fba 0x22c4419880b102e 0x40a584b7049e))) (q (q (w 0xb04023408f84ee 0x1c44214845f093a 0x1e6c21080590fba 0x52c04784811016) (w 0x93c4198383102e 0x268a023c001096e 0x162c3d785390f92 0x264429c408f902e)) (q (w 0x4d43568af1014a 0xe0c0478319042a 0x10cc38487490712 0x412780471066) (w 0x792023c065096e 0x292438889af12be 0x150c2ad85b50a7a 0x23e0a589730c06)))) (q (q (q (w 0xfa402386f10dea 0x8425b84710056 0x21a4000811102e2 0x296001840b004e) (w 0x1adc35f80810d69 0x8457d802b0d86 0x21a4000811102e2 0x294001840b004e)) (q (w 0x1d4c39080e4814b 0x5c457d802b0d9a 0x102c4348001049e 0xc05286ff0222) (w 0x12c4010c0270042 0x19941c683f6814b 0x7ec4d240bb896e 0x394047800081cb))) (q (q (w 0x1bd434384710176 0x9c27486fd096e 0xac00180210de2 0x39c4d6408f814a) (w 0x16d44d786251136 0xda455e86ed1272 0x8dc09180270d0e 0x2204001808f0d6a)) (q (w 0x16041e38140811f 0x2960a585290a8a 0x13ec2de856f01f5 0x279409b81410a96) (w 0x2943ee878b0e22 0x52c12b80af016e 0x1aec07a824f00ca 0xfa41b487270c92))))))))) (q (q (q (q (q (q (q (q (w 0x2f404780270056 0x3a434b832c814b 0x102c3478abd01ce 0xda40bf82370006) (w 0x2ec1b980a48177 0xc01084e903b6 0x18d4355889a814b 0x24e455e85b5135e)) (q (w 0xd6434f823702fe 0x84274840b014a 0x2a4a05dc0270006 0x842748155039e) (w 0x12bc42c40fb8006 0x117c2f181f50482 0x47c0ec81d308ce 0x132422a80190786))) (q (q (w 0x11c41f480fb0002 0x5ec21987690e3a 0x194047802b0ea2 0x102c0a980bb0d96) (w 0xc01084e9014a 0x6601084b1004e 0x20636180810d7d 0xc49c85690a8d)) (q (w 0x2ee00c80a5011e 0x11c05d86b70101 0xc238802b07d2 0x2941008019011e) (w 0xd7c3104047804e 0x10a41058289093a 0x153428885fb101e 0x52c30d86130c2a)))) (q (q (q (w 0xac1b9864d0f0e 0x215402380bb048e 0x64047824f096e 0x392023c027014a) (w 0xc20582330d3e 0x2a4c483899a8103 0x1d5c07b40bb83f6 0x138c1ed84990512)) (q (w 0x14c440788f706ba 0x223c272861b0c2a 0x2ec06b82430f62 0x19cc3cd80590f16) (w 0x12dc31c86670cde 0x8cc1b9808110aa 0x6425b80470002 0x9c01580a506b2))) (q (q (w 0x20fc2a34019811e 0xd4c1a78402808f 0x80440e815506aa 0x202cc019005e) (w 0xda439a8059030e 0x1d4c23888990e42 0x1bfc1b9865b0056 0x9c00180210032)) (q (w 0xbc54a8194804f 0x5fc258840b0d62 0x8400c80270d9a 0x12e441a40038006) (w 0xdbc02740198706 0x9e2de844e8043 0x6ca015c0cd0001 0x83426e404f9072))))) (q (q (q (q (w 0x13041ca834713b6 0x2061d4866a80b3 0x1b2a047c00d05b5 0x78443740a59522) (w 0x29605286b48177 0x33600a801103f1 0x2072c3270c61 0x10c2db40f781a6)) (q (w 0x23e008808e8087 0x223a07dc4651401 0x4562808111850e 0x14442e5860d009d) (w 0x13e12782050ac2 0x1aba08fc36f0e75 0x34415a412182a2 0x50641680008247))) (q (q (w 0xaf414781130d01 0x49c107807f12aa 0x556055895482a3 0xc320b8c29b07a9) (w 0x93c07b41878976 0x29635a84c5014a 0x9ac2b885bd1329 0x1ad405280d30cc2)) (q (w 0x1a8c00040a58002 0x743bf81a081a7 0x81c1058383093a 0x1e3c3ee87931192) (w 0x7612785690ad6 0x1ad436680470149 0x7f400040a58d96 0x6e64db87b88343)))) (q (q (q (w 0x1e320e3c2330001 0x3fa0e7c52303e6 0x10cc02581d3826e 0x6e41c481cf01b2) (w 0x12e127829b0622 0x12c079801d0a8d 0xc440dc8389039e 0x1adc1b9863f0536)) (q (w 0x93c00186c10d86 0xe0c419401d8d6a 0x74069404b8972 0xda435d80a50d96) (w 0x2963e38806803b 0x5c54282551249 0x34e12e8000802f 0x20abc1570001))) (q (q (w 0x87400041cf8432 0x78e10d800083b7 0x20f2c21f0001 0x33c00041f38442) (w 0x3160628000819f 0x206ac0d50001 0x8bc000415d82ba 0x7f6118800083f3)) (q (w 0x20fdc1fb0001 0x58c000415f82be 0x816100823c82c7 0x20b4c20102d1) (w 0x220c000420d84be 0x84e4548000841f 0x210aca930001 0x207400042199122)))))) (q (q (q (q (q (w 0x87643480008437 0x210fc8a30001 0x208c00042218c0a 0x89e4d28000844b) (w 0x203cc20100f1 0x286c000422f9076 0x8ce44f80008463 0x284a11cc3dd0001)) (q (w 0x1f2c000423d8402 0x94e3f18000848f 0x2018c2010061 0x19fc000425d8f82) (w 0x986100869c84bf 0x2003c201000d 0x804108426591f6 0x8463e980008403))) (q (q (w 0x2070c0e10001 0x53400041c5838a 0x9de3878000829b 0x213fc4870001) (w 0x39c2d7400180b2 0x184433405981d2 0x1044086890081cf 0x43605b8b0281d3)) (q (w 0x462098c2450261 0x15a42b6878f0a56 0xe14447826b0233 0x4d413542878716) (w 0x26ac4a74287850e 0x1ab43d285c10a36 0x22cc40985270a62 0xa4605682c4851f)))) (q (q (q (w 0x4641fa828f0ef1 0x46614887190eca 0x177a147c49510a9 0x132c39683890706) (w 0x223a151c4b7099a 0xac605b85011356 0x93c12680810e65 0x1a34432823a8103)) (q (w 0x1942ba8505053e 0x14e427f8548856b 0x95c05b80af056a 0x1e4c15142b580ca) (w 0xa8e2b4856b0f4a 0x13340d982e90879 0x9c30542c1849e 0x25ec18185e10582))) (q (q (w 0xad40a282a31166 0x1a32013c24f096e 0x2bc29089530956 0x4dc12b886d110e) (w 0x93c01380650296 0x1314380872b0216 0x1cc407889ea8217 0xa8e4f58730828b)) (q (w 0x116a15ac0810dd9 0x11040a342c183aa 0x23a162c3ad161e 0xf9a047c349068e) (w 0x23ba169c44502c6 0xb6626784cd08e6 0x142429684fb0d19 0x236c1ad42db809a))))) (q (q (q (q (w 0x1164150878f0fda 0xb860b181e48543 0xaea173c3690d91 0xe0442942f993f6) (w 0x13a410e87cf049a 0x14452a86c70822 0x7435d80030d82 0xb9c36686c90d6a)) (q (w 0x1b0217dc33f0d7a 0x1b24366800314aa 0xcfc35e82e70d76 0xc0c3cb86c68607) (w 0x19841d482e70d76 0xcfc35e801d05f6 0x295436342fb8d92 0xc36082fb09d2))) (q (q (w 0x7436682e70d76 0x76364833f0d7a 0x8940d481630425 0xbee27487ce85cf) (w 0x72e49881cb07dd 0x1d6a181c3b10781 0x111c2464305884e 0x234c2828538861b)) (q (w 0x54606881508653 0x1362123c2470039 0x104427483e10942 0x12ac4a1432d8882) (w 0xf1438085210d1a 0x2dc39380030e52 0x289c0328257015e 0x192420880f5030a)))) (q (q (q (w 0xcf61b78725028a 0x9a219fc0410a41 0x21b40ec8529148e 0x2dc19e82090a2e) (w 0x1ca4380872b04ae 0x3d451387270006 0x1c9403281850822 0x8260a2864906de)) (q (w 0x234c134c2e31111 0x173c298854d01fe 0x92c26f842f07a6 0xea4104823f0482) (w 0x289c03287f90cd6 0x104439380f5078a 0xc39487010e56 0x6141b7872509d2))) (q (q (w 0x3fa104c1450c92 0x173c298854d04d2 0x194345842f07a6 0x51432487010e56) (w 0xc39483c509d2 0x92c120823f0296 0x8f2120c24d0cd6 0xc19680e90272)) (q (w 0xad43f540e989d2 0x90405b88d30a52 0x192411f80e90e4e 0x51427481850412) (w 0x2dc02d825681d3 0x514286864880b7 0x1a3419440e981d2 0x4e62b985310a9a))))))) (q (q (q (q (q (q (w 0x275c142842f0611 0x289c09c85cf0c76 0x130c1d480790e4e 0x1c0439580ab015e) (w 0x61432480030e52 0x1e6074814509d2 0x289c22087a305f5 0x8240c280790286)) (q (w 0x1e62748209043a 0x1bb403c89ff0039 0x784192847a80f3 0x1ca400e80e988ae) (w 0x1e439786ed0006 0x28a429642098e6a 0x229c46b80ff07d6 0x88a11ec1e100ca))) (q (q (w 0x55c0d442098412 0x894104868f0426 0x176448642418d1e 0x6740b984150e4e) (w 0xc39484570326 0x14c4cc4173864a 0x18a40d481e702e6 0x8fc34783250b1a)) (q (w 0x8dc0a28649016a 0x1cbc34781a9037a 0x5cc420866a82e7 0x1cd410480790d1e) (w 0x5ce11186ed0482 0x6a2059c44d0165 0x1e8c05941bd8d1e 0x10540de844d02b6)))) (q (q (q (w 0x3e2059c20902e6 0x14c428887ed128e 0x224c2e085b503ae 0x252a0dec32510b6) (w 0xc9422b8ad91232 0xea426181bc83af 0x1c9c0eb83810102 0x115c380872b0166)) (q (w 0x1ca403c872f0e6a 0x90437681730006 0x1e611181450c92 0x72040c19d0039) (w 0xc9407240b382be 0x1ae035801c81cb 0x720afc4450919 0xdb413541738332))) (q (q (w 0x1dac2f441999166 0x115c192843108ee 0x6f615480cc833b 0x9f20ebc3c311c5) (w 0xdbc38d420989b6 0x16bc3b7827c8483 0x9a61b9871a8497 0x1f5a154c63d04f9)) (q (w 0x278c2c0878b0c76 0x9f414280030b66 0x1c6c154824b0b2a 0xad6125818500a2) (w 0x65c0f680610be1 0xaa409e896500a6 0xad400e85a9082e 0x26ba154c27d0d52))))) (q (q (q (q (w 0x16142f882e38b76 0xa6c17882b903da 0x16a420b82850526 0xc2d982b5003a) (w 0x170c154827d0d52 0x1f0a104c24b0412 0x4f45258237090a 0x82420883e104fa)) (q (w 0x4f64b282830b52 0x278c25a81ef0b01 0xda41a685af08f2 0x16cc31e82850d0e) (w 0x10bc4f885990006 0xa0c2d4841107c2 0x74104827d12ca 0x25944f887d7027a))) (q (q (w 0x9f410484110506 0x16ba09ec71b0b52 0x1f9c09e845300a2 0x27fc35441ef8b32) (w 0x7be2cc85a903de 0xb12104c9ff0b51 0x82402882fb0822 0x1844274823906de)) (q (w 0x7bc16582d105ae 0x25a028c5990b52 0x184402889ff04c2 0xb4409e82830b52) (w 0x16640f782cb05ae 0x3c401840518fde 0x16607680588063 0xc0a04bc2c90601)))) (q (q (q (w 0x107c2ee41ef825a 0x92e20f85de8413 0x4720e5c1cd0395 0x105c00e411d8706) (w 0x79e0f3801c839b 0x720f4c1e90039 0x55c00e415982b2 0x98620a801c82af)) (q (w 0x7213ec4130039 0x103400e42938812 0x8de11b801c8553 0x720f6c1ed0039) (w 0x1cc00e41918322 0x1c6038801c80e7 0x72037c06f0039 0x57400e406980d2))) (q (q (w 0x8d611a801c82bb 0x720fcc1f90039 0x5fc00e41818302 0x56e0ad801c82ff) (w 0x720b0c1610039 0x65400e417d82fa 0x64e0c9801c832b 0x720cdc19b0039)) (q (w 0x6140b6401d832e 0x5a60c2816882db 0x10620cbc1850835 0x61403a42b5830a) (w 0x6160c2820480eb 0xf7c1f181c102d1 0x81613e83e28383 0x89c0a080171315)))))) (q (q (q (q (q (w 0x144262813d03f6 0xb4416b82cb0502 0xf6c0e940178276 0x11841ab888f0156) (w 0x262c24083810712 0xa6c188824f0b26 0x165c2cd85af002e 0xdcc1b485b3143a)) (q (w 0x4f42b382730006 0xb2c140814300a2 0x170c09d82d105ae 0x21fc415820a802f) (w 0xe0424b850e8277 0xf9421784cf0996 0x4ee3c9813b0286 0x5060fd81fd04c9))) (q (q (w 0x13a0e0c4110381 0x5ec1638a470872 0x19418885fd0dbe 0x16c2c982db0536) (w 0x7042ca824f0296 0x16a42b382730383 0x1f9c2d78283027a 0x9a42df82410b86)) (q (w 0xc2d980510b2e 0x122c301831483fb 0x17c42a081ed07aa 0xc641938455058e) (w 0xf143c08489062e 0xe2400b82050b2a 0xc442cd84b71316 0x9cc0fe81cd0536)))) (q (q (q (w 0xa0c09e85a90ace 0x165c12782690b7e 0x16cc02882410b86 0x8dc3f385af0006) (w 0x9cc00185b30382 0xa0c09e85a90ace 0x9a42df87e70b5e 0x14412085c30b2e)) (q (w 0xabc25640178e36 0x71c09f828105ae 0x144262828303f6 0x72028c0170e36) (w 0x14200ec17f0552 0x11843d5413d82fa 0x7061b9864e827f 0xc9457a41fd8006))) (q (q (w 0x8163a087710c0e 0x48e16483990245 0x54008800d00a1 0x18cc0f68a3c801b) (w 0x82c2b1852f15d6 0x195c16486fb049e 0x2372008c0ab0666 0x1c0a00ac63313c2)) (q (w 0xa3417b808706de 0x1a62043c3350736 0x23640c78177004a 0xa6c40788250d4e) (w 0x1de2012c9e300ca 0x82e3b8875b121e 0x82a012c8150049 0x1dc40f080250bda))))) (q (q (q (q (w 0xf34043842f0886 0xdc432b86fb0e32 0xdbc1b387310eb6 0x15b40ef826e810f) (w 0x21c31981df004a 0xdc432b8719079a 0x1bec1b387310eb6 0x443bb408786de)) (q (w 0x263c0a180b31362 0x9f40a383e70942 0xdc416682c90886 0x21c1b7839b051a) (w 0x544fd81a48023 0x4426a40158c66 0xdbc1b387310eb6 0xb241498af88023))) (q (q (w 0xb3404b83670792 0xafc46c40878022 0x35c3ee88250276 0x1c7c329856b0ada) (w 0x6140188777049e 0x78432b80650792 0xd9c398808701c2 0x25c3b88371051a)) (q (w 0x461b782cd0022 0x1bea018c10d1375 0x23d2008c36f0022 0x21ec06b822d0952) (w 0x21e3d2878f02fe 0x20a204bc1ed0101 0x43614983c902c2 0x8ba09dc7db0335)))) (q (q (q (w 0x31402841618166 0x82e0e68a08830b 0x1a82117c0690fed 0x90600187390416) (w 0x652132c13b02e5 0x8dc1204195836e 0x10ec0a783d28483 0x53e12c843b1002)) (q (w 0x101410b8001028d 0x622084d10792 0xd920a3c307061d 0x5a20a3c1470626) (w 0xd040184035806a 0x5a018c77d093a 0x4f200bc06b00e2 0x5a035c13b02b2))) (q (q (w 0x55c107407183fe 0x5f403481928277 0x5f40778276827b 0x83409d40ef83f2) (w 0x774163413b83f2 0x21404980cc82d3 0x332049c09f0142 0x24e0498335065e)) (q (w 0x14204fc0950019 0x2e009800b001e 0x3e11581b70325 0x2240e482ed0675) (w 0x192a009c0830146 0x3ac53a40cd9282 0x3ae156818100d2 0x33e067891303c9)))))))) (q (q (q (q (q (q (w 0x62069c0d305c1 0x252450789290492 0x6614e829b064a 0x68c13d818709f1) (w 0x7540a4828b0aee 0x642c188d90316 0xa6c192805f00ca 0x93c2af4019853a)) (q (w 0x1943e2803080bf 0x1a403785a88303 0x144042822e830f 0x5460938151001a) (w 0x62e0cf824b1139 0x282065c0cb04d1 0x27e0938a03013e 0x280c04f83310019))) (q (q (w 0x140d4409f83da 0x2c0938331012a 0x183c2148208800b 0x15cc28881ac833f) (w 0x27e093809e8347 0x6b618c84611401 0x176c30d896f05f9 0x14ac22441c98b82)) (q (w 0x4240fb856d01be 0x6b4292885904d6 0x3ec1b640bd817a 0xef42e0857304d6) (w 0x15641c883190b62 0x54206fc7190eca 0x1605481ed000a 0x18cc4f083271319)))) (q (q (q (w 0xddc084c00501f7 0xb8a0a8c36b0cae 0x1431985070b0a 0xb941b586570696) (w 0x41c262815101be 0x1e8206fc3810ef2 0xe440e4857d0ae6 0x205435c41518ab2)) (q (w 0x11dc1ec85ed052a 0x54416e82e9076a 0x1d94083875b08ae 0x54619283450e32) (w 0x3ea0dec1bd07b1 0xe04091805101d6 0x6f2091c36b0cae 0xd2c0548123076a))) (q (q (w 0x1dc41a284c502a2 0xb7a091c77901be 0xec142895501d6 0x15cc40a87a10af2) (w 0x252c2e085b90eb6 0xb0c25e83bd01f6 0xe041ac83250246 0x1dc41b586570eca)) (q (w 0xee1b4877901be 0xd644e980b50375 0x5a416740df8cee 0x223c0fb81f507b6) (w 0x1454053807c81d7 0x68c3d080f908a2 0x1742b985310a6a 0xef44cc85c100ae))))) (q (q (q (q (w 0xc9412680b50b1a 0xda401d80de80fb 0x2741d981088077 0xf140b783f081bf) (w 0x92c3f6852b0a02 0x2bc2b4856d111e 0x6b442f81ab016e 0x93c0d480bd0a8e)) (q (w 0xd9414a800b096e 0x1d6c04e80ed01be 0xd1438c876506b2 0x5544cc40df88e2) (w 0xc5c175833713c2 0x3b61da844b0922 0x3440ac802d0039 0x7a407689ef00a2))) (q (q (w 0xaa404e80a90352 0x13cc005834501be 0xe241db83810ef2 0x1ddc1c686770706) (w 0xa4c1f0401d8076 0x10c43a783c902b6 0x2c0d4885f085e 0xb44a5875a805b)) (q (w 0x93c1928779096e 0xec3bb801d0ee2 0x8dc13084b2803b 0x761b4801c805b) (w 0x1d3a01dc00b0351 0x5bc0288583057a 0x2ac0578521006e 0x14ac469886d01fe)))) (q (q (q (w 0x19438c8359104a 0x22cc0ec844e81a3 0x15b42dc897b04e2 0x1d9412780a901a2) (w 0xda433b809d0e32 0x37e1c0801d071a 0x2a41de80d10b71 0x1c643b285590632)) (q (w 0xe0400e80df0cee 0x15cc298832881db 0x149c3d287f08213 0xbfa091c0ab01fe) (w 0xc7c07641518016 0x544055812315e2 0x19dc3bb838101f6 0x7406f877900ca))) (q (q (w 0x2d40328aca81bf 0x7406f80ed849a 0x17bc102401d813a 0x6c1de823f0b76) (w 0x37e3b88325076e 0xf7a00ec3690039 0x26cc25089f1006a 0xd627484110882)) (q (w 0x61c02880330025 0xbfc08b822f0206 0x20c0f38263024e 0xbcc13540138016) (w 0x3ee1b387408067 0x14200ec369003a 0x4bc044809300fe 0x2140064089830e)))))) (q (q (q (q (w 0x4bc55780890146 0x1a40284085830e 0x24e19380be8113 0x2fe31d806511e5) (w 0x45e14c829f07a1 0x761b4801d0df5 0x48e18c87b50e59 0x182a097c0f10139)) (q (w 0x320aac8030d8a 0x22b2006c3a7072e 0x56631989e1064e 0x5a612482590aa1) (w 0x6a20b7c9770c21 0x61e00583a90026 0x61c3bb824f1091 0x1dc442d85b70f26))) (q (q (w 0x1de400e86fb0e82 0x15cc0c4867702b2 0x1bec3b8885b0b82 0x22520c3c01d0e82) (w 0x10602b80fd0082 0x10428287a10ef1 0x14c40c380b7015e 0x1dc442d85c10ae6)) (q (w 0x1d9438c87410df6 0x43a020c657003a 0x17429081f7014e 0x1e1407c80ff0072) (w 0xd6402bc0b5049a 0x19dc37d8719003a 0x12053c7410cae 0x93c4c540058696)))) (q (q (q (w 0x1407ec77701f3 0xada087c01d02b2 0x14c440a89f5067e 0x28b419385c10b72) (w 0xd64002863313c2 0x3f41d489570e32 0x43c05580b7015e 0x1de43a086fb003a)) (q (w 0x1632b8041014e 0x2a406885b90775 0x1de2020c01d0752 0x74020877701f2) (w 0x1d0432b80a70df6 0x862002c367000a 0x2c112401d8016 0x29e00582268083))) (q (q (w 0x29e2068c00b15a9 0x2c12e40fd8016 0x56600583aa821f 0xb9a0c3c00b036d) (w 0x2c00741898016 0x2e0058194801f 0x209a002c12f0009 0x65616081d502ea)) (q (w 0x6360ba81cb0319 0x482002c3690009 0x13ec2c141218512 0xa240d7852d148e) (w 0x95c4b680ff1182 0x2fe032814b017e 0x1bd43748665016a 0x347))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9335137995816192106548),(1,2040039),(2,1761333),(3,1139537709519003701),(5,8560140531697016143912),(6,14832746653),(7,6973698012363734712360),(8,15369773261),(9,626470203692711528907632943144),(10,74958713987345482345054233),(11,689131016530862120),(12,2556477959495976196167815344300163891120071148723715252249),(13,508960088569380905),(14,12684861492),(16,16710893592),(17,23623114831),(18,1042376646607885932362908114969),(19,1416267479901497170171933912579450063628345369),(20,436899747228860438),(21,10268876852),(22,140754200338472),(23,1351806),(24,465557455375871997211187723817059923337241),(25,617028887104397332),(26,626472924403035518565576253481),(29,172),(31,14021110831815758454861),(32,16980090932),(33,13023964328121550209060),(35,69827377504309),(36,16644251744),(37,68725987041340),(38,123622995624126565484666905),(39,37782916814576383022219300),(40,9798992004),(42,202326246514785),(43,240188176088352163792582582297),(44,10134519894),(45,2213848002167801323525),(47,37783433282878050243330084),(51,9150274191577006022788),(52,79723788034088),(53,70124486718681072291348520),(55,79723788017704),(56,806228455133192232),(57,84122371432488),(58,684622468900487209),(59,973058653721318497156032217154),(60,139104932773974),(62,21103786607843359704934488674389958681),(64,8560118009300698333224),(66,5030631860934592174129754219356200),(67,15238051037561605513256),(68,657605269384101928),(69,25569517693),(70,515044718533180521813973803150),(71,14161658060),(73,53327991832593),(75,72846340749784110129545256),(76,13023761630398553096200),(77,51177306242105847302383458256748224518),(78,1761304),(79,8892312514568165326888),(82,572013783363887164),(83,101167016419380),(84,1286291),(89,125905154768936),(93,11806479219254303727645),(94,1416237532560581074839557412869318633962283028),(95,262474421894895264584408702996),(98,10000425012),(100,1416267478904474746426018125508525269551751176),(101,84122639941766),(102,15033171992),(103,66497856856305024539598900),(104,1153060609002799261),(105,8449410521610939695156),(106,10000310324),(111,76473708756670718595833897),(112,15504023604),(114,131951059804241),(115,1261037034668236817),(116,4685981958111477899305),(117,1260136398395951854121500599447498674978103316),(118,292763115588919321),(119,118206560108584),(122,8412152194057900466201),(123,10537312308),(124,4686035998008135917621),(125,16644759648),(126,1139548160047939741),(130,3579082717203525869585),(132,8782545821619176133271723962417158),(133,291302810114312656897638604193703123034137),(134,127008962027560),(135,1153060609002799156),(136,119687567306504960343580738),(137,986376289861664908),(138,2150185509078721655943252760641540),(139,2150190460838805019495259122638869),(140,982999348172468244482850267161),(142,68726725288027),(143,16710983776),(144,3726683684793225478149),(145,572024229798355023),(151,1761433),(152,15089999660526313381934),(153,307041169708493862060008423452),(154,1445725305884565583),(155,154489772843061),(156,71946615462312156465110916461809049618),(157,139099831173160),(158,6789194542829217570856),(159,13208440770560342483014),(160,12617719860),(162,14362550358),(163,5192893616968319584908098972024982),(166,1031425481684066356),(167,4612235513113841410093),(168,1139531662541095057),(169,138555176222744),(170,38388006967742994066087965),(171,95118829191208),(172,1253428),(173,125905692565544),(174,90718635196456),(175,77380144857962414540718253),(176,1031425479670136872),(177,125905692565556),(178,26296719413551618670665736),(179,11806479192864413949969),(180,14610384314609596538926),(181,11806479219254303825961),(182,1026915284114505769),(183,614091105309879644986851598476),(184,1860148281226223656),(185,8560118003803140194344),(188,108209708004949294739423238),(189,53332153065480),(190,11208286248),(191,15503515688),(192,3813873930591564856648887709959100598134841369),(194,81922609938484),(195,1548465),(196,139104932896820),(197,63140865378312755687914631901024313397),(198,945894399795930544750801002504),(200,128105521225768),(201,6789194543930004275240),(202,4169428075403597389832),(203,1117024664621449257),(204,15090877862453650563113),(205,8560118009300832550952),(206,4686036006804967432289),(207,419248647505930095806747381927993737068585),(208,12013690932),(209,47151907449148472274788377),(210,1441214007528095761),(211,188023401308247),(214,69825901371471),(216,154489907372119),(217,14020088513050138124341),(218,4169256927622238248980),(220,4612122918174616764476),(224,136904633532440),(226,9335083923479846879284),(227,16711622708),(230,136905372803112),(231,846777896962129972),(233,4611978781541903007752),(235,1062975412785160229),(237,828760198978109492),(241,846777896961998900),(242,846774597487591476),(244,132503030833192),(246,132503030603816),(247,1153045214430617745),(248,436899745752383536),(249,846777896022474804),(252,12415565864),(253,1466420),(254,16710942744),(256,623988277066311086771828523061),(261,1139547611097137192),(264,103366442246196),(265,136901815468084),(266,12349243444),(269,136900204724276),(270,140754200363060),(271,828760199582089268),(272,9297987773348055253044),(273,136903559741526),(276,84930248876684236585934873),(280,136900204798004),(281,9445872508950931677236),(282,12416393256),(283,16711622696),(284,140754468184116),(285,12102523333613012975620),(286,34155954870277359087591444),(288,9335174020755993845800),(289,53332153065494),(291,125906698272808),(297,139100570230836),(303,1261109054223360008),(304,136904835899432),(306,1044936279760896040),(316,22951944259),(318,132506789388328),(319,11007107124),(323,172881056634404904272801227475779668123673),(325,1459221259950268420),(327,563003285305827357),(328,47830702170131),(329,128108608659496),(336,1860048775423909967),(337,14362001432),(338,8296352310013454361379438493581316),(339,4686036001307274960920),(340,132506789404712),(344,479135186863242091029519513687367696400390),(345,14906410421716554989597),(346,1080992019110461481),(355,15053020595190753755202),(361,8892375604548789968948),(362,508960088569380912),(364,7708202052238864384415947920293948),(367,131951932645510),(375,3948067158065498464297),(378,563017030140600349),(380,176476985540616),(386,1117019159948828759),(389,10331167588657244872712),(390,77380587593335930254631088),(392,563003285842878534),(401,123323420617485105863606301),(405,193521630584849),(445,360326454774497288),(455,262472305979671133941301526556),(457,136354543149262),(464,8301958157414907936913),(471,136354543165644),(479,193520556679197),(485,15436906723),(491,14611406631727425667101),(493,1787965337627672585),(502,1612349146651181143),(505,548888),(506,983009019209995691254937231378),(508,16912449560),(531,69826572509271),(532,11363649245956354228265),(533,2576175538225075449395465035399212),(534,572025878662783005),(537,5838675975),(539,7139715221655244070559828821950492),(543,108099036648620036),(559,33854018585804027250196524),(564,15089733919008555704326),(567,16040902862),(570,169883070341230),(580,572025879535607895),(594,15101247574),(599,14499438108649850052614),(619,72541157559089942221217816),(637,3481897),(638,1769950938648330244),(640,1787965337157812228),(641,14352044320389790793794),(642,1823994134176776196),(644,1842008532686258180),(648,3547445),(653,193520556793885),(655,3252503),(656,3173137230899041058820),(657,3210003713941840248852),(661,3449113),(663,3514649),(664,3547417),(665,623994625845600194305648066696),(668,14906410421716555046953),(678,3547433),(680,1783483730447679532),(683,53331683213320),(697,3547457),(706,3481929),(707,3514697),(709,14942340130748496445506),(711,4169428084752466501714),(712,15680227902597896912910),(713,391842307055493139),(718,1441187618913329169),(720,23019380861),(722,197369250111570),(726,75264524646590472950611992),(727,963850593599782998),(734,3514721),(739,27717001341),(744,14020088513050473963580),(746,3449191),(747,3481959),(759,3481969),(763,11363757328498918924313),(764,14906410425567597305909),(776,136354073264332),(782,88520953921552),(802,1010196854899879905402200621122),(837,1153060608666992797),(842,77380587593332631719485585),(845,31133049881308641494245398),(851,1540287703248216083),(879,31133566489221897969254408),(891,107599010140683813456879657),(907,1261030437598470149),(909,136349240836228),(926,10920927390935567114248),(933,436899744141484052),(947,360326454774513672),(958,188023401275474),(960,255045270354429102496128761881),(961,2892057),(963,25636626557),(964,25636626515),(965,3416421),(966,391851652166107144),(967,3383639),(968,2810185),(969,3416445),(973,563017030409396301),(976,122113314269304002955452469),(978,3383679),(980,11363568183911840456729),(982,3121473),(985,572024230268117084),(987,563009331411771440),(988,436899747228958790),(989,2892097),(990,21542740048),(991,2629941),(994,1477234009930588168),(995,227057674805335),(998,4686022496006420422697),(1000,262470492037476332793191841836),(1002,136905304703072),(1006,3416373),(1012,34155733387751285439406105),(1014,3383655),(1016,25636626523),(1018,4686036006805437022256),(1021,4686036006804967137328),(1023,138555176222816),(1028,25569009724),(1029,4612235513111626752041),(1031,3449175),(1032,3137879),(1034,3449161),(1035,572025876515250217),(1036,436899746759098376),(1037,53331683229704),(1040,1589839394113216572),(1048,15089828501747556081668),(1049,563017030140919868),(1055,21542985853),(1059,4612122911576070422557),(1060,1711437685778513980),(1064,23689961532),(1065,53332488495164),(1066,563017030140698653),(1067,16711139424),(1069,193521630584924),(1072,436893149018005529),(1073,14020088513050473668653),(1077,126035128835757662777286697),(1078,153934379556886),(1084,1724939137335443543),(1088,16710631448),(1091,1261037034399662085),(1093,12101573072442370629657),(1095,14610298737421724516418),(1097,4169459609949858037808),(1100,1157562001888608368),(1109,18858123312),(1111,9335097462319832473764),(1113,175926222905385),(1122,153935184863237),(1126,16710811712),(1127,391851653239873558),(1135,1044962122512515238),(1142,227056064061478),(1147,188022327025683),(1153,1080981565830127687),(1154,463924093772234760),(1157,9335137992517187502225),(1162,1612345298226176038),(1167,136354475475031),(1175,14020097521898996146236),(1177,210015244132399),(1186,123314344747334449559617602),(1190,25636626539),(1191,7748194937404771573581172024131628),(1193,1612345298225651719),(1197,1477224662940590105),(1204,130307430326404),(1208,69827176177724),(1216,21542985850),(1218,23690469501),(1219,572024227247906845),(1221,572025878663102524),(1226,193522435891229),(1233,210015244755054),(1235,508963389251969091),(1236,7424248318089935559899494610419758),(1237,23623114829),(1239,23623114769),(1242,16710893632),(1260,563012082338471996),(1262,4612194980714980483113),(1263,16710893635),(1265,12101528030948404568089),(1268,1031445275040972933),(1269,16710811672),(1270,136905304703000),(1278,13577312605486631624745),(1281,72845344589573134576918664),(1282,1477236207812550661),(1290,1080990362929651776),(1295,131956831084608),(1301,53331011706888),(1306,1134986279256858705),(1307,1253440),(1315,2150190453584401461496005454520324),(1318,89471357796387604540751878),(1319,1139547611096154164),(1320,1477237308465479748),(1322,572019281996030039),(1329,508963389251969046),(1345,13577312604387119996969),(1351,14905446628856040955950),(1358,123155436830816),(1360,1080991469421740198),(1364,16644235396),(1375,2150158273491163044391430960373764),(1381,292766962805800968),(1401,508960086958481428),(1410,136904499298400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728679 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3e63af80f90eb9 0x1cc20d4c3b706e9 0x6be00281ab860a 0x184406181030741) (w 0x1c0d54085810a 0x1de400287310eee 0x2d407585f68187 0x1efc3d040eb849e)) (q (w 0x3ae2c5838f01d6 0x3ac19287bd0f41 0x22c0d940eb8b16 0x1842045c4b705d2) (w 0x237c38d82ab0022 0x40e0bf810d0526 0x7bc04281910801 0x268c319829508aa))) (q (q (w 0x1e9404381a506b6 0x183430185730f1e 0x5fc081874f125e 0x2a426284f10ee2) (w 0x20fc0b540858ef2 0xde43a08677010a 0x3ac1bb8383070e 0xe043b287190116)) (q (w 0x195c0028731049e 0x1de437d80c3035e 0x256c04d40858ee2 0xd841ad803d093a) (w 0x1c6414b831b0b22 0x218c2e880050e62 0x185c3c9880f102a 0x11d44d186130c2a)))) (q (q (q (w 0x93c25b808508ba 0x1dc432b86fb0186 0x942f6403d8ef2 0xc12042c1e113fa) (w 0x1dc43bc8777000e 0x2122045c0050e62 0xf43bc824f1012 0xdd201ec6fb0116)) (q (w 0x11a4291408b800a 0x26e2198243058e 0xc8c29f81710b69 0xdec02e88310a0a) (w 0x2d434d80db01b2 0x30e14d87e9064a 0x16142e0803f0301 0x14c43ee87930f1e))) (q (q (w 0x3ae29485270a5a 0x1f743c787a90ef9 0x16d2081c5290a4e 0x3fc1ed83d70f8e) (w 0x1a6c06c80b50206 0x17409b88868207 0xe24163809b1062 0x93c25b898b0246)) (q (w 0x4361c4809a80bb 0x4cc16384690e95 0x4242d34133863e 0x206c06c8133034e) (w 0x5ec14d84330f1a 0xc341d7410980ca 0x7bc0f6890b08de 0x8a407386330672))))) (q (q (q (q (w 0xe7432b86fb0cee 0xa6c01e808b09da 0x1cc43bb80070eb6 0x13b41ce80d1000a) (w 0x39e3bb803d0116 0x1439881650ced 0x19406886570df6 0x13b43ad829b01ce)) (q (w 0x1cc43bb8007073a 0x22c32b8005007a 0x1e3bc86fb008e 0x40201ec38d02a9) (w 0x67a045c0c701c6 0x156c2da84cb007e 0x5c08040e78c06 0xee4410858e802f))) (q (q (w 0x117c3d94133864a 0x21e11a8086826f 0x9341de85b50036 0x1cc045401b864a) (w 0x16d419586330c3a 0x29543ad8235010e 0x37a043c6770e62 0x2604137408b8752)) (q (w 0x1dda06fc4b703c2 0x19dc04380df0116 0x1dc452a875b0036 0x1cc43bc86fb000e) (w 0x1c4132401b800a 0x8d4154817f045a 0x24406080ca80e3 0x4ac03980a10202)))) (q (q (q (w 0xef40e88633062e 0x15a42da826d135e 0x1c43ad87790f8e 0x1cc437d824d01c6) (w 0x1c11a801b000a 0x494054801680e3 0x1c063823501c6 0x241200bc0710cee)) (q (w 0x292038c063064e 0x8c1634073849a 0x16d40cc83bf0a36 0x1eec2ce40878ad2) (w 0x2c406e408b935e 0xd7424b829d040e 0x1e2427287dd06b6 0xf5c28f826b0ad6))) (q (q (w 0x21c3d2878f049a 0x1d9438c824d10a2 0x1cc43bc800701e2 0x28637d8017000a) (w 0x32033c06d00cd 0x280c0b7400d8a66 0x31c089820103d6 0xea40a8406d800e)) (q (w 0xedc006806c8163 0x34041803a801b 0x31c05480670162 0x1c04586330c3a) (w 0x19dc37d80170036 0x77c04c400d8142 0x1ec0318327135e 0x4940a8811b0c66)))))) (q (q (q (q (q (w 0x31c1d4823f002e 0x1bec006824f0eee 0x3600380a10cee 0x5e1c6828f0f71) (w 0x1e0068049000d 0x1d74006ca550ef5 0x6e00187330ee6 0x19d43388a550cf5)) (q (w 0x18dc52a862a8093 0x18e31486310c5e 0x1d1439c84270e49 0xf433540678e7e) (w 0x1ce201ec72f0e6a 0x135c327406d884e 0x1f41c5885280f7 0xc38687550eb2))) (q (q (w 0x1d84081407d849a 0x1ec03e8a550e2a 0x1bfa03dc003142a 0x1c843b687750186) (w 0x12403d865b0ebe 0x1c00280790006 0x9340da824080f7 0x1cfc33680b50dde)) (q (w 0x1403c807b019a 0x4cc3ba407b800e 0x96c1c6842d0ebe 0xc002803d0092) (w 0x1c002801b000e 0xc002806700f6 0xf60038373000e 0x16a033c3c50f01)))) (q (q (q (w 0xdcc32d405b8292 0xf41b7800680f7 0x1e603c8732807b 0x287a03ec0030de5) (w 0x1c03c80838006 0x2314282408b800a 0x14c43c787a111ee 0xef42e085b50ae6)) (q (w 0x1c343af83250866 0x70404cc0030eaa 0x109c050c0030e72 0x1c03380788163) (w 0x542033c325000a 0x5cc031817d05be 0x18e1d4805300c2 0x162428285730bf1))) (q (q (w 0xaec05b80af01b6 0x984031837b0ece 0x1db401780670ea6 0x8dc05880030e42) (w 0x1e404580a10536 0xc94003803d000a 0x1400380790482 0x18c00687fe80c7)) (q (w 0x1400380790142 0x295403d400d8116 0xd0c00f84fc80c7 0x20543be853b14a2) (w 0x16d42dc878f02e2 0xa6c40d83bd0072 0x18c050401f864a 0x34066800700f2))))) (q (q (q (q (w 0x1fa2006c08b000a 0x1403c80990536 0x36045800d000e 0xe6001806d0e89) (w 0x1c0028079001a 0x18e0fe8006801b 0x18c52a807b000d 0x34066800700f2)) (q (w 0x10dc1dd400d800a 0x22bc25080fc80c7 0x19e130803b02b6 0x1e0407280130075) (w 0x1d64033874d078a 0xf41d487150006 0x1403c873f0ee6 0x422009c007001a))) (q (q (w 0x1d643b08715020e 0x1cfc04580130006 0x140038079001a 0x1c00689ed007a) (w 0x1bb2006c00706de 0x1f40034013800a 0x269c00f8a6280cf 0x1c009807d003f)) (q (w 0xb4393406d8dde 0x34262819d09ea 0x1400380030e52 0x1a016c0050e6a) (w 0x7c036802d0132 0xe4003401f805a 0x7e00f80050e4a 0x1be4188805d0ee9)))) (q (q (q (w 0x1d8438a800d1206 0x1cbc00380030eb2 0x7e00f873f000a 0x5a437b89d90515) (w 0x11a4280878b0af6 0x2dc057829f0b6e 0x2bcc2ab881b077a 0x1940ca872b0e02)) (q (w 0x1c0018729064a 0x2762016c00d000a 0x17bc52680190406 0x16dc2dd853b0a9a) (w 0xef42ab84af0b82 0x1c3457984331036 0x19419280030eaa 0xc200cc007001a))) (q (q (w 0x1544d3885b0712 0x1e3c15085f30b76 0x15fc2c385850a22 0x6414d888b0b12) (w 0x6600f802d001a 0x10d4288878f0061 0x2a0c2c4857f08b2 0x17b414d895b010a)) (q (w 0xb64ee81e1004a 0x63c4f181d707d9 0x168c2a685850bae 0x1df421784730b4e) (w 0x19425c83410366 0x12542d2403183c2 0xc41c784cd05b2 0x1824016831b0642))))))) (q (q (q (q (q (q (w 0x7844ee80250e6e 0x41c14d86ef049e 0xc39c873b0e0a 0xf400280190e4a) (w 0x6600f8007001a 0xb61c4831f1031 0x2414188804d1289 0xe2455f403180ca)) (q (w 0x16c0dc817b0f1a 0x19437c824f0096 0x1d8438a800d1206 0x1cbc00380030eb2) (w 0x7c00c873f000a 0x193c52a865a801b 0x33415180198006 0x340038373000a))) (q (q (w 0x36003800d13da 0x3200fc0250ad9 0x15a006c00706de 0x1e4380866b071a) (w 0x2f201cc005000e 0x20cc12783890706 0x9aa01ec4b7049e 0x27a025c32705f2)) (q (w 0x49c037807f0226 0xdc2d7804b0c52 0xb1c447846907b6 0x341c48383022e) (w 0x48c01c80a9049e 0xf405780ab096e 0xc39480790026 0x14380872b000e)))) (q (q (q (w 0x4c25b824f1066 0x88c003800500f2 0x1439a8005000e 0x3423880268073) (w 0xc394872b0e02 0x1400380790072 0xc394810b0026 0x1400380790072)) (q (w 0x88c00287350026 0x12ca009c005000e 0x13a437e4027846e 0x1c00681cd004e) (w 0xf60308a2a8073 0x1c00681cd004d 0x204035803a804f 0x1bc044404b83da))) (q (q (w 0x2a4312804b8096 0xa6c01e404d8cca 0x8dc02680030de6 0xbd4003800d039a) (w 0x1bbc00986ff096e 0xe6003836f0072 0x11a4079817b058d 0xa6c188805c807b)) (q (w 0x18d4054804a809b 0x69a025c6790126 0x9bc15889331022 0x2942b485b5151e) (w 0x2dc28287c7035a 0x40c0258433015e 0x1ffc3ae87690e3a 0x13a401c81cd0006))))) (q (q (q (q (w 0x8dc009800d004e 0x12e01c8047000e 0x1db4390810d0051 0x226414d8311049e) (w 0xe4277874508e2 0x9c001804b0ebe 0xa60098007001a 0x24c02980970c6d)) (q (w 0xe2401e802f03a6 0xc4401480db0372 0x1d7c3b6824f0536 0x12c44c87210e8a) (w 0xe401384ef046e 0x11c40038003039a 0x1ce2014c013001a 0xa1c3a5403986de))) (q (q (w 0x34201ec0b5049a 0x34274804b8752 0x1d54033803d0ce2 0xc00980290e1a) (w 0x4d429c4053800e 0x20c406c82c70a0a 0xe241c1805b0136 0x14c3ae80f9049e)) (q (w 0x1d5438680290866 0x19c00980070006 0xe600380030072 0xea434582630069) (w 0x34220800709d2 0xe0434a803480a7 0x1c43a583170c4a 0x14c33280b510c2)))) (q (q (q (w 0x4c14d80290822 0xd6003800d09d2 0xd4378804b0345 0xa4003800d09d2) (w 0x118401840358072 0x1bf425b848901d6 0xa401a86e90dea 0x26d401c80130536)) (q (w 0xf40844031800e 0x9e43c889e2806b 0x21e44a6403d84ea 0xd202ac4210846) (w 0xd601e8055009a 0xa4029836f0cd9 0xd40768b05000e 0x4c01480390062))) (q (q (w 0x4fc088404d800e 0x176c28089e3034e 0x5dc05b85890b4e 0x1b7c05f85930272) (w 0xa4032804d0296 0xc401c80130536 0xa6c2d08360809b 0x13402387fe80af)) (q (w 0xe40188035000e 0x1a023c0130052 0x47c023404d93be 0xa40188035009a) (w 0xc601c8013000e 0xc400380030ebd 0x140c1a082a4806b 0x1a9c11d85770af6)))))) (q (q (q (q (q (w 0xc7c18c878f0b0a 0x3fc1bd85270a5a 0x19405a80bf00b6 0xc437f40398536) (w 0xe61268038808f 0x233c418802d058d 0x1dec127831100b6 0x5ec01c867b00a6)) (q (w 0x194018876d0ea6 0xd414d8029008e 0x291c21440398026 0x1362a685110e7a) (w 0x16242ed87c51351 0x14142f38a8f009a 0x5d40bb80b70a12 0x1b7c17780bf0b26))) (q (q (w 0x11c401c814b078a 0x11c0328031001a 0x4c01a829b0052 0xa40098035007a) (w 0x4c01888568027 0x1c0fe8013800e 0x4c44080068053 0x13a400981528063)) (q (w 0x196a01ac00d000e 0xd41278373014a 0xc40148007004e 0x9e00280130546) (w 0x193c02980730c71 0x4c00282a30006 0x2e40904029800e 0x254c24e8343087e)))) (q (q (q (w 0x1e3c3f6835b06c2 0xa6c32883f3010e 0x193c1e280050546 0xd600980070006) (w 0x193401a804b0c71 0x1c00684e90052 0x1e944a740298026 0x17c21c855b0706)) (q (w 0x4c1f9804f0852 0xd60a584b7049e 0xd6c215886b0b3d 0x53c01a849d03ea) (w 0x4c15183f3078a 0x118c25b824f000a 0x15c151403588c2 0x17a01cc0050026))) (q (q (w 0x3740a4851d00ee 0x62a023c3f3087e 0x180c2da80e7007e 0xd0c023817711da) (w 0x3423881a706b6 0x118c25b824f07e6 0xa6c244803508c2 0xe400280130546)) (q (w 0x16841ad400d8b42 0xa432c800d093a 0xc32786510536 0xa8c0188027000e) (w 0x1c1b980050026 0x84009800700f6 0x162a002c0070026 0x1e1df851b0046))))) (q (q (q (q (w 0xaca006c3890c89 0x2943ad4007800e 0x8fc009c00501c2 0x1de400283730282) (w 0xdac51b8373028a 0x5840a681848043 0x140fd81f901de 0x600280008047)) (q (w 0xea013c3690eed 0x140fd80f701a6 0x9c0e2803a8053 0x1a018c00503f6) (w 0x13ec2b885c1031a 0x14bc29887ed0f4a 0xc2003c5270a5a 0x19dc00380ff0156))) (q (q (w 0x43bc875b0052 0x19438c8765004e 0x604e86fb0046 0x1bec07480e10eb5) (w 0x43bc80050ee2 0x61b480fb0046 0x8600080210351 0x1d041ce84ed021d)) (q (w 0x8600287770042 0x1cc400280e10609 0x1de401087710002 0xec1aa82d28043) (w 0x9e0e38411042a 0x400d80050042 0x193a000c0210ffe 0x1c37c403194aa)))) (q (q (q (w 0x71c129804904be 0xc213803d00aa 0x97a01ac00500ca 0xc940e383bd0f06) (w 0x19400180350eb2 0x6240104035800a 0x32000c0050002 0x3140ed40218262)) (q (w 0x6a201cc0050342 0x2a023c35901e2 0x2e002817d03f2 0x50411f80130ef1) (w 0x1437d812f0e62 0x61c09e40138cae 0x9f437d8771002a 0x8fc38d829b0016))) (q (q (w 0x91c01c814d0e62 0x7ec05981f90046 0x1400980e10eb6 0x8e0148676802b) (w 0x7ac0af814708dd 0x14070803b088a 0x35c14f8819062e 0x21b431980ad0a42)) (q (w 0x1c08280ff0e2e 0x13cc0118255071a 0x19438c8765098a 0xd14070875b002a) (w 0x1cc41b387410026 0x1dc43bc80050002 0x48c0108892800f 0xc9425b845705aa)))))))) (q (q (q (q (q (q (w 0x78419281950ef2 0x1c643b28001000e 0x3843ad801500ca 0x4c39883670e82) (w 0x4a003c6fb000a 0x59a010c007008e 0x1d200fc1df003e 0x28c1c9808f13d2)) (q (w 0x2340e18091012a 0xec0b181eb03ca 0x4c07881fb0022 0x46002812d0672) (w 0x44023c0ab1595 0x19dc12a801f0c66 0x1c6400083cd0052 0x1c009801500ca))) (q (q (w 0x843a080e10eb6 0x2ec0114011800a 0x1dc40f080250ada 0x1c6400083cd0022) (w 0x1c070875b002a 0x1e37d80050026 0x1a008c9851329 0x4c44b8401393d6)) (q (w 0xc440168463058e 0xa6c03284890246 0x3dc10a4015896e 0xe40058050803f) (w 0x7ec0a680b3048e 0x2e0028007038e 0x52010c005003d 0x1a011c03d00aa)))) (q (q (q (w 0x2a012c005004e 0x852005c00704c2 0x1ca4397823d0156 0x71c012800306d2) (w 0x14009800b000e 0x1952009c007119a 0xdcc01280130032 0x8c3ba4019800e)) (q (w 0x7a011c0030eb2 0x12400fc005038e 0x8c0f08325108e 0xc00580010032) (w 0x20c00380250026 0x4e00380250026 0xc32787fb0cb5 0x194455825e8033))) (q (q (w 0x71c3ea81e10032 0x1c1b98013004a 0x26d4002800b0002 0x73a000c0070026) (w 0x140ed4007800a 0x4e00281e28017 0x7ca00cc00503c9 0x1407b4023800a)) (q (w 0x9e00280c4804b 0x7ea014c00501a9 0x14109402d800a 0x12e0028214807b) (w 0x86a00ec0050039 0x1410e404d800a 0x14e002821e809f 0x10202ac0050441))))) (q (q (q (q (w 0x1407a4041800a 0x16e00280a680af 0x8ca02ec0050461 0x1411c405f800a) (w 0x19e0028a4e80c3 0x97a035c005021d 0x14108406d800a 0x1c6002815880df)) (q (w 0xaa039c00504fd 0x140e3402b800a 0x1de002815c80eb 0x55a03cc00503f1) (w 0x140a0407b800a 0x1fe002813a80fb 0x33a040c00501dd 0x1ffc3bb4005800a))) (q (q (w 0x9c01480508107 0xa403b800a810b 0x1fe03f803a8017 0x2c02880270095) (w 0x9e01680790102 0x4bc3a080570cad 0x9e3988001004e 0x14401480770045)) (q (w 0xda4013402380de 0x8b40be808480df 0x2c02c80778096 0x9e0138237005a) (w 0x9c0a280570c91 0x9e000806f0e4a 0xea02bc0010e9d 0xb411a802b00a6)))) (q (q (q (w 0x247c013402b8cae 0xae015805981e2 0x8dc0e683730b59 0x1a40cd406f93da) (w 0x8402a808502fa 0xf143c08a3503da 0x1d4438e875d005a 0x40e682370006)) (q (w 0x1a601382370416 0x1bc034807f0ee5 0xa9c32740698056 0x4001806f8c9a) (w 0x8dc010408186e6 0x19bc14d8016810f 0x5e200bc0010e8e 0x14fc30a80370baa))) (q (q (w 0x1542c58787010a 0xa6c09183c50622 0x215433386710ce6 0x21c01680170f36) (w 0x12dc26282370006 0xd840d38abe802f 0x16d4407803f140a 0x1f1c30a86030afe)) (q (w 0xa6c24484610f0e 0x1bc437486f50de6 0xc0138081002e 0x1a40158001096e) (w 0x195c020807c802f 0xfd4447402b87f2 0x7c201bc9ab00c6 0xfe0ec8251050e)))))) (q (q (q (q (q (w 0xda031c4bf130d 0x1e9429585bd0fe2 0x15a42b68571026a 0xa4403185511166) (w 0x1d9438c8119007e 0xfe02c802a806f 0x4da02cc0710cad 0x5ec1228131001a)) (q (w 0x205c03280150192 0x1c643b2874f1016 0x1bec0008027096e 0x3601f801700b2) (w 0x16d41dd838100d5 0x195432784e90f8e 0xc01383f906e6 0x6c4036403f801a))) (q (q (w 0xc3ae807500ca 0x12e03a804a80b3 0x5b44b8823f0079 0xd4c256805f096a) (w 0xb40258029069e 0x400183cb09d2 0x9c01f8059006a 0x1bf2014c00d002e)) (q (w 0x3401486f900ce 0x9c1b9806e8053 0x4014800d0006 0x19c43398014807f) (w 0x16c25b88550cce 0x9c01f802d00ea 0xa40068003002e 0x4400f8664802b)))) (q (q (q (w 0x360068029002a 0x19da008c07f0eed 0xac3bb8061006e 0x11c427b86fb0022) (w 0x19da008c027001a 0x2154016807900b6 0x5600884b70df6 0x1f4422e831d0fe9)) (q (w 0x1e6c08e880b0f6e 0x1c643b286fb03c2 0x5402b84310f9a 0x4600884b7001a) (w 0x40018a550e8d 0xc1b98030802b 0xd6403f801a802f 0x9c006801108e2))) (q (q (w 0xd6400b801b006a 0x440068471004e 0xef411f8042802f 0x17419280130286) (w 0x21540248025005a 0x11c411b8015143e 0x13a00ac4b70006 0x131427a8015056a)) (q (w 0x342388027002e 0x3600080110006 0x278c50281770229 0x1a9c0d38915027e) (w 0x14b43c787ed0b0a 0x19414d806d0a4e 0x33439b80750482 0xc39c873b0e0a))))) (q (q (q (q (w 0x343a180270e82 0xb403b40038002 0x340058a9d0023 0x1b200ac075005a) (w 0x5403285c70a4e 0xc066874100ea 0x361b38003801a 0xa00ac3710005)) (q (w 0x34252401786de 0x5432b400d8006 0xedc03f80828037 0x9433b401f8006) (w 0x4e11f82550026 0x8c042805304cd 0x2ac01981928047 0xec02a807b03d2))) (q (q (w 0x4c010802302fa 0x1e400f84c5005a 0x5b2009c6fb0036 0x46c0028019037e) (w 0x25c2002c001004a 0x1aa00dc255096e 0x8600184ed073a 0x4a41cf801d0009)) (q (w 0x6c01680058cee 0x1bec00980210eee 0x1dc4001836f0006 0x109c009c00306de) (w 0x25a4185400d801a 0x129c2b684dd0a56 0x104550826f0942 0x4c23880090306)))) (q (q (q (w 0x260008003073a 0x63c27d856f04dd 0x21402080190286 0x194006875b0012) (w 0x195c00f81e1032e 0xedc04186fb002a 0xb400984710006 0x2aa400840098002)) (q (w 0x3603c802d0016 0x95405d87ad125d 0x3400980090e9e 0xb437d80050002) (w 0x600b8003001a 0x11400740038ef2 0xb401c800700a2 0xbc008800b00f2))) (q (w 0x4001802d046e 0x13411f80468007 0x196c0328779007a 0x1bfc001800100e6) (w 0x1005e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  intro h16 h28 h36 h44 h47 h52 h58 h59 h64 h79 h91 h95 h106 h108 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u91 (R u79 Z1585 79) 91) 95)
  have u93 := (R u95 (R u91 (R u79 Z1591 79) 91) 95)
  have u87 := (R u95 (R u91 (R u79 Z1596 79) 91) 95)
  have u127 := (R u95 (R u91 (R u79 Z1598 79) 91) 95)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728679 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1288,(R Z2645 u123 123),Z3868⟩,⟨Z286,(R u101 (R u65 Z1703 65) 101),Z2889,Z3983⟩,⟨Z612,(R u37 Z1971 37),Z3322,Z4083⟩,⟨Z972,Z2329,Z3653,Z972⟩⟩,⟨⟨(R u1 Z43 1),(R Z1340 u122 122),(R u37 (R u21 Z2716 21) 37),Z3900⟩,⟨Z404,Z1782,(R u121 Z2939 121),Z4008⟩,⟨(R u95 (R u79 Z762 79) 95),(R u36 Z2023 36),Z3427,(R Z4101 u127 127)⟩,⟨(R u21 Z1057 21),Z2370,Z3719,(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1501,Z2790,Z3923⟩,⟨(R u106 Z489 106),(R u37 Z1878 37),(R u121 Z3137 121),Z4027⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z2076 57),Z3506,(R Z4138 u60 60)⟩,⟨(R u85 Z1109 85),Z2485,Z3764,(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1545,Z2823,Z3943⟩,⟨(R u91 Z541 91),(R u37 Z1907 37),(R (R (R Z3232 u47 47) u59 59) u64 64),Z4046⟩,⟨Z925,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3568,Z4154⟩,⟨Z1200,(R Z2589 u122 122),Z3817,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1312 u28 28) u58 58),Z2677,Z3876⟩,⟨Z290,(R u36 Z1728 36),Z2907,Z3991⟩,⟨Z677,(R u101 Z1987 101),Z3327,Z4087⟩,⟨(R (R Z1011 u28 28) u52 52),Z2343,Z3660,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z63 65),(R u95 (R u91 Z1378 91) 95),(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨Z455,Z1808,(R u121 Z2943 121),(R Z4012 u60 60)⟩,⟨(R u79 Z807 79),(R u36 Z2030 36),Z3433,Z4126⟩,⟨(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u93 93),(R u106 Z2374 106),Z3733,(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z118 65),Z1507,Z2794,Z3930⟩,⟨Z499,(R u101 Z1889 101),(R (R Z3179 u58 58) u64 64),(R Z4031 u60 60)⟩,⟨Z897,(R u121 (R u106 Z2100 106) 121),Z3512,Z4142⟩,⟨Z1128,(R u121 Z2516 121),Z3778,Z1128⟩⟩,⟨⟨Z173,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2830,Z3948⟩,⟨(R u91 (R u79 Z555 79) 91),(R u37 Z1913 37),Z3301,(R Z4065 u96 96)⟩,⟨Z930,(R u108 (R u106 Z2252 106) 108),Z3614,Z4158⟩,⟨Z1221,Z2594,Z3826,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1325,Z2684,Z3881⟩,⟨(R u79 Z331 79),(R u106 Z1758 106),Z2911,Z3999⟩,⟨Z718,(R u101 Z1997 101),Z3339,Z4092⟩,⟨Z1033,(R Z2354 u42 42),Z3666,Z1033⟩⟩,⟨⟨(R u65 Z68 65),(R u91 Z1423 91),Z2764,Z3914⟩,⟨Z465,(R u36 Z1819 36),(R u108 Z3097 108),(R Z4016 u127 127)⟩,⟨Z830,Z2047,Z3439,(R Z4130 u60 60)⟩,⟨(R u21 Z1080 21),(R u79 Z2417 79),Z3749,(R u21 Z1080 21)⟩⟩,⟨⟨Z139,Z1514,Z2802,Z3934⟩,⟨(R u106 Z503 106),(R u101 Z1894 101),Z3187,Z4036⟩,⟨Z903,(R u108 (R u106 Z2154 106) 108),Z3521,Z4146⟩,⟨Z1182,(R (R Z2562 u52 52) u58 58),Z3784,Z1182⟩⟩,⟨⟨Z181,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2859,Z3954⟩,⟨Z565,(R u101 Z1937 101),(R (R Z3312 u96 96) u127 127),(R Z4071 u96 96)⟩,⟨Z934,(R u108 (R u106 Z2262 106) 108),Z3618,(R Z4162 u60 60)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z2618 u52 52) u59 59),Z3830,(R (R Z1230 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨Z35,(R Z1336 u122 122),(R Z2696 u100 100),Z3885⟩,⟨(R Z379 u16 16),(R u36 Z1771 36),(R u57 Z2926 57),Z4003⟩,⟨Z722,(R u36 Z2016 36),Z3412,(R Z4097 u60 60)⟩,⟨Z1039,Z2365,Z3683,Z1039⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1430 91),Z2770,Z3918⟩,⟨Z476,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z3111 57),Z4021⟩,⟨(R u21 (R u1 Z849 1) 21),Z2057,Z3496,Z4134⟩,⟨(R u85 Z1105 85),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3760,(R u85 Z1105 85)⟩⟩,⟨⟨(R u36 Z151 36),Z1518,Z2812,Z3938⟩,⟨Z516,(R u101 Z1901 101),(R Z3206 u122 122),Z4042⟩,⟨Z921,Z2170,Z3560,Z4150⟩,⟨Z1193,Z2577,Z3791,Z1193⟩⟩,⟨⟨(R Z193 u100 100),(R u37 (R u1 Z1677 1) 37),(R (R Z2881 u52 52) u64 64),Z3959⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1958,Z3317,(R Z4075 u96 96)⟩,⟨(R Z957 u27 27),(R u37 Z2281 37),Z3639,(R (R Z4166 u60 60) u127 127)⟩,⟨(R Z1256 u27 27),Z2639,Z3835,(R Z1256 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1305,(R Z2646 u123 123),Z3873⟩,⟨Z287,(R u101 (R u65 Z1704 65) 101),Z2894,Z3984⟩,⟨(R u79 Z645 79),(R u37 Z1974 37),Z3323,Z4084⟩,⟨(R u91 Z982 91),Z2332,Z3654,(R u91 Z982 91)⟩⟩,⟨⟨(R u1 Z44 1),(R u91 Z1369 91),(R u37 (R u21 Z2719 21) 37),Z3901⟩,⟨Z405,Z1783,(R u121 Z2940 121),Z4009⟩,⟨(R u79 Z772 79),Z2025,Z3428,(R Z4102 u127 127)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2371,Z3721,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1503,Z2791,(R Z3925 u96 96)⟩,⟨(R u106 Z492 106),(R u37 Z1879 37),(R (R Z3155 u93 93) u127 127),Z4028⟩,⟨Z883,(R u57 Z2080 57),Z3508,Z4139⟩,⟨(R u85 Z1110 85),Z2488,Z3765,(R u85 Z1110 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1546,Z2824,Z3944⟩,⟨(R u91 (R u79 Z544 79) 91),(R u37 Z1908 37),(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z4047 u60 60)⟩,⟨Z927,(R u108 Z2205 108),Z3569,Z4155⟩,⟨Z1202,(R Z2591 u122 122),Z3820,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1314 u28 28) u58 58),Z2678,Z3878⟩,⟨Z293,(R Z1737 u42 42),Z2908,Z3992⟩,⟨Z690,(R u101 Z1988 101),Z3328,Z4088⟩,⟨(R (R Z1013 u28 28) u52 52),Z2344,Z3661,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z64 65),(R u95 (R u91 Z1384 91) 95),(R u101 (R u85 Z2745 85) 101),Z3909⟩,⟨Z459,Z1810,(R u121 Z2944 121),Z4013⟩,⟨(R u79 Z808 79),Z2031,Z3434,Z4127⟩,⟨Z1076,Z2375,Z3742,Z1076⟩⟩,⟨⟨(R u65 Z127 65),Z1511,Z2795,Z3931⟩,⟨(R u106 Z500 106),(R u101 Z1890 101),(R (R Z3180 u58 58) u64 64),Z4032⟩,⟨Z898,(R u121 Z2102 121),Z3514,Z4143⟩,⟨(R u21 Z1130 21),Z2537,Z3780,(R u21 Z1130 21)⟩⟩,⟨⟨Z175,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z2838,Z3951⟩,⟨(R u79 Z556 79),(R u101 Z1932 101),Z3302,(R Z4066 u96 96)⟩,⟨Z931,(R u108 (R u106 Z2253 106) 108),Z3615,Z4159⟩,⟨Z1224,Z2613,Z3827,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1326,Z2686,Z3882⟩,⟨Z333,(R Z1761 u100 100),(R u57 Z2923 57),Z4000⟩,⟨Z719,(R u101 Z1998 101),Z3341,Z4093⟩,⟨Z1036,(R u106 Z2356 106),Z3668,Z1036⟩⟩,⟨⟨(R u65 Z69 65),(R u91 Z1424 91),Z2765,(R Z3915 u60 60)⟩,⟨Z470,(R u36 Z1825 36),(R (R Z3100 u122 122) u123 123),Z4017⟩,⟨(R u21 (R u1 Z836 1) 21),Z2051,Z3454,Z4131⟩,⟨(R u21 Z1083 21),(R u79 Z2421 79),Z3756,(R u21 Z1083 21)⟩⟩,⟨⟨Z141,Z1515,Z2803,Z3935⟩,⟨(R u106 Z504 106),(R u101 Z1895 101),Z3198,Z4037⟩,⟨Z904,(R u108 (R u106 Z2156 106) 108),Z3524,(R Z4147 u127 127)⟩,⟨Z1187,(R (R Z2563 u52 52) u58 58),Z3786,Z1187⟩⟩,⟨⟨Z184,Z1659,Z2862,Z3955⟩,⟨Z567,(R u101 Z1938 101),(R (R Z3313 u96 96) u127 127),(R Z4072 u96 96)⟩,⟨Z936,(R u108 (R u106 Z2265 106) 108),Z3619,Z4163⟩,⟨Z1235,(R (R Z2619 u52 52) u59 59),Z3831,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1337 u122 122),(R Z2699 u100 100),Z3886⟩,⟨Z400,(R u36 Z1773 36),(R u57 Z2927 57),Z4004⟩,⟨Z723,(R u36 Z2017 36),Z3417,(R Z4098 u60 60)⟩,⟨Z1040,(R u106 Z2366 106),Z3684,Z1040⟩⟩,⟨⟨(R u1 Z92 1),Z1435,Z2771,Z3920⟩,⟨(R Z481 u42 42),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z3112 57),Z4024⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2058 u100 100),Z3500,Z4135⟩,⟨(R u85 Z1106 85),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3761,(R u85 Z1106 85)⟩⟩,⟨⟨Z155,Z1519,Z2813,(R Z3939 u127 127)⟩,⟨Z521,(R u101 (R Z1904 u69 69) 101),(R Z3207 u122 122),Z4043⟩,⟨Z922,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3563,(R Z4151 u60 60)⟩,⟨Z1195,Z2583,Z3792,Z1195⟩⟩,⟨⟨Z247,(R u37 (R u1 Z1678 1) 37),(R (R Z2884 u52 52) u64 64),(R Z3960 u127 127)⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1959 37),Z3318,(R (R Z4076 u60 60) u96 96)⟩,⟨(R Z962 u27 27),(R Z2299 u47 47),Z3641,(R Z4167 u127 127)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z2641 u123 123),Z3854,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1310 u28 28) u58 58),Z2674,Z3874⟩,⟨Z288,Z1712,Z2900,(R Z3987 u96 96)⟩,⟨(R u79 Z648 79),(R Z1983 u47 47),Z3325,Z4085⟩,⟨Z989,Z2333,Z3656,Z989⟩⟩,⟨⟨(R u1 Z45 1),(R u95 (R u91 Z1372 91) 95),(R u37 (R u21 Z2720 21) 37),(R Z3903 u96 96)⟩,⟨(R u1 Z408 1),Z1785,(R u121 Z2941 121),Z4010⟩,⟨(R u79 Z804 79),(R u36 Z2028 36),Z3430,Z4124⟩,⟨(R u85 Z1061 85),(R u106 Z2372 106),Z3722,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1504,Z2792,Z3926⟩,⟨(R u106 Z495 106),(R u37 Z1882 37),Z3158,Z4029⟩,⟨Z894,(R u121 (R u106 Z2093 106) 121),Z3509,(R Z4140 u127 127)⟩,⟨(R u85 Z1111 85),(R u57 Z2490 57),Z3775,(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1548 u93 93) u96 96),Z2826,(R Z3946 u96 96)⟩,⟨(R u91 Z546 91),(R u37 Z1910 37),(R (R (R (R Z3234 u31 31) u47 47) u59 59) u64 64),Z4048⟩,⟨Z928,(R Z2222 u123 123),Z3570,(R Z4156 u60 60)⟩,⟨Z1206,(R Z2592 u122 122),Z3823,Z1206⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1319,Z2680,Z3879⟩,⟨(R Z298 u69 69),(R u106 Z1755 106),Z2909,Z3997⟩,⟨(R Z692 u16 16),(R u101 Z1995 101),Z3331,Z4089⟩,⟨(R (R Z1014 u28 28) u52 52),Z2345,Z3663,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z65 65),(R (R u91 Z1391 91) u123 123),(R u101 (R u85 Z2746 85) 101),Z3910⟩,⟨Z460,Z1811,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4014⟩,⟨(R u79 Z812 79),Z2045,Z3436,Z4128⟩,⟨(R u21 Z1077 21),Z2379,Z3746,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1512,Z2797,Z3932⟩,⟨(R u106 Z501 106),(R u101 Z1891 101),(R (R Z3181 u58 58) u64 64),(R Z4033 u127 127)⟩,⟨Z899,(R u108 (R u106 Z2145 106) 108),Z3515,Z4144⟩,⟨(R u21 Z1133 21),Z2541,Z3782,(R u21 Z1133 21)⟩⟩,⟨⟨Z178,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2856 u87 87) u127 127),Z3952⟩,⟨(R u91 (R u79 Z557 79) 91),(R u101 Z1934 101),Z3304,(R Z4069 u96 96)⟩,⟨Z932,(R u108 Z2255 108),Z3616,(R Z4160 u127 127)⟩,⟨Z1227,(R (R Z2615 u52 52) u59 59),Z3828,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1328,Z2688,Z3883⟩,⟨(R u79 Z335 79),Z1765,(R u57 Z2924 57),Z4001⟩,⟨Z720,(R u101 Z2000 101),Z3378,Z4095⟩,⟨Z1037,(R u106 Z2361 106),Z3670,Z1037⟩⟩,⟨⟨(R u65 Z71 65),(R u91 Z1428 91),Z2767,Z3916⟩,⟨Z471,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3105,(R Z4019 u96 96)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2052,Z3458,(R Z4132 u127 127)⟩,⟨(R u85 Z1103 85),(R u79 Z2426 79),Z3758,(R u85 Z1103 85)⟩⟩,⟨⟨Z149,Z1516,Z2806,Z3936⟩,⟨(R u106 Z505 106),(R u101 Z1896 101),Z3200,Z4040⟩,⟨Z906,(R u108 (R u106 Z2158 106) 108),Z3525,Z4148⟩,⟨Z1189,(R (R Z2565 u52 52) u58 58),Z3787,Z1189⟩⟩,⟨⟨(R Z191 u100 100),(R u37 (R u1 Z1666 1) 37),Z2863,Z3957⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 Z1941 101),(R (R Z3314 u96 96) u127 127),(R Z4073 u96 96)⟩,⟨Z943,(R u108 (R Z2274 u100 100) 108),Z3620,(R Z4164 u127 127)⟩,⟨(R u57 Z1242 57),Z2630,Z3832,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1338 u122 122),Z2700,Z3896⟩,⟨Z401,(R u36 Z1774 36),(R u57 Z2928 57),Z4006⟩,⟨(R u95 (R u79 Z753 79) 95),Z2019,Z3424,Z4099⟩,⟨Z1041,(R u106 Z2367 106),Z3716,Z1041⟩⟩,⟨⟨(R u1 Z99 1),(R Z1446 u96 96),Z2776,Z3921⟩,⟨(R Z484 u42 42),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z3117 57),Z4025⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2059 u100 100),Z3501,Z4136⟩,⟨(R u85 Z1107 85),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3762,(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1543,Z2814,Z3941⟩,⟨(R (R Z533 u15 15) u27 27),Z1905,(R Z3209 u122 122),Z4044⟩,⟨Z923,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3564,Z4152⟩,⟨Z1197,Z2586,Z3810,Z1197⟩⟩,⟨⟨(R Z270 u5 5),(R u101 (R u65 Z1692 65) 101),(R (R Z2885 u52 52) u64 64),Z3981⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 Z1961 37),Z3319,(R Z4077 u96 96)⟩,⟨(R u91 Z970 91),(R u101 Z2322 101),Z3649,(R u91 Z970 91)⟩,⟨(R u121 Z1271 121),(R Z2642 u123 123),Z3861,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1311 u28 28) u58 58),Z2675,Z3875⟩,⟨Z289,(R u36 Z1724 36),Z2906,(R Z3988 u96 96)⟩,⟨Z671,(R u101 Z1985 101),Z3326,Z4086⟩,⟨(R Z1010 u28 28),Z2339,Z3658,(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z62 65),(R u95 (R u91 Z1373 91) 95),(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨(R u1 Z417 1),Z1791,(R u121 Z2942 121),(R Z4011 u60 60)⟩,⟨(R u79 Z805 79),(R u36 Z2029 36),Z3432,Z4125⟩,⟨(R u85 Z1064 85),(R u106 Z2373 106),Z3724,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1506,Z2793,Z3927⟩,⟨(R u106 Z498 106),(R u37 (R Z1888 u5 5) 37),Z3168,Z4030⟩,⟨Z896,(R u121 (R u106 Z2096 106) 121),Z3510,Z4141⟩,⟨(R u85 Z1112 85),Z2511,Z3776,(R u85 Z1112 85)⟩⟩,⟨⟨Z172,(R (R Z1550 u93 93) u96 96),Z2829,Z3947⟩,⟨(R u91 (R u79 Z550 79) 91),(R u37 Z1911 37),(R (R (R (R Z3236 u31 31) u47 47) u59 59) u64 64),(R Z4049 u127 127)⟩,⟨Z929,(R u108 (R u106 Z2250 106) 108),Z3613,(R Z4157 u60 60)⟩,⟨Z1220,(R Z2593 u122 122),Z3825,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1322,Z2682,Z3880⟩,⟨Z319,(R u106 Z1756 106),Z2910,Z3998⟩,⟨(R Z694 u16 16),(R u101 Z1996 101),Z3333,Z4090⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2351 u42 42),Z3665,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z67 65),(R u91 Z1422 91),Z2753,Z3911⟩,⟨Z462,(R Z1813 u100 100),(R u108 Z3095 108),(R Z4015 u127 127)⟩,⟨Z818,Z2046,Z3437,Z4129⟩,⟨(R u21 Z1078 21),(R u79 Z2412 79),Z3747,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1513,Z2798,Z3933⟩,⟨Z502,(R u101 Z1892 101),(R (R Z3184 u58 58) u64 64),(R Z4035 u96 96)⟩,⟨Z901,(R u108 (R u106 Z2147 106) 108),Z3517,(R Z4145 u60 60)⟩,⟨(R u21 Z1142 21),Z2560,Z3783,(R u21 Z1142 21)⟩⟩,⟨⟨Z179,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R Z2858 u87 87) u127 127),Z3953⟩,⟨(R u91 Z558 91),(R u101 Z1936 101),Z3307,(R Z4070 u96 96)⟩,⟨Z933,(R u108 (R u106 Z2261 106) 108),Z3617,(R Z4161 u127 127)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z2616 u52 52) u59 59),Z3829,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1331,Z2691,Z3884⟩,⟨(R u79 Z344 79),(R u36 Z1770 36),(R u57 Z2925 57),Z4002⟩,⟨Z721,Z2011,Z3399,Z4096⟩,⟨Z1038,(R u106 Z2362 106),Z3680,Z1038⟩⟩,⟨⟨Z88,(R u91 Z1429 91),Z2768,(R Z3917 u127 127)⟩,⟨Z473,(R (R u36 Z1840 36) u44 44),(R u57 Z3106 57),Z4020⟩,⟨(R u21 (R u1 Z847 1) 21),Z2053,Z3495,Z4133⟩,⟨(R u85 Z1104 85),Z2435,Z3759,(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1517,Z2811,(R Z3937 u60 60)⟩,⟨Z512,(R u101 Z1898 101),(R Z3205 u122 122),Z4041⟩,⟨Z920,(R (R u106 Z2168 106) u122 122),Z3545,Z4149⟩,⟨Z1191,(R (R Z2567 u52 52) u58 58),Z3789,Z1191⟩⟩,⟨⟨(R Z192 u100 100),(R u37 (R u1 Z1672 1) 37),(R (R Z2880 u52 52) u64 64),(R Z3958 u60 60)⟩,⟨(R (R Z587 u16 16) u44 44),Z1957,(R (R Z3315 u96 96) u127 127),(R Z4074 u96 96)⟩,⟨Z946,Z2276,Z3632,(R Z4165 u60 60)⟩,⟨(R u57 Z1245 57),Z2636,Z3833,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1339 u122 122),(R u37 (R u21 Z2710 21) 37),Z3899⟩,⟨Z403,(R u36 Z1775 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4007⟩,⟨(R u95 (R u79 Z756 79) 95),(R u36 Z2022 36),Z3425,Z4100⟩,⟨(R u21 Z1046 21),(R u106 Z2368 106),Z3718,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1500,Z2777,Z3922⟩,⟨Z488,(R u37 Z1874 37),(R u57 Z3118 57),Z4026⟩,⟨(R u85 (R u65 Z873 65) 85),Z2064,Z3505,Z4137⟩,⟨(R u85 Z1108 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3763,(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 Z157 36),Z1544,Z2815,Z3942⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 Z1906 37),(R Z3210 u122 122),Z4045⟩,⟨Z924,(R (R Z2194 u44 44) u59 59),Z3566,(R Z4153 u127 127)⟩,⟨Z1199,(R Z2588 u122 122),Z3816,Z1199⟩⟩,⟨⟨Z284,(R u101 (R u65 Z1698 65) 101),Z2887,Z3982⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 Z1970 37),Z3321,(R (R Z4078 u96 96) u127 127)⟩,⟨(R u91 Z971 91),Z2325,Z3652,(R u91 Z971 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2644 u123 123),Z3866,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
