import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2752635 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139654620758136) (lf 286725) (lf 286725)) (lf 3288719377) (lf 50583239688212) (lf 16712114389)) (node (lf 110510650499205) (lf 8389107771) (lf 6510321741) (lf 3187075)) (node (lf 163848) (lf 47833655336967) (lf 128108474179749) (lf 3244399)) (node (lf 1035923583015338118) (lf 6241755149) (lf 1941739) (lf 138550545711156))) (node (node (lf 1409359877) (lf 12550840499) (lf 51682885648406) (lf 16712130745)) (node (lf 7674566190327676371080) (lf 516155) (lf 69825364451415) (lf 3227941)) (node (lf 999903581619568782) (lf 127008023044231) (lf 128108608413863) (lf 139647641436176)) (node (lf 101716705222821) (lf 7449862223) (lf 1957999) (lf 126457259802696))) (node (node (lf 1543577607) (lf 103915996881045) (lf 123709622509769) (lf 17114816731)) (node (lf 3556941843) (lf 1614019) (lf 14967038159) (lf 3178821)) (node (lf 29139809902597) (lf 110514274869385) (lf 66527500754985) (lf 1925155)) (node (lf 1925307) (lf 12396644407632502292496) (lf 1958065) (lf 125358687682646))) (node (node (lf 7305658333200028598407) (lf 1531963) (lf 14832853203) (lf 69826438225983)) (node (lf 1237015) (lf 117111747322053) (lf 8302034753247350751392) (lf 3178833)) (node (lf 8412490009117514285188) (lf 1794253) (lf 16712016101) (lf 126455112319016)) (node (lf 15906218125) (lf 5704933395) (lf 2056437) (lf 15772450916)))) (node (node (node (lf 1106053) (lf 3288670225) (lf 119311307415701) (lf 16980549813)) (node (lf 5167751181) (lf 499757) (lf 123709890978005) (lf 3260675)) (node (lf 14698373275) (lf 12027664488512367419398) (lf 8707908163813707907236) (lf 3252619)) (node (lf 26940786647049) (lf 14832738501) (lf 1941613) (lf 15033983072))) (node (node (lf 2483200005) (lf 1482805) (lf 119311441649815) (lf 16712016057)) (node (lf 1204243) (lf 8523341871) (lf 12913288357382577635406) (lf 3227943)) (node (lf 15033704592) (lf 1646665) (lf 135805189808295) (lf 13422362659)) (node (lf 101716705222793) (lf 14966972615) (lf 13503584176538449985582) (lf 138551887888456))) (node (node (lf 2617434119) (lf 9002839869819446395028) (lf 136903762026697) (lf 2072701)) (node (lf 434197) (lf 1613893) (lf 1843297) (lf 3342661)) (node (lf 88253503491431971867082756) (lf 119311039013001) (lf 57731139051561) (lf 16644333688)) (node (lf 4094042157) (lf 123709085573265) (lf 15906513073) (lf 136353804124246))) (node (node (lf 4899020807) (lf 8254890043) (lf 14967070875) (lf 69826371108926)) (node (lf 5838659591) (lf 125907571875973) (lf 15504023779) (lf 3342673)) (node (lf 3154452519) (lf 1925327) (lf 136904835899561) (lf 138549740404776)) (node (lf 7449485359) (lf 12470404365078758055954) (lf 2056439) (lf 15435915366)))) (node (node (node (lf 1204359) (lf 11879686313) (lf 9003002018649834406036) (lf 17114800375)) (node (lf 13892722831) (lf 8389107765) (lf 139103053717709) (lf 3178761)) (node (lf 50579279872012) (lf 127007486189767) (lf 57731273252903) (lf 92368640737296)) (node (lf 468396903785332744) (lf 14832738445) (lf 13429720636300764741676) (lf 1925315))) (node (node (lf 11074084997) (lf 29140413874196) (lf 8191327264458147414166) (lf 8523849851)) (node (lf 10134659219) (lf 17114325167) (lf 140202833862871) (lf 3244331)) (node (lf 811043) (lf 57729796874309) (lf 9076843046387410583718) (lf 14362001443)) (node (lf 8560118009301034123400) (lf 16040714383) (lf 17114718415) (lf 125358553464916))) (node (node (lf 11208302727) (lf 4161159206) (lf 6376104027) (lf 68727664771132)) (node (lf 5704687637) (lf 55531042054213) (lf 6510329936) (lf 3293511)) (node (lf 125905692598437) (lf 8560262138234951729288) (lf 128108608659657) (lf 17046986878)) (node (lf 7315234853) (lf 114912724066449) (lf 1007715) (lf 126458870415456))) (node (node (lf 4899020805) (lf 12819325083) (lf 68725987057755) (lf 2089209)) (node (lf 14429642899) (lf 125908377182341) (lf 59930430971973) (lf 3342687)) (node (lf 56627600613383) (lf 1679437) (lf 15638012073) (lf 116560312827956)) (node (lf 11879702695) (lf 14698602707) (lf 2056419) (lf 139653412798566)))) (node (node (node (lf 1597587) (lf 3959857203) (lf 1761367) (lf 17114783959)) (node (lf 1187857) (lf 138551150198964) (lf 69825498701915) (lf 3244315)) (node (lf 10805764239) (lf 127007083520135) (lf 495453140528414758) (lf 123154966773776)) (node (lf 92919941079177) (lf 6376005711) (lf 15906676941) (lf 116561655005256))) (node (node (lf 11074183301) (lf 103915996995749) (lf 9076798001593970114710) (lf 8523833403)) (node (lf 12013723795) (lf 507964) (lf 140202699612375) (lf 3211569)) (node (lf 1859747) (lf 468418346611163144) (lf 66527500755045) (lf 15301640227)) (node (lf 1433773) (lf 53331750395977) (lf 9372022478413690945710) (lf 136353669906516))) (node (node (lf 13355835527) (lf 136901614280873) (lf 6376087635) (lf 16980484285)) (node (lf 117110136283269) (lf 55531042021381) (lf 15101305041) (lf 3244363)) (node (lf 125906229502117) (lf 876635) (lf 15638257833) (lf 116559507521576)) (node (lf 11879686285) (lf 8265082710607389065360) (lf 811059) (lf 138553498501216))) (node (node (lf 79791760605864921497911300) (lf 4094124085) (lf 53332555767885) (lf 2072801)) (node (lf 1476558856) (lf 1630279) (lf 468429893160960036) (lf 3309933)) (node (lf 127005338443943) (lf 5436448781) (lf 893035) (lf 126455917625396)) (node (lf 16040452239) (lf 51132995510293) (lf 1859763) (lf 16913358972))))) (node (node (node (node (node (lf 155655) (lf 139654889193596) (lf 155655) (lf 155655)) (lf 3288703017) (lf 121510330785989) (lf 16712114357)) (node (lf 110512261111941) (lf 4094074925) (lf 8389402717) (lf 3195139)) (node (lf 1269787) (lf 56629748359175) (lf 130307497435301) (lf 3285391)) (node (lf 1384489) (lf 14027432133) (lf 1958123) (lf 139650057355316))) (node (node (lf 2483101701) (lf 12148170899) (lf 47834259308566) (lf 16712114409)) (node (lf 7674638247921714299016) (lf 8523341883) (lf 69825364418639) (lf 3309861)) (node (lf 999903581619536014) (lf 7896134315035445444742) (lf 131407143526599) (lf 11275624488)) (node (lf 97318121808009) (lf 14027448519) (lf 69826438291535) (lf 13422649416))) (node (node (lf 2617319431) (lf 6936804533563976614036) (lf 136903762043081) (lf 17114816699)) (node (lf 5704425491) (lf 1630403) (lf 17114587351) (lf 3195205)) (node (lf 55528894308389) (lf 114912455614601) (lf 57731273269289) (lf 1335403)) (node (lf 1053944579064430754) (lf 123709085573321) (lf 1941737) (lf 126458199326806))) (node (node (lf 1122313) (lf 4228358203) (lf 16846135515) (lf 69827176546398)) (node (lf 188435) (lf 125907840344261) (lf 1859683) (lf 3211601)) (node (lf 8412526037914533249156) (lf 1925325) (lf 15638241481) (lf 11275165736)) (node (lf 1433647) (lf 6107619411) (lf 2007267) (lf 136354743648356)))) (node (node (node (lf 1204357) (lf 11215841098488869093392) (lf 121510330671253) (lf 16443547861)) (node (lf 9887797121270329483268) (lf 8389107757) (lf 139103053766869) (lf 3293443)) (node (lf 119859250946194) (lf 12027736546106405347334) (lf 9003056068993060733092) (lf 3187075)) (node (lf 57727649128457) (lf 15906480325) (lf 68726792429645) (lf 15302418532))) (node (node (lf 4630683653) (lf 33538661720085) (lf 135804250415255) (lf 16711884985)) (node (lf 1543675923) (lf 8523341883) (lf 123710025195735) (lf 3309863)) (node (lf 303139) (lf 40136939708425) (lf 9076870068535266394310) (lf 13423108168)) (node (lf 8560118009301034123428) (lf 16040714439) (lf 17114718439) (lf 139651399532616))) (node (node (lf 4764917767) (lf 9002857884217955877012) (lf 1117015867454570696) (lf 68726792364093)) (node (lf 696341) (lf 46734412161093) (lf 53332690051153) (lf 3162439)) (node (lf 88255274378863047984037892) (lf 8560262142083443769540) (lf 66527500509225) (lf 16912449571)) (node (lf 3288702989) (lf 14027448465) (lf 1908913) (lf 138552827412566))) (node (node (lf 40134925950983) (lf 8254906427) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 712727) (lf 125908377247941) (lf 8634112179769926238370) (lf 3277139)) (node (lf 56628003282983) (lf 1794243) (lf 128108474212521) (lf 139649252048936)) (node (lf 4228243495) (lf 14430150867) (lf 2023651) (lf 15772467302)))) (node (node (node (lf 1335431) (lf 11879653521) (lf 9002984002601856041108) (lf 16712130791)) (node (lf 13892706439) (lf 8389107757) (lf 1135030266232520908) (lf 3211529)) (node (lf 50581561622540) (lf 113812943986823) (lf 56631493189671) (lf 98965710602256)) (node (lf 468400752277372936) (lf 8707854109071898083468) (lf 13429788191944845393964) (lf 16644595832))) (node (node (lf 13221568645) (lf 32988905898004) (lf 9076798002144061571222) (lf 8389615707)) (node (lf 10403094675) (lf 139650796044462) (lf 15101321431) (lf 3309867)) (node (lf 1351843) (lf 44535120437257) (lf 9076870068535266164902) (lf 14362632278)) (node (lf 8560118009301034107016) (lf 8781650092566125265038) (lf 17114718383) (lf 126458065109076))) (node (node (lf 13355786375) (lf 4161159190) (lf 6241869907) (lf 68726725247036)) (node (lf 5704687637) (lf 46734143692805) (lf 6510313552) (lf 3342663)) (node (lf 99517145063557) (lf 8560262142083443769480) (lf 128108608659625) (lf 98967321215016)) (node (lf 7315365933) (lf 15101206729) (lf 1007699) (lf 15033262176))) (node (node (lf 2751602697) (lf 12550824091) (lf 6510321755) (lf 17114800353)) (node (lf 14429642887) (lf 7822338331541218279556) (lf 59930162274341) (lf 3342691)) (node (lf 6912598055) (lf 5436448837) (lf 136904835670185) (lf 117659824472116)) (node (lf 12819226791) (lf 14430134419) (lf 2056403) (lf 16643981419)))) (node (node (node (lf 873787397950718084) (lf 3557187603) (lf 52232641470535) (lf 16577781975)) (node (lf 360314359609671688) (lf 138551150198956) (lf 53332690001999) (lf 3277083)) (node (lf 14966595727) (lf 127008023109831) (lf 4058752127208773959718) (lf 15771762704)) (node (lf 128104984289447) (lf 7449747535) (lf 15906676909) (lf 117661166649416))) (node (node (lf 13221666949) (lf 99517816152213) (lf 123709622509781) (lf 114248139091603012690067514)) (node (lf 7748434236364146507923) (lf 4161241136) (lf 14967070935) (lf 3244337)) (node (lf 1351717) (lf 468418346611146760) (lf 57731273498697) (lf 15302156388)) (node (lf 1532077) (lf 53331750395921) (lf 1958125) (lf 138552693194836))) (node (node (lf 11208417415) (lf 12416614568) (lf 8255168603) (lf 16980353213)) (node (lf 98966046916740) (lf 11953868503918762827780) (lf 15101304993) (lf 3260747)) (node (lf 125906229436549) (lf 1486246157188972620) (lf 136904835915977) (lf 117659019165736)) (node (lf 12684992677) (lf 1728595) (lf 679987) (lf 139653010145376))) (node (node (lf 92918464454791) (lf 499771) (lf 68725987057749) (lf 2040033)) (node (lf 180244) (lf 47834058006599) (lf 486444291670442020) (lf 3342701)) (node (lf 127004935774343) (lf 6241755205) (lf 909419) (lf 12080472116)) (node (lf 1450033) (lf 50583239802948) (lf 1728691) (lf 17046683755))))) (node (node (node (node (lf 286727) (lf 26941055115281) (lf 121510599237829) (lf 16980549861)) (node (lf 110512261177481) (lf 499765) (lf 68725718556749) (lf 3227907)) (node (lf 1270064576834265106) (lf 56630687948871) (lf 9003074085041039229124) (lf 3309935)) (node (lf 26940786663461) (lf 14832771277) (lf 1925347) (lf 13423370312))) (node (node (lf 4630585349) (lf 12550824083) (lf 51682885550102) (lf 16712114361)) (node (lf 7674638256168252850312) (lf 516143) (lf 12913153249393756520526) (lf 3326245)) (node (lf 999903581216882830) (lf 8486430125394151096454) (lf 127008828350631) (lf 12080930868)) (node (lf 101716168319113) (lf 14966989007) (lf 69826438291503) (lf 15772221512))) (node (node (lf 4764803079) (lf 9002857885867424759972) (lf 123709622493385) (lf 16846119099)) (node (lf 46732801122323) (lf 1728707) (lf 17114587343) (lf 3227973)) (node (lf 55528088969221) (lf 119310502125705) (lf 66527500738633) (lf 1925283)) (node (lf 1417261) (lf 14027448521) (lf 1941713) (lf 14362173526))) (node (node (lf 1140924423) (lf 4094124083) (lf 14832853147) (lf 69827176546366)) (node (lf 5838659603) (lf 125908377215173) (lf 6913040483) (lf 3244369)) (node (lf 8412526040113556504708) (lf 1695939) (lf 15638241449) (lf 15771959336)) (node (lf 3288719399) (lf 5839151123) (lf 2007251) (lf 138553766936676)))) (node (node (node (lf 1335429) (lf 11879702697) (lf 9003002018649834406084) (lf 16443547829)) (node (lf 112161729912964) (lf 1024061) (lf 123709890928845) (lf 3326211)) (node (lf 6241624085) (lf 12027736550504854511622) (lf 9003074085041038983332) (lf 3219847)) (node (lf 216195324652584968) (lf 13758931085) (lf 68726792429613) (lf 15436636262))) (node (node (lf 4630814725) (lf 32988906012708) (lf 135804653068487) (lf 9187586568371679461560)) (node (lf 1812127763) (lf 8523341871) (lf 15101321435) (lf 3162411)) (node (lf 319523) (lf 44535120453641) (lf 9076870068535266394278) (lf 14227767331)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 16040911055) (lf 117661971955796))) (node (node (lf 4765048839) (lf 9002857885867424645268) (lf 1117015867454554312) (lf 68727664902236)) (node (lf 3556941829) (lf 55530505183301) (lf 53332622934096) (lf 3211591)) (node (lf 88255274414894044026257412) (lf 7969930299079227113608) (lf 15638257893) (lf 16912769148)) (node (lf 7315267629) (lf 123709085556937) (lf 1712305) (lf 139652339056726))) (node (node (lf 1140924421) (lf 4501284810151336230938) (lf 1810525) (lf 17114833145)) (node (lf 5838659603) (lf 117111747289221) (lf 1876069) (lf 3211615)) (node (lf 2751782919) (lf 1925339) (lf 16712016073) (lf 13087703092)) (node (lf 7449468967) (lf 14698586323) (lf 2023635) (lf 136354877866086)))) (node (node (node (lf 1597575) (lf 1466419) (lf 9003002017000365523092) (lf 16712130775)) (node (lf 13892968591) (lf 139100906021045) (lf 1826911) (lf 3326217)) (node (lf 10805797015) (lf 127008023060679) (lf 61029808136231) (lf 116557896908816)) (node (lf 468400752277356552) (lf 1695823) (lf 110016824868412175078228012) (lf 16913031292))) (node (node (lf 10000375941) (lf 101716973740197) (lf 9076770979996205891734) (lf 8389615675)) (node (lf 12013707411) (lf 4228358193) (lf 15101321423) (lf 3326251)) (node (lf 1368227) (lf 468418346611163204) (lf 9076870067985174806694) (lf 15033172003)) (node (lf 483375) (lf 1712209) (lf 140203773452495) (lf 14227955796))) (node (node (lf 10134610055) (lf 3355754518) (lf 8255152219) (lf 16980599005)) (node (lf 46732801122309) (lf 55530236715013) (lf 15101321437) (lf 3162443)) (node (lf 125906229469349) (lf 8560262142083443753096) (lf 16712016103) (lf 13087604776)) (node (lf 11879686309) (lf 14027399313) (lf 1007667) (lf 15772418144))) (node (node (lf 4899086345) (lf 16845856923) (lf 68725718605909) (lf 2089185)) (node (lf 117657878806662) (lf 8412634141899923931268) (lf 486445941139456068) (lf 3178861)) (node (lf 6912532487) (lf 6241787981) (lf 9150634525732254580904) (lf 123157382692916)) (node (lf 11745419407) (lf 14698569875) (lf 2056371) (lf 16644923512)))) (node (node (node (lf 1089541) (lf 483379) (lf 52232641372183) (lf 2039929)) (node (lf 360314359609655304) (lf 138551150149804) (lf 69825498701911) (lf 3293467)) (node (lf 855771900466610318) (lf 118211393151111) (lf 468430992672604198) (lf 136349106503696)) (node (lf 101716168335497) (lf 6375989319) (lf 15906480301) (lf 123158724870216))) (node (node (lf 13221798021) (lf 103916265447589) (lf 119311441764553) (lf 16980599003)) (node (lf 1220629) (lf 507952) (lf 17114587355) (lf 3326257)) (node (lf 29140078370853) (lf 114912455614661) (lf 57731273498665) (lf 15435874339)) (node (lf 1532079) (lf 53331750363153) (lf 1958121) (lf 139652204838996))) (node (node (lf 13355901063) (lf 16644513972) (lf 6376087579) (lf 9335178535360133824700)) (node (lf 116560313360530) (lf 11953940561512800755716) (lf 15101272273) (lf 3293515)) (node (lf 6641602578041397330052) (lf 1695949) (lf 136904835915945) (lf 123156577386536)) (node (lf 15906218149) (lf 5839167571) (lf 67076786634802) (lf 126459138850916))) (node (node (lf 110510650499207) (lf 8389107771) (lf 6510321749) (lf 139654890193120)) (node (lf 1476558856) (lf 56630151028807) (lf 486445941139210276) (lf 3162479)) (node (lf 127005338427527) (lf 7315497029) (lf 876643) (lf 15772057652)) (node (lf 3288719401) (lf 50583239802900) (lf 9224480056518695862450) (lf 17047576702))))) (node (node (node (node (lf 1161947396767268868) (lf 3288702993) (lf 121510599237781) (lf 16980549845)) (node (lf 756683911430455428) (lf 8389107765) (lf 8389369941) (lf 3252619)) (node (lf 14698111123) (lf 56630687883271) (lf 9003074085041039229092) (lf 3342703)) (node (lf 26940786663433) (lf 15906513101) (lf 2056427) (lf 14362894422))) (node (node (lf 1409392645) (lf 837768498751226002) (lf 135804653084887) (lf 16712016089)) (node (lf 7674638256168252833928) (lf 1040447) (lf 12913288357932669026382) (lf 3211559)) (node (lf 15100813457) (lf 8486466157489704943750) (lf 131407143297191) (lf 1597603)) (node (lf 128104447385737) (lf 16040730831) (lf 13503516619794991923246) (lf 136352864600136))) (node (node (lf 2617368583) (lf 9002857885867424759956) (lf 136904298930389) (lf 9372081034554964132026)) (node (lf 172037) (lf 1859779) (lf 9371954918371161194702) (lf 3293509)) (node (lf 55528357404677) (lf 114912455598217) (lf 66527500738601) (lf 16643981347)) (node (lf 3288703013) (lf 15101206735) (lf 1941681) (lf 15772336214))) (node (node (lf 2751537159) (lf 4094124059) (lf 16846151899) (lf 69827176415294)) (node (lf 188423) (lf 117111478853765) (lf 13060772241828668530722) (lf 3293521)) (node (lf 1368103) (lf 1794255) (lf 136904835899593) (lf 136350717116456)) (node (lf 4228259887) (lf 6107586579) (lf 2007219) (lf 139653278580836)))) (node (node (node (lf 1597573) (lf 11879702673) (lf 8117540287063797563540) (lf 16443416757)) (node (lf 9731956871) (lf 68723570810925) (lf 139103322218709) (lf 3350935)) (node (lf 32987093827596) (lf 118211393167559) (lf 1892455) (lf 3342715)) (node (lf 468400752277372964) (lf 15906611405) (lf 59930162339885) (lf 1597547))) (node (node (lf 10000343173) (lf 32988906012692) (lf 9076798002144061571270) (lf 2056315)) (node (lf 5570224147) (lf 17114325179) (lf 123710025162959) (lf 3195179)) (node (lf 417827) (lf 57729259986953) (lf 8781695141208057757862) (lf 14228414548)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 16040911023) (lf 123159530176596))) (node (node (lf 10134560903) (lf 4228177943) (lf 1794139) (lf 68727664902204)) (node (lf 5704425477) (lf 42336097181701) (lf 6510329948) (lf 3227975)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 136904835916005) (lf 17046683683)) (node (lf 4094009381) (lf 14027432137) (lf 1071986469257216176) (lf 125359358771296))) (node (node (lf 2751537157) (lf 16845873339) (lf 53332555817045) (lf 2089213)) (node (lf 5838659591) (lf 125907840311429) (lf 59930162520133) (lf 3318163)) (node (lf 6912548903) (lf 1053962173398220994) (lf 16712016041) (lf 109963242962996)) (node (lf 7449600047) (lf 14295916691) (lf 2023603) (lf 138553901154406)))) (node (node (node (lf 1335443) (lf 434227) (lf 9003002018649834291348) (lf 17114783975)) (node (lf 927837190414786694) (lf 139100905971885) (lf 53332690034775) (lf 3326221)) (node (lf 10805797007) (lf 118210990497927) (lf 495453140528414790) (lf 117657408552976)) (node (lf 97318121824421) (lf 5436465223) (lf 16980484325) (lf 17047249022))) (node (node (lf 13221601413) (lf 101716973740181) (lf 9076798002144061472918) (lf 8523833435)) (node (lf 10403111059) (lf 4161241136) (lf 17114603743) (lf 3178801)) (node (lf 1466531) (lf 468414498119122952) (lf 1908841) (lf 15033720928)) (node (lf 10994736881380318609442) (lf 53331750412361) (lf 140203773452463) (lf 15772319828))) (node (node (lf 11208351879) (lf 4161060886) (lf 6241869851) (lf 16980598973)) (node (lf 117110136283283) (lf 55531042086981) (lf 15101321425) (lf 3195211)) (node (lf 125905424130181) (lf 745549) (lf 15638257865) (lf 109962437656616)) (node (lf 12685025453) (lf 15101206673) (lf 811091) (lf 136354475212896))) (node (node (lf 4899282953) (lf 1548349) (lf 8389369947) (lf 2072825)) (node (lf 1543675913) (lf 8412670172895966150788) (lf 486445941139456036) (lf 3195245)) (node (lf 88859811084653856798556166) (lf 7315529805) (lf 1925227) (lf 125356405981236)) (node (lf 16040452263) (lf 1744981) (lf 1859795) (lf 16912449643)))) (node (node (node (lf 872488965) (lf 417811) (lf 51682885648454) (lf 16712130793)) (node (lf 6493974569610265067656) (lf 1564735) (lf 69825498701903) (lf 3178789)) (node (lf 999887088542466190) (lf 127007486173319) (lf 495453140528185382) (lf 138548129792016)) (node (lf 128105521160359) (lf 7449731143) (lf 9298226494919463764140) (lf 125357748158536))) (node (node (lf 1105927) (lf 101716973625493) (lf 136903762043093) (lf 16980598971)) (node (lf 172051) (lf 491568) (lf 140202699579599) (lf 3350935)) (node (lf 55528357437477) (lf 119310502125765) (lf 66527500755017) (lf 15436374118)) (node (lf 1925295) (lf 12396576851988690042896) (lf 1958097) (lf 123159664394326))) (node (node (lf 13356032135) (lf 16644513960) (lf 14967087323) (lf 2089087)) (node (lf 116560313360516) (lf 11953940565911115702276) (lf 15101206689) (lf 3342667)) (node (lf 8412526040113757855906) (lf 1679555) (lf 128108608430249) (lf 125355600674856)) (node (lf 15906349229) (lf 6107603027) (lf 2023669) (lf 15301697636))) (node (node (lf 110512261111943) (lf 68723570860085) (lf 68725987057741) (lf 3162371)) (node (lf 180232) (lf 56630687899719) (lf 125909316706469) (lf 3211631)) (node (lf 783718705347707014) (lf 7315628109) (lf 1007723) (lf 136351522422836)) (node (lf 26941189333009) (lf 46734747664404) (lf 16712114405) (lf 138555109113976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x107a31dc57f0c75 0x179c126480585fe 0x18c433342438486 0x20261ee8420900f) (w 0x202e32685d307f5 0x10ba406c5d30ccd 0x952407c619097e 0x1092408c51d0bb2)) (q (w 0x11fc267481385fe 0x19c0378006902b 0x14242f1850c902f 0x7e60fc80968a13) (w 0x3fa286c0eb01f5 0x1754129481980ea 0x20762ed84209037 0x103e20b85e5081d))) (q (q (w 0x10ca20bc3dd07f9 0x186c192481f8c32 0x10da410c4310866 0xc3c218c4310bda) (w 0xb9c2094437895e 0x8ba412c0d91047 0x20a614288278192 0x1dda415c1f30301)) (q (w 0x1ec2416c7810b2e 0x1ffa417c7bb0b2e 0x145a418c6030c12 0x1c3436b483389ca) (w 0x20de2eb84f8906b 0x10ca41cc3150869 0x174c331483b8966 0x20fe170840c907b)))) (q (q (q (w 0x53c0aa87e10385 0xc5c21848418266 0x211615386669087 0x1f3a423c17b00c1) (w 0x53c0e148498a72 0x21362f782469097 0x8c2427c2e1081d 0x18543e64851842e)) (q (w 0x181c3b848538c22 0x1bbc36e48558c12 0x215e0db835b0d66 0x216606b8223048d) (w 0x6a42dc0d70035 0x11f4088485d862e 0x6dc34786b490bf 0x2036406841e8d6b))) (q (q (w 0xd4a430c5d909f1 0x6a431c3510706 0x10d23c9c7490f26 0x12742684865862e) (w 0x2176161885c90cf 0x199a434c3dd07fd 0x18f4235486b8c6e 0x21be2ed83fe90db)) (q (w 0x6c2359c6b3036d 0xeac2dc487182f6 0x117c1c4836e90e7 0x17f410a825490eb) (w 0x104c1c4836f08c6 0x18043d281670822 0xa14117487781c2 0x3643b7821710f3))))) (q (q (q (q (w 0x21dc05e80b10036 0x20861f581351042 0x120c43bc2910ca1 0x18c426187aa90f7) (w 0x36442d487d90f6 0x104c43e876f10b7 0xdbc24883890f52 0x1e941f5860108be)) (q (w 0x19dc3d4487f826a 0x35c3b7887d1103 0x1044206803b0036 0xfac300882110fe) (w 0x184c16183230f32 0x2086292805f026a 0x92a43ec217045d 0xe1414d83550062))) (q (q (w 0x6c170840f0922 0x17ec1f683ef06de 0x220e23185fc90ff 0xb8400d836f0446) (w 0x21fc209841105ce 0x167c2e7487f90b6 0xed40318354910b 0x104c43a8410910f)) (q (w 0x2226318865090eb 0x942445c2a70579 0x1954208488d854e 0xb9428546558bfa) (w 0x224632285fc911f 0x21fa449c0bd0465 0x21fe0bf81b9037a 0x21fa44ac5d50ca1)))) (q (q (q (w 0x1124316813504b2 0xa7c128487f8c02 0x226624e841e912f 0x169c1ad88350dfd) (w 0x22762ea88449137 0x228624e889f911a 0x1a12451c285057d 0x1c35888a58e12)) (q (w 0xa5414b81c2914f 0x1c45286d8852f 0x212c12448a586b6 0x22a610b822c9097) (w 0x13da455c7090db1 0xb441fd48ad8ba2 0x22c611081c2915f 0x13e2459c21704a1))) (q (q (w 0x9c415948b58286 0x1a32091c123023e 0x88c05d42718d1e 0x141c2e381b28d1b) (w 0x1002347c25902aa 0x162432648b7817a 0xfec2eb84f49173 0x22f615388b29177)) (q (w 0x17f245fc5d707fd 0x175412848c18c7a 0x23160fd82be9187 0x133a463c5990a09) (w 0x190c0e148c988f6 0x233614382be9197 0x233e24e80eb0849 0x10ca468c0c90201)))))) (q (q (q (q (q (w 0x7ec46648d38976 0x235607080fe919b 0x222a46bc5490321 0xed426948d983f6) (w 0x2376318864c91b7 0x1a46fc8b90a0d 0x1412470c6870d0a 0xb4420048e38bfe)) (q (w 0x239e09a817e91cb 0xcda474c2c90801 0xcda475c0770a92 0x1dc2a488ed85a2) (w 0x23c62ea825491df 0xbca479c07301fd 0x38412b48f58706 0x173c01e88f491ef))) (q (q (w 0xfc444848f58a0e 0x23ee17c88ea91f3 0x1a0a47ec6b50e0d 0x169c00386ff0e1a) (w 0x4bc073849f0af6 0x94412b88450cca 0x24061be864c91ff 0x173a481c1e90579)) (q (w 0x7ec45c88db91b6 0xa9c318847b057a 0x238a482c5270a42 0x5fa47ac5ff11ea) (w 0x141c47a81f1032e 0x4d4161864d0b12 0x1494293852100be 0x11ec1fb83150c62)))) (q (q (q (w 0x11ec46d41978bfe 0x23d603b819291b7 0x70a483c2230035 0x344428490982f2) (w 0x229e45381b69217 0x142c019838b05e5 0x180c0aa868f0a0e 0x191c0de817e921b)) (q (w 0xfcc11183610bfa 0x141c01e801b05e6 0x17c09a82c311c6 0xbcc1b186710bfe) (w 0x238c283803d02aa 0x1932487c5ff0586 0xfcc11185fd0c5e 0x4d4161815b0036))) (q (q (w 0x24462c485ff00be 0x1c84489c3bd09a5 0x19c42e287ab0146 0xdc0bf81f503e2) (w 0x142c1c582f30066 0xb0c487890d1222 0x17fc324805f026a 0x3442ea822e921b)) (q (w 0x17f243bc877050e 0x21da112c643044a 0x19c43c1487788f6 0x65c4868877121f) (w 0xfdc29285210c26 0x6da0cbc47b062a 0x176412846b18d62 0x244614f866a921b))))) (q (q (q (q (w 0x13d248ac5d50c99 0x23943f349178ba2 0x11ec18a86710f56 0x1b6636c835a91cb) (w 0x32c0cb890511c9 0x91c0a98906832f 0x9bc425424d849a 0x1c82137c5870bea)) (q (w 0x174c328484b877a 0x200a482c3fb11cb 0x246633889078cee 0x141a48dc0630201) (w 0x76c123491d8b2e 0x1dc03a8710923f 0x1a1c34288169243 0x1a1e06584008d0b))) (q (q (w 0x40240bc5d50ccd 0x2496067892380e2 0x1994492890311fd 0x143c44685d5043e) (w 0x23fe15387a902ce 0x19fe340867f000d 0x19dc48c831511fd 0x11f41fe4197832e)) (q (w 0x23fe07584228d03 0x1f2c065847d082d 0x11f42674197832e 0xf761ee88fe9207) (w 0x19aa465c5871195 0x249e3208925897a 0x1942494c495099d 0xff42e9892b851a)))) (q (q (q (w 0x65e0cb892d88f6 0x3fa478c8f10c99 0x32c0cb492f81ce 0x24c605e80fa832f) (w 0x23f20cbc677032d 0x199c0f785a70546 0x85c12a48fd8cc6 0x235e0a188d69267)) (q (w 0x104249ac06301fd 0xc4443f493788da 0x148402f86130586 0x1124316487f8a4a) (w 0x1054019801a9273 0x9240d985fb0446 0x216c126814f03ae 0x54c1f7801a9277))) (q (q (w 0x22c442d82490bfa 0xd9c1b484931276 0x10fc224832306ba 0x964126862d04de) (w 0x1494290861302f2 0x4d402f885b0c06 0x17c473424d8586 0x108c2ed825484df)) (q (w 0x24ee07582f91163 0x1d6a49ec49d0849 0x184c316843f1276 0x934301852102ce) (w 0x1daa49fc6770992 0x25063ad88a10ce2 0x19ac10a888d0ed5 0xe241b784630bfa))))))) (q (q (q (q (q (q (w 0xfac43a84110826 0x149c0b382c30636 0x7cc4a087650a4a 0x184c49f862b02fe) (w 0x17c42d860302ce 0x19dc12682c3026a 0xbc4285493f8992 0x88c00d88851283)) (q (w 0x22160ad88849287 0x19dc14d49458036 0x23524a3c1bd0372 0x21d4410843300ee) (w 0x184c18d843f07d6 0x17c42d8603032e 0x21fc49f82c3026a 0x88c4a24821837e))) (q (q (w 0x21d630182470486 0x173a49fc2351285 0x5841f784130a06 0x24fc12588850036) (w 0x149c29088750c56 0x4d442d86030a4a 0x6e42648677049a 0xe8c1ae894703e2)) (q (w 0x21fc16188210646 0x3fa290c05f037e 0x14840bf452580ee 0x17c09a84c9049a) (w 0x1274267424d8cee 0x19c444487bc8a43 0x1eec410c28d0906 0x65e33b8197049a)))) (q (q (q (w 0x402126c5ff0a0d 0x59c45e485b819a 0x21fe2ea888c90eb 0x22c2442c895045d) (w 0xa1c41348bd81d6 0x246449fc217104f 0x18c443d487590ea 0x250e1de84d090f7)) (q (w 0x1daa4a2c0770201 0x22624a3c75b093a 0x120c290494987c6 0x2536157866a9297) (w 0x120c1468889121d 0x65c33b88750f02 0x21d610a8248832f 0x10ca4a7c6770f75))) (q (q (w 0x9cc2fe495187d6 0x82415f427384ea 0x1bb24a9c72104eb 0x12a441ac35b106a) (w 0x2536321894c92ab 0xa724abc5890ca5 0x141a14cc2990376 0x138214ec50b0716)) (q (w 0x32c28649598746 0x257633d87da92b7 0xfac209495f832e 0x258e14682be92c3) (w 0x19424afc67112bd 0x180449c4965890e 0x105e24384169273 0x259e300843f0c59))))) (q (q (q (q (w 0x1dca4b4c56d0c59 0x175c28b496b885e 0x32c20b496d8846 0x153c2748530882f) (w 0x12bc217496f8c26 0xfc4255842e92e3 0x25d61f9843492e7 0x1b8c361c70d0d85)) (q (w 0x2596318896492ef 0x25e62d185a510ad 0xd524bdc5d70a39 0x15b43d2497d87a6) (w 0x26062ff862c92ff 0x108a4c1c6130a9e 0x10ec4a8498592f6 0xbc018824292a3))) (q (q (w 0x152c2a087a0930f 0x7cc02d817e9313 0x262e029853082ff 0x26362f185f90489) (w 0x263e2f185f90491 0x14b2138c271000d 0x186c29849918c2e 0xa6a4c9c4e90a9a)) (q (w 0x139428c41bd837a 0x247e48f82488537 0x14724cac6751001 0x266617f899789ca) (w 0x5824cdc62f0cb9 0x2676124841305ca 0x14aa4cfc48f0821 0x18c433249a189d2)))) (q (q (q (w 0x269614687ee9347 0x1b124d3c28d0f51 0x22ae16e835b1156 0x5fa0fcc3b103f1) (w 0x4dc113417f826a 0xec62c38646844f 0xc9a2dcc5830b71 0xb0c19243278586)) (q (w 0x13ae16384ea864b 0xbda191c2c30645 0xb0417942f78582 0xbd616082f485e7) (w 0x60221bc441086d 0x16042cf4181826a 0x58609981608b3f 0x58a0aec13302b9))) (q (q (w 0x4cc0b241638266 0x57e099815e82cb 0x21ca323c1351055 0x18544b3482b8b06) (w 0x16562bc859490e7 0x16422c9c5790b25 0x4b40bb45918af2 0x526095814882ef)) (q (w 0x169a2d4c57b0b51 0x15f427345a78af6 0x52e095814a89cf 0x223a0a6c12b0299) (w 0x182c4a0488f8c16 0x259e29d89989283 0x25e232ac6070ca9 0x180c34749798af6)))))) (q (q (q (q (q (w 0x1a2e34580068d1f 0x1a341c683000d 0x1ab40db40078d12 0x6de35781b68d13) (w 0xd6a356c6d506b5 0x1b6c1ad46af8dae 0x1b5e36e835a8dab 0xfa21adc6df06b5)) (q (w 0x1bcc27343e98dd6 0x18ee387863a89cf 0x1bf2365c70b0d95 0x1c2c34446db8e16) (w 0x1ab638586ac8d13 0x1a0a36ec70d0ded 0x1c340db46838e1a 0x1abe38686ae836f))) (q (q (w 0x1aa2350c7090d41 0x1c2436246a98e12 0x1b3e38486ce8d8b 0x1b52003c703000d) (w 0x1bbc34e46d58e06 0x1b1e37786c68d3b 0x1b9a368c6ef0da1 0x1bbc34546df8dde)) (q (w 0x1b5e37786d68d17 0x1a52352c6bf0d49 0x1afc34b46958d7e 0x1af635f86bc8d2f) (w 0x6a35fc7910035 0xb1400d436586ca 0xb06160801a858b 0x6a373c78f0035)))) (q (q (q (w 0xb1c00d42c38586 0xd7e1af801a858f 0x6a1b5c36b0035 0x1e2c00d46eb8eaa) (w 0x1bce3c2801a8ddf 0x6a37bc7950035 0x1e1c00d46fd8f2e 0x1c263c6801a8e07)) (q (w 0x6a385c7890035 0x641b7401b8eda 0x1c36393836e8033 0xdba007c00f06dd) (w 0x1d143864015802a 0x1afe3a286be86df 0x1b9a275c13909d5 0x4e416346e78e86))) (q (q (w 0x139e09884e6858f 0x1bba375c7230dd5 0x1cac37946ef8e76 0x1bde3a686f68de7) (w 0x1c0a37ec7510df9 0x1cfc38447038e66 0x1c2e39b870a8e13 0x1a3a00dc7250035)) (q (w 0x2184116468f8ad2 0x151c3cf470d8286 0xb941aa470f8a96 0x1e4a393c3d30ac6) (w 0x1fd400780150032 0xf9418088e08e57 0x1eaa39dc421084a 0x92239fc7e705a2))))) (q (q (q (q (w 0x15143f3474382a6 0x15143bb47458f56 0x9dc15f47558ede 0x13dc2e8864c8edb) (w 0xf841ef88a48f0b 0x1e2623e86868f0f 0x13e23c5c0cb0201 0x2f42eb82430276)) (q (w 0x1e1a3c6c40107f6 0x5c4453478f80ce 0x38c470479182d6 0x1e5e0b785188f2b) (w 0x402430c49910d5 0x5bc14d486b818e 0x3fc12781929333 0x51410e88a69353))) (q (q (w 0x63a4d5c19104a2 0x2ea4d6c12d0256 0x1e3a4d7c3f301e2 0x32c08083fd00de) (w 0x1be42ca478f88fa 0x39c13845958dae 0x3fc06780c31363 0x30c07d49b38202)) (q (w 0x19c13849b581c6 0x26ce4da89b300de 0x38c4dbc21f04a5 0x26ee24c84ce9373) (w 0x11b426749bd88de 0x270625c872a937f 0x26ea4e1c5db04a5 0xe3404649bb88e6)))) (q (q (q (w 0x13dc0a282da938b 0x2fc07d49c789ea 0x1ac24e5c0e31393 0xa8415289a90d0a) (w 0x26b415f8289057a 0x5bc28e46859396 0x203a4e7c4e5139b 0x124441f480f861e)) (q (w 0x274e06c841093a3 0x275626084bb0e55 0x10ca4ebc0bf0d15 0xb4419d49d981c2) (w 0x5437e49db80ee 0x1f9a4eec7fd001e 0x13dc39c49df89ee 0x1e524f0c12b0262))) (q (q (w 0x3cc421479581ce 0x35c4f1c7931087 0x10f4206841105ce 0x31c4d849e587d6) (w 0x26c608089cb01fe 0x1fda4e5c47b09a5 0x279e2bc857f0c9e 0x10424f4c57f0c99)) (q (w 0x18cc4aa49eb887a 0x27be44489ed8ca2 0x1772432c0f310c9 0x18d432849f1843a) (w 0x186433549f38502 0x2096307882493eb 0x27de07880f30f25 0x27e60f381e90cc9)))))))) (q (q (q (q (q (q (q (w 0x27ee0f381e90cd1 0x64409680490cfd 0x33c06184f301fe 0xefc1fe83fb00e6) (w 0x1be435686df07be 0xddc1cc85930dea 0x27f62bc84d3099e 0xd6a4ffc329039a)) (q (w 0x2f40804a019366 0x28164d986e89407 0x281e5028209077d 0x642504c25f0485) (w 0x282e03380ff0092 0xefa506c0730f15 0x133c1cc8a0d140a 0xb5c4f0832909a6))) (q (q (w 0x164a4ffc9ff1176 0xddc502c6ad0dea 0x22ba507c579039a 0x73450789fd07be) (w 0x27f626984cf0732 0x133c1cc82d70f1d 0xb443d189e109a6 0x1e3e4ff89fd1176)) (q (w 0x28124fec06f0321 0xbe419c49ff8af2 0x28460e689fe940b 0x79c0f288c313f1) (w 0x284e01584fc9187 0x1ab61df86ad0dc1 0x13f42ec818504a1 0xc542174a1589ea)))) (q (q (q (w 0x7342c94a178c36 0xb6c13886c89433 0x5144524a1b8056 0x286c27a84fd0afa) (w 0x2ac07389ff13c2 0x15f44e348a58932 0x1b0c36e8a190d5a 0x10ca50ec3bf0dc6)) (q (w 0x223250fc3eb087a 0x13d427e85d9030a 0x288650e837306ee 0x229407f4a238652) (w 0x1cc10283bb0202 0xca41cc84991446 0x3fc0c38254840b 0x288e0158100914b))) (q (q (w 0x1a0c0a2806f09fa 0x176445280e301ce 0x1b7450c89e1138e 0x1b0e1df86e30d86) (w 0x39c34186ed0951 0x17640a288a501c6 0xddc27a84fd13c2 0xe64361835706e6)) (q (w 0x1e3c10282090652 0x13da102c4cf09a6 0x4ec1ad86dd8afa 0x9dc16a8a0904e2) (w 0x278415382b9142a 0x283c05e80ab01ce 0x1dc1dc810101fe 0x12641cc81831442))))) (q (q (q (q (w 0x289633787aa8dc7 0x13bc33f812f0bb9 0x266418688eb05aa 0x1b2c36d81fd0b52) (w 0x27fc37a845908b6 0x2ac1cc81cd0b26 0x1dc07f80e70202 0x13d416a868289df)) (q (w 0x2554254857d0dda 0x1a2c13d86b2944f 0x93c16a8a298572 0x28ae055819109fa) (w 0x1a2c516c2a10d65 0x28ac0c281451356 0x7f41018a2706b2 0x2ac07384ef13c2))) (q (q (w 0x1dc1dc810101fe 0x81410486e3144a 0x134c26783990f1e 0xd662d38664840b) (w 0x1b0c1ad80771361 0x8241538a1506e6 0x1fdc1cc8499141e 0x176428e44ef8e96)) (q (w 0x22943f781870d87 0x38417c831501fe 0xfac21e8a1f085e 0x87413d826c8dc7) (w 0xb5434586b30542 0xbe422e845b11d6 0x384073843912aa 0xee408080ff0156)))) (q (q (q (w 0x80c37187a900ee 0x13bc401861903fa 0x1fdc3a587bb07d6 0x133c24a8399040a) (w 0x95a102c78f09a6 0x642136c1e703ca 0x15e44f4445b828a 0x4b4097888c89df)) (q (w 0x197c324867c8dc7 0x4b409581908f1f 0x27a6264878e9357 0x163450ac1c90ca5) (w 0x162c16b88ba944f 0xb4436f83be9457 0xf7c13e83fb0d66 0xe64277895513de))) (q (q (w 0x155c2e74a2f89a6 0x16a428d873d0b56 0x1b8436586db0612 0x162403b83bf0e52) (w 0x4c43a789e11356 0x7f4517812d000a 0xe641da8a2703f6 0x165068a2b09a6)) (q (w 0x162c1b989170c99 0x215c319892a8a37 0x134c28d839909de 0x25dc1df46cb93e6) (w 0x26ac27c807705b6 0x1b2c000812b0262 0x146c1cc8a2703fa 0x39c470400189a6)))))) (q (q (q (q (q (w 0x13bc4f986b1018e 0x40407f89ab0156 0x14000807303fe 0x61028a2713d2) (w 0x133a098c13b1411 0x12c28e40018002 0x7a40f2829a83ff 0x1bc0678100840b)) (q (w 0x1b8627284f68db7 0xff420082d70f0d 0x245e1d085168e7b 0x1bc5114977873a) (w 0x3fc05582709357 0x28360c481450202 0x13e20ffc04903fd 0x1aea511c1450056))) (q (q (w 0xdcc16d46bb91c2 0x28be2618802944f 0x642518c4e509e9 0x5145094a3380ee) (w 0x19fc50689fc9427 0x1b624fec6f50df6 0xdfc27e4a0d876e 0x2fc4704a3586f6)) (q (w 0xfac4f54a378db2 0x271c1fc84f49473 0x28ee1bf8a10938f 0x1abc15186ff06b1) (w 0x1b842e8857d10ae 0x21d251eca3509ee 0x40444680bd04be 0x28f409d8189030a)))) (q (q (q (w 0x114424f8a3b13c2 0x80c0fe80010306 0x1ad437d48758c12 0x198a4f0c5791432) (w 0x198a51fc57f0af6 0xedc1cd89c70ba2 0x1ad4364847310ae 0x9dc15c82a313c2)) (q (w 0x62408080bd1412 0x7f40c1813b0256 0x28fc26883750406 0x28ec15188609483) (w 0x174447e4a4393c2 0x28fc52184f70dc2 0x17444f084f69487 0xe6c33486630546))) (q (q (w 0x1b8c4f0c3751486 0x443a84d11482 0x271a43ac20303fa 0x199419c85a709ca) (w 0x1b1415186390096 0x1b6442b8a370dfe 0x10f43d446c58d5e 0xcec30783eb0822)) (q (w 0x1b1423c837b0f76 0x51407f8101017a 0x127c51d8a3d0312 0x7f423684cb08a2) (w 0x271e3a587f70406 0x28ee15186390ccd 0x27862688a4113c1 0x443a874b138e))))) (q (q (q (q (w 0x286a43ac20303fa 0xdfc27a49c787f2 0x11cc240835a9483 0x3fc07180e704e2) (w 0x291605f89c69487 0x155c523c3150a55 0x13940ff4a498b56 0x29361f584149497)) (q (w 0x13f450c80bf13f9 0x3ec03b8187148a 0x27f651a8a0b01fe 0x1fea522c2770571) (w 0xa8435887f70cde 0x238412182770572 0x40407180e7017a 0x4ec0c4814501fe))) (q (q (w 0xae2527c20303fa 0x294e1508a5184f6 0x286427b857d0d66 0x7f4138868b0df6) (w 0x21aa52aca350406 0x38c52a8a5780de 0x97c5278a0b13fa 0x27f643a80010306)) (q (w 0x27f43a5866f0e9d 0x1dc19c487590ea 0x13441cd866293fb 0x15e436e4a4f893e) (w 0x16340e4864e8dbb 0x296615182b894ab 0xcea52dc03d0581 0x22b452a4a5d877a)))) (q (q (q (w 0x120c43a48ad8b1a 0x35c37740018002 0x10d44128411062e 0x1e7a43ac3eb087a) (w 0x3ec03b80bd13d6 0x28a24f5c3eb01fe 0x1f9c08082a700de 0x21d42088619017a)) (q (w 0xfac39c87df087a 0x27ac07380e301c2 0x1a2c51682b89453 0x1dc08080c7021a) (w 0x38c0738a290f3e 0x1f7c0fe820313d6 0x436304846d0e72 0x1ec2514c067125d))) (q (q (w 0x120c3f2810d08fa 0x26ac16f410d8002 0xbe403b83b9066e 0xfac50f84390f3e) (w 0xa40c849ab8f62 0x1f74080816f145b 0x26ac345861b00de 0x28a439c80e101c6)) (q (w 0x87c037868a9357 0x1b244d588a501fe 0x1ce43ef86b50d66 0x80c0fe8a531452) (w 0x1a840a68a0a914b 0x26ae35986b10d16 0x177433283df0951 0x9a40b784e70b4e))))))) (q (q (q (q (q (q (w 0xa8410e82b904a2 0x26cc4d586f10e0e 0xe6445286db136a 0x80c26784d3092a) (w 0x1ce43ef822903fa 0x139e2c8864c8953 0x12a239cc1cd1429 0x19aa000c001021a)) (q (w 0x1bc0ca410d8b56 0x25143d144a9828a 0x1034504843d017a 0x18241f5813b0592) (w 0x1fdc3da86dd09ea 0x22960c185790afa 0x26ae1f5843d1071 0x11b424188a50d09))) (q (q (w 0x423e82bf04ee 0x26ce06c86f6914b 0x26d630c85ab0a65 0x4040ca80bd0261) (w 0x282e0998a5a8263 0x285607084950861 0x26a603b89a90579 0x3fa098c1830261)) (q (w 0xddc45d4a5393b2 0x1b941df4a5586e6 0xf84033807311c2 0x295406583fd0202) (w 0x1b6c26984cf0732 0x1243c346e5935a 0x3fc0c983fb0af2 0xcec52a83b71176)))) (q (q (q (w 0x6540958101019e 0x94a095c07705a2 0x1b743424a5b84c6 0xefc34b86e88d0b) (w 0x1a6a045c3790116 0x2b422e8105000e 0x2f407d808b0222 0xa24342813b1412)) (q (w 0x98c098806700e6 0x60c15f82bd04ee 0x133c1cc84a9135a 0x2294000800789a6) (w 0x1992045c0011352 0xe2424941118c72 0x4ac372445d8826 0x16b418d83b28257))) (q (q (w 0x18e626080910796 0x183c4f580e110e9 0x19bc4b187e48d0b 0x1a6e00c82c28d2f) (w 0x1a5e04580010d2d 0xaf434b82a70fcd 0x202a000c08b0002 0x1642045c37306ee)) (q (w 0x169a34bc6d70df2 0x3c37746e58e0e 0x19ac0bf84388dd3 0x14ac2f885f70986) (w 0x186c0c189b50b56 0x1ec40c5878a82ff 0x15043ee861b0d0a 0x1f9a342c5470e1e))))) (q (q (q (q (w 0x1a140bfc17f1116 0x15043ee83150a6e 0x1a1600085470e1e 0x10f4377c929085d) (w 0x1e2c3d8487587d6 0xc5430d818b10ea 0x1c3c2a385410fba 0x14dc342846d02fe)) (q (w 0x151c2a087dd062a 0x1a0a000c0010e1e 0x14d4366816708b6 0xbe428785ab061a) (w 0x116e319865082ff 0xd6c15f8a1908e6 0x282413882770df6 0x13d427c813b028a))) (q (q (w 0xee40bf87c309ca 0xcdc19d804b072e 0x104416485ed0bee 0x1cc40c1860f081e) (w 0x2ac05e85470f8a 0x1e1c52183fa82ff 0xedc1dc83370096 0x3fc36d89db05a2)) (q (w 0xd6a342c54700ee 0x21d605582711376 0x23f44f48499141d 0x13e410185d109ca) (w 0x21d40a284a91426 0xcec02583970772 0x5fc16487cd066e 0x2f434287ad081e)))) (q (q (q (w 0x112c03b80ff0202 0x1f1439884c90f36 0x5fe00087c10a8e 0x120c254c66f0f95) (w 0x7f410186ca90eb 0x1b2e4b18547099e 0x1cc443a866f0f96 0x229613e8a5890eb)) (q (w 0x26b60fe82030d65 0xa2c4dac2a910ad 0x22944d682bf057a 0x11fc2388a4f0dae) (w 0x151c4f049db8c62 0x4024f0c20303fa 0x6240a280ff0d8a 0x7f42a38a11147a))) (q (q (w 0x132c228849f0406 0x1b1644589db13c2 0x276e3e287310902 0x28824f0c2a90579) (w 0x12644f480070412 0x276c26784d30732 0x151c1fb88750f9a 0x5fc19480010f82)) (q (w 0x133c00284a890eb 0x151c32f847d0256 0x443a87ad0f82 0x1cc423c86c4800b) (w 0xe6435646c58f8a 0x133c2698a550412 0x1f344de86c50256 0xca443a87ad000a)))))) (q (q (q (q (q (w 0x1f042a387c502fe 0x1cc436540058002 0x1f04002846d0952 0x292c2d3417f8002) (w 0x238438282a30222 0x1b5c42b80ab018e 0xee407f81010db2 0x80c0fe854700ee)) (q (w 0x2f432d8a088d8b 0x13f409d81890202 0x283c3628a1d06e6 0x1f1439881830412) (w 0x133c24c84d30732 0x1f2c1fb854708da 0x1b144d480068d8b 0x281a003c54708da))) (q (q (w 0x1eb4342812b14aa 0x5fc3e689e9000e 0x11b426784d30732 0x151c3e28731000a) (w 0x1c0a000c0010f82 0x1f1c00c800f002a 0x1e4d8835a800b 0x194a095c4cb0675)) (q (w 0x27b4146817f8b16 0x1fcc2698399051a 0x1b1603981928d0b 0x134a365c58b0c99) (w 0x9dc44447318772 0x1f8c241868490eb 0xa9415e46858002 0x9f415082b89353)))) (q (q (q (w 0x27a624184ce93b7 0x1dc09546858d0a 0x80c36588568257 0x127c24c82bd03fa) (w 0x1b2e4f982a70c62 0x1a143188483108a 0x43f187f30e8e 0x27ae2f8866a8d0b)) (q (w 0x88c06b891f1339 0x97c4f188250c1e 0xfac4128749092a 0xf3c170834c8e93) (w 0x10d425c804f0e56 0xfac30c880f085e 0x1db4098499d862e 0x1db61f584388263))) (q (q (w 0x215a4f1c47d0f71 0xf7c1fd49ed9476 0x283e33787fe940f 0x1fcc3a38481000d) (w 0x1e24c849f00ee 0xd6c03b87471361 0x1c26983b90fe6 0x27b2003c49f0932)) (q (w 0x1d1c239820303fa 0x4c450788010fe6 0x15242688375076e 0x200400380770fc6) (w 0x200400384cf141e 0x434287a7141e 0x19c065873c800f 0x1e2c3f9874700de))))) (q (q (q (q (w 0x1d2621e87488263 0x1fcc3a384791401 0x12643a487b90262 0x2792098c183093e) (w 0x2744267846d13aa 0x20c44f183eb087a 0x1c09884cf0ffe 0x1a1450788010fc6)) (q (w 0x94a000c0010f92 0x139427c4007913a 0x1a160b781908263 0x14723a3c3770c99) (w 0x139429e8999073e 0xfac50b474982de 0x4640514831887a 0xbe42184119814e))) (q (q (w 0xc541a9489d81c2 0xf3c39549b18aae 0xe2417a49e3878a 0x35c4f2c4110826) (w 0xd9c2494a018016 0x19c444487aa9423 0x22042368649134e 0x280437980d90822)) (q (w 0x10fc219842f00ba 0x1bce30a860307d6 0x11ec15386cb100d 0x28761cc84ce942f) (w 0x285c510c6710f55 0x220403b87a30e52 0x1e7c00086f30f32 0xa9c40346f380ee)))) (q (q (q (w 0x11cc24086ac8e53 0x1dc3948880947b 0x1bcc24a84c30f56 0x14ca379c0770002) (w 0xb2419b4a438b5e 0xfac21f8a5294b3 0x26fc2064a538c2a 0x298600a8a0a94bf)) (q (w 0x104c1c4800f05e9 0x120c4954a638822 0x127c24c86d69257 0x9f44d6866714cb) (w 0x1cb416681930572 0xa9c31885490f6a 0x152409586ca94cf 0x1526533812b8cce))) (q (q (w 0xa9c31887b50e5a 0x127c38283588d97 0xa9c166872914ca 0x1b2c0b4812b0c62) (w 0x18c415387b50e5a 0x4ac0b785488257 0xa9c3da872d0c62 0xd660fe89a88257)) (q (w 0x152624f84990db1 0x253a365c3b709a1 0x19c43de812b8256 0x452987990f62) (w 0x11b4269472d8de6 0x294e10e82509353 0x2772398c4790e61 0x1ba24eec7fd0032))))))))) (q (q (q (q (q (q (q (q (w 0x1cb2374c7e1002a 0x297a396c6f30f16 0x1ef252fc3eb087e 0x280c5314a678986) (w 0x10d447d87aa94d3 0x299c1f5843f0986 0x10fc2084a678c2a 0x19c43de4a6b87d6)) (q (w 0x1bf406c8a6294db 0x299c07984bb0982 0xb241f5843f1402 0x1ff4301849514be) (w 0x19c43f34a678986 0x24aa533ca6d14ce 0x19dc3d48a6f8c62 0xbe446a843494e3))) (q (q (w 0x297c53882c911d6 0x185430183eb087e 0x1e6252fc4950002 0x45338a5f0256) (w 0xfac21f8a688257 0x1f843d884bb0982 0x1bcc00086030256 0x4ae379878b0e5a)) (q (w 0x134a379c53d139d 0xbe421c472d8776 0x9dc48249cf81c2 0xc5c34d478d8f1a) (w 0xa3415c469b861e 0x299e06b82c294bf 0x2534c3eb1049 0x13042174a718ce2)))) (q (q (q (w 0xb8434d4a73861e 0x104c50f843508d2 0x88c06b80f10176 0xd4253aca6907d6) (w 0x1a17bc86305ee 0x3c437e8007854e 0x10bc21a849501c2 0x29bc37b4a778c2a)) (q (w 0xd8c2494a798dfa 0x29d45358a1f08d2 0x88c06b80f10176 0x180c2648a79002e) (w 0x110c1f5886514d2 0x23041b744698c2a 0x4de16382c3026e 0x35c53a85850ca9))) (q (q (w 0x274409b80170446 0x29cc4328a7708d2 0x185430183eb14d2 0x7dc47344698886) (w 0x218a0fbc5310a56 0x1edc38a801500fa 0x1f41ea83528e2b 0x2304464871e9183)) (q (w 0x125426087150cee 0x3cc432843107e2 0x1c562218615062e 0x29d63dd8a6f0f79) (w 0xfcc07889290865 0x20447483549253 0x29bc38f48e987aa 0x24a453c88e90e42))))) (q (q (q (q (w 0x19dc53a847d0196 0x11a438a84430c2a 0x4314812b14e2 0x13ae2c284ea8e2b) (w 0xd2a043c08705ed 0x11a217bc3530066 0x11ec37744698ce2 0x38400388030f7a)) (q (w 0x1bbe2178435092a 0x1fe2474c88b0f79 0x23a42bb8741142e 0xfc44ee86e9001e) (w 0xf3c00582090dde 0x60c04382f7078a 0x232440140878132 0x125410488e91116))) (q (q (w 0x21e04380f30862 0x222c3f386f30fe1 0x21c17c83150412 0x110c30a86770ce2) (w 0x4ac314871508d2 0x35c20940878002 0x180c043896888d3 0x409584430c2a)) (q (w 0x4ae47b8430810f 0xb121d8c4630761 0x18c433146e987e6 0x29c453787cc8ddf) (w 0x19dc3e546f3810e 0x21c00086f30e2b 0x21e047809e8003 0x134204fc07514b9)))) (q (q (q (w 0x1bce1db8335073a 0xafa3a0c06901fd 0x42c09248e98516 0xa9410282bc9253) (w 0x245e17e891692d3 0x285e166858b09e9 0x297601486a10291 0x2534108820d0385)) (q (w 0x130c3354a718b9e 0x29de17c842e94eb 0x6b253cc38b05e9 0xbf419a4a7b82f6) (w 0x25de4bb84d085fb 0x1be253ec5ab14e1 0x29fe2c882dd0d8e 0xa34329837713dd))) (q (q (w 0x27be26784d309de 0xb5e2c582d71015 0x942405ca1d09a5 0x95250ec2a502e6) (w 0x1ac4345879502ea 0x202c4f74a818d66 0x145c0ba830893df 0xe6c1cb85169507)) (q (w 0x27ba4bbc977150b 0x156453e49ef8906 0x2a1e37f85a894fb 0x2a262ac85ab0b9d) (w 0x10ba545c207057d 0x7440a44a8d8972 0x292630c8a48951f 0x2a4616c80cf0801)))))) (q (q (q (q (q (w 0x14ac549c95f0a59 0x193a54ac6110cbe 0xb940b04a97850e 0xd41c8808c9533) (w 0x23605080a503b2 0x104a050c3a9064d 0x162428440a58c02 0x262e028898a83b3)) (q (w 0x18b254dc5990a11 0x159c4c04a9d8aaa 0x10cc1d48324953f 0x12544214aa1886a) (w 0x1d5c29f87609547 0xf42808160954b 0x2a661738a98954f 0xb7633f86c105b9))) (q (q (w 0x2012360c3ed0829 0x564283480592f6 0x65c296497b8b36 0x13a42834aa98a56) (w 0x2ab61f584349557 0x2abe2248a99081d 0x2ac606c80d70dd5 0x2aa2343c2d10d0d)) (q (w 0x2ace309854f09d2 0x1cec07280e904e1 0x103239dc6d906b6 0x110c3164ab587d6) (w 0xb4427c4ab78ace 0x1114172840c9573 0x11c424b84ce9577 0xa2c39c82be957b)))) (q (q (q (w 0x114422c83fc957f 0x2b0627485fc88b3 0xec2084ac38bfe 0x2b1e3008ac5881a) (w 0xd54564c5c50a11 0x2b360b782549597 0x2592567c0cb01f5 0x32407d4ad1851a)) (q (w 0x2b56146888895a7 0x2b5e21985df0821 0x43256cc3d309c1 0xc44295410d8c2e) (w 0x2b7630b85b515b7 0x291a4acc4af12b1 0x185c53e4a478c36 0x21e6069887894fb))) (q (q (w 0x152c19b4adf842e 0x2b8e30d843495c3 0x20e2572c1dd02b9 0xb9420948398c36) (w 0x2ba618a835095cf 0x20a24cfc607133d 0xa9c15b4829842e 0x2bb603a810095d7)) (q (w 0x2bbe21983a90869 0x2bc630a843f0865 0x104a579c2a70571 0x6c257ac4110712) (w 0x11742084af78426 0x2be62d785ce88bb 0x10ca57dc2090579 0x10c202ec42f00ba))))) (q (q (q (q (w 0x2bfe0798afd863a 0x18541f5843f00b9 0xe941f880149603 0xd4c43184350862) (w 0x14402d86150886 0x2c1607984389607 0x2a52583c05b0869 0x3ac1294b098b56)) (q (w 0x2c3607580fe9617 0x2742573c60b15cd 0x27461f5843d0c0e 0x210a18ec31d0871) (w 0x1cc0804b0f8966 0x2c4e1f78ae69623 0x14ca58ac4e90a15 0x94a58bc61b062a))) (q (q (w 0xfc402e4b19854e 0x2c762ae862c9637 0x18540fb8b030a61 0x13a4581c55b062a) (w 0x40444384d2963f 0x2c86172834a910f 0x2c8e18783c50ac6 0x14b2592c325085d)) (q (w 0xb9455a4b2791ce 0x234e1f888d2956b 0x1412594c3f10865 0x2b942824b2b8bee) (w 0x2b962f285f70a16 0x16a2596c59b0a11 0x181c2064b2f83da 0x16ec2834b31891e)))) (q (q (q (w 0x2cd6236865c9667 0x142a59bc59b0a0d 0x207412a4b398812 0x10cc19086e89677) (w 0x211a374c61b0862 0x229a423c321011e 0x287412a82a10156 0x14c1934b3d84a2)) (q (w 0x2cfe1a583550756 0xd6a5a0c6170a55 0x26aa5a1c37f08a2 0x185c29949ab8c36) (w 0xaac4da4b458b56 0x31406a8270936b 0x35623d8904818b 0x1a361f780d70d19))) (q (q (w 0x3ac5a3c81d04a5 0x2d411b82269693 0x8de3058ab4844f 0x2a3630c83f11519) (w 0x108a41fc48d107d 0x2ad60778255009a 0x20225a5c0eb04a9 0x3643a14b4d893a)) (q (w 0x10f453447438c1e 0x2d3e2c484f694d3 0x10825a8c3151325 0x13a4524483d907a) (w 0x2d562fd824896a7 0x2d2a404c0eb1011 0x2b9a096c12f025a 0x211a097c3eb087a))))))) (q (q (q (q (q (q (w 0x1b8c3a7484780f6 0xe2c1794b4b8cde 0x2d662b7862c96af 0x2d6e318849d0cc5) (w 0x2d325aec49d1089 0x120c2694b4d81d6 0x2d2c4f7874a96bf 0x1d3c33a8735025a)) (q (w 0x5e4521412d8dc6 0x14b41d583228dc7 0x1d2e06482308e6b 0x1d3e30582e50829) (w 0x2262449c2771125 0x226652783970ba6 0x2c22521c3b509a1 0xf41794b098aaa))) (q (q (w 0x29ae3008a6a9697 0x2c3a578c3eb15e1 0x10f411b4b0f8882 0x1c9e2228726846f) (w 0xa6a4cbc539132d 0x14e4525429b8a72 0x2aa63098aa89497 0x2b0a55dc60b1575)) (q (w 0x183c4e94ac38c26 0x211e079884693a7 0x2d0a591c43d1645 0x15643714b438af2) (w 0x2d8629c86e08dc7 0xb5a500c60f1401 0x15e42ca42d7890a 0x267621e899c8b2b)))) (q (q (q (w 0x4c24ccc53d1331 0x71c4564b638a7a 0x28461ae8a10915b 0x37606e800b01bd) (w 0x37e29785eb0a65 0x28aa297c3ef1401 0xdd452a4533890a 0x146e1ba851a9403)) (q (w 0x1f72045c4850115 0x25d2515c5410a8e 0x50c42849758162 0x11bc23c835a94ab) (w 0x22d627288b496cb 0x275e09680c713ad 0x2a92530c01914c1 0x14e445a4aa59312))) (q (q (w 0x2ac0ff88a6916b 0x8c411681e704c6 0x85c4598255031e 0x8b2453c12d02de) (w 0x85c453818f0392 0x8411848a782de 0x14f40c88217114e 0x229e0a184e502de)) (q (w 0x5c60b880670321 0x1be216ec12d05b9 0x1dc07e4b678dbe 0x1dc3c54b6981d6) (w 0x2db61c48b4a96d7 0x2dbe1f280e50845 0x1aec1054b7185fe 0x243428c46bb825a))))) (q (q (q (q (w 0x2dce0f481e7121b 0x2dd601e850105e9 0xbfc28b4b7795ea 0x3f25bdc4e516f3) (w 0x2ac50d4b7d81d6 0x2dfe096810101fe 0xd425c0c0e50841 0x1bb42534b838aae)) (q (w 0x3645334b858d5e 0x105419f841094cf 0x11d41fd4b8794ce 0x4b413882dd06b6) (w 0x3b410f825485bb 0x121448083fa9713 0x2e2e0e3814c9203 0x2cea0a6c69f0299))) (q (q (w 0x120c38f4b8d81d6 0x2e462db866a971f 0x13e427a81d10b25 0x10ec5984b938bae) (w 0x13c02984309663 0x12cc07886e8972b 0x25ca5cbc0170016 0x19924b9c61b062a)) (q (w 0x1b4c1854b999036 0x178c2fb84148da7 0x13441ba84ce9737 0x23f609688fc86eb) (w 0x1e424bcc12d12f1 0x4b433f4791825a 0x1a0e09686828cff 0x9c23c3c12d0f0d)))) (q (q (q (w 0x4b44704271825a 0x1a2e096868a91c3 0x1ad2359c12d0d65 0x4b435846b5825a) (w 0x1a2609686888d63 0x1cf20dbc12d036d 0x4b44f6473d825a 0x215e096885693db)) (q (w 0x271a4d6c12d1359 0x4b451b49c7825a 0x286e0968a1a946f 0x2a023cac12d0f29) (w 0x4b439d4a81825a 0x2cf60968b3c8e77 0x3124dac12d1369 0x1aac0bb40c5825a))) (q (q (w 0x158c447412d8d16 0x2e7e34586b2973b 0x2e863d483bd0e3d 0x7560ee81d50b9d) (w 0x1a4603c867f0d21 0x2e8e0a5868b0d45 0x184630886130fe1 0x6400780150e15)) (q (w 0x9c41ad4ba58faa 0xafc15089ac974f 0x176428c4ba98572 0x4d44844bab84aa) (w 0x1ba419284309213 0x5ec1908530975b 0x125c36c4baf8c36 0x7a42d34bb18936)))))) (q (q (q (q (q (w 0xb2e1658ba69767 0xb9c207802f0699 0x183c06c8414976b 0x2ee610b8b0a976f) (w 0x141a5ddc5551551 0x16041b185051696 0x12744034b4b8b0a 0x2efe2a6852c977b)) (q (w 0x14aa585c2151615 0x16142c1852d00be 0x1b64367830a9783 0x2c161908b049787) (w 0x19925e2c16f0325 0x182c2824bc792f2 0x2f262c2858105ca 0x2ade30a85ff156d))) (q (q (w 0x185458083eb1649 0x2f2e3308256964b 0x1f1a5e6c2f901bd 0x14ac0b3861b1142) (w 0x22862c2858301be 0x1b4a5e7c0010ef9 0x1ad437246d384e2 0x2f4601d82f28dcb)) (q (w 0x24ea5e9cbc111cd 0x24ee296852b02ce 0x160c2c28a470f8e 0x2f5e5548ba497ab) (w 0x14b25ecc67b0fa9 0xa3415b4bd397a6 0x19e43fc81fb054e 0x24a25edc6750ffa)))) (q (q (q (w 0x131c008805b00ae 0x2d0430d82b311ce 0x7042c1852b01be 0x2f6c2c2836d06d2) (w 0x2cc1614057837e 0x3ac00342b38076 0x2f6c3ea836d893a 0xc8459349298ffa)) (q (w 0x160c49487c70c36 0x15e02b8585037e 0x160c02b861717a5 0x1eda02bc1bf0b0a) (w 0x2e9a477c43b11de 0xa343fc49298732 0x15e2e58056964f 0x21042834ba78ab2))) (q (q (w 0x16040e081bf0fc2 0x222c3fe48418b0a 0x205c1284bdb83f6 0x19ac14f82bc97bb) (w 0x160c2c38bdb0c2e 0x270c47f4bdf83f6 0x2cc25f0c0eb1387 0xa9c4064b3187d6)) (q (w 0x203629686170ffa 0x17c19087c7174e 0x2f7c24a85850b06 0x130c5ef4be385f2) (w 0x2f9e44f87fc97cb 0x59c5ef849517ca 0x186c2c185850a5a 0xda45f18323174e))))) (q (q (q (q (w 0x160c5d380de97c7 0x66c5a08be6974f 0x16142c18ba702ce 0x15e5ef849500ae) (w 0x2f8c2ab852917a9 0xc543e3880d00ae 0x15c17c8be30aae 0x16142c18bdf092a)) (q (w 0x91c0d0824a80af 0x9dc07580fb017a 0x17bc0fd82bf0337 0x23643fe86190f8e) (w 0xa1446241a18bbe 0x1d2e09d874a8a53 0x6860d085290ef9 0x215a406c5cd06a9))) (q (q (w 0x29d43fe4ba7854a 0x18344204a75854e 0x182459348418fc2 0xa40a44b278efa) (w 0x1ac452e80fa97ab 0x73c07582530542 0x1f5252ec1830aee 0x19ac24a84b709a2)) (q (w 0x161c14f82a70ffa 0x2c2c0cd44b78b06 0x1df43e388c5164e 0xf8c20f4b0b8a52) (w 0xd3c36b849505f2 0x1ff41da8a850cd6 0xa8415384b70d66 0xdf40e98b0b053e)))) (q (q (q (w 0x297427c84f70592 0x13942bb85830b0e 0x2c9c0cd8215143a 0x1fac4208539118a) (w 0x684294877d00ae 0x1fc35f4bdf8f8e 0x88c5ef81a9130e 0x231459382770336)) (q (w 0x6a6294877d0f8e 0x74c0db8a85150d 0x13dc15082a7096e 0x1e945bc8a5d1616) (w 0x66c10a8a1d0352 0x15dc3e388c5164e 0x210429c84e50342 0x15c3f585290efa))) (q (q (w 0x161c14f8a748337 0x7ec15e81a98b06 0x1ff20cdc19b0342 0x6860d482a70c32) (w 0x14fc3f08bc90f49 0x19c43fa41a98a72 0x66e5ed819b096f 0x2f12294c8e10a91)) (q (w 0x182c28346bf80ee 0x5bc361888c930f 0x29761458856943b 0x201235fc5410d7d) (w 0x68415e480585fe 0x3bc4c24a7583f6 0x73c15f4985860e 0xa944c288e10d62)))))))) (q (q (q (q (q (q (q (w 0x1f1c5c482bd0542 0x1fac0fd857714ea 0x63c0c9802300ae 0x1fac3b2854103f6) (w 0x1fac0b7819b00ae 0x12dc0cd876500ae 0x1ac202bc8d90ffa 0x11d4326419b8d42)) (q (w 0x1b0c12844b78c66 0x17bc12246a182de 0x12545ee46c38bbe 0x2a1e03b819494eb) (w 0x2c1a02bc5cb00ad 0x1ad438345cb80be 0x2c2e09d822c960f 0x2f62115c22b057d))) (q (q (w 0x932593c7b710ee 0x193a126c5850b02 0xa9c3344b798c62 0x290a5e2c49d0cd3) (w 0x1f543e385cf093a 0x16042c1844710e6 0x236a521c7fd00ae 0x1fe402b85810b06)) (q (w 0x18b452187b70cee 0x2f6246dcbd90ce2 0x236c30a87c716ba 0x1fe433887fd0c62) (w 0x2c9c3be48db8cee 0x1fe446d86030c02 0x2d7400048db8cee 0x18c446d82590eca)))) (q (q (q (w 0x19c43fe86770ff2 0xed443387fc9487 0x160c02b86710b9e 0x24dc4444b278b02) (w 0x8b20e0c1c1044e 0x7042fe42278286 0x1edc59387c707d6 0x290c3be828710ee)) (q (w 0x1894310858709da 0x16143fc88db0c56 0x70633886770ffa 0x2d2c5058aa3113d) (w 0x5bc3e383eb07e6 0x8d43b285fd16ba 0x1894310858704b2 0x1fe431888db0c56))) (q (q (w 0x160c55487eb0cee 0x161447186710ffa 0x7043f0824d0b02 0x227e14388a88c4b) (w 0x93409d86250efa 0x19dc3fc81c10fc2 0x15bc3b241c197b2 0xb5427c424d8382)) (q (w 0x11c436c88e1028a 0x205407480e5099e 0x168c2bb807701fe 0x93429b849d16b6) (w 0x15543f584e512fe 0x19c43fe867b0faa 0x15843f086770ff2 0x85411646258382))))) (q (q (q (q (w 0x21dc3db83eb0bfa 0x43be82870286 0x187c12685850b0e 0x1fe433d87d50c46) (w 0x7042b087e10cee 0x222a0e0c6250f8e 0x164192424d8412 0x187e16883fe80b3)) (q (w 0x1e52311c0eb179d 0x10c43e3462580e2 0x236e07180fa902b 0x177249bc0771409) (w 0x30410d80fd015e 0x2be19d82d511c2 0x25fe27c8a8f09e9 0x281624f85a30cc5))) (q (q (w 0x160c2e783b516bd 0xb7a505c0570b02 0x1aba16fc2710d92 0x7b42d486ff157a) (w 0x25dc4f7896716f6 0x15943f084e5142e 0x132433e865f0aee 0x7043fa853f0c92)) (q (w 0x18cc37d84e692cf 0xaf40fe88570d6a 0x27cc24a866b053e 0x186424184cf157e) (w 0x139e2bb85830b0e 0x139c4f7c0eb0f8d 0x3fc5af83b9076e 0x1d942ba807709da)))) (q (q (q (w 0xca42878a0b12ce 0x70432484c90cfa 0xc8c0d08a5e89cf 0x160c2ac8b411782) (w 0x185c194858506d2 0x2d041da89368343 0x16142c085830b9e 0x7043fa854b00ae)) (q (w 0x235c12782b8926f 0x188c03b80ff050e 0x3fc49b854d0fc2 0x1fac0d0876500ee) (w 0x1924264867d09ce 0xbfc40a41a18382 0x1fd429f833905f2 0x25c09144e78382))) (q (q (w 0x1fac07587c7175e 0x1d407f80e109ce 0x137c26e83d70e36 0x160c2e783b509ae) (w 0x16142c08369037e 0x2ba26bc67500ae 0x82c03a80ff1496 0x27e435881b70d72)) (q (w 0x13942bb88a5057e 0x1fd4143864f0b1a 0x1a2a057c6310382 0x1d407f885b1496) (w 0x1b7c2ee83c10436 0x27e442b86b308a6 0x13942bb88a5057e 0x1fd4143864f0b1a)))))) (q (q (q (q (q (w 0x2bc54286310382 0x139450b82871112 0x16944568b9e815f 0xa9c4d182bd1372) (w 0x1a41e0c8a50aee 0x741e0445380e2 0x10ec1f5841305ea 0x3fc52583630c1e)) (q (w 0x1fd408080bd0fc2 0x1a8c0a444dd8382 0x13e4345858d0293 0x1edc16880cf09ea) (w 0x4040558a4b09ba 0x7043fa832901fe 0x27bc3be87e109ca 0x1f843ea845301fe))) (q (q (w 0x137623a8a0688a7 0x2bc22944df85a2 0x15642b287eb0fc2 0x1ff40c184d70a6e) (w 0x2e7a057c7d50cea 0x13415480290156 0x229407f81010516 0xafc47a82bd032a)) (q (w 0xf5c4fe871b0412 0x1fd42a58577076a 0x1bd2229c0770382 0x16444fc84d78d12) (w 0x193c15f837f039a 0x229431885771112 0x268c28a833689cf 0x6543c882b50056)))) (q (q (q (w 0x1df4504813b0322 0x139c13b82870516 0x3fc08080ab017a 0x1fd42a58577114a) (w 0x13b43b280770382 0x704194850f0aea 0x1ff43b284530b9e 0x16042c180570faa)) (q (w 0x12434589ac89cf 0xa1c46b885b057e 0x40407f80ab0aee 0x26b415f481580ee) (w 0x24de345885b851a 0x27f419d804b05aa 0x7043fa854b0aee 0x23d24b3c0ab00ee))) (q (q (w 0x14d43688167135a 0x160c20c861b061a 0x1fd42a585850aee 0xc3617c87eb0382) (w 0x1b4609f82030329 0xc3447e841d0f8d 0xc362bb804b072e 0x24da477c8ef12c1)) (q (w 0x183c47787c701d2 0xb2416882d50f6e 0x1df44b3830d11d6 0x40405580bd102a) (w 0x18c42bb88a501fe 0x1fac2a687e10da2 0x160c02b84530b9e 0x1fd42a580770b02))))) (q (q (q (q (w 0x2bc3b284e70382 0x6843ea86750ffa 0xf4c5af87d4815f 0x160c2b885cf076a) (w 0x6863d280570b02 0x292c43b8b7f1169 0x1fd407f862301fe 0x2f3a186c7e10382)) (q (w 0x133c3288497050e 0x1cc356863308e2 0x139428d8977061a 0xed42e785630fc2) (w 0x15dc2c1854116be 0x1fd43d280570b02 0x155c5e9430d8382 0x19f418687eb0c2e))) (q (q (w 0x16140df85830992 0x1d943d281c10c92 0x26b40c941bf8342 0x288c2bb868b0f22) (w 0x4043688a4b0156 0x13940e087f501fe 0x19c03783c0861b 0x1fac3b288a5061a)) (q (w 0x51416c84f88783 0x155c1e087e0828b 0x173c3fe85370ac6 0x6fc3ea83d30cea) (w 0x160c05787a50342 0x28f2057c0570b02 0x28ec268830d00e6 0x25dc2bb849d0a42)))) (q (q (q (w 0x1fac2b187e109ca 0x160c02b85cf0aae 0x2bca0d0c7a50b02 0x40dfc77d050a) (w 0x160c2e785630342 0x1ff43b280570b02 0x19e43ea87a50cde 0x28da0d0c0af0ff2)) (q (w 0x40402380270702 0x1cc04d809d0326 0x1c6c228849f0412 0xed41ea84d309a2) (w 0x1ff43b285770342 0x1fe433c87d50cde 0x1f1a013c7a5015e 0x1fac1da8a4710ce))) (q (q (w 0x9c29b85410b9e 0x16142c085830f4a 0x19bc3fe876500ae 0x2bc3fc86790faa) (w 0x2942013c1c10fea 0xdec26940478546 0x1afa04dc3b90676 0x1fd42bb8a65135a)) (q (w 0x9dc579409d8382 0x133c236865d0343 0x15d43028047013a 0x1ff42c085870a1e) (w 0x152c04d83290cde 0x1fd4013876500ee 0x1fe433c87d50382 0x12446b4047815e))))))) (q (q (q (q (q (q (w 0x4509877d11c2 0x127c24e854913fe 0x152c03b85770932 0x7043fa87e10156) (w 0x27b44d689e0813b 0xedc47e86370dae 0x1b4404e8a3b09a2 0x11c3f5854d0fc2)) (q (w 0x3fc33787fd0aee 0x1dc2a5809b0202 0x7043fa80270eca 0x2bc3fc86790faa) (w 0x12c0158528808f 0xed44fe833b09a2 0x2ac04d80470b9e 0x1dc2a580ff0202))) (q (q (w 0x19e43fe87d5004e 0x16042bb85830cde 0x1fe40e087f500ae 0x2102013c765015e) (w 0x33c3be8a371496 0x7043fa857701a2 0x2763038a38808f 0x2743db8479008d)) (q (w 0x1fe407f8101017a 0x161452387eb08da 0x236c47040478b06 0x15dc2a480d1946e) (w 0x1f82186c49f08a2 0xdfc3db8bc91462 0x194186847906f6 0x291c3f5804700da)))) (q (q (q (w 0x114424f849d0f8e 0xf5426984d10e36 0x1e942b885cf076a 0x15c2c285810b06) (w 0xb5401484f8861b 0x40452580ab11c2 0x13940e087f501fe 0x23843ca89c88703)) (q (w 0x15241c0807100d2 0x290426943c18aee 0x2112229c3b9059a 0x342273c4cf08aa) (w 0x1b641c0807100d2 0x25dc22983c109ce 0x6fa068c57709ca 0x6fe3f085651082))) (q (q (w 0x1c403486830d71 0x72419c83818416 0xae44dc82f91186 0xa9c4508099057a) (w 0x15642e783b507b2 0xca40df80d10fd6 0xda41b18583061a 0x1ff40c180570b02)) (q (w 0x1fe433c87d50cde 0x31445583fe81a3 0x1df423c8b650f0e 0x14e40d488410f6e) (w 0x1c6c03680650fd6 0x1e941ea8047148e 0x7043fa85850aee 0x160c02b85370b9e))))) (q (q (q (q (w 0x15140df40478b02 0x127c24e87c7008e 0xed426984d108a2 0x1f5406885370b9e) (w 0x160c33786790ffa 0x7043fa80570b02 0x9e05780270ff2 0x2382023c4850c99)) (q (w 0x238202bc6b102da 0x3a413840af87ca 0x10c45840c581ca 0x1a9a068c0eb008a) (w 0x1aca0d4c177036e 0x95a0dfc2a90546 0x11fc39641c182ce 0xadc0c288b2861b))) (q (q (w 0xda60ba898486c7 0xf060f581ef0a31 0xadc45981850459 0xed41a643d9842e) (w 0x22bc168883688a7 0x14a6302850689cf 0x15de15f8289037d 0x108a016c02d0329)) (q (w 0x16060628271060e 0x107c2c1c39f0ddd 0x19d43b545858946 0x188e50084d28b0f) (w 0x3f231bc58d0c9d 0x1340c846bf80ce 0x1c6e07480670846 0x134a396c6350c9d)))) (q (q (q (w 0x144c2ee476586e6 0x1e4615386648efb 0x64a3d2c57f0af6 0x95a3dbc1911716) (w 0x1f565cc87c78a2a 0x1b4c37684a7054e 0xaf23f0c39d0d06 0x18da2bbc9ad0aee)) (q (w 0xf4c1a546378516 0x1cb23fac5570fd7 0x94016472d84fa 0x1fe60108a2c805b) (w 0xa601080290329 0x1ff62bf857d0bb9 0x18240ac5571689 0x13a45a04061811e))) (q (q (w 0x1422047c54d0b56 0x177241bc5970ac6 0x1e02135c25104d6 0x16ac5df48418cde) (w 0x147a422c61709d2 0x19e43ed486782de 0x19e43ba48a18cde 0x22ce2a685049163)) (q (w 0x1fba076c0ed136d 0x22d60b3816f108a 0x22ca46bc16f0615 0x20b430288b389d2) (w 0x70a475c7770ef2 0x9c14b41c3804e 0x3e013800e852f 0x6200ac0270029)))))) (q (q (q (q (q (w 0x9c5314019804e 0x23d60138a7c91df 0x1a6a49bc02714e1 0x9c581469b804e) (w 0x26160138b1e92cf 0x24224dbc02714c1 0x8741354027804e 0x242627787f684d7)) (q (w 0x27c24e4c8450fa1 0x3c00d49ed8c6a 0x27c615286b293df 0x1bda4fec5d50c9d) (w 0xf0c4ee4a018032 0x543844a07879a 0xd2a384c00f0032 0xbe42114a0b8abe))) (q (q (w 0x6400a89ee9427 0x285e0a88b3693df 0x288e2b281511659 0x28b600780190dd5) (w 0x213251cc2b10385 0x2c2c284484d8bbe 0x28f632885890baa 0x194a520c58d0ca5)) (q (w 0x17541164a43850e 0x29462a98b14948f 0x280600780151401 0x298613c82830d65) (w 0x13cc523ca470ca1 0x20cc597899689e7 0x29c6180842294c7 0xac630b82b11721)))) (q (q (q (w 0xae2077c0ef14e1 0x5545284a7184fa 0x19407f4a518c1a 0x83410881c280cb) (w 0x2a3e1bd83fe94fb 0x404268806308a5 0x81610282ba88a7 0x5da15dc0151459)) (q (w 0x2e240768a2d83d6 0x2c0e09d8b4e9547 0xb2a585c4751135 0x33c13842cb85a6) (w 0x71c15f42d38186 0x14c258fc1cf162b 0x16bc29647358e6a 0x1e3623d878c964f))) (q (q (w 0x200a596c6710fb5 0x2d5c2834b2f8ce2 0x2d06169835a966f 0x21a2077c0ef0259) (w 0x184c58e48698196 0x141c01d8b56963b 0x26d45e34b4b8a16 0x2d5e05e850c969f)) (q (w 0x1b4a5aec15705e5 0x23fc332804d0a2a 0x1664171850896cb 0x2dfe251872896f7) (w 0xd441aa83a3064d 0x2e462d080de9717 0x2efe2ef85eb0a15 0x9525d3c2a1174d))))) (q (q (q (q (w 0x11d442b4bc182ce 0x15a44c04bc9890a 0x135e26b85909303 0x2f3e03182f9069d) (w 0x2e425e9c6a91761 0x19e43eb4b9185f2 0x52e0cd814a97b3 0x8ca0cdc2a113e1)) (q (w 0x17bc05d49f18046 0x284e509852a97b7 0x37a485c1431215 0xbe419b4bdf8b5a) (w 0xba40ad850a97c7 0x16e02d853097cb 0x14b248ec6051239 0xc445ef45b78b6e))) (q (q (w 0x70c01385b697bf 0x16b44ee45b78c2e 0x16b456d4be78b56 0x1b8629e86e095b7) (w 0x25e25c8c1671721 0x198e33386630546 0x2aaa157c2af1471 0x12f415d46678a9a)) (q (w 0x28e603380fe897b 0x64a09ec13d0459 0xdc4e2406b80d6 0x25ce2208972938b) (w 0x2f7a555c56316f5 0xdec4e34b7b8aae 0x2f7e3068be4938f 0x2c9256dc55715b5)))) (q (q (q (w 0x19244754b25887e 0x2e1e3078b8691d7 0x2a8a5b9c17316e5 0xaac0884aa38006) (w 0xaae51f88fc8223 0x27fa16ec78705b9 0xc4c1a748fd8772 0xf341e1800e97cb)) (q (w 0x5060a082308787 0x2a525f4c935069d 0x2a56274854f0b6a 0x1f425f5c70f0ead) (w 0x1d7a5f6c75d0a82 0x2fae3878beb0a8a 0x2fbe3b585410fe1 0xcf619e838305e5))) (q (q (w 0x2fc63f385390fe1 0x2fce3bb85390ef1 0x1b4a424c8490fa1 0x21a25fac49b01a2) (w 0x14e43d048698592 0x14fc3ee4bf78a8a 0x26423cfcbf70f3e 0x4d409c87510b56)) (q (w 0x6400782c69323 0x39407d4bf9802a 0xf261e484e081cb 0x25045fdc039081d) (w 0x252439d4bfd85e2 0x252603883b7065a 0x278213cc2791359 0x15444474bff83fa)))))))))) (q (q (w 0x1244395455189d2 0x1c435d4c018916 0x300e1db873a8d77 0x301627481571281) (w 0x301e13d82890d65 0xaf2604c38305e9 0x2f345f04c0b8402 0x7040758b990b42)) (q (w 0xa9c2ac81c181d6 0xf943fe81b6979b 0x98c0bb812d0d4e 0x7ac01180d1039e) (w 0x2ee412a8b7d10fa 0x1ff6075821710a2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920227353051177),(2,981902380337037398),(3,8523595798),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,810728206269186100),(19,1040433780048076967),(20,468400752277233669),(22,468412297619251205),(35,563017030879060045),(43,262460819450183666109136388100),(44,1035941177416278159),(45,74357498236005667501695111),(46,9076798002144061571207),(48,7305658333200229924999),(50,1476534279),(53,3837251556495415623687),(67,6493974569610130817159),(69,68725181653069),(70,66800826099900788803485832),(71,140203236565190),(77,468427692728459272),(78,9335043411426850447508),(79,468427692459982865),(80,1035950524204638342),(82,9187451443338951557268),(87,1787976886391980036),(98,224855966539780),(104,5838544903),(106,563003285440069692),(110,14228553877),(111,1071984270166769830),(114,5838635027),(118,5838979091),(119,2069021205924978773332687463792644),(134,1148555359436914878),(136,8523726907),(140,7674638251220450508936),(145,9371945884229978734734),(149,8191327264457340993574),(150,30829305680793252013326340),(151,1031442526463664276),(152,468430992873914404),(155,42041825443638678169279933591151755396),(158,270245118056177705),(160,238718270792957957),(162,3837377684775725506565),(164,14905203422929881440260),(165,262473513614020486333089488900),(166,14315123789751604518916),(174,810742502202318980),(175,1026919682631073957),(176,1026915284316102788),(177,1026919682362613892),(178,1026919682631049348),(184,468430988847120391),(187,10847144907794660253702),(191,563005484933161020),(192,126455515504774),(203,1121523314164293729),(205,222108462866476),(208,1548415),(212,262474118076930293647676858374),(219,1769972931565568044),(222,138551150108844),(223,1819524075560099884),(224,1044962115666501694),(225,102266259734690),(234,1071984268623061157),(236,1044961020786016365),(251,74357498236005667501834374),(252,131401304367238),(255,468430992672219143),(258,3837386693622704341039),(274,77078097897519442973646995),(275,454896551270432809),(277,29140279664661),(283,1031445275377049801),(289,846777897163456660),(294,8523161617),(309,53881573171238),(310,3288719382),(311,109413085282471),(312,224851335888900),(313,9076897086833086128283),(314,4026867729),(316,14905446626656480796713),(331,1139514621721690274),(332,16912982196),(333,544996034964398118),(334,9003056068993060806820),(341,4686022489958167199788),(343,140200551743650),(344,1148555359436914863),(345,7342691439533838475398),(349,981897982156013608),(352,887298196832829572),(353,896305396087570564),(354,950348591616016516),(355,124804368744580),(357,262470492295739760873408970758),(361,224855832305670),(363,68726255427661),(366,20771337617170997999964178229300871172),(367,30226244885681618611650564),(377,954875284611965060),(378,1026932878649892996),(379,8560262142083443769477),(382,3837386682078973206596),(390,68725986926609),(398,74357129229057803783684231),(401,963883583378350214),(402,1035941177416278150),(403,1035945575865442438),(414,954878033323925636),(428,385065),(429,1837526928123871308),(431,923326993851793540),(433,279256165802909733),(434,932334193106534532),(436,57181517570055),(437,986377388634980484),(438,8523620439),(439,119860593524899),(442,6510329933),(448,180754056774254434498985984009),(472,1144052860663341242),(480,468430992672546863),(481,1013429776953188485),(484,68010268698602297288294545),(492,34088887427113),(494,5839167558),(500,14757800630218742456338),(519,990910679573102740),(523,8389320789),(536,999917878962077846),(539,1013428127551529110),(553,65289410742128091543093268),(556,52232909922324),(557,68725651497020),(558,623995532539951399431013286036),(564,73752444949314404689027219),(596,140202094854230),(603,68726725238869),(606,9408843893572164190248),(619,32947139744644019507281964),(622,68725584339012),(623,563005484866117705),(627,3837377681477190885412),(629,15436906723),(631,8389484636),(633,37782953708079374922121269),(644,1062977070777794724),(646,712724),(653,563007134804615245),(656,69825498677335),(658,4899282966),(660,9335115478367811158180),(663,8412688192242479177875),(665,563007134804648013),(676,14610393321811267543116),(680,1040457422299799716),(699,1819524075560058921),(704,15089900570890291265540),(705,572025878461669447),(706,572025877991931983),(707,123706333446184),(712,1639370194458083372),(713,1639378441399271468),(714,37480722248671019093557292),(719,1135037413527748780),(723,1648378493358686254),(724,1648386740299874350),(731,631419546256495266526410383522),(732,1144045712428351662),(741,9076770979996205637767),(776,136905774579814),(783,454910297112125460),(785,3837377684226439815245),(786,218257957249033),(795,68727664844845),(796,127008023109777),(797,15053110685878018850874),(803,126456656355462),(810,626472017155209934741513322644),(817,38387896242240906133602348),(819,1099008066954502308),(820,8523726942),(831,213856219611140),(832,53332018872340),(833,216055242866692),(834,468430988847120392),(835,55531511914569),(836,1751958533056086060),(837,222652312633348),(838,959366236768223379),(839,9187509997278986576008),(840,21762140573662811898560516),(842,3350793),(843,32947139744651717431099436),(845,65894390187793823386845316),(846,3318043),(848,468430990793490473),(850,3350821),(852,3252519),(854,32039854998555396720361488),(855,1769972933713313868),(856,1783483730447679532),(857,1819512527466643500),(858,1842030525603495980),(861,1480737233094692327415693181001734),(862,3350833),(863,22541464928263),(864,9003002020299101733012),(865,1112492474403037348),(866,468400752277372945),(867,3318085),(869,53332622827593),(871,3252551),(872,468429889603969032),(873,30830486416546749686530052),(874,1806001730732277836),(875,1824016129241759820),(876,1783483732595425356),(877,5704589317),(878,58830852235300),(879,3318097),(880,486445391383175204),(881,1108012515215138985),(882,33551602663459632861003820),(883,80273342496875),(884,69823657410009289765077124),(885,756685010740740136),(887,69827377872990),(889,468427692862677060),(891,1134987379439861884),(894,1143994578694602878),(897,963850593599782998),(900,1035947774888738918),(901,1008886589873487968),(902,3837377668281373466665),(903,1026930674324283433),(906,136903559970902),(909,3837314625581896466439),(915,1031448024021803144),(916,8523849822),(917,1117012568181407864),(918,8389492795),(920,53332018831433),(922,609136625549358436973267959942),(924,68725651152941),(925,262471701406067351385574809604),(926,262473817100029646078455365636),(927,9371972920119111884869),(928,4899127303),(929,7859141737249454235781),(930,9371972920119112179817),(931,563017029805285453),(932,56631627472937),(933,11073396786),(935,8449599694789079015572),(938,8412616116501197168692),(946,53332488593477),(950,9076798001594171441302),(958,4501469469831491633191),(962,4612172464368527310884),(963,32039670540121858879045636),(964,6510256196),(965,696328),(966,455616642962511951453515063364),(967,136354475270269),(968,8523825262),(969,1116972980930379896),(970,26642407428),(971,495453140528414761),(975,1035953272043544681),(978,1040491),(987,722988418703555085364703068164),(995,499956188252192790),(1002,572013782290120726),(1008,1947346557761512175194606942601220),(1013,8560302678878136615108),(1018,8523409190730717511876),(1020,468396903785209861),(1022,459414994304696340),(1026,3837386689776091471910),(1027,69827377741886),(1028,6308946005),(1029,6510313551),(1030,8560262138234817355912),(1031,9408812373322977894601),(1032,468430990793293846),(1033,463922444504735766),(1034,1148544912062988454),(1035,69825297104947),(1036,4899127313),(1037,8254898198),(1038,51682885394454),(1039,9408839395470833500310),(1040,1121512863837200468),(1041,73752444949314405024301189),(1042,7969952822025367494789),(1043,8389042226),(1044,53),(1045,1144045712428294318),(1046,1067452076055625780),(1047,1067469668241670228),(1048,1040453574143418569),(1049,495453140528439366),(1050,1580821749363753036),(1051,1139536613296603300),(1052,8523368657784919367830),(1053,9076811512942943682710),(1054,572017632124526614),(1055,73752777004220180550230217),(1056,140199813152820),(1057,999917878962102407),(1058,140203236565158),(1059,1040449722765156487),(1060,8486529217774857560160),(1061,9371594577066536345673),(1062,1112492474403037332),(1063,8117540287063462060180),(1064,3557064724),(1065,136905774579798),(1066,139104663273524),(1067,32039854985043497118449708),(1068,9002970478057333629075),(1069,1819522976048431145),(1070,7933005284632488460420),(1071,436895894844112908),(1072,69825498669118),(1073,8560262140434176327816),(1074,9076770979996205916295),(1075,495453140528185385),(1076,13221158997),(1077,65541),(1078,9335052421375286984858),(1079,46733808001044),(1080,70126220762169645747732615),(1081,1121523864994226360),(1082,103912372674652),(1083,68725986992181),(1084,5704687666),(1085,69827377766453),(1086,4026966036),(1087,8523833382),(1088,136902620446792),(1089,74357940935342691024781490),(1090,563000534983155732),(1091,70125667436419618410561556),(1092,69827377725500),(1093,1040432),(1094,8523235366),(1095,8560320698775009566884),(1096,74357940935341590908985522),(1097,103913848479780),(1098,68725651243059),(1099,12818202662),(1100,572010484829134927),(1101,33551602663466231273193518),(1102,999917878961037335),(1103,8389042212),(1104,16979574880),(1105,434224),(1106,8523849787),(1107,477438192128532521),(1108,4026966052),(1109,262473514794756239832910438404),(1110,563007134804353069),(1111,454914145604223049),(1112,139100301295668),(1113,1099008066954502340),(1114,9408974510600371904551),(1115,81919790981188),(1116,130300517498972),(1117,3984965149814021595204),(1118,5839044646),(1119,54431530385428),(1120,8560262138234951311495),(1121,8523227183),(1122,1450044),(1123,9003056068993060806852),(1124,68725987065941),(1125,1148555905367113890),(1126,11879292981),(1127,69825498636358),(1128,434184),(1129,1108005919353659542),(1130,1237000),(1131,98530332314965985013850118),(1132,1450111),(1133,163859),(1134,69827377856604),(1135,604184865318429912086009036892),(1136,218254266122244),(1137,9187541525778134745284),(1138,68725651431484),(1139,95668787273862),(1140,8389001261),(1141,9334935305786890158132),(1142,3837377677628094857224),(1143,4949472509843348838667799039115412),(1144,563009333223538710),(1145,2751643665),(1146,77077728904088974469177506),(1147,10133946406),(1148,74357940935341591244529842),(1149,896271856083435561),(1150,307042076550432525621565923372),(1151,5839142982),(1152,563017029335531597),(1153,6510329941),(1154,563000536661000252),(1155,139654687867004),(1156,16912310364),(1157,55531041890345),(1158,495453140528119846),(1159,136901278285876),(1160,9408965512754617892927),(1161,53332488560657),(1162,68726725247027),(1163,3837386691975651647561),(1164,16711139452),(1165,1122324),(1166,1139538264443338916),(1167,9002839869819446468756),(1168,92368641007625),(1169,4899110917),(1170,9408965512754617868478),(1171,1148553160883396798),(1172,262472003637495232341699772420),(1173,8389607521),(1174,68725986992148),(1175,65543),(1176,1220630),(1177,3557081110),(1178,1122326),(1179,5172623587370298540432199551099042),(1180,9187586561773334503608),(1181,9076870068535266394199),(1182,572010484829044758),(1183,1024053),(1184,8560320698775009263749),(1185,53332622778385),(1186,4899282964),(1187,9371909852130196578344),(1188,2576128492272010149857897313017865),(1189,69827377766487),(1190,1148553160883421371),(1191,136903425753172),(1192,9076811516241478590614),(1193,1143993478645514281),(1194,38085074455495893823635532),(1195,130300517253180),(1196,68010194893611054185111712),(1197,712789),(1198,139654687866976),(1199,1121523314164293758),(1200,9002984003701568995476),(1201,1024048),(1202,69827377668156),(1203,9187519004480523280552),(1204,57181517684783),(1205,609133602681335011797570863156),(1206,4058752127208035762198),(1207,1121523316177813670),(1208,74357239914028594649227462),(1209,1040455223679312073),(1210,9076770979995400183955),(1211,468430992672825423),(1212,38387490413869084560539692),(1213,9003056068993060610221),(1214,8560302678878136598664),(1215,722988418740655753939327975428),(1216,9187586560124268249257),(1217,1121523316177961144),(1218,9187519006129790722216),(1219,8707908163813708046500),(1220,1035937873579024425),(1221,9076843046387410083975),(1222,1022420481855627428),(1223,1022418282630906004),(1224,127558852305022),(1225,1040457422433992870),(1226,136354542370936),(1227,544992186539229222),(1228,60480052568105),(1229,9335151509363249086587),(1230,77078171553884201188122744),(1231,9335065929974743187604),(1232,9076870068535266418886),(1233,69827377872958),(1234,138553900974141),(1235,138551887462461),(1236,14831853648),(1237,1040449725718405270),(1238,1819512527466668073),(1239,968371786755506323),(1240,8523368657784785150088),(1241,76170185763930494244798588),(1242,38387305887874955239481388),(1243,981897982156251301),(1244,507923),(1245,8523620443),(1246,69825498669141),(1247,14831853662),(1248,77078171589914098054824056),(1249,47833453936662),(1250,13221855373),(1251,3431418694817707868166),(1252,9408870925062982385760),(1253,68725986992208),(1254,468430992672604201),(1255,9076798001593969074199),(1256,1139528917520589001),(1257,8117540287063797440645),(1258,1117015317564457080),(1259,27179261958),(1260,9076798002144061571095),(1261,1024059),(1262,1144034165945630846),(1263,76775201828339497806086180),(1264,8523218991),(1265,1117012568382709880),(1266,604183655912936430039030988932),(1267,16912310332),(1268,8389402718),(1269,9408947493957323702462),(1270,68726054076475),(1271,981897982156111924),(1272,270245116042616837),(1273,8389361723),(1274,9408965508355497582782),(1275,1117010915222388856),(1276,69827176046639),(1277,69825296998447),(1278,68726724984883),(1279,4575283472122610548780),(1280,1135026966690889852),(1281,1220616),(1282,572024229798355023),(1283,9371959419221405409406),(1284,9150431836806961201300),(1285,69823436013043914066395305),(1286,119687567288490562035482697),(1287,140204376555640),(1288,138553499295951),(1289,609138438975003871652071751702),(1290,972895730300346391),(1291,9003056068993060544681),(1292,1639378441399271473),(1293,25390246441303524251942918),(1294,572014334193483817),(1295,9076798001594171465878),(1296,136902620463176),(1297,125907236135081),(1298,139101643718728),(1299,11953868506667541897220),(1300,335879),(1301,1035953266741813289),(1302,10847144917140509089798),(1303,1135029716073300092),(1304,486445941273698372),(1305,468414496172720164),(1306,468429892825489444),(1307,32039854985043494635094020),(1308,2751643655),(1309,8523595835),(1310,574473396463276071850569334837),(1311,8523702366),(1312,563005484933021741),(1313,68726725247029),(1314,1548350),(1315,563000534983155748),(1316,1148544913740849353),(1317,544992186538844167),(1318,9003002018100078477460),(1319,69827176439887),(1320,1040457421158785193),(1321,4161232934),(1322,55528894308372),(1323,335877),(1324,887266306096152584),(1325,33539064479766),(1326,309517049676330112222100930606),(1327,1024062),(1328,1819512527668027438),(1329,906210194384796718875747663942),(1330,14942434715138039472204),(1331,7859209291242790887558),(1332,968391031363379333),(1333,1121517267924459668),(1334,136903425769556),(1335,8523849825),(1336,8389115963),(1337,9076770979996205965513),(1338,122604069830694),(1339,9076798002144061571143),(1340,1067478469435760772),(1341,70126220726137000102527111),(1342,102266461036706),(1343,32946918275626545650696196),(1344,262474420308403212803259908100),(1345,6612337909034959122526872153948199),(1346,468430992672694351),(1347,468414496642506788),(1348,9408902454111483855017),(1349,4026900497),(1350,1148538315999994054),(1351,418881500093194260),(1352,55531511914501),(1353,616568497283720817802066059390),(1354,1148554809681158351),(1355,68727664902197),(1356,7859218307238809895077),(1357,1044961021390258340),(1358,9187586568371612352696),(1359,9187586560124268388536),(1360,609136020532996765652469596294),(1361,1324114371378741267),(1362,1035937876733272169),(1363,1049447026616762533),(1364,9187550532977523703905),(1365,125907840344228),(1366,9076770979996407218326),(1367,616560638343416474999018791060),(1368,7859128219301800099880),(1369,1121527164602982497),(1370,47834259144711),(1371,1121522215726686392),(1372,3837377684775725768740),(1373,8449622216635707965641),(1374,68725987041367),(1375,8389361709),(1376,75566940623003906559590578),(1377,9224493560170953719986),(1378,9003002018649834406021),(1379,9187469459386929922181),(1380,1044961021658693796),(1381,70126147119322284692897928),(1382,56628204609558),(1383,696342),(1384,8523849813),(1385,434198),(1386,8523849820),(1387,549711876332749477534313398420),(1388,8302034753247350694048),(1389,1108012517094449353),(1390,9408884439714182586569),(1391,696373),(1392,4464440867097980248072),(1393,8523368657784919343254),(1394,70126147096801536703266948),(1395,8449581680390569533588),(1396,70126220906306276448305288),(1397,8523317296),(1398,4899110929),(1399,9076770979996205965462),(1400,1121518367436087446),(1401,1040444),(1402,9002984002601856114836),(1403,8560118005452541927560),(1404,8707908164912011411631),(1405,4161085457),(1406,8191327264457945694343),(1407,999917878962151559),(1408,1121518367436087431),(1409,1067443828376248418),(1410,9076838537839242788999),(1411,1652879341253935148),(1412,140204444541154),(1413,2535576055185477931874643719323694),(1414,712712),(1415,123709488177287),(1416,2751627281),(1417,8449581680389965119635),(1418,4026900517),(1419,8781695141207319584934),(1420,8523235350),(1421,9076798003793396162695),(1422,9187577554024525136041),(1423,368677),(1424,70126147119328882568274118),(1425,1031442526463713481),(1426,75264118773201901591314632),(1427,9076843046387410395302),(1428,9076798003793396162710),(1429,9003074085041039106244),(1430,136904231075936),(1431,138555176239228),(1432,1139534415213011140),(1433,9003087595839921340580),(1434,9335178535360133562461),(1435,4949482416688578056022604863799428),(1436,604184865318429941228973097109),(1437,51682885287958),(1438,262474420013228281626552745988),(1439,591805464962424588981524570308),(1440,32039855016569795229425670),(1441,1837528577726980174),(1442,1148545463832068262),(1443,51682885484566),(1444,6308945982),(1445,604184865318429938479321612437),(1446,69825498636373),(1447,2576168109073682431062086114557996),(1448,1040457422434017446),(1449,1148544913942175945),(1450,9002961468658854166676),(1451,1220695),(1452,9187586568370605457577),(1453,572025879535558743),(1454,69218825511269061470003365),(1455,8389402704),(1456,544994935452770340),(1457,463926291520102436),(1458,21103969102483537679114295136475037700),(1459,2990417),(1460,47833655091220),(1461,5704851497),(1462,995412079304810661),(1463,5839044627),(1464,56630687899667),(1465,57181517258799),(1466,1049450876786745509),(1467,4949484888639168088682494141178004),(1468,69827377856572),(1469,127007486189734),(1470,5838635016),(1471,69827377684559),(1472,51682885648403),(1473,8523368650087532626056),(1474,38085074460002242498510924),(1475,544758000333999643855835906182),(1476,5838782483),(1477,574473699433001609407595872390),(1478,6308945958),(1479,1134986277444886544),(1480,1044962114592628775),(1481,110016824845891427021455428),(1482,999917878961578119),(1483,1040455223477985427),(1484,69826370846742),(1485,1022438075987951764),(1486,1031448573777617060),(1487,32038674249289996760563716),(1488,9298059812248247607377),(1489,30224768984008543076139012),(1490,1008926177124515936),(1491,3911115110478942560300),(1492,222108462841897),(1493,495453140527923222),(1494,4503229787095005882048728666259588),(1495,8560329705974398263431),(1496,14610298741271156154444),(1497,1648378493358686257),(1498,66498890031625530464845957),(1499,8117526774614708363397),(1500,5838979125),(1501,1121527164602957921),(1502,572025878663061566),(1503,1112516666678870180),(1504,11207589910),(1505,262474119257666047147497807878),(1506,69826371133527),(1507,314473646016419480950440149036),(1508,309517049787042102961060036652),(1509,572018181947047958),(1510,127004935446615),(1511,8560226109437797523465),(1512,954875284611965077),(1513,10884056438381826728012),(1514,10773132750418941878293),(1515,5050909320894186727920939218616524),(1516,139104864895072),(1517,9113637413006729183379),(1518,69825297104934),(1519,8560320698774204096645),(1520,5839044670),(1521,896273505350877192),(1522,70125372315538792245166215),(1523,1076487319165960318),(1524,8560226109437932765206),(1525,1026930677478531177),(1526,8486511172590022500448),(1527,9371981909726180876393),(1528,9371981942711529709673),(1529,8486529193585601749044),(1530,2069045968655290020630425464020996),(1531,1035937873579024485),(1532,124809201172684),(1533,8117540287062857785477),(1534,70126147164368727669645445),(1535,8523210793),(1536,9335169515514951745656),(1537,2150175606767775995446495294332932),(1538,8560329707623531487365),(1539,222108462850094),(1540,1026935627428962436),(1541,4161134609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752635,get4 s2752635 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752635 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233c59d8b911079 0xa0c58a82329723 0x12740758b90962b 0x30362ad89389723) (w 0xdbc00a80190581 0xcda607c2f105d6 0x3a451c4c1186e6 0x1d0607487409473)) (q (w 0x1dc37f86d1036d 0x5a43b787770b4e 0x14dc2ab854d043a 0x94c12b8b990946) (w 0x2f343a980070382 0x143c064877b054e 0x2d92003c0eb0a1a 0x106c12b84a301de))) (q (q (w 0x3be0758be11692 0xb0a0cac22b0329 0xb841f783ed06de 0x1044188831905ce) (w 0x156c224835306aa 0x262c09a82c48457 0xd042fb83ef0a62 0x8ac208840f0066)) (q (w 0x8ae309855b0892 0x1b462108bf50845 0x27ba5a4c0c90a19 0x19bc3c14b658922) (w 0x1e5a48007179b 0x14aa5b2c48b16c9 0x17a42f88535033e 0x14d61f18420833f)))) (q (q (q (w 0xf945c04bf58942 0x13444dd8a0c9703 0xe9c00a4a0d86ea 0x181433343a78706) (w 0x158c5958ae69827 0x2cae303859705ca 0x122c60ac3ed0819 0x85c5664c178c0e)) (q (w 0x30660648944959b 0x1e9a60dc0eb11e5 0x22f260ec71d00ea 0xbfc45e4c1f82de) (w 0x2c406d4c2182de 0x30961b782c49847 0xac4d6871b0d15 0x8cc2ed82190436))) (q (q (w 0x50c36e82270e1a 0x50e14288a30a8e 0x2ea210cc1ed10ad 0x120426946dd980e) (w 0x1b7238dc3b90e1b 0x1b5c2bb435986b2 0x31c06245779376 0xd6c03b894501fe)) (q (w 0x134444c85768dbb 0x9d613b82748aef 0xa6a451c4e512ed 0x301a0c2c6e1030a) (w 0x82457d82bf0782 0x13d25d4c6d70d5a 0x13945d4837306ee 0xa2454544f58a8e))))) (q (q (q (q (w 0x2264613c6ad10ae 0x28ec26883751376 0x83c0e14c29893a 0x2524435873a9857) (w 0xaa44fd82bc8e77 0x134444c873b1852 0x1dac4a389bb06ea 0x1cee3b184190cde)) (q (w 0x31c080801f021d 0x3fc0338a36803f 0x1342087c0c501f6 0x28ec2bb486b9132) (w 0x226651f87fa8aef 0x2e4a087c10f06b5 0x31436486fb144e 0xe5c1db841f084a))) (q (q (w 0x22642398a57021e 0x151c1ba84cf09a2 0xa5c1078af88d93 0x4ec5ab8a090cb2) (w 0x1fc439084fd0aae 0xed41dd837706e6 0x1c6c26987ab09ea 0x50c3c1810f0902)) (q (w 0x125c3fd875114ae 0x19bc364849d0936 0x151c30e895b0c92 0x3ac210410f8e76) (w 0x12742bb414387c6 0xa8c1548c26841f 0x13443568209057a 0x21aa27ac49d1376)))) (q (q (q (w 0x83c39d4577893a 0x43c33787e70fbe 0x1b2624e83748cb3 0x1f9c24e83750cb1) (w 0x1b4a087c10f0cde 0x3fc05f80670b02 0x295c062842301f6 0x16a2062c35b00cf)) (q (w 0x11cc267416b82d6 0x83c5124581892e 0x295c60187a306ea 0x160433788990e76) (w 0x2ea232cc37509a2 0x138c27487f112ee 0x1cec44c8505041e 0xb9433785970ac6))) (q (q (w 0x13441ba86590652 0x83e2c0810f0c0e 0x1eac3fd871b0db9 0x12742c0866f0e76) (w 0x2bc5d846598936 0x2be52b849b018a 0x145c28e870702d5 0x3161f2841b04e2)) (q (w 0x106e17c841d17d1 0x106c28b816b0a39 0xed406280670e0e 0x5c4057848109a6) (w 0x295c27184e90fe2 0x1cec3fd85050276 0x19bc2cb8563106e 0xca424d849d0b02)))))) (q (q (q (q (q (w 0x83c32c82e50cb2 0x13d2033c10f0c0e 0x1eac057c6c90aee 0x1fa405740c58f46) (w 0xb9428284e917de 0x152c2a08537018a 0x19bc03386070e76 0x1d3a033c10f0b2e)) (q (w 0xae2057c5fd0476 0x1092062c6d70336 0x1c6c5d884d1065a 0xe5c2398a36821f) (w 0x13442678375084a 0x83e1dd870c82d7 0x43c03c816b1762 0x2fc47086830d26))) (q (q (w 0x22640b5423b8042 0x12743fd823a82d7 0x3fc068802102d6 0x19c0c180eb01f6) (w 0xb941a740678cde 0x15ac447416b8ad6 0xe1c1c185048477 0x2cec288842486eb)) (q (w 0x1fc429f87aa870f 0x1de429f876e883b 0x1206064885088e7 0x224c32e44f58f06) (w 0x14462f886071736 0x8cc10d80e91745 0x32411780fb162a 0x27c4080421b850a)))) (q (q (q (w 0x86e14280c90436 0x301a142c13b0a21 0x14c1a5451193ae 0x19c450457786aa) (w 0xa9c3ea8be08cb3 0xf3c007469381d6 0x1a4c32c46c9878a 0x25b4127851e8d27)) (q (w 0x25b433084248da7 0xd5236ec0eb17c2 0x1c419b4707834a 0x2e143768683059e) (w 0xf8c2bd83a1094e 0xda447f896d084a 0xb3e5b882ff01d6 0x1aac34189d71245))) (q (q (w 0x19e43e843698d4e 0x275a253c0670d26 0x3ec349c3591452 0x1d743e986ed81d6) (w 0x230c077406780ce 0x143415e881b018e 0x143c15380ed01d6 0x19c32c8183094e)) (q (w 0x3b615381c080cf 0x1a2a033c67900cd 0x1972077c9d71246 0x1a2435b438b8716) (w 0x1a32cc20b094f 0x3ac292470d8452 0x1daa3eac7ab0e77 0x1104217486b854e))))) (q (q (q (q (w 0x157c29848938962 0x10ec2174899862a 0x16b44d048a187d6 0x17962f2842e9247) (w 0x7524a4c0cd11c1 0x6e41ae83cf0b72 0x15e0b480568b73 0x13824b6c67b0fb1)) (q (w 0xf224d0c4ad0912 0x1c9c3d443c9896a 0x12d63ec87bb0fca 0x33402b879504a9) (w 0x14aa4f8c2170182 0x28c2137c52d04de 0x10ca4fdc2d10a76 0x273c19c4a098bbe))) (q (q (w 0x256c3b949cf81fe 0xc3c2174a258ee2 0x1fd2513c4af0882 0x3c38482c10d36) (w 0x1c2622080150032 0x179251dc5f7085d 0x186444945e58bbe 0x3fc01080fa9127)) (q (w 0x5d418388bc95f3 0x51e0a384f6962b 0x1ac2474c20311d1 0x1cf25c2cabf13e6) (w 0x2a4407d81010082 0x13a42a7852a8e7b 0x17c4224b938c26 0x12342064ba3811e)))) (q (q (q (w 0x4f25f4cc0f1753 0x11c41ad413d851e 0x1040128786851f 0x3ec080840107fa) (w 0x10c022851c8083 0x2972022ca4b01fe 0xaf252ec90513e6 0x10c5cf4bef84da)) (q (w 0x95c57c80ff043a 0x10e4dc8bef04a6 0x300e16182c5085d 0x142a544ca890cf9) (w 0xa1c1134c278a9e 0x8ce1488232844f 0x30a64ad80670f5d 0x2892616c0010eb5))) (q (q (w 0x89a512c77300ce 0x1b3c3584227842e 0x9ac0db4c2f8612 0x9ae18487870d9a) (w 0x4fc37081cd031d 0x95410e81b6827f 0x9ac2d481ff0dfe 0x165c609426b92b6)) (q (w 0x4d400987348613 0x20d425241358272 0x1cd61538b988dc3 0x20d609c8133130d) (w 0xbf2409c24f1025 0x4cc5ce42fd950a 0x125453b41398272 0x29de47283fc930f))))))) (q (q (q (q (q (q (w 0x254228cca830a31 0x12241b744b18962 0x33c3454a83891a 0x10fc0524a858186) (w 0x304e21d840c973b 0x7da618c60f0819 0x1032619c6130ab6 0x12bc02e4c358892)) (q (w 0x30e6255805c986f 0x1b0261dc5d30845 0xf441a746c18c1e 0x16fc2fb8aa887a3) (w 0x1554224822b0822 0xe241c54c3d8c02 0x21ba1c5c5e30be2 0x812069c87901a6))) (q (q (w 0x1842102c4e50782 0x2921e0c8531842 0x180c1218af516ea 0x2a8c5e98b808bc7) (w 0x18b42b685e290df 0x126c06245e38bf6 0x16342c580eb070e 0x19ec3ed8abd09f6)) (q (w 0x196c16488030262 0x2134208841304ee 0x15bc31685ed10a6 0x2c743f884e50ff6) (w 0x3163f3860104b2 0x18045ac850d10a5 0x96409d80c5017a 0x15bc57b40c582aa)))) (q (q (q (w 0x18c03a872110f3 0x3ac45e816701fe 0x1f3417f878304b2 0x1ef422487ab087e) (w 0x21e612c887895ef 0x21c25accb0d0f99 0x2ec4267487180f6 0x95c0cd808916eb)) (q (w 0x120c08281130906 0x59c013869904c2 0x1c40d888e10d16 0x2a45ac806300d2) (w 0x84c55e88710dfa 0x3ac2ae87fb1232 0x96413b87210f9a 0x54c3d587db1002))) (q (q (w 0x10fc2238449029e 0x21e2044c801018a 0x216437e807b02f6 0x9640a987210112) (w 0x3e2044c8010c02 0x20640444261817a 0x1f3457b87f101d6 0x314224843f0f56)) (q (w 0x22640087830f7a 0x1eac062c73b0f99 0x260c42cc449087e 0x184c60648719002) (w 0x2bde586800090f3 0x21e43d58b5980ee 0x1dac11e88711002 0x1eaa438c80112ba))))) (q (q (q (q (w 0x18b43e6856d1842 0x180420985ed07d6 0x18b41e087aa90f3 0x180443c8aa71532) (w 0x76c11e82410ed6 0x1eac61087cc83b7 0x1dac0ed8449087e 0x76e40088710fe2)) (q (w 0x8f63d58c210fe1 0x134a1e0c8590ed5 0x248a42cc3b908fe 0x118c22e48718636) (w 0x104c27f85fd0caa 0x214c0008a6b07d6 0x13243b586010f9a 0x21e629287aa8cab))) (q (q (w 0x307a54cc76b1532 0x24c1d98aa785f2 0x166455480150fe2 0x1bf424a85c50b76) (w 0xfbc1f684cf11c6 0x11b454c84130bee 0x24e075876b0c02 0x56c0498aaf10f1)) (q (w 0x1954075876b02b2 0x238e5b187f08127 0xb2429287ab187a 0x1f9c3b5813b081e) (w 0x75429183529533 0x18c039872107aa 0xec42fe84eb161a 0x100c0b082f50376)))) (q (q (q (w 0x6ee3b5803d0712 0x1cc1aa83d50e41 0x6ec43c80ff00c6 0x180431480931532) (w 0x8fc32a80eb0ed6 0x2462049c621046a 0x1e0c1e080930c92 0x178c12340938f7a)) (q (w 0x3ac4988601109a 0x6ee3c188010f7a 0x1f34000856110e5 0x24c1e0876b0376) (w 0x20043c1808903b6 0x2ddc20940898f7a 0x2004044895c8127 0x6ee01e8bfa8113))) (q (q (w 0x231a0edc2e515c9 0x76c57342478ac2 0xec610b874a83b7 0x2e721e0c49b0849) (w 0x3cc37e45e387d6 0xec4044462181e2 0x277431084368113 0x10f41f5883f0912)) (q (w 0x13a45d7876a8c53 0x1eac29b841d0a96 0x303c5d489dc8cab 0x182c1f584af0956) (w 0x1dac0ab86fc8e97 0x19563d5854b0caa 0x114e2298a1501f5 0x114a426c0bd10a1)))))) (q (q (q (q (q (w 0x1e0c06b86fd062e 0x4ec31487db109a 0x8dc172843d0c16 0x1ef40978039017a) (w 0x18a64a287aa88a7 0x2f40aa876b08a6 0x21344288782909b 0x303a426c0bd0276)) (q (w 0x1ba421a845f0752 0x303a463c61b07d6 0x2e42fe846310e2 0x107432a861b118e) (w 0xf430583eb0ea2 0x1dc3b5465589fe 0xf43104a1582aa 0x182c42683eb0826))) (q (q (w 0x84c3b54a998f7a 0xeac19b85cf00ee 0xed424a843105f2 0x122c60784d3099e) (w 0xb2404f872108da 0xeac1d78430955f 0x1324557867c96c7 0x195428187ab0c3a)) (q (w 0x2a6404484530126 0x21341f584130822 0x1e0a557c7bd0c16 0xbe449f8337142a) (w 0x1d2c4cf84311006 0x195454c8aaf0fb6 0x104c20880930592 0x21343de860b07d6)))) (q (q (q (w 0x24e04484530f56 0x1dac32ac0770d09 0x1d2e30e867c8d0b 0x1ef404480930876) (w 0x5544548782942b 0x3fc12781910ed6 0x17a432e82770572 0x4ec19b82f90872)) (q (w 0x101428182c90c16 0xfac22987ab0126 0x13d250aca150f7a 0x1dc54cc76b02aa) (w 0x114c3d5813b142a 0x8e41168782942b 0x9dc32b85fd042a 0x75461546578276))) (q (q (w 0x303c1d783a50b9e 0x195c32e863f0c7a 0x13fc30583eb0ea2 0x109c3de84050a06) (w 0x2a1c3b544278126 0x1d2a27fc1fb0426 0x27c3908a15084e 0x1f6c04484530f56)) (q (w 0x24c3de82c90876 0x140e2fa80ba884f 0x109c32bc54b1531 0x22422987ab0276) (w 0x1eac09d8656884f 0x1dac0b48a328caf 0x1e0c1cc815510ae 0x1c6c14984cf09a6))))) (q (q (q (q (w 0x18d409d87fb0522 0x200c32686530c66 0x11b43d585890b2e 0x21343058a4d0cae) (w 0x24c21d87db084e 0x1d2e3de808908a6 0x2856034804901fd 0x285442880c11291)) (q (w 0x145c0f685a90e02 0x245c21c82f90a3a 0x5543c184cf092a 0x1a1423683eb0276) (w 0x22cc2f584e30fe2 0x1eac09d874b0a0a 0x21343058a4d0cae 0x24c21d87db084e))) (q (q (w 0x109e3de808908a6 0x14dc32a85650ed5 0x1eac09d861b0fe2 0xb7a32bc42708a6) (w 0xcdc07f802b0156 0xbe403b894502e2 0x12542b284390ed6 0x4ec26984cf0772)) (q (w 0x114c3d584ed07d6 0x14dc049843b0fb6 0x109c2808a4d08da 0x195c42687bd0c16) (w 0x5c6213854d0fe2 0x55c3c18acd0ed5 0x5c4070862102b6 0x14c410b8bc085bf)))) (q (q (q (w 0x3840aa85530f06 0x24c0b884290856 0x109e16f87f109d2 0x153402dc05b03ed) (w 0xb7c3f8842709d2 0x24c0b8842b0852 0x5c621e88788127 0xc5416fcc190f55)) (q (w 0x10643b580010f06 0x10a624a89be884f 0x5c41f5842f0376 0x10640008163084e) (w 0x5c630d80e10ed6 0xc6e30d831b12e1 0x6ec2468489001d 0x10ec18d8621084f))) (q (q (w 0x5c61f581710fb6 0xe8c1d5857503a9 0x183c2f28a2702be 0x109c20984af0bbe) (w 0x10ec310803d0072 0x57e0b883eb0c3a 0x1e0a0b8c291148d 0x2215c0e115a6)) (q (w 0x1dac21584538832 0x58a0afc15f0fb6 0x24c3b584190002 0x181c0b888028857) (w 0x4ec0dd841308da 0x140601c803d07d6 0x1e0c280843d05bd 0x24c3b5842b08a6)))))))) (q (q (q (q (q (q (q (w 0x12bc50442df8f7a 0xfac01c84270826 0x12bc57e44278876 0x122406b89dd0dfa) (w 0x183c6188413091a 0x10ec1f5842702c6 0x1d4437488e282c7 0x1dac3f3813b0966)) (q (w 0x58c01e82c90876 0x2240af82df0fb6 0x26da0afc7bd0126 0x122456b4163886e) (w 0x20ea16fc3eb0956 0x10ae1f584278bbe 0x10ac57a816313c9 0x58e01e83eb05be))) (q (q (w 0xc5c2f780bb0df9 0x117c23284310866 0x1fc45f881308177 0xfac09d883905bf) (w 0x27a2215c2c90fce 0x10cc4018453892a 0x10ac4f285df0c0e 0xf41f581630fb6)) (q (w 0x9720b1c03d0c42 0x149c08b81b10d1a 0x13fc2e780a3014e 0xbe419b80630ab2) (w 0x29a08bc09f0e42 0x14c2053c0a30236 0x84c05381a70332 0x211c37e81170872)))) (q (q (q (w 0x139439087f10c36 0x4ec27c809f09c6 0xf416483eb0c3a 0xe0c31081178fb6) (w 0x1d1417a8a79071a 0x58c21e843b0f56 0x1f9a08dc03d0fce 0xe0c08b416385be)) (q (w 0xbd453c84b3071a 0x26ac37487ab0e8a 0x1f9c09d875102c6 0x46c204803d0592) (w 0x1ef4044809302be 0x2e6a01ec03d0c42 0x1bf444c845f0162 0xc4027819913ba))) (q (q (w 0xd2c1a883c5079e 0x186c4d583151062 0x14dc3a28bf1087a 0x2f405d840e822f) (w 0x277407f810101c2 0xfac1a583c5079e 0x6e441581d48177 0x66630784688237)) (q (w 0xc541a1811b02ca 0xc403f86fd0176 0x2ee2b883eb00c6 0x21440ba89c709a5) (w 0x1bf405481990f06 0x2a63ed87f10276 0x11b43638a61148d 0x54c0dd82db0f06))))) (q (q (q (q (w 0xdf40f680a9003a 0x13e427b851d1066 0x27742728c171006 0xc5c1da83cf0fe2) (w 0x25f417c830f062a 0x15c405d835106aa 0x1f9c1f5813b0ff6 0x24c0af803d022e)) (q (w 0x2a619487bd0112 0x1aea05dc0bd0465 0x40415f80e3054a 0xa3407d8a5f15da) (w 0x1bf43c2803f0b1a 0x1e0c61880d708da 0x4ec05e80390176 0x2a43d5818307d6))) (q (q (w 0x1ef40af803d022e 0xfe04480930fce 0x11b430781710f05 0x4ec01f840f0826) (w 0xfe3de803d07d6 0x125437e80e115f9 0x1e0c267852f01f6 0x11b424889dd10a2)) (q (w 0x10343ed80bd0072 0x181c5988c170826 0xfac09d803f1006 0x1ef4049803d0152) (w 0x12441c78a88807f 0x13fc227863913ba 0xef41dc89550e42 0x134c26783b5076e)))) (q (q (q (w 0x106430e87fb08da 0x211c39040a98fb6 0x2f406b8aed0dfa 0x2a630780a9149a) (w 0x2ee0e981cd057d 0x1774199845509a5 0x87c07183e701fe 0x164a08dc6d70d16)) (q (w 0x1be4359819b14e2 0xb3416a80bb0236 0x25a45b08977008a 0x2a43f8816309ca) (w 0x4ec3fd84f502a6 0x10ec3ed843d0f56 0xf408b87e7007e 0x1ef4044809302be))) (q (q (w 0xfe034892e807b 0xd3a049c3ef0331 0x2a61ea831900fa 0x108c08bc39d1785) (w 0x1fec349411b8842 0x1f34075815381f6 0x1ad45a1415f807a 0x82c15084a682cb)) (q (w 0xafc15c807504da 0x5543f3858d01fe 0x1fec32588a90f06 0x3ac03388030276) (w 0x5544ef41718ed6 0x22a432787830ba2 0x5c414681998276 0x5c63b580671006)))))) (q (q (q (q (q (w 0x290c3f381550f05 0x2e9a0d3c13b0f0a 0x108c319881b05f6 0x162c14688e50ca2) (w 0x1fec0aa87e70b1a 0x1dac0b881a701d6 0x1f34033880302be 0x1d1404487bd007a)) (q (w 0x227c3c181550f56 0x1f343de80671006 0x1dac09d8089007a 0x2ad408b417182be) (w 0x174c22a8c3b0842 0x13c4329864f06f6 0x193c2e884fa822f 0x28b406880fe834f))) (q (q (w 0xa8412a81b70d4e 0x8ce0758253054a 0xa2c2c68117034d 0x45e29c80eb0466) (w 0x200c2ea828d0c9d 0xf43e687bd00ce 0xa3440141a78112 0x9b61528bee84bb)) (q (w 0x9743288b430d6a 0x108c1ce81a70b1a 0x17542ed821d103a 0x1f9c07587fb022e) (w 0x200c44f878302aa 0xf43e687bd00ce 0x57c3b5813b0112 0x286a08bc1710652)))) (q (q (q (w 0x87c0d384f90b16 0x1e0c0aa87e70bb2 0x34407d81710652 0x227c0af876b01fe) (w 0x200c08b80eb0276 0xf43e687bd00ce 0x21bc09641a78112 0x9763c28b61146a)) (q (w 0x162c11988a310ad 0xa84152825d0b1a 0x3440d3825304aa 0x1fec55e80ff15f2) (w 0x1e0c0aa87e701d6 0x1ef40338803113e 0x4ec044803d0f9a 0x69e08b815f0ed6))) (q (q (w 0x25f459f81a30b9d 0xf4c28781630592 0x16242c682330ae2 0x1e0c0aa87e70ff6) (w 0x1f340338803113e 0x1dac09d8089007a 0x69c3ed844502be 0x8ca0b1c1710f7a)) (q (w 0x58c0cc8b610516 0x1e0c0aa87e70ff6 0x1ef40338803113e 0x4ec044803d0f9a) (w 0x58e08b815f0ed6 0xb2417c85710fd5 0x17642ed84f90846 0x69c3ed844502c6))))) (q (q (q (q (w 0x5543f38171022e 0x57c3b5889f0f06 0x19c401813b01d6 0x22401e87cd0f7a) (w 0x3a4032820a807b 0x1acc0db868b0d72 0x19615f82b903ce 0x134c2678399077d)) (q (w 0x3a645680648113 0x18141848b5d1165 0x57e2558b28822f 0x58e2ff84e9184d) (w 0x1fd20b8c4bb181d 0x35c2084199862a 0x2e4a0d3c60f07de 0x6de27486111526))) (q (q (w 0x2eb2119c28d15e5 0x22c269425d8966 0x159c59042cd88f6 0x1a6c187800e85ab) (w 0xb7e24489ee85b7 0x1e02199c6011829 0x3c460143438cee 0x36a1bdc6e901e6)) (q (w 0xc0c19b438f8012 0x4ae17c812a8607 0xf9e24a849d12d5 0x27ba215c0cb0081) (w 0xc6c0cc897305c2 0x20fc16f445587d6 0x2fcc30582371646 0xb7e21d83eb08aa)))) (q (q (q (w 0x11563058be913dd 0x12240af80b10821 0x2ebc602801b08aa 0x13a418d860b0ea6) (w 0x11cc3aa854b0c36 0xfac21d82df0ede 0x119c2fe42df8a6e 0x2d605880b50866)) (q (w 0x118c46380b90bf9 0xfac05a84110826 0x2d6274861b0c16 0x22ca22ac61b10e1) (w 0x11a660784678b32 0x6c05a845513de 0x13a43a98baf180a 0x1c943b784730a96))) (q (q (w 0x8da05ac60b0a6e 0xd52253c3b51352 0x4bc05e84a71236 0x2d629b80b505ca) (w 0x20e407089351361 0x12ec4f744a787d6 0x20c425383cf074a 0x2d605a875517e6)) (q (w 0x12ec083850308d5 0xfac2048405181e 0x18c4241864c874b 0x1e04278c589094f) (w 0xe9430588eb0a0a 0x3c422a853f0a8a 0x14dc5d78c050036 0x13a43b7854b0ea6))))))) (q (q (q (q (q (q (w 0x2d421e875508e6 0x89611285b6874b 0x285c11283a50f05 0x1d4c5d78c050036) (w 0x152c30d84e90c16 0x10f43b784730eaa 0x14dc1f58725016a 0x2d416f8774816b)) (q (w 0x2a3458d8324816b 0xb7e078801a844b 0xcdc17c88d50861 0xe9603b82c9016a) (w 0x18bc5b184050cb9 0xae433280e104ee 0x173c2d082a71732 0x27c38982130796))) (q (q (w 0x19e43ba866f0f06 0xb943b782c90c16 0x238227ac0b50aca 0x8ea27cc07100d2) (w 0x45c3a9423b82ae 0x11cc3aa854b0b2e 0x2e8c19141178ede 0xe1424944fb811e)) (q (w 0x10fc1f5842e89ff 0x166c45945018c2a 0x149e23e84d28a07 0x11f4481849f0e79) (w 0x1ddc3bd86790eea 0x289405a87710196 0x1e0c32483430efe 0xed4293452f8cde)))) (q (q (q (w 0x2d43b886790eea 0x19241a1877f144a 0x164e2e987908aeb 0x2d43b880cb0d02) (w 0x19bc3c186790eea 0x165c2ba85cf0b42 0xd0c3bf8a250a5e 0x27ba297c5370c92)) (q (w 0x2f322bac4bb0982 0x16de0fd82bd054e 0x2c8c5b2452f8a5e 0xd0c3bf8a25046e) (w 0x240c3ba42378c92 0x8dc3b885dd8cf2 0xdcc01588aa8bdf 0x16842c983fb07fa))) (q (q (w 0x1dec1da84cb0b9e 0x26f41948527093e 0x13b433787830bde 0x19e43ba85630b2e) (w 0x8de11b87710b6e 0x21b2265cb651589 0x83c45845278566 0x103429382da841f)) (q (w 0x1dc442a83eb13a2 0x1dfc51283170e4a 0x372293c6490686 0x10aa06ec52707ee) (w 0x2742c9c77108fa 0x2894458877b01ba 0x37632483430efe 0x11b45b2842b0ee1))))) (q (q (q (q (w 0x10f42c9442b8ef6 0x1dec107842b01ba 0x168c18784951162 0x1dfc51283150ef2) (w 0x20cc5e686490686 0xbe411b87770a5e 0x1dfc51283150ef2 0x27206ec6490686)) (q (w 0x1dc4236843d0a4e 0x28944588903099e 0x83e32483430efe 0x1dd4215c9030ee1) (w 0x83c2ba84b313a2 0xd0c3bf8a2501ba 0x1d4a06ec7130c92 0xbe43378783143a))) (q (q (w 0x289418a87790a5e 0x83e32483430efe 0x2142e78b030359 0x59c10785710426) (w 0x14bc419851d0b42 0xc543bc84e505f2 0x19241a1877f144a 0x3741ea82370eee)) (q (w 0x10c442182de81bb 0x83a293c495041f 0xfac265452f8976 0x28942ee877110aa) (w 0x132e32483430efe 0x14bc4f789d10855 0x22c406e8a250996 0x132e32483430efe)))) (q (q (q (w 0x2894265843d0855 0x19241a1877f1162 0x27456280da8857 0x1dc442a8107087a) (w 0x1254236847d10da 0xd0c3bf8a2507e2 0x132e458842b0c92 0x1d4c4cc816f1795)) (q (w 0x186c07085710ef2 0x149c1f3843105ee 0x32c39e43e7892a 0xed41f3843d0ee2) (w 0x1dec1f884cb09a6 0x10ac24f82370eee 0x289406e88b1179a 0x132e32483430efe))) (q (q (w 0x149e065847d0e79 0x132c4f789d10ee2 0x1dec5e6842b093e 0x1dfc11b8777144a) (w 0x10ae45886490686 0x1dc4265c77b0a4d 0x1ddc51283e7087a 0x10ac1e2839501ba)) (q (w 0xd0c3bf82371162 0xf9e33787830c92 0x1dc421e8bb5041d 0x1ddc267846d0996) (w 0x8dc1e2839501ba 0xd0c3bf8a250856 0x13041f388b10c92 0x19241a1877f144a)))))) (q (q (q (q (q (w 0x132c3bb40dd8856 0xfac3b88395046e 0x37421588b1144a 0x37632483430efe) (w 0x133211bc54d08a9 0x13f21f3c49f076e 0x2b8a215c0bb163e 0x20b427a44558642)) (q (w 0x1fc189816a8997 0x15d406d8af482d7 0x4421a84310bbe 0xfac21e83170012) (w 0x10d218bc76f01e6 0x103c2ef82c917c6 0x1dd221ac3eb0822 0xd0e1a1867b14de))) (q (q (w 0x2c0457880b10585 0x284459244f58a02 0xfac079845489fb 0x12bc24689ee88ab) (w 0x10a622f84290eea 0x1d4a16fc0f305bd 0x18c03b80a70426 0x27c38982df086a)) (q (w 0xe3417682e10ede 0x1dd420782c90706 0x10a42598575016a 0x2d92214c3430efe) (w 0x1e3c27687810996 0xb943b783a50ea6 0x2f6a1d2c3430efe 0xb7c16d843308ca)))) (q (q (q (w 0xc5c173801b041e 0x10a41f587250ede 0x28c421589fe8037 0x26ec1dc86390ef2) (w 0x2b543c08b6509a6 0x6c04f83e70e26 0x2d423683a50eee 0xd0c3bf84290eea)) (q (w 0x29bc3c0401b8592 0xfac00d84110c0e 0x87410c401b8eea 0x26d44d1825304ae) (w 0x127c107c4cf0932 0x3840e9858b099e 0x1e043bb888911ba 0x181c305846d0866))) (q (q (w 0x6c209840f0bbe 0x10a41f5877b0eea 0x267c56a87808037 0x86600d846d07d6) (w 0xb9c23580b706d5 0x138218bc3eb05b6 0xed438983a5824e 0x1dbc19b833500ea)) (q (w 0x10cc02e82f9062e 0x177c2f085e50592 0x6c10c8411081e 0x1dfc05a83eb0e4a) (w 0xb7a00dc4290686 0x177c219840f05da 0xfac00d8af50852 0x127c149820e8433))))) (q (q (q (q (w 0x12343ba89bf1112 0x1e04070821908da 0x2bd42ef86070866 0x1dec214801b06e2) (w 0x384107401b87d6 0x2d3c3bc42198ef6 0x125410c84330c36 0xa4c2678a4f1376)) (q (w 0x1e0431888890502 0x11b424684910eea 0x8661b883eb0ef6 0x25e42c884e513d9) (w 0x186c4d183e90ef2 0x1b544da86f901c6 0x1264532820f0866 0x237426781d3092a))) (q (q (w 0xfac1fb84190ef6 0xdc4140c4831112 0x1dd43188a4f0eea 0x84c48d80a68527) (w 0x444a28bad0ea6 0xe3404f871301b6 0x103456282c90706 0x1e0406e86070ede)) (q (w 0xfac39287750526 0x2f41a1877f016a 0xa4e10c835d0036 0xec06d801104b9) (w 0xee194835d0e4a 0x6c01d84270819 0xee1f582930432 0xfac1498427107d)))) (q (q (q (w 0x86401d876e8433 0xec07089308077 0x441c7403b8036 0x9763ca86d88433) (w 0x1dbc38d829380e2 0x1dec4f782db072a 0xddc14042df8e4a 0x134c3c0849f11ba)) (q (w 0xd9c2368b65099e 0x404070843105be 0x26ec00d80bd01f6 0xacc23542818076) (w 0xb7c1408317881a 0x10c421985df0bd2 0x26ec01d83eb0e4a 0x2f407d80e10202))) (q (q (w 0xec2ba801b0432 0x12ac25789ee8503 0x49c046895885bf 0xe8c03180750e26) (w 0x10dc3b78101075a 0x2f449880e10862 0x1dd416f801b13de 0x1e02046c03b0502)) (q (w 0xce21c1c0dd0466 0x1c4c03a80f9113a 0x1c4a07cc3b507ae 0x3e42708aed024e) (w 0x23424483830ede 0x2f41a1877f016a 0xa043ba82df0036 0x18942a4401b8076))))))))) (q (q (q (q (q (q (q (q (w 0x3ec38d810109a2 0x1dd421e876f0ef6 0x11aa01dc01b0876 0xa4c080408d8bc2) (w 0xee43bd89bb01f6 0x10ec3ba803b076e 0xee00d843d0ede 0x10c57981c90579)) (q (w 0x152450640f9854e 0x2fc38d88e10503 0x1dec57c80ff00d2 0x1dd401d843d0ede) (w 0x26ba149c01b0876 0x1e542a442df820e 0xa4c07b809b0ef6 0x2d421d87750076))) (q (q (w 0x10f43b7843f0efe 0x296452643838036 0x1e0447086070096 0x133c4f48a0d08da) (w 0x2d421e876f0ef6 0x10fc3bf843b0eea 0x2f406383830036 0xec14980f70156)) (q (w 0xaf40e480428037 0x180461a403b8572 0x2b1c27a8a6a8097 0x1e0a149c3eb087e) (w 0x120c42043838cea 0x19d400d87830eea 0xbca1c7c01b0f06 0x58a1c6c037071a)))) (q (q (q (w 0x6740d285310682 0x69630984e90ace 0x22421d1c3f51105 0x18344bd43d787ea) (w 0xfd603b8ae087d3 0x109e3058c0f0a09 0x10a61f682190825 0xaea215c2d11175)) (q (w 0x140a21ac489091a 0x2e0a265c60b05ca 0x215a270c2c30582 0xae432981e706ee) (w 0x140e55f89f3057e 0x2382196c32d09a5 0xc22293ca571472 0x14be2cb88b316da))) (q (q (w 0x14a20dbc54f036d 0x2b02294c5970ac6 0x186425845498c16 0x94c51682548963) (w 0x2a141f0861e8acf 0x1c434f86a30cfe 0x230c583457580d2 0x73432745939766)) (q (w 0x1bba15bc28b056e 0x6da2dbc80703de 0x111441f41b78a1e 0x17be2a689228bbb) (w 0x91a308c3f11871 0x155c05442478bfe 0xb5622482d48153 0x8aa0ccc4410331))))) (q (q (q (q (w 0x1514476422b8c02 0xdee30d837a8bff 0x1c22312c57b0dc9 0x14f409f436f86de) (w 0xf0617d83c0827f 0x2ba325c5430ca9 0x13bc5c240af8c1a 0x11629c80448cab)) (q (w 0x1fba281c4ef0a05 0x1f9232bc7a90a7e 0x290a342c7ef0a72 0xa1c16483f9147a) (w 0x1a6e076880287f3 0x119a353c0eb1425 0x7c4137446785c6 0x2a2a0f8c5cf0a5a))) (q (q (w 0x151c3b4426f8516 0xf1c1d946b98fca 0x29440aa8b36878f 0x1da235dc4e90c1a) (w 0x1a6a363c7a90a96 0xb8c1b7469b8cea 0x143c0cc823712e6 0x6e60dc81bc8333)) (q (w 0x6f631984510ca1 0xb4a1b7c95b0f61 0x114608080ff01ce 0x1a413882d311b5) (w 0x13da034c45100e2 0x99452d42d3838e 0x5418f85ee84cb 0x91e30984e9048e)))) (q (q (q (w 0x56c0aa833d03e1 0x199c274861b0a56 0x7c6306854d1166 0x2c7208dc0eb0235) (w 0x2a1442d433d84b2 0x1eca228ca390a1a 0x1ac227bc95b00ce 0xe742c145ef89f2)) (q (w 0xe6c1cc86ee8b07 0x1da403387588737 0x7ac0f7851e8dab 0x1e1c27c830283df) (w 0xf7c1f082fd0db2 0x1b9654a84fa8607 0x1ba62a0816f1021 0x1c261f684891575))) (q (q (w 0x20f2389c5bb0cd5 0x3ac36e849d0a2a 0x1e164eb86b28e97 0xa8415287f70512) (w 0x5dc31d877c8f1f 0x87c2118187092e 0x1aa41f28b891702 0x1acc35886b50d16)) (q (w 0x1e3c15f82a1054a 0x3e457c80ff01a2 0x1fdc075803b01f6 0x2384087869082ef) (w 0x5dc1018a8b017e 0x2be4068878f057e 0x1fdc01d80fb01fe 0xb8c1e8410f81d6)))))) (q (q (q (q (q (w 0x23c5c8880282ef 0x11141a287cb0fb2 0x57406b8b13025e 0x154429b80810dee) (w 0x1ae417280a90996 0x1da42a087ef0d8e 0x185c4678802830f 0x1bdc23182230a92)) (q (w 0x1d345ef8a670d82 0xfb417c82e509d2 0xd145a48780868b 0x10f418887cb1402) (w 0x61c1aa84b5069e 0x182c17284670152 0x152c35c853707ee 0xf542a087ef0a8e))) (q (q (w 0x10e2054c7690d8e 0xfc430d84bb00b6 0xc540bb8a01030f 0x7da0bbc4e9046e) (w 0xc5430d817700fa 0x2a43dd895b0f96 0x1fbc27486c70a6e 0x2a635c87690a82)) (q (w 0x1da40548c1b0e3d 0xb8c1e7834e8153 0x7dc02881871402 0x186c11b8b51062a) (w 0x2a43e5853709d2 0x1da42a087ef0d72 0x23f426940a98d8e 0xf8416541778856)))) (q (q (q (w 0x61e20083fd07be 0x1a2c1a2c9d711b5 0x82a1e8ca5706b2 0x1adc1f8c10100da) (w 0x301c344868b13ae 0x39c071888b1186 0x2bcc07c827b0512 0x3e607c80e707a2)) (q (w 0x1f32144c47f0c99 0x15540fb44638ce6 0x28e44708b7483ef 0x132e338877e896b) (w 0x1ddc5318969160d 0xbe407d80bd025e 0x207c217877901c2 0x133c24a83991062))) (q (q (w 0x2d42698abf13e6 0x10f43c184cb0c32 0x1dec1c783eb0036 0x140a05ac76f0ee2) (w 0x134c1cc8497051a 0x2d605a8773099e 0x16da265c471099d 0x304419c45b7893a)) (q (w 0x1bfc38086af09f2 0x162c023463b8b52 0x162e3188790808f 0x243a35cca850d65) (w 0x13d44f243438686 0xc444746c787d6 0xd6a380c5f715ca 0x16742e7477d80d2))))) (q (q (q (q (w 0xd6c2c884b68b3b 0x2ec5bc46fb8df6 0x1ec630586668f1f 0x1c42ba85d712fd) (w 0x19722bac1010c3e 0x140c26945e78bce 0x187e241828d0a07 0xaf40f281e90a3d)) (q (w 0x1d1c26641e983de 0x113421841ef88fe 0x147e23e8770899b 0x83a3a3c6b50df5) (w 0x133c24c86d90f2a 0x126434b8a910ef6 0x11ec3bd84cf093e 0xa94344420f8ee2))) (q (q (w 0x1fae40a87788d2f 0x1dec1e8ca2907a1 0x1d2c59d47538ea6 0x37433e474b870e) (w 0x83a3fac3430cbe 0x194400d88dd03a6 0x6c3b882cd0c62 0x7440bb420f8eea)) (q (w 0x1dfc3bb875509ce 0x16520bbc76f0686 0x74c57545958e62 0x5dc2768595039a) (w 0x1dbc1f38861041e 0x1dd43fa801b0ee2 0x2ac0ff82ca82ef 0x5d410f82ca83ff)))) (q (q (q (w 0x138c0ff825704a6 0x181447585050a7e 0x1ddc41682c90aca 0x1dec45783fd07f6) (w 0xd0c3bf87710ea6 0x843c341ff8f02 0x8619a83370772 0xbe428a89930ef1)) (q (w 0xdc444d421f82ce 0x1dfc3bd81170a7e 0x1dda08bc76f0686 0x45c2158021043e) (w 0x7b402482cb030e 0xf8412882530cca 0x1dec0ff85db0ba6 0x1fd43b783e70ee2))) (q (q (w 0x1e043ba801b10c2 0x861538177041e 0x82024c5990b9d 0x8600d87750a3e) (w 0x2e4208bc8131009 0x45c3a987790ab2 0x1e043fa876f100e 0x843b9849d144a)) (q (w 0x45e1a1877f0eea 0x45c29b8b9108e5 0x1dd43fa80210ee6 0x1dba010c3430efe) (w 0xbe417d83050fd6 0x3ac5c6842502ce 0x1dd401087830936 0x1e41968b6e822f))))))) (q (q (q (q (q (q (w 0x34457c869504e2 0x1a4203cc0eb01fe 0x1e41ad83b9017e 0x45c3a981830ef6) (w 0x34457c80fb157a 0x1e043ba80eb01fe 0xd0c3bf8419144a 0x1e41dd8a3680f3)) (q (w 0x3fc07d8af901a2 0x3ac08b877b157a 0x106451287810eea 0x1dd426983430efe) (w 0x106451287810906 0x1e63ba83430efe 0x240c3b8838f099d 0x45e03c87730eea))) (q (q (w 0x6f20bbc0211799 0xee44aa8117051a 0x134c1cc80210ef6 0xe3c0bb8781022e) (w 0x2d43ba80790ee6 0x1dc41c781770f02 0x2d63ba80790ee6 0x238437d85d90089)) (q (w 0x27cc32a86b51502 0x10406180cf157e 0x168414d82dc830f 0x1dec3b78571126e) (w 0x1dcc30c83430efe 0x1c9447a877900f2 0x125401087830ea6 0x39c5b9853f022e)))) (q (q (q (w 0xa940b9826d057a 0x162447a8779030e 0x255406780c3096e 0x272c1da83990082) (w 0x1dec392847b059a 0x1e401087830ea6 0x1dd405a8117092a 0x1e02010c3430efe)) (q (w 0x1e02010c02102ee 0x4ac50e40798cf2 0x2d6153816f0a82 0x8208bc0510301) (w 0x1cb45e4412b8cea 0xadc2d285a311ba 0x5de31889a30b12 0x2bb4452803f0d71))) (q (q (w 0x61e1538631056e 0xd5c0ffc4df0df5 0x2baa107c6f1094a 0x1af435a820b04fa) (w 0x16942d18187041e 0x18c44d18807056e 0x1dec3b786790f02 0x1d4c0c180210992)) (q (w 0x1dc420c82a70ef2 0x61e09587830036 0x15c43c081770b9d 0x23640c380dd07a6) (w 0x843bd801b0ee2 0x1e0c15387790ea6 0x1f1c5f040dd8256 0x289407587811346))))) (q (q (q (q (w 0x5de1a1877f0ee6 0x3742d089a300f1 0x4ac3c182a702ee 0x8203cc0210ef2) (w 0x164c44540dd8cf2 0x1214585412b8742 0xe8409581b513e6 0x1dc44d182b7100e)) (q (w 0x18c40e087730036 0x1dec15380dd0f02 0x1d4c03c85590a1e 0x301a00dc0210706) (w 0x2f2c5c6402181de 0xeb402c407981d6 0x121c0658a7680b3 0x5bc43f866481bb))) (q (q (w 0x35c4d9412b854e 0x184461b801482ef 0x6d604d8280830f 0x83e274854d07d1) (w 0x251406387950a49 0x90a0dac077036a 0x87e307898d1672 0xbd214dc06706dd)) (q (w 0x180420884150892 0xb7625f89c08597 0xbee3e5895b0f75 0x29fa182c5ab036d) (w 0x1234427432d86fa 0xc4e189834a8687 0x941b980e71251 0x134c08083e107be)))) (q (q (q (w 0x1a043c4890301f6 0x134a1b7c47d0196 0x202c39e43838732 0xa442418894871f) (w 0xc5417b43b9904e 0x256c3de43bb8aae 0x11141a143df8f9a 0x1f0c4ad87b28687)) (q (w 0xefc5b3859087cf 0xbc1b243bf86ee 0xfee27b87c287d3 0x1f0220acc290f7d) (w 0xf5c00c429b8536 0x10ae2218ae887af 0x1efa177c2ef001d 0x1184561447392b6))) (q (q (w 0xa2c35a44618c8a 0x13444c38338894b 0x400d44bf80ee 0x13de2fb883889a3) (w 0x96a28fcad10f5d 0x13422b8c05314ce 0x262c37e459390ee 0x1a064ad87cc8b2b)) (q (w 0x1a5630186131539 0x14435ec5bf06a5 0x1bc6274896f1866 0x1a3a19ec6030679) (w 0x13a435d8a510066 0x16ec0db468f8a9e 0x1a3c5b5876a8d77 0x1eac56f801b07ee)))))) (q (q (q (q (q (w 0x1a3c34387e68d1f 0x1eac33d87db08fa 0x6c43b89188d1f 0x1a3c221833d0e4b) (w 0x2e5c37e473d8d02 0x281c17b835300fe 0x156c39e87db12e6 0x1a0434783150886)) (q (w 0x1dac00087248e7b 0x106439e867b0fb6 0x69435e47258d02 0x1c940db8a9f130a) (w 0x1a3c2ad8443062a 0x18820d2c6130d02 0x26ac2ad842b05ce 0x27720dbc1a50f7a))) (q (q (w 0xebc2088af508be 0x67437e80df12ea 0xc540db807f0106 0x24e4300883107d6) (w 0x1ef422486130ab6 0x4a409041b7834a 0x472090c45f0912 0x11ac61184ad0252)) (q (w 0xd8408381210596 0xebc092411d87de 0xb8461180b313ba 0x4861f7840d0822) (w 0x2f9c17083851415 0x17c40fc811d0242 0x1544300853101be 0x1fc37e819d007a)))) (q (q (q (w 0x2145dc829f0106 0xcf400d81b70f9a 0x1ef42ad89390892 0x292042c613034a) (w 0xfbc042834104c2 0x18c03f80830dfa 0x11240db87cd01d6 0x6b2042c1a50f7a)) (q (w 0x6c01e895f119a 0x6dc3e680071006 0x2142ad8449067a 0x472090c1a50f7a) (w 0x25c4ee819f053e 0xf141ea85bf1772 0x48443183530dc6 0xf42a8800b0022))) (q (q (w 0x156c49c81b70f9a 0x112419e801b0c26 0x2e04281a50f7a 0xb9c27085cd14f5) (w 0x203204bc35306a2 0x257c27081ad05ce 0x1d4400580970632 0x1ef42ad8449007a)) (q (w 0x96a005c085034a 0x77c2cf4085834e 0xe8c29185ce812f 0x4761a9831113ba) (w 0x258a090c3d512a5 0x48408e819d83f6 0x9dc32d8803012e 0x88c06b824b15ea))))) (q (q (q (q (w 0x2141f7860104b6 0xf42a8800b0ed6 0x184c2ad89390892 0x1f6a04bc1a50f7a) (w 0x25c031867b15ee 0xf42a8800b0ed6 0x196c14c81a50f7a 0x24e4224800b010a)) (q (w 0x6943de86130ab6 0x88c06b824a810b 0x156c12d8938812f 0x21404b800b0c26) (w 0x6943de803d0c02 0x20403e86fc810b 0x103c06c825a80fb 0xed45af87da823b))) (q (q (w 0x67e40184d90243 0x4741c289dd182e 0xd4418c831109c2 0x200a0dbc75106aa) (w 0xc641a986770242 0x2c0db82e709c2 0x1d4404286131272 0x6943de84490ab6)) (q (w 0x262c16241218cf6 0x24e4025811d0bee 0x12e22486130ab6 0xd1c0258677033d) (w 0x4840d287bd0ea2 0x92a025c00b010a 0x17ec12d819f84ea 0x1d441a58571014a)))) (q (q (q (w 0x156c49c8601007a 0x6943de84490c26 0x1f4390800b0ed6 0x29602580850242) (w 0x180401e840b033d 0x24e4005825b0ed6 0x184c2ad898b0bf2 0xb9c37e807d0e42)) (q (w 0x2140d287bd014a 0x984115400b8242 0x26ac3e680eb0016 0x29417386fd009e) (w 0x21409080630096 0x18a4005c1a50f7a 0xa1c43e404b817a 0x21619e801b00fb))) (q (q (w 0x1024025876b1232 0x12e0d287bd017a 0xb140bd898b0359 0x1a9c2e08be705da) (w 0xf6c2fb83ef07da 0x180401e87510822 0x15740258a6b0f9a 0x2960d287bd0c26)) (q (w 0x2314090c9350365 0x8a40038803050e 0xcc2ca419f81d6 0x6cc0eb8026836f) (w 0x88411181b7035e 0x6c4c782490486 0x180401e862b033e 0x6943de86130aba)))))))) (q (q (q (q (q (q (w 0x59c49a81ac804f 0x85c40188cd04aa 0x292003c01b000e 0x29ac3e6876b004e) (w 0x9e0d287bd0096 0x1ef40258a6b0189 0x9c00587ab034a 0x12e24b8534804f)) (q (w 0x29627486bb0a0d 0x246404289450ed5 0x9c202800b0f56 0x292042c1a50f7a) (w 0x6943de8601007a 0x2d6400d40a58aaa 0x6a062c7e7044e 0x3143b5833d0192))) (q (q (w 0x19ec3ed8919014a 0x9c202800b0f56 0x9e04281a50f7a 0x18041f5843f0819) (w 0x135426787da810b 0x1d4436380a5892a 0xf40b1800b0c02 0x10fc013808508da)) (q (w 0x2bc2062c1a50f7a 0x2b4a052c46d014a 0x36400d80a501c2 0x9c04285e3018a) (w 0x1a013c1a50f7a 0x69401e855d067a 0x1e01387cd01d6 0x1f34003873b0ed5)))) (q (q (q (w 0x1e00587ab004e 0x1f3400587d50ed5 0x29f4090400b804e 0x5ec0d540a58442) (w 0x9dc06b86fd118a 0x29412282490e86 0x18040cf801b0ea2 0x3ac3158627007a)) (q (w 0x1f340d287bd000e 0x19c4003c00b004e 0x9e1d383528017 0x13a455981551665) (w 0x31614383d8814b 0x1d62081c1030225 0x259a089c88908f6 0x1972090c44309ee))) (q (q (w 0x122c1f685490472 0x2e44005419f8c7a 0x70a0d7c55b034b 0x83c23385af07ae) (w 0x1c0c61982230756 0x2f7c39986030c26 0x1bc20dbc55b09d2 0x455981b70632)) (q (w 0x156c19e81af0eb6 0x1bc45c941b78036 0x19ec3df41d78ab6 0x89e1e182f683bf) (w 0xf7417c88690695 0x1d74479871907aa 0x156c19e867b0f5e 0x6c0db81df01d6))))) (q (q (q (q (w 0x1c2c36483ba836f 0x10bc07980f10976 0x184c18a89670bee 0x23243ac41df8242) (w 0x106433b80010ed2 0x17dc2178495130a 0x184c18a833d12ce 0x8ac33d81de8457)) (q (w 0x6de00d833d036e 0x77e18c898b06a1 0x156c1e785bf17ad 0x8e60078c248457) (w 0x20409481f90245 0x1bdc4a587028103 0x156c55485af0102 0x25b2040c00701ea))) (q (q (w 0xd5404080f595aa 0x19c400384c70456 0x77c61983110cee 0xfb41f583ef0806) (w 0x184c2ad833d0bee 0x233c4c8408188da 0x299c091c70b0e06 0x4a617c84130126)) (q (w 0x48e17c81230585 0x30b4070893d0015 0x222400541df867a 0x77c0fcc96d051a) (w 0x6424584650d1a 0x4a417082e50246 0xbe418883150632 0x209423686030ab6)))) (q (q (q (w 0x122c0fc41298102 0x19dc50841df88da 0xb840ef801903f3 0x3c4090422b8126) (w 0xb9419e80010eb6 0xa343b4425b8126 0x19c4290800684c3 0x8ae115825b08da)) (q (w 0x117c06f80270855 0x48441885cb009e 0x75c000875b0dd6 0x156c3098825067a) (w 0x8ac0948081035e 0x9e00d81b70cf6 0xe140d7c3c50029 0x96e5bd801483af))) (q (q (w 0xd2c1a982e100a2 0x1c2c0ef855b03ae 0x2094094822b004e 0x19ec0db801b0102) (w 0x19c41268006804f 0x1d742ad88c10e32 0xccc41282c10632 0xcf439b81a707da)) (q (w 0x30c4170825a8103 0x20430985310bee 0x218c0d741298ab6 0x156c094805106a6) (w 0x17dc41240818102 0xcf40408c330e16 0xb9c08e4081834e 0x1c2c18c8080823b)))))) (q (q (q (q (w 0x156c316811d034e 0x20619e86130c06 0x17dc1f683a70a55 0x2094c411081e) (w 0xfac43241af96ae 0x15440d7850d0eb6 0xcf409480bd047e 0x156c30986030c5a)) (q (w 0x6be5e2800a8253 0x6bc00041d78eb6 0x37c2d0833d03ae 0xd4c02780510242) (w 0x156c19e812905aa 0xb1c619404f8102 0x18b408e81a7009e 0xcf430986030ab6))) (q (q (w 0xc5418c8122809f 0x9c0d3811d009e 0x156c31681b70cf6 0x6c19e86030c26) (w 0x16ec41a8000804f 0x155409a852d0832 0x1bac16382c3032e 0x13e19e86130e16)) (q (w 0x2eec028c8ff0f7d 0x17dc1f583230756 0xbe402789d307b6 0x17dc0fb404f834e) (w 0x13c19e861313a6 0x20416381f68103 0x69c19e8613009e 0x1e7439d87be809f)))) (q (q (w 0x30b2040c33d0eba 0x1554040833d034a 0x2cca040c04f08aa 0x180c3168411047e) (w 0x91a06fc4e90c26 0x58a08ec5ad181e 0x472090c40f047e 0x2045c980df07da)) (q (w 0x48208ec04f0aaa 0x30b2090c983181e 0xfb4090805111fe 0xbe40278321063e) (w 0x14619e83db023a 0x13a42a780df0a59 0x47402f80510102 0x27c613009e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1026920227353051177),(2,981902380337037398),(3,139654688727166),(5,16711999614),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1474612),(15,4026744837),(16,3911038539937414791174),(19,1121523315305422900),(20,468400752277233669),(22,468412297619251205),(29,7114047510),(30,139649050722388),(31,598023),(32,3911124121526622322708),(33,58278277382166),(34,544992186539458567),(35,563017030409297997),(36,8781695140107338227888),(37,53332421566486),(39,616563963295334377436055404725),(43,32038674240281149647765508),(44,126457260597391),(45,74357498236005667501834391),(46,9076798002144061571207),(48,7305658333200229924999),(50,262469584678947758278638190596),(51,139102516093015),(52,27448221769),(53,3837251556495415623687),(60,69826438160422),(62,8389042196),(66,1121517267924459716),(67,6493974569610130817159),(68,12396648917279309365264),(69,68725181653069),(70,9039904516195934159002),(71,140203236565190),(73,972894630655205523),(75,9002970478057132163219),(77,468427692728459272),(78,9335043411426850447508),(79,468427692459982865),(80,1035950524204638342),(82,616567892599445576900804943969),(83,8228184702363708260488),(84,1134999473396588649),(87,41543364908085969758207428724790829221),(90,67103352950395508716527657),(93,892973),(98,68723637919785),(104,5838544903),(105,5704810549),(106,563003285440069692),(110,8389304380),(114,5838635027),(116,170158797841034070831063097208225380057092),(118,127558852010071),(119,222656003719174),(122,1135044003818635356),(124,1040490),(129,85218325659660),(134,1148555359436914878),(135,138546787393623),(136,8523726907),(137,64079267117609991331610664),(139,126455515504777),(140,7674638251220450508936),(141,262474119257706582842947469318),(145,574474001959604417141375287428),(149,69826371182633),(150,30829305680793252013326340),(151,1031442526463664276),(152,468430992873914404),(155,42041825443638678169279933591151755396),(156,125908377215139),(158,562979093835259945),(159,463926289976598566),(160,238718270792957957),(161,6308978775),(162,3837377684775725506565),(163,3984965149814423920645),(164,14905203422929881440260),(165,262473513614020486333089488900),(166,14315123789751604518916),(169,139646432780310),(174,810742502202318980),(175,9076811514592278274198),(176,1026915284316102788),(177,1121523316177797284),(178,269902968603732939256145231916),(181,69218862422775455957721223),(184,8449613206687674122437),(187,9298118379386046562428),(191,563005484933161020),(192,126455515504774),(194,36574064813484140019458089),(195,74357239914028594649202823),(202,3837161484502868074504),(204,1040457423105220809),(205,222108462866476),(206,1450109),(207,42041825443646537109557233356562145445),(208,1548415),(210,1121523866067017815),(211,990910679572979859),(212,262474118076930293647676858374),(218,4685950433463842185257),(220,16912982191),(221,990910679572848773),(222,68725852823612),(223,1819524075560099884),(224,1044962115666501694),(225,102266259734690),(234,1071984268623061157),(236,1044961020786016365),(237,4706086069875033720009534223843460),(244,57181517430831),(247,563017030140936269),(248,71939794170730649237487797),(252,136904231854287),(255,8275532635339594788097145954705452),(258,468430992873848879),(263,127008962420909),(268,12080816263),(269,54981420294184),(271,574473397238435683150463410340),(274,5172623584951930333818784113606856),(275,70125999554385140944257157),(281,1040509),(283,127008962699471),(284,8043730788922128744582),(285,8449626716386238996613),(286,9371981927318366642217),(289,846777897163456660),(302,3911115110478942232580),(304,138549739888680),(306,4094124054),(309,772460822341068900767429617575910729557109185769000714244),(310,385046),(311,8388976657),(312,224851335888900),(313,9076897086833086128283),(316,14905446626656480796713),(320,14610393321811267387465),(322,626468994877572400713565511733),(324,563017030879158349),(327,123315045764145496264917068),(329,9187478468785342161058),(331,1139514621721690274),(333,1139536064412590180),(334,9003056068993060806820),(341,4686022489958167199788),(343,140200551743650),(344,1148555359436914863),(345,7342691439533838475398),(347,68727664525357),(349,981897982156013608),(353,896305396087570564),(354,950348591616016516),(358,68725986992205),(359,4649047937567345533001),(361,3984965149814423953453),(363,68726255427661),(365,8043748802220925706402),(366,9408956492909435781240),(367,986406527840714899),(375,1031444175261311109),(377,954875284611965060),(378,1026932878649892996),(381,138552828133500),(382,3837386691974577856580),(385,17614380569794185001388762192885088260),(386,1148554809681158270),(388,139103724937380),(390,68725986926609),(393,70125667467950870096281735),(395,2787925302296982284059550938786404027631575174),(397,8523409190731657134287),(398,74357129229057803783684231),(402,1035941177416278150),(403,1035945575865442438),(406,4021840607618468773892),(414,1121523315305259177),(417,1013427027905683604),(418,27179245574),(428,27112849449),(429,1837526928123871308),(431,923326993851793540),(433,279256165802909733),(434,932334193106534532),(436,162182864191494),(437,986377388634980484),(438,8523620439),(439,7114334293),(442,9003056068993060839629),(445,8523395679932774629508),(448,180754056774254434498985984009),(449,53332690042959),(451,472934592031678486),(453,1139535514053419196),(454,116561655931021),(455,3911164660521278021652),(461,69827377635407),(465,74357940935342691024519315),(466,8302034753247350751377),(472,1351733),(476,8389402677),(479,32946918298147842523758608),(480,436896997912944662),(483,8781663611061588770958),(484,8302025743848468381841),(488,868393),(494,5839167558),(495,139652339761278),(499,126458200227942),(500,7637681711578803675270),(504,91880170278820815613100037),(506,544975691784421417),(508,70126146709430938404036629),(509,1139537163924217958),(519,990910679573102740),(522,1139533865389334624),(523,8389320789),(525,70125372288514438923477063),(526,9371981927318366920809),(531,71335183677961896652873934),(532,73752555643291295095881863),(536,999917878962077846),(538,8302030245798761267240),(539,1013428127551529110),(552,4612163447822349713449),(553,14966300769),(556,52232909922324),(557,68725651497020),(558,623995532539951399431013286036),(560,75264155698218545339392178),(561,1121520016635707478),(563,1099005318041018569),(564,73752998423698609201070285),(569,123159664394325),(576,434212),(594,15089999660526044921902),(595,69827377856609),(596,140202094854230),(600,1148541614467752086),(602,262472608174219037550433157124),(603,68726725238869),(606,9408843893572164190248),(607,4990007617582793113794749319946281),(613,68725987065947),(614,614085967522769794792330674326),(616,1026874047126208553),(619,32947139744644019507281964),(622,68725584339012),(623,563005484866117705),(627,3837377681477190885412),(629,15436906723),(631,8389484636),(632,130300651741281),(633,37782953708079374922121269),(634,75263823593770421912248452),(636,218257957208073),(637,9408879935014238273736),(638,5111783783781284835318434253938888),(639,1135030266232520913),(640,1121518367436087494),(641,4612122918174818156604),(644,1062977070777794724),(646,712724),(648,477415098693099526),(652,807170154911494033511581073480),(653,563007134804615245),(655,1008922873287385184),(656,69825498677335),(658,4899282966),(659,218258896920594),(660,1139536614974365860),(663,76473561142190688398115016),(665,563007134804648013),(680,1040457422299799716),(691,10847144909993683369990),(698,257522056684579659255986323476),(699,8560262142083443753095),(704,6510305367),(705,69827377619015),(706,572025877991931983),(707,123706333446184),(709,8523849838),(712,1639370194458083372),(713,8412278300897062854697),(718,8781695128562264572077),(723,1648378493358686254),(724,1648386740299874350),(731,572025878663061551),(732,76775349870719781553152165),(750,9003024534998502449353),(753,1121514519011033236),(754,1103503968993730758),(755,9335178530961013309619),(759,32039227705656504832114697),(767,4464566976134219612168),(776,9076811514592278274183),(783,68725987033166),(784,1144032512986611838),(785,3837377684226439815245),(786,4095636594410358423596),(795,68727664844845),(796,127008023109777),(797,20937592543553154054227872156991471634),(803,126456656355462),(805,56629748113444),(810,217711691661358),(811,9298194951023394496617),(812,32038674262801896899411984),(817,38387896242240906133602348),(819,1099008066954502308),(820,8523726942),(831,213856219611140),(832,139652339056725),(833,216055242866692),(834,9298194966416557285481),(835,55531511914569),(836,1751958533056086060),(837,222652312633348),(840,21762140573662811898560516),(841,7113875477),(842,1121523315305283765),(843,1751958533391728684),(845,9298203975271857487959),(846,3318043),(848,468430990793490473),(850,3350821),(852,3252519),(854,32039854998555396720361488),(855,1769972933713313868),(856,1783483730447679532),(857,1819512527466643500),(858,1842030525603495980),(860,32039670427514273861378054),(863,22541464928263),(864,8117553797861740028052),(865,1112492474403037348),(866,468400752277372945),(868,119860794826885),(869,53332622827593),(871,3252551),(872,2069045966237253913933491984211972),(873,4058752127208035762239),(874,6198664521646495924264),(875,1824016129241759820),(876,1783483732595425356),(877,5704589317),(878,572014334193623110),(879,3318097),(880,32040076422541273759072332),(882,9408961000908049268936),(883,80273342496875),(884,544992184458616854),(885,756685010740740136),(886,7114252329),(887,69827377872990),(889,468427692862677060),(891,1134987379439861884),(893,1010196854899893411803036221484),(894,1143994578694602878),(896,4706086068968265568331064403099785),(899,574469467897426503481458761893),(900,1031448024424554697),(901,1008886589873487968),(902,139103723774005),(903,1026930674324283433),(905,9408965512754550784190),(906,136903559970902),(909,6510190665),(915,1031448024021803144),(916,8523849822),(917,1117012568181407864),(918,8389492795),(920,53332018831433),(922,8523726870),(924,68725651152941),(925,5839069225),(927,9371972920119111884869),(928,5839069191),(930,9371972920119112179817),(931,2535563673971069091792501285961772),(932,56631627472937),(933,4685936918816468164630),(935,8449599694789079015572),(946,53332488593477),(950,9076798001594171441302),(958,3911115114327367581769),(962,3910970977696532832262),(964,6510256196),(965,696328),(966,455616642962511951453515063364),(967,69827377463341),(968,8523825262),(969,1116972980930379896),(970,26642407428),(971,495453140528414761),(975,1035953272043544681),(978,1040491),(984,1062976521022120100),(987,722988418703555085364703068164),(995,499956188252192790),(1008,1947346557761512175194606942601220),(1020,468396903785209861),(1022,459414994304696340),(1027,69827377741886),(1028,6308946005),(1031,9408812373322977894601),(1035,69825297104947),(1036,4899127313),(1039,9408839395470833500310),(1040,1121512863837200468),(1041,73752444949314405024301189),(1042,7969952822025367494789),(1043,8389042226),(1044,53),(1047,1067469668241670228),(1048,1040453574143418569),(1049,495453140528439366),(1050,1062977070777933987),(1051,1139536613296603300),(1054,572017632124526614),(1057,999917878962102407),(1058,140203236565158),(1060,8486529217774857560160),(1061,9371594577066536345673),(1064,3557064724),(1065,136905774579798),(1067,32039854985043497118449708),(1068,68725986926665),(1070,7933005284632488460420),(1071,436895894844112908),(1072,69825498669118),(1074,9076770979996205916295),(1075,495453140528185385),(1077,139649251532840),(1081,1121523864994226360),(1082,103912372674652),(1085,69827377766453),(1086,4026966036),(1088,136902620446792),(1090,563000534983155732),(1091,70125667436419618410561556),(1092,69827377725500),(1093,1040432),(1094,8523235366),(1095,8560320698775009566884),(1097,9408852905719624179910),(1099,12818202662),(1101,33551602663466231273193518),(1103,8389042212),(1104,9076811516241478590662),(1106,8523849787),(1107,477438192128532521),(1110,563007134804353069),(1113,1099008066954502340),(1114,9408974510600371904551),(1115,81919790981188),(1116,130300517498972),(1118,5839044646),(1119,54431530385428),(1121,8523227183),(1124,68725987065941),(1125,1148555905367113890),(1127,69825498636358),(1128,434184),(1129,1108005919353659542),(1131,98530332314965985013850118),(1133,163859),(1134,69827377856604),(1135,604184865318429912086009036892),(1136,218254266122244),(1139,95668787273862),(1140,8388976681),(1143,4949472509843348838667799039115412),(1144,563009333223538710),(1145,2751643665),(1147,10133946406),(1148,74357940935341591244529842),(1149,896271856083435561),(1151,5839142982),(1152,563017029335531597),(1153,6510329941),(1154,563000536661000252),(1155,139654687867004),(1156,16912310364),(1157,55531041890345),(1158,495453140528119846),(1160,9408965512754617892927),(1161,53332488560657),(1162,68726725247027),(1163,3837386691975651647561),(1164,16711139452),(1165,1122324),(1166,1139538264443338916),(1167,9002839869819446468756),(1168,92368641007625),(1170,9408965512754617868478),(1171,1148553160883396798),(1173,8389607521),(1174,68725986992148),(1176,1220630),(1177,3557081110),(1178,1122326),(1181,9076870068535266394199),(1183,1024053),(1184,8560320698775009263749),(1185,53332622778385),(1186,4899282964),(1187,9371909852130196578344),(1189,69827377766487),(1190,1148553160883421371),(1191,136903425753172),(1192,9076811516241478590614),(1194,38085074455495893823635532),(1195,130300517253180),(1197,712789),(1198,139654687866976),(1200,9002984003701568995476),(1201,1024048),(1202,69827377668156),(1204,57181517684783),(1206,138555176222816),(1209,1040455223679312073),(1211,468430992672825423),(1212,38387490413869084560539692),(1214,8560302678878136598664),(1215,722988418740655753939327975428),(1216,9187586560124268249257),(1220,1035937873579024425),(1222,1022420481855627428),(1223,1022418282630906004),(1225,1040457422433992870),(1226,136354542370936),(1227,544992186539229222),(1228,60480052568105),(1229,9335151509363249086587),(1230,77078171553884201188122744),(1231,9335065929974743187604),(1232,8302021240249244057760),(1233,69827377872958),(1234,138553900974141),(1235,138551887462461),(1237,1040449725718405270),(1238,1819512527466668073),(1244,507923),(1245,8523620443),(1249,47833453936662),(1250,13221855373),(1252,9408870925062982385760),(1253,68725986992208),(1254,468430992672604201),(1255,609133602644441471966394261512),(1256,1139528917520589001),(1257,8117540287063797440645),(1258,1117015317564457080),(1259,27179261958),(1260,9076798002144061571095),(1261,1024059),(1262,1144034165945630846),(1264,8523218991),(1265,1117012568382709880),(1266,604183655912936430039030988932),(1267,16912310332),(1268,8389402718),(1269,9408947493957323702462),(1272,119989798567733490413281301),(1273,8389361723),(1274,9408965508355497582782),(1275,1117010915222388856),(1276,69827176046639),(1277,486445391383535689),(1278,68726724984883),(1280,1135026966690889852),(1281,1220616),(1282,572024229798355023),(1287,140204376555640),(1288,138553499295951),(1292,1639378441399271473),(1294,572014334193483817),(1295,9076798001594171465878),(1296,136902620463176),(1297,125907236135081),(1299,9076811512392852299977),(1300,335879),(1301,1035953266741813289),(1303,1135029716073300092),(1308,5838807047),(1309,9076820523440800456902),(1311,8523702366),(1312,563005484933021741),(1313,68726725247029),(1314,1548350),(1316,1148544913740849353),(1317,544992186538844167),(1318,9003002018100078477460),(1319,69827176439887),(1321,4161232934),(1322,55528894308372),(1326,2535563671553401951530278143426606),(1327,1024062),(1330,14942434715138039472204),(1331,7859209291242790887558),(1332,968391031363379333),(1333,1121517267924459668),(1334,136903425769556),(1335,8523849825),(1336,8389115963),(1337,9076770979996205965513),(1338,122604069830694),(1340,1067478469435760772),(1343,32946918275626545650696196),(1344,262474420308403212803259908100),(1345,1013431426489106595),(1346,222656809050118),(1349,4026900497),(1350,1148538315999994054),(1351,418881500093194260),(1352,55531511914501),(1355,68727664902197),(1357,1044961021390258340),(1360,609136020532996765652469596294),(1361,1324114371378741267),(1362,1035937876733272169),(1363,109408319889449),(1365,125907840344228),(1366,9076770979996407218326),(1368,7859128219301800099880),(1369,1121527164602982497),(1370,47834259144711),(1371,1121522215726686392),(1372,3837377684775725768740),(1374,68725987041367),(1375,8389361709),(1378,9003002018649834406021),(1380,1044961021658693796),(1381,70126147119322284692897928),(1382,56628405936150),(1383,696342),(1384,8523849813),(1388,8302034753247350694048),(1389,1108012517094449353),(1390,9408884439714182586569),(1394,70126147096801536703266948),(1395,8449581680390569533588),(1398,4899110929),(1399,9076770979996205965462),(1400,1121518367436087446),(1401,1040444),(1402,9002984002601856114836),(1404,180229),(1405,4161085457),(1407,999917878962151559),(1408,1121518367436087431),(1410,9076838537839242788999),(1412,140204444541154),(1414,712712),(1415,123709488177287),(1416,2751627281),(1417,8449581680389965119635),(1418,6912925703),(1419,8781695141207319584934),(1420,8523235350),(1425,1031442526463713481),(1426,75264118773201901591314632),(1427,9076843046387410395302),(1428,9076798003793396162710),(1429,9335083944373252595860),(1430,136904231075936),(1431,138555176239228),(1434,9335178535360133562461),(1438,262474420013228281626552745988),(1440,32039855016569795229425670),(1442,1148545463832068262),(1443,51682885484566),(1444,712757),(1445,604184865318429938479321612437),(1446,69825498636373),(1449,1148544913942175945),(1450,9002961468658854166676),(1451,1220695),(1453,572025879535558743),(1455,8389402704),(1456,544994935452770340),(1460,47833655091220),(1461,5704851497),(1463,5839044627),(1464,56630687899667),(1465,57181517258799),(1468,69827377856572),(1470,5838635016),(1471,69827377684559),(1472,6308945939),(1475,544758000333999643855835906182),(1476,5838782483),(1477,574473699433001609407595872390),(1478,6308945958),(1479,1134986277444886544),(1480,1044962115666583639),(1482,999917878961578119),(1487,32038674249289996760563716),(1488,9298059812248247607377),(1489,140203236565127),(1490,1008926177124515936),(1493,495453140527923222),(1496,14610298741271156154444),(1497,1648378493358686257),(1499,8117526774614708363397),(1500,5838979125),(1502,572025878663061566),(1503,1112516666678870180),(1507,314473646016419480950440149036),(1508,309517049787042102961060036652),(1511,8560226109437797523465),(1512,954875284611965077),(1514,10773132750418941878293),(1516,139104864895072),(1518,69825297104934),(1519,8560320698774204096645),(1520,5839044670),(1522,70125372315538792245166215),(1525,1026930677478531177),(1526,8486511172590022500448),(1530,69825095983126),(1531,1035937873579024485),(1532,124809201172684),(1534,70126147164368727669645445),(1535,8523210793),(1536,9335169515514951745656),(1537,609133602681357510002217107588),(1539,222108462850094),(1540,1026935627428962436),(1541,4161134609),(1543,1031444175731146949),(1545,73752777022235678772707524),(1547,1139531116745236676),(1549,5838807057),(1550,1117002668415320073),(1551,56630687875113),(1552,56630687899689),(1553,98966181159044),(1556,1139533859148005463),(1558,8412679167448890220630),(1559,2150148367250544283765036835766278),(1560,8117540287063797563573),(1565,67625804152854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752635 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274c06c81bb16a9 0x6c33d804e80a3 0x30b43df404f804e 0x37e34a801a8103) (w 0x109c0e1823508c1 0x16bc2dd88350cce 0x83c27485550c06 0x47455980f4823b)) (q (w 0x19c40038a1108da 0x1da41308888823b 0x3d45c880010243 0x19dc3388007023a) (w 0x19ec23680df0aaa 0x13e00d833d009e 0x37e3e780010ebd 0x58a02dc05b0861))) (q (q (w 0x2d0207ac15b05de 0x2dfc02383010942 0x1d745b483dd0e52 0x1e743e787af0fa6) (w 0xbec04086311722 0x28ec02d40478036 0x1ca4168849511f6 0x1e744b687af0eba)) (q (w 0x127c3be405b8c26 0xb5c43084cf0103 0x1d643b4886b08f6 0x16c00087630eae) (w 0x9c023841901be 0x155433b867b009e 0x6c3388007067a 0x4cc0ad837a808f)))) (q (q (q (w 0x180c55985bb0cce 0x23cc38c405b892a 0xe3401980e10232 0x58c59485c50b8e) (w 0xdec0ad80f50a0e 0x1cdc24a823709d2 0x155433d805b0eba 0xce301833d0c26)) (q (w 0x1c33b872912d9 0x19a202dc0330ce2 0xcc02d8ab30b42 0x162a019c671000e) (w 0x19c40038ab30b42 0x9c023803305f6 0x16e33b804f0036 0x16c3df84170f5d))) (q (q (w 0x19dc023803305f6 0x6c013804f0cf6 0xce2c58006804f 0x26e451486db173d) (w 0x11e15388a517fe 0x25b43388233000d 0x59c5a2404f8cee 0x3d623b885680b7)) (q (w 0x6c02786030149 0x5411c40a58aba 0x2a8c27c8b0c8233 0x1d8c36c86a90a1e) (w 0x1cec1e085810e36 0x1f2a08ec04f01d6 0x1b9433b80070b16 0x4746168ab30b42))))) (q (q (q (q (w 0x476194804f0036 0x1dc2c5878b0f75 0x4a418280068253 0x19dc0278ab30b42) (w 0x10640008027087e 0x6027801b023a 0x2c242d080330ed1 0xce2748ab30cee)) (q (w 0x6c019868701bd 0x13c23e84190992 0x47421f80010eb2 0x29bc3f24001804e) (w 0xcc23e86868067 0x37e537894e8067 0x2e4408eca6f0f95 0x1c01980df087e))) (q (q (w 0x9c05286710cee 0x6000855d009e 0x1eb4027894b0015 0x9c00087990886) (w 0x6943cd4033929e 0x13c0198449087e 0xce01380010aaa 0x29617d84430f51)) (q (w 0x19dc338811d000d 0x37e0138443009e 0x13c0198b4d0015 0x1c4d388888017) (w 0x11ec00580df0ce2 0x41fb8677014a 0x20a40278033004e 0x1e1438af28003)))) (q (q (q (w 0x4f443e89f10d61 0x96400d400b842e 0xfcc0788432804f 0xb8c3838aaa8067) (w 0x19cc3b5404f879e 0xa8434b40a58eba 0x476241876881bf 0x1ae2094c4c50979)) (q (w 0x102099c17302ea 0x32c3c4847d0eca 0x155c58b41358ec6 0x5d6078843082c7) (w 0x2faa0cbc0c70f29 0x1d6a0d2caa5046e 0x6fa0d7c75912b6 0x3e43b541b78f1e))) (q (q (w 0x192413089648377 0x77e324826083af 0x182c2cb8c0f1165 0x2f403e876883ef) (w 0x10fc30083eb15ea 0x19c43b582870226 0x1264040407d8ed2 0x1d8c3ac847b099e)) (q (w 0x114c59240818eae 0x41b8835d0102 0x1baa040c6710ed6 0xb8453488650126) (w 0x25e43c8411387d6 0x2224430828b04fa 0x21ac089875908f6 0x1d8430a83710102)))))) (q (q (q (q (q (w 0x19c43b586310002 0x9f45e340818036 0x11ec31888890516 0x11ec267849910d6) (w 0x20421f87590227 0x1da4338876b00fa 0x1f61b880010ec2 0x251a040cb570eb5)) (q (w 0x1f44f4822b8ce2 0xa1c442407d8ed2 0x2bbc25d82ba846b 0x19c40eb876a8473) (w 0x2bc2123c76903af 0x8e61f586150472 0x3cc55880070035 0x221400d40078472))) (q (q (w 0xa4c580846d1562 0x77c05e87230986 0x1d6403e80070ed6 0x1d62003c769048e) (w 0x204003843f03ae 0x23743b540078ed2 0x11ec4e583770ce2 0x44c3b540818ed2)) (q (w 0x1da433880010ec2 0x892040c7590102 0xaea089c3670972 0x13f40ebc45f0982) (w 0x29ac03e84c90002 0xe8a112c0070102 0x140437582db0172 0x18543918af11602)))) (q (q (q (w 0xb9c27581d70c02 0x178c5358225025e 0x1c03e80010102 0x1f6111801a800f) (w 0x1c08e822b099d 0x2e630584688103 0x4763fb80670f69 0x75e17f853f0db9)) (q (w 0x6c2111c28d1401 0x6a0d8c1ad047e 0x91400d414f829e 0x8ae124801a844b) (w 0x6a11cc24b0035 0x8a406d423f8486 0x35e06b801a81b7 0x6a06cc0d90035))) (q (q (w 0x182400d42438c06 0x91e307801a848b 0x6a124c60d0035 0xa5400d42218442) (w 0x5560aa801a8497 0x6a0acc1590035 0x8a40ae415b82b6 0x906120801a82bb)) (q (w 0x6a126c91f0035 0x263400d4259852e 0x9d64c7801a84b7 0x6a14ac8250035) (w 0x8a4572429793a6 0xb06534801a8533 0x6a163cb870035 0x2edc00d42cb94ce))))) (q (q (q (q (w 0xbde361801a85ab 0x6a182cbdf0035 0x8a461140af815e 0x69e0d3801a8633) (w 0x6a18fcc310035 0x1b0400d40938126 0xcce11484288647 0x6a10cc2290431)) (q (w 0x8a438041f183e2 0x87e10f801a867b 0x6a04bc0970035 0x8a40ed417782ee) (w 0x83e107801a83b7 0x6a114c78d0035 0x14400d419f833e 0x6e0d8801a80a3))) (q (q (w 0x222c4618c070571 0x43d941b1854e 0x39c35f43418f72 0xe6c2c18338868f) (w 0xd8622c86e08673 0x1a2a0a0c0cd0281 0x8842fe436781c6 0x9dc11c43778c86)) (q (w 0x9d613a850a870b 0x12921c6c6190ed9 0x1ac345439b84fa 0x8c0a5406b80ae) (w 0x85c12a823102e6 0xfac21e880e8297 0x39605f80e482e7 0xd41aa85c30725)))) (q (q (q (w 0x12cc4a88319005e 0xfac2ee85df063e 0xd0c22083cd05c2 0x2b14046800e806b) (w 0x289c4a88319022a 0x23601a83eb0882 0x10c400b83170031 0x2b1418c80db086e)) (q (w 0xfac22085df0bd2 0x23456c4115806a 0x12542208115011b 0x8cc0bb4231961e) (w 0x69c33a86fd0cf2 0x110458782310582 0x12ac08a8b288463 0x69c05884370032))) (q (q (w 0xc5e01a84410022 0x19e4153880702ed 0x186408a8ac50dfa 0x8c41f584410bbe) (w 0x45618b84b3161e 0x5dc33a82330c41 0xd412382c1026e 0x25441f58a27161e)) (q (w 0x45404684b31142 0x23622083170966 0xb9c04e893f0ded 0x177c0c38247081e) (w 0xd41f5808d0822 0x2dc23541158882 0x45400c84ab1652 0x10442ef85e1144e))))))) (q (q (q (q (q (q (w 0xfac2208035011a 0x640788436806b 0x23601a848d0912 0x102c1a68b9507d1) (w 0x2dc4118364816f 0x2de18785e507d6 0x2dc247858b0e99 0x2341e984af161e)) (q (w 0x2dc3a88441006a 0x23401a8441161e 0x456257817307a6 0x2dc3a882330e99) (w 0x4542d083c700aa 0xf4c0468035091e 0x1104257843702e6 0x88c3284055861e))) (q (q (w 0xb0c44989dd0c62 0x54541800f1402 0x1224246808d00aa 0xfac01a846d091e) (w 0x1444545819a806b 0x2f845b782a50d16 0x5bc03c8baa80ab 0x2360e682d280f3)) (q (w 0xb8c2cc85630a09 0x4560ee815c816f 0x194454b837f0b21 0x5542844137850e) (w 0x29fc25b41738ad6 0xfe406a418786ae 0x77623d8235050e 0x6d2111c28d0951)))) (q (q (q (w 0x165c21341b58a96 0x2342118c49317f2 0x158c172835100c6 0x274460b8230846b) (w 0xb4e591856305ca 0x158c17280c9110d 0x123c20a430f88da 0xd3609d889e862f)) (q (w 0x1f6450883270aa2 0xc5e1878317046a 0xeb408fc4db023d 0xc6405980190752) (w 0x2efc573803101b6 0x1c242b182e50bda 0xb0a1abc727091a 0x154456d80310032))) (q (q (w 0x47a1c9c13909d2 0xb0c58980b30162 0xc9c1d680a10272 0x1c2424683570726) (w 0xd5e11a83170e4e 0x20c017833d15cd 0x1c9c1ab833d85ca 0x2a5a18bc563062e)) (q (w 0x1f6c28286310b12 0x182c50f881f0bd6 0xd5e01a83eb05ca 0x2aaa0d1c1a302b9) (w 0xe4e22f8493069a 0x158c19e831906ae 0xd416987d9025e 0xd5a1d3c30f062e))))) (q (q (q (q (w 0x2b221abc12f0162 0x117c1ab836b0072 0x1f641d3835509fe 0xc5c097803505a6) (w 0x158c1728139061e 0xbc01c8aca861f 0xbe097856305ca 0x1ffc3eb887b1001)) (q (w 0xbc18c84f5103e 0xfac01a812f0272 0xd41698392805f 0x16e4027815c825f) (w 0x2aac2b186710c5a 0x13c09787fe809f 0x13fc55583550062 0xbc22f842d0926))) (q (q (w 0x182c01a831505a6 0xc3c11a856305ca 0xc3c1a687fe805f 0x7540d185ce8063) (w 0x278c01c83ab1716 0x2cac2cb8c010e1a 0x158c1728031182e 0xbc18787c9046a)) (q (w 0xc64059811e8063 0xeb45088ae70586 0x28419385f7067a 0x154441b888f1716) (w 0x158c17281390062 0x7e2018c02f046a 0xc400083270cf6 0x124a017c235005e)))) (q (q (q (w 0x17dc03f80b70e4e 0xccc5738b2b03b6 0x182c01780090432 0x36a017c56305ca) (w 0x103c2fb83ef17fa 0xb94305802f081a 0xf140b5402f8ac6 0xfbc08c8299058a)) (q (w 0xc62b182e50272 0xe600a83c50625 0xd2c18f83d30461 0xb0c1af8365058a) (w 0xbc04985630272 0xf3c2bb404f85ca 0x17dc14a40398072 0xe402740b3860a))) (q (q (w 0x158c01780b305ca 0x1c64588875c8073 0x2f438483b509a6 0x15dc1ea846d15ce) (w 0x4e42b180b306d6 0xb94017831f0126 0x6a027c03907da 0x17c02781730b92)) (q (w 0x2cc1b5857700a6 0xfb457380930272 0xb942b1802f0072 0xbc48d8350805f) (w 0xe41f68ae7017a 0x1da2017c2e50ac6 0xee438f80399622 0x11b41f6874f017a)))))) (q (q (q (q (q (w 0x13e1da83d509a6 0x2fe444781150a09 0xb94305804f0d92 0x13e1e283cf0ac6) (w 0xf141e784831401 0x2e3c24180388127 0x13c0498323017a 0xed417284d308da)) (q (w 0x280c3a7403987aa 0x1c5c2fb80730916 0x19c282875b000a 0xb9430580390b2e) (w 0xf54017843d0ac6 0x55201cc3c5079e 0x2b2401c804f869a 0x1412039c2e50ac6))) (q (q (w 0x165c41b8173050a 0x24e2b182e50c16 0x1f2c10d85c502e5 0x13b4269846d0126) (w 0xb9401c8183076a 0xe6017843d00e6 0x1ce1f783ed0231 0x2df40e7827f0295)) (q (w 0x3ac3fe887d10a2 0x60c3e984ed0192 0xe43df84150fb2 0x24e0178445087a) (w 0x2be406887e100a9 0x2e34075850d01fe 0x17240d681671712 0xca4049815502e6)))) (q (q (q (w 0x1f4c1a4856305ca 0x113c3df83d50e32 0xf1401c843d174a 0x1560178445079e) (w 0xf5438c8c1b0f7d 0x111401c875d087a 0x193a01cc055005e 0x227c2ea813b03b2)) (q (w 0x158c1728291104e 0x111421e84150fb2 0x67400d4055805e 0x1c2c03f834f00be) (w 0xb943a782d501ae 0x6e01784450ac6 0x11b420383850ca5 0x1f6401c860b0036))) (q (q (w 0xbc222843d082a 0x17e417281730b12 0x158c02a8155111e 0xd9403f8be48037) (w 0x8ec01881548127 0x17dc1f6888f016e 0x6e2b1860b0036 0x70a059c5bb1249)) (q (w 0x13141d9894d012a 0x2dc5d240958b62 0x1f4206dc5f10c82 0x25417c83110dd2) (w 0x6c3ae80390272 0x111421e87bf01d6 0x244412b4115805e 0x2eac5c685a1092a))))) (q (q (q (q (w 0x1d743e88bed02de 0x1f42fe411981d6 0x23c18280730586 0x46427484671746) (w 0x182c09c811501b6 0x111421e87bf0ac6 0x36e02a801b005e 0x4562cd81590a11)) (q (w 0x5bc3748bcf0321 0x4ec3e88bed01d6 0xe406d8bbf0c2e 0x6c3ae843d0f7e) (w 0x15408a802f088a 0x1d3a06dc2e50ac6 0x162446e846d16ae 0x182c2f585ed0a0a))) (q (q (w 0x1f6c3df856305ca 0x10f420a87d901b6 0x1e208cc02f088a 0x3ac3ae87d117da) (w 0x1c2c0be8b26823f 0x1d3c32280d70386 0x1cc46e846d015e 0x2b6c1828589174a)) (q (w 0x13a42a884671166 0x36c3ed8119023e 0x1f6400d8055022a 0x182c09c87bf082a) (w 0x111421e856305ca 0x145444d401b805e 0x233c51f883d0b06 0xab423f8471171a)))) (q (q (q (w 0x3ac24e8bbd11ba 0x10f425387ca80ab 0x165c2c4801b005e 0x1cc2c4805480e7) (w 0x14543f740558036 0x2e445c688cf107a 0x1cc24e805501d6 0x15600d85630b2e)) (q (w 0x142409d848102e5 0x1ce2b182e500aa 0x5bc0c88bcf0a39 0x1d6c3e18541015f) (w 0x3ac2a0807881b7 0x1cc1b680da80f3 0x22cc28484e30276 0xb9430580550a0a))) (q (q (w 0xe4017843d0ac6 0x176c36840558036 0x6445c4825500de 0x74c02b407381d6) (w 0x11fc328864d04ca 0x2dbc61d88e11762 0x1bc1a782f9084a 0x3fc0b680eb00c6)) (q (w 0x1fa43f7807300af 0x158c1728329015e 0x3ac033801b0072 0x1da44bb861e80e7) (w 0x6c02580730ec2 0x187a039c0eb00ce 0x12c3b083870936 0x2be07580670152)))))))) (q (q (q (q (q (q (q (w 0x3ac07f818b12c5 0x6c03980a9015e 0xa243f7407380ce 0x95402585130236) (w 0x17442ec80eb11fe 0x14142c4857d0bae 0x17642eb84e3156a 0xb94305832900e6)) (q (w 0x1ce033801b0ac6 0x9542ed841b11fd 0x1c4a054c0eb171a 0x15c3b58129055e) (w 0x1d8a02bc0a901d6 0x2a402b87e902de 0x14242f8859b021e 0x4ec5df8aab111e))) (q (q (w 0x158c172813900e6 0x19c02a801b0072 0x21140b380a880af 0xfdc02b8551007a) (w 0x15401c856305ca 0x1ce2f589ea80af 0x10f43e283d10eb5 0x1ca02bc057005e)) (q (w 0x2be2d880a9898a 0x14242f880b3000a 0x13c5df8aab111e 0x1f3433787cb055e) (w 0xbc21e85630272 0xb9402b8a2300aa 0x288c09c82ae800b 0x2be05782e500ae)))) (q (q (q (w 0x142405780b317f1 0x17c42f585631556 0xb9402b8a23055e 0xec40aa40af8272) (w 0x1082057c057015e 0x19342e98c3b0836 0x14242c480eb0072 0x158c17283f7007a)) (q (w 0x1403380551006 0x6c05788030906 0x6e002806700aa 0x2a02018c3ed0061) (w 0x242402787ef0506 0x59c422874f08da 0x24cc11681eb04c6 0x2f406080cd1772))) (q (q (w 0xf409d806710a2 0xc410b83f700aa 0x8ec2b1888f02aa 0x182c00d80b700ae) (w 0x1422002c00501d6 0x16c4039401b92ae 0x2002018c3270142 0x4e401cc94b055e)) (q (w 0x158c08a84450fae 0x10f422487c905ca 0x9d2027c02f000a 0x5202bc60b1262) (w 0x15c12f80930166 0x3ac027894b1002 0x1f5c09c80110012 0x112400287c9088a))))) (q (q (q (q (w 0x2aac5df802f087a 0x223c2f882e50a12 0x25439540098ac6 0xe440080310166) (w 0x4e42f887c91296 0x15445df8115087a 0x1f5c00485091556 0xbc2228449000a)) (q (w 0x262b1888f05ca 0x22018c5211001 0x2617285631592 0x112422284830fad) (w 0xd3a01cc005005e 0x1fb407f8063154e 0x1412027c0eb09d2 0xe4146804f12ae))) (q (q (w 0x240aa87670c16 0x10f43e482e50ac6 0xe60178449000a 0xe41ea88f30e39) (w 0x3ac00481550ece 0x14224843d0f92 0x90432e4009805e 0xc201cc60b0e9e)) (q (w 0x17dc01c846d0cde 0x165c41b85050be2 0xb9430580090ffe 0x1f2422287d70ac6) (w 0xbc21e8449000a 0x10f45a487c88013 0xbc22480050012 0x198c0e68962800b)))) (q (q (q (w 0x18c43288b7906fe 0xbe4ad86d48013 0x115c004403194be 0x1924130801f0ca2) (w 0x6fc345802f0c62 0x6bc002875f0c6e 0x10643b186611702 0x1d5c183802f0c62)) (q (w 0x592018c03105fe 0x9843288b790176 0xaa431886490ec6 0x1bbc25180398546) (w 0x77c004404f805e 0x1984018841f07c6 0xbc52f802f009e 0x98401c82b88013))) (q (q (w 0xc601786490946 0x161c027c1b70571 0x1d8c146874101de 0xbc4f4875d1702) (w 0x2e415d40578eae 0x24e5528beb034a 0x2b1420880b11805 0x10d40af86110956)) (q (w 0x694049861b0c16 0xd43918aa517d6 0x17ba049c43b07d6 0x258c55f80ff03ce) (w 0x104423689f314be 0x1d8c05f80c9048e 0x267c3b480350eae 0x3ec21d83eb017a)))))) (q (q (q (q (q (w 0xed41d2409581c2 0xb2419b83351242 0x482050c757081a 0x177c050846d091e) (w 0xfac218843305f2 0x1dac01a80930876 0x24e25980950962 0x11b413088890b0d)) (q (w 0xbc03381270792 0xaaa04ac0930eb6 0xbc31880090072 0xe5452f826f0b0e) (w 0x1c44049875b005e 0x41400f4009812a 0x1a7410388a500ca 0x1c44072804f057e))) (q (q (w 0x1d8c22789a1024e 0x1d6c0338261005e 0x8bc18f401f8126 0x1b5c2c285db07b6) (w 0x18c4328804f08ee 0xdc41a182e1017a 0xbc3b1801f0576 0x19c1308009086a)) (q (w 0x261e980930eb6 0x1d6c004803100ad 0x161a004c5870126 0x2422280570062) (w 0x226a004c0930eb6 0x1264265401f8286 0x187c1cc89e8805f 0x120c328863309a6)))) (q (q (q (w 0x1924004875d04c2 0x2433787688013 0x1d9a004c7630376 0x292018c0090cee) (w 0x243b38031000e 0xe444487688073 0x1c8c149826108da 0x12cc01880090ece)) (q (w 0x1d9c01880070eba 0x19ec3b340078012 0x19b404040318012 0x243b380310eba) (w 0x1c1b6875a8013 0xc43ae80090ed6 0x215c5e4845a800f 0xc61cc86fa8013))) (q (q (w 0xe0a01cc0ef0361 0x1c3ac813508fa 0x2062d289a280af 0x24e20083730081) (w 0x35204ac8b70471 0x11ec1438a4309e6 0x1bfc2d485188143 0x2a140a440a58d9a)) (q (w 0x4c45258575019e 0x3f40118302815f 0xe5c2ff40b187fe 0x32c2ba40c18676) (w 0x15c48140c981a6 0x9844b2876a80af 0x1d6433c86750ed2 0x15c3ae40cd800e))))) (q (q (q (q (w 0x1e0038759019a 0xe202bc06b0d65 0xe6153803f1372 0x15e15282a100ad) (w 0x1ae07180e70cfd 0x33600782ef1535 0x1c6c03887950501 0x2782038c10101f6)) (q (w 0xd6c027839b13f2 0x18c4186802f0dae 0x13e0d98006805f 0x892069c9010e8d) (w 0x55400340db8276 0x1cc44aa84ce81cb 0x43e4c0800681fb 0x1f6c3d780550f39))) (q (q (w 0x4662b7800680ab 0x95c02dc2f900b5 0x24ec039829f17c2 0x46e30b85ab01d6) (w 0x47e3c883a10c49 0x252090c5d5102e 0x4be482812984ee 0x4a623d812901a9)) (q (w 0x1b9c33780f90df9 0x295426841358dee 0x256c08e41398196 0x25e1238096823b) (w 0x2c920a1c4c115fd 0xd7405c41498002 0x44e30c81128173 0x14ba028c24700a1)))) (q (q (q (w 0x15e426b414b8c0a 0x2ce32080b282ab 0x67a0acc57b1135 0x1514060415d848a) (w 0x11627280448183 0x1a0afc211000d 0x15a4003414f829e 0x5ae2b9800682cb)) (q (w 0x1a0b6c565000d 0x15ac00341738aa6 0x62e2ac800682fb 0x1a0cec55f000d) (w 0x834003419f8426 0x1ee03d80068347 0x1a03fc07f000d 0x5ec003417982f2))) (q (q (w 0x5460a8800682f7 0x1a0abc157000d 0x9c00340838106 0x6960d58006804f) (w 0x239a003c1ad000d 0x60c0b041ab8306 0x60e0c1825e82c3 0xdba0d6c57b0c75)) (q (w 0x130c1c641af8dce 0x924072850a8363 0x6ae0f981aa8367 0x11420dbc16d0365) (w 0x19d437e41bb93b6 0x297c09a41bf854e 0x27e432c41bf837e 0x8740f68120839b))))))) (q (q (q (q (q (q (w 0x140a090c25304ae 0x6f62698399037a 0x73e24184cf051a 0x4d60df870b026a) (w 0x6be0df81af0e15 0x1144b488e10ca9 0x7bc1cf801e837f 0x12742db8b5b119e)) (q (w 0x18dc090401f8c62 0x48631882a70f22 0x5460af8151000d 0x10ca0e9c2470471) (w 0x27540eac439067e 0x142428382e30bd6 0x27542ef81d483b3 0xb8c17489f703b2))) (q (q (w 0x5b42e741d98a12 0x57c0d181c283b7 0x7ae23d8a4283bf 0x7be2cc82eb0a11) (w 0x74a0f9c3eb1825 0x19c3cc41f9842a 0x83613b823e840f 0x1f3a108c29f0219)) (q (w 0x43eb8547011e 0x176444b89f48427 0x5bc43389cd0b42 0x13a40ab89408433) (w 0x9c316415782e6 0xbc44b0416b82d6 0x6a60f681a88437 0x5aa112ca750169)))) (q (q (q (w 0x14c556416b8486 0x185400083eb1542 0x8be002879c845b 0x2aac56e89271749) (w 0x1f443ce84e90b56 0x15042a5813b0f9e 0x64c0c685370a8e 0x108c1ce8420831b)) (q (w 0x26b40cd8a528327 0x5bc4e442318406 0x1ec043423582ce 0x2061548080810f) (w 0x1f44424853f045d 0xc941c684cc845f 0x1a1400286568477 0x62c0bc8b268483))) (q (q (w 0x94e0b7890c8487 0x142212fc59703e1 0x1664130c16d01ca 0x30843f74263981e) (w 0x9d649f87ee84cb 0x6400a800f0269 0x563fb836e801f 0x256c03481ff01f9)) (q (w 0xe6455f82cd09de 0x6623d84d3099e 0x30c06781bf0659 0x104067c4dd096e) (w 0xe6400c87a112aa 0xb3455f84d3099e 0x6623d84ef12b6 0x17c415785bb13e9))))) (q (q (q (q (w 0x130c0d98261022a 0x6400a404182da 0x1e6a00cc66f0cbe 0x19bc32b40fd8a7e) (w 0x4563cf853703ba 0x17ec2fb8b4b0471 0x1ad413680e10866 0xe640de86fb04ee)) (q (w 0xb3455f84d3092a 0x13bc4f98249099e 0x1864337865708f6 0x4540728bf70a6e) (w 0x7763cf861d089a 0x3f64ad80fd07f5 0x24540948331077d 0x8040f28251042a))) (q (q (w 0x1bec35a82a5057a 0xb3455f84d30732 0x11ec27789f3099e 0x9240ee80fd0cae) (w 0x1e7c5fb811501ca 0x2340cd40198032 0x19bc0e787ba81fb 0x138c14e40198032)) (q (w 0x4561ca82fd174a 0x7409982151679 0x27cc55f812f0802 0xd6c1b8848505e6) (w 0xb2426e803f00d2 0x92402082c9022a 0x1f4c39b816d01ca 0x1e7429f895b0f7e)))) (q (q (q (w 0x2f5405840698f5e 0x16341ad80af0d4a 0x13944fd8ab905fa 0x1f3c16882d709be) (w 0x20a433787d900d2 0x256c3df844d0226 0x1ebc3e8879d0a7e 0x6630e80190fa6)) (q (w 0x1adc4eb8aed0415 0x6633a801880d3 0x1a42057c66f05f5 0xa3406e40b19516) (w 0x24c067895481bb 0x23241cc808b157e 0x6bc07981d48117 0x17ec03e81b3060a))) (q (q (w 0x52067c17d0bf2 0xac0c341158cde 0xe644aa809309ba 0x272c46482cd157e) (w 0x256c194865f0057 0x24e324847b1212 0x6f406181bf1349 0x24c4648a91071e)) (q (w 0x454324847b1212 0xb24243812e8127 0x9242618041019e 0x4be39b861901ca) (w 0x3ec105806d0f29 0x1a2454286b70202 0xa8404686b30d62 0x4c2036c2b9057e)))))) (q (q (q (q (q (w 0x3ec3ca80250046 0x1acc3588a850202 0x114036828b04fa 0x4bc3e784e512d2) (w 0x1f4c3e8866f0fb2 0x9641480190126 0x10406782c90251 0x1b630c80e50492)) (q (w 0x2bc23d808b1395 0x943e187c50f7e 0x256c00c83290cbe 0xb242fc8094804b) (w 0x22e12485090a0e 0x19d401240938b12 0x130c036812e804b 0x1f7c23d802a80db))) (q (q (w 0xca432f806d1092 0x4c0d7402b8832 0x1f62036c017001a 0x1fa41b74015802a) (w 0x13b429c8849012b 0x1b400c80150056 0xae031804e8033 0x20a4012866f0031)) (q (w 0xb2400d40198cea 0x88c243801b920a 0x1f0433780e505f6 0x644ad83e70a72) (w 0x6641480250a6e 0x1eec012c1cf0f5d 0x19d400c80cf8cde 0x24e13b80928033)))) (q (q (q (w 0x52036c06d0e5d 0x17c415840158cde 0x842094c6170486 0x57c0d182bd1196) (w 0x12dc2c485cf03f6 0xed424a839912aa 0x197c4e584cf059a 0x11ec484818b0b56)) (q (w 0x543378419025f 0x1f6200ac01900da 0x5600a866f01ba 0x256c0974131815e) (w 0x4c400c806d0c92 0x202424a811a80db 0x540c5806d0f7e 0x3cc03040158032))) (q (q (w 0x66190817b00f6 0x9200ac6750029 0x5433787bb0cea 0xaf413c82b8802b) (w 0x17cc17c8218804b 0x38430c84330862 0xddc0e14061959a 0x1ee12d8b4a80db)) (q (w 0x1eda097c22111f1 0x1fe403580f70d3e 0x3de33787d880d7 0x1f3a098c66f0f51) (w 0x151c3e8879d16a6 0x122099c5410a96 0xdf40aa404986ea 0x2840f580d5027a))))) (q (q (q (q (w 0x532050c287042e 0xc426940d581be 0xa8435a82cd099e 0x192423d8909054a) (w 0x4fc0a2826a8063 0x26643a484e5132e 0xa2c018413d82de 0x106426882bf09da)) (q (w 0xa8415281150142 0x134208ac0af002a 0xa94050803109da 0x11ec55f895b0542) (w 0x1f42018c015022a 0x19ac08685a10f2e 0x552050c62f0ba2 0x456328864f090a))) (q (q (w 0x6340c7802301a9 0xa7c3e78137046a 0x1f4c06f86f5002a 0xf8454283fe8047) (w 0x1e7402b82d10006 0x1f442d580731492 0xa9415080090e92 0x8c29987d30336)) (q (w 0x3dc30c84c30142 0xa3400a829f0062 0xe01880f70f7e 0xb40a28029117d) (w 0x5405080230006 0x130c30c829f01ee 0x1efc09980310f7e 0xe4ad8031002a)))) (q (q (q (w 0x1f3c0e88235031d 0x130c05086370c9e 0x544ad87bf0c32 0x1efa004c0f70516) (w 0x84c5a982f907ba 0x151c3e8879d0f9e 0x8e00a85410a96 0xc401180090005)) (q (w 0xe15e8675053e 0x264228ba30355 0xa648a890102a9 0x1bea016c5410129) (w 0xb342698089076e 0x27cc35986b50dbe 0x13b42c9403188f6 0x2a1446d40318062))) (q (q (w 0x1fdc11840578d16 0x28a436d8057116a 0x22600a80030cde 0x15ec3ef81850fd1) (w 0x229c3f240958af2 0xc04a866f0fde 0x5404484d1002a 0xc2044c0f712b6)) (q (w 0x24244ad820903fa 0xc623d87390c92 0x17542ed821d0051 0x11ec484836e8053) (w 0x130c05040958c92 0xa7c15082b5022a 0xa2050c2030c32 0x9441cf821d1792))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c05082530d42 0xa61018b7302de 0x1d2409e84df0dad 0x2dcc118802905ae) (w 0x1f4c3e887bf02de 0x197c4ad8089012a 0x52014c0150006 0xa60148023005a)) (q (w 0x43400785e10091 0x8dc3378a2f124e 0x197c2a684e90012 0x185c00181fb002a) (w 0x1f92016c0290b56 0x256c016866f0272 0xb607b80af002a 0xc600a80030062))) (q (q (w 0x302024c4870059 0x139c26f8a5d0312 0x22616b81fd05a2 0xa1c48580a106c5) (w 0xc0fe802d113e 0xc400a895b0f7e 0x190425c810c8143 0x240f88599001e)) (q (w 0x23c2004c5ab046e 0x173c0a285890f2a 0x29241ea816709c6 0x1ac43ce855702c6) (w 0x1f3c02489f30112 0x80c38c80a10012 0x1f4c3df820903fa 0x544ad802d0062)))) (q (q (q (w 0xa42d5800303f6 0xc01880228007 0xa1c00540038cea 0x33a004c2a50542) (w 0xc72001c6750006 0x1d41c0400b81e6 0x8e5b98c06802b 0x1f92014c48b001d)) (q (w 0x42441981c302a2 0x4942d085b30b7a 0xae2016c6410cd6 0x13aa010c9b90042) (w 0x42c007827304c6 0x8414f8125005a 0x164029805f03d2 0x44079843905f2))) (q (q (w 0x1fdc12383eb0c32 0x9043f787a9007e 0x102008c66f0006 0x2d843f2802d85e2) (w 0x66c15f8a19038e 0x4d44eb85110df2 0x3c407d826d0076 0x1874008823b01c2)) (q (w 0x1fbc38d803f0fee 0x4633787a90006 0xdc0f081db05e9 0xcdc03180a3138a) (w 0xf2c04883b305f2 0x77c164809f0e3e 0x28444a68177149a 0x441ae85b10016))))) (q (q (q (q (w 0x1ea412383eb0c32 0x20a433780030482 0x3940b680068017 0x2e0e7800a800f) (w 0xbe409a80f30361 0x11ac2718517020e 0x249c20285070b42 0x303c32081130166)) (q (w 0x3940b68041005a 0x4612383eb0c32 0x22b434480690d65 0xa7c15080110f9e) (w 0xfc4b18a5f16e6 0x1f643e9879d0fa2 0x46001822f0cde 0x194405d837f01e9))) (q (q (w 0xa844fa862f0c9e 0x258c52f8b73053e 0x16c41ca87d3051a 0x8bc3e887d90022) (w 0x19bc41480030016 0x3400981348017 0x2e005800d802e 0xb1c03e83a308b9)) (q (w 0x10bc275885d0596 0x4600282c100ba 0x19bc1f58619087a 0x2c009c00d048e) (w 0x232a005c8290006 0x16ac08680730486 0x7e41284017801a 0xde1a280ee8063)))) (q (q (q (w 0x8413b81e50061 0xdc0cd82b9057a 0x1fdc3d48177007e 0x2c1441881cf0006) (w 0x70c0a781c507d6 0x4a42d58619129a 0xc33788290016 0xfc01b4021801a)) (q (w 0x1f6452f819b0063 0x714010879d0fa6 0x20c4094894d0386 0x19bc30c800b0b56) (w 0x1b2005c00d0006 0x2114274820f02f2 0x19d40054021801a 0x10603082748017))) (q (q (w 0x312024c60b0435 0x6544a240098012 0x66c012405380ee 0x28a410180e30d16) (w 0x5042a580530a4a 0x2c3fb87a9042e 0x102012c3b90cde 0x14515800b0cde)) (q (w 0x2c012843d1062 0x1f4c00440258006 0x19bc01287d90016 0x9634989448013) (w 0x4c433787f70016 0x10441880128083 0x4e0e780090006 0x186421e88310021)))))) (q (q (q (q (q (w 0x46006824707d6 0x443ce87d30049 0x2c33780030012 0x2626186750026) (w 0x1c72005c5f50bcd 0x76a008c7a71286 0x5cc28340138b2e 0x8dc05c872a8083)) (q (w 0x17625d800e80a7 0x2c12030c4c102e1 0x234c00740698c36 0x1ce00681c280db) (w 0xb6a044c00d04b1 0x341654091801a 0x28600682b2813f 0xa4a051c00d06f5))) (q (q (w 0x340ef40af801a 0x36006802c8167 0xb60d28117009d 0x106274860b0081) (w 0x13e42b86351255 0x4d205cc1f50249 0x1d2a03fc08300fe 0x143f34083893a)) (q (w 0x1a62060c6710f56 0x12544e740c58f2a 0xfec3f740cf9286 0x15ec3c887fa81ab) (w 0xef406740f18afe 0x1fc400487c2819f 0x200c00487ca81e7 0x264a07bc67901eb)))) (q (q (q (w 0x6441fa816705f2 0xc24459813b0592 0x1dc2a586050b2e 0x15ec5ad87d2820f) (w 0x1d603a80ce8213 0x33e3df80090fb5 0x42e3e280090ff5 0x1b5a086cc290fb1)) (q (w 0x1c6c4dd8a650d96 0x45611b81f68227 0x1fa014c4910051 0x12cc217835307e6) (w 0x67430d844107a6 0x19bc3e6407f862a 0x2b742da80a8822f 0x4c608e87c48153))) (q (q (w 0x172099c2070f35 0x243d541378982 0xc3de41398f36 0x4fe23f828e827b) (w 0x1f320a0c2270145 0x53e01a814d8cea 0x13040a181750269 0x122c01482e70122)) (q (w 0xfac21e809d0826 0xc540a040918c0e 0x2744048409d92e6 0x1f9c3d887f08123) (w 0xa9c0b782248283 0x4be414812e82a3 0x90c0db8c0f00e6 0x186c274820f046e))))) (q (q (q (q (w 0x3e20aac8290492 0xdb40afc0f50fee 0x2dc402581ac82c7 0xbfc5f082a50da6) (w 0x12e07583c10a7e 0x55c01083ef0245 0x23c30b824902da 0x46a010c8291746)) (q (w 0x13ec04783a90a9a 0x57c20c804b01aa 0x143d481631006 0x48e01c87a8811f) (w 0x1fdc3e580f5006a 0x3520abc08f0fb2 0x5b43d481d70382 0x55c1538419000a))) (q (q (w 0x23c33a87d882bf 0x1a6a0afc15f1006 0x143d482650a9a 0x57c0ab808f0fb2) (w 0x2bcc01182bc811f 0x74a011c2a70226 0x3e409c41138816 0x143d1808f00ce)) (q (w 0x20a4089865c82af 0x17c42fc81a10227 0x165c130816d123a 0x57e414824901ca) (w 0x145c1da85a10025 0x188421c82f9066a 0x57c0a0841d00c2 0xbc408980890346)))) (q (q (q (w 0x17c42fc84e30592 0x55448e82610bd6 0x924276859702da 0x1400483eb01ca) (w 0x4e04781571052 0x4c1fb80050265 0x8c08b4113811e 0xc243df80d50a7e)) (q (w 0x4c09880e50cf2 0x20a4089808f00ce 0x4540ae83088027 0x8e41485970c36) (w 0x4d401484070285 0x35641480d701b2 0x1492089c7a50369 0x20a42a5894500d6))) (q (q (w 0x13b408987f102de 0x55c004808f020e 0xe43ed41078026 0x55c08380f10cf2) (w 0x4a083c08f0012 0xfdc0998131036a 0x45c0838005011e 0x4e0478067020e)) (q (w 0x41c00986790f7d 0x43a009c08f00ce 0x212047c829004e 0x184053800f0722) (w 0x234c578822d15de 0xed45d081fb01c2 0x150c25f82bd04ae 0x23c0b783eb0f52))))))) (q (q (q (q (q (q (w 0x43f7843f0c2a 0xa9c00987ff12da 0x4c3ff8b2f000a 0x10fc30a808e80c3) (w 0x19bc0af8800810b 0x3640244085810a 0x4c04280608093 0x8fc09d864a810b)) (q (w 0x2c06d40a79052 0x20a405380d50c96 0x165c12481830342 0x8c3f6866f1002) (w 0x4c00287a700c2 0x18433b8829010a 0x1f241b68bd88017 0x8e00987ff0016))) (q (q (w 0x8c030ca0f1001 0xdb459740138026 0x4c005871512da 0x2c33b80128017) (w 0x4e03e82de8017 0x8e414815b1281 0xadc0178a710399 0x1e8450282a7057a)) (q (w 0x1e8c3ce81550c62 0x2c002879b0272 0xd6c0638270805f 0x216401f8071017e) (w 0xbc3d2800b1376 0x2c3188a05010b 0x29c3e98038814f 0x293c042402f805e)))) (q (q (q (w 0x1f42042c00b0c62 0x216017808502aa 0x1efc3e184f10081 0x2c072802f010a) (w 0x73c005402f9052 0xbe01780cf0083 0x7e0758083003d 0x1540eb80ed0fa1)) (q (w 0x197c084801f02da 0x1f4200fc00b07ee 0x1e74010822f059e 0x7c02087db000a) (w 0xae200fc02f0832 0x1409c82a7134e 0x4d2017c00b0c92 0xa5c4e28127010e))) (q (q (w 0x10ec0f98721034e 0x53441483eb0012 0x7141378abf08da 0x20640cb8aec8083) (w 0x37c35886b70416 0x79c15382a10082 0x258c4f382b903f6 0xbc3248249051a)) (q (w 0xbe00f88290016 0x1a42020c8290091 0x34434586b304de 0x2be44ed826d017e) (w 0x1e8c024c0fb01fe 0x15600580eb000a 0x15ec10e83010351 0x2c644e182b704ae))))) (q (q (q (q (w 0x18c40eb82a70f22 0x14fc167408381d6 0x2ec4fe8566810b 0x9b401f801506d2) (w 0xa344b180bf01fe 0x132404280eb0a1a 0xbc00580550106 0x29bc0054015803e)) (q (w 0x40a00fc0150fae 0xa7c0cd81250396 0xa3424182b912c6 0x39c21c80ef00b2) (w 0x1e9c3f980e101c6 0x18640aa800507d6 0x3940b681ef05ba 0xbe414800b002a))) (q (q (w 0x1e4c0c081b9012d 0x344fb843900be 0x18640aa83eb0c92 0x3940b681ef05ba) (w 0x36414800b002a 0x18c60e819f000d 0xbc07f40559052 0x54002800d00aa)) (q (w 0x543eb801f1002 0x7e119800a801b 0x1f24006802f932a 0x15407f400d802a) (w 0xbfc07588bd02ce 0x106401087ed0f4e 0x34005894b1002 0x3600a87d7000a)))) (q (q (q (w 0x360068015005d 0x2ffc4528583185d 0x1e8c09c87a1143a 0xce431240159312) (w 0x93c07989a314e2 0x3fc035816f02d2 0x23a400a8077128a 0x5641489891452)) (q (w 0x2ffc452811f0e51 0xf410640218c62 0x59c12788450572 0x251407f80bd00d6) (w 0x8409c854b00ee 0x1400a850f11d2 0x20a400583f709da 0x235a00ac00d0306))) (q (q (w 0xf945c48b6f0326 0x8607586cf11c2 0x8435880050f45 0x2be451c88e900ee) (w 0x3ac07f826d13b6 0x5600680150016 0x5bc03b806b0201 0x1dc07f88290a86)) (q (w 0x5400287a709da 0x4c09a4021801a 0x27dc5828439013e 0x153402980230976) (w 0x20a430d84e907d6 0x543e480210fda 0x143d38077161a 0x1b2006c015001a)))))) (q (q (q (q (q (w 0xf40f7862115de 0xfac1fb85610ce2 0x3421f80410c2a 0x171c0164013803e) (w 0xbdc2f585070372 0x3940138165011e 0x400586490492 0x1f3200ac829001a)) (q (w 0x3400586710466 0x212c5af40138026 0x1f6c0dc802d033e 0x192427686710182) (w 0x111c10f80010016 0x9c0b280e5002a 0x9dc5798829001a 0x59400a80e5043e))) (q (q (w 0x2e414800d004e 0x7c00286710479 0x3400080130016 0x92459a808a800b) (w 0x24742f88a451052 0x2372006c5970017 0x6a009c01b0126 0x20a40094015851a)) (q (w 0xc0d087bc8027 0x3840ea8bd08037 0x133c24a80fb0716 0x8e432e80bd08da) (w 0x17c42fc85f70036 0x20bc48e82610bd6 0x1eb43de82330f76 0x14001824909da)))) (q (q (q (w 0x6e414816d01ca 0x1324153800d0cf9 0x6c0b680e50006 0xdba006c829000a) (w 0x6c006801f8ff6 0x1ef2006c0050006 0x6e4ad800306da 0xc3de87b501f1)) (q (w 0x293c5d94021800a 0x8c4134811102de 0x1e9444582b9135a 0x15c00f8705054e) (w 0xc0108a290db6 0x36002801b001a 0x9dc41488b90115 0x20a431880e51112))) (q (q (w 0x7e12d88de8037 0x86444828b008d 0x7e4148249003d 0x165c29485f703b1) (w 0x1ee4072801b0ffe 0x158c29087c9000a 0x1bc06240239052 0x2bcc13380ad020a)) (q (w 0xde442f878b159e 0x133c269849f0d5a 0xa9c57d886108fa 0x11f43f983290046) (w 0x1e9a011c0050f72 0x8e3f9802300e2 0x8c400892d141d 0x1ee406580050f72))))) (q (q (q (q (w 0x172006c00d000a 0xc1409a88430286 0x8e4148249016e 0x253a00fc875003d) (w 0x23dc469402d800a 0x29cc09a815b019a 0x20a401185f710ca 0xcc24a8902805f)) (q (w 0x1fbc0b782a7005e 0x110c33880271006 0x1c5430a8ab70cee 0x1584000802d12b6) (w 0x8fa017c00d1052 0x2464579827700f6 0x158412480e5004e 0x2202020c829000a))) (q (q (w 0xbc020802d16d6 0x14410402d801a 0x1a0423d801a805f 0x15840138671156e) (w 0x82020c829005e 0x2762010c47b09de 0x32c01180fb0bee 0x1f3424a84430066)) (q (w 0x1fec0dd88c910a6 0xbc02080210ac2 0xce016800d0ce2 0x6e23d801b0f55) (w 0x40200fc631003d 0x2bb4390819f0056 0x19c400d801f0196 0x11ec2b080e5004e)))) (q (q (q (w 0x288200dc829005e 0x2dac017801b0042 0xcc016802f0036 0x256c38a400d801a) (w 0x7e414822a8037 0x35a010c8290471 0x20a406c402b9052 0xbe414807c805b)) (q (w 0x91a019c8290489 0x20a412440419052 0x14e414824a808f 0x22202ac8290499) (w 0x20a426840579052 0x176414829680b3 0x25fa02fc8290581 0x20a40f8406d9052))) (q (q (w 0x1c6414809680df 0x8a203dc829041d 0x20a4028407d9052 0x9e414802680a3) (w 0x97a041c82901c9 0x20a40b540879052 0x1ae414806a8113 0x8a003c829000d)) (q (w 0x8e22085f9005e 0xadc2ed821d01a5 0xa9c44680810b06 0x1504318816f143a) (w 0x199402b899a8103 0x21c0a585a10b5e 0x21e00280470b2e 0x22e09781e300e5)))))))) (q (q (q (q (q (q (w 0x1ec03785af00e5 0x22c42b408f800a 0x12dc396800f090a 0x16242cc83a111ba) (w 0x168403782b70e52 0x1402382a71346 0x8dc318807b09d2 0x5b4005406f8c36)) (q (w 0xa9c2cb87af0106 0x2e00280030fb6 0x22e1b08a8f07f9 0x95c1ce85db00d6) (w 0x150450e888d17ba 0x13b4153800b02de 0x1ebc00187db0fa6 0x1b82005c005001a))) (q (q (w 0xe84009848508ea 0x1ca43c8808302da 0x1ebc3e984ed0102 0x106400587d90c62) (w 0x3400280030fb6 0x1400687af08e6 0x19741c4800e8017 0x23c029863f025e)) (q (w 0x165c11b861b1166 0x11c4ad87d90f7e 0x13a4002800d0f5e 0x1ebc3e9806e8027) (w 0x1f6c00587d10026 0x11cc00680050006 0x2e00680050f5e 0x19dc3ec80050a3d)))) (q (q (q (w 0x2cb4006800b0fae 0x2e006800b0fae 0x4e00286790f75 0x28432380b90301) (w 0x84218897d000e 0x9dc070806303f6 0xae407d8101057a 0x11c2598b0f0196)) (q (w 0x20c01184410a1e 0x1e153801302da 0x4e01c86790f51 0x106407a87f7000e) (w 0x2c33d86790ffe 0x16640978a00800f 0x186c121866700e6 0x1fbc274807b046e))) (q (q (w 0x19e40418047000e 0x8611980078016 0x1409e84870029 0x844ca816d0106) (w 0x1e003800b0cf6 0x176c04580390f31 0x110412b888d00d6 0x168c5ee8495016a)) (q (w 0x13b409585410af6 0xa9c20c800d000a 0x19e43ff400d82de 0x1fba006c67b001a) (w 0x1e8200ac1990cf2 0x21c09140218072 0x5415387a50042 0x3dc030400d801a))))) (q (q (q (q (w 0x3633d8419001a 0x5600580070466 0x4f2010cad10f71 0x1c006800501ba) (w 0x544ca80150016 0xbea003c00b0cf6 0xc1ef86790466 0x36003800b000a)) (q (w 0x56002867905f5 0x5433d80050041 0x160058007001a 0x34002867b1329) (w 0x25b43ff40058016 0x2e09e87b8800f 0x4d2006c0cf0fad 0x4dc02f843d1086))) (q (q (w 0x5604889d10056 0x1e5435b851107e1 0x10c358868901ce 0x230c3d281c904f6) (w 0x86153888b0572 0x1e72011c00500b2 0x1f4c3ec80150072 0xa9c15c828d0f5e)) (q (w 0x4d2011c0230f7e 0x188a015c02b005a 0x1a2c1ac402d88f2 0x26e401086db1452) (w 0x8e01187a5054e 0x51201cc00500b1 0x1f2021c2d9117e 0x110c04440478a76)))) (q (q (q (w 0x28440a440538c2a 0x8243624063815e 0x1be1b6802280d7 0x279202ac05502c1) (w 0xa6c3f2407b8bf6 0x1f5a03ec0050fc6 0x1f64011810d0cee 0x1f1c090408180de)) (q (w 0x3ac15387351386 0x14011806f0f9e 0x19e43f240238102 0x1be11980050046) (w 0x272040c6790045 0x11043f784b30aae 0x8422081510cf2 0x4c01140838046))) (q (q (w 0x8cc32f80f10106 0x4c04087ca8027 0x122447740138466 0x28c18d802b00ba) (w 0xfac02084b300d2 0x1a02ec0050876 0x4c003c4c90cf2 0x1c01140138046)) (q (w 0x4e1198012800f 0x1a0a003c233000d 0x189437f858f028e 0x176410e81590b4e) (w 0x95c1ce804d03da 0x1cd45a38b1917ea 0x1e415389b917c2 0x4c037854701d6)))))) (q (q (q (q (w 0x7a003c0070042 0x322009c00500aa 0x19d43e7401f85a2 0x1c00287e7039e) (w 0x1f8c3f3800900fa 0xae2010c007000a 0xdc60382bf01fa 0x14e42728969008a)) (q (w 0x1c00a81390216 0x1c07a8007022e 0x144405880648047 0x2be407d8329017e) (w 0xec07f82a101d6 0x14e458a811d12d2 0x12c042403781d6 0x8c03380370f52))) (q (q (w 0x292011c0070042 0x30c3414037800e 0x1abc237838f1522 0x25a40228977006e) (w 0x14e4272800d005a 0x1c19487fb0042 0x200c005895b0cf2 0xe00380230006)) (q (w 0x256c001801f0271 0x8429c80230016 0xe0038061000e 0x1c0a74023839e) (w 0xb406e800a805b 0x1c01180cf0006 0xc407e8a5e8047 0x42c011813912c6)))) (q (q (q (w 0xc01084e50a72 0xbc1d14023800e 0xac09a841108ba 0x17c1f5899d0082) (w 0x18643248035087a 0xb600388010f92 0x2a017c2a51815 0x3201bc007012a)) (q (w 0xb401b803b8cea 0x2004001850f09d6 0xb600280070046 0x1fcc09f89170021) (w 0xbc35a89130f4e 0x1e9c3f9809904de 0x23432c401193b6 0x258c4ed8011054a))) (q (q (w 0x14ec3f984e50572 0x84146802d0f4e 0x200401d80030046 0x1e12008c0070046) (w 0x279c10289db011a 0x1394146896301f6 0x3ac58a85390c92 0x8e00880210006)) (w 0x16c49b13d1 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,136347764187176),(2,229),(3,127),(4,17114521721),(5,136353669955668),(6,1117015861346697302),(7,14631420108),(8,136346354761768),(9,9002839868168165425193),(10,139102651064521),(11,77078097838970447452274728),(12,1040449721154461736),(13,136903559970901),(15,468429892288585768),(16,2031716),(17,136347562860584),(18,7114137641),(19,16711622696),(20,139103053717710),(21,14295408774),(22,68725987008591),(24,3317833),(25,2072821),(26,123709488275657),(27,136353669947489),(28,6510264361),(30,139649050722388),(31,598023),(32,2007253),(33,3837377677625946963973),(35,455599717189367094403138134084),(36,4612163447821477150742),(39,309517049934638573550081261612),(40,990910679573004421),(41,136903627710504),(43,16980091054),(44,125350835830825),(45,1148545463831027751),(46,1040455223410860232),(47,118211795820677),(49,76171514123198722115018952),(51,139102516093015),(53,57177356419089),(54,88255422209552704338198532),(56,117110606168211),(57,12483674284),(58,74356870952064492214231057),(61,604183655912936424540063563908),(63,1040455223410761768),(77,468427692728459272),(84,9408884439712907468990),(89,12483698728),(103,1008875593884500054),(104,5838544903),(116,170158797841034070831063097208225380057092),(122,1134976383652405334),(140,16712015912),(141,1148545463832264791),(148,1148544913472086056),(150,30829305680793252013326340),(154,9798992004),(156,900789202827526216),(158,116556689252436),(169,139646432780310),(191,563005484933161020),(193,16644513833),(197,15638257704),(201,47834259382294),(207,11879456808),(231,1024097),(286,9371981927318366642217),(302,3911115110478942232580),(310,385046),(416,116556286443604),(419,2751627271),(428,27112849449),(435,222652648177668),(439,7114334293),(480,436896997912944662),(558,623995532539951399431013286036),(561,1121520016635707478),(569,123159664394325),(602,262472608174219037550433157124),(646,712724),(653,563007134804615245),(659,218258896920594),(691,10847144909993683369990),(718,8781695128562264572077),(784,1144032512986611838),(796,127008023109777),(812,32038674262801896899411984),(832,139652339056725),(833,216055242866692),(886,7114252329),(889,468427692862677060),(903,1026930674324283433),(909,6510190665),(925,5839069225),(927,9371972920119111884869),(930,9371972920119112179817),(1067,32039854985043497118449708),(1068,68725986926665),(1081,1121523864994226360),(1151,5839142982),(1155,139654687867004),(1156,16912310364),(1161,53332488560657),(1171,1148553160883396798),(1178,1122326),(1190,1148553160883421371),(1197,712789),(1198,139654687866976),(1201,1024048),(1226,136354542370936),(1230,77078171553884201188122744),(1237,1040449725718405270),(1259,27179261958),(1261,1024059),(1265,1117012568382709880),(1268,8389402718),(1308,5838807047),(1312,563005484933021741),(1318,9003002018100078477460),(1327,1024062),(1334,136903425769556),(1340,1067478469435760772),(1350,1148538315999994054),(1374,68725987041367),(1404,180229),(1455,8389402704),(1478,6308945958),(1496,14610298741271156154444),(1540,1026935627428962436),(1551,56630687875113),(1552,56630687899689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752635 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x120c1468a41009d 0xa94241828d02fe 0xb60168abd14be 0x8401686750fad) (w 0x8c40087f30006 0x15a001c0070022 0x29e403885cf0b5e 0x4600281351812)) (q (w 0x1764227825d0acd 0x74176806d001e 0x293416486f30022 0x62c31c819f0052) (w 0x1c6c01886a30d56 0xfc39080190056 0x1d1402e800d00ea 0xf400a83eb0272))) (q (q (w 0x1fc43e6861b0016 0xcc3f387fb0006 0x32008c005000e 0x1f343fd807f06de) (w 0x1d1400f4015800e 0xc3f880150272 0x1400380158fce 0x73c00640118022)) (q (w 0x1f3400187f100ba 0x18844d54019800e 0xc3f8801900be 0x2a00cc0070f9a) (w 0x140038019002a 0x4600380111006 0x3ac3fd83290091 0x5600380671006)))) (q (q (q (w 0x276c57c80bf01d1 0x3ac146850d12c6 0x19c40180150e8a 0x1f9c008895b0016) (w 0x4600280070ff6 0x1c0e7866f01e9 0x5433a80ce802b 0x109200ac0070022)) (q (w 0x46c24a8b8d00b6 0x1b43ee80eb0316 0x64c185832f0656 0x9542ec85db11fe) (w 0x1a0c09686a30d9a 0x2be405f80d113ae 0x3ac07d80ff04da 0x1400880150006))) (q (q (w 0x2a34015845c8023 0x19bc21e8315133a 0x1c1f580411002 0x662418912802b) (w 0x276c15f82a50cb1 0x71400c828d0572 0x130c094894d00e6 0x1ffc3f980150f4e)) (q (w 0x3430b85ab0cde 0x1fb440087c90cea 0xdc00380030022 0x19d4006866f0ffe) (w 0x5600380111002 0x278c00780b30b39 0x249c054894d002e 0x297c267829f092a))))) (q (q (q (q (w 0x19bc3ff86170906 0xc3f6818b0b56 0x3e00380111002 0x5c0e2885910ad) (w 0x133c14f82a5092a 0x1e9c1e0848314be 0x1ffc4ed8abd001e 0x1fb430b87f30cde)) (q (w 0x4407588010006 0x1f5a001c007002a 0x1c0088003132a 0x3e00389070007) (w 0x1fec33d802d0fb5 0x21cc3e687e7001e 0xc01387bd0232 0xc3388005000e))) (q (q (w 0xc338800e8023 0x440298680801f 0x1eaa00ac0070006 0x1f9c00a873f008e) (w 0xc01380010fe2 0x14003800f0022 0x2572007c0030ce2 0xc0078671000e)) (q (w 0x2d7c28d8bb08007 0x200c05f852713d2 0x1fec2a3806701f6 0xc02c80eb0fce) (w 0xa007c005000e 0x24d41a9401180d6 0xbe4008872107aa 0x1fc429e816f183e)))) (q (q (q (w 0x200400084490ada 0x1f9c02c80eb001e 0x1400180070f56 0x1c0a980028023) (w 0x1eac01a87cd01d6 0x1c00887db000e 0x73c3fb83588023 0x3ac07d8a3913ae)) (q (w 0x19c002800300b2 0x56002800300b2 0x1f4c3df86ed0005 0x560088009002a) (w 0x1ffa00bc0390005 0x1f8c3f9866f005a 0x1400880170ce2 0x19c43eb4017802a))) (q (q (w 0x560088015002e 0x4600a86750021 0x1c0088a6d0015 0x400788008017) (w 0x1f6c1948059047a 0x2c0018007000a 0x462618062801f 0x14020807b0025)) (q (w 0x242425a40138006 0x40405580590136 0x1dc07f83290e1e 0x33a00ac0050006) (w 0x144236801501d6 0x3fc05e8013003a 0x112c0c1866f0202 0x1dc194861d0012)))))) (q (q (q (w 0x162004c003000e 0x4e00280030e76 0x443e88c210f7d 0x19bc00987d70002) (w 0x3c00583290012 0x308402c40018006 0x4f41a080050006 0x106402c4009800e)) (q (w 0x400487ae801f 0x1fec01240018016 0x19d400580070006 0x16400640018002) (w 0x260018005000e 0x3ec1a3836706b1 0x151c3fd80cb0086 0x1c00080030fce))) (q (q (w 0x2e0038801000a 0x19d4000895b0011 0x3c00140098016 0x24003895d000a) (w 0xc33880088007 0x73c00084730007 0x400480030036 0x240018462800b)) (w 0x44ad8007000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h32 h33 h44 h58 h59 h64 h76 h78 h79 h91 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u32 (R u14 (R u12 Z789 12) 14) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752635 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4166,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u32 Z1190 32),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2975 121)⟩,⟨Z180,(R u14 Z1510 14),(R u14 Z2344 14),Z3318⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1774,Z2583,Z3821⟩,⟨(R Z988 u91 91),(R u37 Z1914 37),(R u101 (R u85 Z2736 85) 101),Z4048⟩⟩,⟨⟨(R u1 Z37 1),(R u121 Z1268 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3085 128)⟩,⟨Z401,(R u32 (R u27 Z1554 27) 32),Z2394,Z3491⟩,⟨(R u79 Z774 79),Z1811,Z2630,Z3917⟩,⟨Z1026,(R u37 Z1972 37),Z2806,Z4107⟩⟩,⟨⟨(R u1 Z90 1),Z1331,Z2254,(R u121 Z3143 121)⟩,⟨(R u12 Z462 12),(R u101 (R u65 Z1692 65) 101),(R u79 Z2426 79),Z3632⟩,⟨Z897,Z1848,Z2656,Z4006⟩,⟨(R u85 Z1073 85),(R Z2035 u56 56),(R u128 (R u120 Z2894 120) 128),Z4125⟩⟩,⟨⟨Z139,Z1447,(R u101 Z2307 101),Z3231⟩,⟨Z512,Z1749,Z2483,Z3689⟩,⟨Z932,(R u101 Z1891 101),(R u120 Z2684 120),Z4027⟩,⟨(R u85 Z1112 85),(R u57 Z2074 57),(R u121 Z2931 121),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1199 32),Z2158,(R u121 Z2979 121)⟩,⟨(R u14 Z267 14),(R u32 (R u14 Z1514 14) 32),Z2356,Z3323⟩,⟨(R u79 Z660 79),(R Z1787 u33 33),Z2590,Z3854⟩,⟨Z1001,(R u101 Z1936 101),Z2753,Z4086⟩⟩,⟨⟨(R u1 Z43 1),Z1288,Z2205,(R u128 Z3096 128)⟩,⟨Z406,(R u32 Z1562 32),(R Z2408 u15 15),Z3501⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),Z1818,Z2640,Z3993⟩,⟨Z1032,(R u101 Z1995 101),(R Z2830 u56 56),Z4112⟩⟩,⟨⟨(R u1 Z102 1),Z1338,Z2263,Z3158⟩,⟨(R u14 (R u12 Z471 12) 14),Z1712,Z2435,Z3641⟩,⟨Z904,Z1862,Z2663,Z4012⟩,⟨(R u21 Z1078 21),Z2046,(R u120 Z2901 120),Z4130⟩⟩,⟨⟨(R u12 Z150 12),(R u21 Z1456 21),(R u101 Z2317 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z521 12),Z1754,(R u121 Z2516 121),Z3696⟩,⟨(R u27 Z941 27),(R u101 Z1896 101),Z2688,Z4032⟩,⟨(R u21 Z1133 21),(R Z2086 u33 33),(R u121 Z2935 121),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1221 120),Z2166,(R u121 Z3026 121)⟩,⟨(R u79 Z335 79),(R u14 Z1519 14),Z2372,Z3351⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),Z1797,Z2604,Z3900⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1940 101),(R Z2776 u56 56),Z4094⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2218,(R u57 Z3106 57)⟩,⟨(R u65 Z434 65),(R u79 Z1599 79),Z2414,Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),Z1830,Z2644,Z3997⟩,⟨Z1040,(R u101 Z2000 101),(R u120 Z2840 120),Z4116⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u37 Z2278 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z475 12),Z1726,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3649⟩,⟨Z922,Z1868,Z2676,Z4016⟩,⟨(R u21 Z1083 21),Z2050,(R u57 Z2923 57),Z4134⟩⟩,⟨⟨(R u12 Z156 12),(R u85 Z1487 85),Z2332,(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u79 Z551 79),Z1758,Z2553,Z3757⟩,⟨Z946,Z1905,(R u120 Z2692 120),Z4039⟩,⟨(R u85 Z1156 85),(R u121 Z2102 121),(R u121 Z2939 121),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1242 57),Z2170,(R u121 Z3037 121)⟩,⟨Z353,(R (R Z1549 u78 78) u96 96),Z2385,Z3445⟩,⟨(R u79 Z755 79),Z1801,(R (R Z2616 u59 59) u179 179),Z3909⟩,⟨Z1018,(R u37 Z1960 37),(R u120 Z2791 120),Z4103⟩⟩,⟨⟨(R u65 Z69 65),Z1319,Z2222,(R u57 Z3118 57)⟩,⟨(R u65 Z446 65),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2420,Z3546⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1843 u44 44) u164 164),Z2649,Z4001⟩,⟨(R u85 Z1060 85),Z2022,Z2858,Z4121⟩⟩,⟨⟨(R u65 Z127 65),Z1435,(R u37 Z2287 37),(R u128 Z3199 128)⟩,⟨Z505,Z1732,(R u128 Z2475 128),Z3665⟩,⟨Z927,(R u37 Z1885 37),(R u120 Z2680 120),Z4023⟩,⟨(R u85 Z1105 85),Z2059,(R u57 Z2927 57),Z4139⟩⟩,⟨⟨Z164,(R u32 Z1501 32),Z2340,(R u128 (R u120 Z3304 120) 128)⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z1765,(R (R Z2565 u58 58) u178 178),Z3816⟩,⟨Z969,(R u37 Z1909 37),(R u37 (R u21 Z2710 21) 37),Z4043⟩,⟨(R u85 Z1171 85),Z2135,(R u121 Z2943 121),Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4167,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1193 32),Z2148,(R u121 Z2976 121)⟩,⟨Z183,(R u32 Z1511 32),(R u14 Z2345 14),Z3319⟩,⟨Z618,Z1775,Z2586,Z3823⟩,⟨Z989,(R u101 Z1932 101),(R u101 (R u85 Z2742 85) 101),Z4049⟩⟩,⟨⟨(R u1 Z38 1),(R u121 Z1271 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 Z3089 128)⟩,⟨Z402,(R u32 Z1557 32),Z2399,Z3495⟩,⟨(R u79 Z775 79),Z1813,Z2632,Z3982⟩,⟨Z1027,(R u101 Z1985 101),Z2823,Z4108⟩⟩,⟨⟨(R u1 Z91 1),Z1335,Z2257,(R u121 Z3144 121)⟩,⟨(R u12 Z463 12),(R u101 (R u65 Z1698 65) 101),(R u79 Z2427 79),Z3633⟩,⟨Z898,Z1851,Z2657,Z4007⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2042,(R u128 (R u120 Z2896 120) 128),Z4126⟩⟩,⟨⟨Z141,(R u21 Z1449 21),(R u101 Z2310 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u27 (R u12 Z515 12) 27),Z1750,Z2488,Z3690⟩,⟨Z933,(R u101 Z1892 101),(R u120 Z2685 120),Z4028⟩,⟨Z1129,(R u57 Z2076 57),(R u121 Z2932 121),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1205 u56 56),Z2161,(R u121 Z2980 121)⟩,⟨(R Z270 u5 5),(R u32 Z1515 32),Z2361,Z3325⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1788 u33 33),Z2591,Z3866⟩,⟨Z1008,(R u101 Z1937 101),Z2770,Z4088⟩⟩,⟨⟨(R u1 Z44 1),Z1305,Z2206,(R u128 Z3097 128)⟩,⟨(R u1 Z408 1),(R u27 Z1566 27),Z2409,Z3505⟩,⟨(R u21 (R u1 Z836 1) 21),Z1822,Z2641,Z3994⟩,⟨Z1037,(R u101 Z1996 101),(R u120 Z2837 120),Z4113⟩⟩,⟨⟨(R u1 Z103 1),Z1339,(R Z2274 u76 76),Z3178⟩,⟨(R u14 (R u12 Z472 12) 14),Z1723,Z2437,Z3642⟩,⟨Z906,Z1865,Z2667,Z4013⟩,⟨(R u21 Z1079 21),(R u120 Z2047 120),(R u128 (R u120 Z2903 120) 128),Z4131⟩⟩,⟨⟨Z151,(R u21 Z1462 21),Z2325,Z3263⟩,⟨(R u27 (R u12 Z522 12) 27),Z1755,Z2537,Z3703⟩,⟨Z943,(R u101 Z1898 101),Z2689,Z4033⟩,⟨(R u21 Z1140 21),(R u121 Z2093 121),(R u121 Z2936 121),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z1227 120),Z2167,(R u121 Z3027 121)⟩,⟨(R u79 Z344 79),(R u14 Z1520 14),(R Z2379 u78 78),Z3352⟩,⟨(R (R (R u14 Z695 14) u16 16) u142 142),Z1798,Z2610,Z3901⟩,⟨(R (R Z1014 u28 28) u148 148),Z1957,(R Z2777 u56 56),Z4098⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2219,(R u57 Z3111 57)⟩,⟨(R u65 Z437 65),(R (R Z1601 u91 91) u96 96),(R u79 Z2415 79),Z3524⟩,⟨(R u85 (R u65 Z862 65) 85),Z1831,Z2645,Z3998⟩,⟨Z1041,Z2009,(R u120 Z2841 120),Z4117⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u37 Z2281 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z478 14),Z1727,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3651⟩,⟨Z923,Z1869,Z2677,Z4017⟩,⟨(R u21 Z1085 21),(R u120 Z2054 120),(R u57 Z2924 57),Z4135⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1490 85),(R u14 Z2333 14),(R u128 Z3296 128)⟩,⟨(R u79 Z556 79),Z1760,Z2560,Z3774⟩,⟨(R u27 Z954 27),(R u37 Z1906 37),Z2693,Z4040⟩,⟨(R u85 Z1166 85),(R u121 Z2106 121),(R u121 Z2940 121),Z4156⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1245 57),Z2181,(R u121 Z3039 121)⟩,⟨(R (R Z378 u16 16) u136 136),(R (R Z1550 u78 78) u96 96),Z2387,Z3446⟩,⟨(R u79 Z759 79),Z1808,(R Z2617 u179 179),Z3913⟩,⟨Z1022,(R u37 Z1961 37),(R u120 Z2792 120),Z4104⟩⟩,⟨⟨(R u65 Z70 65),Z1322,Z2250,Z3129⟩,⟨Z455,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u79 Z2421 79),Z3547⟩,⟨Z883,(R (R Z1844 u44 44) u164 164),Z2650,Z4002⟩,⟨(R u85 Z1062 85),Z2026,(R u128 (R u120 Z2887 120) 128),Z4122⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1441 u76 76) u91 91) u96 96),(R u37 Z2290 37),(R u128 Z3200 128)⟩,⟨(R (R Z506 u76 76) u78 78),(R Z1734 u33 33),(R u128 Z2477 128),Z3666⟩,⟨Z929,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2681,Z4024⟩,⟨(R u85 Z1107 85),Z2064,(R u57 Z2928 57),Z4140⟩⟩,⟨⟨Z173,(R u32 (R u14 Z1503 14) 32),Z2341,(R u128 (R u120 Z3307 120) 128)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1770,(R (R Z2566 u58 58) u178 178),Z3817⟩,⟨Z972,(R u37 Z1910 37),(R u37 (R u21 Z2716 21) 37),Z4044⟩,⟨Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1194,Z2154,(R u121 Z2977 121)⟩,⟨Z186,(R u32 (R u14 Z1512 14) 32),Z2346,Z3321⟩,⟨(R (R Z644 u5 5) u15 15),Z1782,Z2588,Z3824⟩,⟨Z990,(R u101 Z1933 101),(R u101 (R u85 Z2745 85) 101),Z4080⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1280 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3091 128)⟩,⟨Z404,(R u32 (R u27 Z1558 27) 32),(R Z2404 u15 15),Z3496⟩,⟨(R u79 Z776 79),Z1814,Z2636,Z3984⟩,⟨Z1029,(R u101 Z1986 101),Z2824,Z4109⟩⟩,⟨⟨(R u1 Z92 1),Z1336,Z2260,(R u121 Z3150 121)⟩,⟨Z469,(R u101 (R u65 Z1703 65) 101),(R u79 Z2428 79),Z3635⟩,⟨Z899,Z1853,Z2661,Z4008⟩,⟨Z1076,(R u120 Z2043 120),(R u128 (R u120 Z2899 120) 128),Z4127⟩⟩,⟨⟨(R u12 Z146 12),(R u21 Z1452 21),(R u101 Z2311 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z516 12),Z1752,(R u57 Z2490 57),Z3691⟩,⟨Z934,(R u101 Z1894 101),(R u120 Z2686 120),Z4029⟩,⟨(R u21 Z1130 21),(R u57 Z2080 57),(R u121 Z2933 121),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u120 Z1215 120),Z2164,(R u121 Z2981 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R u32 (R u14 Z1516 14) 32),Z2366,Z3327⟩,⟨(R u14 Z690 14),(R Z1791 u33 33),Z2593,Z3868⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1938 101),Z2771,Z4090⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2213,Z3102⟩,⟨(R u1 Z417 1),(R u27 Z1571 27),(R u79 Z2412 79),Z3517⟩,⟨(R u21 (R u1 Z842 1) 21),Z1825,Z2642,Z3995⟩,⟨Z1038,(R u101 Z1997 101),(R u120 Z2838 120),Z4114⟩⟩,⟨⟨(R u1 Z104 1),Z1340,(R Z2275 u76 76),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z473 12),Z1724,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨Z908,Z1866,(R u120 Z2674 120),Z4014⟩,⟨(R u21 Z1080 21),Z2048,(R u128 (R u120 Z2905 120) 128),Z4132⟩⟩,⟨⟨(R u12 Z152 12),(R Z1470 u157 157),Z2329,(R u128 Z3291 128)⟩,⟨(R u27 Z528 27),Z1756,Z2541,Z3752⟩,⟨(R u27 Z944 27),(R u101 Z1901 101),(R u120 Z2690 120),Z4037⟩,⟨(R u21 Z1142 21),(R u121 Z2096 121),(R u121 Z2937 121),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,Z2168,(R u121 Z3028 121)⟩,⟨(R u79 Z346 79),Z1533,Z2382,Z3359⟩,⟨(R u79 Z751 79),Z1799,Z2613,Z3907⟩,⟨(R (R Z1015 u28 28) u148 148),Z1958,Z2778,Z4100⟩⟩,⟨⟨(R u65 Z66 65),Z1316,Z2220,(R u57 Z3112 57)⟩,⟨(R u65 Z440 65),(R u32 Z1608 32),(R u79 Z2417 79),Z3525⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1839 u44 44) u164 164),Z2646,Z3999⟩,⟨(R u21 Z1050 21),Z2011,Z2849,Z4118⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 Z2284 37),(R u128 Z3187 128)⟩,⟨Z479,Z1728,(R u128 Z2464 128),Z3661⟩,⟨Z924,Z1870,(R u120 Z2678 120),Z4021⟩,⟨(R u85 Z1103 85),(R u120 Z2056 120),(R u57 Z2925 57),Z4136⟩⟩,⟨⟨(R u12 Z159 12),(R u85 Z1493 85),Z2335,(R u128 (R u120 Z3298 120) 128)⟩,⟨(R (R Z562 u76 76) u91 91),Z1761,(R (R Z2562 u58 58) u178 178),Z3810⟩,⟨(R u27 Z956 27),(R u37 Z1907 37),Z2697,Z4041⟩,⟨(R u85 Z1167 85),(R u121 Z2109 121),(R u121 Z2941 121),Z4157⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u27 Z1248 27) 57),Z2188,Z3052⟩,⟨(R (R Z379 u16 16) u136 136),(R (R Z1552 u78 78) u96 96),Z2388,Z3447⟩,⟨(R u79 Z771 79),Z1809,(R (R Z2618 u59 59) u179 179),Z3915⟩,⟨Z1023,(R u37 Z1969 37),(R u120 Z2795 120),Z4105⟩⟩,⟨⟨(R u65 Z71 65),Z1325,Z2251,(R u121 Z3137 121)⟩,⟨Z459,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u79 Z2424 79),Z3551⟩,⟨Z894,Z1845,Z2651,Z4003⟩,⟨(R u85 Z1066 85),Z2029,(R u128 (R u120 Z2890 120) 128),Z4123⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1443 u76 76) u91 91) u96 96),(R u37 Z2291 37),Z3209⟩,⟨(R (R Z508 u76 76) u78 78),(R Z1735 u33 33),(R u128 Z2478 128),Z3668⟩,⟨Z930,(R u101 Z1889 101),Z2682,Z4025⟩,⟨(R u85 Z1109 85),(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4141⟩⟩,⟨⟨Z174,(R u32 Z1504 32),(R u14 Z2342 14),(R u128 (R Z3313 u96 96) 128)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1771,(R (R Z2567 u58 58) u178 178),Z3818⟩,⟨Z981,(R u37 Z1911 37),(R u37 (R u21 Z2719 21) 37),Z4045⟩,⟨(R u32 Z1187 32),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2945 121),Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u32 Z1196 32),Z2156,(R u121 Z2978 121)⟩,⟨(R Z188 u76 76),(R u32 Z1513 32),(R u14 Z2348 14),Z3322⟩,⟨(R u79 Z657 79),Z1785,Z2589,Z3825⟩,⟨Z995,(R u101 Z1934 101),(R u101 (R u85 Z2746 85) 101),Z4084⟩⟩,⟨⟨(R u1 Z40 1),(R Z1282 u91 91),Z2202,(R u128 Z3095 128)⟩,⟨Z405,(R u32 (R u27 Z1560 27) 32),(R Z2406 u15 15),Z3500⟩,⟨(R u79 Z812 79),Z1817,Z2639,Z3992⟩,⟨Z1031,(R u101 Z1987 101),(R Z2829 u56 56),Z4111⟩⟩,⟨⟨(R u1 Z100 1),Z1337,Z2261,Z3155⟩,⟨(R u14 (R u12 Z470 12) 14),(R u101 (R u65 Z1704 65) 101),Z2429,Z3639⟩,⟨Z902,Z1857,Z2662,Z4011⟩,⟨(R u21 Z1077 21),(R u120 Z2045 120),(R u128 (R u120 Z2900 120) 128),Z4128⟩⟩,⟨⟨(R u12 Z149 12),(R u21 Z1455 21),(R u101 Z2316 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u27 (R u12 Z520 12) 27),Z1753,(R Z2511 u33 33),Z3694⟩,⟨Z936,(R u101 Z1895 101),Z2687,Z4031⟩,⟨(R u21 Z1131 21),(R u57 Z2083 57),(R u121 Z2934 121),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1218 120),Z2165,(R u121 Z2982 121)⟩,⟨(R u79 Z331 79),Z1518,Z2367,Z3328⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),Z1796,Z2594,Z3872⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1939 101),Z2772,Z4093⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2217,Z3105⟩,⟨(R u1 Z421 1),(R u79 Z1595 79),Z2413,Z3519⟩,⟨(R u21 (R u1 Z847 1) 21),Z1828,Z2643,Z3996⟩,⟨Z1039,(R u101 Z1998 101),(R u120 Z2839 120),Z4115⟩⟩,⟨⟨(R u65 Z116 65),(R u27 Z1358 27),Z2276,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z474 12),Z1725,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3645⟩,⟨Z920,Z1867,Z2675,Z4015⟩,⟨(R u21 Z1081 21),(R u120 Z2049 120),(R u120 Z2908 120),Z4133⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1482 85),Z2330,(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u27 Z532 27),Z1757,Z2547,Z3756⟩,⟨(R u27 Z945 27),(R u101 (R Z1904 u69 69) 101),(R u120 Z2691 120),Z4038⟩,⟨(R u21 Z1144 21),(R u121 Z2100 121),(R u121 Z2938 121),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 (R u27 Z1239 27) 57),Z2169,(R u121 Z3036 121)⟩,⟨(R Z349 u69 69),Z1544,Z2383,Z3380⟩,⟨(R u79 Z752 79),Z1800,(R (R Z2615 u59 59) u179 179),Z3908⟩,⟨Z1016,(R u37 Z1959 37),(R u120 Z2790 120),Z4102⟩⟩,⟨⟨(R u65 Z68 65),Z1317,Z2221,(R u57 Z3117 57)⟩,⟨(R u65 Z443 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u79 Z2418 79),Z3545⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1842 u44 44) u164 164),Z2647,Z4000⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2016,Z2850,Z4119⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u37 Z2285 37),(R u128 Z3188 128)⟩,⟨Z495,Z1729,(R u128 Z2469 128),Z3663⟩,⟨Z925,(R u37 Z1875 37),(R u120 Z2679 120),Z4022⟩,⟨(R u85 Z1104 85),(R u120 Z2057 120),(R u57 Z2926 57),Z4138⟩⟩,⟨⟨(R u12 Z161 12),Z1500,(R u14 Z2339 14),(R u128 (R u120 Z3301 120) 128)⟩,⟨(R u12 Z567 12),Z1763,(R (R Z2563 u58 58) u178 178),Z3811⟩,⟨Z959,(R u37 Z1908 37),Z2700,Z4042⟩,⟨(R u85 Z1168 85),Z2117,(R u121 Z2942 121),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 (R u27 Z1251 27) 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3083 128)⟩,⟨Z400,Z1553,Z2390,Z3488⟩,⟨(R u79 Z772 79),Z1810,(R (R Z2619 u59 59) u179 179),Z3916⟩,⟨Z1024,(R u37 Z1970 37),Z2804,Z4106⟩⟩,⟨⟨Z88,Z1328,Z2252,(R u121 Z3138 121)⟩,⟨(R u14 (R u12 Z460 12) 14),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2425,Z3613⟩,⟨Z896,Z1846,Z2655,Z4004⟩,⟨(R u85 Z1068 85),(R Z2034 u56 56),(R u128 (R u120 Z2893 120) 128),Z4124⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1445 u76 76) u91 91) u96 96),(R u101 Z2304 101),Z3211⟩,⟨(R (R Z511 u76 76) u78 78),(R Z1737 u33 33),(R u128 Z2481 128),Z3670⟩,⟨Z931,(R u101 Z1890 101),Z2683,Z4026⟩,⟨(R u85 Z1111 85),(R u57 Z2070 57),(R u121 Z2930 121),Z4142⟩⟩,⟨⟨Z177,Z1507,Z2343,Z3317⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1773,Z2577,Z3820⟩,⟨(R Z983 u91 91),(R u37 Z1913 37),(R u37 (R u21 Z2720 21) 37),Z4047⟩,⟨Z1188,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2974 121),Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
