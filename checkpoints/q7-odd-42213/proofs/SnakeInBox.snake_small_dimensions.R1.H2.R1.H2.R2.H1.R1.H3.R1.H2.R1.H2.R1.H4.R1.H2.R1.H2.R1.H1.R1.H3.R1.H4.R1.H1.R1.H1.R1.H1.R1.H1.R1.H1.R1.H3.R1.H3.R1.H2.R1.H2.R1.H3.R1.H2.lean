import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2755183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155772080156) (lf 57349) (lf 57349)) (lf 8707709976289488437388) (lf 16040845519) (lf 16712130791)) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 9002857885867424759972) (lf 794653) (lf 3252619)) (node (lf 6375858209) (lf 139100905906333) (lf 9003074085041039229124) (lf 3473719)) (node (lf 6912598055) (lf 5302181895) (lf 16980484325) (lf 3506535))) (node (node (node (lf 4630618117) (lf 1597603) (lf 4630618117) (lf 4630618117)) (lf 12819226767) (lf 1008921229322190992) (lf 1121531563521933528)) (node (node (lf 1220629) (lf 1597547) (lf 1220629) (lf 1220629)) (lf 136352328261812) (lf 8523620447) (lf 3391763)) (node (lf 6509830173) (lf 8523341871) (lf 13208364209916567142438) (lf 3293511)) (node (lf 26940786647049) (lf 5436383241) (lf 17114718439) (lf 3252619))) (node (node (node (lf 4764803079) (lf 17046683683) (lf 4764803079) (lf 4764803079)) (lf 12953460911) (lf 188022327492678) (lf 17114816699)) (node (node (lf 99516339626117) (lf 125359358771296) (lf 99516339626117) (lf 99516339626117)) (lf 35738222026805) (lf 1144036915530088654) (lf 3309861)) (node (lf 1351843) (lf 106115691421873) (lf 8121032807) (lf 3260753)) (node (lf 8560118009301034123400) (lf 1925325) (lf 130857723101360) (lf 3539325))) (node (node (node (lf 2751602697) (lf 12080144436) (lf 2751602697) (lf 2751602697)) (lf 483379) (lf 16644833497) (lf 1720444884832075870)) (node (node (lf 102265051635858) (lf 138553901154406) (lf 102265051635858) (lf 102265051635858)) (lf 95509714816837451367415836) (lf 1859683) (lf 3309867)) (node (lf 125905692598437) (lf 1630403) (lf 16712016041) (lf 3375457)) (node (lf 3288703013) (lf 13758931085) (lf 2023651) (lf 123154966773776)))) (node (node (node (node (lf 1204357) (lf 15771861020) (lf 1204357) (lf 1204357)) (lf 3288719375) (lf 5436465169) (lf 16577781975)) (node (node (lf 6493974569610265067656) (lf 138551351017536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9002857885867424645268) (lf 630813) (lf 3449251)) (node (lf 1288081174635479054) (lf 4362592315) (lf 9003074083391570215076) (lf 3178813)) (node (lf 127005338443943) (lf 56630687948871) (lf 16980484269) (lf 3309933))) (node (node (node (lf 78582687194285503361908741) (lf 15033720928) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1450033) (lf 6107619411) (lf 1121531562716496056)) (node (node (lf 1946329107) (lf 16912449603) (lf 1946329107) (lf 1946329107)) (lf 4094124083) (lf 69825364418639) (lf 3408153)) (node (lf 6510092321) (lf 140200686117039) (lf 127008828350631) (lf 3424585)) (node (lf 10920940892388331929608) (lf 1477224662940811272) (lf 17114718383) (lf 3449251))) (node (node (node (lf 13355786375) (lf 11274838056) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 119311441748167) (lf 8389615677)) (node (node (lf 2214764553) (lf 136354475212896) (lf 2214764553) (lf 2214764553)) (lf 68723570860085) (lf 53332689952801) (lf 3309863)) (node (lf 1351717) (lf 106115557171361) (lf 66527500738601) (lf 3473749)) (node (lf 876591) (lf 1794243) (lf 1007699) (lf 3441023))) (node (node (node (lf 92918464454791) (lf 125356405981236) (lf 92918464454791) (lf 92918464454791)) (lf 837768498751226002) (lf 6376087579) (lf 14093884496544365527102)) (node (node (lf 1286173) (lf 16912449643) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 8634112179769926238370) (lf 3244337)) (node (lf 99517413499013) (lf 630853) (lf 909419) (lf 3514795)) (node (lf 4094009381) (lf 5436465223) (lf 2056403) (lf 15771762704)))) (node (node (node (node (lf 1335431) (lf 11274616867) (lf 1335431) (lf 1335431)) (lf 7449600047) (lf 12396644407632502292496) (lf 3080313)) (node (node (lf 5570207763) (lf 15033172035) (lf 5570207763) (lf 5570207763)) (lf 20804157478) (lf 1826911) (lf 3547567)) (node (lf 4362346525) (lf 8523358271) (lf 61029942616135) (lf 3375425)) (node (lf 1035923583015338118) (lf 127007486173319) (lf 130307497500845) (lf 3285391))) (node (node (node (lf 13221568645) (lf 15436374118) (lf 13221568645) (lf 13221568645)) (lf 35737416605737) (lf 14698569875) (lf 8389615675)) (node (node (lf 237589) (lf 123159664394326) (lf 237589) (lf 237589)) (lf 94905178124558541550665754) (lf 123710025195735) (lf 3522841)) (node (lf 123708011454621) (lf 139650796044462) (lf 8781695141208057757862) (lf 3162443)) (node (lf 101716705222823) (lf 647245) (lf 131407143362735) (lf 3187075))) (node (node (node (lf 13356032135) (lf 125355600674856) (lf 13356032135) (lf 13356032135)) (lf 12953460905) (lf 8191327264458147414166) (lf 139105000128748)) (node (node (lf 18790645768) (lf 15301697636) (lf 18790645768) (lf 18790645768)) (lf 35738221912093) (lf 123710025113761) (lf 3424553)) (node (lf 55528894308389) (lf 869299194036617376) (lf 136904835916005) (lf 3408215)) (node (lf 1532077) (lf 663629) (lf 679987) (lf 85771570872336))) (node (node (node (lf 95118293082253) (lf 136351522422836) (lf 95118293082253) (lf 95118293082253)) (lf 33538661720085) (lf 1126021967331868826) (lf 1148555360443547838)) (node (node (lf 103914654638235) (lf 138555109113976) (lf 103914654638235) (lf 103914654638235)) (lf 106115557138589) (lf 57731139018789) (lf 3391797)) (node (lf 8412490009117514285188) (lf 6778626117) (lf 1958123) (lf 3391845)) (node (lf 12685025453) (lf 6375989319) (lf 9224480056518695862450) (lf 10469269532)))) (node (node (node (node (lf 873787397950718084) (lf 12885426211) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 15101206733) (lf 136905775325369)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 136902151184565) (lf 69825498701911) (lf 3293455)) (node (lf 4362346513) (lf 516155) (lf 61029808136231) (lf 3522881)) (node (lf 57727112241189) (lf 7047012421) (lf 69826438291535) (lf 3359091))) (node (node (node (lf 13221666949) (lf 16643981347) (lf 13221666949) (lf 13221666949)) (lf 11215908654132681342992) (lf 186922480205844) (lf 17114833147)) (node (node (lf 1946329093) (lf 15772336214) (lf 1946329093) (lf 1946329093)) (lf 12819325083) (lf 140202833862863) (lf 3490079)) (node (lf 303139) (lf 1441187619047702576) (lf 1908841) (lf 3293515)) (node (lf 6789194545579406164104) (lf 12175328519692063703106) (lf 15906709713) (lf 3391869))) (node (node (node (lf 2751537159) (lf 136350717116456) (lf 2751537159) (lf 2751537159)) (lf 1466419) (lf 9076798001593970114710) (lf 1139548161054703804)) (node (node (lf 10404369013426366930962) (lf 139653278580836) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570810925) (lf 123709958062240) (lf 3162411)) (node (lf 88253503491431971867082756) (lf 581699) (lf 136904835915945) (lf 3539287)) (node (lf 1532067) (lf 14027432133) (lf 2007267) (lf 105562780467216))) (node (node (node (lf 5301739535) (lf 13087801408) (lf 5301739535) (lf 5301739535)) (lf 1387141674136010772) (lf 745501) (lf 3162371)) (node (lf 846764701413228684) (lf 139101174472861) (lf 13134550210374361710628) (lf 3522869)) (node (lf 56628003282983) (lf 125357547602052) (lf 68726792429645) (lf 3359079)) (node (lf 11611185293) (lf 14966989007) (lf 16980549861) (lf 105563585773596))))) (node (node (node (node (node (lf 548871) (lf 125354795368476) (lf 548871) (lf 548871)) (lf 1433647) (lf 16040714383) (lf 16712130775)) (node (node (lf 26939175854089) (lf 12885778496) (lf 26939175854089) (lf 26939175854089)) (lf 9002857885867424759956) (lf 8389402701) (lf 3293443)) (node (lf 6375858203) (lf 7084401006900703232156) (lf 9003074085041039229092) (lf 3506487)) (node (lf 6912532487) (lf 6912925767) (lf 15906676941) (lf 3539303))) (node (node (node (lf 2483200005) (lf 14362001443) (lf 2483200005) (lf 2483200005)) (lf 16040583343) (lf 712787) (lf 1121531563521933496)) (node (node (lf 1946329107) (lf 1925315) (lf 1946329107) (lf 1946329107)) (lf 136351858458792) (lf 69825364451415) (lf 3490067)) (node (lf 35736342732817) (lf 1040447) (lf 131407277777095) (lf 3342663)) (node (lf 57727649128485) (lf 7046995977) (lf 16040911055) (lf 3375481))) (node (node (node (lf 2617368583) (lf 17046986878) (lf 2617368583) (lf 2617368583)) (lf 11879702673) (lf 188022797295686) (lf 16846119099)) (node (node (lf 85771907383428) (lf 126458870415456) (lf 85771907383428) (lf 85771907383428)) (lf 35738222026781) (lf 1843297) (lf 3326245)) (node (lf 1368227) (lf 106115691389105) (lf 66527500754985) (lf 3293521)) (node (lf 8560118009301034107016) (lf 1695939) (lf 130857454665904) (lf 3359103))) (node (node (node (lf 139273) (lf 13087703092) (lf 139273) (lf 139273)) (lf 417811) (lf 1794139) (lf 1720444884832075838)) (node (node (lf 119859250954395) (lf 139653412798566) (lf 119859250954395) (lf 119859250954395)) (lf 106115557187765) (lf 6913040483) (lf 3326251)) (node (lf 99517145063557) (lf 1728707) (lf 1117020816129425576) (lf 3440993)) (node (lf 4094042157) (lf 15906480269) (lf 2023635) (lf 125353990062096)))) (node (node (node (node (lf 1335429) (lf 136349911810076) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 6510223437) (lf 2039929)) (node (node (lf 7674638256168252850316) (lf 139650862661696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228276263) (lf 1024029) (lf 3482023)) (node (lf 1288081174635429902) (lf 69823350956091) (lf 9003074085041038983332) (lf 3277117)) (node (lf 127004935774343) (lf 56630687883271) (lf 15906480301) (lf 3342701))) (node (node (node (lf 9463472261) (lf 15301640227) (lf 9463472261) (lf 9463472261)) (lf 35737416622121) (lf 5839151123) (lf 1121530463204868280)) (node (node (lf 3556941843) (lf 16913031292) (lf 3556941843) (lf 3556941843)) (lf 4094124059) (lf 6376054863) (lf 3424537)) (node (lf 53330676293649) (lf 105565935583406) (lf 131407143297191) (lf 3457353)) (node (lf 10920940892388331913224) (lf 1477237857080344584) (lf 16040714415) (lf 3473785))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (lf 12953460909) (lf 122610110881991) (lf 8389500989)) (node (node (lf 153933775536136) (lf 138553498501216) (lf 153933775536136) (lf 153933775536136)) (lf 35738221977645) (lf 1585320401457250336) (lf 3326247)) (node (lf 29140078370853) (lf 869299194305118384) (lf 7047258153) (lf 3490133)) (node (lf 10994736881380318609442) (lf 1925339) (lf 1007667) (lf 3473791))) (node (node (node (lf 79174032212100) (lf 126455917625396) (lf 79174032212100) (lf 79174032212100)) (lf 1482805) (lf 14967070875) (lf 140203773386943)) (node (node (lf 1946378261) (lf 16913358972) (lf 1946378261) (lf 1946378261)) (lf 139100906021045) (lf 1876069) (lf 3309873)) (node (lf 125906229502117) (lf 6778626117) (lf 876643) (lf 3539297)) (node (lf 7315234853) (lf 6376005711) (lf 2056371) (lf 136349106503696)))) (node (node (node (node (lf 1597575) (lf 11275624488) (lf 1597575) (lf 1597575)) (lf 7449468943) (lf 15101206735) (lf 25233924200)) (node (node (lf 10109185075051814354963) (lf 15033983072) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 20804255782) (lf 69825498701915) (lf 3383707)) (node (lf 270353) (lf 4362592303) (lf 61029942616103) (lf 3408193)) (node (lf 1384489) (lf 127008023044231) (lf 139104127393965) (lf 3309935))) (node (node (node (lf 11074117765) (lf 1925155) (lf 11074117765) (lf 11074117765)) (lf 35737416605713) (lf 981902380672499858) (lf 8523833435)) (node (node (lf 3556941829) (lf 125358687682646) (lf 3556941829) (lf 3556941829)) (lf 12819341499) (lf 140202833862875) (lf 3244315)) (node (lf 123708011454609) (lf 1581121) (lf 9076843046387410583718) (lf 3195211)) (node (lf 128104984289447) (lf 630851) (lf 9372022478413690945710) (lf 3219847))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 11879653521) (lf 9076798002144061571222) (lf 1139548161054703804)) (node (node (lf 18790744072) (lf 15772450916) (lf 18790744072) (lf 18790744072)) (lf 68723839311917) (lf 123709622460577) (lf 3457321)) (node (lf 55528088969221) (lf 869298094524989600) (lf 128108608659625) (lf 3424599)) (node (lf 1925293) (lf 7315529805) (lf 1666398938913718322) (lf 10939924496))) (node (node (node (lf 112710479126669) (lf 138550545711156) (lf 112710479126669) (lf 112710479126669)) (lf 1387141674136125476) (lf 794715) (lf 1148555359906676926)) (node (node (lf 103914654638229) (lf 139654620758136) (lf 103914654638229) (lf 103914654638229)) (lf 139101174472885) (lf 59930162274341) (lf 3424565)) (node (lf 8412526040113556504708) (lf 6778560517) (lf 1925347) (lf 3457381)) (node (lf 11879686285) (lf 7449731143) (lf 16980582645) (lf 10940022812)))) (node (node (node (node (lf 1409359877) (lf 12886237248) (lf 1409359877) (lf 1409359877)) (lf 12819226791) (lf 123709085556881) (lf 136905641238713)) (node (node (lf 12013756563) (lf 15436636262) (lf 12013756563) (lf 12013756563)) (lf 136901614280873) (lf 6510338135) (lf 3326223)) (node (lf 6510092321) (lf 8523341883) (lf 13208364209916567371846) (lf 3547567)) (node (lf 26940786663433) (lf 4765294601) (lf 69826438291503) (lf 3391859))) (node (node (node (lf 13221798021) (lf 16644333688) (lf 13221798021) (lf 13221798021)) (lf 106114751783081) (lf 1761367) (lf 16980599003)) (node (node (lf 3557007381) (lf 136353804124246) (lf 3557007381) (lf 3557007381)) (lf 12550824091) (lf 140202699612375) (lf 3522847)) (node (lf 319523) (lf 1441187619047702560) (lf 66527500755045) (lf 3342667)) (node (lf 8560118009301034123428) (lf 1695949) (lf 130857723298000) (lf 3416479))) (node (node (node (lf 2751537157) (lf 138549740404776) (lf 2751537157) (lf 2751537157)) (lf 434227) (lf 136904298930391) (lf 139104597409980)) (node (node (lf 102814874558611) (lf 15435915366) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810909) (lf 123709957996704) (lf 3195179)) (node (lf 88255274378863047984037892) (lf 680003) (lf 16712016101) (lf 3178845)) (node (lf 1925307) (lf 15906513101) (lf 2007251) (lf 9664225296))) (node (node (node (lf 9961593105863934074886) (lf 117660629778496) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 103916265447603) (lf 8389353501) (lf 3187075)) (node (lf 846763051944411276) (lf 103915996946589) (lf 13134568224772871192612) (lf 3359031)) (node (lf 2751782919) (lf 1630279) (lf 68726792429613) (lf 3408231)) (node (lf 15906218149) (lf 16040730831) (lf 16980549813) (lf 10469531676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126454307012636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 1712209) (lf 17114783975)) (node (node (lf 44533509529617) (lf 15772155968) (lf 44533509529617) (lf 44533509529617)) (lf 9002839869819446395028) (lf 8389402653) (lf 3326211)) (node (lf 1288063580436119566) (lf 1564735) (lf 8707908163813707907236) (lf 3522871)) (node (lf 88859811084653856798556166) (lf 5839052807) (lf 15906676909) (lf 3178861))) (node (node (node (lf 4630683653) (lf 14362632278) (lf 4630683653) (lf 4630683653)) (lf 16040452239) (lf 745555) (lf 1121531563521802424)) (node (node (lf 3556941843) (lf 16643981379) (lf 3556941843) (lf 3556941843)) (lf 136352328261800) (lf 6376087639) (lf 3522835)) (node (lf 4362346513) (lf 8523341871) (lf 131407277777063) (lf 3375433)) (node (lf 10920940892388331929636) (lf 7047094281) (lf 16040911023) (lf 3408249))) (node (node (node (lf 4765048839) (lf 98967321215016) (lf 4765048839) (lf 4765048839)) (lf 106114751766697) (lf 1540282755446358086) (lf 2072701)) (node (node (lf 98966046916740) (lf 15033262176) (lf 98966046916740) (lf 98966046916740)) (lf 68723839311931) (lf 6510338129) (lf 3162407)) (node (lf 1466531) (lf 106115691389089) (lf 7047274537) (lf 3375445)) (node (lf 385069) (lf 1794255) (lf 129757943038128) (lf 3383707))) (node (node (node (lf 2751602697) (lf 117659824472116) (lf 2751602697) (lf 2751602697)) (lf 12550840499) (lf 778331) (lf 1720444884831944766)) (node (node (lf 981886983818403986) (lf 16643981419) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187741) (lf 106993846205060452603936802) (lf 3178801)) (node (lf 125906229469349) (lf 1859779) (lf 1925227) (lf 3473761)) (node (lf 3288702989) (lf 1062963875027648652) (lf 2023603) (lf 126453501706256)))) (node (node (node (node (lf 1597573) (lf 138548935098396) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 5436448785) (lf 25233924200)) (node (node (lf 7674638256168252850312) (lf 14362001475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 170428463464486) (lf 8389238813) (lf 3514795)) (node (lf 1318945) (lf 4362592303) (lf 1892455) (lf 3309885)) (node (lf 127005338427527) (lf 98531217821735768159698950) (lf 139104127590605) (lf 3211631))) (node (node (node (lf 10000343173) (lf 15302156388) (lf 10000343173) (lf 10000343173)) (lf 26941189333009) (lf 14698602707) (lf 2056315)) (node (node (lf 1946329093) (lf 17046683715) (lf 1946329093) (lf 1946329093)) (lf 8254890043) (lf 8523604055) (lf 3473689)) (node (lf 106113677893777) (lf 139650863194298) (lf 9076870068535266394310) (lf 3490121)) (node (lf 97318121824421) (lf 1477237857751449608) (lf 140203773452495) (lf 3506553))) (node (node (node (lf 11208417415) (lf 117659019165736) (lf 11208417415) (lf 11208417415)) (lf 11879686289) (lf 119311441649815) (lf 1711436586065690684)) (node (node (lf 153933775536136) (lf 139653010145376) (lf 153933775536136) (lf 153933775536136)) (lf 35738221977629) (lf 123710025179345) (lf 3375401)) (node (lf 55528357437477) (lf 869299194305118368) (lf 8121032745) (lf 3539285)) (node (lf 1433773) (lf 1053962173398220994) (lf 811091) (lf 3506559))) (node (node (node (lf 92368171745412) (lf 12080472116) (lf 92368171745412) (lf 92368171745412)) (lf 33538661834789) (lf 14698569883) (lf 1148555360443678942)) (node (node (lf 4093878299) (lf 17046683755) (lf 4093878299) (lf 4093878299)) (lf 139100906021021) (lf 59930162520101) (lf 3326257)) (node (lf 125906229436549) (lf 827461) (lf 1007723) (lf 3342691)) (node (lf 7315365933) (lf 7449747535) (lf 1859763) (lf 138548129792016)))) (node (node (node (node (lf 1335443) (lf 12080021539) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 123709085573265) (lf 25233924200)) (node (node (lf 10403094675) (lf 15301640259) (lf 10403094675) (lf 10403094675)) (lf 170428463464486) (lf 6510338139) (lf 3326221)) (node (lf 532513) (lf 69823350956079) (lf 57731273252903) (lf 3440961)) (node (lf 26940786663461) (lf 963883583311200390) (lf 9298226494919463764140) (lf 3342703))) (node (node (node (lf 13221601413) (lf 1335403) (lf 13221601413) (lf 13221601413)) (lf 35737416572945) (lf 679957) (lf 8523833403)) (node (node (lf 172037) (lf 126458199326806) (lf 172037) (lf 172037)) (lf 12685107355) (lf 123710025162959) (lf 3359007)) (node (lf 105563922071696) (lf 35738356162593) (lf 9076870068535266164902) (lf 3244363)) (node (lf 101716168319113) (lf 647235) (lf 16040960177) (lf 3342715))) (node (node (node (lf 2751537159) (lf 11275165736) (lf 2751537159) (lf 2751537159)) (lf 12953460881) (lf 9076770979996205891734) (lf 139105000128700)) (node (node (lf 153933775536136) (lf 136354743648356) (lf 153933775536136) (lf 153933775536136)) (lf 68723839311901) (lf 123709958062288) (lf 3506473)) (node (lf 55528894341157) (lf 1597507) (lf 16712016103) (lf 3473751)) (node (lf 1532079) (lf 630853) (lf 2023669) (lf 92368640737296))) (node (node (node (lf 112711552966797) (lf 139650057355316) (lf 112711552966797) (lf 112711552966797)) (lf 1387141674136125460) (lf 8389402715) (lf 1148553160883421374)) (node (node (lf 720662262378037388) (lf 139654889193596) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115557073053) (lf 13134568226422340206660) (lf 3473717)) (node (lf 1368103) (lf 125907840311429) (lf 2056427) (lf 3506533)) (node (lf 15906250925) (lf 7449862223) (lf 16712114405) (lf 92369446043676)))) (node (node (node (node (lf 2483101701) (lf 548899) (lf 2483101701) (lf 2483101701)) (lf 11745419407) (lf 14027432081) (lf 136905641107641)) (node (node (lf 14161240211) (lf 876611) (lf 14161240211) (lf 14161240211)) (lf 136902151184553) (lf 69825498701903) (lf 3457297)) (node (lf 2214830097) (lf 8523341883) (lf 13208364209916567371814) (lf 3211591)) (node (lf 57727649128487) (lf 5436399625) (lf 13503516619794991923246) (lf 3424627))) (node (node (node (lf 1105927) (lf 16912449571) (lf 1105927) (lf 1105927)) (lf 11879702697) (lf 1540282755446358086) (lf 16980598971)) (node (node (lf 3556941829) (lf 138552827412566) (lf 3556941829) (lf 3556941829)) (lf 16845856923) (lf 140202699579599) (lf 3178789)) (node (lf 417827) (lf 1441187619047604256) (lf 7047274597) (lf 3178833)) (node (lf 8560081976655523119240) (lf 1679555) (lf 130857723297968) (lf 3441021))) (node (node (node (lf 73733) (lf 139649252048936) (lf 73733) (lf 73733)) (lf 3959857203) (lf 15034163414) (lf 2089087)) (node (node (lf 120407060603027) (lf 15772467302) (lf 120407060603027) (lf 120407060603027)) (lf 95507501207548606221221916) (lf 1013431976446263456) (lf 3244331)) (node (lf 88255274414894044026257412) (lf 811075) (lf 15638241449) (lf 3277149)) (node (lf 1053944579064430754) (lf 14027432077) (lf 2007219) (lf 13087408144))) (node (node (node (lf 113811198713999) (lf 123158187999296) (lf 113811198713999) (lf 113811198713999)) (lf 103916265447589) (lf 794701) (lf 3195139)) (node (lf 846764701413179532) (lf 139100905971885) (lf 13134568226422339960868) (lf 3408183)) (node (lf 6912548903) (lf 5839118407) (lf 13429720636300764741676) (lf 3424615)) (node (lf 15906349229) (lf 14966972615) (lf 16443547829) (lf 13087506460))))) (node (node (node (node (node (lf 1106053) (lf 10469859356) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 6510223439) (lf 17114783959)) (node (node (lf 82209907356971112272592904) (lf 136352327729216) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 9002857884217955877012) (lf 1024077) (lf 3350935)) (node (lf 1288081174635479066) (lf 4362592315) (lf 9003056068993060733092) (lf 3359035)) (node (lf 96218610196615) (lf 6912794631) (lf 16980484301) (lf 3244397))) (node (node (node (lf 4630814725) (lf 15033172003) (lf 4630814725) (lf 4630814725)) (lf 8781505959783715618958) (lf 679955) (lf 9187586568371679461560)) (node (node (lf 172051) (lf 16644595832) (lf 172051) (lf 172051)) (lf 4228358203) (lf 8523604059) (lf 3375385)) (node (lf 6509830161) (lf 140200686117051) (lf 128108608413863) (lf 3408201)) (node (lf 10920940888539839889416) (lf 1477237857751449668) (lf 17114718415) (lf 3424633))) (node (node (node (lf 11208302727) (lf 105564391079976) (lf 11208302727) (lf 11208302727)) (lf 11879686313) (lf 122610110882003) (lf 8389615725)) (node (node (lf 10134634630) (lf 15772418144) (lf 10134634630) (lf 10134634630)) (lf 33539064504349) (lf 6510338081) (lf 3211559)) (node (lf 1859747) (lf 106115691323553) (lf 8121032805) (lf 3391829)) (node (lf 483375) (lf 1925327) (lf 1007715) (lf 3408255))) (node (node (node (lf 335881) (lf 123157382692916) (lf 335881) (lf 335881)) (lf 12148170899) (lf 1007707) (lf 1720444884026638398)) (node (node (lf 119859250946194) (lf 16644923512) (lf 119859250946194) (lf 119859250946194)) (lf 139101174472891) (lf 15504023779) (lf 3211569)) (node (lf 125905424130181) (lf 1613893) (lf 893035) (lf 3490145)) (node (lf 7315267629) (lf 1695823) (lf 2056419) (lf 9664552976)))) (node (node (node (node (lf 1204359) (lf 139648446742556) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 6510223377) (lf 25233924200)) (node (node (lf 7674638256168252833928) (lf 14362894422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 20804255794) (lf 12839492374438240419868) (lf 3522821)) (node (lf 270365) (lf 532543) (lf 57731273482279) (lf 3350935)) (node (lf 783718705347707014) (lf 127008023109831) (lf 139104127590573) (lf 3244399))) (node (node (node (lf 11074084997) (lf 15435874339) (lf 11074084997) (lf 11074084997)) (lf 35737416622097) (lf 14430134419) (lf 8523849851)) (node (node (lf 3557007381) (lf 17047249022) (lf 3557007381) (lf 3557007381)) (lf 8254906427) (lf 8523604047) (lf 3490073)) (node (lf 123705863938193) (lf 139650863194286) (lf 9076870068535266394278) (lf 3539273)) (node (lf 101716168335525) (lf 1477237857751433224) (lf 140203773452463) (lf 3539321))) (node (node (node (lf 13355901063) (lf 123156577386536) (lf 13355901063) (lf 13355901063)) (lf 106114751733905) (lf 9076798002144061571270) (lf 139105067180221)) (node (node (lf 18790744084) (lf 126459138850916) (lf 18790744084) (lf 18790744084)) (lf 68723839311925) (lf 123710025179297) (lf 3408169)) (node (lf 29139809902597) (lf 869299194305052832) (lf 15638257893) (lf 3359063)) (node (lf 1417379) (lf 1679437) (lf 811059) (lf 3539327))) (node (node (node (lf 9887797121271134814221) (lf 15772057652) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 29140480991253) (lf 16846119067) (lf 1148555360443678910)) (node (node (lf 4093911069) (lf 17047576702) (lf 4093911069) (lf 4093911069)) (lf 106115557138605) (lf 55531981545509) (lf 3375413)) (node (lf 6641602578041397330052) (lf 565253) (lf 1941739) (lf 3375461)) (node (lf 11879686309) (lf 5436465167) (lf 1728691) (lf 139647641436176)))) (node (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 14027448465) (lf 136905775456441)) (node (node (lf 14161191059) (lf 15302418532) (lf 14161191059) (lf 14161191059)) (lf 106115288703145) (lf 53332690001999) (lf 3211535)) (node (lf 794657) (lf 8523358271) (lf 56631493189671) (lf 3506497)) (node (lf 22542605918217) (lf 1035941177349128326) (lf 1957999) (lf 3482023))) (node (node (node (lf 11074183301) (lf 1925283) (lf 11074183301) (lf 11074183301)) (lf 11215841098488869093392) (lf 565269) (lf 114248139091603012690067514)) (node (node (lf 434197) (lf 14362173526) (lf 434197) (lf 434197)) (lf 16845873339) (lf 140202833862871) (lf 3440927)) (node (lf 1335331) (lf 11806208975238779502624) (lf 9076870067985174806694) (lf 3260747)) (node (lf 128105521160357) (lf 745539) (lf 16040927409) (lf 3375485))) (node (node (node (lf 73735) (lf 15771959336) (lf 73735) (lf 73735)) (lf 7084346957107568115856) (lf 9076798002144061472918) (lf 139105000063164)) (node (node (lf 1269787) (lf 138553766936676) (lf 1269787) (lf 1269787)) (lf 33538661785629) (lf 1013431976446263456) (lf 3522857)) (node (lf 55528894275589) (lf 565315) (lf 15638257833) (lf 3490135)) (node (lf 1925295) (lf 893005) (lf 2056437) (lf 98965710602256))) (node (node (node (lf 1171471) (lf 12885450816) (lf 1171471) (lf 1171471)) (lf 1387137825643986964) (lf 1024091) (lf 9408965512754617893054)) (node (lf 846764701413228692) (lf 139101174472877) (lf 13134568226422340206628) (lf 3506485)) (node (lf 3154452519) (lf 112163408068740) (lf 1941613) (lf 3539301)) (node (lf 12684992677) (lf 14027448519) (lf 16712114357) (lf 98966515908636)))) (node (node (node (node (lf 4630585349) (lf 1335363) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 15101206673) (lf 136904835801273)) (node (node (lf 7748434236364146507923) (lf 1925187) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105565532881064) (lf 6510338127) (lf 3358995)) (node (lf 4362346525) (lf 516143) (lf 13208337187768711561254) (lf 3227975)) (node (lf 57727112241161) (lf 7047012361) (lf 13503584176538449985582) (lf 3506547))) (node (node (node (lf 2617319431) (lf 16912769148) (lf 2617319431) (lf 2617319431)) (lf 106114751783057) (lf 188022797295698) (lf 17114816731)) (node (node (lf 99516339626131) (lf 139652339056726) (lf 99516339626131) (lf 99516339626131)) (lf 1548349) (lf 1008928926708973774) (lf 3227941)) (node (lf 811043) (lf 1441187618913386528) (lf 57731273498665) (lf 3211601)) (node (lf 8560118005452542083208) (lf 1794253) (lf 1071986469257216176) (lf 3506557))) (node (node (node (lf 2751537157) (lf 105565196386356) (lf 2751537157) (lf 2751537157)) (lf 3557187603) (lf 16644776150) (lf 69827243532351)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (lf 95509714830349899919622172) (lf 123709555343520) (lf 3260715)) (node (lf 99517413531813) (lf 1614019) (lf 136904835899561) (lf 3318163)) (node (lf 1417261) (lf 15906480325) (lf 2056439) (lf 117657408552976))) (node (node (node (lf 113261375774854) (lf 125357211287616) (lf 113261375774854) (lf 113261375774854)) (lf 6936804533563976614036) (lf 1024097) (lf 3227907)) (node (lf 4228128795) (lf 139100905971869) (lf 130307766132901) (lf 3424567)) (node (lf 56627600613383) (lf 6912860231) (lf 13429788191944845393964) (lf 3457383)) (node (lf 15906218125) (lf 16040714439) (lf 17114800375) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcea31bc56d0c6d 0x23e608888f7861e 0x10f247dc3830879 0xa2224bc389092e) (w 0xbec13fc27f0bba 0x9fa47ec0c102d2 0x240606088ff82c6 0xc8c481c62f0cc9)) (q (w 0x241e211843e920b 0x2426193832903b9 0x1dc2485c5c90cc9 0x1d3c22147718f76) (w 0x243606986a70d26 0x175c32b490f8936 0x126c22146578cb6 0x96c05b82748cb7))) (q (q (w 0x181c25e844e9223 0x24563e2874e9227 0x173c14849178e4a 0x1dfc38189198a3e) (w 0x1d543ab868b0d1a 0xe0c2a2817d0886 0x24763e286fa9237 0x33c147891f8d4e)) (q (w 0x248e05b892184b6 0x1ee2492c4a11209 0x176428549278f76 0x17a433645058a0a) (w 0xad4073450b8bc6 0x24ae07a80fd1253 0x10fc496c9150d4d 0x24c603180d3125f)))) (q (q (q (w 0x24ce33285cb051d 0x1a2434687c90e06 0x10fa49ac7530eae 0x96c14749378ba2) (w 0x24ee31c86509273 0x1f0a49ec60708a5 0x6d4141493f8f8a 0x108c22041b5850e)) (q (w 0x12b449a843e9283 0x178c22b49438846 0x2bc13a445188a2 0x17444a2c2cd08af) (w 0x252610d8190928f 0x21d449dc5f31275 0x21a24a5c87110e6 0x23c24a6c8730b02))) (q (q (w 0x19424a7c5f70bf6 0x138c28d49518bbe 0x1f0c3e287a292a7 0x19524abc61112ab) (w 0x1f143a249598c72 0x1eec389495b8e9e 0x18ac2ea862892bb 0x1cca315c29d0c53)) (q (w 0xee434b895f8f66 0x258e2fd895892c3 0x1f143b0496585e6 0x10e24b3c4cb0f86) (w 0x108c21e895b92b6 0x1a4c3cc85d292d3 0x1bce3d486f28f33 0x25ae3bf87970ea9))))) (q (q (q (q (w 0x19ba4b6c91d0ddd 0x173427c496f8b42 0x25ce3dd874692e3 0x211c443855f10fd) (w 0x25de2c0850092eb 0x1bc23b3c7690ecd 0x17cc312497992ba 0x25f631c865292f7)) (q (w 0x57c0b288d303b9 0xc44332497f8282 0x260e3e287109303 0x9e24c2c91d0e21) (w 0x1bce19b87150de6 0x7724c3c5e50505 0x9441a94989848a 0x263612d82769317))) (q (q (w 0x22fa4c7c5770cb1 0x21ca4c8c5ff0c06 0x195a4c9c5f70be6 0x1d7c39c49958b02) (w 0x265e0e583b90dc2 0xa0a4ccc6030c49 0x9441a5499b84ce 0x267e1798654933b)) (q (w 0xafc32a49a18bf6 0x72c34386e29347 0x1bc43dd87a48dc7 0x26344d3c611134b) (w 0x26ae485843c9353 0x19524d6c5cf09f1 0x7724d7c2ff0bf6 0xc1419e49b18c7a)))) (q (q (q (w 0x26d60f781dc9367 0x624dbc7bb0de1 0x1952453c83b114e 0x161c32b49b98bb6) (w 0x1d2c3b486f69377 0x26fe21c8277137b 0x27063b987970e91 0x26ba4e1c4f90872)) (q (w 0x260c3e149c58c72 0x1d2e3b4874a9307 0x188a4e3c5ff0c45 0x15dc32b49c98536) (w 0x27363d487a69397 0x274630789cf8e2a 0x184421c89730f49 0x1de24eac42313a7))) (q (q (w 0x18cc33249d78f8a 0x276e2c085ba93b3 0x10e24eec63b08e1 0x1b840e549df8ba2) (w 0x27862ff86248dc3 0x19424f1c18b0381 0x37423849e58bba 0x242c21f44318862)) (q (w 0x279e4c2833a9217 0x27a634986fb0521 0xa324f5c7a90f79 0x279c14649ed8622) (w 0x25743dc49e78622 0x1bc43dd86ce8f73 0x1ea438a495d834a 0x1a443ac49ef8da2)))))) (q (q (q (q (q (w 0x17c24f8c705088a 0x126c21e46438c86 0xee44af878c93e7 0x26aa4fac59d12bf) (w 0x1a2434687c90eae 0x126414686ff0e06 0x1ea43a946898622 0x260421e89f78f92)) (q (w 0x126434485cb0ba2 0x27e630086208d13 0x1ca24fdc3170679 0x27f63b187298f52) (w 0x170a4ffc4cb075a 0x280e0c78a018362 0x1bfa502c6390cd9 0x281e3e486ff8f52))) (q (q (w 0x19fa504c2150b85 0x1436e8a0b8f42 0x283e17e81dc941b 0x283a368c7a90da1) (w 0xc5c4814a0f85d6 0x1450587349423 0x96c1394a0b8772 0x28562e384f69427)) (q (w 0x1c9a50bc4990879 0x140a3a3c7470f76 0x96c1464a198b1a 0xbb418081dc9437) (w 0x287e0a884f8943b 0x13d2342c6870d09 0x7dc0ee46878b9a 0x288e0a1818e9443)))) (q (q (q (w 0x1da43ab4a2580a2 0x266a514c703144f 0x18b4332499b817e 0x28b60a881a49457) (w 0x17c2517c5cd0871 0x164c0ee4a318c76 0x195431d863d079a 0xa322c9ca1d0cae)) (q (w 0x13e2519c25b0646 0x21fa51ac1510a96 0xd841ca4a3786da 0x28ee2c185009473) (w 0xcea51ec4230879 0xf324bcc27512f2 0x170c2de83f70b16 0x7d42dd4a3f86c2))) (q (q (w 0x112c3364a418b86 0x188c31485d71487 0x112c2eb8620948b 0x110a523c6750cde) (w 0x18fc25f4a499452 0x16ec52085949497 0x293e1fe8394949b 0x28fc0ee4a518cda)) (q (w 0x8540d8818e94a7 0x293e527867494ab 0x193252bc64103b9 0x50c5014a598f72) (w 0x28a41484a039412 0x296e12d84431413 0xe5452ec3f70b85 0x243e08b890e872b))))) (q (q (q (q (w 0x1b5452fc7690e59 0x298e0d483ad14c3 0x1fda358c6910d61 0x17dc4e44a658162) (w 0x1a0433f80049393 0x1a062fa85008cff 0x299e10d82150695 0xd3a534c4210b75)) (q (w 0x16ea535c21b042a 0xf6c2ca4a6d880a 0xeaa537c5bd0b86 0x1840694a718a96) (w 0xec1ec837694e7 0x190e216864294eb 0x21a2538c06714e1 0x1b8c3ca4a7786da))) (q (q (w 0x1b5e34886d694f3 0x772382c6910e09 0x2dc4c64a7b8312 0x1a4634886f894fb) (w 0x72a37cc74d14fa 0x2c406a4a0d941a 0x1b7636e81ca94ff 0x13d2540c5cf0519)) (q (w 0x19c1d54a838b8e 0x1cd639a83b8950b 0x772543c2e303b9 0x1882544c2fb05d2) (w 0x290e2f986391486 0x203c2c982f914d5 0x43409481211116 0xa1a545c8ef0286)))) (q (q (q (w 0x21d417f89af0bd6 0x69c05080b70292 0x1a3435686d501aa 0xeac395872d0d16) (w 0x62442e80670a96 0x17cc1b685931516 0x23d447788d9101e 0x5d40a1837b06c2)) (q (w 0x744195468b8902 0xa740d88a6f1517 0x290c10d88eb031e 0x18043458a45148e) (w 0x14ac29380510286 0x1644281468b871e 0x19040d783cd03ba 0x86c336818f0c7e))) (q (q (w 0x18843118a470896 0x17d4028814306c2 0x149c30088eb11ea 0x6be1c785290a56) (w 0x17d4521c5810a05 0x1bc43dd86a8951b 0x160453a8680951f 0x6bc3118a8d1406)) (q (w 0x18041b0868b0bea 0x14a4295852700a2 0x1a2e3b88726835f 0x1b3a53aca5f074d) (w 0x7dc1414a8d8ee2 0x2a4e05b82769523 0x48454ac3231245 0xd8444285930ff2))))))) (q (q (q (q (q (q (w 0x195254bc5f30286 0x2a6e2f58a998be6 0x15d431d863d14a5 0x17cc31084490be2) (w 0x1c4419e82291536 0x27b415f86fb0d26 0x4a4188825b13ce 0x6240ba8143152e)) (q (w 0x14a41c7847f035e 0x279e30085270a56 0x164c529c4810fed 0x50c1b089e710de) (w 0x164e0c485f3071e 0x279e2f9829d0c45 0x149c4f389c90b25 0x23f40ee45938c02))) (q (q (w 0x1cae3cb872a91fb 0x2dc53249e78d5a 0x9a604d826894cb 0x10e254bc9e701a9) (w 0x172c4c047478e8e 0x1bec3e189ed1537 0x4a426587610d26 0x2a7608b8a948f87)) (q (w 0x2a7e03380630fa9 0x10e2550c58f0a05 0x1882551c50706ce 0x18043114aa58892) (w 0x11c2554c5f3154f 0x63c0ea829904d2 0x2aae31d80510286 0x2aac14f827b0ca9)))) (q (q (q (w 0x161c1e6863b0be2 0x18041b0844b0b7a 0x75c2f9838f0a56 0x1440a1818f042a) (w 0x149c29485931552 0x14a62e5866484f7 0x18822c9c91f01a5 0x17cc293860104f6)) (q (w 0x149c30085f3154a 0x2a964b986a884f7 0x12554c6fb0525 0x1f0a33cc67b0cf2) (w 0x8a42e184050942 0xc440948711067a 0x19ec3498aa88cf7 0x14ac29381750622))) (q (q (w 0x2a744c9467b835e 0xa6454e88728f87 0x149c30087c30c46 0x6be33d8889035e) (w 0x235a33dc3230525 0x1f0e2fa899302a2 0x6be23f827b035d 0x222213dc4811019)) (q (w 0xa4c5538299061e 0x11043ab868d0e06 0x108c293817506f6 0x1bba346c1af117a) (w 0x1e5c3694aa9922a 0x1102555c6ad0da7 0x108c0678aad925a 0xdec52d84c7155f))))) (q (q (q (q (w 0x2dc0d788bd02ea 0x196a346c68d10e6 0x28242204a5b86f6 0x33a559c25b1563) (w 0x1d3c34986a7022e 0x264c52d8693816e 0x1a360d788bd0d1a 0x1f7a52bc57514ad)) (q (w 0x11fc3464a5b80c2 0x1aae3d486aa8d1b 0x2ade0678ab58e2a 0xc3c1494ab9867a) (w 0x2af631c866e9577 0x188252ac14314a9 0x1a342f98abf88ba 0x130c0d785270c02))) (q (q (w 0x1a362118a16835f 0x8442ce830b14f1 0x9da560c6610cca 0x17406a4ac3951e) (w 0x2b1e12d8290958b 0x34a564c5d10881 0x2b3619f8acb956a 0xa0a567c06701a5)) (q (w 0x2cc06a4ad185e2 0x5442a581a695a7 0x279e4f380d295ab 0x19c5388a6115a9) (w 0x2b5e3e2872494c3 0x1bec56cc7c50d99 0x2b6e19189428df7 0x17c256ec30f1435)))) (q (q (q (w 0xcfa56fc2bd0576 0x28a42204ae1846a 0x2a1a572c29515c7 0x291c5274a8785de) (w 0x29142eb8a50949f 0x86c5274a458c46 0x1441b08143031e 0x2ace2118ab2949f)) (q (w 0x15d431f8a3f14ad 0x9d2574c14315cf 0x26141494aeb92da 0x2ba45284aed867a) (w 0x149c52a8a4f0312 0x1441b0852b0c02 0xa4c48f80ce94a3 0x219c43e8115016e))) (q (q (w 0x2b9c3364ae9896e 0xc140a1817515d2 0x62414e8a51148e 0x180452a8a4f1392) (w 0x6bc295852700a2 0x1441b08601148a 0x2b72522c52b0a4e 0x244437887bb0dfa)) (q (w 0x217414e888b059e 0x23d446c836d14c2 0x18a431085f30bea 0x22fa378c37b0c02) (w 0xdec378845b1566 0x85422d83948de3 0x27242fb818f0c42 0xd840a186f110ea)))))) (q (q (q (q (q (w 0x29140ba8051119a 0x1804293852b035e 0x141c1ef8502872b 0x2c408f8aae8a4f) (w 0x1bc655b833e8a57 0x2602522c7c50edd 0x173c27b4a47895a 0xc8c5724a4f84ee)) (q (w 0x170c1ed85bc94a3 0x164e2c9829294c3 0x87403f4ab38622 0x2ade1c7845c843b) (w 0x110a573c0670351 0x2a1a574c383095a 0x2bbe1a8834d047e 0x179432984ff0501))) (q (q (w 0x17dc31486250bbe 0x2bc62ad862289ff 0xd341a982491211 0x266622d899895e7) (w 0x33257ac24106a1 0x1ea43e44af7954a 0x18042aa862295f3 0x1544273853295f7)) (q (w 0x16bc0ee4afd8c02 0x2c457b843895ff 0x17dc4cc4af7821e 0x10b4258844e9603) (w 0xdb44b884389607 0x2c1609880fc92e3 0x14962e085250b89 0x2c1e22c84cf08a9)))) (q (q (q (w 0x2c2617988eb150d 0xb9617282f503b9 0x10e2585c24b06a5 0x25ac2204b0d946e) (w 0x9940b88280961f 0x4c41a941d183a2 0x2c4e34583aa9623 0x2c562cc859b132d)) (q (w 0x18a258bc5cd0a3d 0x245c1d54b198aaa 0x2c7625689049637 0x1d5414a85d10889) (w 0x1e0428f4b1f8e02 0x2b943ab85cf0ed2 0xbbc58547578882 0xc8c2568b1e95cb))) (q (q (w 0x2c7e3b487749617 0x1df2590c9c109e9 0x1d5421e4af995f2 0x1dfe3cb877e9647) (w 0x2c962118a770871 0x2c9e20984b509b9 0x1362594c41909bd 0x2b643bc4b2b8962)) (q (w 0x2cb61bd853695b3 0x240a597c40509bd 0x1e5c3b94b31860a 0x2cce10a83508ee7) (w 0x195459ac5eb0505 0x13f259bc4390142 0xa0c0a485eb131e 0x27ac3d342898512))))) (q (q (q (q (w 0x263e58b84408f4f 0x18324f5c9150f45 0x27ac21f4b3992aa 0x241a59dc4230c1a) (w 0x2ce44814b3d93ee 0x86c026818e967f 0x2d062c08652831f 0x22d25a1c65311d5)) (q (w 0x29143a74b458846 0xdb422084f9148b 0x9fa5a3c4e30706 0x85c4da4b498142) (w 0x12b459e8b1c936b 0x2cf6245880a963b 0xeb25a5c0490a65 0x19ba396c7690e5a))) (q (q (w 0x181429b8b4d8bce 0x2bd64848af4969f 0x2d462ec85ed0501 0x14da5a9c5a10cd9) (w 0xf6c26f4b558c12 0x1a16342800496af 0x14ca5acc6050a5d 0x2d6e273854f0c12)) (q (w 0xd325aec065075d 0x1d5a5afc2bf060a 0x5b41424b618706 0x3ac0834b638bfa) (w 0x1ea43a286b70872 0x10fc3a787530f8a 0x170a075c42306da 0x138c28e474f8826)))) (q (q (q (w 0x2a4654882848ea7 0x142249ec4b71279 0x1d1c1d54b658b02 0x1c6638d87188e8f) (w 0x19b25b3c41f011d 0x138c28f4b69899a 0x10fa5b6c38316d7 0x18bc2568a4713ee)) (q (w 0x2dbe0fd865693ef 0x1aba5b8ca570cdd 0x12c0444b73963e 0x2c7c27c4089808e) (w 0x2bdc06685cd0d5e 0x2b5c1d540cd821e 0x1c06147798ef2 0x1ea43be4ad7801e))) (q (q (w 0xbdc17381dc8efb 0x2c7e273852c95ef 0x198a35dc71b0d75 0x18bc5234b758c5e) (w 0x18444e7833c948f 0x295a5bcc31716ef 0x2dee33a86710b52 0x18b414783050ce1)) (q (w 0x179c2844b7d8b96 0x19d25c0c65116ff 0x235a339c6730bbe 0x7e40b8467586da) (w 0x12c10e4b838066 0x63e0a1818e8097 0x16ca10ec1411705 0xd841cb45b38ae2)))))))) (q (q (q (q (q (q (q (w 0x13a61b284e8872f 0xdda219c3630865 0xd7c1bc437786be 0x6460a1819086f3) (w 0x5c22cac56f0b29 0x5040b741718282 0x5ce0a0817282df 0x1f0a4a4c1431291)) (q (w 0xaec13447c38be6 0xaee0a089b484d3 0x15f22bfc5670afd 0x4ec0c2457d8ace) (w 0xe361ac838c830b 0x167a0acc13902b1 0x15a42ce459f8ad2 0x13962b584e48b3b))) (q (q (w 0x5720adc13902b5 0x17e450c415d8272 0x28662fc8aa0936b 0x2e02550c53d16d9) (w 0x74c51f4b6d8bf2 0x7460ec81d0947f 0x2c52559c1151565 0x2c40664b158ad2)) (q (w 0x2cde2fd8b36819b 0x12144c5fb0511 0x19f400246838d06 0xa63478028800b) (w 0x24a33ec69f0125 0x1a8c049468f8d42 0x24e35280928d3f 0x72a350c6d90395)))) (q (q (q (w 0x1b7c0e546a38db6 0xac638382b08397 0xee2352c7310771 0x1cdc1dc46d98e66) (w 0x1b7e39c83b88db7 0x13921dcc73b0771 0x1e6c2e944e58eda 0x1cc63ce85d28e0f)) (q (w 0x18da2e9c79f0ba5 0x1f1435a46378f6a 0x19f63e2867c8d6b 0x1a3a158c7c50561) (w 0x1eec383468f8f76 0x1a763cb869c8e0f 0x1aba398c7a90e61 0x1da435c46af8ed2))) (q (q (w 0x1a7e3b4869e8d73 0x24a014c71b0051 0x1ec436240938e36 0x1a863d886a08d8b) (w 0x12352c7b10d49 0x1ecc35140058f66 0x1b663d986d88d47 0x1c7a35fc7a10d7d)) (q (w 0x1e443a0471b8f42 0x72e3c881ca8e3f 0x1a6236dc7910db5 0x1d7c39046998ebe) (w 0x1cce3af87428e43 0x1b7a341c75f0d05 0x1c3c34d46df8ebe 0x1b0e38786c28d37))))) (q (q (q (q (w 0x1a52365c70f0d95 0x1c3c37646958e1e 0x1c3e45180188ddb 0x621e1c3c30031) (w 0xd7c00c436386c6 0x1cde450801886bf 0x621aac3550031 0xd9400c436186c2)) (q (w 0xef61de801886cb 0x621e4c3c90031 0x225c00c47399096 0x1d0643c80188e77) (w 0x623a1c8ab0031 0x223c00c475f915e 0x1db644d80188ed3 0x623c8c8930031))) (q (q (w 0x1f7400c479790c6 0x663fe80188f37 0xf3200bc0170799 0x341e6479d9042) (w 0x4e00983cc801b 0x1c3a1e6c8370f39 0x51c274470f906e 0x9a60a2826889d3)) (q (w 0xd5239bc8350e6d 0x51c1b24355903e 0x139609f84e486cb 0x1cea39cc8130e71) (w 0x206c3a0473b905a 0x1d0e41f87428e83 0x1da23afc8430ebd 0x20c43b64769904a)))) (q (q (q (w 0x1e4641487908edb 0x1e6a3cbc8170f2d 0x1fcc00c479b8fa6 0x1e7629e8b468033) (w 0x13f23cfc151149d 0x26b413947a182a2 0x28323d8c1510f53 0x53c3d9c25f04ba)) (q (w 0x1ec23dac27904ea 0x229a3d8c9b70ee2 0x239c0068013002e 0x1f16187828e8f77) (w 0x1f3c3e9c705051d 0x18f412383028fbb 0x160432b86510b8a 0x16ea3fec55d0bf2))) (q (q (w 0x24e2410c5830832 0x269413a484b8646 0x21e612d88638c1e 0x1844447c9cf0675) (w 0x223c3074893862e 0x21aa44bc317111f 0x16842de489b8706 0x88c19548a18aae)) (q (w 0x228e31c8a050ce2 0x110c21583850cfd 0x129436f48ab887e 0xdb446c48af8956) (w 0x27464e888f8935b 0x1352527c54711b1 0x151c4344b478826 0x2e0e2a388d69703)))))) (q (q (q (q (q (w 0xc3c12d8aeb1271 0x2e1649a890695d7 0xb5447c89cf0c21 0x16140c48a56939f) (w 0x1684450866f0a5e 0x2e1e2ae84e70c0a 0xa025c4c2bf067d 0x7441328b8b806e)) (q (w 0x109c2128a0a83a3 0x2a5e54b83ae971b 0x26dc4b989df04e9 0x19540fa89b0971f) (w 0x5fc50641f58cae 0x18e4338417f82f2 0xdc0fd81709363 0x19542f582810506))) (q (q (w 0x7441414b918cae 0x8fc0ee41d184ca 0x124c4ec42498492 0x2e4e0be875293b3) (w 0x28325cac3231265 0x1ac40694a0d84c2 0x2e6605380ce972f 0x2e6e02d80550d09)) (q (w 0xa3a5cecb9901a6 0x5340bb86e304c2 0xa3a5cfc1ab0352 0x2e6c5cf4ba184c6) (w 0x1b4c3d54b9b9742 0x28421c4b9f8c2a 0x2e9630389b09747 0xa3a5d3c4bb0f75)))) (q (q (q (w 0x18f432a4ba98ba2 0xb840e5870a9757 0x2ebe0be851e975b 0x2e6a5d8cb9b0771) (w 0x1a0a5cdc7050dae 0x5c3a040a38146 0xa325d9c00d0026 0x11f44cb4bb58b96)) (q (w 0x2ee61b683ae976f 0x5ec1484bbb80ce 0x34009875e977b 0xc743324bbf91de) (w 0x2f0602a80d2863b 0x2f0e332893f0d4d 0x1d84382893f1265 0x193447449338ed6))) (q (q (w 0xb725e2c5670ada 0x98438342dd8e12 0x81c10586628e13 0x81c1058666978f) (w 0x2f2e152827e9793 0x2f3635287850afd 0xf4e2b381e707a6 0x79c5e6c5671799)) (q (w 0x8145da8bc6979f 0x1a843724bb5840e 0x1cf25e9c23917a3 0xc6c146473d8d4a) (w 0x2f5e0f3857e97ab 0x29c25eac26117a9 0x2b3a5ecc35906ae 0x8e25edc7af0d62))))) (q (q (q (q (w 0x15ac27b4bdd8406 0x15c410f8a0e97bf 0x45c5ed4be18286 0x45c5674be38c2a) (w 0x81c102829297cb 0x4ec09c81a697cf 0x2f2e0a48bca97d3 0x2fae10582050ea5)) (q (w 0x2fb633985a111c1 0x2fbe02d80b501a9 0x13dc5f8c7730f55 0x146a5f9c4e30c26) (w 0x3525fac3f107ea 0xbc44064bf780ce 0x1ac43d74bf985e6 0x184c5fec0d317f7))) (q (q (w 0x300633f86e897ff 0x170a601c3050519 0x138c27a4c058b42 0x302603381a6980f) (w 0x302e1ea83d709f9 0x303639a80a70cfd 0x303e14385eb0ca9 0x1e2a608c5fb05e6)) (q (w 0x304e2b38bd70dc6 0x30562b685690cc1 0x305e18586350cc9 0x13d260cc5cf09e9) (w 0x2fec30a4c1b87ae 0x303e2fd8c0e983b 0x194260fc5a10ce5 0x19c1d64c218aee)))) (q (q (q (w 0x2f7e2b38bde9847 0x30962bd81e30c99 0x1932613c30b0675 0xfbc2654a839506) (w 0x30a601d835e87df 0x30ae16283090675 0x3092616c40f075d 0x69a50ac57b142a)) (q (w 0x16240b84c2582fa 0x30c621a8798985f 0x1cea619c023034d 0x30d600680170026) (w 0x6aa61bc5a10ced 0xcf261cc15300b6 0x65c14843138626 0x30f6187833c9877))) (q (q (w 0x6a261fcc1d019d 0x2aac0d54c41973e 0x297c3d64c4381aa 0xbcc41f8b08988b) (w 0x181c2d085349613 0x6ac0508bca988f 0x240734bcb81aa 0x87610e817101f6)) (q (w 0x2f2a614c1411851 0x2f2e0c986b10dae 0x2eca624c7af0c29 0x52427e4bb3910a) (w 0x313612a87ee9897 0x313e2b3856b09e9 0x2812628c6350cc5 0x1dfc3d54c538b4e))))))) (q (q (q (q (q (q (w 0x315e2c4897c98ab 0x77262cc5fb05fa 0x2e645054c5b83a2 0x282e5f784731782) (w 0x317636f87890af9 0x2f8a62fc7950b39 0x16a45074be38a9a 0x309a630c963140a)) (q (w 0x8c43704c27858a 0x4c3b44c638456 0x319645c8017001a 0x27f626589fd075d) (w 0x1c44633c93f0cc9 0xcf44f781a898d3 0x31ae0bb830d13df 0xa4a636c5e70ced))) (q (q (w 0x31c61878c6f8e0a 0x2f2a639c7190675 0xcea5c4c7191712 0x305c4cb4bcb98d2) (w 0x316e5078c5a982f 0x1eec634c5870ca1 0x16a450284bb097a 0x181c31c8c5918b6)) (q (w 0x253c47888e71076 0x1aac38a833a98b7 0x31de1b689fc98eb 0xee43e786b11739) (w 0x305e118822b182e 0x2294472883908e6 0x31e60c98c5b11e6 0x1b4648e86d11761)))) (q (q (q (w 0x1f3c388871513b2 0x101c63c8b89067a 0x239441c8c7707a2 0x19c46a854b114a) (w 0x23cc25088870622 0x22ec0c982a518b6 0x3525c4cbe308fe 0x24fc3334bb1956a)) (q (w 0xcf44c1866698b7 0x31e631e865898ef 0x1ea63bc31718ed 0x2a6c14746978d2e) (w 0xeba54dc91d127e 0x24245bd49e793ce 0x2b6656c81a898f7 0x103c356872b075d))) (q (q (w 0x24245b84c7d81a6 0xeaa5b8c24b0482 0xbcc4ac4c7f86da 0x23cc23f88f1129e) (w 0x69a640cb8917c6 0x138c0be84f9151a 0x32162508c809907 0x18b41918bc301a5)) (q (w 0x16725e1c0670caa 0x1ec33486990f26 0x10c0be81770b96 0x24fc084867b051e) (w 0x34c35386b5123a 0x10e20784070646 0x253c1798c851785 0x2f8c640847f11e2))))) (q (q (q (q (w 0xfcc28f46999712 0x5f4271853f1726 0x167c0a68a789713 0x2e4c0d38261063e) (w 0x275c36982910526 0x5f435386ad123a 0x34c48f867a94f3 0x14b410f81dc9787)) (q (w 0x16242f3863d0a66 0x2f0a640c6570caa 0xc141a54c8582fa 0x32265038924990f) (w 0x45c34c4c8b8cf6 0x323648f8ba08d33 0x1cd41dc867f173a 0x323e25088f4973b))) (q (q (w 0x194a648c5a50a69 0x324e0ee8a0f0b12 0x3256227804f018d 0xcf42cb82290b85) (w 0x1aac49f87150cce 0x10142aa8a0b0d4e 0x12844fe840b080e 0x2e645f7867e9417)) (q (w 0x4c6144c979782 0x326e06384549933 0x168433685e70a5d 0x179c2964c9d8aaa) (w 0x32742d081af0cda 0x1c143c14c9d8aaa 0x296652c833a993f 0x328624e84930dbd)))) (q (q (q (w 0x1cd2635c22b18d5 0x34a651c49d0926 0x318a646c67f191a 0x1c945cd893f18a2) (w 0x16741c68a710e5e 0x328c1dc87930e36 0x1274188854b1942 0xfbc08444938926)) (q (w 0x1a9c35586b50ec6 0x2e5c3bb43ef81a6 0xc3c2c94763989e 0x2e6e17f8c0e972f) (w 0x4fc5f48a8d09f1 0x5340d54a8d8272 0x1c7439086a318c6 0x2eec1d58407071a))) (q (q (w 0x34c35686d30e56 0x152c1b68a8d060e 0x1c860bd817702fa 0x238446e883118c1) (w 0x305a5f4c603193a 0x11f424989fd080e 0x305e2a5836d151a 0x1c4438a84070da1)) (q (w 0x305c249833d13fa 0xdb4546847308fa 0x5c5df44938a96 0x26bc1c7863b0da3) (w 0x26ec47788431902 0x23bc3684a8d85fe 0x238c2aa8a8c8da3 0x2fa424988f5101e)))))) (q (q (q (q (q (w 0x120430185f708fe 0x1c840bd817702fa 0x65427c4a8d972e 0x1c9c38c8771067a) (w 0x2a341ae8bd90e5e 0x152c1b68b970e42 0x1c862a5836d0ec6 0x23645d2847f11ad)) (q (w 0x1d8e2c983050622 0x132c1f98c5b0ec1 0x2e74651840713fe 0x11cc1b78369191a) (w 0x225441588d11416 0xcf23b0c3110d32 0x1d840ce8a0b9596 0x233c64e88d90622))) (q (q (w 0x1c843b1817d02f6 0x2222390c6990c06 0x1d8e5d2876188fe 0x1d8e3b183050b25) (w 0x1d8e3b18bc31115 0x320431d838f1765 0x222417f89af1376 0x206c30185f708fe)) (q (w 0x2a364408555110a 0x12043fc876302fa 0x1c8603386990e42 0x27f23b1c7cf0ccd) (w 0x1dc462740438086 0x12045ef8bac9597 0x6740ca82ab08fe 0x41c19e833b0462)))) (q (q (q (w 0x1aac3b886b50e2a 0xc3c06986a90d4e 0x9ac5cb813b02ee 0xaac5db419d8922) (w 0xcf419d84730462 0x5dc35a8715020e 0x34c2c986a70d56 0x20ac44a830f07de)) (q (w 0x676248819d11a2 0xebc1f48a791519 0x34c356872b0756 0x1fe42a588831032) (w 0xbfc4dd43ef8902 0xfbc248804294f3 0x67443f8a370a96 0x10e03386990e42))) (q (q (w 0x138c0be8ad90a3d 0x1abc065419d8a7e 0x2aac06940cb8e06 0x164a390c1a907df) (w 0xc442498a8d82fa 0x124c0bd85928927 0x92c12081dc8927 0x15d433688ee9557)) (q (w 0x5140a0828095b3 0x2a3654688e2973b 0x1f9256cc57115b1 0x1cac0968bbb081e) (w 0x34c0be86ad100a 0x120455583531786 0x11fc4754bb780ce 0x2edc2ba856f0ca6))))) (q (q (q (q (w 0x32144674bb7973a 0x19c0c981d1176e 0x12046428804976f 0x2ede5db82f100ce) (w 0x5f45dfc47f11c1 0x31644844be98b26 0xc145f48a8d182f 0x2fa2546caab0696)) (q (w 0x23bc3378653060a 0x2a342ba85710ade 0x2a360c981d1173a 0x2fe25f4c5eb0509) (w 0x19c2408a8d08fe 0x10c14c86230aaa 0x2edc34c86030bee 0x17dc31185390aaa))) (q (q (w 0x1a6402182990c06 0x2a3609683528087 0xd4a5dbc71d0719 0x9543f44c5b84aa) (w 0x10e08b804298c3 0x3236388891d051d 0x2a6a3dcc7b9067d 0x87c5114a9b8622)) (q (w 0x13a2652c5330a5a 0x5f44f744e98ae6 0x2e2e5c58282994f 0x1982654c17d0349) (w 0xa643124cab8c5e 0x118c4b0807a995b 0x12fc20784070816 0x4241bd83fd075a)))) (q (q (q (w 0x32742d084910a6a 0x5ec35a872b116a 0x1ab40ba817d02ee 0xc3c06985930d4e) (w 0x4a445b888d0986 0x2932084c5ff00ce 0x16a433749618b4e 0x152c084887a995f)) (q (w 0x42602186991166 0x19c094817d172d 0x1a642aa88b510f6 0x124a084c0430212) (w 0x22dc4468c6b0622 0x22cc2a580670252 0x10c43d8109117e 0x124e2508c768213))) (q (q (w 0xa02635c5ff0c41 0x17943298b8b185e 0x1bec0d34c2f8bbe 0x32c622e862498ef) (w 0x11fc45e82f3185e 0x10c2fb81930986 0x42634c81090532 0x30b234cc7230719)) (q (w 0x8bc1894c2d80c6 0x4ec09e82908627 0xdac2bc84f49967 0x32de2e887c4996b) (w 0x32e6203849f0995 0x8da65dcbf50995 0x6440de4bd197a2 0xc340c0828c997b))))))))) (q (q (q (q (q (q (q (q (w 0x33060c18290997f 0x146a661c6e10d06 0x32ec662c3ed07d2 0x234015808a9977) (w 0x331e119833e8057 0x562664c4bb089d 0x27343064ccb83d6 0xe561ca852e999b)) (q (w 0x333e2ff865d0a5a 0xe5a668c2cf0c99 0x148e2918cd387fe 0x1f1a66ac40f0995) (w 0x7541974cd78e0e 0x1504306432d865a 0x33662c08650865f 0x337631d8cdb8bf2))) (q (q (w 0x183266fc5b90ca1 0x1f343314ce18f4a 0x16845b84ce3944e 0x11c5a54ce58c0a) (w 0x339e1c189fe9697 0x25f2674c57709e9 0x16a457b834b0b6a 0x162432b45b5957a)) (q (w 0x114c1fe839699d7 0x10be301842f08aa 0xd32676c55b0c51 0x214a677cae51212) (w 0xbe43fa4cf18a82 0x2c5e58b88fa99e7 0x33d62c2816b0a05 0x33de29681af0a5d)))) (q (q (q (w 0x140a67cc7a30c19 0x139c3404cfb89ce 0x305c2da4cfd8aa2 0x34062fa8af099ff) (w 0x139c67b4d038bfe 0x188a682c6010aa2 0x2f32683c6010aa2 0x11743144d0983d6)) (q (w 0x110c4b5851a9a17 0x16044a88af09a1b 0x17fc4d849518bea 0x2be657c866295e3) (w 0x198a590cb210871 0x2832687c62f12ae 0xa4c1478ba10302 0x4ec09e828c941b))) (q (q (w 0x344e03187da9a23 0xd64202841f0752 0x344c0694d1586ae 0x136c689c10d025e) (w 0x184268acd151a2f 0x2fc430649eb93d6 0xd6c05b89d29a33 0x13ec44a4d1b86ae)) (q (w 0x195c0a485770b02 0x34761ae8357181e 0xaea4c5c2971315 0x347e1a9834d0572) (w 0x184690c11301a5 0x349612a87db1a47 0x22b448284911a29 0x227c40f81f91212))))) (q (q (q (q (w 0x29c444a41f9927e 0xa3c12c82870bfa 0xc140fc835706b2 0x262c4248d25069e) (w 0x11fc448813101fa 0x1fec1788d1d1152 0x297c21c80a10162 0x1c1435889730ee2)) (q (w 0x1ebc3d287a30f5a 0x21841ab835b0c22 0x24743d141f99a36 0xa3c68ec6111a2b) (w 0x17d427385f09a4b 0x34a612d82749a4f 0x11ac695c0c708a5 0x22a2696c60308da))) (q (q (w 0x244415f82cf0caa 0x2dc21c874d0d22 0x34be1ab835b0c3a 0x34bc22980991a59) (w 0x180c235846d08de 0x116c24088909a5f 0x10c404c87fb08a6 0x180c235846d08de)) (q (w 0x225427388989a63 0x1cac1d58bd90a8a 0x19c05b84390e92 0xd6c1ac861d0be2) (w 0x34c4695860306ae 0x34bc43b829d1092 0x11b4237826b04d2 0x34b230ec60308d6)))) (q (q (q (w 0x11fc4544d2b9a62 0x12043fd89af1a5b 0x2184695845b1122 0x23f230ec46f0c3a) (w 0x349c68282690b4a 0x1ab43958a71112a 0x45c22c80d3072e 0x207c1ac80df018e)) (q (w 0x11bc1e28357113e 0x1874301846b08da 0xd54033845b1122 0x12043fd42699a62) (w 0x116c448826911fb 0x349e04c80c684d3 0x11b4301846b08a6 0x1aec19181069a5f))) (q (q (w 0x34c649284a10f9e 0x1f6a134c2691a5d 0x14c03181c1049e 0x34c35586b69a67) (w 0xc8c2508117020e 0xe5c2ac81af1a66 0x116c4488d2708b2 0x11ac23683c501ae)) (q (w 0x9a4424861d0c06 0xbfc48041af9a5e 0x2a5469888611152 0x12043fd80dd06aa) (w 0x212430e80d70252 0x6be0d7887704d2 0x6bc448845b1a5d 0xf1464e8396835f)))))) (q (q (q (q (q (w 0x6bc456860308d6 0x6be695845b1122 0x180c0d78d2708b1 0x21820d7c46b08da) (w 0x195414c82bf1222 0x23fa134c5f312f6 0x21241aa82ff0536 0x2dc03380dd10c2)) (q (w 0x33c06987fb0142 0x9a443b81290902 0x11bc22e847f1152 0x11043ac86910d62) (w 0x130c446835906b6 0x11b612d87c484d3 0x33a30ec0af019d 0x19c42446b78252))) (q (q (w 0xea247fc29b01a6 0x19c695c4db080a 0xa6c47f8849021a 0x136a697c35706b2) (w 0xd646954d31880a 0x32421c4d2b86ae 0x25cc1ab810d1a56 0x11043aa872b0ea2)) (q (w 0x21da695c35906b6 0xa1417882590f8a 0x3741aa81631202 0x212406780b10ff6) (w 0x188a699c5f700ce 0xd5c1ac83ab0a72 0x34cc0508aae9a6b 0x17dc6978d2b1a6a)))) (q (q (q (w 0x1d64358870508d6 0xd6c22087550e56 0x10e2695c89106b2 0x34ac4308d33816e) (w 0x11043a8897304d2 0x22341ab835b06b2 0x1264188893484d3 0x22645d788489a57)) (q (w 0xd6429c85550ac2 0x110269ac77f06ba 0x9a269bc35b06b2 0x4540834269835e) (w 0x12b422287590d76 0xc4406b835b06b2 0xd6c05884389a73 0x3045684d3b86ae))) (q (q (w 0xc8c49c88610532 0x34ec3fd80dd06aa 0x1d643a8870512e6 0x22b469c88771a6e) (w 0x9a42ea85e50bfe 0x9d206ec1af111a 0x16a433941af937a 0x26f648a8cf884d3)) (q (w 0x19542fc85471129 0x1e944888613057e 0x10e43a689730d22 0x2b461ab835b016e) (w 0x229269dc4411119 0x34fe06e8d3d83f2 0xb041388c1309f5 0xcf419d820503c6))))) (q (q (q (q (w 0x10e4187811b15ba 0x1c6438289730ee2 0x218430887af0f4a 0xd6c2fc85fb112a) (w 0xecc1ae8357103a 0x151c27a4add9152 0xd5c2bb8581112a 0x18443d2877106ba)) (q (w 0x22a42378add0ca2 0x1ebc38c88f695bb 0x11bc32a82bf0c22 0x35060b2828691ef) (w 0x136a47bc8f71151 0x4643ed8d43883e 0x224423588f7021a 0x11bc56848f795ba))) (q (q (w 0x22a447b85fb10c2 0x34fc43b80dd114a 0x1a8c041869691ef 0x2f9c069810505a6) (w 0x1ac435d833b1856 0x2ddc3d787190e0a 0x227440e83b50c22 0x35c08a830f0006)) (q (w 0x34fc43b88f70007 0x1fea041c0dd114a 0x11fc44840dd8916 0x23de3028c368d2f) (w 0x184256ec60516a5 0xab43844b538f5e 0x304a156c35d06b6 0x2844e9470983c6)))) (q (q (q (w 0x30de62283aa9827 0x169c69fc4b90ce5 0x5c00683549a8b 0x183a6a4c4131a8f) (w 0x17e45a04d4b8a92 0x3926a6c8951683 0x13e26a7c2b505e2 0x2fc62a4861317e2)) (q (w 0x1eb43084d519092 0x355662286129aa7 0xd5c1ac854d0755 0x35660fd816e9aaf) (w 0x2eba6adc2f90cad 0x19526aec35d06b2 0x10646a44d5f85f2 0x347e68f827e9a93))) (q (q (w 0x347c15a82f101c5 0xa5c13f4d1f913e 0x35546ab4d6182ca 0x355e42480670a9a) (w 0x355a4dec9bd0881 0xbcc13f8d63852e 0xd540b18d509acb 0x359e0a4835d06ae)) (q (w 0x26c14182971aa1 0xd741ab88951ace 0x35460a482f30bf6 0x35946a88d611aad) (w 0x5946ab4d5185e6 0xd741ab8bf09aaf 0x347c09880dc97e3 0x212414b847f1122))))))) (q (q (q (q (q (q (w 0x5246ab889517e2 0x3766a888a90106 0x155c0ba8b6b1131 0x94414b81c30372) (w 0x2f641d5884900a6 0x1e8c3d689d714be 0xd5c1ac85470c26 0x9940734b6b912a)) (q (w 0x17f46a7828717e3 0x353e04180dd16d6 0x353c04d8d630509 0x304c06e8b6b0bfa) (w 0x218206ec35706b6 0x194a06ec0dd1a36 0x2dae2fc863905ee 0x2daa609c305051d))) (q (q (w 0xc43b4b6b8b1e 0x354638287c49a9f 0x3746a74d578f5e 0xab43844d4f9152) (w 0x1c643b8833b09f6 0x18445bb87af0f4a 0xecc1ae8357103a 0x77444a82030e13)) (q (w 0x57c187811502ca 0xa0c14382a50292 0x227c40f82ff01b6 0x25432288770c16) (w 0x274a06dc5fb0136 0x274e1ab835b0162 0x4123e9c7d30eb1 0x2ddc10487af0d76)))) (q (q (q (w 0x59444a87090c22 0xa0c14382a50292 0x35c071830f056a 0x47c04d80950c16) (w 0x17ec06d88770ff6 0x353c32280dd0106 0x8266ab861081b7 0x36c430870984b6)) (q (w 0xa9206dc0dd10ee 0x2fc4141828702c6 0x28405887fb05fe 0x1e942fd89730872) (w 0xd6c68d861110c2 0x374041860b06ae 0x36e06d83551a9e 0x2ed415681e31759))) (q (q (w 0xd5c50f40dd8676 0x18b43cc416386ba 0xafc32a835d06b6 0x1d343a286911222) (w 0xd5c1ad80b70872 0x39a156c25b0be6 0x17cc04186550c7a 0x20c49480db114a)) (q (w 0x287e14c8b8a9253 0x1dda5d6c41509b9 0x353e13b8bf18d22 0x2aba6abc0b7155d) (w 0x26ec00b4d638162 0x223422d8453096a 0x26404e889f1a72 0x1f3c35d81069a73))))) (q (q (q (q (w 0x224445684a10cca 0xc4469c88910236 0xa0a69cc8ad01ae 0x1c1c37e4d658532) (w 0x96c1ae835b1272 0x35944308d678646 0x18e44568d3910ee 0x17cc54c85df0c5a)) (q (w 0x38a04ac09b012a 0x1ae437b409b85f2 0xc3c08a8911020e 0x124407182ff10c2) (w 0x26404e80d708a6 0x27630182b5057e 0xbfc071c2ad10c1 0x27422d889111fa))) (q (q (w 0xbfc29587fa813b 0x1d64348891110c2 0x223415f83591a6e 0x26c43b409d813a) (w 0x24a404a82b5013a 0x25606d88a50106 0x212204dcc6b1159 0x15146ae409d9aba)) (q (w 0x1c1c12d8860855b 0x23f6646833a8a57 0x24a604a86971151 0x19c204ec5610139) (w 0xcf2646c2bd0572 0x227c6a44d39846a 0x24e26b4c4d51a93 0x12dc446830f13e2)))) (q (q (q (w 0x35ae248835b06b2 0x22b43178cd71421 0xd741ad84911ad6 0x297c5384cd784b6) (w 0x35be6ae8d6d8f02 0x15842ad8849112a 0x1c1a6b8c35706b2 0xa642954d7384b6)) (q (w 0x1dfc3e58a1110ee 0x18bc1ae835b0ef6 0x218466b88768a57 0x3574424829b053a) (w 0x21da295c4910a56 0x284443080a11a3e 0x25cc3e6825b0872 0x10f43a88a270e0e))) (q (q (w 0x18a422d84cf111a 0xd6c1ac8d710a56 0x1244317835d06ae 0x96c51385d28a57) (w 0x17dc4468861147a 0xd6458c8afb08b6 0x23fa3e5c35d06b6 0x96c1d588610192)) (q (w 0x25cc383872b0872 0x1d643a887550d62 0xd6422d888d087a 0x18bc1ae835706b6) (w 0xa740b188489ae3 0x335c3cc88770ede 0x17d4430889504b6 0x1f2c6b886210bee)))))) (q (q (q (q (q (w 0x14ac44c86010aaa 0x18bc1ae835b0922 0x122c68b87fa8a57 0x223422087590d62) (w 0x1f2e1ad835908b6 0x180468bc5550c41 0x14ac3e584d49ae3 0x2a14424452b9a92)) (q (w 0x27e62a889f88f97 0x14aa542c45b1a75 0x24a406d88a50106 0x2a12295c0951152) (w 0x1112542c35b06b2 0x359a69dc35b06b2 0x180c4464d678c5e 0x35d65428d3b0c42))) (q (q (w 0x133c21c80a11a3d 0x284443b82990c52 0x1d4451389730f9a 0x359c43085f71aea) (w 0x14e41ab835b0922 0x347e09884da899f 0x35d66a4848b0ff6 0xd741ad825b0ba5)) (q (w 0x35d443b4d778c5e 0x35d651387cd1422 0x1d6435884cf1a5d 0x35dc43087550e56) (w 0x12b44464d79944e 0x14e46bc862908b6 0x35a26bac4cf1aea 0x14ac6ba8a85099e)))) (q (q (q (w 0x24a404180951152 0x24f2041c0db114a 0x256c69b40959a4e 0x176c05b8095111a) (w 0x17fc1ab835b0c42 0x22944948083115a 0x2dc4ad409581b6 0xd6c22d888d1a6e)) (q (w 0x5446a744cf86ae 0x1584424416382c6 0x156c44a81630a57 0x133c04a8539016e) (w 0x2294494886104b6 0x35bc44c409581b6 0x266414d88490aaa 0x14e42fb835706b2))) (q (q (w 0xd6c1ac8b0e927b 0x155404e88989a9f 0x14e449e888d1a9e 0x110448b8bd8813b) (w 0x272422d8849111a 0xd6c1ac809d0c42 0x34a04ec5f70bfe 0x353e358893d822a)) (q (w 0x1d6443b8d6980ce 0x188c54288490532 0x17dc2ff86211392 0x22645878d5c950b) (w 0x14e42af85511092 0x2a161ad8359150a 0x116c6b7c55b0c41 0x27444a8a85111a))))) (q (q (q (q (w 0x22b42ff80950bee 0x36c45289290106 0x2562aa88988107 0x13e227804f08a5) (w 0x135420c84130025 0x357404a409d913e 0xeac392809593ae 0x14e41ab835900ce)) (q (w 0x10c44840db8a56 0x58a021c43b08b6 0x10c430825b016e 0x46c19e4043912a) (w 0x38a494c30f0a57 0xab2071c6031392 0x212403385450ef2 0x1de61ab835901c6))) (q (q (w 0x1a5a542c2cf1221 0x27434b4d5d88b6 0x3574301804f085a 0x1c0a04ec7791152) (w 0x41e18781070d72 0x5f42488abb022a 0x4a408387c49aeb 0x124412d8cd71122)) (q (w 0xa6c6ae8626820f 0x180c08388610bee 0x27406b8d751092 0x2dc29f8162813b) (w 0x96c31085f5112a 0xa7414c884910c2 0x21dc6ae86030c52 0x180c310409d813a)))) (q (q (q (w 0x22a2083c5f301af 0x36c041809d0ef2 0x58e4dd8376813b 0x1fec0c68681143a) (w 0x12045ad84e70b02 0x38c424854b112a 0xe4c003889f103e 0x180c310845b1122)) (q (w 0x357431040e38be6 0x21242a588950bea 0x38c45486030316 0x180c22d8620831b) (w 0x14cc2ec86970c4f 0x180c07188a9031a 0x176406b40e38726 0x6364e4886081af))) (q (q (w 0x22b43018117152a 0x10c424818b188e 0x2244273839301ae 0x189a06bc5d90c4e) (w 0x13422d84550bb6 0x1de630183930a66 0x180c22a85db0c41 0x52452188a888ab)) (q (w 0x1cbc36b81a708fe 0x10c03385f50756 0x5d41ab835908aa 0x1de444886030a66) (w 0x14cc026818b1092 0x22641c980e301ae 0x180c04180db013a 0x16bc098832a8087)))))))) (q (q (q (q (q (q (q (w 0x11bc336867109b2 0x3c64680e701c2 0x25ba04ec6010106 0x11ac07382bd0572) (w 0x20c04e8601001e 0x35e3008c9c813b 0x2c8a06dc09d1122 0x38e1ad83591a6a)) (q (w 0x38c63585f31a59 0x27444880db0922 0x250204ec043111a 0x22a46bb80db944e) (w 0x18842fb85f310c2 0xd6404e88ad0aaa 0x2763008043111a 0x38e23f84cf1121))) (q (q (w 0x17dc2f988611152 0x12445088876857b 0x5c222acd2f0532 0xa1454885590aa2) (w 0x96405084550c46 0x1c1c39587cd0872 0x1d5451386b112e6 0xd6c69b87590ea2)) (q (w 0xaf4300835d06ae 0x1a5c07188610c5e 0x130c22e40e3911a 0x49420883a888ab) (w 0x359447f88770192 0xbfc38f85eb166e 0x123c3fd875d135e 0x218421c80a10162)))) (q (q (q (w 0xd6c1da8359099e 0x22a41db83b306ae 0x1d444b987590d62 0x224469b87550e56) (w 0x223415e80e308aa 0xd5c1ad8d3281c7 0x38e00380e2857b 0xa6447f811510ed)) (q (w 0xd6c22087590d62 0x15643e543b386b2 0xd5c1d986230a72 0x1d5439585f70c02) (w 0xece1ac835b0882 0x168466743b5911a 0x333a22ac5d9076f 0x34d42d0866f0bce))) (q (q (w 0x1d54382828f060a 0x218412d84410eb2 0xd6407188ad076a 0x274300888d06b6) (w 0x225204ec0430106 0xa140a481650f3a 0x2842b086230bca 0x17dc1ab835b0872)) (q (w 0x1dfc15688490536 0x25cc15e88610eaa 0x140a071cd370ea2 0x38c44c43b584fa) (w 0x1a5e03180d2899f 0x3592267c4cf1119 0x10c267471f8bee 0x5f43444043813a))))) (q (q (q (q (w 0x133e2e58d24813b 0x39631e846f01c9 0x184a344c5e91371 0x6dc14347798a9a) (w 0xafc4dd41b78506 0x18f423780e68f97 0x2b44430446f801e 0x11be23789af103f)) (q (w 0xad432a85fb103d 0x11bc00780e501c2 0x20e0418043114a 0x227440e80dd0679) (w 0x17a402740dd8622 0x2d5c32b40e58bbe 0x207e08f833a88df 0x229404180031151))) (q (q (w 0x1abc6a940038086 0x21da4b7c0d30107 0xe02180031a7a 0x10e09882f101ed) (w 0xc3c4dcc1150675 0x3dc568c2bf1523 0x1ebc38c86b11a26 0xd6c5d180030c22)) (q (w 0x18443d2897306ae 0x2c8c4e987fa9647 0x218402187fa93a7 0x10e415e80a10162) (w 0x1712021c35706b6 0x7e443b4b2384a2 0xbcc4c541f993a6 0x2d5e0b2828493a7)))) (q (q (q (w 0x1a5a623c0131a91 0x4c6a34c9d8d62 0x6ec10d83509a4b 0x160463c4d2f847a) (w 0x104c44f8c469a67 0x349644f8d24988f 0x141a69ac7050cf5 0x12c44ee4d3789ce)) (q (w 0x6be0d784389a8f 0x34926a4c35706b6 0x11c26a9c4b1096a 0x19ca6aec4b30c7e) (w 0x212a6b2c3f907f6 0x158431449f193e2 0x180c2b086209aeb 0x96c3e98d3a9af3))) (q (q (w 0x26646bc829e9af7 0x22b41888d7b111a 0x229413583331ad6 0x32a6b5c49103f2) (w 0xa74424893900c2 0x35ec44640cb9332 0x2562065c4910196 0xc8c45689e10692)) (q (w 0x1f6c3fd80af0196 0x35ac43b81330262 0x17cc26a84df021a 0x10a065c1f9114a) (w 0x223469d875112e6 0x12446b388ad096e 0x335c43b88a90006 0x10e06588a909aa)))))) (q (q (q (q (q (w 0xa644cc89e10981 0x32e1df83bb0bee 0xd646b18d130ff5 0x1d6435884df021a) (w 0x14e404a44c19a76 0x25435388fe812b 0x188414d81151092 0x130444686031332)) (q (w 0x12442fb80cb10ee 0x32e03980f8812b 0x13062aa82ad1131 0x10c430809509a9) (w 0x19a2021c1f9114a 0x135424880958646 0x22b431787310f92 0x293412d85970b42))) (q (q (w 0x17cc2fa88611152 0x18042aa86210bee 0x1cc61ae835b113e 0x12cc47fc9f11159) (w 0x27c6248835b06b2 0x27c469284b911fd 0x2234248835b06b2 0xc4404d48ff9aa6)) (q (w 0x1c143bf82930982 0x5f469d87590eaa 0xa6c14c884910ee 0x223447f88610bee) (w 0x226426a84911aa6 0x7e445280430e62 0x223458588ac8137 0x21842fb899913c2)))) (q (q (q (w 0x1dec3bf8771146a 0x225442482ad02fa 0x26c314855b0ac2 0xd5c1ac87311132) (w 0x10c0fc88a506ba 0x1fec68984d88087 0xea439786b10916 0xd641ab8043080a)) (q (w 0x10b4027409b80ce 0x175c2ed8470855b 0x311c31d8cde8e63 0x22a42f980430c42) (w 0x26e0fc88a50136 0x23fe0018471188d 0x10c04d85df0bc6 0x180426086208137))) (q (q (w 0x1dfc149817d1132 0x11143ac87550e0a 0x218445685f70646 0x223469289f10966) (w 0x26c2488d5307f2 0x7e4452835b06b2 0x27c4430409b8086 0x2234222cd750536)) (q (w 0x1cc431044c19aa6 0x7e445280030ac2 0x21240fc88a50982 0xe0218c470136) (w 0x178c2ef88ff0085 0x111469244c18006 0x180c44684c107f2 0x229404d88490006))))) (q (q (q (q (w 0x10c20c804303f2 0x38c1d988988007 0x1d444b982bd10c2 0x10e1ac835b0882) (w 0x2294001845b111a 0x1c143b1400383f2 0x38e4b386668137 0x23a0fcc6391681)) (q (w 0x3421d9c41d00e6 0x2dc15e8445954a 0x17dc14c86228983 0x2f646a688a88e63) (w 0x1e643958d770c5a 0x1d143a4874b057e 0x96c05b82bd1a92 0x26523b1c35d06b6))) (q (q (w 0x11fc454889985fe 0x1fec3b188610212 0xc44880430902 0x18e417f8b408ec7) (w 0x1fec02181091a5a 0x23fe00188910902 0x22b447f84c110c1 0x632260c0670ec6)) (q (w 0xd4a15ec561057a 0x4340948877053a 0x244405b82bf01aa 0x94c3a686910d62) (w 0x1cac1d4840f0fb6 0x223430182bd0e92 0x22441ac83570086 0x63426088490006)))) (q (q (q (w 0x180c26088490ac2 0x27220c6c043111a 0x2aec43b47638ac2 0x70c0de829d02ea) (w 0x1d8c4308a7d0292 0x14c03187db04a6 0x1d343828691031a 0x13044248561057a)) (q (w 0x10e021888d0c06 0x6360218d1b1149 0x22b215ec0431a79 0x1fec06e82ff12c6) (w 0x1c64382893f0902 0x18443d787a50f46 0x224423f88a90252 0x218402188a50006))) (q (q (w 0xaf443b4003831a 0x96c22b40038006 0x227440e8bd08087 0x6362d585bc81bb) (w 0x170a15ec1930ac5 0xe5c22744c18b4e 0x1fee08d833a8fb7 0x114a40ec5470c19)) (q (w 0x24544f94453885a 0x26f244ec6110f46 0x141247fc35b06b2 0x17e44bb49678b0a) (w 0x17e431c8cd892ef 0x27ce61084f493e3 0x188a51ac26f0e0d 0x11543114b0b8be6))))))) (q (q (q (q (q (q (w 0x2f462aa8b0a88ab 0x314a5ecc4b70cd9 0x150428d4c218972 0x314e17f8286988f) (w 0x258266bc0b7019d 0xa424b0c3bb0826 0x9941404cd9926e 0x8ec4c44cdf82ca)) (q (w 0x169411e85bc9313 0x14b2689c657143a 0x182451c4d1b8c0a 0xeaa692c52f0a62) (w 0x34b65508383032e 0x34f62d086050a69 0x352618d8321132d 0x19444ca863d1441))) (q (q (w 0x16042968503043e 0x18042f984e715fa 0x26bc42f4a218aaa 0x353605880b70ff2) (w 0x7dc6a9c03b02dd 0x19442f385030d02 0x1fe26b3c581132a 0x2f43424d6b85fe)) (q (w 0x10b46a34d778156 0x35e649b828e9a8f 0x7726bdc915123a 0x195432881fd0566) (w 0x1876087861c9afb 0x35fe01b802d0371 0x33223d9c7b304e9 0x1422664c607085a)))) (q (q (q (w 0x2ef40ad45918b22 0x1b8436e86830d7e 0xa4402284409b03 0x1ebc3d18705122a) (w 0xe0c06d87029b07 0x1804420882f13da 0x361609e813b0bfe 0x361e3818a27120d)) (q (w 0x16844174d899272 0x36364cc88269b17 0x110a3cec4230f39 0x363e1c18aa112d6) (w 0x364609d8559105e 0x363a6c9c5550e61 0x31d40674d958942 0x2c3e587851e98eb))) (q (q (w 0x365e0338383121d 0x4fc09d83830a3d 0x366e1b684f89b33 0x14726cec3170675) (w 0x35262ac60f18aa 0x33a5fdc61117f6 0xafc63a40838106 0x368603080d49b3f)) (q (w 0x20426d1c58712f9 0x160467d4da58a9a 0x20ac41781651b4f 0x14e42fd85470a82) (w 0x12dc4d84da59b4a 0x247467c4da98c0e 0x1c043bf851c99f3 0x184c68a82909b57))))) (q (q (q (q (w 0x36be09e813b1b5b 0x36ba6d8c41f09bd 0x177c4cf4da59b4a 0x369441c85fb0e62) (w 0x188c6c288229b67 0x26544154d859332 0x361414d88110a96 0x17ec29c8db31032)) (q (w 0x20aa6dacda51072 0x15142a5882f1b4e 0xa6c4088db504fa 0x14e46d988191b0a) (w 0x369e6d288390bf6 0x26bc3f8811f14fd 0x1abc4f688410c72 0x69c36686d5123a))) (q (q (w 0x369c09c813d0276 0x20646c2829b1022 0x369441c85fb1b66 0x361414d881100ce) (w 0x20e42fd8db31032 0x27a436646d59b4a 0x4ec03381a70fe3 0x29fe6d38139027a)) (q (w 0x2a841c180db0f01 0x2664415882f1046 0x204414d855f0ab2 0x369441c86d514fe) (w 0x20ba06dc5fb0276 0x17fc30088411b2a 0x1c1460146d58276 0x2a84420878315e2)))) (q (q (q (w 0x364441784910932 0x4ec36a86230ab2 0x157c68546d5827a 0x17ec21d86d51056) (w 0x1b5606d88270536 0x180c53fc5610c45 0xa6c2fd86d51046 0x2826504843e8dab)) (q (w 0x1a326c2c1651485 0xe0c6cc8781144e 0x2104411882f0a8a 0x188c2ff86030c02) (w 0x36460b58a188d1b 0x4a409d8067172d 0x204434682991032 0x17ec06d88270daa))) (q (q (w 0x15546cc882e8d1b 0x1a3429c87010efe 0x365609e813b0522 0x209c6ccc55b0211) (w 0x1a3436a881101b6 0x347465940db9b2a 0x2af206dc0db1072 0x1b562d0868d8c0a)) (q (w 0x344668e830f1a21 0x27a26cac5550c4d 0x30226d2c13d0276 0x188429c8da50d9a) (w 0x17dc09c813b08b6 0x302614d88110c06 0x20f26d2c4910ce5 0x302441380db08fe)))))) (q (q (q (q (q (w 0x30261ef8376904f 0x20426d3c45b13c1 0x17dc31185611b32 0x363441386030876) (w 0x1102413c5f7104e 0x108c3834d8d8ea2 0x18bc09fc13f027a 0xa4437e80db107a)) (q (w 0x4f409d88271046 0xe0c6c5866c81b7 0x4fc24884410c5a 0x21042ff89070846) (w 0x1c0c51386fd01b6 0x4ec41388230522 0x344441c40db827a 0x337c0ee413b81b6))) (q (q (w 0x140c0c48585150e 0x139c14b81650376 0x20ac40882510bfa 0x4dc29c85470a9a) (w 0x206406d88391066 0x36c41c8daf0276 0x4ee0c48c90826f 0x4f629883f71a49)) (q (w 0xa5c2fe82e319bd 0x204608e80d4827f 0x150406d8daf1071 0x4dc41780db1072) (w 0x4de2a1860c81b7 0x2a1a40cc7050521 0x208e6778ae515ea 0x28e2413c7711b35)))) (q (q (q (w 0x20be297882b87fe 0x4e453e896d1965 0x338206dc0db102a 0x269c1394139936e) (w 0x20ce2d48af6902b 0x132a41cc3f909bd 0x155422a483d822e 0xede2aa83b688ab)) (q (w 0x195a420c03b06ed 0x10642e2496d857e 0xbe44dd4af58b0e 0xd761ae84e49923) (w 0x1cc2272c5f312f9 0x181422a497d8bfe 0x32ce29d875288ab 0x34ca670c60119ed))) (q (q (w 0x17dc50f4cef8bf2 0x267e2fb899e943f 0x4ea66fc5fd19bd 0x14ec5f9413b8aae) (w 0x10be007842e97e7 0x2582189c1190625 0x152c5dd4961878e 0x30be2ea8c2e9777)) (q (w 0x124a5c8c5fb1721 0x17d46b344938236 0x324e2fd8c9299ef 0x2852641c53f1905) (w 0x155c6894a1583c2 0x14c42f085349a23 0x14d629f8b928a63 0x33fa5c9c55b19ed))))) (q (q (q (q (w 0x17cc4ac4cf78bf6 0x150c2a488ce99ff 0x34ce0a889a89a27 0xee26b3c3e101f1) (w 0x28a6c5c47308fa 0x3262051c0db015a 0x153467840ad802e 0x33c651a84389933)) (q (w 0x36663098b8f0f49 0x20660be825b1031 0x36be0be825b0fe1 0x20643bb839b09f1) (w 0x147c6d78db3834e 0x544271817d0a7e 0x14fc6d9851e9b5f 0x1e626d9c4e302fa))) (q (q (w 0x55c13b4db586ba 0xa6c2c4821c9b6f 0xbfc14382830cae 0x17ac31d863d1132) (w 0x17cc0588d4d0ff2 0x18ec4d74db98142 0xe1c1e88b8c9b77 0x28428f8bbb161a)) (q (w 0x303c4eb8a5f0e96 0x5240a9876f0eea 0x138c0be8c8309ea 0x195c2bb88771106) (w 0x19c43f854b146e 0xe445014dbd81b6 0x2204640852f07ee 0x17cc442881b1b7a)))) (q (q (q (w 0x211c2d5899507ce 0x36f44404a038536 0xa6c4238a030aaa 0x2c2a501c99507ce) (w 0x280c5c88dbd8ac2 0x179c31e858903ba 0x26bc4ca86570bbe 0x2ecc17f88851036)) (q (w 0x13e2501ca791b76 0x166428d4dbf9a5a 0x19441bf86391116 0x13d40a68577179a) (w 0x21dc3b9877f09f2 0x3426e0c4e30c8a 0x37043568dc380ce 0x28dc23c84891b72))) (q (q (w 0x14e450187f90be6 0x15544408561108e 0x195a6dcc55b10fe 0x245466c4dc187be) (w 0x36145864cd9923a 0x108c220875112e6 0x180c440887b0706 0x17cc4e485e10c02)) (q (w 0x280c3fc80b11b72 0xe0c55680d09b0b 0x2c46e3c0671b8b 0x211c50187f91b93) (w 0x28826e5c4231b0a 0x2454586844106f6 0x34435486a712e6 0x108c6e5888100ce)))))))))) (q (w 0x1fe405888851036 0x28866c288471406 0x21ec313848110f9 0x280c3fc85f31442) (w 0x2fc427c4a039b72 0x117c26c4a2184ee 0x33c496890697e3 0x125b)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,14499438098204019703812),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,130868728892618215167950853),(21,7674638256168252850309),(33,169328817643549),(37,13825794191),(39,9076798002144061571207),(65,8120434708),(68,6494006103054195196039),(73,15975249690491451768851),(74,1720444884832075870),(77,1400689310483333182),(78,38387195238940657773453353),(81,1823994134915096582),(86,8634058124478226407589),(101,7564011834922329391249),(102,3837377668279762657288),(107,1148554809681100897),(109,35),(110,20251647521559262446026768),(113,38387453493361538668937248),(114,1130525566757953671),(117,3726665689087219073053),(131,1139547610493419735),(132,1026920227353051177),(155,206716307038249),(156,20737630312),(157,1108012515215138985),(158,71939646596776409890603142),(159,1031430430090764457),(172,10773132750418941878276),(173,10773348923201055662084),(174,10773348927599370608644),(177,139101442900100),(183,810742502202318980),(184,1026915284316102788),(185,1026919682631049348),(191,17614360195764927671581866039235985412),(194,10847144907794660253702),(198,1062977069301235887),(199,105014636109975),(200,126455515504774),(206,3800484181232660586504),(215,3025572305851933671444),(218,73751411787513494880026761),(219,73753072026006976002859156),(229,14794766160564486242338),(232,73752887558569537844977832),(250,76473561155678944338755746),(252,140204712960188),(260,8120705074),(270,4624929188316085767854326434472084),(292,8633945523490613641361),(308,140202632265903),(317,138548935098465),(319,846777897163456660),(324,7221164273386175812283920135528516),(342,9076798003793396162695),(344,124826092160020613624643610),(349,1053947328648847525),(350,1117020816129425449),(366,117268165960611931365933084),(370,8633945525139679756445),(393,175926222905361),(398,1720444884831944763),(406,17047224511),(407,25233924199),(426,80273342496835),(430,224307217989731),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(443,13691822212),(444,15302434948),(454,12027736550504854511622),(458,616568497283720817802066059390),(459,126457663250566),(473,7563957791726800871560),(474,604186074354943536045479108789),(475,140204444541154),(476,15053020595190753755202),(478,923326993851793540),(481,932334193106534532),(484,986377388634980484),(486,119860593524899),(489,37480722203630075017445425),(503,19931594760),(535,9187514495383337353363),(536,1126021967331434643),(537,119861130453138),(546,22884286472),(552,999917878962077846),(553,9076798003793396162710),(554,140204444541112),(555,1387141674136125469),(566,20804280373),(567,9335065929974206136480),(585,572017632325673008),(587,12618036870511105556559),(608,1148545462288638128),(615,8255381566),(626,1148557009912430780),(628,15436906723),(639,76473745600617077198487733),(642,1062977070777794724),(645,140203706269907),(657,131407277514886),(658,1062976519612530855),(659,9003056068993060806820),(660,1720444882952634419),(661,1441205211435089968),(664,1071984270166769830),(666,1612349146651205673),(702,1639370194458083372),(703,1639378441399271468),(712,73752924623204367514050724),(713,34087410860040),(714,1135037413527748780),(718,1648378493358686254),(719,1648386740299874350),(729,1144045712428351662),(730,5172640920948995331881740969377954),(745,1927607717301207090),(782,18790916125),(787,1121530463204942039),(788,136904768684216),(789,1121523865061171369),(795,15053110685878018850874),(801,74357940935341591244529842),(811,16980476092),(813,188022998622278),(825,140203706269886),(826,138553766936645),(828,14351864145614343290884),(829,20804788262),(830,15237379927543069704211),(831,14647012050793696116740),(832,9187541525778134745284),(833,14942159955973048942596),(834,15089733908562725355524),(835,13134568226422340083780),(836,16980271292),(837,2924873),(838,1148557009174192318),(839,15384953880132746117139),(840,3547445),(841,23019135029),(842,3350797),(843,18790744081),(844,15053002578593220976646),(845,3350799),(846,3481873),(847,15827675737901775355923),(848,14352044302795457003554),(849,14499618255385133416482),(850,14352044320389790793794),(853,3449113),(855,3514649),(856,3547417),(858,3383583),(859,153938137980948),(860,3514655),(861,3547423),(863,3252517),(865,3350821),(866,3186983),(869,3350823),(872,1144034165945630846),(873,3481897),(874,140204712976574),(875,3547433),(876,14499618272979467206722),(877,14794766178158820032578),(878,14610298719827390726178),(879,14942340130748496445506),(880,14905446625006743552034),(881,15089914065743839068194),(886,3350833),(888,292766964349403156),(889,160950945671151468505186172948),(892,22884556836),(893,2548009),(895,3449143),(898,3547447),(899,1878068121400131634),(900,8120705077),(903,129202415255684),(908,3547457),(909,3252551),(911,9187347846801680384148),(912,3837138962656239288328),(916,3449161),(917,3481929),(918,1932101420115869704),(920,1121531562716307637),(921,3318097),(922,14610298737421724516418),(923,80273342496875),(924,756685010740740136),(925,1026900988382969956),(926,12433582936723997425730),(928,864771401797632064),(929,1134987379439861884),(931,3837292100988501655560),(933,3514709),(935,1071984269764190384),(937,13208364209916567396390),(939,31435871731117794966093862),(943,1143994578694602878),(944,138551350796352),(945,136905707921577),(947,3514721),(948,963850593599782998),(950,1035908187637710950),(952,3416421),(953,3481957),(956,25233924137),(958,3449191),(959,3481959),(968,1008886589873487968),(971,810728206269186100),(972,1860053722890649650),(973,657604719426961424),(974,56631627538468),(975,881506399244266231986032812052),(976,107598382910851808959569961),(979,3121529),(980,881506399096678750456002289700),(984,126034354072493372836585513),(985,419245489656327939787882393938688118669316),(986,419245489656327939787882393942537349005318),(988,1715907196182986784),(989,1117012568181407864),(993,1121531005711491109),(994,20804280370),(997,16980222013),(1001,23018848306),(1005,609136020754362200886062203014),(1006,25703202866),(1016,19931742246),(1021,1441205211435089980),(1022,76473007636265341965115548),(1032,1261023839924658184),(1034,544968543817842724),(1036,238051180060713),(1038,25233924197),(1039,1441187619047702557),(1040,1071984270032773325),(1041,77077654945955001257967776),(1043,1878058225996939300),(1045,131406002446470),(1047,609136625549358436973200851078),(1049,77078356129422873676193954),(1052,1013432526202069152),(1054,193520556818512),(1056,13691822245),(1061,20804788277),(1073,4464580473187864035348),(1084,544992733543440404),(1095,4464580475937247166496),(1097,572023677492101152),(1099,4686017987456105152544),(1100,139103590326429),(1101,1035926876180766772),(1102,544988887064920134),(1104,1148547662855143593),(1105,9408979023552426016954),(1107,1116972980930379896),(1109,119998505593084561080991748),(1111,14942340133497879494722),(1147,1148555359436914878),(1148,175926223011869),(1149,1540287703718486098),(1150,292768064666484768),(1151,66527433515075),(1152,6936804533563372576901),(1153,1720444885033271358),(1154,210015244755038),(1155,22952001623),(1156,9408893426020367302818),(1157,14094852773211955454014),(1158,423386198426517512),(1159,53332152991752),(1160,20670021685),(1161,9408812373322977894598),(1162,3383639),(1163,2810185),(1164,13209264929842041241638),(1165,56631157776425),(1166,3383607),(1167,2547993),(1168,34088417493012),(1169,4161183776),(1170,210015244755041),(1171,3416445),(1172,175928370536496),(1173,8043501078399339872396),(1174,51682885238804),(1175,154487692648530),(1176,423386199231823889),(1177,194072325898302),(1178,188574767759422),(1179,188022797295667),(1180,20804255797),(1181,140204713124076),(1182,18791014408),(1183,3383679),(1184,22951944262),(1185,8523538494),(1186,1387144422915194909),(1187,1387154319325175837),(1188,126456656355462),(1189,8707673920001390084148),(1190,1067452076055625780),(1191,134702322122872),(1192,139104932896952),(1193,13208364209916567396422),(1194,3137913),(1195,3137657),(1196,140204713083068),(1197,188571747647508),(1198,11400556238304780271652),(1199,13540387581146570522690),(1200,9408974512256620175567),(1201,140204712624309),(1202,140204712665269),(1203,1044961020786090148),(1204,423386198426812436),(1205,2941271),(1206,16980475965),(1207,8120434696),(1208,13135613061535889653780),(1209,3416405),(1210,8597047495454515265576),(1211,1139538264443338948),(1212,19647332235247982129446932),(1213,1139547611432943800),(1214,1148554809747972277),(1215,6863004042621361627236),(1216,1720444884831944769),(1217,3137857),(1218,2629943),(1219,9113790554088039424148),(1220,8633945523490613698722),(1221,869298094323605664),(1222,169328347742228),(1223,108211478896886720403914790),(1224,136905774579798),(1225,136905640345652),(1226,16980418748),(1227,2150158270771006118241827568320546),(1228,1121530462735098040),(1229,9002857885867424587923),(1230,869299194305118377),(1231,1139548161389895861),(1232,139104999710901),(1233,139105000128573),(1234,3088693),(1235,2531449),(1236,66524010545172),(1237,115465033918152339079348286),(1238,139653278580805),(1239,139104999612573),(1240,1148557009710989502),(1241,1441256888481480736),(1242,9335097462319832735908),(1243,3416373),(1244,175926223028284),(1245,16980222140),(1246,544992735355617350),(1247,3025572302003441532948),(1248,2924885),(1249,31435797993681095894532116),(1250,140204712566941),(1251,1148554810553598136),(1252,1121531562716209321),(1253,16980082797),(1254,3449209),(1255,68727597441053),(1256,544992733879042077),(1257,1139516820744904864),(1258,66526292508692),(1259,3383655),(1260,1720444883154198590),(1261,1139541563179573456),(1262,1139532766213980314),(1263,186921540542484),(1264,1148554810553467064),(1265,70126220762169645747732615),(1266,139105000063155),(1267,468418346275307528),(1268,27716370470),(1269,2809977),(1270,1396185707835703334),(1271,257511175503540295367743766536),(1272,17114833125),(1273,881489781753752353368714264644),(1274,274854729019115366590001463342),(1275,572025877991931969),(1276,1121530463137865944),(1277,1441221704109391904),(1278,31435650401713008196976648),(1279,31435650401713008331194376),(1280,8781695128560922337447),(1281,1139547607808778304),(1282,1148557009711120606),(1283,3137847),(1284,423386199231971366),(1285,292768063861030920),(1286,6287809451552621436583725857030148),(1287,9335106447525834768546),(1288,1720444885033271361),(1289,169328817643556),(1290,114861087508177387602190381),(1291,12618144956902162448454),(1292,9335097462319832473764),(1293,170428463489062),(1294,9335106447525364908189),(1295,9187347846801680384133),(1296,257522057164172478927826354196),(1297,95668787273862),(1298,109413085282471),(1299,3514711),(1300,2810167),(1301,1720513054888411198),(1302,89464348029142593159110694),(1303,186923621056532),(1304,76473634987712128990462130),(1305,170432825565222),(1306,126035018141776923609833493),(1307,125357211033664),(1308,117661570228358),(1309,9003056068993060806852),(1310,188022797295686),(1311,8781695134059420057773),(1312,130857454665901),(1313,9335151507164830122148),(1314,2924887),(1315,1720444885033214017),(1316,170980367065158),(1317,9408970004258610659534),(1318,76171108339870595209101516),(1319,1144039658134380649),(1320,4685864852974482112550),(1321,98966516277300),(1322,101716705206406),(1323,1148555905367113890),(1324,37783433354935644885319712),(1325,963849490866184201),(1326,1071984268556165296),(1327,3514697),(1328,130857454641328),(1329,31435023104310517017395208),(1330,12080873493),(1331,869298094524981415),(1332,71939794175231499481743504),(1333,869298093920936096),(1334,130857723297873),(1335,76171108339870595208839340),(1336,1477236207812902953),(1337,153934379614225),(1338,1932101420115869764),(1339,125356405727284),(1340,139101979713693),(1341,70730683680981960566825122),(1342,20669964324),(1343,1121531563521540265),(1344,170430946590758),(1345,940942028867007175288410374204),(1346,169333179818037),(1347,8633945525140149616802),(1348,8633927506343123763357),(1349,105565935485101),(1350,7121289990348714778769),(1351,2531609),(1352,21475369020),(1353,169328347856932),(1354,8523259936),(1355,3837283092687319367688),(1356,139105000169660),(1357,227057674731585),(1358,8523620405),(1359,11275468809),(1360,1612345298226176038),(1361,841872979749375778082781806612),(1362,2793753),(1363,1121530463204991160),(1364,2810165),(1365,1053948428160475298),(1366,154487222845510),(1367,47833453690900),(1368,391858252256002086),(1369,69823350751240),(1370,2629913),(1371,1040454673789214919),(1372,292768063861030932),(1373,20804280358),(1374,1148557009711120574),(1375,9187586568371679527126),(1376,63473212966838806576712375464853078050),(1377,1265540635704983572),(1378,153933775536133),(1379,20804182054),(1380,188022327394355),(1381,1878059875465732164),(1382,292766964349403144),(1383,18790817824),(1384,21476384833),(1385,1261037034869424133),(1386,10920927384338228887560),(1387,10470203527),(1388,135255702618238),(1389,1040471),(1390,140204511650014),(1391,9076897086833086128283),(1392,11806208974137992675345),(1393,170979897262150),(1394,869295895300382880),(1395,1333122667527872550),(1396,188025012019287),(1397,35738154868756),(1398,292768063861080096),(1399,579414276066945884368210755729),(1400,1148557009912316094),(1401,631420149317281386353048944785),(1402,1139538264174731440),(1403,9335106449725394895010),(1404,1616862093402554430),(1405,136905574113464),(1406,1121523316177813670),(1407,77077839598069161934553250),(1408,1121520016703291573),(1409,9076811514592278274246),(1410,8301904131262011048076),(1411,74357239909522245437104278),(1412,869298644079460476),(1413,1139547611433074872),(1414,12544812896396155289620),(1415,31435871780660140451610662),(1416,8301904131263823216797),(1417,1607842246274088968),(1418,2576140873485644109582156943425570),(1419,886468435123296017398301769766),(1420,136904701575352),(1421,1544791851490902024),(1422,8523849815),(1423,9076870068535266418886),(1424,32644834507279763241467924),(1425,1062977069368484009),(1426,12544812889799420968980),(1427,1013428677844263072),(1428,123709555318944),(1429,1013430327178879136),(1430,9076870067985174544455),(1431,123709554950225),(1432,1720480069539831902),(1433,7121298997547902492832),(1434,9261364506677715837076),(1435,102768029566522674045927492),(1436,25703686248),(1437,66527433572439),(1438,136349911851128),(1439,4686036011203080994878),(1440,139105000005820),(1441,9224471044921998409852),(1442,126458199326803),(1443,123709958062287),(1444,846777897163456533),(1445,9076843046387410083975),(1446,1148553160883462334),(1447,9408911461310067622054),(1448,1022420481855627428),(1449,3539065),(1450,8781690634858913120422),(1451,73752924434039987816964244),(1452,9408911461862038323366),(1453,1040457422433992870),(1454,12101532530699741241361),(1455,869295893890195517),(1456,3837386685927465140262),(1457,8449437547608159715461),(1458,9335151505515361108132),(1459,8301827554674377588872),(1460,77078245480485829981446353),(1461,1148557008569901229),(1462,1139540463466348708),(1463,139100838797477),(1464,77078097870502242115002530),(1465,2924825),(1466,1720444885033402430),(1467,544971293200875552),(1468,572023677492002848),(1469,9408947485158747242658),(1470,1396256088727994491),(1471,9261364533069014925476),(1472,1026919679208005684),(1473,1135032458745421929),(1474,69825297309758),(1475,77077544427623443785392290),(1476,1612345298226110505),(1477,9002857885867424759941),(1478,262468376417292007190525165572),(1479,1878038432035807252),(1480,9335079425378516115624),(1481,1139547610291798184),(1482,210027525693534),(1483,35736678301704),(1484,18790744083),(1485,1139510222534189204),(1486,1098981675520925859),(1487,19932323944),(1488,20804255763),(1489,186926976614468),(1490,1148557008100319422),(1491,77078171589914098054824056),(1492,20804427838),(1493,139104597016763),(1494,8302034751047723122833),(1495,13208337187768711561257),(1496,176473763905544),(1497,981897982156210240),(1498,1720545490481061935),(1499,14462706768234515324934),(1500,1477237859160817672),(1501,180326685605929),(1502,170427658084359),(1503,138553900974177),(1504,153934379614215),(1505,69821538762760),(1506,208924121587772),(1507,1720444884831576111),(1508,1720444882952527919),(1509,38387896201692564689485856),(1510,37480722203628425615786028),(1511,37480722203628425615786033),(1512,1139547611433066680),(1513,262462633281657466569179283472),(1514,170432825614374),(1515,1639378441399271473),(1516,9408965512754617917655),(1517,25300377632),(1518,11216408561937858002960),(1519,1603340298196131876),(1520,1139542110049312935),(1521,8120967209),(1522,18791276585),(1523,20804149295),(1524,9261364504478491115668),(1525,13208337187768912715823),(1526,9408974506756511072358),(1527,153934379614213),(1528,1117016417545928864),(1529,544994935452770340),(1530,13208337187768711766095),(1531,153934379614228),(1532,869298644079050780),(1533,66522601127944),(1534,25300303880),(1535,66527433064456),(1536,11252811141231138619396),(1537,170437120507942),(1538,1148545463832150192),(1539,13134568226422474448964),(1540,15906414724),(1541,1603338648727167012),(1542,2150158270771006118228631750754308),(1543,1139514071965794452),(1544,1139516820744863892),(1545,20805312562),(1546,210015244607582),(1547,77078356106882335416688802),(1548,13134568226422339960883),(1549,13134550210374361784388),(1550,18858582120),(1551,140203236507838),(1552,1148557009711014095),(1553,1477237857751449641),(1554,10920940922624901677064),(1555,11806488233050628382752),(1556,108312969494662),(1557,1441220604597854240),(1558,1477237858892283921),(1559,76473671809121789301661864),(1560,1860053722890387477),(1561,89464347758918367367462917),(1562,8634103167071704154212),(1563,1697914238821498888),(1564,10920940921525859852293),(1565,1396143375027314697),(1566,175926222913568),(1567,66527433064468),(1568,4464580466589988864008),(1569,31433842382078812738453512),(1570,3088713),(1571,13208413752811003330630),(1572,28992020584),(1573,13134824933800324931652),(1574,1144020420103487504),(1575,1603340298196131908),(1576,1720444884026376251),(1577,76473560916982665657426068),(1578,4464607518978239905830),(1579,1148557009576493229),(1580,140204712566957),(1581,869298094524858513),(1582,269902968788186869195566759980),(1583,1837529677708247086),(1584,129205569724432),(1585,122105418783587037975224354),(1586,981902380337037398),(1587,1860056473280430142),(1588,139105000128717),(1589,1148554810553598168),(1590,9408947493957323702462),(1591,29058646054),(1592,29058670630),(1593,1950094376940568608),(1594,292768064666337300),(1595,11474343210751126437896),(1596,1139544861982556347),(1597,77078097852481246535712930),(1598,3837359653880984641544),(1599,1477237859160735752),(1600,5132058769976310142034901103771810),(1601,3800484180132679155720),(1602,572013780276609032),(1603,869298094524989503),(1604,170982581968993),(1605,69827377766438),(1606,1148553159809392795),(1607,1144052852139499615),(1608,139101979811997),(1609,76473782516606729610182818),(1610,74357129233564152391458962),(1611,14647975838707683180576),(1612,126455112474729),(1613,74356907868128918665052294),(1614,29058400273),(1615,2941239),(1616,122408425186410819356295234),(1617,119688342092277903713206338),(1618,74357498236005667501834374),(1619,257522660409570153030435995656),(1620,10920940922625371480100),(1621,1720444885033402462),(1622,9187586568370605531317),(1623,1148555360443285679),(1624,9187586568371142574264),(1625,13208413752811003355174),(1626,13134644787616005505101),(1627,20804427841),(1628,193520556695584),(1629,886471457437845056170932953120),(1630,574473697957081921931403395206),(1631,1396172513696170031),(1632,170431214927879),(1633,421967749342159459622477478531063248732164),(1634,13208337187768711651407),(1635,11806208974138261110801),(1636,1148538315999994054),(1637,10773389459995748507652),(1638,28253823080),(1639,9408961004756541432034),(1640,14020088513050138124341),(1641,131407076188294),(1642,1585320401456857105),(1643,18790916128),(1644,227055460081702),(1645,16980590821),(1646,16980418779),(1647,8449455565305607004329),(1648,9187550532977523703905),(1649,1544804499364626494),(1650,9408893446911222489250),(1651,257522661590305910379017142280),(1652,13135149190774271000644),(1653,16980082861),(1654,136904567357624),(1655,139103590383803),(1656,1032544755960121344578873106469),(1657,9334921799940239065116),(1658,9003056068993060610221),(1659,631425893670486598186979205282),(1660,20871848040),(1661,9003074085041173471396),(1662,1121526065091354820),(1663,140204713124028),(1664,136905708314808),(1665,140204444524728),(1666,1121527164602982497),(1667,1121530463137865912),(1668,37480722203628425615786021),(1669,1121523865598214328),(1670,33249297426094277889024070),(1671,572025880273862718),(1672,76473266007797403948957853),(1673,1035953266741813289),(1674,3088695),(1675,1121531563521925336),(1676,23958855784),(1677,9408911461862038323398),(1678,2547833),(1679,1013431975909269661),(1680,18790621192),(1681,18790817809),(1682,71939646596776409689276550),(1683,10403111046),(1684,169328817643540),(1685,1544804497686716481),(1686,7261914758208941015404388179845157),(1687,70124818809619494066225312),(1688,123709957603409),(1689,544991083806138388),(1690,29059178534),(1691,9003056070092773687460),(1692,11806208975237504303121),(1693,188022797295683),(1694,1148545463832068262),(1695,1148548761964372158),(1696,73752924452054386326446228),(1697,123709957603473),(1698,140202833731774),(1699,1139534415481462938),(1700,2576128490155799620174094440693794),(1701,206716307021865),(1702,1139548157563633685),(1703,29058670600),(1704,29058670642),(1705,887308094182588581),(1706,22079807592),(1707,47833453862944),(1708,1067452079008948356),(1709,139104060186781),(1710,1148541614736162970),(1711,1139548161054351517),(1712,8449478083853298245780),(1713,47833453690909),(1714,140201759989950),(1715,7564052382712339865754),(1716,29058670633),(1717,9334917296341484306460),(1718,1616847796261388329),(1719,1121531563521908952),(1720,136905574113496),(1721,1878068121400131637),(1722,136903694680233),(1723,15089733919009159684102),(1724,1540401503171960894),(1725,227055460081726),(1726,76473782561669114834043042),(1727,6789194545579406041221),(1728,3456759802112509794807992051787544136350056452),(1729,1697904893777821703),(1731,20871626839),(1732,51682885484597),(1733,1837526928593633346),(1734,228704257720390),(1735,463926293265309734),(1736,9335097462319832539309),(1737,1121531562649198773),(1738,1121530463137833175),(1739,56631359103017),(1740,4464580477586380333076),(1741,1603338648727339044),(1742,1441221704109490208),(1743,851216067861938196),(1744,1261030437799755793),(1745,1148557009576632508),(1746,140203706007647),(1747,9408961008054606422200),(1748,1148557008301646014),(1749,11474370266987869519910),(1750,66527433211942),(1751,1612345298225897513),(1752,123709554950289),(1753,108209781791927237704228900),(1754,124836643967869845626306610),(1755,11363649242107861958661),(1757,139102919237789),(1758,1139547611432681641),(1759,59490174161313986950119928489811935273),(1760,139101979844796),(1761,18790817812),(1762,463918595878060040),(1763,463918595878232084),(1764,463918595878232093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755183,get4 s2755183 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755183 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c11b80dd1801 0xa9c154828c81bb 0x2a06540851c9803 0x146a103c20b040e) (w 0x3616271851b8706 0x195a61ac8d31869 0x2dea17ec58905fa 0x28142d481fd1afa)) (q (w 0x19442c38c350966 0x20b44698c2112b2 0x152442e4db98c72 0x184c68a828e9b97) (w 0x373e1c184409b9b 0xa426e8c9170881 0x7840ae4dd384c6 0x375666c87a282bb))) (q (q (w 0x375e250849b117d 0x242a6ecc5af0a61 0x2cfa485c4ad0646 0x37762568ddb8646) (w 0x377e3ff84851179 0x181429b857115fd 0x13d40f5857e95ff 0x1e6a6f0c5cd09f2)) (q (w 0x1fa4009800d002e 0x20e641c84d89bc7 0x379630384b708b1 0x1e7a6f3c41909b5) (w 0x1ebc3d286910ee2 0x494663479f8c26 0x37a6252843e998f 0x1eb26f5c4cf0cc5)))) (q (q (q (w 0x29d6308854714ea 0x132a6f6c7190671 0x36c5604def87a2 0x2c5606d8b149583) (w 0x5fa3dac0db0f69 0x36c33c417f81b6 0x1606d80048cf3 0x1a125c6c0db1719)) (q (w 0x36c33f468581b6 0x1a0e06d86828cff 0x1b8a370c0db0dc1 0x36c36e46e381b6) (w 0x1a8606d86a08dbb 0x72a351c0db0d45 0x36c45541cb81b6 0x265e06d89969157))) (q (q (w 0x2f4a631c0db18c5 0x36c64b4bd381b6 0x303606d8c0c992f 0x2832661c0db1985) (w 0x36c6a44a0d81b6 0x1ece06d87b29a93 0x36026bbc0db1aed 0xc5c4dc40db81b6)) (q (w 0x1a0c36481849373 0x37c634186e09b03 0x37ce2ce867f0f1d 0x37d645981511099) (w 0x3ea639cc730f9d 0x2401b803301ce 0x56c34186c08067 0x39e2ff8a04806f))))) (q (q (q (q (w 0x238a07dc45b12f5 0x24b26fbc5ff0c02 0x4c3c84df98162 0x37ee4638017001a) (w 0x2c426fec6850771 0x4b41a74b1185ca 0xa442e7851c9bff 0x1ebc3d1870513ae)) (q (w 0x380e0a882769c03 0x6ea419c8331579 0x2792017c1c1005e 0x175432849e58bd6) (w 0x381e0878a949c0b 0x38260ff81fd01f9 0x14c453dc14314f5 0x2c4e58984f49c17))) (q (q (w 0x9cc13a8023006d 0x343c1078a1a806f 0x121c23b8d49132e 0x24b2706c2d90592) (w 0xe4c2994e0f822a 0x1672708c6090316 0x261447c4e138416 0x38561b48dfc91f3)) (q (w 0x364a596c1751659 0x12b421f4d938c02 0x1d3438289389c2f 0x33f44694e19860a) (w 0x386421c836706da 0x33f6211856f016e 0x15cc2b8855519c1 0x116c67e88b89c33)))) (q (q (q (w 0x364c4378e19118e 0x318267ec3431632 0x8a436b81ab00ca 0x151c62481510a8e) (w 0x318612888569893 0x312667e88e71892 0x298a70cc54918c1 0x14bc296817506f6)) (q (w 0x140a531c5730ae2 0x175470dc5011082 0x10142a6806514c6 0x153c12885bb10ae) (w 0xf042b882291bc6 0x15cc2b783cb078e 0x31244698cfd11ce 0x15bc1e08e1a94c7))) (q (q (w 0x5d429b4c498ae6 0x298e12a8a629c3b 0x14ba70fc54d18c1 0x1442964e218a9e) (w 0x15cc2b88e238a5e 0x33e667c828c9c4b 0x22e44dec4231379 0x1eba713c37b0726)) (q (w 0x14dc0ba861318de 0xc142b985711c4e 0x31be4738e250a72 0xe9a713c36d0871) (w 0x11fc52f88c71a62 0x23ac1b6860d0f5a 0x17c42fe85fb186a 0x15d451c844b0892)))))) (q (q (q (q (q (w 0x15cc1e583c70782 0xe9a714c37b0a72 0x11fc52f88c7165e 0x17ec475860d0f5a) (w 0xf2c2fe8c3506da 0x239c1bd83c70782 0x25c3874e2b8a72 0x15d45c582830be2)) (q (w 0x6cc51140978ae6 0x75c2b88e2b0a6e 0x9445114e2b8ae6 0x15c4715852f1c5b) (w 0x21bc1a3857303ae 0x14da715ccfd14c6 0x15cc2b8852f1c52 0x25c0eb8e2b1c5a))) (q (q (w 0xd0c1a0834718de 0x33f44738a6310de 0x25c3028330812f 0x373204bc1db03ae) (w 0x31244694347860a 0x9641a385391c32 0x33f447380970bba 0x15d42fd8652812f)) (q (w 0x5f467c43478ade 0x298e0be8c408bbb 0x17762a1825b0bb9 0x96c0be895d04ed) (w 0x31be0be8a1a92bb 0xa4a67cc54318c1 0x1c146308cfd82fa 0x237418286130f5e)))) (q (q (q (w 0x25c46e8cf9012e 0x287c0b882809b9b 0xa34637825910de 0x5f40d486cd123a) (w 0x13ac182885703a6 0x257250fc85700c2 0x25764378151016e 0x378c42b8a1f0bee)) (q (w 0xd0c114825504a2 0x23741e083c70796 0xd046e688e7012e 0xd0429f8c608683) (w 0x312204bc09711ba 0x234c1a0c5f50ab6 0x25e6e688e7012e 0x298a50fc17d0351))) (q (q (w 0x378c42b822900ca 0xf041e583c704aa 0xd044738a6399f2 0x312605b80d08683) (w 0x234a630c6b101a1 0x173c28d43418682 0x37362ff866e99f3 0x14fc114829912b9)) (q (w 0x36ba4aec8570682 0x215c6d7c6cd13ae 0x8a40a88ca90682 0x32a642b83410a7e) (w 0x17dc4cc81091bf5 0xf1c1e58c6509d6 0x32a44374e198782 0x25741a088571c32))))) (q (q (q (q (w 0x6724aeca6311ce 0x215c4ae838300ce 0x20221a0c3410452 0xd1a4aec863015e) (w 0xd1e0eb88eb1612 0xd02531c113187d 0x2954314434184a2 0x32a609984de9613)) (q (w 0x38661a0855511b9 0x28e4463845b1611 0x14bc2968e2519c2 0x15cc1e385711c32) (w 0x2c261a088dd0c02 0x1fa270cc6050cdd 0xeb442b8063049e 0x2c244738e1f1846))) (q (q (w 0x184c69a87ae9c53 0x23bc29881751c57 0x25c1a088dd1c32 0x239c70f85750ae2) (w 0x29b47144e2d9612 0x15bc30987ad14be 0x2c244738e1f0ae2 0x2cea70fce2d06f6)) (q (w 0x12b458488e70a72 0xd0446e8e1911de 0x387c2ba8571012e 0x6cc5738856812f) (w 0x3194304853702ea 0x1b5c2b98229012e 0xd0446e86130f5e 0x239c70f85390ae2)))) (q (q (q (w 0xf041e383cb1612 0x30d41b68a70812f 0xf04128854f10ae 0xd0446e83cb078e) (w 0x1eb452f809706f6 0x239c70f85390c26 0x1b8c62f40979612 0x34c0318de28683)) (q (w 0xf1c1e0810d0266 0x5242814b098796 0x378e7128a2298bf 0x1942564cac90521) (w 0x387e2b785750be6 0x38a62818d530a01 0x288a6f1cde30a5d 0xafc1434e2d809a))) (q (q (w 0x16ea718c3391c5f 0x33844638e33883e 0x38d62b9856f0ae2 0x23bc304890b1171) (w 0x15bc2b88e329c6f 0x75c0e982571c67 0x1c642954e39812e 0x38f608d8b769c77)) (q (w 0x8a471fc8ef062e 0x38d44738e39118e 0x22140eb81d304ae 0x18146f14e35812e) (w 0x75c2b985711c6a 0x38d6033893c9bc7 0x215a71cc47f118d 0x2847184e4180ce))))))) (q (q (q (q (q (q (w 0x179447784390622 0x2bfc4378b8d0baa 0x5441f483d10a6e 0x5d40bd814902a6) (w 0x6a40d583ab075e 0x76c41b85711c82 0x8a444f85730aca 0x1b5c38c88850a72)) (q (w 0x297c3d289730f5e 0x15544738d4b0f5a 0x153c469836d10ae 0x20de04b81d31bc6) (w 0xdb441b837b14e1 0x239c6a587ad14be 0x378c2a788d30aaa 0x2bfe2ab883790ae))) (q (q (w 0x4ac6f1c2530fd1 0x234c4bf85029c63 0x15cc2b781db03ae 0x338471f88e692ff) (w 0x8a42b9857115fe 0x38fe04b8885118e 0x1c1449f85290519 0x1844720c7af0f46)) (q (w 0x38ee71d87ae9c87 0x181433b83051c79 0x2bfc67088e71c7e 0x15cc2b88575118e) (w 0x38fe04b88850452 0x202406080bf0e1d 0xce415f82d504fe 0x281433b88eb060a)))) (q (q (q (w 0x8a42b885750c0a 0x6c40c58097110a 0xa4a387c837035a 0x5d438788ef0622) (w 0x1c1438c8097110a 0x2ea4220470f8f5e 0x24543d787051753 0x181471b4e458f46)) (q (w 0x15cc2b8870f0a5e 0x1c3e3d1893f122a 0x23ac29785d50cb1 0x286c15f82cf02ea) (w 0x15bc2b885750672 0x25c44282290ae6 0x19da71bc7050e32 0xc1418888ef0c0a))) (q (q (w 0x21ba723c5710aea 0x184438787af1c6e 0x155c04b88851c8e 0x116c51c470f906e) (w 0x389429681b11632 0x239c30085590a5e 0x15cc1e385710e1e 0x26aa387ce3f106e)) (q (w 0x18443d18915127e 0x180447788e70622 0x22e457f852f0c0a 0x15cc2b880510726) (w 0x1c3c2488097110a 0x7a435149ab86f6 0xc3c71e4e258d8e 0x1c3c11484b7118e))))) (q (q (q (q (w 0x390a71bc097110a 0x38dc4778e3d8622 0x1c3c2488097110a 0x15c42b9852f02ea) (w 0x18a44734e378c12 0x2bfc29781b11c6e 0x182441b85730ae2 0x26ac51c870f0896)) (q (w 0x2bfc29849ab878e 0x38f44734aff8ae2 0x14b468d860111de 0x15c457f81750366) (w 0x20dc04b88850ae6 0x6ce4d5870f0922 0xcf2387c1251bc5 0x17f44bf48379c62))) (q (q (w 0x4545bb497f91a6 0x2bfe01181589357 0x378e0f481ed09ed 0x8a4187870f16ed) (w 0x2f62718c097110a 0x2f662b885750c0e 0x15d471bc32b0cdd 0x25c0ed81d70ae2)) (q (w 0x38c44738e3d8bfe 0xdb453683a69c7f 0x24e4437897f0a7a 0x1d643aa87050e56) (w 0x108c1c183110882 0x15bc2b8845b1172 0x38c44738097110a 0x6cc46e8e3f11de)))) (q (q (q (w 0x15c41298a6892ff 0x29a62b783c70782 0x390e16082cb0dc5 0x23aa4bfc97f14d1) (w 0x1c3c4914a699c3e 0x2214314829b10de 0x25fc4428311012e 0x38c44738e3f11de)) (q (w 0x97c0bf470f812e 0x19c4f7497f84ba 0x12646734e318252 0x38fe02787da99cf) (w 0x221411483050a55 0xe0c58b452b812e 0x1ebc38c8928962f 0x215c2a182290c2a))) (q (q (w 0x38cc46381b311ba 0x75c0e9870f04ae 0x263a494c097110a 0x11fc534498f8716) (w 0x14ae38c852a94d3 0x231c4948a6911cd 0x74c38782571c66 0x1eba0e9c09703ae)) (q (w 0x2c5a12bc6150a56 0x181c24888b902fa 0x15c42ba866f0ce6 0x24544eb82570a57) (w 0x38f447386150f46 0x74c29c81b311ba 0x1c3e1c18a3c84af 0x19cc30384911172)))))) (q (q (q (q (q (w 0x23742b885750cde 0x18543d189150366 0x24a418288369253 0x8a430a87af0e32) (w 0x215c29c8097110a 0x239a41bc1d304ae 0x95c42b88370ac2 0x108c6e7425783a6)) (q (w 0x14e430987a3122a 0x231c5ec88b903a6 0x95e0d988dd04ae 0x38da41bc1151219) (w 0x15d412b88e70bfe 0x25c0ed81d70ae2 0x1b3448e8cfc83af 0x19c0be83110352))) (q (q (w 0x25c442822910ae 0x74c29c81b311ba 0x74c2b081d711de 0x17542f282808367) (w 0x1c6408a833c83b7 0x23bc18882290f5e 0x185404b888503ae 0x6cc47381d30a72)) (q (w 0xafc1678b42812f 0x19320d9c56f0aea 0x15c42de41d38c5e 0x9e20ebc0970ade) (w 0x15540eb42578292 0x24fc59883509253 0x19c6738725021a 0xe0c42b84051846)))) (q (q (q (w 0x15bc2b885610b82 0x12640eb8539012e 0x2cc61788808962f 0x20243d882f110dd) (w 0xd4c2458727057e 0x170442b84d314e2 0x25c2b785710ac2 0xe0c1b681d70a72)) (q (w 0x387c475892911ba 0x231c31289991172 0x1946414b4394d2 0x215c20f81510fd2) (w 0x15c42b085c106da 0x339e0eb80970ade 0x17dc437892911ba 0x24a653488c71686))) (q (q (w 0x237470f8b1711d5 0x23bc30188b90c02 0x1e0258bc9290bfe 0x1fa428f80650e5a) (w 0x215c202841f02fa 0x15c42b085c10706 0x75c29c80970ade 0x22e458b88c709c6)) (q (w 0x24a4300860311ba 0x1cb42ad88d28e5b 0x2dc5c7472d83ae 0x13d434583a69253) (w 0x75c2b088568d17 0x17fc25f866c962f 0xf2c1e385710aea 0x27447743cb8986))))) (q (q (q (q (w 0x2c5c39688850796 0x155446e88b90706 0x8d40ce409d83ae 0x231c20f87e900ca) (w 0x221445c8383013a 0x155446e8b170e5a 0x17040eb855b11a6 0x19604b856f0ae2)) (q (w 0x26642fb8ce710dd 0x23740328a69118e 0x75c2ad88d30aaa 0x27655a893c80cb) (w 0x284449a89370fb9 0x5f463b419d8622 0x21bc637815100ce 0xc1403285390532))) (q (q (w 0x155446e856110ae 0xf2e0eb855b11a6 0x1c6443781b30675 0x132c1c1876b0212) (w 0x186c29c812913fe 0x156c1828ad90922 0x1704202855511ba 0xf2c44280970ade)) (q (w 0x19430b88ef0cde 0x215c03385710aea 0x24320d9c1d70ac2 0x1fa445c81250706) (w 0x6cc463841f17b2 0x170456c849100ce 0x158442b80970ade 0xf2c442855511ba)))) (q (q (q (w 0x19430b88ef0cde 0x6ce2b8857503ae 0x2b521e5c15104e5 0xa64437817d1b5e) (w 0xc44653406580ca 0x107c3f48235024a 0x1944428a69118e 0x215c46e88d300ce)) (q (w 0x15842aa855b0b82 0x14e404b856f0ae2 0x2eea032c1b303ae 0x352c0d9c7ad14be) (w 0x22842a7885711a6 0x10142de806511ce 0x25c2b785710b82 0xafc17c895c83af))) (q (q (w 0x389a30bc06511ce 0x185c32b472d816e 0xd1c437825b0c2f 0xd4a3b5c56f11d6) (w 0x1214404812d05e2 0xf1c1e088c70842 0x35541d64485812e 0x22e43f4838300c6)) (q (w 0xa5c2428bd9083e 0x75c46e876b080a 0x16f429c806511ce 0x25c2b785710b82) (w 0xeb41c188b88ed7 0x1fa4210806317b2 0x1f7620283c70782 0x45c1828da50995)))))))) (q (q (q (q (q (q (q (w 0x1f7420f88c7051e 0x1c1452f876704b6 0x21bc30987af0f5a 0x10142de85390ed6) (w 0x25c2b785710b82 0x19447381d711ba 0x14ac1828cfc8ed7 0x1e8c382891513ae)) (q (w 0x16f429c86130f5e 0x239c2b78571012e 0x23743b5885700ca 0x6cc30941d783ae) (w 0x101403288e70a72 0x153c469855710ae 0x15c404b85bd0b82 0x47459841b38ade))) (q (q (w 0x25c58480d306a6 0x1dae5dd88d28a57 0xd1e1a382970909 0x23aa242c56f0c2d) (w 0x21bc12d8485124a 0x18343d1893f068e 0x239c0eb88ef0a72 0x17042de88c700ca)) (q (w 0xd1e04b856f0ae2 0x1b9c18d8ba10009 0x81c11c802717a6 0x69c1d7838703c2) (w 0x5f40338c230352 0x1084040834710ae 0x227c2b283c70782 0x1c1446e85c1080a)))) (q (q (q (w 0x1e8c4eb87af0dae 0x14e430687ad14be 0x15bc2b880970b7a 0x239c44281d711de) (w 0xa5c29541d780ca 0x239c30987af0d62 0x107c3f4806300ca 0x25c2de85390b82)) (q (w 0x14221a3c56f0ae2 0x5f42fe81a70292 0x15cc1a388570ac6 0xd9c3d786d711ba) (w 0x184c3d68a5f075e 0x18c202806511ce 0x16f429c841f0fd2 0x25c2b785710b82))) (q (q (w 0x215c0be8290868f 0x96c1b688d30aba 0x297c1d7834710de 0x184c3d787ad0e0a) (w 0x237420285bd0a72 0x1fa4031806511ce 0x15bc2b885c1083e 0x22140d981d7012e)) (q (w 0x13e466584f48367 0xd1e130828c83af 0x1eba1e0cbd517a5 0xdb45c743c798e2) (w 0x28546f84485816e 0x343c5bb8ba10b36 0x1c1444f85650622 0x309c3d289270ee2))))) (q (q (q (q (w 0x239c30887af0e32 0x34c02e805700ca 0x239c30887af0d62 0x1a843c2452b80ca) (w 0x53411881aa8ae7 0x185e39e84108357 0x13e2373c0a701a1 0x1fa239ec15306e6)) (q (w 0x4a409288c7083e 0x239c5ed86149013 0x20242de853900ca 0x25c2b785710b82) (w 0x1f7429588ee90df 0x1eb452f8809083e 0x14e403288e70c2a 0x1574469855711ba))) (q (q (w 0x16f42e0886f10ae 0x38e42b78571012e 0xafc4dc452b8366 0x297c66d876a8fbb) (w 0x14e420286150f5a 0x15d442b85bd0b82 0x239c04b856f0ae2 0x1dae29588eb00ca)) (q (w 0x10e242bcc0d019d 0x15945c6836d014e 0x17402b867f113e 0x227c2b28ca301a6) (w 0xdae1b58c1a90df 0x119e49f84671301 0x34c02e805710ad 0xdac437846710af)))) (q (q (q (w 0x227c2b284e31976 0x25cc3d786b10252 0x1e8c4eb87a50ee2 0x239c30a87ad0ece) (w 0x18c5dc446780ca 0x1596202841f0fd2 0x23bc2488e051409 0x159446384670996)) (q (w 0x184c3d68a5f0ece 0x101440488dd11a6 0x170429c85570aba 0x14ac475876b0b7a) (w 0x15bc2b885750366 0x19603288e7012e 0x1b8a04bc0b71b31 0x19c1d741b3841e))) (q (q (w 0x1b740bd867e88cf 0x10401f8ac88a57 0x15be02286848acb 0x1b1a2b8c15909f9) (w 0xc2c37045758d46 0x107c2e0430b862a 0x24fc48a890a8d47 0x1fa630a87a30ed7)) (q (w 0x265a404c5c70a39 0x24dc3e2486f87da 0x1e8c38289150936 0x65450d48858f5e) (w 0x60c4c7489f8672 0x231e08d888e9173 0x19fa469c55d02e5 0x2fc39d48dd817a)))))) (q (q (q (q (q (w 0x45461f48e78182 0x23be17f865491d7 0x201447089c511c5 0x24961f98caa9217) (w 0x1b6e36d875d091d 0x110204fc0bf013d 0x1d7621187a3122a 0x193249ac4770771)) (q (w 0xcd40d449378af6 0x2f040bd80550526 0x25762118e2680ab 0x1a924c7c2f31ad5) (w 0x123c3ae875b07e2 0x108c21c83d508ca 0x30fa3aec7a512e6 0xbcc5c849c5898e))) (q (q (w 0x28560988bf093ff 0x14ca534c49b109d 0x226446c4ad982ea 0x2c5e318864c9613) (w 0x1ebc598c6b11b85 0xc443314b438c26 0xcec15581049773 0x8ac631807b0612)) (q (w 0xaae24383b880f7 0x43439a84d71189 0x34c33f840507a2 0x19c1c2846708be) (w 0x1ac421d860b086e 0x2d43d68a5f0f5e 0x37a422088ff014e 0x108c30987a3122a)))) (q (q (q (w 0x245422083f10922 0x126c21186130f46 0x342184cb3b1686 0x108c21c84410736) (w 0x25cc3d786b10737 0x135e3d189150f4a 0x1c2a47fc64b04f1 0x1f5a0e5c2df0396)) (q (w 0x12a415542df9a86 0x35a43d742ab8946 0x2d0e1be83b88e17 0x2f56165815504f1) (w 0x21a249bc2d3126d 0x2f66439887513e2 0x37f258bc2c5162d 0x200a5edc36f06fa))) (q (q (w 0x31c631c89f1135e 0x195c60785771895 0x11e42448dfc9897 0x6c61940b98172) (w 0x2c2417f8c4a9867 0x15ac3cc4b09901e 0xb2c13c4c778ada 0x18d418e4ca38296)) (q (w 0x18d631983b8863b 0x153c2d084e71a35 0x2d962fc8b64994f 0x123c3ad837d0d49) (w 0x11dc39a448f87aa 0x1ccc208475b890e 0x22244f8887e8e67 0x339e1798b409997))))) (q (q (q (q (w 0x265415f825716d9 0xe145ed42578b02 0x108c2208bdb86d2 0x19fc3c34d558156) (w 0x9b613687989ad3 0x36d2247c48f0881 0xa44147817d0cbe 0x36662d08e189ad7)) (q (w 0x369633885d50ca9 0x181427385a11c41 0x36d61c284409b5f 0x2e2702c5e70a01) (w 0x153c28040a98152 0x21d46d7886a8173 0x36bc4704e1f90d2 0x2e2710c17502fa))) (q (q (w 0x19448440b989ce 0x77603281dc9213 0x2872537c06514dd 0x1945444a1d80ca) (w 0x2a1e0328a869513 0x2932172c06505c9 0x19415d4a4d80ca 0x2bde0328af68577)) (q (w 0x2bba507c065141d 0x1940064aef80ca 0x2bce0328af2801b 0x9220fac06503e9) (w 0x194009424980ca 0x5e03280168027 0x2dc2640c0651901 0x1946494b7180ca)))) (q (q (q (w 0x31ee0328c7a9927 0x16d267bc06519ed 0x19455545b580ca 0x208e03288229557) (w 0x339260bc065182d 0x1946be4ce580ca 0x262603289889afb 0x2b2688c0651a21)) (q (w 0x19458840ad80ca 0x382e0328e0a9623 0x20ca53dc06514f5 0x36bc418406580ca) (w 0x20ce0a1882d1086 0x2f6a719c2f10699 0x343cb4e378006 0x38e618686e08f2f))) (q (q (w 0xb7271ece2111ad 0xc644cb42dd8d42 0x39262e787c49c8f 0x1d0a725c36d189d) (w 0x4c3b64e4d802e 0x19b2727c00d002e 0x4c44c54e518bce 0x155c69e4e5385e2)) (q (w 0x360e12d8d829cab 0x395e1f883eb074d 0x242272ccd831aed 0xd441a98e5b85de) (w 0x2a1c484834c9cbb 0x397672e823b048a 0xd441a982f51211 0x4c3cb4e5f84a2))))))) (q (q (q (q (q (q (w 0x5844b34797802e 0x305c4ce49678aba 0x26762fd82f3173a 0x1ce600680170e71) (w 0x39862f282651145 0x39624c3c5d5130d 0x15bc2204e598846 0xee41878abb1742)) (q (w 0x398e25584a50adf 0x393269bc5531a6d 0xce2726c00d0026 0xde139803703c2) (w 0x1b8228bc5170309 0x219a160c2c10596 0x16042824e65816e 0x138c27c4e678aba))) (q (q (w 0x39ae05b88689cd3 0x2d406985651819 0x39b60988e5c981b 0x2e6405a85650d09) (w 0xe6a2b2c0cf01a6 0xa4c022867f016a 0x24542b281011742 0x1e8c38286b112e6)) (q (w 0x26f430987af0f4a 0x12ac2b2c3b90e6a 0x119424380031cdf 0x11942438e6e9ce3) (w 0x34c03187ec9cdf 0x1ebc358810d025e 0x232c4068bf10c26 0x1244305843b1ce2)))) (q (q (q (w 0x2c40878c3e9ce3 0xdac6384e719ce2 0x10e46a687c50b9e 0x1e9438289730ee2) (w 0x1b6c1ea86130f5e 0x191424d84650846 0x31c625589650c72 0x12ac63884890ac9)) (q (w 0xc24d84651ce2 0x17f40b28d368acb 0x11f460689c498e3 0x26f41f88465098e) (w 0x24543d786b10e0a 0x2f62263c6130f46 0x217c3e285cf06d6 0x2c453286db0262))) (q (q (w 0xfc4232810d019e 0x1ebc3588705137a 0x219c30987a50ee2 0x2fc44308e6f098e) (w 0x182c21d84c710ce 0x131e2b288610922 0x21e418f82d91c8d 0x1ebc3828e591272)) (q (w 0x11942b2c3b90c1a 0x131c23f8891090e 0x8f412381dc90f3 0x21e62558878937b) (w 0x1874448875d0c25 0x399430987af0d62 0x21e4263826b0936 0x119425585648ebb))))) (q (q (q (q (w 0x159626384870006 0x18dc36385170f31 0x2f40558e59000a 0xc7c18c83d50872) (w 0x24e436d82910882 0x119418485650956 0x108c6c1875d0986 0x1ebc382800304b6)) (q (w 0x1e8c48a87a512e6 0x56a28bc4c70c1a 0x18dc35e879909de 0xb5c34f86850cf2) (w 0x10e401382c701da 0x2ec245898d04ea 0x1eb434889730a2e 0xc3d787a50f46))) (q (q (w 0x131c3068d8304b6 0x3b623283090846 0xb1e07688ad1cdd 0x2c405b8b0910e9) (w 0x24541cd80a1086e 0x1e8c35889730ee2 0x23d430987af0f4a 0x23ba076c0ed058e)) (q (w 0x9441a742c78bd6 0x3b60768b3a898f 0x12fa1ffc3ff0cd9 0x145e4d88abd0802) (w 0x26ca2b2c1f70cad 0x55413946378452 0x4c39c42cb8596 0x1ce6240880e8d3f)))) (q (q (q (w 0xa0a3aec20d0309 0x2cd44d042c7858e 0x27d23ccc5fb05e6 0x234c0e0487988ee) (w 0x15742de48d38372 0x6124d9c869129a 0xdbc70a49c5841e 0x29c05a86849613)) (q (w 0x167259dc439166b 0x138c1b54c0d8422 0xbfc1634d4d8ee2 0x3b63f480ec858f) (w 0x1fa63318e130671 0xce2709c41309b5 0x19fc3ad4e15978e 0x10e405580bd1cb3))) (q (q (w 0xe0c58d843c9cdf 0x39ce09d8d7c9ce3 0x15742c085f91c09 0x7a40ad4e7599b6) (w 0x39e61e883a69cef 0x236c1b68c7111a1 0x21542b585690a36 0x146e1b3830901da)) (q (w 0x10e446880a116ad 0x17f44684b57989e 0x96428d8c4f16ae 0x1dc42b5856d0e0e) (w 0xc2442a87a512e6 0x18343d189d70846 0x350228dc0ed10da 0x10dc62788d10bfa)))))) (q (q (q (q (q (w 0x193415f88eb0142 0x21b414b88830ace 0x249c3b8830910aa 0x184c3d2870704b2) (w 0x15ac211856d0a36 0x2f7c4684b5781da 0x201a638c14902ca 0x284058828705fe)) (q (w 0x2d5c47488eb0bf6 0x1c1c12c82971106 0x31c42b584230ada 0x146c30987a50ee2) (w 0x3b4184885510da 0x18346b987a48613 0x3b42b5856d0846 0x25ac55040ed8612))) (q (q (w 0x20bc29943099b9e 0x202a417c5590a37 0x17d44e3496b8162 0x126c4644aa18abe) (w 0x31c6058880e96af 0x20024fbc42313ed 0xf5436d4d418162 0x39f62ac8aa69cf7)) (q (w 0x2cd273fc1611431 0xaac51384391b6a 0x108c37e870312e6 0x3a0e2d2852e9d03) (w 0x1eea742c4450871 0x398a743c4150836 0x247448a8439016a 0x1aa43538973090e)))) (q (q (q (w 0x108c0318931127a 0x36c2731c11506da 0x2a940674e89825e 0x1faa745c4230872) (w 0x10ec22f8e631d12 0x23cc73688871cc7 0x2c7400180ed1076 0x3a3612787ea9cdb)) (q (w 0x39b4747c47f1191 0x39b60768b3d01da 0x241a748c5ab0b81 0x202a695c4991a56) (w 0x31d2749c481135e 0x3a5615f82ff12d6 0x3a544a1895911e5 0x253c18780ed022a))) (q (q (w 0x3aa74bc0ed11e2 0x26744798323095a 0x274c098880b021a 0x28aa74cc8871192) (w 0x241c5138e930f9a 0x23cc1a58499060a 0x221c179899d04a2 0x3a5c4788a2b9d32)) (q (w 0x2d82736c0ed1cda 0x5d453d88df061e 0xba417d823d0376 0x229a74bc83b1512) (w 0x2fc0e181bb008e 0x337c13f8901137a 0x59441d855d1d2e 0x337e513839a817f))))) (q (q (q (q (w 0x1bf438189730d5e 0x11041c188de9d2f 0x108c05f8b3c9d33 0x2fe73680ed11aa) (w 0x2cf274dc0630fd5 0x221c74780ed1ca6 0xa3a05fc0ed017e 0x268444383111d2e)) (q (w 0x28412c85eb11e6 0xbfc13f828112b2 0x140a74ec8d50bfa 0xa0274fc5810aba) (w 0xc3c74a828f04b2 0x23542fe811f1d2e 0x772750c96b1016 0x30c2c78d7f0436))) (q (q (w 0xd2c2f582670ca6 0x4fc4c4827f0502 0x3a74750888705e6 0x23540b285fd1076) (w 0x772061c0ed11e2 0x120440542678b1e 0x39b405f80c29aff 0x47c1888c74817f)) (q (w 0x39b61c18aae8187 0x1a1274ec5ff14fd 0x125e24b83b91172 0x17dc14285e50c45) (w 0x230245cc1650abe 0x12044654ea188fe 0xa244e08b369d47 0x27062cb852e8513)))) (q (q (q (w 0x2fa59bcc19051d 0x5d40df47638ec6 0xe9c2cb8a6c9833 0x1672536c3831b0a) (w 0x1e4c3318a890406 0x11dc36f8d49100a 0x18bc220837d0916 0x15e45368df71062)) (q (w 0x108c54185770af6 0xdb415f86010006 0x3a946e788e09d4b 0x24fc39587730f7e) (w 0x1d243a5891513ae 0x108c1b684390e8a 0x2840ed85610c02 0x1d8c2fb85e5050a))) (q (q (w 0x79c5064ea5817e 0x28dc01e83110672 0x193417888e706de 0x25cc49388030872) (w 0x1d4424587190e0a 0x233c3178dcf0eb2 0xc21188d711b2 0xa1475280a1057e)) (q (w 0x17942ff860103b6 0x76e05f85f70ec6 0x2c6a473cb350771 0x36046da838500ae) (w 0x9641418a890406 0x108c7408293051e 0x31866308758941b 0x22041888a0d0339))))))))) (q (q (q (q (q (q (q (q (w 0x2d44c3880505e2 0x261e05080b1014e 0x1b2c33189c50529 0x15ec2bc83b91a92) (w 0x241c27e837d0946 0x24fc3b98db50882 0x1d242e78705122a 0x10e44e1874d0e8a)) (q (w 0x1e746fb862f130e 0x5042fb80030846 0xa561b686010292 0x52414a879d11c1) (w 0x1d8c0ed81930c02 0x2c2459d41db817e 0x12a425182ab0306 0xc444c08ba10526))) (q (q (w 0x122c4018e5310fe 0x289c38289730f9a 0x18bc6e787590ea2 0x76c46b88d9119e) (w 0x108c3b185ff0c02 0x235a14ac0bf0006 0x76e14a81db1d42 0x3a2a14ac45d1ae9)) (q (w 0x1d12155c0b1023e 0x201405884390ed6 0x108c2ef8df7135e 0xdb46de85f71cfa) (w 0x15dc4f282848d97 0x1dc421c84f50142 0x1e743a8814912e6 0x1b2c27183830882)))) (q (q (q (w 0xdb405f85f70846 0x24542b746cb83b6 0xe2423c856f923a 0x47c0678aaf0d4e) (w 0xb1c40147638846 0xb1e2fb80a10162 0x200c43f82bf0185 0x17dc4d7899f0caa)) (q (w 0x1dae2ef8dbc8187 0x1d8c40140c38186 0x18e44b289af10fe 0xf541b780c311b2) (w 0x373c3a889730872 0x108c2fb8e7d119e 0xc0ed86cb058e 0xe460440c3817e))) (q (q (w 0x29fa01cc5070a06 0x76e45c80390bc2 0x1b2e0b2855f0bee 0x17842f280390509) (w 0x2fc36580c28ec7 0x30e2e58662817f 0x1102365c3111285 0xf5c59048b986f6)) (q (w 0x177c311437186e2 0x21aa4c3c5f7133e 0x2c6c6e7499f876e 0x21d24e2c86b1136) (w 0x283605f89e5963a 0x1e7418481491831 0x15844cf8a7f8846 0x21c450685d910d2))))) (q (q (q (q (w 0x27124cfc0ed017e 0x28344cf8053076e 0x3b44388a770bb2 0x21aa4cfc0bf0846) (w 0x21c42b08a7f15f6 0x2712506c0bf01da 0x267c506805315f6 0x21c4439886914ee)) (q (w 0x267e21180bf01da 0x267c4398aa113c9 0x267e05f80ed10e2 0x5d40298561037d) (w 0x1e7418489c50292 0x21c4211886914ee 0x21d24e2c86b01da 0x271455089e595b6))) (q (q (w 0x21c44cf85f31cfa 0x217a05fc0ed017e 0x217a4cfc7f705f2 0x192c2b849c59a56) (w 0x1b2c443457185a6 0x2fc14d80ed052e 0x2cf473188c88d97 0x235414b888701da)) (q (w 0xaaa506c0ed0536 0x18e4477880b06da 0x221c506894f11e2 0xa6c47988d5052e) (w 0x2fc00186cb01da 0x23ca477c47f0d97 0x23c417f8d2b12c6 0x221c3658d7f11de)))) (q (q (q (w 0x3b405f829b052e 0xdf46e88e568d97 0x258e08a8e8a91df 0x3a243f581251261) (w 0x10e2498c43b08be 0x3a6200fc0d1003e 0x1a9c0ba89151b5e 0x2b6c49e859311e6)) (q (w 0x43409787eb00c6 0x117c59e84d90846 0xa5c44384910876 0xc3c14d80ed1192) (w 0x3b414d8297110e 0x221c59e84231262 0x3b414d88c9052e 0x2264478493188fe))) (q (q (w 0x3a544ca4a0d81da 0x23c4506880b023e 0x1b2c498830f01da 0x2fc14b829b110e) (w 0xe1458d46cb81da 0x2c6c22049319b6a 0x2cd41dc837d141b 0xcea53fc4231262)) (q (w 0x35ec388876f0ae2 0x1a0c1dc86c111de 0x29fc0648057166a 0x29c23b84870846) (w 0xa7442f8437016a 0xc05f80ed10e2 0x36022b8c6cb0326 0xdcc2b74aa1807e)))))) (q (q (q (q (q (w 0x24b474586a707e2 0x15c408a80cf155e 0xc211848708ee 0x3b4438829d10be) (w 0x15be3658869017e 0xb7a2b8c41f0fad 0x350a16fc10d024a 0x2c763eb8b1b825e)) (q (w 0xf4416f89e700c6 0x124423288ef0db6 0xa7442f80030846 0x2c4532887110ce) (w 0x10dc07680bf0d96 0x1c142bb8b369677 0x35ec3ac894b0ede 0x2cde0768907170a))) (q (q (w 0x15bc43484371676 0x173c1b84b3b8d96 0x23bc38286db051e 0xaac59b874d08ca) (w 0x21a4211836d164a 0xa7442f80031676 0x1b2c438856f017e 0xa7442f830f01da)) (q (w 0x1b2c05f80ed10e2 0x2f9c0f1823686e3 0x1c44382833d0676 0x23bc2208d7b0eb2) (w 0x1a0c1dc86eb06fa 0x3240318057166a 0x29c05a843714fe 0x32623b84870846)))) (q (q (q (w 0x2c242548bf51c3d 0x1ac43bf80d100ae 0x2f6c22087590eaa 0x5d4275842312c6) (w 0xa4c14785cf1c1e 0x11dc0648e971742 0x88c50e40c9861e 0x17fc4ac8af1140a)) (q (w 0x205c248894310ea 0xdc406488730bea 0xc438829d10be 0x3b405f86cb14ca) (w 0x2b444ac44378326 0x2e146bd88750e22 0x32443985f5086e 0x21c414e885f06e2))) (q (q (w 0x64c00180bf01da 0xb7c43344378d96 0x2f6a2b7ce8b0922 0x3a5c08f8d631742) (w 0x12a42b783690db6 0x35f22b7c4650192 0x2bc450286eb8446 0x250e2ff863911df)) (q (w 0x205c248856f10ea 0x21c406488730bea 0xdc421b8e0f01da 0xc05f829d10be) (w 0x3b436588710326 0x2fc14e885f061e 0x32607686cb10e2 0xf641b8c16706ed))))) (q (q (q (q (w 0x19442f386810a06 0x360221bc5f50abe 0xa4c2208497008a 0x1c4448e891513ae) (w 0xcec10180a7016a 0x195415f8a1d18ea 0x264c43987f70c72 0x11fc240847d08e6)) (q (w 0x4a440b80030846 0x217c0648d2b10ea 0x3b405f8871053a 0x1392064c6cb0326) (w 0xc3c06444978b12 0x1b2c438829d10be 0x76a05fc0ed017e 0x1eea064c55f02ca))) (q (q (w 0x2b720edc4b30972 0x2d4401c44e58922 0x47c736456f9ac2 0x17dc14d80c88d97) (w 0xbd42d48a6e8193 0x139c1db496385ca 0x77453d8e8294ff 0x2cde2f3863d15a3)) (q (w 0x1c143bf8cf9051d 0x165c6e787590eaa 0x17fc5788a05060a 0x1d444b98cf09677) (w 0xdb42118dcf0f3a 0x9bc27c4bdb89c6 0x25cc3b887070872 0x30266da8e6e97eb)))) (q (q (q (w 0x2c8260cc3151c29 0x15c0684cf18142 0x35261bd843c99f3 0x1d126b0c5970a61) (w 0x9b621c89c304da 0x385625483891a19 0x2454357874b0735 0x24441cdc6ef0dee)) (q (w 0x17542f085069c3f 0x1d4e57c87529caf 0xe14498803f1561 0x398e10a819095f3) (w 0x3622736c1750521 0x3a0624d8e6f861e 0x121c74ac477132d 0x3a8627784389d33))) (q (q (w 0x13d22b9c5730af9 0x138c1b68bdb0c8e 0x108c6e787510ee2 0x289c6aa8c0897b7) (w 0x1c0c25584a512e6 0xc3c49c8d890dfa 0x2294167842315d6 0x3b405f88f1110e)) (q (w 0x355608987ea9813 0x12443f581131259 0x2dc59e84d91d12 0x3a940988b3c9d4b) (w 0x3a9621d845f01da 0x3a3a753c2bf1221 0x3a9605f80ed1d4a 0x241c51387cd0129))))))) (q (q (q (q (q (q (w 0x3a944784095895a 0xcea604cc0901da 0x12b46c34bb19762 0x2baa6c3c3231272) (w 0x222c575c0b7059e 0x387a752c0bf1b0e 0x4540674e1f816e 0x220427083b69d53)) (q (w 0x21fc51b8bdb04da 0xdbc738426d8846 0x22bc440815b00ba 0x1a843708daf0d7a) (w 0x24e4148831f02ea 0x13ac1cd8e9714fa 0xb2416c864904da 0x2dc0c984231c3e))) (q (q (w 0x2bac05f848704b6 0x302405f8ea50006 0x29b42bb8b2082b7 0x2474236426d89c6) (w 0x454067846d8d4e 0x56c4448649816e 0x1564314415b817e 0x250451487c495d7)) (q (w 0x29b62b08a6c9283 0x2f6e2af85f50c45 0x29ba72fc1311cbd 0x122c4004e718446) (w 0xd440e68e709d4b 0x2b62738c1311622 0x39f41bd82910bb2 0x2014220825b0c02)))) (q (q (q (w 0x1d1448a874d0e0a 0x5040a181ba95b3 0x244416d8ad89d57 0x10e43a68691053a) (w 0x158405b842306da 0x11747558e7104da 0x10ec2b082510c52 0x1d144eb84eb053a)) (q (w 0xdb421c87490e56 0x5ca136c0b70846 0x1804417402f805e 0x3024136815a82e7) (w 0x43454a426d817e 0x2b660868352905f 0x3a5c15f8c871271 0x2fa643c0b71c3e))) (q (q (w 0x122c4014e719b0e 0x230441688d91cbe 0x4341a64ead853a 0x2abc757c2bf060a) (w 0xe0c70f8e97051e 0x39f44e388e304b6 0xa74756855f0bea 0x56c05f8e71016e)) (q (w 0x9b623f826d1812 0x24e466b8eaf1221 0x1d3438286b10d22 0xe6c5494e71853a) (w 0x188c72b825b0292 0xd9c33a855f0bea 0xa742118e710872 0x2dc1368c0902b6))))) (q (q (q (q (w 0x45c496415b817e 0x37f2136c499016e 0xeda1c4c38b0712 0xdec6b04c098bb2) (w 0x251424784389ac3 0x1c0c4db8973144e 0x96c211828f0dfa 0x1f4e3e98906891f)) (q (w 0x2ac272bce7b0871 0x7721c5c1830716 0xc1c71c4e718b12 0x1294187848e9c73) (w 0x336c2f38e9e891f 0x8ec0fa4e7b8bf2 0x3abe2568e0e9d5b 0x18ec20984190159))) (q (q (w 0x336c73d87fd1cea 0x1ff632480be815b 0x285216bc2d71221 0x3ac624888c90876) (w 0xc7c4db82d70dc1 0x248c35488af0632 0x202c087861d0912 0x72a16bc8a51d62)) (q (w 0x3bc153861d83d2 0xa444888a7d041a 0x1f4c3ac87050d22 0x96c16b892d120e) (w 0x2fc05b815b0c8a 0x3be07687fd110e 0x49c1828e8d069d 0x126c49687d3021a)))) (q (q (q (w 0x96c240880b05f2 0x2dc3fe888701de 0x3be0ad80bf01da 0x33a085c0d90215) (w 0x1dc44f9415b8d4e 0x2fd431689f2915f 0xe0c4a049f38ee2 0x1dec2bb8a6c97eb)) (q (w 0xdb44f98b210e4e 0x27ce2f9842309c6 0x3a7a536c9a304e9 0x157c5864e8d8282) (w 0xafc0a481bf069a 0x244453e817500a6 0x1a444b9829101a2 0x1d4418287050d62))) (q (q (w 0x10fc3e9810d0eb2 0x96c05b8423125a 0x19543488ea69d63 0x3ace211843f0eb2) (w 0x3ad605f84ad1d61 0x210c64382bf1d59 0x17cc2118b3b1c3e 0x2cec4454eb7817e)) (q (w 0x12442118eb51d6e 0x238a59dc0bf1d62 0x387c15f84ad12b2 0x39f405f8eb11676) (w 0x12b47594b3b8be6 0x179c0a48aa29d63 0x1d4432a8a7d12e6 0x373c43f89750736)))))) (q (q (q (q (q (w 0x2dc2f9842313e6 0x182c0c98e1f057e 0x25d605f8b3b053a 0xc6c1908e250309) (w 0x1a4449c829114fa 0x2c3457c874d0e0a 0x2dc21184eb06da 0xdda4f9ce1f04b6)) (q (w 0x34dc4da8173000e 0x29f4148814902ea 0xe6c74b84e702e7 0x22042ac89f310fe) (w 0x2dc2f9843b12ea 0x2cec14e825b0326 0x1bac3384975817e 0x26d624886eb8cda))) (q (q (w 0x222c31c85ff1d66 0x2cec14e881b12ea 0x7d24bac5f3017e 0xdb44df49f3842e) (w 0xc8c3e94aa382a2 0x34de22e8d169677 0x38961fe83f709b5 0x2d7275ac2bf1329)) (q (w 0x156c4674b5d881e 0x12446c44eb78aaa 0x2dac4844d89860a 0x16de2db8b709d73) (w 0x26c275dc4810fe9 0x3af631c866f0802 0xa2275fc2990f31 0x1dfc6df428986da)))) (q (q (q (w 0x1d443aa87710e56 0x21a453b8a1709c6 0xe0c211884510ce 0xa6468089fe9b7f) (w 0x3b0e501885e9d83 0x29ca415c82b1949 0x13bc4284a73824e 0x34453e8439032e)) (q (w 0x174c358869112e6 0x18b43ac8751144e 0x96c75989071412 0x34da277c0b70846) (w 0x174e26185f30876 0x32c2124c249069d 0x246c4224cb18532 0x130c21d8cb110d6))) (q (q (w 0x174c13684990be6 0x173c4e1426d92ea 0x13ba658caa30ba7 0x34de13585f31726) (w 0x3b1605b8e971271 0x96c05b84231545 0x1a9c3718d6a9547 0x19c53e80d10296)) (q (w 0x2a8c74b839b1ad7 0x96c762831b0642 0x34de69b80b70846 0xc840c281550ae9) (w 0x24e41488a7d0636 0x2be43a687050d22 0x2dc211836d0872 0x317c53e418584b6))))) (q (q (q (q (w 0x21441cd84e70b02 0x155469b81850aeb 0x61628680b70be6 0x29f4358819701a1) (w 0x241c1cd8a090eb2 0x65e05b842304b6 0x35aa504cc61120d 0x3a5c1cd831b0642)) (q (w 0x2dc211825b1d8a 0x5441b68cb095f3 0x2be657c819698bf 0x318605b842318be) (w 0x1f5431e83050491 0x18c32a810d1272 0x371455782bf1d2e 0x214c40983831c3e))) (q (q (w 0x2dc2f9842318c2 0x12b45044185830a 0xd5e1ab8b088493 0x219c22e829912f5) (w 0x7745358e8292f7 0x356c2f3863d1c12 0x299417c86550262 0x17cc14c861f102e)) (q (w 0x345c2f98afb0142 0x11145924b098be6 0x32c6275806718c3 0x32c468bc29913fd) (w 0x19c1244cb189d6 0xc22584cb090493 0x34de435830982fa 0x34dc14c82f30511)))) (q (q (q (w 0x356a6b5c0a10846 0x38263228a65129a 0x35ae0508d6b1d7e 0x3b0475fcdc710d5) (w 0x10ec4bd8b091ad6 0x21124bdc1850846 0x9b40c2897b1d82 0xbdc6a9418592ea)) (q (w 0x9b65a086810a06 0x25ee256810f1259 0x6142ef85f31d61 0xa641798c2e9ad7) (w 0x30bc69b8868985f 0x2cea758c6010846 0x382475f4b3b895a 0x3ac42758ce70846))) (q (q (w 0x25ea704c6010bbe 0x25d47044eb18162 0x25ea704cd6b030a 0x26bc38f87f50142) (w 0x35ac704884505e6 0x25d40c285df0bca 0x26c462f88d8830b 0x17cc21184ef0922)) (q (w 0xdec55744ef816e 0x5f44718afd0202 0x124414889b102ea 0xc1427781971d2e) (w 0x2dc0c2825b1d8a 0x345c43a419792ea 0x357e2f98d5e89df 0x21a46af8a651961)))))))) (q (q (q (q (q (q (w 0x2e7467b4cb18c72 0x13bc658829905e6 0xa6468044ef8be6 0x12446fc4cb190ea) (w 0x24243fb89b1021e 0x26c631c88171abe 0x13bc6588b6b12ca 0x65e0cb818512ea)) (q (w 0x32c612d8e970521 0x37dc6af8dc9101d 0x108c0cb85df0bfe 0x3a9c4ac4197830a) (w 0x33c35489b70be6 0x357c3fa80b1021e 0x25944224d6b8c72 0x6140cb885d1ad6))) (q (q (w 0x924423418592ea 0x65e0c280b712ea 0x2dc42380671411 0x17cc4da818512ea) (w 0x65c44586391036 0x65e0c28ec3030a 0x3b0c4dac0b71961 0x65c300888102fa)) (q (w 0x6164ba8185108e 0x23440cbc36d1641 0xa241b68cf092eb 0x159c2118d0111a2) (w 0xa2614c82f30ad6 0x1bf40688c3b14f9 0x31dc38386a70dde 0x15b414e885504b6)))) (q (q (q (w 0x236a590c0b70ad6 0x2f6c2a888551b8e 0x2c84311819711a2 0x15ac2b385f30846) (w 0x2843cc4197816e 0xa240cb886c9877 0x23b20cbc1851106 0x15a40cb85ff012a)) (q (w 0x19ea04ac1850ada 0x1624484418582fa 0x17cc21d8abe832f 0xa2626180950a72) (w 0x25cc53e84f10871 0x241c3ac87510d22 0x1102278c0b70846 0x1ac448a80d1073e))) (q (q (w 0x10e463bc74d0e8a 0x108c05b8cb186da 0x2114584886a99e3 0x33c457c4b0990ce) (w 0x37242ba88529b93 0x1cc458480b719e2 0x17cc1448623053a 0x35ca144c0950a72)) (q (w 0xa443a8862d0a1e 0x3a5c1cd8dcf14da 0x151442280b704b6 0xa7439884230512) (w 0x25429c85f30c46 0x15d654780d08513 0x26d40a8819f14fa 0x188c14e84ef016e))))) (q (q (q (q (w 0xa2404a85390be6 0x35ac422419f89d6 0x66453e44ef90ba 0x66605b89b50736) (w 0x1cc414e828909de 0x25429c85f30c46 0x21a45b589b0936b 0x13bc0cf89b510ea)) (q (w 0x17cc311829d0e62 0x67e14480950a72 0x217c05b8c771619 0x13ac2a588471392) (w 0x2e4a144c5390846 0x5ca277c1931406 0x17cc21d8e970736 0x217c12d80b709ce))) (q (q (w 0x21fc27788471392 0x67c04a85390512 0x217c75a8e1e82e7 0x22042a288471392) (w 0x67c144887f02e6 0x11720b9c0950a72 0x2c4658419f8876 0x2542118d5f100a)) (q (w 0x14f40b986010bbe 0x2be44294289812a 0x254414c829d10d6 0x13be3008df7119e) (w 0x664434894d04d9 0x177c29c85f30c8a 0x66614e82990bc2 0x14542878d731b19)))) (q (q (q (w 0x3a5c49c82910cbe 0x211405b825b1d66 0xa6414e819910ba 0x17fc2ef85f30846) (w 0x434557419989de 0xafc1828515069a 0xe6c13a89390522 0x13bc05b825b1d2e)) (q (w 0x2540b982890332 0x25444c3886884db 0x66413680950a72 0x6660b980950512) (w 0x1804440853d0129 0xa7a136c1730332 0x29b2144c1931406 0x217c05b825b0736))) (q (q (w 0x17cc14488470536 0x5ce0b981990bbe 0x5cc136895110fd 0x2c8443641738332) (w 0x180455387310333 0xa640cc426d8846 0x145422041998846 0x35cc37e87510522)) (q (w 0x21b2144c42304b6 0x14f4468828919ce 0x236c0cc86230bbe 0x15b42b5888304da) (w 0x17cc04a853902e6 0x1b546c48adc812b 0x16bc57b895882e7 0x20ec5b589090d1a)))))) (q (q (q (q (q (w 0x324470d41998bf2 0x139c2fc85810a9e 0xddc17b8dc084db 0x1404281803b1aa6) (w 0x139c2fc85810a9e 0x1b540cb85bc8513 0x58a0cbcce50b42 0x140c280839b82da)) (q (w 0x152c46a84e70b02 0x120446444ef8a72 0x17e4756834e8cbf 0x213c2a488c0930f) (w 0x26d62fc8a429363 0x51c4098549105a 0x2362501c5390282 0x16bc3464a439b96))) (q (q (w 0x29b62d7852e8d1b 0x140c28082f30735 0x17e427385810512 0xa2629c8c9910a2) (w 0x16040b381630a01 0x58e2fc84e71d3e 0xe6e29c8197149e 0x2a9e21d8dd7120d)) (q (w 0x2be613581930545 0x2c26472849905ad 0x23540868305130d 0x2c24278892d0fa6) (w 0x3bc05b883b04b6 0x126c16b498791ca 0xa5c04a8a2a85af 0x29944bd4a2b91aa)))) (q (q (q (w 0x25ee17982f91016 0x2bdc17b89090d19 0x2c262fc88d48d1b 0x10ec5ab8a1512d5) (w 0x13c45844a158922 0x239407782d71d66 0x13c614b899c85af 0xb5a4bdc09512f5)) (q (w 0x21c44bd88f30c72 0x241a4bdc09505e6 0x39dc48849eb93d6 0x2c8635e8b0d94fa) (w 0x30ea26bc4d70c21 0x2dc26b4b57852e 0x24e41828da496d7 0x2a3c13c4c3b8c72))) (q (q (w 0x317e2a58c5e98ef 0x25443880b70491 0x2544bd89868493 0x254438824910b2) (w 0xe8c1cf89688493 0x2bda4b4c0ed1412 0x9440b185bd0b4a 0x205c5c0886b129a)) (q (w 0x2dac0b1c5390c8a 0x15342a385410512 0x312a124c24901da 0x23224bdc36d0ee2) (w 0x1014264849109ba 0x34c5dd8907021a 0x25ec35487270ea2 0x108c1b68e850142))))) (q (q (q (q (w 0x1326033843b08be 0x246c4b5826d11bd 0x235425680671412 0x25412482f30992) (w 0x151427788de84db 0x33bc55544ef8bf6 0xbcc277826c930f 0x15ba136c0950492)) (q (w 0x28ac2b7c29702ca 0x9242fd82f30a72 0x2394136885901de 0xe6455740ef812a) (w 0x262c0868b571d16 0x151c2a682f30512 0x3be12480ef01da 0x23540cc8dc511bd))) (q (q (w 0x2dc211806718be 0xb5c42c424990e2 0x92631c88710492 0x237c6e28a151235) (w 0x108c26488d50332 0x92417984ef00ce 0x66427888588333 0x3bc04a88f30492)) (q (w 0x3a5c61d88e28333 0x20cc4b484910736 0xa242a08163016e 0x66407685470a9a) (w 0xafc70f424981de 0xa242a081630492 0x664076854d0a8e 0x15bc4ce88d882c7)))) (q (q (q (w 0x58c2fd82f3052e 0x15342a385390512 0x3be077819901da 0x58e0778d8710bd) (w 0x217a0ccc2530b89 0x58c445863902e6 0x14ec665417381de 0x222c32281731102)) (q (w 0x25444380ed02c6 0x29ec536416381de 0x3b20b9c60503ba 0x25407788870a8e) (w 0x9b62a088808493 0x211c0b2850309ce 0x92443f85810a9a 0x3bc44380ed0a72))) (w 0x2560b185fb012a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1531377810436947973),(20,130868728892618215167950853),(21,7674638256168252850309),(23,4706083584322330994628697534021797),(25,8043627195132965789829),(27,3568538476257635046128936893837132156448686086),(28,9003056068993060470933),(33,169328817643549),(37,13825794191),(39,9076798002144061571207),(42,93702672753690471725080583),(50,77078356160925530878091426),(61,4505186139058222038194041398178581904028205062),(65,8120434708),(68,6494006103054195196039),(73,15975249690491451768851),(74,16979255360),(75,544992734080368693),(77,1400689310483333182),(78,21542477832),(79,63475284052849770200481939),(81,1823994134915096582),(84,3911061060683189886982),(86,76473007712826535630413980),(92,1099008066954502340),(95,761166618121920564),(97,1720444884026376243),(100,136904567070889),(101,7564011834922329391249),(102,3837377668279762657288),(107,1148554809681100897),(109,421967749281312230811522467259221696200708),(110,1176501089039917271056484411686916),(113,38387453493361538668937248),(114,1130525566757953671),(115,1148557009912447198),(117,3726665689087219073053),(118,8121024599),(125,9335174032859279843512),(131,1139547610493419735),(132,1026920227353051177),(133,5801467373239612149856074912120846),(155,206716307038249),(156,20737630312),(157,1108012515215138985),(158,71939646596776409890603142),(159,1031430430090764457),(172,10773132750418941878276),(173,27649114132),(174,10773348927599706152964),(183,810742502202318980),(184,1026915284316102788),(185,631419546256495266526410383522),(191,2150190453584585897409895756611588),(194,170432825974825),(198,1062977069301235887),(199,105014636109975),(200,126455515504774),(203,9408979015856448610466),(204,1062977069368287377),(206,572025878461734977),(207,15034163287),(213,89464348029149190027550728),(215,3025572305851933671444),(217,15089936610131060293671),(218,73751411787513494880026761),(219,73753072026006976002859156),(229,307041168638452088749129302044),(232,73752887558569537844977832),(233,1711437685778645052),(235,7221260807318735326679160785797124),(237,9408956494009484279928),(238,102266259734690),(250,9335151482972084224162),(252,140204712960188),(259,108210298305266000442286118),(260,8120705074),(270,4624929188316085767854326434472084),(299,11364333886018043682836),(307,9335119980315284979874),(308,140202632265903),(310,1035933475532513344),(317,138548935098465),(319,846777897163456660),(324,76471679290509012086063144),(330,1121519466880368809),(341,47833319743517),(342,9076798003793396162695),(344,124826092160020613624643610),(349,105015844151461),(350,1117020816129425449),(352,14905446628856040955950),(355,76473745596095884914622485),(357,11363649248705133297709),(366,262462633392378466706752110620),(367,8302034731246983479329),(370,869298643609600157),(382,16980025517),(388,463926292795506729),(389,14905541226988472623148),(393,175926222905361),(398,210015244501051),(406,17047224511),(407,25233924199),(416,33551602663459632861003820),(419,170428463538214),(426,80273342496835),(427,3911115110478472429574),(430,224307217989731),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(437,1603338648727339085),(440,1031436478075707557),(443,13691822212),(444,15302434948),(452,2150190460839210870385628521054212),(453,463918595878305799),(454,12027736550504854511622),(458,616568497283720817802066059390),(459,126457663250566),(473,7563957791726800871560),(474,604186074354943536045479108789),(475,140204444541154),(476,15053020595190753755202),(478,923326993851793540),(480,6287861445940891941744253690232848),(481,932334193106534532),(483,25300574246),(484,986377388634980484),(485,11363649245956354228265),(486,119860593524899),(489,37480722203630075017445425),(503,19931594760),(511,9408965512753544028359),(535,9187514495383337353363),(536,1126021967331434643),(537,119861130453138),(539,9335174027361990090921),(546,22884286472),(552,999917878962077846),(553,9076798003793396162710),(554,140204444541112),(555,1387141674136125469),(563,1477237857751433257),(566,18858123317),(567,9335065929974206136480),(578,229254952878133),(583,2515281263158860577162298609016852),(585,572017632325673008),(587,1148557009912037549),(608,1148545462288638128),(611,869299194304995488),(615,8255381566),(619,8120885268),(626,140204511649887),(628,15436906723),(632,1148557006153883817),(639,76473745600617077198487733),(642,1062977070777794724),(645,140203706269907),(651,77078356160942575187574974),(653,74357498236005668575559814),(657,131407277514886),(658,1062976519612530855),(659,9003056068993060806820),(660,1720444882952634419),(661,2150098843603384418182525842767876),(664,1071984270166769830),(666,1612349146651205673),(690,139104060022949),(696,1013424827203485712),(697,32947139744644019507281964),(698,20736802824),(702,1639370194458083372),(703,1639378441399271468),(712,73752924623204367514050724),(713,34087410860040),(714,1135037413527748780),(718,1648378493358686254),(719,1648386740299874350),(729,1144045712428351662),(730,631425893670531634183655588002),(731,9408947491206262562978),(745,31435797921615804134359060),(750,544992183921844265),(779,262472305868950137102397882384),(782,307041168638452088749129244700),(787,1121530463204942039),(788,136904768684216),(789,1121523865061171369),(794,123315119627687931564097602),(795,1441256895997812768),(801,74357940935341591244529842),(804,532533),(811,16980476092),(813,188022998622278),(815,136354475212829),(825,140203706269886),(826,138553766936645),(828,1751936540138848260),(829,20804788262),(830,15237379927543069704211),(831,1787965337157812228),(832,9187541525778134745284),(833,1823994134176776196),(834,1842008532686258180),(835,13134568226422340083780),(836,16980271292),(837,32644834507279763107266628),(838,9408979015304142626978),(839,15384953880132746117139),(840,3547445),(841,23019135029),(842,3350797),(843,18790744081),(844,15053002578593220976646),(845,3350799),(846,3481873),(847,981897982156013608),(848,1751958533056086060),(849,1071986468787191953),(850,14352044320389790793794),(853,3449113),(855,3514649),(856,3547417),(858,3383583),(859,153938137980948),(860,3514655),(861,3547423),(863,3252517),(865,3350821),(866,3186983),(869,463918594737283092),(872,1144034165945630846),(873,3481897),(874,140204712976574),(875,3547433),(876,14499618272979467206722),(877,307041169819174324852864073756),(878,1783483730447679532),(879,14942340130748496445506),(880,1819512527466643500),(881,1842030525603495980),(883,18790637576),(885,77078356178969070069858466),(886,3350833),(888,292766964349403156),(889,160950945671151468505186172948),(892,22884556836),(893,2548009),(895,3449143),(898,3547447),(899,1878068121400131634),(900,8120705077),(901,25300574249),(903,188023401332823),(908,3547457),(909,3252551),(911,9187347846801680384148),(912,3837138962656239288328),(916,3449161),(917,3481929),(918,186923755388981),(920,1121531562716307637),(921,14942295089804420415504),(922,14610298737421724516418),(923,80273342496875),(924,139648446742625),(925,1026900988382969956),(926,13134550210374361489413),(928,864771401797632064),(929,1134987379439861884),(931,3837292100988501655560),(933,3514709),(935,1071984269764190384),(937,314473646274736963223181312038),(939,31435871731117794966093862),(941,1783494179029631042),(942,10847144917140509089798),(943,1143994578694602878),(944,138551350796352),(945,74660172417272341780144292),(947,3514721),(948,963850593599782998),(949,1139548711145636009),(950,1035908187637710950),(952,3416421),(953,3481957),(956,25233924137),(958,3449191),(959,3481959),(968,1008886589873487968),(971,981897982156111924),(972,1139516820946329748),(973,657604719426961424),(974,56631627538468),(975,36573991008492343938850836),(976,107598382910851808959569961),(979,3121529),(980,881506399096678750456002289700),(984,126034354072493372836585513),(985,51177427936563469212387987540404125700),(986,51177427936563469212387987541813526534),(988,1715907196182986784),(989,1117012568181407864),(993,1121531005711491109),(994,20804280370),(997,16980222013),(1001,51682885484594),(1005,609136020754362200886062203014),(1006,175934545059905),(1012,63478060952964682481413056266532012092),(1016,19931742246),(1021,1441205211435089980),(1022,761166618121920577),(1028,13208422760010325221414),(1032,1261023839924658184),(1034,544968543817842724),(1036,238051180060713),(1038,25233924197),(1039,1441187619047702557),(1040,1071984270032773325),(1041,9408708773487171616928),(1043,1878058225996939300),(1045,609138741206458775317888958598),(1047,10805567541),(1049,89618654216292),(1051,423386198426787848),(1052,123709555335328),(1054,193520556818512),(1056,13691822245),(1061,20804788277),(1067,84628718488134521172017184),(1073,4464580473187864035348),(1079,2251609936497483573855380341899308),(1084,309518561424008528358850183214),(1090,207264452108353),(1095,4464580475937247166496),(1097,572023677492101152),(1099,4686017987456105152544),(1100,139103590326429),(1101,1035926876180766772),(1102,544988887064920134),(1103,792375319292019495444523851813),(1104,1148547662855143593),(1105,9408979023552426016954),(1107,1116972980930379896),(1109,14648255077280830210052),(1111,1032518466546568746906407419972),(1116,188029843726418),(1123,4464580493529634553916),(1129,455616342612931225477283119236),(1134,14647012061239258005510),(1139,32039854985043497655115782),(1141,66527433334804),(1143,631425893818128133912151179426),(1147,1148555359436914878),(1148,170978420686877),(1149,1540287703718486098),(1150,292768064666484768),(1151,11363757359285445885972),(1152,6936804533563372576901),(1153,1720444885033271358),(1154,210015244755038),(1155,22952001623),(1156,1148524020670759074),(1157,8486317494716502687772),(1158,423386198426517512),(1159,53332152991752),(1160,20670021685),(1161,9408812373322977894598),(1162,3383639),(1163,2810185),(1164,13209264929842041241638),(1165,56631157776425),(1166,3383607),(1167,2547993),(1168,34088417493012),(1169,4161183776),(1170,14093884498192559104071),(1171,3416445),(1172,229252738285621),(1173,8043501078399339872396),(1174,51682885238804),(1175,154487692648530),(1176,3837314625583708176391),(1177,194072325898302),(1178,15053106172379766816834),(1179,14020088513049668362285),(1180,20804255797),(1181,140204713124076),(1182,18791014408),(1183,3383679),(1184,47833453961266),(1185,9408979025203170099362),(1186,1387144422915194909),(1187,1387154319325175837),(1188,126456656355462),(1189,8707673920001390084148),(1190,1067452076055625780),(1191,134702322122872),(1192,139104932896952),(1193,13208364209916567396422),(1194,3137913),(1195,3137657),(1196,140204713083068),(1197,188571747647508),(1198,186923755429908),(1199,13540387581146570522690),(1200,9408974512256620175567),(1201,5172638440837085912009845668855965),(1202,140204712665269),(1203,125907236135081),(1205,136349911810069),(1206,16980475965),(1207,8120434696),(1208,13135613061535889653780),(1209,3416405),(1210,68912756696696125532028948),(1211,1139538264443338948),(1212,19647332235247982129446932),(1213,126039851594102634177167461),(1214,1148554809747972277),(1215,2150190453584401461496005454520324),(1216,1720444884831944769),(1217,3137857),(1218,2629943),(1219,9335083931727190958242),(1220,869296994543542434),(1222,169328347742228),(1223,1139514621720789020),(1224,136905774579798),(1225,136905640345652),(1226,16980418748),(1227,262470492037476332793191841836),(1228,1121530462735098040),(1229,9002857885867424587923),(1231,9334903780586948034588),(1232,139104999710901),(1233,139105000128573),(1234,3088693),(1235,2531449),(1236,66524010545172),(1237,66524816064560),(1238,139653278580805),(1239,139104999612573),(1240,8412724196295184293984),(1241,71937727887663422805671988),(1242,1139538264443338916),(1243,3416373),(1244,175930383802428),(1245,16980222140),(1246,102266461036706),(1247,3025572302003441532948),(1248,9076843046387410321519),(1249,31435797993681095894532116),(1250,7084360442062893146164),(1251,1148554810553598136),(1252,1121531562716209321),(1253,16980082797),(1254,3449209),(1255,68727597441053),(1256,544992733879042077),(1257,1139516820744904864),(1258,66526292508692),(1259,3383655),(1260,1720444883154198590),(1261,1139541563179573456),(1262,1139532766213980314),(1263,186921540542484),(1264,1148554810553467064),(1265,70126220762169645747732615),(1266,139650057035828),(1267,468418346275307528),(1268,27716370470),(1269,8120942679),(1270,1396185707835703334),(1271,257511175503540295367743766536),(1272,17114833125),(1273,9335151484622089887906),(1274,274854729019115366590001463342),(1275,69827377684545),(1276,1121530463137865944),(1277,1441221704109391904),(1278,31435650401713008196976648),(1279,9335079428127295185064),(1280,8781695128560922337447),(1281,1139503075641204841),(1282,1148557009711120606),(1283,3137847),(1284,51682885140488),(1285,292768063861030920),(1286,3837314625583842885640),(1287,1139514621721690274),(1288,1720444885033271361),(1289,169328817643556),(1291,12618144956902162448454),(1292,9335097462319832473764),(1293,170428463489062),(1294,1139514621251829917),(1295,10920940922625371480072),(1296,257522057164172478927826354196),(1297,95668787273862),(1298,109413085282471),(1299,3514711),(1300,2810167),(1302,89464348029142593159110694),(1303,186923621056532),(1304,76473634987712128990462130),(1305,170432825565222),(1306,126035018141776923609833493),(1307,125357211033664),(1308,117661570228358),(1309,9003056068993060806852),(1310,188022797295686),(1311,8781695134059420057773),(1312,130857454665901),(1313,9371972902526926135401),(1314,2924887),(1315,1720444885033214017),(1316,170980367065158),(1317,9408970004258610659534),(1318,9298230997419579539660),(1319,1144039658134380649),(1320,4685864852974482112550),(1321,98966516277300),(1322,101716705206406),(1323,1148555905367113890),(1324,37783433354935644885319712),(1325,963849490866184201),(1326,1071984268556165296),(1327,3514697),(1328,130857454641328),(1329,66527432966161),(1330,12080873493),(1331,869298094524981415),(1332,1008898681883779112),(1333,869298093920936096),(1335,9298230997419579277484),(1336,1477236207812902953),(1337,153938137784337),(1338,544991085618315332),(1339,125356405727284),(1340,139101979713693),(1341,1040433780048076967),(1342,20669964324),(1343,140204444541157),(1344,108210298332288151586324518),(1345,940942028867007175288410374204),(1346,169333179818037),(1347,869298644079460514),(1348,851279847053607069),(1349,105565935485101),(1350,7121289990348714778769),(1351,2531609),(1352,21475369020),(1353,169328347856932),(1354,8523259936),(1355,3837283092687319367688),(1356,139105000169660),(1357,227057674731585),(1358,8523620405),(1359,11275468809),(1360,252559716987521837668862337028),(1361,55531176108073),(1362,2793753),(1363,188033534795863),(1364,2810165),(1365,106115355779234),(1366,154487222845510),(1367,47833453690900),(1368,391858252256002086),(1369,69823350751240),(1370,2629913),(1371,1040454673789214919),(1372,292768063861030932),(1373,20804280358),(1374,1148557009711120574),(1375,9187586568371679527126),(1376,7748194942241065255946334895611948),(1377,1265540635704983572),(1378,153933775536133),(1379,20804182054),(1380,1540401502702059558),(1381,1878059875465732164),(1382,292766964349403144),(1383,18790817824),(1384,609136625549358421578226147490),(1385,1261037034869424133),(1386,10920927384338228887560),(1387,10470203527),(1388,869298094524989473),(1389,1040471),(1390,140204511650014),(1391,9076897086833086128283),(1392,11806208974137992675345),(1393,170979897262150),(1394,869295895300382880),(1395,1333122667527872550),(1396,188025012019287),(1397,1121523315305283753),(1398,292768063861080096),(1399,58337681387915715420618897),(1400,1148557009912316094),(1401,77076142290422957662797969),(1402,1139538264174731440),(1403,1139516821281816738),(1404,136351857418281),(1405,136905574113464),(1406,1121523316177813670),(1407,10773132750418941878293),(1408,1121520016703291573),(1409,9076811514592278274246),(1410,8301904131262011048076),(1411,74357239909522245437104278),(1412,1139547061609234532),(1413,1139547611433074872),(1414,11364509455475414466564),(1415,31435871780660140451610662),(1416,68009198625294443101831325),(1417,32644834507279762436161544),(1418,314470321470415540720478142508),(1419,1711436585125814331),(1420,136904701575352),(1421,123709957578897),(1422,8302034731253157494800),(1423,9076870068535266418886),(1424,14316060564862980653060),(1425,1062977069368484009),(1426,12544812889799420968980),(1427,1013428677844263072),(1428,123709555318944),(1429,1013430327178879136),(1430,9076870067985173766183),(1431,123709554950225),(1432,29058474004),(1433,7121298997547902492832),(1434,224854557237254),(1435,626473529050426283463456137378),(1436,25703686248),(1437,8523538482),(1438,136349911851128),(1439,4686036011203080994878),(1440,139105000005820),(1441,123314344715807602564980802),(1442,126458199326803),(1443,123709958062287),(1444,846777897163456533),(1445,9076843046387410083975),(1446,1148553160883462334),(1447,9408911461310067622054),(1448,1022420481855627428),(1449,3539065),(1450,8781690634858913120422),(1452,9408911461862038323366),(1453,1040457422433992870),(1454,12101532540045590077457),(1455,869295893890195517),(1456,3837386685927465140262),(1457,8449437547608159715461),(1458,1139536614974324900),(1459,8301827554674377588872),(1460,77078245480485829981446353),(1462,1139540463466348708),(1463,139100838797477),(1464,9408947493955041632418),(1465,2924825),(1466,1720444885033402430),(1467,544971293200875552),(1468,572023677492002848),(1469,9408947485158747242658),(1470,1396256088727994491),(1471,9261364533069014925476),(1472,1026919679208005684),(1473,1135032458745421929),(1474,69825297309758),(1475,77077544427623443785392290),(1476,1612345298226110505),(1477,9002857885867424759941),(1478,32039596730626465721270276),(1479,1878038432035807252),(1480,9335079425378516115624),(1481,1139547610291798184),(1482,210027525693534),(1483,35736678301704),(1484,18790744083),(1485,1139510222534189204),(1486,1098981675520925859),(1487,19932323944),(1488,20804255763),(1489,186926976614468),(1490,1148557008100319422),(1491,77078171589914098054824056),(1492,1540401502702059582),(1493,139104597016763),(1494,8302034751047723122833),(1495,13208337187768711561257),(1496,2398355985746635161608),(1497,981897982156210240),(1498,1720545490481061935),(1499,14462706768234515324934),(1500,1720444884832075841),(1501,180326685605929),(1502,170427658084359),(1503,138553900974177),(1504,153934379614215),(1505,69821538762760),(1506,208924121587772),(1507,1720444884831576111),(1508,1720444882952527919),(1509,38387896201692564689485856),(1510,37480722203628425615786028),(1511,37480722203628425615786033),(1512,1139547611433066680),(1513,32038895664264827462058000),(1514,11363649248705133256724),(1515,1639378441399271473),(1516,810717210481557556),(1517,1121531562514907305),(1518,11216408561937858002960),(1519,1603340298196131876),(1520,1139542110049312935),(1521,8120967209),(1522,18791276585),(1523,20804149295),(1524,9261364504478491115668),(1525,13208337187768912715823),(1526,9408974506756511072358),(1527,153934379614213),(1528,1117016417545928864),(1529,544994935452770340),(1530,56630687834162),(1531,153934379614228),(1532,869298644079050780),(1533,66522601127944),(1534,25300303880),(1535,66527433064456),(1536,170428396429350),(1537,170437120507942),(1538,1148545463832150192),(1539,13134568226422474448964),(1540,140204444655847),(1541,1603338648727167012),(1542,1648378493358686271),(1543,1139514071965794452),(1544,1139516820744863892),(1545,20805312562),(1546,210015244607582),(1547,9408978994413287415970),(1548,115464222261428487545389103),(1549,13134550210374361784388),(1550,18858582120),(1551,140203236507838),(1552,1148557009711014095),(1553,1477237857751449641),(1554,10920940922624901677064),(1555,11806488233050628382752),(1556,108312969494662),(1557,1441220604597854240),(1558,1477237858892283921),(1559,76473745681688467896443048),(1560,1860053722890387477),(1561,10920940888539839766533),(1562,1026940575633997924),(1563,1697914238821498888),(1564,10920940921525859852293),(1566,175926222913568),(1567,66527433064468),(1568,4464580466589988864008),(1569,31433842382078812738453512),(1570,3088713),(1571,13208413752811003330630),(1572,18790916104),(1574,1144020420103487504),(1575,1603340298196131908),(1576,1720444884026376251),(1577,76473560916982665657426068),(1578,4464607518978239905830),(1579,1148557009576493229),(1580,140204712566957),(1581,869298094524858513),(1582,269902968788186869195566759980),(1584,8412525993376727859208),(1585,14905446628855839596585),(1586,981902380337037398),(1587,1860056473280430142),(1588,139105000128717),(1589,1148554810553598168),(1590,9408947493957323702462),(1591,1396172513494868009),(1592,139648446742549),(1593,1724914395572043808),(1594,292768064666337300),(1595,1265544484197007380),(1596,1139544861982556347),(1597,9408947485158948569250),(1598,3837359653880984641544),(1599,1477237859160735752),(1600,626472017819364788883894534306),(1601,3800484180132679155720),(1602,572013780276609032),(1603,869295894964133941),(1604,170982581968993),(1605,69827377766438),(1606,1148553159809392795),(1607,1144052852139499615),(1608,139101979811997),(1609,9335178503470605254818),(1610,74357129233564152391458962),(1611,1788082988123496480),(1612,126455112474729),(1613,74356907868128918665052294),(1614,29058400273),(1615,2941239),(1616,122408425186410819356295234),(1617,11363487112520941248532),(1618,74357498236005667501834374),(1619,140203236565190),(1620,1013428677374386321),(1621,1720444885033402462),(1622,9187586568370605531317),(1623,1148555360443285679),(1625,13208413752811003355174),(1626,13134644787616005505101),(1627,20804427841),(1628,193520556695584),(1629,886471457437845056170932953120),(1630,574473697957081921931403395206),(1631,1396172513696170031),(1632,170431214927879),(1633,51509735027119074660946957828498800644),(1634,13208337187768711651407),(1635,1441187618913361937),(1636,1148538315999994054),(1638,28253823080),(1639,9408961004756541432034),(1640,14020088513050138124341),(1641,131407076188294),(1642,1585320401456857105),(1643,18790916128),(1644,227055460081702),(1645,16980590821),(1646,16980418779),(1647,1932231175909859348),(1648,9187550532977523703905),(1649,1544804499364626494),(1650,1148544911525945506),(1652,13135149190774271000644),(1653,16980082861),(1654,136904567357624),(1655,139103590383803),(1657,9334921799940239065116),(1658,9003056068993060610221),(1659,77078356160925530475372706),(1660,18790645767),(1661,9003074085041173471396),(1662,170431215026217),(1663,140204713124028),(1664,136905708314808),(1665,140204444524728),(1666,1121527164602982497),(1667,1121530463137865912),(1668,37480722203628425615786021),(1669,1121523865598214328),(1670,33249297426094277889024070),(1671,572025880273862718),(1672,9335115477814028288157),(1673,1035953266741813289),(1674,3088695),(1675,9335174022961527431336),(1676,23958855784),(1677,9408911461862038323398),(1678,2547833),(1679,1013431975909269661),(1680,18790621192),(1681,18790817809),(1682,71939646596776409689276550),(1683,10403111046),(1684,169328817643540),(1685,69825498636353),(1686,7261914758208941015404388179845157),(1687,70124818809619494066225312),(1688,123709957603409),(1689,544991083806138388),(1690,29059178534),(1691,69519875910619109607768105),(1692,11806208975237504303121),(1693,188022797295683),(1694,1148545463832068262),(1695,1148548761964372158),(1696,123155772080149),(1697,123709957603473),(1698,140202833731774),(1699,1139534415481462938),(1700,1540340480276619346),(1701,206716307021865),(1702,1878058226131181645),(1703,29058670600),(1704,29058670642),(1706,136349106503713),(1707,47833453862944),(1708,1067452079008948356),(1709,139104060186781),(1710,1148541614736162970),(1712,1044962118283944007),(1713,47833453690909),(1714,140201759989950),(1715,7564052382712339865754),(1716,1643850149081956356),(1718,1616847796261388329),(1719,1121531563521908952),(1720,136905574113496),(1722,136903694680233),(1723,1842008535035191302),(1724,1540401503171960894),(1725,227055460081726),(1726,9335178535357113548962),(1727,136349911810145),(1728,252559716987521837668862312452),(1729,1697904893777846279),(1730,13208364209916567396439),(1731,8523538485),(1733,1837526928593633346),(1735,463926293265309734),(1736,9335097462319832539309),(1737,136904701386933),(1738,1121530463137833175),(1739,56631359103017),(1740,140204511649982),(1741,1603338648727339044),(1742,1441221704109490208),(1743,851216067861938196),(1744,1261030437799755793),(1745,1148557009576632508),(1747,9408961008054606422200),(1748,1148557008301646014),(1749,11474370266987869519910),(1750,66527433211942),(1751,140203236565158),(1752,123709554950289),(1753,108209781791927237704228900),(1754,188022327492615),(1755,11363649242107861958661),(1756,77078356160953570975031396),(1757,139102919237789),(1758,1139547611432681641),(1759,4624944041178041267704541565607988),(1760,139101979844796),(1761,18790817812),(1763,463918595878232084),(1766,1148555360645005502),(1767,188023401275474),(1768,180875501912134),(1769,20804059155),(1770,207264250781734),(1772,9408884439712303276198),(1773,572025880273813598),(1774,572025880273813591),(1775,1135024764311314518),(1776,901327947572963502295234478148),(1777,13134550210374361653293),(1778,9408852905719624155286),(1779,123709957972128),(1780,188022595969106),(1781,1720444884764966974),(1782,1950094376940568624),(1783,1585320401457225760),(1784,262463237744553761983627837444),(1785,274853519207743932435632537604),(1786,8412679160296561352741),(1787,136905774579814),(1789,1008926177124515936),(1790,262470492037476332790507159556),(1791,7121298999746992775313),(1792,1697917539638370342),(1793,11363649242107862130708),(1794,9261364533069216522436),(1795,8523259933),(1797,71939646596761015184359593),(1798,6287861451685392770460917581717557),(1799,51682885509140),(1800,8560329705974398263431),(1801,123709957988512),(1802,38387453524891685071020111),(1803,188025011888210),(1804,1148555359906750654),(1806,9076870067985174806567),(1807,5838962741),(1808,9408974510600371904551),(1809,9076870068535266394247),(1810,123708951290016),(1811,186923755388948),(1812,604186074354943536044875022504),(1813,69827109388326),(1814,95668787273879),(1815,9002826357370357186621),(1816,31435650271098722056478758),(1817,7121298997548305088669),(1818,18791014441),(1819,3911115115426409390098),(1820,1819512527936544812),(1821,1697910390195208240),(1822,9408974452874400833575),(1823,74357424408491479600349390),(1824,1697926884815781926),(1825,15089914069593136472110),(1826,207263780880446),(1827,262470492037476332793527386156),(1828,20804558913),(1829,195720251244645),(1830,1135026966690889852),(1831,1035947774888738918),(1832,1148553160883462366),(1833,1013416031178530973),(1834,1148544911861424294),(1835,56494705102122083274499010222427963412),(1836,37782842924017844161134596),(1837,9408708777335999340706),(1838,77076142272406910355652768),(1839,77077322904561673680732317),(1840,9408979010356273127603),(1841,126455716831366),(1842,123157382692885),(1843,1139536612960837796),(1844,13134550211474074664996),(1845,125356405981205),(1846,20805115954),(1847,51682885509173),(1848,1139541010336301218),(1849,5132068674101456265244147036004514),(1850,139103590449321),(1852,1477237857550123076),(1853,139103590228132),(1854,1121530463137497257),(1855,9335097462319832473769),(1856,53332152950837),(1857,9076843046387410395302),(1858,45084540305416),(1859,9150598490336890331256),(1860,123709554925713),(1862,9335151505515360886947),(1863,136354475253880),(1864,1062963875161702575),(1865,9335178537555465273441),(1866,309517049233599241756057387052),(1867,20871569428),(1868,37782842924017846845816876),(1869,136349106503689),(1870,1148554810553204905),(1871,9335151505515360886948),(1872,12544240888116188323860),(1873,138553498501149),(1874,123155772317792),(1876,18791014420),(1877,1044936280432255139),(1879,69824827367444),(1880,8523538461),(1883,136904834859108),(1884,9408979014204631015586),(1885,92369446510632),(1886,1148557009710866622),(1889,1139547607807819828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755183 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16942d183cd03b9 0x179c31d863d19c2 0x195c32a85870b12 0x58e757809481df) (w 0x9262c481f10b79 0x176c2eb80df08e1 0xe6610a85bc85af 0xe621cdc5a51d06)) (q (w 0x260c2944399843e 0x13be11a86f28993 0x7be71481ef0a05 0x3582294c63b0cb1) (w 0x3a0404a456f82ea 0x25a63488a128de7 0x36fc435855501dd 0x130c2f98cff10ea))) (q (q (w 0x15dc1bd868a81df 0x16f469e898b880a 0x77410b821b0b86 0x1b5427082490566) (w 0x9262aa83b70b42 0x267643484231a6d 0x26741248d2b10e9 0x21a453b854b01de)) (q (w 0x3be04a86f3102e 0x9262f985ff1b71 0x23041248d8711b1 0x2bea077c0ef1546) (w 0x21a469b8249853e 0x254199842301de 0x370442040ef8be6 0x2d042f386810a06)))) (q (q (q (w 0x26762ad85810be6 0x1a7a077cb9301dd 0x2fd44294a158c76 0x254199825b0492) (w 0x3be07788450be6 0xafc3d886fd0f89 0x96c04a836d0a96 0x1e846a887768493)) (q (w 0x96c12486570aee 0x92604a836d0a96 0x1bce46486f310e1 0x265446a4a2b81de) (w 0x12a436d4a6d8492 0x1bbc48a843d08ca 0x108c1b3836904ae 0x1ed2551c4c30c8a))) (q (q (w 0x1d3402c86911946 0x108c55184390e8e 0x237c1c180b7012a 0x179c71485390a9e) (w 0x27c466d820311e6 0x23940748301143a 0x16042fc883b114a 0x29b415f824911aa)) (q (w 0x3bc43888591456 0x1ed62a78cfa8603 0x147c3a3805f02fd 0x1dec2e7825f04ba) (w 0x14e45c781af0706 0x1ed4281836711be 0xc0c0ef81f716da 0x108c66d85e70c7a))))) (q (q (q (q (w 0x25445288e50666 0x92446a85810bf2 0x202c05d8a6d057e 0x3bc42c830110e2) (w 0x1840928c4280bf 0x5fe31e826681df 0x10fa0d7c58d0ca1 0x5fc32b42499452)) (q (w 0x28620bfca1d0caa 0x251212fc58f0aca 0x173c457426784b6 0xdb448387d30ea2) (w 0x9ce0a582728603 0x368a181c4c912f1 0x180c07d44c98be6 0x15962fa89f881f7))) (q (q (w 0x3a322c7c5f91d3d 0x17e40d74747828e 0xd6e1ad8b8c835f 0x287a214c4291bd1) (w 0xa5c72e48af8a86 0x5fe2fc817e92f3 0xe223b1c5d50ec5 0x604103438986b2)) (q (w 0x27e629e8d2c840f 0x2b0250cc1511b65 0x8d403d4a1f982a 0x1d1e2fc874680f7) (w 0x258a514c53d1b09 0x18045e8496385f2 0x155422e8c6a9457 0x2cc43a64a6d8be6)))) (q (q (q (w 0x108c4d684391547 0x14b45f0899c9583 0x2454220837b15fa 0x15443008dc30d4e) (w 0x2b062118ac109ce 0x18e403384e51411 0x12446bd44e59582 0x18e436a8add060a)) (q (w 0x2b062118e270e8a 0x333c2d78a0f12b1 0x2144598c55109ce 0x139442e88131582) (w 0x2172272c05f0be6 0x2b0621188e31b8e 0x39a477c49111dd 0x23ba5abc4910b2e))) (q (q (w 0x19c6e38a091062 0x18e42ff85f30846 0x1514187875691df 0x2b025b5c17d0706) (w 0x26bc3fa48ef91de 0x18e404a8aaf023e 0x2b0447788530706 0x1b6a272c05f09ca)) (q (w 0x120440248ef88ca 0x140c2f38cda9583 0x156c2c0899d04fa 0x58c2724b6d92a2) (w 0x254324887489cb 0x195c31e8e70971b 0x2f8650e8bd18caa 0x25d25fac5ab0b85)))))) (q (q (q (q (q (w 0x25d63fe85670ad6 0x11041cf8c4f0ff9 0x1d143a489150ee6 0x108c1b68e271d0a) (w 0x387c15f8a98982b 0x2e3431c864517b2 0x2e362728095182a 0x30ee092806301a9)) (q (w 0x10dc621c23d0b89 0x66620f8198886f 0x108c29c855f12e9 0x312e515886a92eb) (w 0x2520b1c1631719 0x1b2c4014b8d982a 0x177c4d78b8d119e 0xa6c06489c91cfa))) (q (q (w 0x254272897502c6 0x1b4c50c41638be6 0x58c37944e593ae 0x130c2478e6e8d97) (w 0x239432288710d96 0x123e04a8163114a 0x1b2e1b38e050cb1 0x58c379cadb11e5)) (q (w 0x16ec2d28a0e92eb 0x5b41bb84191b82 0x153c27387b50a02 0x147a50cc5810bf6) (w 0x18e47494b8d993e 0x58c2478975182b 0x286471388d498bf 0x23243a888df12e6)))) (q (q (q (w 0x108c62f843f1236 0x123e0b1848f1076 0x124456e8b6b11bd 0x18e404a8423091e) (w 0x252247c16312ea 0x27c446a491b9c1e 0x124456e88df0a7a 0x123c42c87fd1236)) (q (w 0x18e404a816311ca 0x47c067416392ea 0x246e4f486a6891f 0x203a181c3030675) (w 0x10fa4bac0b11a56 0x353451383890946 0x1d5c14986fd0e06 0x2ac21c4c17d0a7e))) (q (q (w 0x282a3abcb0f0b9e 0x18603089e9824a 0x217446c830911c5 0x108c4ce8d711a56) (w 0x2544ba82ff0be6 0x230a4bac43b08ba 0x26746b888c10612 0x213c17f85f30846)) (q (w 0x17c22e89751a82 0x25d637981630876 0x17c40b880090865 0x126c3e98259050e) (w 0xbfc6dd8517060a 0x17fc2fd86390876 0x2c43f9443398b2 0x35c427484328fa7))))) (q (q (q (q (w 0x10ce2fd843b08ba 0x2c440183091009 0x10ec22e8d710866 0xc262fd80a10846) (w 0x17fc2fd855b157d 0x58c21d83090fe7 0x10ca184c97500be 0x10ec05887f50fe6)) (q (w 0x25d402f81630142 0x305402f43098612 0x230a184c30912ea 0x1d643828cfd14da) (w 0xc140738491120e 0x29e46fd85170b4e 0x17fc21d8d411b76 0xc244648163109e))) (q (q (w 0x333a073c97500be 0xc2627385510b5a 0x303c31e81fb0439 0x26bc17f8dbb0cae) (w 0x170c12187d0843b 0x1f42219c405081a 0x279c08681251a86 0x195450785a50866)) (q (w 0x124425484a30e6a 0xc4400185f30602 0xdb44038555012a 0x5dc13086dc8603) (w 0x1b3c149828f0356 0x193c1cd44338dfa 0x179c219897b141e 0xdb4498867f0602)))) (q (q (q (w 0x19c40388030a96 0x108c05a80b1014e 0x25418880030142 0x24c2180c5550c02) (w 0x2c43fa439b80b2 0x10cc3e983008867 0x2012180c0a1043a 0x29c40388030712)) (q (w 0xe2621180b50162 0x5f425682490cf5 0x10cc18083888493 0x28410e8c710622) (w 0x17c04a80e702c6 0xe2620a84da8603 0x145e0be854516c1 0xc0402f85f316d9))) (q (q (w 0x14d45ab843e8603 0x1c04381877f144e 0x200c402817d1576 0x193e04a84230162) (w 0x13346be82170b85 0x1b542d085551ae2 0x1f4c31c85f315ba 0x10cc3278639135e)) (q (w 0x2cc2327c639135e 0x2c448547d18be6 0x10cc18785170fa2 0x25421186450fa6) (w 0x193c31c89af0cba 0x39c0b1805f0602 0x58c050821c8603 0x12ac054451780be))))))) (q (q (q (q (q (q (w 0xe6c088830f01d6 0x2394211854b06da 0x202c46a8859114a 0xc040b18517012a) (w 0x3ae16883368153 0x23cc50c824911bd 0x20ec073842313e2 0x17c18080a910b2)) (q (w 0x2a66bd871080bf 0xc442cd809b197d 0x39e05b89c48137 0x2fc29e8d7110d5) (w 0x4462f9805f10da 0x21d2180c5f318d5 0x117418080b701ce 0x2dc43680bf0a72))) (q (q (w 0x17c0b1843b1cca 0x1f5a073c0950666 0x107c3ac82df193a 0xdec2e18441099a) (w 0x8f430c813b0b4a 0x14f4625886b17c2 0x29942118e6b0222 0x2fc29c8095102e)) (q (w 0x17cc073805f10da 0x10da073c163016e 0x5fc2758645129a 0x14e40738a65102e) (w 0x17c05b886d017e 0x2c440240e782c6 0x4443ce82c68223 0x17944d782850292)))) (q (q (q (w 0x58c05089c90bbe 0x39c14d8e7d0192 0x1dea09dc5f300be 0x2344514836d1596) (w 0x14e43fe856911b6 0x2540648e7d0276 0x17c073829b0be6 0x39e188866680bf)) (q (w 0x17c43880b702c5 0xbfc4ac86f28277 0x17ec02f816312d6 0x14ec429405f8276) (w 0x275209dcd1310a2 0x17c07685390d96 0x15342a3885082c7 0x2b7424889ea858f))) (q (q (w 0x17c076813b0c72 0x39042b7866685bf 0x24fc48a8499142e 0x2b6c521439b8f46) (w 0xb7e02f80ed05be 0x346a21bc3d906ed 0xe6a28bc4911a92 0x177c741439b8622)) (q (w 0x2654507839919b6 0x38a22b7c58109ce 0x7de27387b503ee 0x16042fc85391932) (w 0x18642b78c988c33 0x280c29c82df132a 0x3b216fc05f01da 0x28fc0b9456f949e))))) (q (q (q (q (w 0x145c56e4173937a 0x108c2b786390b42 0x1e8c48a80ed0a72 0x39ca28bc05f0c22) (w 0x2b74248843d06f6 0x17640a3856f0daa 0x108c28b85e10bce 0x18443d1891505be)) (q (w 0x14ec435451780be 0x3b428b870910d2 0x219a28bc05f012a 0x2b6c28b439b8736) (w 0xe6e1cd86108a2f 0x1e8c48a89f1154d 0x22822b7c05f0c22 0x17e43da8daf035a))) (q (q (w 0x15bc46641ad8b02 0x6b616f8517035a 0x108c0d68d870735 0x17c0768539012a) (w 0x1d1c2c08d10835b 0x25419981ad015a 0x284a056c51705be 0x52473341ad857e)) (q (w 0x10e415f836704f2 0x17e416f842302c6 0x25cc3d786910b02 0x58e02f86110f4a) (w 0x3b42a089f111c5 0xe6e02f80ad0a2e 0xc4412d8d83006d 0x18443d786910e32)))) (q (q (q (w 0x58c0558995057e 0x254211839b0006 0x13ac16f819300be 0x150443540378a2e) (w 0x3b40568037012b 0x2214308403780be 0x283c5d581dc815b 0x150446741638bf6)) (q (w 0x16845ac439b8a8e 0x145e0a181471086 0x7542d288b91c15 0x135c02f456f8a72) (w 0x5045cd87d289af 0x15bc0b146198142 0x1e8c48a842305fa 0x17c07682df0c22))) (q (q (w 0xe6c01b84d70c32 0x20b226bc05f01da 0x59473d456f8a8e 0xde16f803709ae) (w 0xb7e2f385d90ca9 0x21a2181c3170605 0x33a26bc8450a96 0x1eca30cc42b125e)) (q (w 0x193e5ea827902ae 0x2562333c45d1ae1 0x8fc0fa46cb8d1a 0x307406a41f5869e) (w 0x1bce033854d047f 0x1e761a689f306a5 0x39f23e8c21703b9 0x51c6be47f3853a)))))) (q (q (q (q (q (w 0xb0432748858bce 0xb0c16886e08583 0x97612e82748587 0x2bd2168c2550b85) (w 0xe14486464f937a 0x4c43ce48b980ae 0x5440a580da8f3b 0x1e7617c879c81b7)) (q (w 0x36a485c1250d2d 0x360206dc00304b6 0xefc25f490d841a 0x10ac21f43bf8776) (w 0x24c62fc87b4925f 0x34a24a6c25b0795 0x36b24bac0cf151e 0x25ee12d854302fa))) (q (q (w 0x7de2c0854f03ed 0x27161918a491271 0x275612882970695 0x1e8c38289151af1) (w 0x184a4f9c6130f5e 0x57c1404a039c02 0x24240324a17852e 0x125c484406585ee)) (q (w 0x2f6a24bc5ff00ca 0x7345454a19853a 0xf2e34883ca9453 0x56a51fcc7701a9) (w 0x2a3c35b415b99b2 0xa442e68b8c9487 0x39b42994a499562 0x51c1db883094db)))) (q (q (q (w 0x1d5c2e88a489517 0x189427f8c2e8eaf 0x170227fc2f30532 0x2a9e2098e130802) (w 0xb9c57b8aab1d21 0x2c3e2598adc9597 0x2302598caf717a1 0x2bc4ba4b578a8e)) (q (w 0x26f40c681dc96b3 0x16042f3863d1cfe 0x63457b4b618aba 0x47434b418d84a2) (w 0xbcc14b828096d7 0x27125b6c141028a 0x106426a49c5895a 0x2eae1308df0971b))) (q (q (w 0x1d5e0be83830ead 0x26840b285eb0501 0x24f25e8c2f3052e 0x370a5eacd7b0d4e) (w 0x179c1da4ac39586 0x336c4a889951726 0x3421dac55b0b02 0x17446e74c158142)) (q (w 0x12b45ea4c2f8f8a 0xbf40b14c4b8622 0x20de256883698b3 0x1eba62fc5450ead) (w 0x8ac19e43cb8796 0x2e161918b8498ef 0x31da5f9c57717e5 0xbcc7144315862a))))) (q (q (q (q (w 0x336c4ca85e705ee 0x8a42e04c778b02 0x90c0ee4c9d880a 0x263e4c7899e8487) (w 0x280a4cfcb9d102d 0x30343304a0382fa 0x29b61bd8a6c973b 0x1402606c02709e9)) (q (w 0x30ba651c3db07b2 0x14451c4c2f922a 0x1bca658c52d0a5e 0x2dbc0b14ccb823e) (w 0x2b143414b6f941e 0x319c3d140a38146 0x7640ea8c58958b 0x2db65b6881a83b3))) (q (q (w 0x2112633c3e30115 0x125c2da4ccf98be 0x8dc35086e48b6b 0x1b96188885c846f) (w 0x3026604855518d5 0xdb451085d11385 0x31aa4e1c1510a96 0x1e9c3074ce788b6)) (q (w 0x15a42a18c548f4f 0x168c58f4c558ad6 0x33c62ed844e963f 0x33a67dc13109b1) (w 0x311a080c0b70202 0x14aa623c56b0ad2 0x15dc668452b82ee 0xc3c08a8a0a9a23)))) (q (q (q (w 0x2cc29582909417 0x1d4a689c25b014a 0x14b23a9c3210302 0x337a512c52f144a) (w 0x2cca66fc6af0e96 0x3c40704b338436 0x30ea696c099056a 0xdb429e8c0716e6)) (q (w 0x1f7c45a88b30162 0x16e4083887b0ffe 0x19442bb8d7119b6 0xe5a69bc63b0be6) (w 0x34b40708451001e 0x13c1cb400f856a 0x19542ea8e3e856b 0x3464603400f801e))) (q (q (w 0x151c05b823e88a3 0x1f7c459886500c6 0x175464a84529a5b 0x10b46a380f10caa) (w 0x10c631d843109b2 0x26bc21880371a59 0x336c26c810d026a 0x325626a841f0c76)) (q (w 0x1824229804f1a4d 0xf142168d47001e 0x3e26c81310c76 0x18c2a3836d152d) (w 0x299400787df1166 0x107c64a89a10262 0x1364086863b19b6 0x2a5e01b84d5080a)))))))) (q (q (q (q (q (q (q (w 0x136420f800f0269 0x1882007c43109aa 0x3c423885b90bc6 0x18a2078c4d509b2) (w 0x107c2dc8d370692 0x18ec2f986510caa 0x17cc32a865101e2 0x136431d800f1176)) (q (w 0x3e54b803709aa 0x1f62078c11d047d 0x33aa08ec1150226 0xdc432413585ee) (w 0x17e02f88ba85ef 0x195a218c0371049 0x43c11f45e38692 0x3256086823e952f))) (q (q (w 0x8fa696c36d180d 0xd9c12b4d3780c6 0x10e42bb86869a83 0x1a1e4b987710cae) (w 0x184c04b87a5057e 0x354e54f823e9a93 0x213445d85491165 0x358601b8c649abf)) (q (w 0xe5a6b5c6071409 0x1e5a6b9c3f70026 0x12d45d64d798832 0x3e258800e975b) (w 0x346a678c5d519e1 0x10a6c1c5ad071e 0x6c067404385b6 0x4cc0464d8581a6)))) (q (q (q (w 0x139c2a8852c9b13 0x291447d4d8d8c02 0x36ba47dc4231a5a 0x9ca522cca700a2) (w 0x155c59b427385b2 0x184468a8be6966f 0xfc6f84da396ee 0xa4c6c280d304c2)) (q (w 0x2e843588da3051e 0x368e30887af0e0a 0x113a4abc9571769 0x113a2f7c5e50bde) (w 0x2a0a5dac36106c6 0x1ef666687bd1a32 0x141a541c0ed10f5 0xb941a64ccd8aa2))) (q (q (w 0x4945704d198262 0x35d622d8d7495c3 0x5242e58d110a09 0x3446167827904ea) (w 0x213240ac2cf1029 0x36b64328da58212 0x119a6d9c0d711e9 0x36e653b884509ae)) (q (w 0x36fe4e185cd1c4d 0x37060a181470a65 0x371625e84bb0f2d 0x17d42838d590d01) (w 0x15847554d598ab6 0x37261288eaa9b8f 0x2d560a3814316a9 0x198a498c5811261))))) (q (q (q (q (w 0x375e3178dcb9672 0x51c0a180110a35 0x37a61ea8e788a37 0x37aa6fcc4b71ad5) (w 0xdfc1d34e018622 0x5045b24cc5998a 0x2ac46e4b65828e 0x60c1c3852091bb)) (q (w 0x38161fb83968a43 0x205c17985fb133d 0x2ce659c8caa933f 0x149e0a381410a4d) (w 0x36fa628c31b18a1 0x314c40b4dbf816e 0x51405080b70fa6 0x17ec40b47d38282))) (q (q (w 0x1bd23e9c0b70fa6 0x1102272c6ef09ca 0x1be46df46f59552 0x1c6454846f982a2) (w 0x3682629c7af1553 0x389451c4da1824a 0x17344e584f49b7f 0x113a704ce27057e)) (q (w 0x2eaa705c60308b6 0x36145d0828f00ae 0x1bfe35586ff01a6 0x2eae05380b50d05) (w 0x335a707c0671891 0x12dc7054cd7822e 0x370c5528e269c37 0x12c40274aa58846)))) (q (q (q (w 0x19040b98d1a9b87 0x16842ab85e70c7e 0x107c654417395ba 0x251405d89de9953) (w 0x1268dc973136e 0x1bd44884e1f814a 0x122c47a46f58846 0x15542e14e25806e)) (q (w 0x138c29f8cba9c7f 0x390623f88f49977 0x1a44f14e5d806e 0x278e1c78b1e80d3) (w 0x238a561c25b1585 0x156c51d4e6598be 0x5f41c18a489477 0x4e609c898c9493))) (q (q (w 0x14b4200c401089d 0x19c612498d8c12 0x399e02b80d2984b 0xfbe03383ef15a9) (w 0x2ffa11fc067047d 0xb242954ad580ae 0x205612d88149cd7 0x24a2736c1d11555)) (q (w 0x38264b987711c12 0x17e449883710171 0x1a446a0892886e3 0x265415f87af0f4a) (w 0x35066a084389cdf 0x3332739c4b108a5 0x3442666c5f509ce 0x1ebc3d28691124e)))))) (q (q (q (q (q (w 0xa5c12881ba9cef 0x2c262f98b089cf3 0x139c6fb83951b19 0x39ee3088870872b) (w 0x3a062c1855d0b89 0x105620d84150f2d 0xe5a03fc22500fd 0x33c456e804f12c2)) (q (w 0x180c2eb85db0c36 0x394672885368c37 0x772742c29f0c45 0x29846e24e8b8446) (w 0x205c31c8d7c9d1b 0x252a6bec8731326 0x7544518dc50b0e 0x17fc32e860b1afa))) (q (q (w 0x125a0eac87305ee 0x75643981d5102e 0x205c2d48a1d14a5 0x371426485ff157a) (w 0x7546d4886715e2 0x21920eac87305ee 0xdc439449795b6 0x41e2b081069297)) (q (w 0x2bc60ea831110e9 0x29da6becb351875 0x215a6e2c3671cea 0x132c6f786a7080e) (w 0x11cc25089331536 0x75443a8af10236 0x36f2578c86110da 0x2bc442f8e91853a)))) (q (q (q (w 0x252c432860310e6 0x205c2d28be09d27 0x180c1998e849d3f 0x21942aa89931d26) (w 0xb7c6704e859296 0x3a44c785551d3e 0x264c4398e8514a6 0x1c143be8a809d0b)) (q (w 0x21cc7498b928efb 0x101416887d69727 0x29dc4228db916ba 0x11f45e68d2c9d3f) (w 0x3a7c393877108e6 0x218429a8b890b2e 0x19c641814d0a8a 0x2e26434884514ee))) (q (q (w 0x34b46dc840707a5 0x1dc452f81a908e6 0x1e0c3bd87810dae 0x218430f817d1712) (w 0x21a4742886b0a8a 0x3a4c42280671726 0x187e0968c5a87a7 0x1dc43c0c9cb1a59)) (q (w 0x187c3eb8b5d0e4e 0x3a442f898f07a6 0x3a14435854514a6 0x29dc4398e93108a) (w 0x2f321e9cb9310d2 0x11cc6968cbb06d6 0x1dc44eb87650356 0x1c9c392872b0dae))))) (q (q (q (q (w 0x1c9627185450e5e 0x1dc43b2cde11c4d 0x2cd406a86a912e6 0x11cc36f83b90f12) (w 0x29c4203840b070e 0xf4c09487251b72 0x21b44308a7700ce 0x2114742886b0a8a)) (q (w 0xf4e5c988691d26 0x138c2a28d6d0a3d 0x5f469a872e8817 0x13d469a87768e4b) (w 0x10043cb47838aee 0x194c29485c10bd2 0x10143eb82550f06 0xdec3928db916ba))) (q (q (w 0x32440be8a770816 0xf4c578885f131e 0x15145c9886909c6 0x294c0748e8510d6) (w 0x21943018e93108a 0x21d44c988731296 0x2ca43cb43d383aa 0x2f0a200c00f164e)) (q (w 0x104c6bc4529821a 0x116c29484008e4b 0xbdc0ea887500ce 0x5f41e9886710e6) (w 0x21cc22d810683ab 0x75442283d310ce 0x2192083c87305ee 0x41c43580371b2a)))) (q (q (q (w 0x21cc4c983d310ce 0x137c2588414820f 0x186a0eac12f09b2 0xa7c2b086270bea) (w 0xf4e0838645096e 0x7543eb806313d1 0x309c74a4401862e 0x279c38a840d0812)) (q (w 0x189c2fa8a770dfe 0x8cc11788450ac2 0x41c4368861046a 0x100418b8063024a) (w 0xf4c43a81d50fae 0x12c439241d590be 0x41a1e9c4d909be 0x10563fb84018916))) (q (q (w 0x43c06941d583aa 0x105409883d28a53 0x13620eac1d507a7 0x19b42eb8625068a) (w 0x27ea20ac4b70ce6 0xa74575461b822a 0x3942918e1a8c4b 0x14e40ea45238bd2)) (q (w 0x1e0e22d8c6b13c2 0x3024678804f19a5 0x105425b87830bb6 0x35ba027c45b0c06) (w 0x105622d86030bea 0x333a1e9c45b07a5 0xf4c432886b0ac2 0x98c01e83568f07))))))) (q (q (q (q (q (q (w 0x29441d4806b08c6 0x1664202841f0e4a 0x19a42e180530a26 0x12b4111816711a6) (w 0x7346978b330646 0x1fdc0988b1106a2 0x1cac3e682510916 0x14f43aa8a2710d2)) (q (w 0x226c21180bf0882 0x21ac4368817053a 0xf4c43281070c5e 0xf4c4328ccf0f06) (w 0x7f4745403d90d6 0x59e15985c50b86 0x19ea0fec3870755 0xca465743a98df6))) (q (q (w 0x1bee2eb85ff07a7 0x1e0e083847f10cd 0x21145798d230fad 0x1ac43c18e5f0262) (w 0x1bec17289070eb2 0x234e4328871102e 0x219c1938aab1621 0x234c248849b0ce2)) (q (w 0x219437d85d70bfe 0xd4a193c81710e2 0x365c43546fb8b6e 0x21c42b08455108a) (w 0x234e43885ff0c46 0x234c43381310df5 0x21c42ff8623102e 0x4c42db83508df7)))) (q (q (q (w 0xca443885ff0c46 0x16de40b86fb05ca 0xc9c2db88d310cd 0x2d34670432790ca) (w 0xb941a745b78bfe 0x234e130852a8df7 0x30242f38b691c7d 0x21ac1db85a119ca)) (q (w 0x21942ff881718be 0x21c4193829d108a 0xd1423580f89297 0x16dc1fc84bf03fe) (w 0x29bc71f89630b7a 0x35c672855509ce 0x191440b83b70b42 0x21aa235c867020e))) (q (q (w 0x21144a5846b18be 0x21c44328327053a 0x33942aa8e8c864f 0x219c40b85a101ae) (w 0x9c341446b809e 0x147c3708c2d070e 0x173c13181e117a6 0x1cac1488c250352)) (q (w 0xc7c48e89d70da6 0x164c35386ad0632 0x5f40338acf0a8a 0x21ac199886d10c2) (w 0x13c433811708d6 0x31f2013c871064e 0x187c29e87d700c6 0x15844b1886914ee))))) (q (q (q (q (w 0x211414e825117b6 0x13c4338117004e 0x11ac43588170bfe 0x246a013c871064e) (w 0x13e2e88bc102f6 0x9c3fb840110e1 0x21c423f8106804f 0xc6c19082dc864f)) (q (w 0x1f3c3be87c88643 0x1cf41ad44018cc6 0x147e2fa8d0688d7 0x1df60138b8510e9) (w 0x363429780511b7d 0x246e300855109ce 0x14b4297805114a9 0x2c6426b81d480a3))) (q (q (w 0xf422d85650c4a 0x9c43a832710ce 0x12b43be403d90e2 0x9c43a803d10ca) (w 0x90457b8986804f 0xc9e30489e2807b 0xe5a3bec5830171 0x1fa156ccc9055a)) (q (w 0x15c33f407f8806 0xdc4422440380ba 0x2545c0854d0b02 0x329c5228a389297) (w 0x244e2858912930f 0x244a190c3110641 0x2b121fbc3fb07ee 0xfee1918611099e)))) (q (q (q (w 0x39a489c62d19b5 0x3ae475e40e78942 0x12841fd498f8c0e 0x225e4b688969397) (w 0x2f8432b82d71ce1 0x205c50e89bb0f2e 0x278e12a8dfe92db 0x27a62d384bd1ad5)) (q (w 0x366c6968d4d1a11 0x153c1934a518ee2 0x294e5ce8664864f 0x101c33083f3074d) (w 0x161c44b4661893a 0x231e18788c6912f 0xe9c1d780410719 0x2b163038c7a94ab))) (q (q (w 0x181c562806518ad 0x1a8e12a86a295d7 0x1e5a578c1e909f9 0x15c257bc4b1096a) (w 0x1a5a2b8c3af00c6 0x175c3364127824e 0x2d360f18da28d2f 0x1f42375c6390dd5)) (q (w 0x154c73f4b5d8572 0xf841bb455389ce 0x2cc70f4035806a 0xacc0f887d087c3) (w 0x1f460ba89c083e3 0x1ffa4e0ca9f01a1 0x2e164328b69815e 0x28825b5cb6b0fad)))))) (q (q (q (q (q (w 0x5044984b898b9a 0x2e762fe8cf49727 0x19c2a68c370ef1 0x28c62168a3097b7) (w 0x16462fe816b0b21 0x213204ec09d0c35 0x122c3ff4c2d806e 0x204262bc8bd186f)) (q (w 0xf5c4af4811815e 0x1194317864d0fd2 0x1e9449387af0e32 0xfd430787a3127e) (w 0xe523f4cdd7167e 0x311453843958aa2 0xdec1b686131026 0x2d5441985390aae))) (q (q (w 0x197428685170b42 0xdfc2bd8e9892bf 0x14c4168c7f1a5a 0x39e441f81b90aba) (w 0x204c2788251052e 0x33f413088170302 0x297c14789390526 0x1e943d687050ee2)) (q (w 0x20c42a086130f5e 0x20d40a1814112be 0x20c241ac003060a 0x3b429c85170a82) (w 0x242432e8835104a 0x20d663483cc8a2f 0x1da40a381451462 0x540058011006e)))) (q (q (q (w 0x15bc1b68d48828f 0x17ec2fc8817105a 0x181c4f487d3028e 0x5431c80370ed2) (w 0x2c6a0a3c0110016 0x85c52b482d896e 0xa4210bcc0515ba 0x389a3aec28f0eba)) (q (w 0x1b0433c8bab084e 0x257e02b805d0d7a 0x1d6c05380b50cfd 0xce40f3864c96ab) (w 0x297c6f4433985a6 0xa4a622c60d0f5a 0x17a571c42315c6 0x17cc3f94c5b8be6))) (q (q (w 0x32be2f98d7098d7 0xe525b6c5fb16d9 0xa6458043958a1a 0x22162ec88849603) (w 0x2dba50bc2ef142d 0x153c58f4b6f8282 0x32ee2168dc2963f 0xfda51dc5f51475)) (q (w 0x17ec5e843f7897a 0x13fe2f984fe97a3 0x7da3a3c74716c1 0x17d41da41f78bf2) (w 0x2d862a38c7e876b 0x263259bc5df166d 0x7c40b3498d871e 0xd062b4834082cf))))) (q (q (q (q (w 0x16d263fc5991c29 0x16041b845b58be6 0x30962a28c2486e3 0x3ba455cd3b1155) (w 0x8d403040ef846a 0x29262a28a4880c3 0x3822640cdc11901 0x15044704cc9816e)) (q (w 0x334e05b8872999f 0x59409f8a7b1cf1 0x329a53dc4e7173a 0x5c009800d06c2) (w 0x85451246d18da2 0x2c3a670c5bf0a5e 0xb4c6d14b0f8c7e 0x15dc0e94cf5822a))) (q (q (w 0xb4c6634d07857e 0x235c2a4885a998f 0x295c10a852e9a5f 0x30d210ac6050bce) (w 0x104c20c86d10a8e 0x14e42d08b0f1482 0x32f20e7c1cf0cba 0x10641bb80070062)) (q (w 0x16144b381610b8a 0x73c64c839b048e 0x294a018c539039a 0x73e3ca83b90946) (w 0x12444b7810d09b1 0x108c22089eb073e 0x245421d845f01da 0x128e30586110f46)))) (q (q (q (w 0x23d20e7c635039d 0x944163463595b6 0x1e562b087308da3 0x259e20c84131869) (w 0x26e265ec0371165 0x33a523ca471306 0x34c02b8d35966a 0x221c251887a9a77)) (q (w 0x115e16d84569a93 0xaa615482a7051d 0x28ec0098391163d 0x2ee21c8c60109ce) (w 0x28ee08f831118e6 0x59421bc43719c1 0x1ed4273860902da 0x2c7e2fe854f0172))) (q (q (w 0x34e2639c55b0c4d 0x83472341238246 0x24e4148843f07e2 0x96c48e89150882) (w 0x338614c8e32887f 0x14542898ce30881 0x16c05a80d08a2b 0xa2c19c852a99c7)) (q (w 0x34e613182610b96 0x224a4e0c0a11381 0x12dc15f88e3022a 0x116c46f8b1b1376) (w 0x353601b88b51d12 0x35346b5cc911101 0x393c25a8b1a9a9b 0x353601b88b51a9a))))))))) (q (q (q (q (q (q (q (q (w 0x22d46a684b11635 0xdc45a4d4d806e 0x13546b98e0a9adf 0x161c6bcce4f096a) (w 0x3cc54c86570bd2 0x3ce6b7845b001e 0x137c41c84191c9d 0x35bc22d800f01e6)) (q (w 0x3d404c842e81e7 0x3d622d84d11256 0x3d407283971c15 0xf6c1ee86510bd2) (w 0xeec22d800f0be6 0x3adc0a884ee81eb 0x238c18b856110a6 0x135408684b7016e))) (q (q (w 0x18846a687e509be 0x35bc2f9845b0c06 0x21ac17c8881057e 0x12d45a343dd85fe) (w 0x3d4268ce4f085f 0x35bc22d800f07ba 0x116c6bc40f381e6 0x2a6432b85e90b0e)) (q (w 0x35bc22d800f01e6 0xeec07287da81e7 0x2f2a072c5e90bbe 0xbe44408119062e) (w 0x39424889bb057e 0x1f94316863911c6 0x4ea07acd6f1a9a 0xc5c44785390c9e)))) (q (q (q (w 0xbe417688810232 0x12dc47189bb057e 0x35bc6a687e51062 0x3d407988df035e) (w 0x35bc00784d1171a 0x10647098e4e81eb 0xdb466486a88277 0x2dc467839b1876)) (q (w 0x18ec6dd886b19b6 0x3cc46f84db0276 0xe6a09dcd4d0fca 0x220417c8bff132a) (w 0x237c03181130276 0x4ee6a687e501e6 0x32640bf85811885 0x18420bfc5390736))) (q (q (w 0x226443580b71cde 0x2fd21eec0f311be 0x5c4727823d036e 0x303c4dd85eb0066) (w 0x26bc6dd81d905fa 0x21ac62c85fb05fe 0xf7469b80a1016e 0x1f94269817f021a)) (q (w 0x3cc46f80f51a9a 0x225c6b540339062 0x5fc72788e30226 0x133425a84b1096e) (w 0x237c07a80330276 0x35343f28d6f01e6 0xfc449240339062 0xa3c69c829281e7))))) (q (q (q (q (w 0x32aa07ac0030622 0x9d209dc3ed07d6 0x5fe12d828f16be 0x5443e18c7311ad) (w 0x77467d8a28836f 0x323404c822301c2 0x18fc6ae866d0ce2 0x20fc7268453085a)) (q (w 0x12dc26a83f70c06 0x116c5c6409988b6 0x7f204cc099096e 0x331439a835b0806) (w 0x373a070c425084e 0x334a0ecc42312b6 0x33c20fec60b129e 0x19244c94223856a))) (q (q (w 0xad43158888856b 0x15840ec88bd08b6 0x7f442d85f50cea 0xad4312888885fb) (w 0x29b422042b588b6 0x1d1438283dd922a 0x108c713825b0e9a 0x17642ea82b5117a)) (q (w 0x15842fa88d71326 0x216c0fe82fd11c2 0x7641d180d083fb 0x14f446b80c919a6) (w 0x108c6e787590d62 0xad442580be856b 0x23846e787590e0a 0x108c74e8afb11ea)))) (q (q (q (w 0x22f40fe885b11d2 0x189a15ac85b1aea 0x192443942fd8ac2 0xad414e829b1112) (w 0x19c5ea42b590b6 0x124415a83a3861e 0x19d415588ee87db 0xeaa229c8a911d2)) (q (w 0x209c36744d186f6 0x98429581ab029a 0x152c14782930b9e 0xad40338c4a89df) (w 0xdf41e884528c43 0x19c5068bbb120e 0xdb42a584eb0846 0x1c0c51387010e56))) (q (q (w 0x295a229c2b50986 0x19c433981df0b5e 0xe1434183051c72 0x2d405388e109de) (w 0x317c0338aa5141a 0x23a42a5836d08a6 0xfb415a883f1152 0x108c31088f50bfe)) (q (w 0xc26184898687db 0x10ec15a8c5f11c2 0xfb446b862111ea 0x114e2f38e1c87db) (w 0x35c4470817d1565 0x23d422d82b500ce 0x2661f688bd0132 0x264c1f6c6f911ad)))))) (q (q (q (q (q (w 0xad404c85af8bea 0x1b4c0db8c248133 0x21cc12d82910e02 0x222462f88bd1602) (w 0x6de15a817d0132 0xfb408389931959 0x180404c88890aca 0xfb615a81b711c2)) (q (w 0x1a9c2a884e707b9 0x2dc70788d71d2e 0x108c300825b0df2 0x74415d827e87bb) (w 0x4c415dcce106a6 0x284058880d17f2 0xa6428f88d7154a 0x22f42d783dd020e))) (q (q (w 0x6dc47083ed08b6 0xad40c980991112 0x25cc3b889708133 0xad62e989be836f) (w 0x1e8c38289d71231 0x5f409b83dd8f5e 0xabc38343ed8a86 0x19e413080911742)) (q (w 0x7ac0eb86bd0d42 0x138c7348c070046 0x1c6444f40918ee2 0x128c47842af8e0a) (w 0x2b4478451f8132 0x2b6444851f1196 0x22845c385850a2d 0x333c41f85af84a2)))) (q (q (q (w 0x23c40768635015a 0x2b647880ed1706 0x2384653837b1139 0x2b442d8d2f0a86) (w 0x108c47880ed0c6a 0x3292056c51f1196 0x174e1bb80071472 0x21cc12d8a4910b5)) (q (w 0xdec69e88f48c43 0x24bc22081750932 0x1bbc48e89151ba6 0x232c21180ab04ee) (w 0x2b42aa825b0a3e 0x124424c8db28c57 0x1266056851f1196 0x24542398e371479))) (q (q (w 0x23a44df82770dde 0x96c28f88cb0846 0x334c470862b0932 0x174a13bc62110e6) (w 0x1ed466685a307be 0x54446b8d0509ce 0x155413b81490f86 0x21cc31088e10c02)) (q (w 0x2b428f88cb0876 0x10ec333427790b6 0x182c13b894f0a3e 0x216a13bc0ad11c2) (w 0x16da13bc27718be 0x2dc49644998b42 0x9dc2b080ac8b6f 0xd4c59982e48ba7))))) (q (q (q (q (w 0xa7468546218382 0x10ec2e986491112 0x174e13b80ad0a3e 0x2384064853d11ad) (w 0x2b408387950c02 0x23a413b85d3017e 0x18ac69588888c57 0x41c14d8e9d11ea)) (q (w 0x2b42e9899304ee 0x2fa2056c51f1196 0x3a8c406451f8bae 0x114629d84508c57) (w 0x21ea31ac323051d 0x2094086811f1046 0x122c23c8a508c9f 0xdfc32780d50d52))) (q (q (w 0x2234033840b0162 0x193e0be84e306da 0x199e0d48c9d075d 0xa1433782591805) (w 0x11fc45e46cf8a3e 0x15dc03386668f2b 0x1cac369836d1a5a 0x1bf4380877102fa)) (q (w 0x19c64181490d9e 0x382367c36d02fa 0x1d2c5dd8e2707a2 0x1dbc3ba89d714be) (w 0xd6a3e1c36d09c6 0x199a3edce2707ae 0x1d343a486d70e56 0x1f0c69685770fb6)))) (q (q (q (w 0xdfc36781530142 0x102c4328c83070e 0x22341b686f900ce 0x19744c8817d116e) (w 0x34b2333cd031166 0x25cc3b880a10fb6 0x14d4544877b04fe 0x165c2d487ff070e)) (q (w 0x5f4333864f0816 0xdb42a288b7104a 0x54443281530292 0x22dc22287da8a6b) (w 0xdfc6b68952888b 0x34b2327c54b0b32 0x22dc44687c3088a 0xdb432780670a96))) (q (q (w 0x199e5e684f4888b 0x2eec53885cd07d2 0x1b4c3958e270356 0x122423c89730ee2) (w 0x47c06a86a90d5a 0x223445e89ff10f6 0x19c1b6854b09d6 0x122c0c986f910ca)) (q (w 0x74455583528d9f 0x13ac412813105e2 0x111429a88be83a3 0x17dc2a58e690e7a) (w 0x138c22f86f910ca 0x29c41c38bbb07d2 0x1a54037444586da 0x1b5c61c80ef03ca))))))) (q (q (q (q (q (q (w 0x11dc01484870772 0x11143bb87c302a6 0x152c5dd8a7107d2 0x22d4074806706da) (w 0x17dc44688b715f6 0xa622f86f910ca 0x1ac4037c11501a9 0xa603380290e5e)) (q (w 0x17dc01481d110f5 0x64c22e86f910ca 0xbfc5c8402988be 0x21942758029117a) (w 0x1ffa014c1930df2 0x11aa0f2c0290d9e 0x29c42e6804f07d2 0x1dc43958e271776))) (q (q (w 0x1aa4356848912e6 0xdb42a5811f01aa 0x35443a6404f80ce 0x13d42e785cd1c4e) (w 0x195c2bb836d0a96 0x22dc02787ff05fe 0x1b6a222c6f910ca 0x389c1f483d1084a)) (q (w 0x297c3a58bbb14e2 0x21ec02784450eea 0x223445e81e50532 0x2194261836d116e) (w 0x79622f845d0df2 0xfa4222c4870c2d 0x36845dd8a7108ee 0x1ddc3ba86b114be)))) (q (q (q (w 0x184208446b86da 0x1b6436f873f1c72 0xdb45dd8a7107d2 0x2aa43974535890e) (w 0x366c0f5864b0a6a 0x389c23b85cd09ea 0x130c235836d0a96 0x1112235c88d116e)) (q (w 0x2a8c235444588ee 0x30da235c1e508ba 0x11ac43d82990052 0x1be4432845f03ca) (w 0x17dc14c82ba8053 0x8e20f2c13105e2 0x69c0f08be7010a 0x1bb469d817b0352))) (q (q (w 0xfa439a83b90cfe 0x297c23b8bbb14e2 0x1c1435886d7090e 0x22ec6a587af0f5a) (w 0x22c410e88bd03ca 0x64c45b888d0212 0x19c1b6854b09d6 0x219405380b50142)) (q (w 0x21ec05887ff016e 0x185c09280d283cb 0x297c23b8bbb07d2 0x18545ed87ad090e) (w 0x8e6033836d0a96 0x2d4053806709dd 0x1b5c0d58e390e0a 0x22dc5d5854b00ce))))) (q (q (q (q (w 0x1c142a58055111a 0x19c03786d70d62 0x11bc63240558d62 0x8743ff406f9072) (w 0x28405b80b110ca 0x1b6a15dc4eb0326 0x29c421283e9081a 0x25cc3958e271776)) (q (w 0xdb406a86a90d5a 0x1ba235c4c300ce 0x11ac08689af0c76 0xaec01488b7111a) (w 0x1be443282ff01d2 0x3a243ef406f917a 0x22f415d802900de 0x13fc54b88ba80df))) (q (q (w 0x1ffc0c980670a96 0x219408488b100de 0x22f415d80290df2 0x13c43d446b89d6) (w 0x22c403787ff08d6 0x22dc45e82bb0212 0x1be37c886509d6 0x49411a864b0de1)) (q (w 0xfa42e6844509ea 0x1ddc5dd8a711c4e 0x223402a872f0e9a 0x1bc1b6854b116e) (w 0x1be443284eb0212 0x11ae5978bba8577 0x22ec14c85f703a1 0x11ac52f87ad0c26)))) (q (q (q (w 0x64c24587ff0262 0x424458806f0a96 0xa437c886509d6 0x239a014c2bb10f6) (w 0x7462718387196a 0x1c8215dcb350d31 0x1cfc2088125046a 0xaec02284870db2)) (q (w 0x29c423b83e903a2 0x42439787771776 0x1bc01481e500aa 0x223403386f910ca) (w 0xdb42a584eb116e 0x7fc1f185948053 0x15ec6f181d280ab 0x85a037c9270ee2))) (q (q (w 0x2c3c33987251482 0x2c0a0e8c8170b42 0x21920f2c797072e 0x18a4435845b18be) (w 0x9c0c9829f08aa 0xdec20541ff90e2 0x369c22d8a7719e2 0x5f462f8865096e)) (q (w 0x9c0c984eb053e 0x7fc2aa886b10e2 0x226c41b41ff90e2 0x21d4013885f00ce) (w 0x3a6210bc50d03fe 0x2c4c205857b02f2 0x104627180670a96 0x8d4631873313cd)))))) (q (q (q (q (q (w 0x2bdc1e7809d022a 0x193c208837b1c16 0x7544cc85db14ee 0x21b410b886508b6) (w 0x19c2a584eb10c2 0x9c42f88710986 0x2c6210bc1ff10ea 0x3182208c45b03aa)) (q (w 0x19c2758861166a 0xe14430886d126a 0x11ac6e88a7088d7 0x108c24384eb14ee) (w 0x29c448b843c88d7 0x108c235837d0952 0x21ac53b841110ca 0x21c40ff8875042e))) (q (q (w 0x325a0ffc54b09d6 0x1cd430b82178226 0x121c23b8bbb07d2 0x19c430886d16c2) (w 0x297c3d786b10986 0x7fe0ff87790f5a 0x10f62cb862f1771 0x3954298846b90ea)) (q (w 0x1d443e3844106f6 0x182c013885f020e 0x1d643258dec88df 0x5642e7844109f6) (w 0xc345f3875d06fa 0x1b0436483b9038a 0x2eac59a84871b02 0x2c9423b80a7016a)))) (q (q (q (w 0x217c430886d14ee 0x41c434860b004e 0x1d64382850d038b 0x170c602846a861b) (w 0x1f5c433841f04a6 0xc3473381250252 0x1d6451386b10f9a 0x182c013885f020e)) (q (w 0x5d4237877112e6 0x1f3c38281c4861b 0x21d42cb862f1772 0x36d41bd8e550a62) (w 0x217c083830d0882 0x25cc286860b004e 0x7160ba846f0ee2 0x317c435845513c9))) (q (q (w 0x182c0138193053e 0xb1413088fc861b 0x247448a8ba888d7 0x14443e78bb888df) (w 0x14541498ae30e0a 0x337a277c3110846 0x1f3c0e78385166a 0x14463818705090e)) (q (w 0xa4c0ba8afd0389 0x64c430837b0a22 0x12a418884230ac2 0x18bc277886b033a) (w 0x217c43680bf020e 0x6ca288c60b004e 0xa3c0e78bb904c2 0x1c1424387cd0672))))) (q (q (q (q (w 0x1d6451387110f6e 0x1444220846f15c6 0x67418884a909de 0x108c08388610c5e) (w 0x9c42f886d017e 0x71455d41b38c16 0x15840c983b709ce 0x182c013885f0846)) (q (w 0x7a0e2c1b310ea 0x1b74370867f1756 0x98c130828b0672 0x60c0c0850f0e0e) (w 0x1f1200fc92712e6 0x21ac55d801f0b96 0x1c6438286b1038a 0x218422087590ea2))) (q (q (w 0x21b405f8423020e 0x7e305802710be 0x28020e2c50d1135 0x30242d08e55099a) (w 0x714435817308aa 0x7c2b0881706f6 0x90a00fc1b310ea 0x2ab449e4173849a)) (q (w 0x7c18688448367 0x10442b284d6803f 0x180c3cb8cbb03ca 0x71600f886508b6) (w 0x219422d8af709a9 0x399c06e41e5803e 0x242c6c2893717ce 0x249c235833d1742)))) (q (q (q (w 0x45438c87050d62 0x124450887cf0f8e 0x217c18881070c5e 0x21d426a860b004e) (w 0x75429e886b1812 0xbf46ba85f510d2 0x7c432845b0326 0x88e2ed82228487)) (q (w 0x7fc48189831855 0x12dc43a8115062e 0x7544cc82230922 0x217c08384d70822) (w 0x116c301860b004e 0x7c432841510d2 0x90c42281e50776 0x175c6938470804f))) (q (q (w 0x39cc65d842d05fa 0x104c39281c515ee 0x116c30180270832 0x1b8200fc01f10ca) (w 0x7c3c140279756 0x8c43dc8936803f 0x7c73d410785a6 0x1b7c3c98a52838b)) (q (w 0x7962a68c2283ab 0x7fe3198465143d 0x185c36d830b0245 0x75a091c1ff0dbe) (w 0x389c02e895f0b9a 0x32e442b41ff81aa 0x3352121c47308fa 0x45c121412b8256)))))))) (q (q (q (q (q (q (w 0x1ac4430886d0487 0x18443d687670f5e 0xa2e00f887110ce 0xc2e12885571809) (w 0x139c1a082031449 0x165c1fa82c50a9e 0xce448187e910d2 0x21b431782391a1e)) (q (w 0x1c6418884c310c2 0x1e9449387af0d62 0x217c30887a3127e 0x219443586090a9a) (w 0x7c43888450946 0x7dc4ca430d8516 0x6ac1f4812283ef 0x21a46dc8b6107a2))) (q (q (w 0x21ac186887303ee 0xa2c261886110da 0x24fc3d786d70e32 0x18443d68a5f0f46) (w 0x7c438854d10be 0xc4467e884500ce 0x211430887af0e0a 0x48e00f887110be)) (q (w 0x124425b8d7b10c9 0x8e443441ab8516 0x1ac40d581d10a9e 0x21b430887af0f46) (w 0x217c14584c310c2 0x21d4422801f10e2 0x37e417b41ab8246 0xc3c0d541d18516)))) (q (q (q (w 0x217c2d081d110e6 0xf1a091c12310ea 0x150c0d5c60f02fa 0x48c435801f10e2) (w 0x7fa091c85f108a 0x299453b81d1823e 0x25b4275853b0fee 0x217c430887317b2)) (q (w 0x48c0c9801f10e2 0x12dc2d385a90cba 0x25cc3d786b10516 0x2c720ffc7a50ee2) (w 0x273c04887f71876 0x13ac659818114ee 0x48c0c9886110da 0x148442f828b096e))) (q (q (w 0x21ac00f8871012a 0xc3667a8a908473 0x21b440b8b7b060a 0x181c14584b710c2) (w 0xeee00f887110be 0x70c0c8c0470321 0x91c2ae81610376 0x58411c886882c3)) (q (w 0x48c00f82a10776 0x1c643d285a90b2e 0x275c3d786b10e0a 0x71443581ff0f46) (w 0x1e8c617886a838b 0x219430887af0e0a 0x7140ffc01f10e2 0x7fc42f41c590be))))) (q (q (q (q (w 0x15dc696886883ff 0x170c2e080950aba 0x1e944de87250ee2 0x19b430886410c7e) (w 0x7140ff84b70c0e 0x7c438828b102e 0x15c20e2c86b0246 0x15dc2e081ff880a)) (q (w 0xa2c4348a771a5a 0x166458b8e988473 0x343c2bb83390b36 0x15744d985bd0c5e) (w 0x2184436823909d6 0x1c64188886b0246 0x1e9449387710f5e 0x21d430887ad14be))) (q (q (w 0x21c404a885f038a 0x4943eb4239803e 0x48c114825313f6 0x1c6411c82a190be) (w 0x7c43886110f5e 0x380211cc1c510ea 0x165c30887a3127e 0x217c0e288750472)) (q (w 0x170a0e2c01f10e2 0x252c700859703fe 0x24fc52f82a115ea 0x1ebc3d187ad0e32) (w 0x155c14586111b8a 0x21c442f8123038a 0x83c14941ff803e 0x8e61fa83110682)))) (q (q (q (w 0xa860e3848710f1 0xce448183f50472 0x1c643828927127e 0x343c3d787a50f46) (w 0x7fc439862f0c22 0x217c430886d0622 0x714286801f10e2 0x170c11489aa83ff)) (q (w 0x2c3c2d08725061e 0x7142ab81ff10ea 0x7c438885f0246 0x44c5fe41238516) (w 0xa2c20f87d700c6 0x48c0188ac4838b 0x21c42518865096e 0x7fe1458817003e))) (q (q (w 0x136c532810d187d 0x184c0e282399a3e 0x128c43284b703fe 0x21c4145812310ea) (w 0x8e409141c5803e 0x7fe00f88710516 0x165c3518b6b0fed 0x21cc33485871922)) (q (w 0xc8c1478b3f0b96 0x24fc0ff849115ee 0x1ebc3d187050d62 0x714091828b0c26) (w 0x21ca0ffc01f10e2 0x7fc43282f71bba 0x7fe00f8871038a 0x8e631d8cdb14ed)))))) (q (q (q (q (q (w 0xda41dc81131a75 0x1ebc358886110da 0x3cc00f88710c26 0xebc1d6823910e6) (w 0x1e8c3d6893f14be 0x1f5c23180630c26 0x7fc202841f0e4a 0x71400f88710516)) (q (w 0x8e620c8e8083ff 0x343a17bc4970389 0x1c14191867b0fa2 0xdc443986110f5e) (w 0x94411c82f70c12 0x2e042a684e7108a 0x21c41458123012a 0x7fc29c81c5003e))) (q (q (w 0x18c0898bfe803f 0x48e01e8e6c812b 0x48a0e2c54d1099 0x48e12882f30bf6) (w 0x9841078487132d 0x1c14687828f0526 0x18bc3d787190672 0x129c25787a5124e)) (q (w 0x18443d1893f1206 0x78c43741ff862e 0x276418e8def0996 0x1d9c6ce80e71792) (w 0x1e8c3d68719127e 0xc5c08d8b770f5e 0x46e565865281cf 0x2892145c4b91c25)))) (q (q (q (w 0x18142d084e70a9e 0x95452d88ae85ef 0x2a1c00f43698452 0x33f468a81368777) (w 0x213417b88b5078f 0x63466e8c648823 0x2aac2c0855d0472 0x22ca0c6c82505ce)) (q (w 0x184c0e2818d0a8e 0x2da469489b70f4a 0x26540c6c2bf05f2 0x15dc1b687a0838b) (w 0x1dc47018b691ab6 0x352c3d787a50d22 0x21340e288b31abe 0x32a20e2c25b0c16))) (q (q (w 0x2a5408987df08be 0x345442542398c16 0xa445944658c1a 0x274c24bc84d08e3) (w 0x135e2a080948953 0x7a09fc13f003d 0x6360c684ef85e6 0x18443d787190619)) (q (w 0x7c5c28d28861b 0xafc4128a8705ca 0x12cc25c8c648a1f 0x139c2a78b9c8973) (w 0x14564d389108a23 0x198c66883f518b9 0x1a4449f87c11206 0x12f45d345218dde))))) (q (q (q (q (w 0x15c618f8aa08a6b 0x22f22cac26311a5 0x48c1a94633815a 0x1394701412385e6) (w 0x247442544e584b6 0x2dc272464f8dde 0x194e2d0839489cb 0x264234acc891095)) (q (w 0x241234ccdbd006e 0x1872367c84b140e 0xa4414782a9041a 0x18763d381d2841b) (w 0x1ffa376c4a3117d 0x348c3ef46f18946 0x3622392c4a3109a 0x324c00f473384aa))) (q (q (w 0x1cfe01b88b08e6b 0x1e0e033811513dd 0x154e2a98b3719b5 0x14626980510b85) (w 0x17123cbc6011431 0x7bc01d837707b2 0x3a0f7c5f50d02 0xdd400647a188b6)) (q (w 0x1e9e04c88ca86eb 0x1ede45989f711b1 0x137a3dcc1891bb1 0x1a1c354441b8836) (w 0xb4c371468781aa 0x1f4601b87fe8f87 0x1f5e61686f91165 0x2d0a3edc6f910fd)))) (q (q (q (w 0x1be440147e9966a 0x205e084801e8fef 0xad64e185cd0569 0x2174413c6f911b1) (w 0x16842f38e189063 0x4541814837876e 0x54415a43038922 0x14c215ac36d0a96)) (q (w 0x39f2422c5a3071e 0x21862fb885f8536 0x18044e44865803e 0xa74098817e90cf) (w 0x1bdc48882cf1116 0x389466f880f0e06 0x5fe01b80ad016e 0x7c0bf8e5d1199))) (q (q (w 0x35c20bfc8bf10c2 0x19c0d948618bee 0x5fc42e88bf0846 0x1a6c03d8a0a90d3) (w 0x121c23b83b90dbe 0x19c01b80ad0006 0x1a9c35a838506fa 0x23b408a86af0e2e)) (q (w 0x5fc42e8067127a 0x222a03dc869117e 0x10fa03dc07b1b26 0x1a9c0a5848708ee) (w 0x108c0018e0f1586 0x10fe05b8037015a 0x1ec00f88bf11da 0x3dc17f10ba)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,1769950938648330244),(6,119860593524869),(7,1139534415481471191),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1474612),(19,32038969451239472898416646),(20,117654522871849),(21,7674638256168252850309),(23,4706083584322330994628697534021797),(24,1148541611648426089),(25,1139537164662710374),(26,1613965),(27,2072663),(28,9003056068993060470933),(30,1139536612759576738),(33,169333179719709),(37,13825794191),(39,3911164642925668966420),(40,4990062092083231716649647153291425),(42,138554371768461),(47,139104865665144),(48,35738288988177),(50,9408979023550479835298),(52,70126220762169645747806343),(55,126035202730826948493983789),(61,1144051210053664894),(63,16040190086),(65,8120434708),(68,6494006103054195196039),(72,38093843182739435180031860022050808099663746605062),(73,15975249690491451768851),(74,8121024529),(75,544992734080368693),(76,138555177050236),(77,4685936917165254262831),(78,69823350833160),(79,63475284052849770200481939),(81,122414069709917650826706950),(84,176477925204030),(86,16912449623),(92,1099008066954502340),(95,761166618121920564),(97,1720444884026376243),(100,136904567070889),(101,7564011834922329391249),(102,3837377668279762657288),(107,1148554809681100897),(109,6287809437951726278513988089298948),(110,1176501089039917271056484411686916),(112,487338849928804001879045708723054625439748),(113,38387453493361538668937248),(114,9261301474976778084557),(115,933445177480538992481072070721),(117,96716463925149484414402589),(118,8121024599),(119,3837215523849770270737),(120,4464580456143218941960),(121,1720444885033148487),(122,7708108024709214460612606094024708),(125,1139547610023649464),(128,153938003746869),(131,37783433323410446352719904),(132,1026920227353051177),(133,5801467373239612149856074912120846),(136,126454307012629),(141,626473226745202405267799023778),(142,12886081569),(145,9334921797192333410464),(147,18791276561),(149,1585320401457127441),(154,16980123821),(155,206716307038249),(156,544992733073539092),(157,1720444885033164879),(158,71939646596776409890603142),(159,1031430430090666036),(163,140204712419449),(172,10773132750418941878276),(173,423386196279033876),(174,10773348927599706152964),(176,8486533699387809702057),(177,1139510223205400738),(179,1044949475578585250),(183,810742502202318980),(184,1026915284316102788),(185,102266460979345),(194,170432825974825),(198,76472860089334900412325974),(199,105014636109975),(200,126455515504777),(203,9408979015856448610466),(204,1062977070509138065),(206,572025878461734977),(207,15034163287),(213,544992736429219881),(214,169337474687012),(215,139105000005837),(217,391858252256124936),(218,73751411787513494880026761),(219,1878058225996431380),(226,626465669851831492632902287413),(229,307041168638452088749129302044),(231,8276168942867201505423600160178242),(232,3969995475882552868658945477198097697797808148),(233,1711437685778645052),(234,63473212966838806576712382062795522114),(235,7221260807318735326679160785797124),(236,56630687858708),(237,9408956494009484279928),(238,102266259734690),(242,1477247203600285737),(247,616565474747797338793866231973),(248,105016045478050),(250,626471411474697911224667209873),(251,1139537714687148200),(252,140204712960188),(254,9298280544162104180776),(255,4686036011203214983233),(259,13209264929842041069615),(260,8120705074),(262,767560304968341831482909958172),(266,631425288912419899384035377314),(267,1788082988123496465),(270,9335079421529151479956),(273,74357977846845786507894990),(283,32038674262801896899411984),(284,68009973429050993957060661),(287,544992732268199956),(289,1585421007576637506),(292,572013783364026409),(299,11364333886018043682836),(302,1387141674538803220),(303,1139538264443338925),(307,169329153187869),(308,140202632265903),(310,1035933475532513344),(313,11363757328498919055401),(315,138549740404823),(317,138548935098465),(319,846777897163456660),(324,76471679290509012086063144),(325,140202833731744),(330,1121519466880368809),(336,37783027517579166059348027),(340,20804247611),(341,47833319743517),(342,631423777459952433327488295118),(343,130868618329269356206563365),(344,124826092160020613624643610),(346,55528894308372),(349,30830781591473530024927238),(350,1117020816129425449),(352,67132261031769992436841700808414363654),(353,14905446628856040898589),(355,125355600846953),(357,11363649248705133297709),(360,1071984268623224977),(363,1103503969194827933),(366,262462633392378466706752110620),(367,16980402364),(370,869298643609600157),(379,1148544913941840040),(382,1121530462735098025),(384,1148557009912398040),(385,8227819849765290942484),(388,1148554809681158358),(389,1148544912532709545),(390,4612231012260845723710),(393,175926222905361),(394,11806488200064071442464),(398,210015244501051),(400,38387305766268417840873500),(403,127008962699471),(406,17047224511),(407,25233924199),(412,114859759342613973703311405),(416,4095636594410358423596),(419,170428463538214),(426,80273342496835),(427,3911115110478472429574),(429,3911083585281550499844),(430,224307217989731),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(436,732925187909534921514426220585),(437,1603338648727339085),(440,1139537714687344809),(442,1031444175261311109),(443,13691822212),(444,15302434948),(452,1013431975841890449),(453,463918595878305799),(454,12027736550504854511622),(456,9187519006129992007815),(458,1121527164602982526),(459,126457663250566),(460,129757942767783),(461,126459139006569),(465,51682885509161),(468,19932373030),(473,7563957791726800871560),(474,139104932896936),(475,140204444541154),(476,15053020595190753755202),(477,869298643609600052),(478,923326993851793540),(479,123160269340877),(480,6287861445940891941744253690232848),(481,932334193106534532),(483,66527366201385),(484,986377388634980484),(485,13909299928128272351273),(486,119860593524899),(489,1148555360443310255),(494,1697914241036107814),(496,1769950940997263366),(502,66527366266921),(503,454892702174330912),(507,1148536666665394383),(509,8523817054),(511,9408965512753544028359),(512,38387896273771601955635238),(513,218257487446025),(517,3800484181234002763814),(520,631418638934707059968753451070),(522,136904567431383),(525,1013428677172789393),(532,22951977047),(535,123709555400911),(536,16980295843),(537,92369446043669),(539,4990062093292194452270970297450628),(542,1720506457818898497),(543,58279955177513),(546,37782843005090887818035216),(552,544994935452770372),(553,9261373541367915528231),(554,140204444541112),(555,1387177408264028189),(562,69827109388341),(563,1477237857751433257),(565,562985691710447648),(566,18858123317),(567,227054990180414),(568,125358687567913),(578,229254952878133),(583,153935990202388),(585,572017632325673008),(587,125358688239702),(588,9408961001457939103841),(593,15100485719),(596,76472970769799342133084246),(604,9408852910117939150934),(608,1148545462288638128),(611,869299194304995488),(612,1148557009912176828),(615,8255381566),(616,1477290086164365320),(619,8121016337),(626,56631627259945),(628,15436906723),(631,139101174472756),(632,1148557006153883817),(639,9335174016364457664680),(642,1062977070777794724),(645,140203706269907),(647,11364158225840898162774),(648,127008962420909),(650,8120664117),(651,1148524020670759033),(653,1108013067185864867),(655,1130504673687797908),(656,28226666638434625639966135747261900456676647411756),(657,5172635970095348083144870864814295),(658,1062976519612530855),(659,1099005867796832419),(660,18790719496),(661,262463237744544753136515039236),(664,1071984270166769830),(666,9408956492909435781240),(681,1139537714687058082),(690,136904701681880),(695,125355265302633),(696,252559717614711136174987091972),(697,32947139744644019507281964),(698,20736802824),(702,1639370194458083372),(703,1639378441399271468),(711,1139536614974103716),(712,8449626711987857039533),(713,34087410860040),(714,32038969419713175794016260),(718,1648378493358686254),(719,1648386740299874350),(727,77077544427625092583014521),(729,1144045712428351662),(730,77078356174465467019624610),(731,51682885410848),(745,138546787311669),(750,544992183921844265),(753,1139540461050339489),(759,999917878962077875),(779,262472305868950137102397882384),(780,423386195876282387),(781,175930383802416),(782,4686036011203349512252),(783,869298094524833937),(784,4705996928519433412526169365127304),(786,1121523315305357481),(787,1121530463204942039),(788,136904768684216),(789,138553498763388),(793,16913186940),(794,20804788274),(795,1441256895997812768),(801,74357940935341591244529842),(804,532533),(807,20737679413),(809,1148554809681158270),(811,16980476092),(813,188022998622278),(815,136354475212829),(816,945885326617261420673136975940),(819,484582695638971730457588166712555475583020),(825,140203706269886),(826,138553766936645),(828,1751936540138848260),(829,20804788262),(830,15237379927543069704211),(831,1787965337157812228),(832,9187541525778134745284),(833,1823994134176776196),(834,1842008532686258180),(835,626454483229301974949662195720),(836,16980271292),(837,32644834507279763107266628),(838,9408979015304142626978),(839,15384953880132746117139),(840,3547445),(841,23019135029),(842,69827377766453),(843,1148553161353314526),(844,1139547607271809150),(846,3481873),(847,981897982156013608),(848,1751958533056086060),(849,1071986468787331217),(850,14352044320389790793794),(853,3449113),(855,3514649),(856,3547417),(859,153938137980948),(860,3514655),(861,3547423),(863,3252517),(865,3350821),(866,3186983),(869,9408979022453518377122),(871,69827377741877),(872,1026926829791813737),(873,3481897),(874,140204712976574),(875,3547433),(876,14499618272979467206722),(877,307041169819174324852864073756),(878,1783483730447679532),(879,14942340130748496445506),(880,1819512527466643500),(881,1842030525603495980),(882,1144006668691431464),(883,18790637576),(885,9408979023553902657698),(886,1144038014772559993),(888,1013427574372507676),(889,66523205206036),(890,47833453920309),(892,6778429481),(893,58337681351883070110957725),(895,127243353521455010417049632),(898,3547447),(899,1878068121400131634),(900,8120705077),(901,25300574249),(903,188023401332823),(908,3547457),(909,3252551),(911,9187347846801680384148),(912,3837138962656239288328),(914,10331190108852526907513),(916,3449161),(917,3481929),(918,186923755388981),(920,1121531562716307637),(921,8301971688004395319432),(922,9335178503470135394356),(923,80273342496875),(924,139648446742625),(925,1026900988382969956),(926,13134550210374361489413),(927,139103255052384),(928,864771401797632064),(929,1134987379439861884),(931,1139548709803647145),(933,3514709),(935,1071984269764190384),(937,38387896273771601955954735),(939,57181517570089),(941,1783494179029631042),(942,11438305440068817715206),(943,1143994578694602878),(944,138551350796352),(945,9113736533432499347620),(946,7383678611800449153276179147948052),(947,3514721),(948,963850593599782998),(949,1139548711145636009),(950,1035908187637710950),(952,3416421),(953,3481957),(956,25233924137),(958,1099005318041018564),(959,3481959),(960,13135221294547998662757),(961,3837215535395447840806),(968,1008886589873487968),(970,138552827191382),(971,1121523316177772713),(972,1139516820946329748),(973,657604719426961424),(974,76473561115149296941154461),(975,36573991008492343938850836),(976,1139547610023682263),(979,138555176222816),(980,881506399096678750456002289700),(984,126034354072493372836585513),(985,51177427936563469212387987540404125700),(986,1099008066954502308),(987,9371972927815626293313),(988,9408884439712303276201),(989,1117012568181407864),(990,37783396461468940560269372),(993,123617277219031559224901678),(994,20804280370),(997,16980222013),(1000,139102583488540),(1001,16979877909),(1003,9335079439671092756533),(1005,1026926272452141097),(1006,175934545059905),(1012,262470492369517728869279506438),(1016,19931742246),(1017,1121530463137570985),(1019,1026906480504545308),(1021,1441205211435089980),(1022,761166618121920577),(1028,13208422760010325221414),(1032,1261037034668171272),(1034,563016478237302820),(1035,1026874047126208553),(1036,238051180060713),(1038,25233924197),(1039,1441187619047702557),(1040,1071984270032773325),(1041,9408708773487171616928),(1043,1144039658133823529),(1045,609138741206458775317888958598),(1046,1148541614467293329),(1047,10805567541),(1048,1144039660952993845),(1049,89618654216292),(1050,9335178535358925750435),(1051,140204444541118),(1052,123709555335328),(1054,193520556818512),(1056,13691822245),(1058,1044962121573064870),(1061,20804788277),(1067,84628718488134521172017184),(1071,1121530463137472681),(1072,136904701575349),(1073,4464580473187864035348),(1074,136904701190196),(1075,1121523866067706025),(1090,139103456190638),(1097,572023677492101152),(1100,139103590326429),(1104,1148547662855143593),(1105,9408979023552426016954),(1107,1116972980930379896),(1109,1788117074863382532),(1111,10921017483819036778504),(1116,51682885238791),(1123,544992736026566716),(1134,1787965339506745350),(1139,32039854985043497655115782),(1141,66527433334804),(1147,1148555359436914878),(1148,170978420686877),(1149,3984965150914137276503),(1151,11363757359285445885972),(1152,6936804533563372576901),(1153,1720444885033271358),(1154,210015244755038),(1155,22952001623),(1156,1148524020670759074),(1157,18791014417),(1158,252559717614711136174987067396),(1159,53332152991752),(1160,20670021685),(1161,16980418683),(1162,3383639),(1165,75264413961647174977241248),(1166,3383607),(1167,2547993),(1168,34088417493012),(1169,4161183776),(1171,3416445),(1172,229252738285621),(1175,188022797295635),(1176,139103724937380),(1177,194072325898302),(1178,15053106172379766816834),(1179,14020088513049668362285),(1180,20804255797),(1181,140204713124076),(1182,18791014408),(1183,3383679),(1184,47833453961266),(1185,9408979025203170099362),(1186,1387144422915194909),(1187,1387154319325175837),(1188,126456656355462),(1190,1387164214594281513),(1191,134702322122872),(1192,139104932896952),(1194,3137913),(1195,1396185711593791535),(1196,140204713083068),(1198,186923755429908),(1199,1531384958537973769),(1200,9408974512256620175567),(1201,631419546145666184945985667229),(1202,140204712665269),(1203,1026944424730042468),(1204,238048294379556),(1205,136349911810069),(1207,8120434696),(1209,3416405),(1210,32988905865236),(1211,1139538264443338948),(1212,9408708771837098868896),(1213,66527366127657),(1214,1148554809747972277),(1215,2150190453584401461496005454520324),(1216,1720444884831944769),(1218,2629943),(1219,1148544913942167758),(1220,869296994543542434),(1221,71636566447463096424087620),(1222,70126220951342823417462991),(1223,77078356084376432981581986),(1224,136905774579798),(1226,16980418748),(1227,262470492037476332793191841836),(1228,1121530462735098040),(1229,9002857885867424587923),(1230,139104932896956),(1231,1139516820946182196),(1232,139104999710901),(1233,139105000128573),(1234,3088693),(1236,66524010545172),(1237,66524816064560),(1238,139653278580805),(1239,139104999612573),(1240,8412724196295184293984),(1242,1139538264443338916),(1243,3416373),(1244,175930383802428),(1245,16980222140),(1246,102266461036706),(1247,3025572302003441532948),(1248,153942903398544),(1250,69824827408437),(1251,1148554810553598136),(1252,1121531562716209321),(1253,8523817057),(1254,3449209),(1256,544992733879042077),(1257,1139516820744904864),(1258,869299194305093801),(1259,3383655),(1261,1139541563179573456),(1262,1139532766213980314),(1263,186921540542484),(1264,1148554810553467064),(1265,869299194304897169),(1267,468418346275307528),(1268,140204712845519),(1269,8120942679),(1270,1396185707835703334),(1272,17114833125),(1273,544992735825420350),(1274,274854729019115366590001463342),(1276,886464203846024866999950450725),(1277,1441221704109391904),(1278,31435650401713008196976648),(1279,9335079428127295185064),(1281,544996035031523369),(1282,1148557009711120606),(1284,51682885140488),(1286,3837314625583842885640),(1287,1139514621721690274),(1288,1720444885033271361),(1289,169328817643556),(1290,9335183018066892357672),(1291,9002880402216092803241),(1292,1121531562514981033),(1293,170428463489062),(1294,1139514621251829917),(1296,257522057164172478927826354196),(1297,95668787273862),(1299,3514711),(1300,12886466733),(1301,139104932913336),(1302,89464348029142593159110694),(1303,186923621056532),(1304,76473634987712128990503090),(1305,170432825565222),(1306,126035018141776923609833493),(1307,125357211033664),(1309,4686022494354267406365),(1311,2213847999418753777672),(1312,130857454665901),(1313,169881056583700),(1314,140203236565127),(1315,572025877991792700),(1317,9408970004258610659534),(1318,9298230997419579539660),(1319,1144039658134380649),(1322,812187197062890234389511913540),(1323,1148555905367113890),(1324,37783433354935644885319712),(1326,1071984268556165296),(1327,3514697),(1328,130857454641328),(1329,66527432966161),(1331,869298094524981415),(1332,1008898681883779112),(1333,869298093920936096),(1335,9298230997419579277484),(1336,1477236207812902953),(1337,153938137784337),(1338,544991085618315332),(1340,139101979713693),(1341,8560329707622189408425),(1342,20669964324),(1343,140204444541157),(1344,108210298332288151586324518),(1345,963875881494577216),(1346,169333179818037),(1348,851279847053607069),(1349,140204443983974),(1350,7121289990348714778769),(1351,2531609),(1352,21475369020),(1353,169328347856932),(1354,8523259936),(1357,227057674731585),(1358,8523620405),(1359,11275468809),(1362,55531176009748),(1363,1062973221010538656),(1365,106115355779234),(1367,47833453690900),(1368,391858252256002086),(1369,69823350751240),(1370,2629913),(1371,1040454673789214919),(1372,292768063861030932),(1373,20804280358),(1374,1148557009711120574),(1375,9187586568371679527126),(1376,126454307012705),(1377,29139809894420),(1378,9408839394919600980130),(1379,20804182054),(1380,1540401502702059558),(1382,292766964349403144),(1383,18790817824),(1384,609136625549358421578226147490),(1385,1261037034869424133),(1386,66527433064455),(1387,10470203527),(1388,869298094524989473),(1389,1040471),(1390,140204511650014),(1391,9076897086833086128283),(1392,1441187618913329169),(1393,47833453936678),(1394,869295895300382880),(1395,1333122667527872550),(1396,188025012019287),(1397,77078356151934276219707554),(1398,292768063861080096),(1399,58337681387915715420618897),(1400,107598382910851808959635501),(1401,77076142290422957662797969),(1402,1139538264174731440),(1404,136351857418281),(1405,136905574113464),(1406,1121523316177813670),(1407,10773132750418941878293),(1408,1121520016703365301),(1409,9076811514592278274246),(1410,8301904131262011048076),(1411,74357239909522245437104278),(1412,139104663568484),(1413,1139547611433074872),(1414,11364509455475414466564),(1415,140203236532443),(1416,68009198625294443101831325),(1418,314470321470415540720478142508),(1419,1711436585125814331),(1421,123709957578897),(1423,8781713155606768705717),(1424,14316060564862980653060),(1425,1062977069368484009),(1427,1013428677844263072),(1428,123709555318944),(1429,1013430327178879136),(1430,9076870067985173766183),(1432,1139544859096760482),(1433,869295894897680544),(1434,224854557237254),(1436,4686036011203483730014),(1437,8523538482),(1438,136349911851128),(1440,139105000005820),(1442,126458199326803),(1443,123709958062287),(1444,846777897163456533),(1445,9076843046387410083975),(1446,299613528476544799993112174624),(1447,9408911461310067622054),(1448,1022420481855627428),(1449,3539065),(1450,4612163442873272016902),(1451,1026943868463816800),(1452,32988905865245),(1453,1040457422433992870),(1454,860284847150874779),(1456,1477247205009571848),(1457,8449437547608159715461),(1458,139103590449315),(1459,8301827554674377588872),(1460,963856087936049173),(1462,1139510222869782592),(1463,139100369043621),(1464,9408947493955041632418),(1465,2924825),(1466,1720444885033402430),(1467,544971293200875552),(1468,572023677492002848),(1469,9408947485158747242658),(1470,1396256088727994491),(1471,9261364533069014925476),(1476,257522056610770156716539805716),(1477,9002857885867424759941),(1478,123709958062285),(1479,1878038432035807252),(1480,9335079425378516115624),(1481,139103724937379),(1482,210027525693534),(1483,35736678301704),(1484,18790744083),(1485,1139510222534189204),(1487,19932323944),(1488,20804255763),(1489,186926976614468),(1490,1148557008100319422),(1493,222655533981702),(1494,8302007728900203085969),(1495,13208337187768711561257),(1496,2398355985746635161608),(1497,981897982156210240),(1498,609133602681357510002217107588),(1499,14462706768234515324934),(1500,1720444884832075841),(1501,180326685605929),(1502,170427658084359),(1503,138553900974177),(1504,153934379614215),(1505,69821538762760),(1506,208924121587772),(1507,1720444884831576111),(1509,38387896201692564689485856),(1510,37480722203628425615786028),(1511,37480722203628425615786033),(1512,1139536612759609513),(1513,32038895664264827462058000),(1515,1639378441399271473),(1517,66525151658025),(1518,11216408561937858002960),(1519,1603340298196131876),(1520,1139544857821593757),(1521,8120967209),(1522,18791276585),(1523,20804149295),(1525,13208337187768912715823),(1526,9408974506756511072358),(1527,153934379614213),(1528,1117016417545928864),(1529,1067419639053328420),(1531,153934379614228),(1532,869298644079050780),(1533,66522601127944),(1535,66527433064456),(1536,170428396429350),(1538,1148545463832150192),(1539,13134568226422474448964),(1540,140204444541144),(1541,1603338648727167012),(1542,107598382910851810972704773),(1544,1139516820744863892),(1545,20805312562),(1546,18791702536),(1547,9408978994413287415970),(1548,115464222261428487545389103),(1549,13134550210374361784388),(1550,18858582120),(1551,140203236507838),(1552,1148557009711014095),(1554,162734633459748),(1555,11806488233050628382752),(1556,108312969494662),(1558,139102583586856),(1560,1860053722890387477),(1561,10920940888539839766533),(1562,1026940575633997924),(1564,10920940921525859852293),(1565,153935990128657),(1566,175926222913568),(1567,66527433064468),(1568,4464580466589988864008),(1570,66527433433158),(1571,1612355194233610310),(1572,18790916104),(1574,1144020420103487504),(1575,1603340298196131908),(1576,210015244632123),(1577,25300574268),(1578,544994385696464934),(1579,138552827674710),(1580,139100369043618),(1581,139104664338552),(1583,6912925737),(1585,14905446628855839596585),(1586,981902380337037398),(1587,71636529581036133147615374),(1588,139105000128717),(1589,1139547610426122409),(1590,9408947493957323702462),(1591,1396172513494868009),(1592,139648446742549),(1594,292768064666337300),(1595,9335151507164829851816),(1596,1139544861982556347),(1597,9408947485158948569250),(1598,3837359653880984641544),(1599,4685941425714898853967),(1600,76473634987715428330553532),(1601,3800484180132679155720),(1602,572013780276609032),(1603,869295894964133941),(1605,69827377766438),(1606,1148553159809392795),(1607,1144052852139499615),(1608,139101979811997),(1610,725146067439616008),(1612,126455112474729),(1613,74356907868128918665052294),(1615,2941239),(1616,122408425186410819356295234),(1617,9003056068993060839629),(1618,74357498236005667501834374),(1619,140203236565190),(1621,1720444885033402462),(1623,139104932913368),(1624,74357719601440902302318798),(1627,20804427841),(1628,193520556695584),(1629,9076811514592278274183),(1630,139103523487844),(1631,1396172513696170031),(1632,170431214927879),(1633,51509735027119074660946957828498800644),(1634,108210962388052657274740804),(1635,1441220604597739537),(1636,15385724025360873979957),(1637,544971291791433748),(1638,1121523316177797284),(1639,1135033558257049705),(1640,14020088513050138124341),(1643,18791276597),(1644,227055460081702),(1645,16980590821),(1646,16980418779),(1647,28790415380),(1648,9187347847901191864477),(1649,18790817797),(1650,1148544911525945506),(1651,9408961008055076266199),(1652,13135149190774271000644),(1653,16980082861),(1654,136904567357624),(1655,139103590383803),(1656,1103503968993730758),(1657,9334921799940239065116),(1659,77078356160925530475372706),(1660,18790645767),(1661,1013431976446140573),(1662,170431215026217),(1663,140204713124028),(1664,136905708314808),(1665,140204444524728),(1666,1121527164602982497),(1667,1711498163213295741),(1668,37480722203628425615786021),(1669,1121523865598214328),(1670,33249297426094277889024070),(1671,572025880273862718),(1672,7708078290577981584557795260669972),(1673,767554863326387013758646296597),(1675,9335174022961527431336),(1676,68009198652320438912565405),(1677,1878038432371351581),(1678,2547833),(1679,1013431975909269661),(1680,18790621192),(1681,18790817809),(1682,71939646596776409689276550),(1684,169328817643540),(1686,1603340847951962213),(1688,123709957603409),(1689,544991083806138388),(1690,1842126183651868678),(1693,224868918902816),(1694,1148545463832068262),(1695,1148548761964372158),(1696,102770059001129490243297300),(1697,123709957603473),(1698,140202833731774),(1699,1139534415481462938),(1700,1117016417008877632),(1701,206716307021865),(1703,29058670600),(1705,6198754593640183758868),(1706,136349106503713),(1707,47833453862944),(1708,75264081897717705106325636),(1709,139104060186781),(1710,1148541614736162970),(1711,9150611998933997396054),(1712,1139530566855147724),(1713,47833453690909),(1714,140201759989950),(1715,7564052382712339865754),(1716,1643850149081956356),(1719,139103657705574),(1721,1035947775090065607),(1723,1842008535035191302),(1725,227055460081726),(1726,15090697696478322892806),(1727,136349911810145),(1729,9408884439714182652111),(1730,18790744069),(1731,8523538485),(1733,1837526928593633346),(1735,463926293265309734),(1736,9335097462319832539309),(1737,136904701386933),(1738,1121530463137833175),(1740,140204511649982),(1741,1603338648727339044),(1743,851216067861938196),(1746,8412679167448890220630),(1748,1148557008301646014),(1749,11474370266987869519910),(1750,8412679160297299820596),(1751,140203236565158),(1752,123709554950289),(1754,188022327492615),(1755,11363649242107861958661),(1757,139102919237789),(1758,1139547611432681641),(1760,1108013067185733795),(1763,1121497474097553571),(1764,1044941228771451043),(1765,4686022500404601618494),(1766,1148555360645005502),(1767,188023401275474),(1769,20804059155),(1770,207264250781734),(1771,4686036011203483729982),(1773,572025880273813598),(1775,1135024764311314518),(1776,901327947572963502295234478148),(1778,9408852905719624155286),(1779,123709957972128),(1781,1720444884764966974),(1784,262463237744553761983627837444),(1785,274853519207743932435632537604),(1786,8412679160296561352741),(1787,136905774579814),(1788,1148557009174143191),(1789,1008926177124515936),(1790,262470492037476332790507159556),(1793,11363649242107862130708),(1794,126457864577158),(1795,8523259933),(1798,6287861451685392770460917581717557),(1799,18790916137),(1800,8560329705974398263431),(1801,123709957988512),(1803,188025011888210),(1808,9408974510600371904551),(1809,9076870068535266394247),(1811,186923755388948),(1812,604186074354943536044875022504),(1813,69827109388326),(1814,95668787273879),(1815,9002826357370357186621),(1816,31435650271098722056478758),(1818,18791014441),(1819,3911115115426409390098),(1820,1819512527936544812),(1821,1697910390195208240),(1822,9408974452874400833575),(1824,139654889193569),(1825,15089914069593136472110),(1826,207263780880446),(1828,20804558913),(1829,195720251244645),(1830,1135026966690889852),(1831,1035947774888738918),(1832,77078097870500594793889958),(1833,1013416031178530973),(1835,56494705102122083274499010222427963412),(1836,37782842924017844161134596),(1837,9408708777335999340706),(1839,77077322904561673680732317),(1840,9408979010356273127603),(1841,126455716831366),(1842,1144040757645729833),(1843,18790744071),(1844,13134550211474074664996),(1845,20771337532983820851159295846537904132),(1850,139103590449321),(1851,933476915768205935775851126804),(1857,9076843046387410395302),(1859,9150598490336890331256),(1863,136354475253880),(1864,1139547611432755369),(1868,37782842924017846845816876),(1869,136349106503689),(1872,12544240888116188323860),(1874,123155772317792),(1876,18791014420),(1880,8523538461),(1885,92369446510632),(1889,1139547607807819828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755183 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fe01b847f0159 0x356234dc47f1199 0x1a6a35ac00706ee 0x1be446c807b082a) (w 0x23d41da88308d37 0x189234dc1930d36 0x31ac720462588b6 0x21ae0c48e8290d3)) (q (w 0xb344078be105be 0x1ada166c843057e 0xb3435bc4850d52 0x23d42f9855311b2) (w 0x210c30080b708fe 0x2174434888b0ab2 0x4bc40742cd8d36 0x30ec3f7848b1b62))) (q (q (w 0x2dc16784850d52 0x236465781fd1116 0x105422d82fd0c4a 0x1a6c42e82cd119a) (w 0x365403d41fd80f6 0xb360fe801f0bee 0x1694544899d1c81 0x10ec08483951086)) (q (w 0x23340fe801f00f6 0x272400f407b859a 0x156430081fd0d37 0x219a03dc07b10ba) (w 0x1ec39c41fd8aa2 0x272203dc2cd119a 0x8ec0dd42cd8ab2 0x28a453747398312)))) (q (q (q (w 0x11aa434c25310cf 0xa7422a4307860e 0x21b623f863288d7 0x195422587b91439) (w 0x180431c83010dd6 0x1ea180c5f30ab2 0x1c643fd47b99812 0x21be1db807a8ff7)) (q (w 0xc14785950525 0x21c62d68d3e8b2b 0xd044fa84690561 0x218400f42b187ea) (w 0xc16c8e6a88d3 0x2bcc72d8aee90c3 0x21d624c807a90e7 0x3d243cccbd11ad))) (q (q (w 0x89404540f599c6 0x8966d288b08117 0x106a027c0b1009d 0x1aa4069441b825e) (w 0xdd4666488f80ce 0x353c3e7416d82da 0x1ac449380f4912f 0x1f3c3e387190e0a)) (q (w 0x213445b887b1772 0xa6c2cb862f15b6 0x139c57d83b700f6 0x246a07ac01f0bee) (w 0x1544273860100a2 0xa6c1da87a701ea 0x117400f85f715f6 0xdc43d405188d2))))) (q (q (q (q (w 0x14bc0ba8ab281eb 0x15442738601072a 0x7c0fe884f00ce 0x2ee21cac46908b6) (w 0xedc03d862f112e 0x139c3d383950b2e 0x7c0fe884f00ce 0x21f41da846908b6)) (q (w 0x7c028845b03fa 0x2acc03d405188d2 0x37ec42289e902ea 0x13c4008a791b76) (w 0x28ac14d884f00ce 0x2304462801f0aaa 0x11a422d887d00a2 0x5d4114878283fb))) (q (q (w 0x112c2bb85310b7a 0x1384182866d09ea 0xedc2d088370bce 0xe562a585550c02) (w 0x1e0e29881750b25 0x2e845e08bef1be1 0x1c143588c27062a 0xc5618880030e32)) (q (w 0x2ee41bd85970f05 0xc5439787cf14e2 0x1ec3178311020e 0x4544478771072a) (w 0xdb4462884f00ce 0x1e9c234845b1182 0x82c57641078aaa 0xfd41508341041e)))) (q (q (q (w 0x1f3c49b8a111772 0xc4431780030f82 0x6d40508c3a8543 0x1a40e085ed0fc2) (w 0x24043c8818b1c22 0xafc16a88011336 0x1ac419e833b0452 0x231428682a10e32)) (q (w 0x115403d81150622 0x17dc2aa81070536 0x11a422d88c1003e 0x116c43e81fd0f4e) (w 0x11a2034c05108d2 0x62e034810788ba 0x29c1be83851cb1 0x6d65528a0d016a))) (q (q (w 0xc0fec54b00ce 0x32a150c36d0846 0x2904526816716ba 0x1ec2d08837180a) (w 0x4bc58d8491033a 0x32e2aa8645083e 0x25742208db50fd1 0x25cc243891508ee)) (q (w 0x108c00186a90d4e 0xdf45aa895c862b 0x5d469e4395870a 0x14e403d82930bdb) (w 0x24dc0eb81cf1c72 0x1d742e585cf090e 0x2eac36086c90542 0xdb428680b5166a)))))) (q (q (q (q (q (w 0x1c141c2837d06f6 0x1dcc3a2893f0e9a 0xe543a587bf0e92 0x32c3ea41cf8006) (w 0x1ff440980cb8fea 0x73c55280d1073e 0xc54485836d0556 0x146c14d80ca839f)) (q (w 0x1cac538855515f6 0x242c0e784410eaa 0x7c2fb8601062a 0x32e1b682ab0846) (w 0x96405081491c5d 0x1c1c4ae84fb178a 0x108c4b98771124e 0x15ac2b6856706da))) (q (q (w 0x1f9c2488b1a839f 0x1aa43a8890b120e 0xaac0658807039e 0x191400f85f706da) (w 0x21940fe88468197 0x108c0658883146e 0x217c42640cb8006 0x7c2fb80cb0052)) (q (w 0xa4166884c8197 0x180406587a7006e 0x12441d14029803e 0xedc2d085e70cda) (w 0xdc05687b70c02 0x21fc459886510a2 0x1a4028818b0052 0xc4441b807a8053)))) (q (q (q (w 0x116c43d4051860a 0x12f4502406990fa 0x364c01440cb8b5a 0x364c00f4029803e) (w 0x130c0cf84688317 0x155443a41cf8052 0x124c64588888543 0xf640ba85250452)) (q (w 0xe440098afd07be 0x165c193818b0726 0x11742fb82650c86 0x14440ee84c308d2) (w 0xa468285a5003e 0x27a155c60109ce 0x1124226836115be 0x190c0b682ab194a))) (q (q (w 0x17dc30081dd04ca 0x7c28884e70aaa 0x130c234845d064e 0x27e0148d050b4a) (w 0x50429383771999 0x7c2fb809f0016 0x11fc42d409f8aaa 0x7c04f810902db)) (q (w 0x320204fc1cf0052 0x36ec084869f156e 0x27c1da82ff14f2 0x7c2fb86010aaa) (w 0x73c01484c308d2 0x27e43280290542 0x35ec1bd84911ca1 0x164c353817508de))))) (q (q (q (q (w 0x2bb20e7c067159e 0x1a7c0ba8a610452 0x112c25d84bd1a7a 0x211c094819f044a) (w 0xc142618469003e 0x15540c58865013e 0x35c2d0865d0ca6 0x45c0e7419f8052)) (q (w 0x194c2d0819f0212 0xa400f86010cba 0x27c196809f060a 0x130c083409f8316) (w 0x11fc13d41078052 0x67e329807a8317 0xed4014809f0315 0x7c083843b0212))) (q (q (w 0x27c75d41078052 0xa643281070052 0x27e0018bc11a69 0xb7c3e8886b17c1) (w 0x389c15f8069128e 0x2dc242855918d6 0x20942f986010fae 0x26dc01480371166)) (q (w 0x1fcc3eb406992e6 0x41e01480370be6 0x130c03486a91d51 0x41c43d845d016e) (w 0x12e2034c029006e 0x17cc49d86eb0b1a 0x33746b04107904a 0x193c488410980d2)))) (q (q (q (w 0x17cc32a82bf039f 0x20bc48d427b8052 0x9ec31e81dd0b62 0x139c12f88250212) (w 0x1174083807b0aa2 0x1804014803700d2 0x16342a98e28820f 0x20942f9825f020e)) (q (w 0x9ac01b855109ce 0xed2034c0690052 0xa2083cb930aa6 0x1be44274109953a) (w 0x31ac084825f9182 0x41c034845b0052 0x9ee324887c8213 0x424034845b153a))) (q (q (w 0x2a3c6db41098052 0x26fa150c05d15a6 0x342155c1571712 0x9ea166c7030d5e) (w 0x230437c884f18d6 0xa4034810708b6 0x9ec05b86b684f7 0x18e42f989a30052)) (q (w 0x1ea18ac10900f6 0x1fe2196c10919fe 0x1a3442384810602 0x1a437c8315065a) (w 0x1434084807b1516 0x2442034c27b0052 0x195443f82bf1486 0x1a405b86390d96))))))) (q (q (q (q (q (q (w 0x41c2f9802904f6 0x42403d850d1516 0x41e05982a080d3 0x383a084c5751c05) (w 0xa86148827b923e 0x32ba13dc27b1095 0x2a7403d406980d2 0xc5637a884c8603)) (q (w 0xcb6059805b0211 0x1a4240848b0f4d 0x22243248028870b 0x11ac42d439180d2) (w 0xc0403480290df2 0xa403488d70722 0xa41db83008723 0xc0623f839109ce))) (q (q (w 0x2182084c0670211 0x45c08483ef014a 0x26dc4a6410984b6 0x1ea084c6a90212) (w 0xbc39c43918d2a 0xbe0e681890476 0x33a1cac2bf15b1 0x424567439f821a)) (q (w 0x42612d8117065a 0xa413581ef0a05 0x7be2a884e70bea 0x33ec25b884b00f5) (w 0xa470786a7123a 0x20e434f432d88b6 0x4c4595832d1652 0x1fdc3fa432d88b6)))) (q (q (q (w 0xcb6014825f065a 0x21ba127c24f1519 0x93c3f08113152a 0x200417287f30bb2) (w 0x189414e8dc9005e 0xa4135832d0ab2 0x67a196c797049f 0x93c014884f04f6)) (q (w 0x116c2b2419f865a 0x67e127819f065b 0x306449b82b11771 0x1362127ca11090e) (w 0x124436742b1905e 0x116c01482b107bf 0x30ea158c0690f4e 0x1ee21f7c0b70d52))) (q (q (w 0x93a158c45b0562 0x1a4438987c70f82 0xc4448884850dde 0xc286807b0c5e) (w 0xb3c46088c504b6 0x1a43d3802910fa 0x286c22585ec849f 0xedc2f3805115ba)) (q (w 0x12142ac86fd1812 0xa416788c104be 0x21f412780690f4e 0x29fc127c19f0562) (w 0x1c4c3e0833884bf 0x11dc4db86910a42 0xb3c0018911090e 0x97c03d83110c5e))))) (q (q (q (q (w 0x1a43d388c510fa 0x93c275819f0052 0xe14180824f065a 0xbc1288b10833f) (w 0x11c44268559053a 0xe143ff882504d6 0x1ad2127c19f0052 0x246c0f7882b0b06)) (q (w 0x93c27385511432 0xa413586010262 0x7be1c2819f0ffe 0xc2448d843d00f5) (w 0x1f7c09786ef127e 0x244437b86af1876 0x2dc03488bd059e 0x1ffc0f7887b0052))) (q (q (w 0x1ea127c385033e 0x170c60285970cc6 0x1564129841f00a2 0x11c4713884d0b92) (w 0x30ec3ef824f1166 0x1bdc49f86af0e96 0xb3c05b89110dde 0x22f401481ef10f6)) (q (w 0x1ea028c069033e 0x22f401486950612 0x67c02888b100d2 0x108414e886883df) (w 0x424526884d07f2 0x1a445e8029077e 0x11540f788b3116e 0x22c424c80d70b42)))) (q (q (q (w 0xe442aa819f00a2 0x22c403488bd0052 0x19f2028c19f00a2 0x36c455842b0206) (w 0x1b746898ac3029e 0x5dc49c89150006 0x35e12d891d0522 0x35a06dc10f12e9)) (q (w 0x14206bc25b04e6 0x1ee03d80291b0e 0x1a43f981b110cd 0x168422a843b0612) (w 0x110c1bd8d3d0bb2 0xc1449c8703144e 0x2b742488029106e 0x155402883b70bce))) (q (q (w 0x154044410380f6 0x16f426683f90842 0x33941a285c314c2 0x86c081829f1446) (w 0x289c221837b1a7a 0xc1424889390e06 0x16842f3883715ba 0xc241db8c0908aa)) (q (w 0x10ec034802904d6 0x144286807b1516 0x148c33940298aaa 0x12dc22d85ff0ce2) (w 0x33c41ff822280a3 0x1ee25b80698bae 0x3442044c29b003d 0x122c056410386ce)))))) (q (q (q (q (q (w 0x180c5814109806e 0x7be24587f4833f 0x2eb4595841b0d3d 0x2a7c63e422388b6) (w 0x248c00f424f8faa 0x187c4f18299060a 0x45c3fa82f5049e 0x107c3ea424f8902)) (q (w 0xd1449184dd0226 0x1a44f0801f060a 0x213c22d8b0100a2 0xa429c836d049e) (w 0x204c63d855b10a2 0xbc400f40518c06 0x116c03d8ce680d3 0x1a7a03dc5ff0052))) (q (q (w 0x2bac264824f8976 0x204c2f989e900ca 0x97e427816d0bfe 0x11fc427429b896e) (w 0x1ee03d825e8563 0xdbc37b86a11641 0x76466f818106da 0x2dc16482d91562)) (q (w 0x30b418a84230ba6 0x21341c1825b10aa 0x373403e8a4a84bf 0xb9463d85a9044e) (w 0xc140ba89e305ea 0x17fc12d89390522 0xa64439407d84aa 0x1f54096807d003e)))) (q (q (q (w 0x1d6438286b1024e 0x214c1c188130cb6 0x1f6427884d0052 0x214c1c181211ac5) (w 0x213c03e87f50052 0x97c429407d909a 0x4346b142278052 0x89c00f82991046)) (q (w 0x214c42683831026 0xa6441142278052 0xbd412f801e85eb 0x1f411387f50262) (w 0x1f601488531026 0x1f414d805100f5 0x14454e885c80a3 0x192c32b885a80f7))) (q (q (w 0x121469682bf0aee 0x7a03ec53d0ee2 0x345c00f42278532 0x216c42784eb00f6) (w 0x1ec1da885080f7 0x212a03dc2b110b6 0x214414dc07d0dfa 0x2a7c1d742b1882a)) (q (w 0x214c158825e8603 0x1ec028885d0052 0x7a12fc299003e 0xa44298b010536) (w 0x33b4428805110ba 0x3a6214cc07b04be 0x83c383829b84c2 0x15ec3a88d0d18fe))))) (q (q (q (q (w 0x23ec5748d8f0c5e 0xe0c13b84ad0846 0x212414c884d185a 0x14e4028885d10aa) (w 0xa442984e30c52 0x9de12f8ced10a2 0x1c7a14ccb290d3d 0x964178861f1382)) (q (w 0x1ac46c38b3b003e 0x3ac457487f50eb2 0x14442e802910a6 0x9dc22d884d04be) (w 0x33cc32b405180f6 0x1b04586407b8902 0x55c510425f8d06 0x184442c427786e6))) (q (q (w 0x161c1278c7a8563 0x204c32b89e90b12 0x5b4616860705f2 0x1ac4121424f8fea) (w 0x18443d687670f5e 0xbc428a801e8613 0x12041274315857e 0x2e2c00f424f90ba)) (q (w 0x17405980d0865b 0xd4417882a2868b 0xc404a42f1869e 0x213425b8813158a) (w 0x217402888590946 0x9a018c24f109e 0x350a013c1810306 0x12dc01887d50266)))) (q (q (q (w 0x14442c84a3109a 0xc6127884f10ba 0x2a4a127cb49003d 0x1a442e785cd1d42) (w 0x2dc3d289730f5e 0x326419382c6870b 0xede076884c8723 0x75620384c503a9)) (q (w 0x2162073c4a101cd 0xc321dfc8530052 0x4bc111430d861e 0xa6659382988447) (w 0x1dc23b80d90209 0xb4c19b8229011a 0x14c20180270d66 0x2aec7548b9904c2))) (q (q (w 0x4544a0830f0366 0x1aec35887050e32 0xe0c220848b0eb2 0x1fd420f812f0846) (w 0x1ac4485848b0faa 0x215442484410eb2 0x214c1c18051108e 0x1de42684230052)) (q (w 0x12dc4f48b8d0d3d 0x218c29c8af4811b 0xb9c00f8aab04b6 0x10cc32b82bf05e6) (w 0x3664098c910b0e 0x384c1dc810d1a75 0x21243fa848908f2 0x1ac468f83e710aa)))))))) (q (q (q (q (q (q (q (w 0x41620986130f5e 0xab20d9c4b50722 0x2dfa156c3c50976 0xbec00f42e78bae) (w 0x5a60b4801e85e7 0x7a0afc15f003d 0xa1400f42818502 0xa0e141801e850b)) (q (w 0x7a171c2e3003d 0xa1c00f42ef85de 0x9fe13f801e850f 0x7a062c26b0189) (w 0x17dc00f40c18182 0xcde2fd801e85f7 0x7a1c8c5fd003d 0x99400f4297852e))) (q (q (w 0xba6174801e84cb 0x7a175c2eb003d 0x5ac00f416582ca 0xa8e13582a282d7) (w 0x5ba14fc26b053d 0x9f400f416f84d6 0xbfe17f801e84fb 0x7a1fcc94f003d)) (q (w 0x2a2400f43ff935e 0x10ae572801e8843 0x7a21eca0f003d 0x2d4400f444396c6) (w 0x112e53c801e8893 0x7a226c965003d 0x304400f445597f2 0x11ae67b801e88d3)))) (q (q (q (w 0x7a249cb91003d 0x305c00f44999046 0x132638f801e898b 0x7a266c9a1003d) (w 0x226400f44d98e62 0x146e6dd801e89f7 0x7a290c97d003d 0x398400f45239736)) (q (w 0x15464bc801e8a4b 0x7a2a9c9d3003d 0x1e6400f45559ca6 0x13c6278801e8ab3) (w 0x7a2b2c9ff003d 0x32400f456b8ec6 0x87610e801e8193 0x7a2bacd91003d))) (q (q (w 0x13fc00f45ad97a2 0x58e0b1801e89ff 0x7a2e5c9d5003d 0x2dbc00f45d3942e) (w 0x17ee5b6801e8bef 0x35622fecc59003d 0x2c0400f460184d6 0x193e53d801e8c4b)) (q (w 0x7a2c8c591003d 0x9ac0fb465399c2 0x19f658f801e83ef 0x7a28fc51f003d) (w 0x12a400f41238246 0x1446288801e8953 0x7a346c873003d 0x9ac0174225844a))))) (q (q (q (q (w 0x7e17a801e805f 0x27ec4ab82c3103d 0x36da135c11f0622 0x22ea161c37313be) (w 0x1f1443d42f58106 0x2c417a412d825a 0xbdc45a46b5821e 0x94428b834e8d6f)) (q (w 0x1bb40c681c5026a 0x2654254418d8472 0x1bc20c6c18d09de 0x182c0c681310d6a) (w 0x1bc430586b4831b 0x304c26341c58262 0x71412d8515057e 0x8e630887af0e0a))) (q (q (w 0x8e424585550de1 0x2fc211cc18d0c66 0x182c19189030922 0x24fc0e2818d0c66) (w 0xeb2254c6110f46 0xd3a263c13b01e6 0xb740ef851719ca 0x5dc45a89390552)) (q (w 0x209445b833302fa 0x18443d78705038a 0x12a43768239109a 0x634319848b057e) (w 0x18443d787050526 0x22cc1f38986838b 0x1654342857b0772 0x11dc24388b519c6)))) (q (q (q (w 0x1934131817b02fa 0x714267828f0526 0x634319888d116e 0x249c3d786b10e0a) (w 0x8e442686110f4a 0x1c920e2c4a90dda 0x1bc403482a993c6 0x1ac40c686330916)) (q (w 0xc1411c86110f5e 0x10d438344a9838a 0x5f43188d7706ba 0x2534148852b02f6) (w 0x34a405e80ab04e6 0x223445b84a904b6 0x1c143d2818d0c66 0x213430887af0d22))) (q (q (w 0xaa4378435d8472 0x18cc1ae82bf0916 0x18443d786b1031a 0x6360e283050472) (w 0x1b820e2c48b0de1 0x8e63418319063e 0xaa605e814f1351 0x20a13cc14b04f1)) (q (w 0x2042041c0b1021e 0xc1449c435d80c6 0x17141ec8504886b 0x96c15043d98b06) (w 0x89c01488b502fa 0xa42150c29d109a 0x9ec45f42cd859a 0x64c1508df51a06)))))) (q (q (q (q (q (w 0x96c3f88c248953 0x12a401488b502fa 0xc8c08789208953 0x2644267c7ff16d2) (w 0xe7c02986208aab 0x1c0c35780b701a2 0x21342b082511096 0xa8441284a90aaa)) (q (w 0x1e7426745559322 0x182c62d88250542 0x133c2da88be899f 0x22ca267c2a1104a) (w 0x18862aa82a11a02 0x17c2318cc5b0f39 0xa1a342c64104ca 0x1f0a35ac26505d2))) (q (q (w 0x12cc58d46bb858a 0xa342e78bae8967 0x1ebc3d1870513ae 0x1b264d2894c8d83) (w 0x181c31f84bb0cd9 0x1b3e27789948d97 0x212a056c0370159 0x5f436046ef9a3a)) (q (w 0x1bc6378880a8d83 0x22f207fc0ff051d 0x1c1e15f82cf0cae 0x10060be83110801) (w 0x16f238fc47f1161 0x22c20f8cabd03e2 0x1adc6af47258902 0x1ade426860b0a86)))) (q (q (q (w 0x1f7a073c0e70c21 0xd6c39641198232 0x4b409387de8e5b 0x49e12d839f16d2) (w 0x304c093850f069d 0x1a44358870504b6 0x1e52093c60f0f5e 0x634458812709e2)) (q (w 0x16a443d853b04a2 0x1f7a093c5a1116a 0x115c3ff812d09ae 0x143c1a781f9117a) (w 0x96c38286911826 0x5840ee412d96a6 0x22cc0968297027e 0x16842d488b5024e))) (q (q (w 0x49e43d8251104a 0x145c2e580691bbd 0x28417a412d89e2 0x4b40af82ef04fe) (w 0xa5c305818d1162 0x4b64128551021a 0x170c09fc4051079 0x4fa0b0c6730922)) (q (w 0xe844b7413f8922 0x4fc2e0857708a2 0xbd633984910996 0x45c17a855d1165) (w 0x304c0b08557116a 0x1ebc3d687050ece 0x22c4096825b0c22 0x21ec1288127031a))))) (q (q (q (q (w 0x1ac4567884c824f 0x4b629c86150f5e 0x304c2c2825b1b59 0xbc43ff41618a2e) (w 0x584096810d0242 0x1ebc38285c10c16 0x4862e185390c2a 0x1ffc029810f12dd)) (q (w 0x1f7c09982f1011e 0x19cc25c83e31a46 0x1ac42e0884d0c16 0x170c29c86150f5e) (w 0x13da047c1211162 0x173c2ca88b3181a 0x145c60981df0b0a 0x1c143b8808f060a))) (q (q (w 0x22dc30a87af0f4a 0x15dc2e18539109a 0x1d9c09f408f8b82 0x12e2090c7790f5a) (w 0x19cc09088b10832 0x24e420882248243 0x1ebc3ef8705083e 0x1adc60e86151a46)) (q (w 0x213409083050652 0x22d45cf83688243 0x20941208ce50d6e 0x484047412d909a) (w 0x1adc501408f825a 0x165c2d085a9116a 0x21ec093884d011e 0x342c72f8c56811f)))) (q (q (q (w 0x20942ff85b50ac2 0xa8468184970542 0x23e43d808f1176 0x22ec0c689cb1161) (w 0x49e42684a90243 0x4b63058d5f0c1d 0x21341508d0108e1 0x31b2090c8bf0242)) (q (w 0x1604591413f8bc2 0x5f46d788de82c3 0x39d463b422582ea 0xda60ed84dc85eb) (w 0x1e603c8409010d 0xa1a043c90510b5 0x14520b4c2f302d2 0x21642668655057e))) (q (q (w 0x2734158428780a2 0xac618b89030f92 0x1054179c16d109d 0xe840ce884c8743) (w 0x184442c83b510b6 0x284442d419d939a 0x26521f1c19d0f92 0x67438a83e30fba)) (q (w 0x3640d98a14833b 0xf8e028885919b6 0x104608681331aa5 0x21641db84b50209) (w 0x10cc64a410580a2 0x14442c8d1f09b6 0x125c0998a9e892f 0xf8c043449789b6))))))) (q (q (q (q (q (q (w 0x24fc2868c99076e 0x14442c832f0f46 0x1ea043c19d108e 0x211c23f885b0b02) (w 0x1ee0ce8087109e 0x21e42e89f102d9 0x163434f419d80f6 0x181c25b86ea876f)) (q (w 0x204c61685f909af 0x2c6c48587d489e3 0xcbc3d786b103de 0x12dc278885b108e) (w 0x216a27bc41510b2 0xc427b41ef83de 0x213c03d885d09ef 0x2dc61d450f833a))) (q (q (w 0x2dc08189288aa3 0x2162081c927059e 0x143c42684a300ee 0x67442784f110b6) (w 0x17f203dc07b10ba 0x2bd44ed81f70432 0x17e4273854f1946 0x674121884e833b)) (q (w 0x1eb41bb86b10ece 0x2e4308803b0f5e 0x21542fc85811262 0xa442c88491026) (w 0xc20cec07b10a6 0x214c014885907f6 0xa4158421980f6 0x2c3c410869e8563)))) (q (q (q (w 0x2134193854f0b42 0xfee01488590946 0x21741588219108d 0x216c23f884f07f6) (w 0x1ee03d8853033a 0x21720cec3eb1269 0x128403d42198b42 0xac44f8885c8563)) (q (w 0x27d4687450f82da 0x288c10184af0646 0x217434f8463090e 0x16041fd858310b6) (w 0x143403d884910aa 0x143c427802910b2 0x14bc296838f1c46 0x10da1fdc60909ce))) (q (q (w 0xfec28085030076 0x23fa1fdc60909ce 0x10de3d78691016e 0x19dc3828a3310b9) (w 0x288c308821b0f5e 0x5d41fd85d70722 0x1ec2488e230a5e 0xa442c860909ce)) (q (w 0x16361918d0e87f7 0x216c1fd85cb8b2e 0x86401488590bf2 0x8641fd45fd87f6) (w 0x1ebc35881008cef 0x1ec33b86111a1e 0xfec2cb802910b2 0x4040fb885a8203))))) (q (q (q (q (w 0x21744898bb88203 0x18443d1893f09e2 0xeda0fbc02910b2 0x58c32b863b0b62) (w 0x7dc42384ef050e 0x213c27388130aea 0x17f41fd85970a1e 0x163442c41018202)) (q (w 0x216c1fd85970052 0x4061fd82190202 0x28e08f80a304d5 0x4020fbc71d14a9) (w 0x32ec1cb41018a9e 0x67e301845b033e 0x375c331891310b5 0xcbc3d1893f064a))) (q (q (w 0x214c2cd841510b2 0xac442742198202 0xed41d042198432 0x25142e88d4084d7) (w 0x3946b940bb8176 0x3962f4844f09aa 0xf8c15f89b9108d 0x1c64158884f132a)) (q (w 0x9ac42c832f0f5e 0x672143c10110a6 0x19fc1c383ad188a 0x2d461386dd0dc6) (w 0x30ec0928cc7014e 0x7bc58d87d5153e 0x12444248855108e 0x1ebc35887190a82)))) (q (q (q (w 0x216c19787ad14be 0xd5c0538a62833b 0xeb41d783f1070e 0x1a7c3ea8a9f08c6) (w 0x125c2028419083e 0x124442a819d020a 0x297c2a0821900f6 0x9ac42c832f0f5a)) (q (w 0x213c143810110a6 0x676143885b08fe 0x7be5e382051011 0x213a043c19d010d) (w 0x67442e808709ee 0x29a2043c10110a6 0x21c426807b0946 0x213403b80ac80f7))) (q (q (w 0x1ec42c816d109e 0x67a03bc087185a 0x228a03dc029078a 0x21e25d89dd01be) (w 0x1dc05080b70439 0x67636c81f68203 0x39a205ec0bd0585 0x67e3b882810292)) (q (w 0x12ec34f85871275 0x17cc4ac82ed1146 0xc4303816d13d2 0xafc46341f78cba) (w 0xc442389590433 0x7dc42c82c70cba 0x864423426b80ee 0x2164163865d0062)))))) (q (q (q (q (q (w 0x1a7a0fbc07703ee 0x176c0fb89bb010e 0xc430389e904d6 0x13f2043c16d0cba) (w 0x362c5e686c315fe 0x33a432c41f788fa 0x2bc210cc62d0b8e 0x1e143b241ed83da)) (q (w 0x86433086a503ee 0xafc239864508fa 0x1dc44b9833703da 0x2f342e3866083ef) (w 0x199a135c4fd09f2 0x10e42e485cd0cc2 0x7dc23e826b04e2 0x11cc3b8864503da))) (q (q (w 0x75452a41f792e6 0x34b427a871d0b8e 0x9ae23e8bcd0db2 0x9c62bf88dd0f0d) (w 0x171c1d384f50702 0x11f41358661080e 0x21545c787a902aa 0x1ebc348843b1092)) (q (w 0x297c3d1893f0ee2 0x18543d284730f5a 0x1982143c07710a2 0x1dc4322826b0432) (w 0x67210cc33708e6 0x11f40cec66103aa 0x1dc469684f50b8e 0x1eb452f87a3127e)))) (q (q (q (w 0x75630a87a508e6 0x67210cc1eb0431 0x13e47348c0b0b8e 0xa1c17f81d50432) (w 0x24fc52f847303ee 0x1e943d187ad0ee2 0x212442a82c70c2a 0x1dc428836d0876)) (q (w 0x21c42e816d0c8a 0x75623e8856833b 0x275c66284730252 0x13e43bb876f0d62) (w 0x211c1b6884910aa 0x214429e84e300a2 0x2164014885300ee 0x1ac40ea4219833a))) (q (q (w 0x4a423987810eee 0xbfc28d869f07ce 0x5b442488550896 0x214429e8051108e) (w 0x2164014885300ee 0x1fec3e741d5833a 0x26c72186a1063a 0x1e143c587891942)) (q (w 0x1b9423e825b0afe 0x191442488550137 0xa44298051108e 0x35dc160426b90ba) (w 0x330423e83b90dbe 0x212442a825b197e 0xa44298051108e 0x3314239807710a2))))) (q (q (q (q (w 0x1dbc382869113ae 0x5541358d2d0eee 0x5b41b6821903aa 0x1dc428853d09c6) (w 0x67442c802910a6 0x26c0ea4219810e 0x1dc46968e6903d6 0x211c29e82190e4e)) (q (w 0x2164014805110a6 0x21740b68645033a 0xdb44248855010e 0x1a7a043c07710a2) (w 0x213c03d845b085e 0x3c14c409b810e 0x1c8c6bb8e26801f 0x13d40208a550b9a))) (q (q (w 0xf441d383af1a5a 0x25cc3b88a5f07ae 0x216430a87a50f5a 0xdb421d88490136) (w 0xf3c1d8807710a2 0xbfc15284928083 0x1dc014848710b6 0xdb41eb84508137)) (q (w 0x279a0b6c07710a2 0x1f5454f8125081a 0x214c0b688590446 0x21441b680410136) (w 0xccc043884f00ee 0xb1c29e83be8083 0x10404dc07710a2 0x2444ef828e8083)))) (q (q (q (w 0x6040c18973123a 0x242c2c986a90d4e 0x1f41f74091824a 0x24203ec07710a2) (w 0x1f5454f807d061e 0xdb442488550446 0x21c427807710a2 0x74070407d8136)) (q (w 0x1d6a048c43901a2 0x4040ac885b0d7e 0x212442a8091016a 0x25cc3d786b10082) (w 0x138c3d189d7198a 0x39a40f587ad14be 0x26c30a87a50ee2 0x1f442c836d08a2))) (q (q (w 0x10e2048c07710a2 0x24405b80bd01c2 0x1041b6884910aa 0x1a4403b885109c6) (w 0x275c3d289730f5e 0x18543d68a5f0f46 0x1f604d807d10b2 0x400e838d16c1)) (q (w 0x1b64361871d03ae 0x17346cd84250772 0xebc1f48b608003 0x19e401f82908123) (w 0x24400e81590d7a 0x366c27a81eb0002 0x21542e885cd084e 0x21441b6843b1092))))))))) (q (q (q (q (q (q (q (q (w 0x1ebc382804100ee 0x1eb452f87a50ee2 0x214c01488590c2a 0x75a000c09b00fa) (w 0xdb43b8884912be 0x1dc4288e270046 0x26c30a87a512e6 0x24dc4af8158816b)) (q (w 0x249c42480b50b8e 0x524291885b0046 0x21440008e270142 0x18543d2897300ee) (w 0x1f4429802910b2 0x171c49b40b58136 0xee436181d702b2 0x216c23b80b50122))) (q (q (w 0x21540a480230a46 0x1dc4020836d1092 0x2843d68a5f124e 0x1dc42880011c4e) (w 0x216430a87a512e6 0x26c03e88530052 0x8e48584448003 0x2952020c2ff0cad)) (q (w 0x1ac43ad871b0046 0x18543d68a5f0f5e 0x14dc0c78de48047 0x12dc2d0850b0ce6) (w 0x18241bd80f310ba 0x1f54416885c816b 0x2d453a84090276 0x15dc020885b0046)))) (q (q (q (w 0x427c84fd09c2 0xdb421d884910aa 0x21c427807710a2 0x1e8c49f87a50ee2) (w 0x214c01488590c2a 0x30c2000c09b00fa 0x2e3c276864704de 0xdb416787bd0f52)) (q (w 0x1a443d1807710a2 0x18543d287710f5e 0x1f4429802910b2 0x216a05ac0010136) (w 0x1e9400080b51992 0x214c01488590c2a 0x1dc428836d00fa 0x376c42d40018136))) (q (q (w 0x4c46f380d90922 0x26c02888590062 0x21c4278001108e 0x2c6c20283008063) (w 0x41434f84b11a3e 0x297c03b885106da 0x14442c86150f5a 0x213c00088470136)) (q (w 0x1d6a000c031010e 0xeac66280a70806 0x25cc395877f12ba 0x138c05687510eaa) (w 0x26c1c184410706 0x108c424885506da 0x128c42c802910a6 0x1dc4288001109a))))) (q (q (q (q (w 0x60008c2d05e6 0xc600081090fe9 0x34b46628bcf067d 0x1dc44eb872b0e2e) (w 0x1aa435386ad0d5e 0x138c34380d5057e 0x161c6cf865680fb 0x135425a83170d3e)) (q (w 0x212403e8a9f083e 0x21441b68051108e 0x122423c809b00ee 0x23442e800f021a) (w 0x43fa848b10b6 0xc4426807b08b6 0x4219802910a6 0x146240884e801f))) (q (q (w 0x3e00087f5001e 0x12dc30383370dd5 0x133413b8d6880fb 0x17442e684271bc2) (w 0x33e4713863b0912 0x36421981b30d3e 0xdb4018884d1092 0x1dc44b987af0d62)) (q (w 0x18543d2848b10b6 0x1fd400788590136 0xc603b88510002 0x211c68d80b103a1) (w 0x1ac44b987710062 0x26c30a87af0f4a 0x1dc428884906da 0x3c42c80010fea)))) (q (q (q (w 0x600087f500a2 0x1ebc08787050419 0x183409c8c3f10c6 0xdc0c6400f84b6) (w 0x1462aa84ce8063 0x1de02f80370c41 0x43408983890fd5 0x1d1c08d4087952a)) (q (w 0x20ec15184130b02 0x21c479408d882a 0x23407d883b131e 0x1de5848077096a) (w 0x44f4827b1061 0x32f446a80fb053a 0x434709407780ee 0x23cc5d283051242))) (q (q (w 0x17c25a80b7010e 0xa7407d8050810f 0x14601b86f90002 0x58203bc08700ee) (w 0x306c39640878826 0xdb41c28157189e 0x2363d2877112e6 0xe6c36885a30e9d)) (q (w 0x151c14480870a72 0x21e03b85390a9a 0x30fc3f3810d0711 0x12d4043800f012a) (w 0xccc3228031016e 0x1abc1ae407780ee 0x200c6a186f70fc6 0xafc17c83491a52)))))) (q (q (q (q (q (w 0x15bc5988655005e 0x2bd42a38c350c76 0x14e42a6800104a2 0x381c401408780ee) (w 0x21c2ec8ad105ae 0x65c2588a4f026a 0x18241b8856f186a 0x2bd405b854700ee)) (q (w 0x14e42a6800104a2 0xe6c66e8e4e810f 0x1dc1288af5010e 0x153400085410a72) (w 0xa472740878062 0x3a6c408409b8f76 0x202c6a186a90fd6 0xafc17c8349090a))) (q (q (w 0x20ec5988655005e 0xb5c703880a805f 0x23cc01785d915a2 0x20ec46f8add0c12) (w 0x12c403d863b026a 0x1dc043853d0136 0xbe29c825115ea 0x29e584862711a9)) (q (w 0x29c2a5802f0001 0xdda017c0870a72 0xbd431d8af506ea 0x160441d8651007a) (w 0x14e401785f9082a 0x31da017c077010e 0xa744a8403d8a72 0x2d662d805f007a)))) (q (q (q (w 0x18c43e88e070d31 0xbc043829d1b8e 0x21c017805f04a2 0x42a58cbc817b) (w 0x21c01780b5017a 0x23c2aa8120805f 0x21e19980371176 0x22ec15085551b79)) (q (w 0x2b6c34c40b5810e 0x2d4043805f053a 0x2d625887ba810f 0x202c3f58c911636) (w 0x1dc54a810f0226 0x24245d240bd810e 0x2f447940d9896e 0x21c41d813501b2))) (q (q (w 0x36637c8966817b 0x14603b80511869 0x1442c385e309bd 0x1e8420a800101b2) (w 0x17cc22d80fb05fa 0x2342028c087017a 0x265400780779c96 0x1e943b883330c8a)) (q (w 0x1a4448882bf016e 0x14401786130f5e 0x23541b68686801f 0x23541b680cc805f) (w 0x14e461f880b1d36 0x1ac0a48a670382 0xcb4140898902c6 0x2b5c2f5863d0ba6))))) (q (q (q (q (w 0x156426685ad0142 0xa5c08681310266 0x13bc19985fb0aa6 0x1460078625066e) (w 0x21e050821d12d5 0x13bc0438113005d 0xbe000862500ce 0xbc043c00f0d9d)) (q (w 0x3c02886250fd6 0x152c01e80a6805f 0x319a01ec0010a72 0x12d419887bb0442) (w 0x18f41a18e8709b6 0x133432b81f50c76 0x20ec19b84ef089a 0x21c2b281330c4a))) (q (q (w 0x3c19b803d005e 0x17345d1402f80a2 0xdb40b884f508d2 0x4d42c38c35001a) (w 0x15dc266863b132a 0x25cc00784ef0cae 0x153430987a50ee2 0xf601780510002)) (q (w 0x31c2b1838f160d 0x16ac00480070b86 0x5c470984131556 0x16040fd8141096a) (w 0x189405084690bee 0x17a42ef84ef0cae 0x14400784cd0c7a 0x10447094007807a)))) (q (q (q (w 0x153401e84b5000e 0x1e01780510002 0x5243ef80630199 0x17ac2a982810266) (w 0xdb429e86550002 0x1f440438cbd08e2 0xa411388b50f3a 0x1c018882500be)) (q (w 0x3c2778337006e 0x17ac0cf86a8800f 0xcdc0588655091e 0xffa004c36d0a7a) (w 0x22400487ff0ed6 0x35bc00380f5006e 0x28a004ccbd0052 0x1c6438286b11742))) (q (q (w 0x13d2017c7af15aa 0xdb432b85771c92 0x1e943b887af0e0a 0x1c07a85470c26) (w 0x260048cbd00be 0x389c02e848901c1 0x275c52f874b01aa 0x1ddc3b787750d62)) (q (w 0x2c41b684e30a7a 0x15841cc81ba8063 0x366c2bb8149137a 0x14f427180311a5a) (w 0xc0148089116a 0x21ec08f8825116e 0x151c4e8403d800e 0x1ffc21e803d1176))))))) (q (q (q (q (q (q (w 0xdc412887b1166 0xbfc17582bf000e 0x192407a40098012 0x232004c009000e) (w 0x1a441b68a7d198a 0x1c1466087ad14be 0x275c12d84e30f5e 0x1145b0403d8f46)) (q (w 0x317c6b74045807e 0x402f84710052 0x1c2c09640518012 0x1c000854d1506) (w 0x21e01b800900a2 0x34b2046c3191271 0xfc3ae40a38a7a 0x1af43628ac71892))) (q (q (w 0x11fc478403f961a 0x22fa05ec029014f 0x1a4401f40cd806e 0x18443d787050d62) (w 0x1e943488102807f 0x38630880d98f5e 0x14201fc25b007d 0x142079c60b0ab6)) (q (w 0x1460c983b50c16 0x1abc2a881990fbd 0x32438389110dee 0x14400080090b02) (w 0x2600380f310f6 0x22c42ad87d7102d 0x18a2028c1930012 0x16c51f40c9853e)))) (q (q (q (w 0x1174064405b8166 0x1440c980090666 0x140c2f08abe8193 0x22c440b85810be6) (w 0x14602880c90012 0x3ce4ce827d12a1 0x22c4064881700a2 0x177c55f40518012)) (q (w 0x158400485f30caa 0x1c92028c0510002 0x192417f40c98012 0x14602880c90ffe) (w 0x21ec15080090529 0x117427f40c980a2 0x21ec04788bf024e 0x26064800900a2))) (q (q (w 0x22fc66d862d1301 0x27c430887a3127e 0x2445d800710f6 0x8a45bc40518922) (w 0x22ec003887b154e 0x27c445f85810012 0x106402884da8193 0x18ec0648c6500a3)) (q (w 0x5cc08c40c999b6 0x18f40288c65154e 0x21ec4128cdb0c76 0x1460648581000e) (w 0x14408682bf1125 0x27c445f800710f6 0x372a028c0091176 0x17142e085390b2e))))) (q (q (q (q (w 0x14602889948193 0x23c45f4087810e 0x40e0e180008203 0x1db4000864f0e75) (w 0x14e42a0854d0a8e 0xcdc2778282820b 0x46e12880008233 0xd4a090c1650001)) (q (w 0x11fc3c841278482 0x4e62b08000825b 0x209dc5850b81 0x339452e4157837e) (w 0x153c65385a1130e 0x153c5308dfa82b3 0x179c56e4161864e 0x37ec0b1c4bd1b06))) (q (q (w 0x2284185855707b6 0x1684365882919ca 0x1164716853682cb 0x2b7428583290bce) (w 0x168425e838f183e 0x2543f0416d8c0a 0x162c2e0841d02e7 0x43c1788800831f)) (q (w 0x40338bff021a 0x5844d880291192 0x59401488c919ca 0x66641485a10d96) (w 0x37ec0cc818f0a2d 0x1b2c0b089b102da 0xa446485a102ca 0xa4a0b0c82919ca)))) (q (q (q (w 0x1c141bd8add08a6 0x27cc3d78e450922 0x18142d085470c26 0x22c418280291192) (w 0x16bc17b416582c2 0x20a419481651182 0x5620b2c0291192 0x37ea0b6c1611052)) (q (w 0x33945308c051aca 0x594337863f1052 0x184a0c7c5a10c0a 0xff45a781751baa) (w 0x16840b28c1f0922 0x5b44d881611162 0x307c25f80291192 0x18140b2866f0c7e))) (q (q (w 0x63c2ab81610b42 0xdec0ba8ac882cb 0x17b20b6c52d0a5e 0xc14722829306f6) (w 0x18142d0816d027e 0x1e8c48a87af0e0a 0x19bc31b8a60827f 0x63e125820082db)) (q (w 0x202a0ccc0291169 0x1624020419d823e 0x6ce2ae8976833f 0x6fe25884b50799) (w 0xd7c0e1c52706ed 0x64582874083a3 0x2e3c16d80e1057e 0x1e9401a80b7018a)))))) (q (q (q (q (q (w 0xd9c0e886110722 0x26d43a18415114e 0xee2062c3651852 0x38623b84451afa) (w 0x30ec21c84250c2d 0x386070883f0fa6 0x1d0c22282170eb5 0xe1c0708741000e)) (q (w 0x297c23383ab07d2 0x1e943d686b112e6 0xddc30983cf0f5e 0x153c000876d00ce) (w 0x229c06285390aba 0xd9c1aa8737082a 0x3161bc84c306be 0x3862ad85f50385))) (q (q (w 0x3143b484a31076 0x3722062c37906be 0x31409641c3853a 0xde429c89b50e86) (w 0xd7a0e8c3651852 0x1d02070c37901c2 0x8fc00c81291ab6 0x160400087d30902)) (q (w 0x30a41b2883f0b1e 0xde40e880c50f22 0x11fc07088a706be 0x1bca062c0c50f22) (w 0x392070c81b022a 0x641ff844b037e 0x180c22d87a1009e 0x1e44070883b0052)))) (q (q (q (w 0x1cec39b86f9102e 0x1f4c40d80c516ca 0x1d0c00080ad0ed2 0x94c2bb80c8809f) (w 0x17343cd84f5083e 0xdb47138c3b0b92 0x1ac42b783170fa6 0x1e943b889730f5e)) (q (w 0x1cec0a3875f0c22 0x1e42064c0c516ca 0x1d7c39b80c901ce 0xd5440d804f028e) (w 0xc5c49140c98e86 0x20d2070c81b0252 0x384421863913d2 0xbf4518869b0f22))) (q (q (w 0x20ec2f986030ac2 0x1d0c0a283650192 0x13e3a18431009e 0x205a064c5610385) (w 0x267a070c7d31a66 0x38441d86f9044e 0xdb40fb848481c3 0x1e8c3d6893f14be)) (q (w 0x229c2b786110f4a 0x38400085fb0192 0x1cec1aa8737015a 0x1e4419980c516ca) (w 0x3863a1804f000e 0x3145b2856f187d 0x1c3c881170fa6 0x437c844c81cb))))) (q (q (q (q (w 0x1cec072883b0192 0x38442180c516ca 0x30fa027c743009e 0x6cc39d40c9822e) (w 0xd942a685470002 0xdb466440e1818a 0x31405b82570e76 0x184c3d786910f4a)) (q (w 0x1802070c74301c2 0x3a4400040e58366 0x19243a086f9028b 0x1eec30180e50e76) (w 0x3584062836501c2 0xf0c1de87430792 0x2246de40e1809e 0x1e4422d8c9a81cb))) (q (q (w 0x180c0728001102e 0xf246b0836306c2 0x13c1e183bd0e86 0x13a072c0e1015a) (w 0x12dc25c404f802a 0x6ce0988652828f 0x32a0e1c41f0e65 0x181c15640cb8c0a)) (q (w 0x7562f9894283a3 0x16d20ebc99f08d5 0x159c2b941eb8bfe 0x7de08a8c3c83eb) (w 0xaea106c59b0ea5 0x15a44fa421786b2 0x7be10581ee8433 0x242105c47f0889)))) (q (q (q (w 0xc11c40918a8e 0x28c3238a34843b 0x27e400080bf09c6 0x1dc3aa877f0e56) (w 0x1dc473481d909d6 0x14f42118dcf0ea2 0x205fc36d015a 0x91c0004221848a)) (q (w 0x57e0af80008447 0x211cc23b0001 0x1574000423b8abe 0x9162ab8000847f) (w 0x2123c29d0001 0x94c0004251852e 0x8f611e800084a7 0x20d8c1b10001))) (q (q (w 0x6240004187830e 0x22604480008313 0x20ddc1bb0001 0x70400041b98372) (w 0x60de80008383 0x5c20dec1931445 0x64c0b741718326 0x95e0c982a482df)) (q (w 0x229a036c19300d9 0x1d020c9c0e51396 0x1cd412c83d30412 0x181c31c86850be2) (w 0xcdc1b281930ebe 0xf246b0836301c2 0x1d0c02783bd0786 0x26e20c9c0e5114e)))))))) (q (q (q (q (q (q (w 0xc4408a861b169a 0x2ddc5a6833a8413 0x1ebc38c820884d7 0x1f43a0875f0c22) (w 0x1cdc0c98791000e 0xf246b080e106aa 0x1d0c02783bd0786 0x326a072c0e5114e)) (q (w 0x1c5a084610bbe 0x35841b1836109de 0x13c1de83c30792 0x3142c085010ab6) (w 0x3843a1833706ca 0x64c0d587408327 0x229c05c876d047e 0x160428085390ab6))) (q (q (w 0x1d0c19b8365018a 0x11fc070c0e501c2 0x51c715875e81cb 0x64e21d83bd176a) (w 0x64c0d5c0e51bf5 0xef4715875f0c0e 0x1db40be83c30792 0x19ec6f2875e8327)) (q (w 0xd8c1b08461018e 0x5f430987af0e0a 0x156c45381930eda 0x64e29c823f0a9e) (w 0x2aec148826117a5 0x184c3d78705012a 0xe44090850684df 0x31e0638de484ef)))) (q (q (q (w 0x229c06381ff0ebd 0x1cdc07287910c4e 0xd8c1b080e106aa 0x1db20ffc1930722) (w 0x69c0ba8b5b184a 0xe44283814906c2 0x19c0c980c506ca 0x5d45ad876c84fb)) (q (w 0xa0e191867b19fa 0x14843b68137114d 0x1eac141875f194e 0x9f436686d3123a) (w 0x64c1b081ff0e82 0x141c0fd816e826f 0x229a0fdc5f50d02 0x1ac470741ff92f6))) (q (q (w 0x7ec45386110f5e 0x64c0628365026e 0x64c2328276826f 0x4de09b8365018a) (w 0x182429685cb0ebd 0x9f60708365194e 0x150409b80c70ebd 0xd8c1b0827d0eda)) (q (w 0x31e07287910326 0xf0c1e484150355 0x31e06388a7077a 0x6f209bc9690f5d) (w 0x8fc13b41938436 0x9de09c86288357 0x7fc0fdc55b03f5 0xd9406284e50e76))))) (q (q (q (q (w 0x15dc2a6861c83ff 0x153c0a088330a0a 0x31407084eb018e 0x9f63b68029114e) (w 0x15243cf84370c29 0x229c05b80e102a2 0xa0e0ff876d0052 0x297c70683eb03c9)) (q (w 0x1eb42a68b390e0a 0x18441bd85970f5e 0x50c4198dc11a4a 0x31c2a7832704fa) (w 0x182445382830e76 0xd540ff876d0052 0x79607083650e6e 0x40df8b1b00d5))) (q (q (w 0x1d0423f811b0f22 0x160c0a180b71cee 0x504282848b0032 0x79411f80c5018e) (w 0x17d4453861101c2 0x8fc06381410a0e 0x50e0f28365018a 0x184c0dfc5470e75)) (q (w 0x192c24241ff8286 0x25a13ec7710146 0x25e21b84f30c96 0x1dc404b836d09e9) (w 0x6fc0ff87a5070a 0x25e0a1873b01c2 0x91c0a1c6490e81 0x3943c8845b0c52)))) (q (q (q (w 0x25c45381e50272 0x2abc1ca86f4812f 0x1da408d82470706 0xa43b680b7012e) (w 0x5fc3c840e58286 0x25e04b87690946 0x3940fd82830e75 0xd940628097114e)) (q (w 0xa462f876c812f 0x6ac05f873a81cb 0x25c1b280c501ca 0x39645380290eda) (w 0x38409c86270259 0x3943b4809705f6 0x5042834143914e 0xd9406280c70ab6))) (q (q (w 0x1da404b88a705f6 0x4543a041e581ca 0x205c3c8862503f7 0x3943b481e50286) (w 0x82a0ffc097114e 0x7fc4f38721046a 0x19c1b6840b06fe 0x5f43c886250e82)) (q (w 0x79439d853f102e 0x1db407287690286 0x1cdc1aa88a70052 0x25bc072c09701c2) (w 0x7965e382368287 0xc343a041ff926e 0x394070873706aa 0xa0c09984da8507)))))) (q (q (w 0x50c031879b083e 0x12dc6ed875e8507 0x6fc14182878922 0x31407080670356) (w 0x50c072809706ca 0x1e6c034861e8287 0x25c08781130032 0x43c00c41ab8286)) (w 0x16e468f40198286 0x5041c885070a12 0x2eec2028d1e8283 0x6fe30987ad14be)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8560081975006121230376),(1,67),(2,1769950938648330244),(3,16980385985),(4,139104932773974),(6,119860593524869),(7,139103321989173),(9,119860593524871),(11,119860593524883),(12,8302003192860888842372),(15,9408960980012831604788),(17,170161290184098418930663960220908160303169),(19,32040334546336321494114325),(20,2040039),(21,7674638256168252850309),(23,62642445466997354151237603860624441373),(24,107900540574275571653279773),(25,1139537164662710374),(26,1613965),(27,2072663),(28,9003056068993060470933),(30,1697914241036361781),(31,4464571487978841767940),(32,139104059891764),(33,169333179719709),(34,1477247205009317895),(37,13825794191),(39,89619191332988),(40,1139536614907363414),(42,138554371768461),(45,2213848002167801380869),(47,139104865665144),(48,35738288988177),(50,9408979023550479835298),(52,106115556941876),(54,75325540171817),(55,126035202730826948493983789),(59,195728371441768),(60,10035384578061885341704),(61,136904298946775),(62,9408979012007083917364),(63,16040190086),(65,991261),(67,139103322161238),(68,136901613223976),(69,72240992360238508785410188),(70,20804231221),(71,140202094542912),(72,12101609103439017050120),(73,15975249690491451768851),(74,8121024529),(75,80273342496821),(76,138555177050236),(77,981897982155620454),(78,69823350833160),(79,224868918698016),(81,195720318345317),(83,138555109081185),(84,176477925204030),(86,1015895),(90,74961702855361106359713912),(92,1099008066954502340),(93,102770059001129489102446621),(94,138553968230497),(95,6913040471),(96,86321663090740),(97,1720444884026376243),(98,108311694327940),(99,8449577148749100138628),(100,66527433596948),(101,1148557008704299215),(102,139654957023358),(107,1022631564349997881333666717737),(108,13909889992593022394421),(109,32988905840660),(110,1176501089039917271056484411686916),(112,80273342496892),(113,38387453493361538668937248),(114,80273342496888),(115,4686017988557764313153),(117,96716463925149484414402589),(118,8121024599),(119,3837215523849770270737),(120,4464580456143218941960),(121,1139547610291675188),(122,139102583783488),(125,1139547610023649464),(127,170427658018843),(128,117656200593472),(129,8560118009300698333224),(130,58336057849230306824757300),(131,454892702778261509),(132,712733),(133,5801467373239612149856074912120846),(136,126454307012629),(140,9334921797192131969076),(141,12953460776),(142,12886081569),(144,125905154768936),(145,9334921797191058325556),(147,869298094524981408),(149,1585320401457127441),(150,1008886589873487997),(154,16980123821),(155,207261968801828),(156,16712015912),(157,1071982619355644077),(158,71939646596776409890603142),(159,13909993577040834183255),(160,4645231416144258109471433843515444),(161,8302003187362525380640),(162,1139547611432755240),(163,1148541615004549206),(171,8560118003803140194344),(172,9408879935014238167202),(173,423386196279033876),(174,10773348927599706152964),(175,95118829191208),(176,9408879932265526206560),(177,1148545463832207567),(178,1148544913606451296),(179,1044949475578585250),(180,73751042816591677388529716),(181,125905692565556),(182,6491002498155510675586175904260128),(183,774709854475821097),(184,1026915284114505769),(185,1008885489489215584),(191,794711),(194,170432825974825),(195,96218475716648),(196,127005338427432),(197,16912711777),(198,1013427576855535702),(199,8707732500884695056524),(200,126455515504777),(201,105014568730665),(203,9408979015856448610466),(204,136903559790678),(206,1116978477548445729),(207,139099832033332),(213,68010010322570479135670404),(214,169337474687012),(215,139105000005837),(216,101716705206312),(217,9187491964739139117108),(218,20771337627079354349594091673927098376),(219,1878058225996431380),(220,6789194543930004275240),(221,8560118009300832780328),(222,95668719894569),(223,557140120182560079744619814953),(224,8560118009300832550952),(225,1013416028762390664),(226,1013427574372540537),(229,307041168638452088749129302044),(231,8523317301),(232,1148544363515281623),(233,1711437685778645052),(234,1148557009912316066),(235,9408979023550479794228),(236,56630687858708),(237,9408956494009484279928),(238,102266259734690),(242,7748194942241065057763209997778960),(245,9408979025199747236002),(246,13134550210372348387373),(247,115465624213968196416708655),(248,631425893670504636228209975458),(250,4021840609816753848364),(251,21475369008),(252,140204712960188),(253,864771401797632033),(254,309517050082199017539362111529),(255,4259959583221098882873192307017707326435295248),(259,13209264929842041069615),(260,11806488230854356648001),(261,4612163444523345133584),(262,4686022491058282995759),(266,631425288912419899384035377314),(267,3763523143490420776966),(268,33551455035463848864268334),(270,3910993494593413103620),(272,106114751766568),(273,11879686184),(274,9408956496201593987111),(275,136902151184436),(283,32038674262801896899411984),(284,106114751782952),(285,136904835899432),(286,11879702568),(287,15638241320),(289,1585421007576637506),(290,15638257704),(291,136902151184424),(292,572013783364026409),(295,846777896021688341),(296,106115287646248),(297,11879456808),(299,136352328261673),(302,1387141674538803220),(303,762601289780493545568580190212),(306,12550823988),(307,169329153187869),(308,140202632265903),(309,96718530158654020435558432),(310,1035933475532513344),(311,36573917221487461328584742),(312,307042075775561172739262947334),(313,11363757328498919055401),(315,136903694680104),(316,11363464594522804396052),(317,8523259945),(318,1878069771003273269),(319,846777896022474804),(320,9002857885867223318580),(322,9002839868169239298100),(323,4564094347064296982101504102965352),(325,140202833731744),(333,37782842924017846376054828),(336,1121513967912951894),(340,66524010586117),(341,31435797858557162946723845),(343,130868618329269356206563365),(346,55528894308372),(350,1117020816129425449),(357,11363649248705133297709),(358,27490340995080),(360,1071984268623224977),(363,1103503969194827933),(366,262462633392378466706752110620),(367,16980402364),(369,106115557187636),(370,869298643609600157),(371,1130533264211607716),(372,103916399468596),(373,139100906020916),(375,106115557072948),(381,16712114228),(383,139100905775156),(385,8227819849765290942484),(387,68723839295520),(388,66527567814722),(390,563016480988872769),(393,175926222905361),(394,106115556941945),(400,38387305766268417840873500),(403,127008962699471),(406,9002857885867223064628),(407,25233924199),(411,16980549684),(412,114859759342613973703311405),(416,4095636594410358423596),(418,18790916101),(419,170428463538214),(427,3911115110478472429574),(429,3911083585281550499844),(434,124804368744580),(436,631424381738367772259096199288),(437,1603338648727339085),(444,15302434948),(453,463918595878305799),(456,16443547700),(461,126459139006569),(463,18791800852),(465,51682885509161),(468,19932373030),(473,7563957791726800871560),(476,15053020595190753755202),(477,869298643609600052),(480,6287861445940891941744253690232848),(483,66527366201385),(485,13909299928128272351273),(489,1148555360443310255),(492,1044961021390094500),(494,1697914241036107814),(495,122604070346805),(496,1769950940997263366),(502,66527366266921),(507,1148536666665394383),(508,134698496884788),(511,139104999415860),(512,38387896273771601955659817),(517,3800484181234002763814),(522,136904567431383),(525,1013428677172764817),(528,851275997957562420),(532,22951977047),(533,869295894763405364),(535,123709555400911),(538,20805312565),(542,1139514621251829812),(543,58279955177513),(545,8449437545956878884916),(548,1022420481855488052),(549,139101979516980),(554,869298640253255708),(555,1387177408264028189),(562,69827109388341),(563,1477237857751433257),(566,18858123317),(567,227054990180414),(568,125358687567913),(583,153935990202388),(588,9408708773485896532020),(593,15100485719),(596,9187442425136257867817),(601,1148541614735728785),(608,1148545462288638128),(610,9408978994413287260212),(611,115464517409335318783057928),(612,9187347846801478811700),(616,1477290086164365320),(619,9408979022453115904162),(620,1121531562716307508),(628,15436906723),(631,139101174472756),(637,139103590129716),(642,1062977070777794724),(645,140203706269907),(648,127008962355252),(650,8120664117),(651,1148524020670759033),(653,139102919041076),(655,1130504672546816052),(656,1148554809747972148),(658,9408979010356273111092),(660,18790719496),(661,262463237744544753136515039236),(664,1071984270166769830),(666,9408956492909435781240),(680,153935990398993),(693,9113736533432499208244),(696,252559717614711136174987091972),(702,1639370194458083372),(703,1639378441399271468),(712,8449626711987856973876),(713,34087410860040),(714,11437458741348236861444),(718,1648378493358686254),(719,1648386740299874350),(729,1144045712428351662),(731,51682885410848),(750,544992183921844265),(759,999917878962077875),(779,262472305868950137102397882384),(780,423386195876282387),(782,4686036011203349512252),(783,869298094524833937),(786,1121520016703365172),(787,1121530463204942039),(788,136904768684216),(789,138553498763388),(793,16913186940),(794,20804788274),(801,74357940935341591244529842),(804,532533),(811,16980476092),(813,188022998622278),(815,136354475212829),(825,140203706269886),(826,138553766936645),(829,20804788262),(830,8781713155606768705588),(831,1787965337157812228),(833,1823994134176776196),(836,16980271292),(837,32644834507279763107266628),(838,77076142272396464391069748),(839,15384953880132746117139),(840,3547445),(841,23019135029),(842,69827377766453),(843,1148553161353314526),(846,3481873),(849,1071986468787331217),(853,3449113),(855,3514649),(856,3547417),(858,9002853371271070253108),(860,3514655),(861,15089999660526313381934),(863,3252517),(864,13909313462567795408937),(868,1697912588882845737),(869,140203706245335),(871,139103590424628),(873,3481897),(874,140204712976574),(875,3547433),(877,307041169819174324852864073756),(878,1783483730447679532),(879,14942340130748496445506),(880,1819512527466643500),(883,18790637576),(885,9408979023553902657698),(886,1144038014772559993),(887,8523817013),(888,1117016417008582684),(889,66523205206036),(892,6778429481),(893,58337681351883070110957725),(895,127243353521455010417049632),(898,3547447),(900,8120705077),(903,188023401332823),(908,3547457),(911,123159664631894),(912,3837138962656239288328),(916,3449161),(917,3481929),(918,841831266974872000049797185540),(925,1026900988382969956),(926,13134550210374361489413),(927,139103255052384),(939,57181517570089),(941,1783494179029631042),(942,11438305440068817715206),(944,138551350796352),(947,3514721),(948,963850593599782998),(952,3416421),(956,25233924137),(958,1099005318041018564),(979,138555176222816),(984,126034354072493372836585513),(985,51177427936563469212387987540404125700),(986,1099008066954502308),(994,20804280370),(997,16980222013),(1005,1026926272452141097),(1019,1026906480504545308),(1034,563016478237302820),(1035,1026874047126208553),(1036,238051180060713),(1038,25233924197),(1040,1071984270032773325),(1043,1144039658133823529),(1047,10805567541),(1056,13691822245),(1061,20804788277),(1067,84628718488134521172017184),(1078,16913186913),(1080,1148544913673674942),(1084,125358687879268),(1090,139103456190638),(1105,9408979023552426016954),(1109,1788117074863382532),(1111,10921017483819036778504),(1116,51682885238791),(1134,1787965339506745350),(1139,32039854985043497655115782),(1141,66527433334804),(1147,1148555359436914878),(1148,170978420686877),(1156,1148524020670759074),(1157,18791014417),(1158,252559717614711136174987067396),(1159,53332152991752),(1166,3383607),(1167,2547993),(1168,34088417493012),(1169,4161183776),(1171,3416445),(1172,229252738285621),(1175,188022797295635),(1176,139103724937380),(1177,194072325898302),(1179,14020088513049668362285),(1180,20804255797),(1181,140204713124076),(1182,18791014408),(1183,3383679),(1188,126456656355462),(1190,1387164214594281513),(1194,3137913),(1200,9408974512256620175567),(1201,631419546145666184945985667229),(1205,136349911810069),(1207,8120434696),(1209,3416405),(1210,32988905865236),(1213,66527366127657),(1215,2150190453584401461496005454520324),(1218,2629943),(1219,1148544913942167758),(1221,71636566447463096424087620),(1222,70126220951342823417462991),(1226,16980418748),(1227,262470492037476332793191841836),(1228,1121530462735098040),(1236,66524010545172),(1237,66524816064560),(1238,139653278580805),(1242,1139538264443338916),(1243,3416373),(1244,175930383802428),(1245,16980222140),(1250,69824827408437),(1251,1148554810553598136),(1253,8523817057),(1259,3383655),(1264,1148554810553467064),(1265,869299194304897169),(1267,468418346275307528),(1268,140204712845519),(1269,8120942679),(1270,1396185707835703334),(1272,17114833125),(1278,31435650401713008196976648),(1281,544996035031523369),(1282,1148557009711120606),(1284,51682885140488),(1288,1720444885033271361),(1289,169328817643556),(1294,1139514621251829917),(1299,3514711),(1302,89464348029142593159110694),(1303,186923621056532),(1304,76473634987712128990503090),(1307,125357211033664),(1309,4686022494354267406365),(1311,2213847999418753777672),(1312,130857454665901),(1314,140203236565127),(1315,572025877991792700),(1318,9298230997419579539660),(1319,1144039658134380649),(1323,1148555905367113890),(1324,37783433354935644885319712),(1327,3514697),(1328,130857454641328),(1333,869298093920936096),(1335,9298230997419579277484),(1336,1477236207812902953),(1337,153938137784337),(1344,108210298332288151586324518),(1346,169333179818037),(1352,21475369020),(1354,8523259936),(1357,227057674731585),(1358,8523620405),(1365,106115355779234),(1367,47833453690900),(1369,69823350751240),(1370,2629913),(1372,292768063861030932),(1373,20804280358),(1376,126454307012705),(1378,9408839394919600980130),(1382,292766964349403144),(1383,18790817824),(1387,10470203527),(1389,1040471),(1390,140204511650014),(1391,9076897086833086128283),(1392,1441187618913329169),(1393,47833453936678),(1395,1333122667527872550),(1402,1139538264174731440),(1404,136351857418281),(1413,1139547611433074872),(1415,140203236532443),(1416,68009198625294443101831325),(1418,314470321470415540720478142508),(1419,1711436585125814331),(1421,123709957578897),(1427,1013428677844263072),(1430,9076870067985173766183),(1433,869295894897680544),(1434,224854557237254),(1438,136349911851128),(1442,126458199326803),(1443,123709958062287),(1445,9076843046387410083975),(1447,9408911461310067622054),(1451,1026943868463816800),(1452,32988905865245),(1453,1040457422433992870),(1459,8301827554674377588872),(1464,9408947493955041632418),(1465,2924825),(1466,1720444885033402430),(1469,9408947485158747242658),(1470,1396256088727994491),(1482,210027525693534),(1483,35736678301704),(1488,20804255763),(1490,1148557008100319422),(1493,222655533981702),(1496,2398355985746635161608),(1497,981897982156210240),(1499,14462706768234515324934),(1500,1720444884832075841),(1502,170427658084359),(1503,138553900974177),(1504,153934379614215),(1505,69821538762760),(1509,38387896201692564689485856),(1510,37480722203628425615786028),(1515,1639378441399271473),(1517,66525151658025),(1518,11216408561937858002960),(1519,1603340298196131876),(1520,1139544857821593757),(1521,8120967209),(1522,18791276585),(1523,20804149295),(1525,13208337187768912715823),(1526,9408974506756511072358),(1529,1067419639053328420),(1531,153934379614228),(1533,66522601127944),(1535,66527433064456),(1536,170428396429350),(1538,1148545463832150192),(1539,13134568226422474448964),(1546,18791702536),(1551,140203236507838),(1552,1148557009711014095),(1554,162734633459748),(1561,10920940888539839766533),(1564,10920940921525859852293),(1567,66527433064468),(1568,4464580466589988864008),(1571,1612355194233610310),(1574,1144020420103487504),(1576,210015244632123),(1577,25300574268),(1578,544994385696464934),(1583,6912925737),(1585,14905446628855839596585),(1588,139105000128717),(1591,1396172513494868009),(1592,139648446742549),(1594,292768064666337300),(1596,1139544861982556347),(1601,3800484180132679155720),(1602,572013780276609032),(1603,869295894964133941),(1606,1148553159809392795),(1607,1144052852139499615),(1608,139101979811997),(1615,2941239),(1616,122408425186410819356295234),(1621,1720444885033402462),(1624,74357719601440902302318798),(1627,20804427841),(1628,193520556695584),(1630,139103523487844),(1632,170431214927879),(1633,51509735027119074660946957828498800644),(1634,108210962388052657274740804),(1635,1441220604597739537),(1637,544971291791433748),(1639,1135033558257049705),(1640,14020088513050138124341),(1643,18791276597),(1644,227055460081702),(1645,16980590821),(1647,28790415380),(1649,18790817797),(1650,1148544911525945506),(1653,16980082861),(1655,139103590383803),(1662,170431215026217),(1664,136905708314808),(1667,1711498163213295741),(1668,37480722203628425615786021),(1669,1121523865598214328),(1671,572025880273862718),(1673,767554863326387013758646296597),(1676,68009198652320438912565405),(1679,1013431975909269661),(1680,18790621192),(1681,18790817809),(1684,169328817643540),(1688,123709957603409),(1689,544991083806138388),(1693,224868918902816),(1698,140202833731774),(1699,1139534415481462938),(1700,1117016417008877632),(1701,206716307021865),(1706,136349106503713),(1707,47833453862944),(1710,1148541614736162970),(1715,7564052382712339865754),(1723,1842008535035191302),(1725,227055460081726),(1727,136349911810145),(1729,9408884439714182652111),(1730,18790744069),(1733,1837526928593633346),(1740,140204511649982),(1748,1148557008301646014),(1749,11474370266987869519910),(1751,140203236565158),(1767,188023401275474),(1769,20804059155),(1773,572025880273813598),(1778,9408852905719624155286),(1779,123709957972128),(1781,1720444884764966974),(1785,274853519207743932435632537604),(1787,136905774579814),(1788,1148557009174143191),(1789,1008926177124515936),(1790,262470492037476332790507159556),(1794,126457864577158),(1799,18790916137),(1803,188025011888210),(1808,9408974510600371904551),(1809,9076870068535266394247),(1811,186923755388948),(1816,31435650271098722056478758),(1818,18791014441),(1819,3911115115426409390098),(1820,1819512527936544812),(1821,1697910390195208240),(1822,9408974452874400833575),(1824,139654889193569),(1830,1135026966690889852),(1835,56494705102122083274499010222427963412),(1841,126455716831366),(1842,1144040757645729833),(1843,18790744071),(1844,13134550211474074664996),(1857,9076843046387410395302),(1863,136354475253880),(1868,37782842924017846845816876),(1869,136349106503689),(1874,123155772317792),(1889,1139547607807819828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755183 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fc39d8141018d 0x4141288365018a 0x640d580e5012e 0x25c0708105050e) (w 0x660a181fb01ca 0x4b204bc0e1025a 0x25c3b480e50946 0x4bc5b3409781c2)) (q (w 0x2c407840c584a6 0x14dc0de8244818f 0x2b742d085e70a5a 0x175c060816881c3) (w 0xa446d40c18bd6 0x9441a540e591ca 0x88c11e81dc81e3 0x4b638788ba820b))) (q (q (w 0x10ba05ac4b50169 0x8fc2e2414188b6 0x50e20c85830236 0xa3a0b4c22713c1) (w 0x1e8c382893f0186 0x30e30783230f5e 0x55e0818e6302ad 0x9720d5c23903b9)) (q (w 0x134429b41bf8592 0x6c0ba84f909c2 0x6e0a98c33004a 0x8c46318e39068d) (w 0x54e1eb81f4804b 0x271a0fac1391615 0x58446141fb8272 0x230a0b0c8cd10fa)))) (q (q (q (w 0x7c432b425d8a82 0x12ec6fd82838b0e 0x18144148add0b42 0x192065c0cb0c72) (w 0x5245f940658c0e 0x107428f88c10b82 0x19c3f08251047e 0x2ffc53080a1012a)) (q (w 0x12f40878dfb187e 0x20041e985a90976 0x1a41dd8ac51556 0x230c41482ef05c6) (w 0x2302143c60702ca 0xc6411f8cc302aa 0x37ec49c8a6112f6 0x16a4134863f097a))) (q (q (w 0x80c120832907a6 0x294059880105ca 0x34a412d80431426 0x1ebc3828691050e) (w 0x231444882bf0c26 0x59446188cb1052 0x278c0b940b38c0e 0x20043828939060a)) (q (w 0x18343d7869108ae 0x93c61f415584b6 0x126428b810d02be 0x20a408d825101e2) (w 0x36145e0800482e7 0x167c1a7878d021a 0x844131830516e2 0xa44149859707e6))))) (q (q (q (q (w 0x1ac438283ed1406 0x8460be86130f5e 0x20a4448815502e6 0x2cc30381651186) (w 0x18e463440b39196 0x33bc2744155866e 0x228c5188ba50566 0x37ec25d8add0a4a)) (q (w 0x27a431c833702aa 0x5ce465873f0c0e 0x2b7418285dd1185 0x18e439f84bb174a) (w 0x2304364860c8483 0x37ec4dd81af057e 0x27a431c81730482 0x32a0b9c8cb0e7e))) (q (q (w 0xb5c37540cb848a 0x6be30384bb1146 0x23743c3857f0145 0xf3c4dd82bf1a52) (w 0x330416581af1bf6 0x20a4448880104b6 0x1ebc348870513d2 0x21f430987a50ee2)) (q (w 0x1cfc0b980cb1186 0x1a4446082671196 0x32e43e86130f5e 0x7c440085a91439) (w 0x16040fc80bb047e 0x1e9434889730196 0x21f441486130f5e 0x232c39f81730c0e)))) (q (q (q (w 0x2ecc2d486ca8177 0x1944f48155087a 0x2c008804e8197 0x1b2c1418bb2809f) (w 0x27a430385a1048a 0x16a4646832a835f 0x45c05b8c3e83e3 0x39a46628d088483)) (q (w 0x352a127c4e30146 0x26ec0d782bf0796 0x6be0aa887f04b6 0x145a131c8190f5d) (w 0x57c081426782be 0x61e0c3804703ba 0x2f92134c49b19b1 0x9c2141c291123e))) (q (q (w 0x13f43d881ed177a 0x1c143b88151056a 0x1ebc3d288d70cea 0x29842a687790a9e) (w 0x307c25e8e4d079e 0x13c672825b1152 0x9c631985a10d96 0x2984726846107ed)) (q (w 0x16841228c050d96 0x9fa143c6330236 0x99e12880f104ce 0x3a0a09bc1370c19) (w 0x2a02144c2450312 0x275c3d7870502fa 0x2bd442042958f46 0x179c0828501136a)))))) (q (q (q (q (q (w 0x13c4ca8cdb056e 0x8fc2fc85810c8a 0x16f44c585c2852f 0xa2411e853109c2) (w 0xa6612281890b4a 0x5ba14ec7710145 0x175434b403b8076 0xa7e2a7882082df)) (q (w 0x16846028a410429 0xa8e016806a842b 0x379a099c1330d19 0x4ec15e42a58262) (w 0x4ee20985a70b86 0xab63d7870519f9 0x3482158c1310df5 0x6ea15ac7e500c6))) (q (q (w 0x23406b4187830e 0x4c0068096811b 0x4e209800d802e 0x91408d8c0514c2) (w 0x379200bc5a1161e 0x18140708537009a 0x2b742f385a10a16 0x162c2e0404d896e)) (q (w 0x1341c7800d0832 0xa242738a6e809b 0x10ac1a983bb0b4a 0x35e128811b048a) (w 0x4f429880490381 0x59c2f085a50312 0xd441a980d70776 0x126128811b048a)))) (q (q (q (w 0x90a06bca9511e9 0xc7c0e540e19152 0xc3c135413d8632 0x11cc12741678006) (w 0x27c41cd418986da 0x70423f8cce8383 0x343e585148383 0x22ca0e5c9e903a2)) (q (w 0x72c45a803d13e2 0x1854076860b08c2 0x93e0aa800c8397 0x32f20e8c9e903a2) (w 0x22344f8847d0312 0x19140e581d1116a 0x1dc4076860b08c2 0x297c3d189d70f4a))) (q (q (w 0x3820c4c6150f5a 0x1eb43b387af0d62 0x62423f88e90c2a 0x8fc06c41898382) (w 0x21f405d827d1182 0x2ee19787a50a82 0x232c44888c50619 0x118405d81d101b3)) (q (w 0x21f42a080ed1162 0x2ee30581891186 0x320b3c11502cd 0xa5c66741898b0e) (w 0x18ca0e0c0bb0736 0xae46a341cb810e 0x33ac2d4800d03ba 0x36a46fc89e91376))))) (q (q (q (q (w 0xade3488a8484d7 0x1c6403e88e902cd 0x13c0e086150f5e 0x802027c6490176) (w 0x18fc006858b00ea 0x35145bd867102be 0x357203ac607096e 0x12dc21686cb03e2)) (q (w 0x104c260407d8c0e 0x8fc09083d9001a 0x7c662986108383 0x72402e805701b9) (w 0xc3449e809503ee 0x1c641828ba10006 0x18443d786b10e0a 0x2dec111807480af))) (q (q (w 0x15e30384b700ae 0xc02b88070619 0x176145800c80af 0xb4c16a82c500ad) (w 0x192405d81f1057e 0x4400c404f809e 0x59a00cc0150016 0x13c2a0805791b6)) (q (w 0x18443d787190032 0x1c640b3404f8176 0x37630880758f5e 0x2ec251804f116e) (w 0x20c58d87f8809f 0x12dc2a080950fb2 0x2ec0278d491102 0x145c1a6404f8c16)))) (q (q (q (w 0x60c1ee40bb8442 0x150412041c9870e 0x38647480e083e3 0x1ac43b381f103a2) (w 0x7c619787af0f5a 0xc0f888db0611 0x7c6305846108fe 0x7440fc803d1181)) (q (w 0xcbc2a080b300ca 0x11840f888291186 0xf6027865d0c16 0x4c403480bb06a5) (w 0x8840d540bb84a2 0x6ae338834f0c82 0x19600c806504d5 0xafc1cf84350355))) (q (q (w 0x1c1435880b70a2a 0x12dc30386110f5e 0x6ae027803d0032 0x2b5c4a482a30371) (w 0x57c099834b04ce 0x46c12880bb05de 0x6456281ab009e 0x66027803d096e)) (q (w 0x23c076817f04b9 0xf600c804f0666 0x13c01e84a30319 0x122c37840198032) (w 0x2c0088096807b 0x23140b3400b802a 0x5625d800c8023 0x4c41a882391a31))))))) (q (q (q (q (q (q (w 0x14cc1c9807e809f 0x2fea025c04b0a5e 0x26a401f8129003a 0x145200ec0b71196) (w 0x13ac4f8801d059e 0x1d8200ec0190a1a 0x1b2c5d9403f93e2 0x168444489e9035e)) (q (w 0x1c2443e803f08fe 0x32c201fc0190016 0x94c2e18417110a 0x1eb43b3812b0fbe) (w 0x20741b685470532 0x28144f884911166 0x2b431988b10daa 0x6412285a10c0a))) (q (q (w 0x3b400e8b5680ff 0xfc03f847f1162 0x21f407a8760803b 0x3200ec03f003a) (w 0x8546c1803f8832 0x2c3c25b8add0bce 0x1ebc15b8632812f 0x25c2518611010e)) (q (w 0x64122801d0016 0x91400e80971a92 0x7600c800b0c16 0x168436581630019) (w 0x594530819710da 0x2c08d85a1048a 0x7400b801d0032 0x1b2c006401d8032)))) (q (q (q (w 0xa1205dc9e902aa 0xa2401c81dd04ca 0x139c28881210722 0xa0207ac2450016) (w 0x23a406e412b84ca 0x11fc2d080bb1112 0x362099c019003a 0x6400e85a10176)) (q (w 0x21ea06cc13310fa 0x11fc06c80ad00fe 0x27ac248813e80ff 0x91403f88b10c22) (w 0xa1a03fc01901b2 0x9440b281d708fe 0x64302860b00fe 0x3084127407f803a))) (q (q (w 0x7040d880f481b3 0x3d658786051b5e 0x5b408680f90389 0x182c6a487af0e32) (w 0x15415c82b30c22 0x8542dd81051b32 0x2584006841914c2 0x25c06c863301ea)) (q (w 0x2c2d08245161e 0x1fc00e80190c0a 0x6600c807f002e 0x36144b780a50ae1) (w 0x45c06489390522 0x1ebc358870504b6 0x59c444401d8c22 0x36646e87b280ff))))) (q (q (q (q (w 0xe2015c02b00d9 0x19c457406d8892 0x99432140f991c2 0x2f045d586f28267) (w 0xa341f9829a827f 0xcd40afc2950d82 0x8ac1188025027e 0x1ac4382817d15ce)) (q (w 0x150c30787af0dae 0x34418c8d1282c7 0x1b5446141979272 0x153400c41ab9196) (w 0x2ae055852a835f 0x2e944f481550029 0x2ef406c86dc802b 0x96c001831f0632))) (q (q (w 0x23a44f888d081b3 0x1a4438280d88363 0x6415486110f5e 0x120409e40d98362) (w 0x2aa06cc1b101b2 0x34cc51682a717be 0xc06c894d02a2 0x1dc43d786910dae)) (q (w 0xc3c0d786110f4a 0x38f2055c0190552 0x7b206cc0191376 0xafc00680d906da) (w 0x4dc0d284bd0976 0x2ac0ef814b16f6 0x1dc43d786d70016 0x181c00c86110f4a)))) (q (q (q (w 0xc3c056808f035e 0x29cc3f640ab860a 0x1204315845513c6 0x23c05580151112) (w 0x1ebc3588305015a 0x11fc18780190c22 0x22c413180148157 0x184405688cb0356)) (q (w 0x197405940d98032 0x4f6187887c826f 0x6bc07688b1026e 0xc1405580d90c8a) (w 0x54601a818e8157 0x1fe41f280c106f1 0x171412581f30fb6 0x162c20c848b057a))) (q (q (w 0x1ebc36b80f88183 0x27a07cc0190c1e 0x15f426d878b021a 0x27e20c83cf0c9a) (w 0x95c131816b0501 0x5420d2c88110fe 0x162c15e859102d6 0x92c2e2834b15f2)) (q (w 0x182c04f82bf034a 0x1e9449387af0d62 0x179c2eb80190c1e 0x19cc2d0862d0bd6) (w 0x18fc006858b0832 0x181c5bd8d450ce2 0x128c04784b70016 0x182c27580c0813f)))))) (q (q (q (q (q (w 0x16840058b7b0032 0x19c431f800d0ce6 0x128c04784b70c0e 0x3e404fc09f1a8a) (w 0x36a425b86730b42 0x2ac251830f011e 0x12dc5bd40c1860a 0xc3c04740f98c0e)) (q (w 0x6bc06081df01f2 0x2c18280ab0946 0x2fb2060c9ab0157 0x2b020a8cba5055a) (w 0x69647088811922 0x69436a82711111 0x12f4006801918de 0x5407041a58976))) (q (q (w 0x6406c8151034a 0x1d9c3d786b10e0a 0x21f2070c60d0f5a 0x384322847f026e) (w 0x64a070c0ab0182 0x620c9cdaf148a 0x31bc26241a597c6 0x21f40b080b30357)) (q (w 0x1ebc38280c1034a 0x2c32e80e10c1a 0x1852059c0ab0032 0x2cc04788b11c76) (w 0x9ca059c0ed0156 0x18fc00640c184b6 0x12dc3038d450ce2 0x172070c4b71bce)))) (q (q (q (w 0x12dc1998de700fa 0x1c6419e810d01c2 0x2ac059860f0f5e 0x22dc001830c80bb) (w 0x2cc02e80870c66 0x1f6c065405d81da 0x2c032826b13e2 0x5440ef809e80cb)) (q (w 0x183c25b800b01f2 0x1f600c80ed011e 0x145c0ef8ce30b29 0x21e00c88db1102) (w 0x19c5388b2d0351 0x1b5c3038a3710fe 0x16840c987ad14be 0x1f40438add0bce))) (q (q (w 0xab43d787050d62 0x12dc05580190c1e 0x2cc076805d011e 0x3394194804c8197) (w 0x168458780cb0a2e 0x1c14358807d010e 0x23c30787af055a 0x2c07680b300ba)) (q (w 0x1760d780ab0032 0x7e405d85a90879 0x232c18281aa80fb 0x694461817301b2) (w 0x18443d787050016 0x4f40af40878032 0x81c0be88c50006 0x1ebc38287a313ae))))) (q (q (q (q (w 0x22c409b887d0462 0x21c322847f1186 0x64308805d01da 0x7e40d6807c810f) (w 0x2ae05688e1116a 0x5ca043c1af010d 0x21c00c81a502ca 0xaba065c47f0167)) (q (w 0x4dc40a82cf027a 0x18543d780b30c8a 0x21c286865d02c2 0x32c00c80ed1162) (w 0x18fc25d88f681b3 0x64c33e8583001a 0x1b7a070c5a1064e 0x6540d080250122))) (q (q (w 0x87414640f986da 0x2440cd80591ba6 0x6dc2e7801b0046 0x14341b680f909f2) (w 0x8c4462889101da 0x1dc43d786d70e0a 0x1e9424387ad14be 0x168430284770c2a)) (q (w 0x143432e816100ba 0x22c406c80e11182 0x6404380b301da 0x6e00c854d0196) (w 0x2c26b8709066d 0xcd409f40238036 0x23a40be82ad004a 0x174001802311c2)))) (q (q (q (w 0x183c3d786b10e0a 0x1dc03f40238032 0x168404b8df90a9e 0x1e9438c87710046) (w 0xccc005860f0f5e 0x1a4405540238036 0x68c3d78097119e 0x184429c85430a92)) (q (w 0x6400d800b0046 0x6c25181cb00ba 0x98c17782108047 0x2b1430380030cba) (w 0x23c25b80651112 0x183c00584a30046 0x13202cc0190036 0x1360e685a1161e))) (q (q (w 0x134470854300b1 0x12dc0328889158a 0x640058023011e 0x6c251805d0452) (w 0x5f462a81628047 0x1c6401180570006 0x15e00c860f0f5e 0x95c140832d02e1)) (q (w 0x15dc668864d057e 0xe3c00684190b82 0x18b452b821b0a6e 0x19cc2a785e70bd6) (w 0x2c3c56e804d02de 0x249c02b85a1012e 0x2c305860f0f4a 0x6419980230452)))))))) (q (q (q (q (q (q (q (w 0x6c25b860700ba 0x8a02bc0190a9a 0x128c44688b7061a 0x84202bc01b00ae) (w 0x197415a87d900d2 0xc3d786b10c0e 0x15c251808f0c2a 0x2c6c00580190036)) (q (w 0x1ac425b80951c1e 0x23c00c86150f5e 0x16600d84a300ae 0x309418281e1013d) (w 0x15c011805d055a 0x6c30a87af0dae 0x44406840238032 0x1ac402c80670046))) (q (q (w 0x8e00c86150f5e 0x16625b804d1589 0x86c29b837b17b5 0x16451b804d14ae) (w 0x2b74339854f0bce 0x8a400585a1012e 0x12dc303801900ba 0x6c2518057011e)) (q (w 0x6c2a680228037 0x4ec00640198032 0x93409784b31bce 0x2c3c14f800c8037) (w 0x8fc00040238b42 0x120c6fe40018242 0xd1405284751972 0x1ac40e480c9022e)))) (q (q (q (w 0x18543d687670f5e 0x4638c8010809b 0x13600e8c470099 0x15e0058245012d) (w 0x132c1d2839d0099 0x1e8c4eb811712de 0x13630887ad0ece 0x1762b685691771)) (q (w 0x18443d786b119ad 0x21e1b982aa80cb 0x1274203859901c5 0x75425d8188812f) (w 0x27e00589e91276 0x2962fa823b0c45 0x179c4da803b0a01 0x17cc2ad858119b6))) (q (q (w 0xce01988c28077 0x2b8201fc07b007d 0xfa055c551156a 0x116c25b84d5168e) (w 0x2ce3b0887c807f 0x32609c82470c51 0x35a065ca9d10f9 0x1bf206bc47f022e)) (q (w 0x1e9c460884b04fa 0x32c13d814481b3 0x230a065c6030c92 0x91c68080d701b2) (w 0x192406580b304f6 0x32e32e86030052 0x209a06bc2d904f1 0x27c44581350076))))) (q (q (q (q (w 0x514445403b8c92 0x192401d8603013e 0x96c0be82828077 0x248a06cc029177e) (w 0xd2c1a98305021a 0x4e408d8d0112c6 0x39040c582470c06 0xec05980d90016)) (q (w 0xb3201dc0cb0c92 0x36612d817d00ce 0x38605b80291186 0x34ec3a680ff0125) (w 0xee41ad872d0cfe 0x1dec6608cc50eb6 0x9f437e86a90e4e 0x14f41b6825b010e))) (q (q (w 0x91c05288c109c6 0x2dc23b848701c2 0x230c466809f0f4e 0xec43e88c51122) (w 0x192401486030196 0xec54e88c88077 0x324429a8ac4810f 0x21c479800b026a)) (q (w 0x221c46484811016 0x265a043c03b0c92 0x25d449082c9063e 0x25d2049c3b91aee) (w 0xee40498d7705b2 0x232404380a68127 0x12bc4cb403b8076 0x1c59e88f0810f)))) (q (q (q (w 0x27e32488870076 0x2c6c3f581131529 0xf7c479803b013e 0x221c00388f111e6) (w 0x248a065c03b0c92 0xac43f583050226 0x2b1404f81cd1636 0x46c01d80cb096e)) (q (w 0x32e0058649110e 0x265c0bc822d0e41 0x35c0df83ad06fe 0x1aa435689b70e56) (w 0x10143f5811317ee 0x22944728d1f1636 0x121c23b80b700ce 0x151400388f1013e))) (q (q (w 0xec32488870196 0x6fc58a8caa81c3 0x1a9c4db893f01ae 0x2dc4528bf70d52) (w 0x16ca06bc48708ee 0x1a8c12a80730116 0x160c06b81130fd6 0x12dc05a88f30832)) (q (w 0x237c0708491096a 0x1be446a800711e2 0x221c065809f0262 0x23ca045c03b0c92) (w 0x2354193802304f6 0xec065808b0df2 0x26424587f68047 0x10540648131000e)))))) (q (q (q (q (q (w 0x1ec006841909be 0xec011845b0282 0x22c54a888a8117 0x3420c84df021a) (w 0x116c01f814100f6 0x8e324803b0046 0x77201dc00b1211 0x2c210408b8016)) (q (w 0x27e00584c48133 0x2f82065c00b1621 0x2c0f540d78016 0x38e0058ac481c3) (w 0x7a07cc00b0245 0x2c0ac401f8016 0x13e005804e8223 0x122091c00b09ad))) (q (q (w 0x2c08240498016 0x4d60058186820b 0x1f209bc00b0429 0x2c02c407d8016) (w 0x1664bf81a88017 0x4ee0bc81ef0351 0x4f60dd81910205 0x4b2057c0af01b5)) (q (w 0x22ec24d88df0d26 0x186448640db8046 0x126c08b892102b6 0xdf42418092825b) (w 0x1c0c513865b0852 0x4b41f086c70eba 0x23cc08888d5020e 0x229412d86951172)))) (q (q (q (w 0x143424d811711ca 0x8c45d803711e2 0x23206dc0db110e 0x1aa435389b7123a) (w 0xdc47880db159e 0x8c45d811711ca 0x2be16d80ae811b 0x8c45d83831aad)) (q (w 0x117c20d836881b7 0x36c08987eb083e 0x23cc057880b0262 0x232400388f1138a) (w 0x22ec1c18887011a 0x42a06dc8df0046 0x1e3c2ce81c70426 0x24bc33488ab0d66))) (q (q (w 0x289c3e783450852 0x1c0c38286a70d72 0xc8c425837d1af6 0x12b431789c5015e) (w 0x36c286801711e6 0x1c47880231176 0x5e443808d1192 0x8c45d88e5087d)) (q (w 0x126c2db4017802e 0x232409480231176 0x17c478408d802e 0x6745ac40af8046) (w 0x5c05782cf1016 0x5c236893c81b7 0x42e22f84dc820f 0xb3c0118a471175))))) (q (q (q (q (w 0x42a00bc017015e 0x36c09783b303b6 0x107c129801711e6 0x41c0298e9b00ce) (w 0x22ea00bc023011a 0x88401d408d95b6 0x23c400388868077 0x16e0a7805a815f)) (q (w 0x21ea06dc0091179 0x41e00b80230952 0x8c04781cf117d 0xafc41783528217) (w 0xa8404788bf0216 0x5c011887b0236 0x41e083810b8c92 0x1ffc3ef83031635))) (q (q (w 0xb3c05b848b0156 0x42c06d81070e3e 0x9d2055c0170046 0x52c4db86d300b2) (w 0x3bc02d86a90d5a 0x2dc09282350aa2 0x2c6a02cc0670a8a 0x14143ff8583028e)) (q (w 0x52449483670916 0x45406a8a3f0d52 0x2ac45f80590fbe 0x223423880670ab6) (w 0x2dc01488b5116e 0x41c38f82cf0216 0x8e011801701b6 0x321a02cc45d0191)))) (q (q (q (w 0x8c00b811b048e 0x3fc347825e80b7 0x1d4438186f706de 0x337c05f81d9155e) (w 0xe2c05b83831b9e 0x21dc011842304b6 0x16c00b80291102 0x336c2f389b480b7)) (q (w 0x16e324805a8157 0xa401188db087d 0x8c62f805b002e 0x43c3fc401780b6) (w 0x2ee400388828047 0x15b42b488ed11d2 0x1c14060819680b7 0x5a060c6910d62))) (q (q (w 0x7446640c988ca 0x233200ec0170032 0x19600b801900ca 0x222a00ec0030039) (w 0x6447a800f02ce 0x32400e8719002e 0x3e00b86150f5e 0x23b200ec01911c5)) (q (w 0x3c2b480190186 0x1bbc00b400f802e 0x35600c88f48193 0x35400c8297149d) (w 0x3c064801700ca 0x5d41bd8b5a801f 0x5241b381a717b6 0x17e42c089310172))))))) (q (q (q (q (q (q (w 0x1ebc36b80670a9a 0x9ec00740b98ef2 0x209a032c06501df 0x72c00b80190172) (w 0x3bc00e80d500ca 0x3e056800f002e 0x24a032c0191115 0x125424f84831cce)) (q (w 0x64476804d022e 0x18443d786b10006 0x10d41a7404d802e 0x233409883150127) (w 0x1a44021880f009a 0x46c30887af0e0a 0x10e00b801900ca 0x19c3bc80c10f5d))) (q (q (w 0x644768043115a 0x10e00b80c9001e 0xc32026c0191199 0x2e600c88ad11da) (w 0x3240078043002e 0x4e20c8012801f 0x34a41cf82bf0125 0x1ebc34886b10e0a)) (q (w 0x5c032811b065e 0x10e00780c9016e 0x10c00b854111d5 0x23b200bc0b7001e) (w 0x36400740438032 0x21c2007c0b7002e 0x201200bc9870326 0x2362019c8e10066)))) (q (q (q (w 0x6406640938032 0x16e02d88c4816f 0x301a060c019101d 0x170a064c3d50af2) (w 0x63443d40cd8236 0x3be00c88be81b3 0x17207fc20f0431 0xc073861112aa)) (q (w 0x41e24580c081cf 0x297c3d1893f098d 0x3c099410b8f5a 0x47c01786148223) (w 0x1c140c2402f8622 0x19c559411f8f5e 0x48411f80aa825b 0xbac6774133801e))) (q (q (w 0x224052413f801e 0x2cb414940a5801e 0x5c46f414588de 0x51e0298528802f) (w 0x8220a5c04302cd 0x52c001814f80ba 0x1e8c49f87af0e32 0x54647c8aba8297)) (q (w 0x14c74d82530001 0x7841e04001801e 0x3094457813b18aa 0x1c14033854d02fa) (w 0x24fc4eb87af0dae 0x9ba0acc7790f46 0x309445781e1040e 0x54c30e415b82fa))))) (q (q (q (q (w 0xba411e813482a7 0x59a09ac00f0132 0x23b4184415f91da 0x58600189cb0032) (w 0x9fa0b1c47310ad 0x1a4128806d80da 0x3c11f81210722 0x11fc27d88f082cb)) (q (w 0x22ea0b3c161001e 0x3c05688f100fa 0x5840b38d7e82df 0x2a6c353824282c3) (w 0x23a464781679266 0xba409541738622 0x180c052412b801e 0x920bcc0ad01b6))) (q (q (w 0x362c36f8d3b123e 0x25c718812908fa 0x2384474817d0a8a 0x96188812908e6) (w 0x9404bc0f30155 0x96007855b0052 0x3c2ad809711e9 0x1f47108b96812f)) (q (w 0x36c0338025012e 0x3c0bc8129015a 0x947618888804b 0x2b406d860309b2) (w 0x584001800f0ab6 0x13643018d0a804b 0x9203ec00f044e 0x11f40b1402588fe)))) (q (q (q (w 0x25e09487150d56 0x1b6007839100d9 0x3c09080890476 0x36e05680da82c3) (w 0x89a0b1c00f0501 0x3c1774179801e 0x626007827e830f 0xbea0c5c00f05c1)) (q (w 0x3c19b418d801e 0x64e00783908323 0xbaa0cac00f04c9 0x3c0b54197801e) (w 0x66e00784ee82d7 0xfe20d0c00f05fd 0x3c04c41a3801e 0x696007842a8133))) (q (q (w 0x112a0d5c00f0885 0x3c40b41ad801e 0x6c6007832c835f 0x132204fc00f013d) (w 0x3c27d41b7801e 0x6fe007851a8373 0x3b0a0aec00f02b9 0x3c29041c5801e)) (q (w 0x73600783fe8397 0xb720e7c00f0a49 0x3c2b541d1801e 0x75e007832083ab) (w 0x6ca0ecc00f0c49 0x3c33e41b3801e 0x3e600780f883b7 0x14420eec00f09b1)))))) (q (q (q (q (q (w 0x3c00f41df801e 0x1a60078068803f 0x1ad20f5c00f0d9d 0x3c07941ed801e) (w 0x226007808881e7 0x942090c00f0241 0x3c08c41ef801e 0x10600780408233)) (q (w 0x5a20cfc00f033d 0x3c0aa4169801e 0x70600781c082ab 0x122078c00f01e1) (w 0x3c00a4049801e 0x2ee00780ba802b 0x292007c00f01e9 0x22a052c08903aa))) (q (q (w 0x22a07ac1110406 0x7c60ef81db0b4a 0x3424380f5132d 0x160c1fa8477162e) (w 0x76c19c8a110aee 0x165c38c8927127e 0x343c3d787a50f46 0xc0c983110c22)) (q (w 0xc9c31781df09ce 0x29ac0de40f58c12 0x8220f9c52f1c46 0x1ebc38c88c50006) (w 0x9400c88cd0c22 0x7e40f5887c83f3 0x59475241eb804a 0xc6c0eb81528403)))) (q (q (q (w 0x21f40c2820082a7 0x1c140f588cb03f2 0x6446686110f5e 0xa6c1464185804a) (w 0x7c40cb8c7883af 0x2b446588b10b02 0x7420cbc0250326 0x69c1018c0103d2)) (q (w 0x15dc0ba81bd03a6 0x139c0ed8e230a5e 0x30a0d3c6090a9e 0x1c1407481a70b2e) (w 0x153403387af0dae 0x231407a887d0402 0x18443d28927032e 0x3a940128019119a))) (q (q (w 0x940c288c3032e 0x3d456d88b081eb 0x3d60128019119a 0x2ae2ad80f30155) (w 0x2b3425781e71d31 0xc1c5e58a5900a6 0x26408a81570406 0x944628003026a)) (q (w 0xafc31783110242 0x7ec46681611d4a 0x232c01481930112 0x180c0ee887d0156) (w 0x33f2055c0250ab6 0x1aec18889b9130a 0x11dc2cd85990772 0x4545cb40f3890e))))) (q (q (q (q (w 0x55e0be813580ce 0x180c0ee887d0156 0x232401488c30ab6 0x2b8a055c02501ea) (w 0xc440dd81750706 0x7ec09588cd020a 0x156c0c981210112 0x200462f80291186)) (q (w 0x9401488c30212 0x41403e887c820b 0x23242ad80ab1162 0x1fa012c02501ea) (w 0x1ebc38c83330372 0x18443d1893f00ba 0x2034667802e80bb 0x23a4001850d00ba))) (q (q (w 0x105409988f101aa 0x444726402f804a 0xa243da808b0b06 0x139c0ef83270c12) (w 0x4840c9802f11c2 0x15a4104402f8266 0x18443d78d0f0e32 0x1fe188805d8006)) (q (w 0x16641dc86bb1521 0x60437f40ab8b36 0x3d618881150cf6 0x1f2438289270672) (w 0x2ac5ba87cf0f8e 0x18bc001848708ee 0xbc03f831111ca 0xd5a055c025082a)))) (q (q (q (w 0x146400083ab08ee 0x23940ba81830a26 0x2e845ba85990cf6 0x1c5448e893f0e52) (w 0x1fc18880ab0e22 0x60128415005e 0x10e2055c0430619 0x9c03c86830042)) (q (w 0xc1c6638e990dc2 0x4945cb81830302 0x1ab434e86a912e6 0x1f142e886af0e2e) (w 0x2e8449e86a7123a 0x1fac49e86a7123a 0x12dc4728b1b1d36 0x23cc59e830f082a))) (q (q (w 0x105400180010156 0x26a000c02f004a 0x1ed404585830222 0x77c19386090512) (w 0x4840c988df09ce 0x122c0f680c08043 0x182414480390116 0x1fc00e84e703be)) (q (w 0x8fc01780010042 0x9420a81930242 0x7618883c68003 0x147423c84891629) (w 0x6a42e782610462 0x24744eb86d313da 0x19c2a286a70d5a 0x202c4b5819d17ee))))))))) (q (q (q (q (q (q (q (q (w 0x5f400e88f10372 0x53a00ec4150006 0x1ebc3d18719127e 0x7c2013c0030c22) (w 0x237c4788581027e 0x7620a801d004e 0x6e46388ccb0181 0x23ca013c01901aa)) (q (w 0x105400e802702de 0x94000807f003b 0xbe0be812c804f 0xe674c84af1535) (w 0xc1c0bb82310d4e 0x1e6559809d127a 0x744728003022a 0x4013841500ce))) (q (q (w 0x2e400e4027804a 0x7601380250002 0x7447982250269 0x9420a8001004e) (w 0x1bb456d80508003 0x174319401d8032 0x643768311003a 0x14200ec001004a)) (q (w 0x292013c633006e 0x23401bc23f0242 0x1002028c001003a 0xc45b854501e6) (w 0x22d202ecc5f0c5e 0x234014805d15b6 0x400e802700a2 0x60474c4051804a)))) (q (q (q (w 0x94c25981c080bb 0x1d64358890b0fd6 0x42446f86f11b9e 0x22ec4798423001e) (w 0x317c00b400f806e 0x22d200bc8bb11e6 0x239a03fc02902ae 0x2e8471b8439090e)) (q (w 0x25cc48e846f02f6 0x1a9c2c984ab094a 0xc3c08a83a30d52 0x3945a280671c6a) (w 0x5c014807f18be 0x740138051001e 0x601280030002 0x33409e821f0375))) (q (q (w 0x2032007c1ef0236 0x46c0b28103028e 0x8fc090888903de 0x146410583a6803b) (w 0x129c33d81c906ae 0x1eb452f826d012a 0x1e8c49f86650a1a 0x1ebc3828ba10c5e)) (q (w 0x343c2cc85690c22 0x1b468385bc804f 0x165c01381ef0236 0x249c11f81211a1e) (w 0xc19186110f4a 0x18443d786b1003a 0x19ea013c0010266 0x199468783f501fe))))) (q (q (q (q (w 0x9c19180518c5e 0x1c140018477090e 0x1ac400e87a3127e 0x409986110f5e) (w 0x1940b28106804f 0x1ebc358801d004e 0x7609980010c22 0x134c2f7802d0355)) (q (w 0x2ccc20f8e0500d6 0x4f405a800f008e 0x50c28681bb0206 0x221c01081ef0236) (w 0x4090823f003a 0x1842007c025082a 0x12bc6f9401d823e 0x37ac5d0817b02ee))) (q (q (w 0xc8c33d8b9519c6 0x24fc3d786b10e0a 0x75a010c6110f46 0x22bc09d81e102a6) (w 0x19c61280c70216 0x1ebc36b870502b2 0x18443d1893f13ae 0x9e0be8c550a86)) (q (w 0xc010801d001d 0x1c140ad401d801e 0x1e8c4eb87af0dae 0x153403380430c22) (w 0x107c5a5802a805b 0x1fbc62681c3021a 0x19c691804b12de 0x139c2a783270c12)))) (q (q (q (w 0x74032802d11c6 0x6430887af0d62 0x760078001004a 0x1afc19886e917b9) (w 0x5740f089e303da 0x338c0348c150292 0x202c3f58c250352 0x43c08986d30d5e)) (q (w 0x19ec5e187010e06 0x19c32e819309d6 0x4443854502fa 0x3c0128415003a) (w 0x359c2238ade8057 0x10643be82a509be 0x169404581110136 0x64c034813103e6))) (q (q (w 0xc9c2a781df09ce 0x2cf420a88df0c12 0x1c478800f0056 0x105400e8001110e) (w 0x36ac67e402b804a 0x19c433683050b2e 0x1424173854509c2 0x61c0c788df006a)) (q (w 0x38c0b581df0b0a 0x23cc3038225096e 0x3c00e88870056 0x40128193082a) (w 0x7625180d8801f 0x21ec2118249006d 0x59401e402b9a92 0xb60038633006e)))))) (q (q (q (q (q (w 0x309201acc5f1175 0x7740ea81490752 0x5f401a855b02f2 0x3c00e802b005a) (w 0x3522015c0250002 0xb4201ec8810052 0x19a43f58597083e 0x289c35387cd1a46)) (q (w 0xc8c2568e171af6 0x22ec46f84230a9e 0x10e00386330c5e 0x1a450480a1036d) (w 0x19c0848805095a 0x156c0ee88b50bca 0xf401680430052 0x4007801d0056))) (q (q (w 0x317c01b402b804a 0xb201bc1011a92 0x404012803718be 0xde00780010056) (w 0x5c2ad8df703b9 0xac01b803d005a 0x94000800f003a 0x3e04480fa8003)) (q (w 0x17a00bc7a711e1 0x22ea00ec63301b6 0x13446440258332 0xb607788ba8057) (w 0x4c4027803b06a5 0x2dc00e403780d2 0x272c443401d8c66 0x4ac0d881708077)))) (q (q (q (w 0x4201ec001032a 0x4630887af01ce 0x10e472831102cd 0x71c62880a30b39) (w 0x1a9c0c58771127e 0x34ec5eb81e30d52 0x1e243c9833d0676 0x328404b8d8b0e1a)) (q (w 0x11fc23e8043093a 0x4a418888d511ca 0x2324001800101d2 0x4600888c91afe) (w 0x46008803b10f9 0xee0cd811b01e1 0x389a021c0a10231 0x14ec0284047842e))) (q (q (w 0x1e94243899700de 0x12bc14782610b9e 0x37ac1078b95094e 0x19ec19187a3127e) (w 0x12e30887af0e0a 0x12c46580431cad 0x9642e884af094e 0xc8c1478b950106)) (q (w 0x1c1446288911182 0x24fc3d289730f5e 0x7bc00086110f46 0x6ba021c0111396) (w 0x33f4010404b8002 0x1ebc38288910646 0x13600088c11a96 0x13e1b98a2f0e79))))) (q (q (q (q (w 0x10e021804b0099 0x12e0218e8f11e1 0xb7c344898d11bd 0x103c4fe85390a7a) (w 0x1fac74d84a106da 0x187c230810d001a 0x235464880f9037e 0x40f7819b1192)) (q (w 0x12c00880431176 0x4432f880a8023 0x10c46481af0086 0x5cc05940118002) (w 0x10e001865d08fe 0x4e404486030c45 0xa72025c011031a 0x28445e587c70c96))) (q (q (w 0x1a2a026c3110c5e 0x192c74c837f07d6 0xdb427182c505a6 0x247407a40518a7a) (w 0x296438887150af6 0xc4402680510676 0x454317853d041a 0x23044628891009b)) (q (w 0x400880291186 0x44021887d0f4e 0x2430181f48087 0x16400880890086) (w 0x6bc021c04b0022 0x55c461404b8002 0x166008802900a3 0xee41628b351761)))) (q (q (q (w 0x19624384771d32 0x11e4244837f1799 0x320c20580a3029a 0x2244460836d0062) (w 0x19c0be8801118a 0x16443e40318002 0x321202cc0430096 0x1a430f87e10226)) (q (w 0x10c03380291186 0x12c008805902f2 0xc408680f880d7 0x1ac400848b1196) (w 0x12c461805902f2 0x2b6c02180110052 0xc600088788023 0x21fc46880750c29))) (q (q (w 0xe6c0008011000e 0x3a021c0010a1a 0x22cc02188d5005e 0x4008800710fe) (w 0xa406e88d48087 0x1c43f8043119e 0x235c00088d10022 0x10ec01840438002)) (q (w 0x225418640318086 0x10e000803111a2 0x1f8c40183150c3d 0x9c0f780950106) (w 0x14341cd804310fe 0x9e0008031112a 0x20c02481311005 0xc432288950042))))))) (q (q (q (q (q (q (w 0x21fc0008011119e 0x8600080270086 0x233c044802f10fd 0xa40c6899903b2) (w 0x22cc008802111aa 0x9da010cadb0002 0x14ec06440278112 0x504006402f932e)) (q (w 0x1b6a018c07b035a 0x173c25784a706d6 0x130c31a8b950106 0x1ebc38280030022) (w 0x1e8c49f87a50ee2 0x130c32e805b0c1e 0x183c3d1893f0022 0xbc1a040438042))) (q (q (w 0x83c2e7826100de 0x18d42b484af094e 0xc0618ddb0cf6 0x1e943b887af0e0a) (w 0x151c02180210c1e 0x49c065402f8042 0x46c0f7813100d2 0x28c5b9890a8087)) (q (w 0xa2458d88df0fd6 0xb7c2ef8577016a 0x73402089bb01ae 0x5c00781a30342) (w 0x32dc71340418986 0x1aa43538973123a 0x104405896b091e 0x3e2618017001e)))) (q (q (q (w 0x95c0d8817102c5 0x67c0e680310bd6 0xc600080070342 0xa40338c850065) (w 0xce00884c31016 0x1dc2ca823101d5 0x1dc448e8717009e 0x1aa435386af12e6)) (q (w 0x45401980b1091e 0x5c188800f0062 0x400881a30986 0x221a018c02f0042) (w 0x5c0038031038a 0xc600884c3005e 0x3a004c0091175 0x5c00388870a96))) (q (q (w 0x4429c86270986 0x5c00480310346 0xbc01080110986 0xc02680208013) (w 0x8141198e98801f 0x279c559809d0812 0x239400187eb1d36 0xc61b68115060e)) (q (w 0x1a9c169893f03c9 0x18bc55c80cf18ea 0x3406f80f68067 0x16942d180990116) (w 0xecc02a80710b7e 0x94c20f8245018a 0x7fa020c001025e 0x1aa43538927127e))))) (q (q (q (q (w 0x18bc010893d013a 0x12402980408093 0xce04080330142 0x4400788df0062) (w 0xc4401088e50c8a 0x240178115060e 0x15ec10780868063 0x28ec5e5848d08f6)) (q (w 0x202c16a8a5902a2 0x18bc08a83070062 0xbc47280030042 0x1e2018c3110012) (w 0x45403388e50006 0xc60048031005e 0x10600880431679 0xeac2e883e9008d))) (q (q (w 0x25cc48e872b0c6a 0x5ec35486a70d5a 0x2f0c0698c8513ce 0x18d2023c36d00ce) (w 0x25cc48e8e270ba2 0x12606886a90d4e 0x347c07e80730169 0x440348131083e)) (q (w 0x1fac02480a112d6 0x10403380470226 0x840048031110e 0x34c44f34031805e) (w 0x2eda020c36d00ce 0x30e40d4800502fa 0x11c01040058006 0x2c9c20d800c808f)))) (q (q (q (w 0x764023810d023a 0xc403d845b004e 0x11c01340498022 0x9e018801108b6) (w 0x12401381150045 0x8e008803103b2 0x9e58d80610fd5 0x1a9c119822f0071)) (q (w 0x1fac74d890b013a 0x237c01988a511ca 0x239432280210a7a 0x152c18383230022) (w 0x45400480230042 0x152c0214031805e 0xcc01888868067 0xbc00880210046))) (q (q (w 0x86004802f167a 0x14e4010818d0c4d 0x22010c0110046 0x8401288b7001e) (w 0xf4198400f805e 0x10c0d98127034a 0x21ec0bc813100d2 0x22ec0c6865d001e)) (q (w 0x3e0108011005e 0x3c3ff848b0011 0x24a004cadb0042 0x446a80090002) (w 0x340e78a30801f 0x544f481550cd6 0x3630381910176 0x23cc28684e90666)))))) (q (q (q (q (q (w 0x14ec0a5860e8023 0x444784015801e 0x5400080091176 0x8623f8011815a) (w 0x8dc5f58c9f17cd 0x60c20480648047 0x18c1898b9713ce 0xb4c187811511ca)) (q (w 0x2a4416980231522 0x14f4472800303ee 0x454183800f06da 0x172011c0150022) (w 0x2aec5be8cc5126e 0x24744eb89270e52 0x8c38887130e2a 0x138c0018115060e))) (q (q (w 0x14f430388e50022 0x3c1b688bb096e 0x84015801511e6 0x2fc00740118012) (w 0x23b406e40118022 0xaa00ac0190012 0x168405d8057017a 0x23cc45d801111be)) (q (w 0x72010c009002a 0x24010843b08fe 0x5b424880a8803b 0x45452681370cda) (w 0x16845878013061e 0x23cc46f8605048a 0x10ec02f801d1192 0x400a80210022)))) (q (q (q (w 0x7d447a40118012 0x4406d86030112 0x2240c681fb0012 0x2362009c47f0022) (w 0x4044818d03f6 0x2fc45f40158012 0xa447188cd1332 0x6340fd8009031a)) (q (w 0x4c00ac0150112 0x23b412140118022 0x1d9c3d786b1115a 0x23cc00486110f5a) (w 0x20c40740138012 0x24008888b0086 0x244798013119a 0x29c04f803a8027))) (q (q (w 0x6400888c9110e 0x2cf4057401d8026 0x221c0f7801d006e 0x4e00980190022) (w 0x63404481fb1115 0x4600480110026 0x44009813900f9 0x4426180148023)) (q (w 0xc145a740118026 0x1a9c1348d7b02ea 0x243c2d080d306f6 0xd446f81170936) (w 0x6ba009c0110876 0x56000801118be 0x19cc2f383050289 0x24742d0860515ba))))) (q (q (q (q (w 0x34c1d186a70922 0x317c03388df022a 0x54471401d8022 0xaa00ac009119a) (w 0x440008009035e 0x1ebc38c815e8043 0x23642a4888b0c2a 0x4008800911e6)) (q (w 0x13a400680a68047 0x3600080230032 0x342d080bb0179 0x6445d80230032) (w 0x8c00c88c90046 0x8c00c88c902fe 0x441878026801b 0x6400684b7110e))) (q (q (w 0x68c09140258046 0x2cf2013c01911e2 0x340138019004a 0x74443400d8046) (w 0x8c00c800d005a 0x55c471400d8012 0x222c00880090052 0x14200ec009001a)) (q (w 0x4421d8029035e 0x6ba011c00d0002 0x4011887d0876 0x3400e803f0022) (w 0x40088471003b 0xa462f88ce8047 0x440008023001a 0x9e01180bf004b)))) (q (q (q (w 0x108c06d836d03f9 0x3940128003003a 0x8c00680270c16 0x76199800d8022) (w 0x22fc0d781d91199 0x4008800d0012 0xa407688f28047 0x233400a854b035e)) (q (w 0x4008800911b2 0x840338012802b 0x4400a80191192 0x28412c82cc8027) (w 0x5e4034818902c6 0xdb4641814902fa 0x230401480671186 0x5a422e843b035e))) (q (q (w 0x3400a8013031a 0x5c75280110002 0x1174070843b035e 0x4c0c6817902d2) (w 0x4400080150032 0x1140024013801a 0x1b5c0768bdb1882 0x2443d786b10dce)) (q (w 0x152c30787ad14be 0x23cc033800f135a 0x1600080090022 0x34ec00280850c2d) (w 0x11dc23380910772 0x1eb4358848714be 0x152c033860f0f5e 0x23b44d688f511e6)))))))) (q (q (q (w 0x4c00384c30006 0x40048011001e 0x6c6aa4001801a 0x38c125800b0082) (w 0x12dc00780190a96 0x4400981310002 0x4c0578b3d001a 0x1600e80010032)) (q (w 0x1401684230369 0x23942a5806706da 0x3c0008019015e 0x2400880130006) (w 0x39940114001803a 0x2400880010052 0x1d5c08488048007 0x14e400f808f0262))) (w 0xa40ec80030396 0x3400880130002 0x3a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h12 h15 h27 h28 h36 h42 h44 h46 h58 h59 h64 h76 h91 h100 h106 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3952,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1128,(R u101 Z1998 101),(R u121 Z3027 121)⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,Z1336,(R u46 (R u42 Z2342 42) 46),Z3322⟩,⟨(R u15 Z734 15),Z1546,Z2588,Z3577⟩,⟨(R u27 Z954 27),(R u36 Z1772 36),(R u120 Z2790 120),Z3791⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3992,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1169 85),(R Z2059 u100 100),(R Z3099 u128 128)⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,(R (R Z1443 u76 76) u91 91),(R u15 Z2392 15),Z3403⟩,⟨(R u12 Z790 12),(R u27 Z1571 27),(R Z2619 u59 59),Z3649⟩,⟨Z1001,(R u36 Z1831 36),(R u120 Z2837 120),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4015,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1217 120),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨Z502,Z4133,Z502,Z502⟩,Z1501,(R Z2434 u79 79),Z3495⟩,⟨(R u85 (R u65 Z862 65) 85),Z1634,(R u36 Z2655 36),Z3692⟩,⟨Z1040,(R u101 Z1892 101),(R (R u120 Z2909 120) u128 128),Z3879⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4036,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R Z2275 u76 76) u100 100) u106 106),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4152,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1525,Z2488,Z3524⟩,⟨Z922,(R u101 (R u65 Z1698 65) 101),(R u120 Z2691 120),Z3758⟩,⟨(R u21 Z1077 21),(R u101 Z1938 101),(R u121 Z2936 121),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3956,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1132 21),(R u36 Z2018 36),(R u121 Z3039 121)⟩,⟨⟨Z400,Z4077,Z400,Z400⟩,Z1340,(R u46 (R u42 Z2347 42) 46),Z3333⟩,⟨(R u15 (R Z749 u11 11) 15),(R u15 Z1556 15),Z2592,Z3598⟩,⟨Z969,Z1782,(R u120 Z2794 120),Z3816⟩⟩,⟨⟨⟨Z61,Z4000,Z61,Z61⟩,Z1182,(R u57 Z2076 57),(R Z3103 u128 128)⟩,⟨⟨(R u42 Z466 42),Z4099,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u21 Z1452 21),Z2399,Z3433⟩,⟨(R u12 Z796 12),Z1588,Z2636,Z3654⟩,⟨(R Z1014 u28 28),(R (R u36 Z1840 36) u44 44),(R u120 Z2841 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,Z2198,(R u46 Z3168 46)⟩,⟨⟨(R u12 Z576 12),Z4138,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1507,Z2444,Z3505⟩,⟨Z883,Z1644,Z2662,Z3712⟩,⟨(R u21 Z1052 21),(R u101 Z1898 101),(R u57 Z2924 57),Z3883⟩⟩,⟨⟨⟨Z173,Z4042,Z173,Z173⟩,(R Z1282 u91 91),(R u37 Z2291 37),(R Z3237 u59 59)⟩,⟨⟨Z671,Z4158,Z671,Z671⟩,Z1532,Z2537,Z3547⟩,⟨Z926,(R u42 (R u36 Z1723 36) 42),(R u37 (R u21 Z2716 21) 37),Z3763⟩,⟨(R u21 Z1081 21),(R u37 Z1959 37),(R u121 Z2940 121),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1144 21),(R Z2035 u56 56),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4085,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2382,Z3339⟩,⟨(R u15 Z780 15),(R u27 Z1560 27),Z2600,Z3614⟩,⟨(R Z988 u91 91),Z1810,Z2798,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4004,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1193,(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z4124,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,Z1470,Z2409,Z3439⟩,⟨Z819,(R (R Z1605 u79 79) u91 91),Z2643,Z3661⟩,⟨Z1020,(R u37 Z1873 37),Z2851,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4026,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1226 120),Z2218,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z4142,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,Z1514,Z2470,Z3510⟩,⟨Z898,(R Z1657 u128 128),Z2675,Z3718⟩,⟨(R u85 Z1062 85),(R u46 (R u37 Z1907 37) 46),(R u57 Z2928 57),Z3896⟩⟩,⟨⟨⟨Z287,Z4047,Z287,Z287⟩,Z1305,(R Z2325 u110 110),(R Z3260 u128 128)⟩,⟨⟨Z700,Z4165,Z700,Z700⟩,Z1538,Z2557,Z3564⟩,⟨Z932,(R u42 Z1729 42),(R u101 (R u85 Z2742 85) 101),Z3776⟩,⟨(R u85 Z1104 85),(R u37 Z1969 37),(R u121 Z2945 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3987,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1159 85),(R u120 Z2051 120),Z3088⟩,⟨⟨(R u65 Z443 65),Z4089,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1433,Z2388,Z3388⟩,⟨(R u15 Z785 15),(R u27 (R u15 Z1565 15) 27),Z2613,Z3619⟩,⟨Z993,(R u36 Z1821 36),Z2823,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4011,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1206 u56 56),(R (R (R u42 Z2141 42) u44 44) u58 58),(R u121 Z3132 121)⟩,⟨⟨(R u42 Z477 42),Z4128,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u85 Z1487 85),Z2416,Z3465⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1628 u28 28) u64 64),Z2647,Z3668⟩,⟨Z1036,(R u37 (R Z1888 u5 5) 37),(R u120 Z2897 120),Z3874⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4031,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1235,Z2222,(R Z3209 u110 110)⟩,⟨⟨(R Z643 u5 5),Z4147,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1518,(R (R Z2484 u110 110) u128 128),Z3517⟩,⟨Z904,(R u37 (R u1 Z1672 1) 37),Z2682,Z3724⟩,⟨(R u85 Z1069 85),(R u101 Z1932 101),(R u121 Z2932 121),Z3903⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4066,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1314 u28 28) u58 58),(R u46 (R u42 Z2336 42) 46),Z3317⟩,⟨(R Z721 u110 110),Z1542,(R Z2565 u58 58),Z3570⟩,⟨Z943,(R (R Z1762 u100 100) u106 106),Z2770,Z3784⟩,⟨(R u85 Z1108 85),(R u101 Z1986 101),(R u121 Z2977 121),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3953,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1129,(R u101 Z2000 101),(R u121 Z3028 121)⟩,⟨⟨Z359,Z4073,Z359,Z359⟩,Z1337,(R u46 Z2343 46),Z3325⟩,⟨(R u15 Z740 15),Z1547,Z2589,Z3578⟩,⟨(R u27 Z956 27),(R u36 Z1773 36),(R u120 Z2791 120),Z3792⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3997,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1170 85),(R u57 (R u42 Z2067 42) 57),(R Z3100 u128 128)⟩,⟨⟨(R u12 Z460 12),Z4094,(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R Z1444 u76 76) u91 91),Z2394,Z3408⟩,⟨Z791,(R u27 (R u15 Z1572 15) 27),Z2626,Z3651⟩,⟨Z1002,(R u36 Z1834 36),(R u120 Z2838 120),Z3858⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4016,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u120 Z1218 120),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4134,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1503,Z2435,Z3496⟩,⟨(R u85 (R u65 Z868 65) 85),Z1637,Z2656,Z3694⟩,⟨Z1041,(R u101 Z1894 101),(R (R u120 Z2910 120) u128 128),Z3880⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4037,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u57 (R u27 Z1251 27) 57),Z2276,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4153,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1527,(R u57 Z2490 57),Z3525⟩,⟨Z923,(R u101 (R u65 Z1703 65) 101),(R Z2697 u100 100),Z3760⟩,⟨(R u21 Z1078 21),(R u101 Z1941 101),(R u121 Z2937 121),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3958,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),(R u36 Z2022 36),Z3052⟩,⟨⟨Z403,Z4078,Z403,Z403⟩,(R u27 Z1352 27),(R u46 (R u42 Z2348 42) 46),Z3335⟩,⟨(R u15 (R Z750 u11 11) 15),Z1557,Z2593,Z3602⟩,⟨Z972,Z1785,(R u120 Z2795 120),Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4001,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1187,(R u57 Z2080 57),(R Z3104 u128 128)⟩,⟨⟨(R u42 Z469 42),Z4100,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u21 Z1455 21),(R u15 Z2400 15),Z3434⟩,⟨Z797,(R (R Z1600 u79 79) u91 91),Z2639,Z3656⟩,⟨(R Z1015 u28 28),(R (R u36 Z1842 36) u44 44),(R u120 Z2842 120),Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4021,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1223 120),Z2201,(R u46 Z3178 46)⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u28 28),Z4139,(R (R u12 (R Z586 u11 11) 12) u28 28),(R (R u12 (R Z586 u11 11) 12) u28 28)⟩,Z1511,(R (R Z2460 u44 44) u64 64),Z3506⟩,⟨Z894,(R Z1654 u128 128),(R u36 Z2663 36),Z3713⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u57 Z2925 57),Z3884⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4043,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1288,(R u101 Z2317 101),Z3257⟩,⟨⟨(R u46 Z678 46),Z4159,(R u46 Z678 46),(R u46 Z678 46)⟩,Z1533,Z2541,Z3550⟩,⟨Z927,(R u36 Z1724 36),(R u37 (R u21 Z2719 21) 37),Z3764⟩,⟨(R u21 Z1083 21),(R u37 Z1960 37),(R u121 Z2941 121),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1145 21),(R u120 Z2045 120),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z429 u11 11),Z4086,(R Z429 u11 11),(R Z429 u11 11)⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2385,Z3341⟩,⟨(R u15 (R u12 Z782 12) 15),(R u15 Z1561 15),Z2601,Z3615⟩,⟨Z989,Z1811,Z2799,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1196,(R Z2112 u106 106),(R u57 Z3117 57)⟩,⟨⟨(R u12 Z473 12),Z4125,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u85 Z1475 85),Z2411,Z3445⟩,⟨Z823,Z1606,Z2644,Z3663⟩,⟨Z1022,(R u37 Z1874 37),Z2858,Z3868⟩⟩,⟨⟨⟨Z141,Z4027,Z141,Z141⟩,(R u120 Z1227 120),Z2219,(R Z3206 u128 128)⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),Z4143,(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44)⟩,Z1515,Z2479,Z3512⟩,⟨Z899,(R Z1658 u128 128),Z2677,Z3719⟩,⟨(R u85 Z1064 85),(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3899⟩⟩,⟨⟨⟨Z288,Z4048,Z288,Z288⟩,(R (R Z1310 u28 28) u58 58),(R u46 (R u42 Z2330 42) 46),(R Z3261 u128 128)⟩,⟨⟨Z709,Z4166,Z709,Z709⟩,Z1539,Z2560,Z3566⟩,⟨Z934,(R u42 Z1732 42),(R u101 (R u85 Z2745 85) 101),Z3780⟩,⟨(R u85 Z1105 85),(R u37 Z1970 37),(R u121 Z2973 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3988,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1166 85),Z2052,Z3093⟩,⟨⟨(R u65 Z449 65),Z4090,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1435,(R u15 Z2389 15),Z3390⟩,⟨(R u15 Z787 15),(R u27 Z1566 27),(R Z2615 u59 59),Z3620⟩,⟨Z995,(R u36 Z1822 36),Z2824,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4012,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1213,Z2170,(R u121 Z3137 121)⟩,⟨⟨(R u42 Z478 42),Z4130,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u85 Z1490 85),Z2420,Z3467⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1629 u28 28) u64 64),Z2649,Z3670⟩,⟨Z1037,(R u101 Z1889 101),(R (R u120 Z2906 120) u128 128),Z3875⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4032,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 (R u27 Z1239 27) 57),Z2255,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z650,Z4148,Z650,Z650⟩,Z1519,(R (R Z2485 u110 110) u128 128),Z3519⟩,⟨Z906,(R u37 (R u1 Z1677 1) 37),(R u120 Z2684 120),Z3742⟩,⟨(R u85 Z1073 85),(R u101 Z1934 101),(R u121 Z2933 121),Z3904⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4069,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1315,(R u46 Z2339 46),Z3318⟩,⟨(R Z722 u110 110),Z1543,(R Z2566 u58 58),Z3572⟩,⟨(R u27 Z944 27),Z1765,Z2771,Z3786⟩,⟨(R u85 Z1109 85),(R u101 Z1987 101),(R u121 Z2979 121),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3954,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1130 21),Z2011,(R u121 Z3036 121)⟩,⟨⟨Z373,Z4074,Z373,Z373⟩,Z1338,(R u46 Z2345 46),Z3327⟩,⟨(R u15 (R Z745 u11 11) 15),Z1553,Z2590,Z3579⟩,⟨Z959,(R u36 Z1774 36),(R u120 Z2792 120),Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3998,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1171 85),(R u57 (R u42 Z2070 42) 57),(R Z3101 u128 128)⟩,⟨⟨(R u12 Z462 12),Z4097,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R Z1445 u76 76) u91 91),(R u15 Z2395 15),Z3410⟩,⟨(R u12 Z794 12),(R u15 Z1573 15),Z2627,Z3652⟩,⟨(R Z1011 u28 28),(R u36 Z1837 36),(R u120 Z2839 120),Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4017,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1219,(R (R Z2196 u11 11) u59 59),Z3158⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4135,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1504,(R u46 Z2437 46),Z3498⟩,⟨(R u85 (R u65 Z873 65) 85),Z1638,(R u36 Z2657 36),Z3707⟩,⟨(R u21 Z1044 21),(R u101 Z1895 101),(R (R u120 Z2911 120) u128 128),Z3881⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4040,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u121 Z1268 121),(R u46 (R u37 Z2278 37) 46),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4156,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1529,Z2511,Z3545⟩,⟨Z924,(R u101 (R u65 Z1704 65) 101),Z2700,Z3761⟩,⟨(R u21 Z1079 21),(R Z1957 u110 110),(R u121 Z2938 121),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3959,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1140 21),(R u36 Z2024 36),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z404,Z4083,Z404,Z404⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u46 Z2349 46),Z3337⟩,⟨Z777,(R u27 Z1558 27),Z2594,Z3603⟩,⟨Z981,Z1791,Z2796,Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1188,(R u121 Z2102 121),Z3105⟩,⟨⟨(R u12 Z470 12),Z4101,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u21 Z1456 21),(R u15 Z2401 15),Z3436⟩,⟨Z817,(R (R Z1602 u79 79) u91 91),Z2641,Z3658⟩,⟨Z1016,(R (R u36 Z1843 36) u44 44),Z2849,Z3863⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1224 120),Z2205,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u44 44),Z4140,(R (R u12 (R Z587 u11 11) 12) u44 44),(R (R u12 (R Z587 u11 11) 12) u44 44)⟩,Z1512,Z2466,Z3508⟩,⟨Z896,(R Z1655 u128 128),(R u36 Z2667 36),Z3715⟩,⟨(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z3885⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4044,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1293,(R u101 Z2320 101),(R Z3258 u128 128)⟩,⟨⟨(R u46 Z681 46),Z4160,(R u46 Z681 46),(R u46 Z681 46)⟩,Z1536,Z2548,Z3551⟩,⟨Z929,(R u42 (R u36 Z1726 36) 42),(R u37 (R u21 Z2720 21) 37),Z3774⟩,⟨(R u21 Z1085 21),(R u37 Z1961 37),(R u121 Z2943 121),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1156 85),Z2046,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4087,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u15 Z2386 15),Z3380⟩,⟨(R u15 (R u12 Z783 12) 15),Z1562,Z2604,Z3616⟩,⟨Z990,(R Z1813 u100 100),Z2804,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4007,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1199,(R u46 (R u42 Z2124 42) 46),(R u57 Z3118 57)⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z4126,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,(R u85 Z1481 85),Z2413,Z3460⟩,⟨(R (R Z824 u76 76) u79 79),Z1614,Z2645,Z3665⟩,⟨Z1029,(R u37 Z1878 37),(R u120 Z2889 120),Z3872⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4028,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1228 120),Z2220,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z4145,(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,Z1516,(R (R Z2482 u110 110) u128 128),Z3514⟩,⟨Z901,Z1659,(R u120 Z2678 120),Z3721⟩,⟨(R u85 Z1066 85),(R u46 (R u37 Z1910 37) 46),(R u121 Z2930 121),Z3900⟩⟩,⟨⟨⟨Z293,Z4049,Z293,Z293⟩,(R (R Z1311 u28 28) u58 58),(R u46 Z2332 46),(R Z3262 u128 128)⟩,⟨⟨(R Z719 u110 110),Z4167,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1540,(R Z2562 u58 58),Z3568⟩,⟨Z936,Z1757,(R u101 (R u85 Z2746 85) 101),Z3782⟩,⟨(R u85 Z1106 85),(R u37 Z1972 37),(R u121 Z2974 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3989,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1167 85),(R u120 Z2053 120),Z3094⟩,⟨⟨(R u65 Z450 65),Z4091,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1438,Z2390,Z3395⟩,⟨(R u12 Z788 12),(R u15 Z1569 15),(R Z2616 u59 59),Z3644⟩,⟨Z996,(R u36 Z1825 36),(R Z2829 u56 56),Z3837⟩⟩,⟨⟨⟨Z88,Z4013,Z88,Z88⟩,(R u120 Z1215 120),(R (R Z2191 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨(R u42 Z479 42),Z4131,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u85 Z1493 85),Z2425,Z3488⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1631 u28 28) u64 64),(R u36 Z2650 36),Z3689⟩,⟨Z1038,(R u101 Z1890 101),(R (R u120 Z2907 120) u128 128),Z3876⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4033,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u57 Z1242 57),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3211⟩,⟨⟨Z651,Z4149,Z651,Z651⟩,Z1521,(R Z2486 u128 128),Z3521⟩,⟨Z908,(R u37 (R u1 Z1678 1) 37),(R u120 Z2686 120),Z3746⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1935 101),(R u121 Z2934 121),Z3905⟩⟩,⟨⟨⟨Z336,Z4070,Z336,Z336⟩,Z1325,(R u46 (R u42 Z2340 42) 46),Z3319⟩,⟨(R Z723 u110 110),Z1544,(R Z2567 u58 58),Z3574⟩,⟨(R u27 Z945 27),(R u36 Z1770 36),(R Z2776 u56 56),Z3787⟩,⟨(R u85 Z1111 85),(R u101 Z1995 101),(R u121 Z2981 121),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3955,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),(R u36 Z2016 36),(R u121 Z3037 121)⟩,⟨⟨Z375,Z4076,Z375,Z375⟩,Z1339,(R u46 (R u42 Z2346 42) 46),Z3328⟩,⟨(R u15 (R Z747 u11 11) 15),(R u27 Z1554 27),Z2591,Z3589⟩,⟨Z968,(R u36 Z1775 36),(R u120 Z2793 120),Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3999,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1180,(R u57 (R u42 Z2074 42) 57),Z3102⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4098,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,(R u21 Z1449 21),(R u15 Z2398 15),Z3432⟩,⟨(R u12 Z795 12),Z1583,Z2630,Z3653⟩,⟨(R Z1013 u28 28),(R (R u36 Z1839 36) u44 44),(R u120 Z2840 120),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4019,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1221 120),Z2197,(R u46 Z3166 46)⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z4136,(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,Z1506,(R u46 Z2439 46),Z3500⟩,⟨(R u85 (R u65 Z875 65) 85),Z1640,(R u36 Z2661 36),Z3708⟩,⟨(R u21 Z1050 21),(R u101 Z1896 101),(R u57 Z2923 57),Z3882⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4041,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u121 Z1271 121),(R u46 (R u37 Z2284 37) 46),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4157,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1530,(R u121 Z2516 121),Z3546⟩,⟨Z925,Z1712,(R u37 (R u21 Z2710 21) 37),Z3762⟩,⟨(R u21 Z1080 21),Z1958,(R u121 Z2939 121),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1142 21),(R u36 Z2029 36),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z405,Z4084,Z405,Z405⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u46 Z2353 46),Z3338⟩,⟨(R u15 (R u12 Z778 12) 15),(R u27 (R u15 Z1559 15) 27),Z2598,Z3613⟩,⟨(R Z983 u91 91),Z1808,Z2797,Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4003,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1190,(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨⟨(R u12 Z471 12),Z4102,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u21 Z1462 21),(R u15 Z2402 15),Z3437⟩,⟨Z818,(R (R Z1604 u79 79) u91 91),Z2642,Z3660⟩,⟨Z1017,(R (R u36 Z1844 36) u44 44),Z2850,Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4025,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1225,Z2217,Z3193⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),Z4141,(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44)⟩,Z1513,Z2468,Z3509⟩,⟨Z897,(R Z1656 u128 128),(R u120 Z2674 120),Z3716⟩,⟨(R u85 Z1061 85),Z1905,(R u57 Z2927 57),Z3886⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4045,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1296,(R u101 Z2322 101),(R Z3259 u128 128)⟩,⟨⟨(R u46 Z687 46),Z4161,(R u46 Z687 46),(R u46 Z687 46)⟩,Z1537,Z2551,Z3563⟩,⟨Z930,(R u42 (R u36 Z1727 36) 42),(R u101 (R u85 Z2736 85) 101),Z3775⟩,⟨(R u85 Z1103 85),(R u37 Z1962 37),(R u121 Z2944 121),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),(R u120 Z2047 120),Z3087⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1431,Z2387,Z3384⟩,⟨(R u15 (R u12 Z784 12) 15),(R u15 Z1563 15),Z2610,Z3618⟩,⟨Z992,(R Z1814 u100 100),Z2806,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1205 u56 56),(R u46 (R u42 Z2135 42) 46),Z3129⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4127,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,(R u85 Z1482 85),Z2414,Z3463⟩,⟨Z830,(R Z1627 u28 28),Z2646,Z3666⟩,⟨Z1030,(R u37 Z1882 37),(R u120 Z2892 120),Z3873⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4029,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1229,Z2221,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z618,Z4146,Z618,Z618⟩,Z1517,(R Z2483 u110 110),Z3515⟩,⟨Z903,(R u37 (R u1 Z1666 1) 37),(R u120 Z2680 120),Z3722⟩,⟨(R u85 Z1068 85),(R u46 (R u37 Z1913 37) 46),(R u121 Z2931 121),Z3901⟩⟩,⟨⟨⟨Z300,Z4065,Z300,Z300⟩,(R (R Z1312 u28 28) u58 58),(R u46 (R u42 Z2335 42) 46),Z3263⟩,⟨(R Z720 u110 110),Z1541,(R Z2563 u58 58),Z3569⟩,⟨(R u27 Z941 27),(R (R Z1760 u100 100) u106 106),Z2753,Z3783⟩,⟨(R u85 Z1107 85),(R u101 Z1985 101),(R u121 Z2976 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1168 85),(R u120 Z2057 120),Z3098⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,(R (R Z1441 u76 76) u91 91),(R u15 Z2391 15),Z3401⟩,⟨(R u12 Z789 12),(R u27 (R u15 Z1570 15) 27),(R Z2618 u59 59),Z3645⟩,⟨Z999,(R u36 Z1828 36),(R Z2830 u56 56),Z3840⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4014,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1216,(R (R (R Z2193 u11 11) u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨Z491,Z4132,Z491,Z491⟩,Z1500,(R Z2430 u79 79),Z3491⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1632 u28 28) u64 64),Z2651,Z3690⟩,⟨Z1039,(R u101 Z1891 101),(R u120 Z2908 120),Z3878⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4035,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u57 Z1245 57),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3227⟩,⟨⟨Z654,Z4151,Z654,Z654⟩,Z1524,(R (R Z2487 u110 110) u128 128),Z3522⟩,⟨Z920,(R u101 (R u65 Z1692 65) 101),Z2688,Z3756⟩,⟨Z1076,(R u101 Z1937 101),(R u121 Z2935 121),Z3908⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4071,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1335,(R u46 (R u42 Z2341 42) 46),Z3321⟩,⟨(R u15 Z727 15),Z1545,Z2580,Z3575⟩,⟨Z946,(R u36 Z1771 36),(R Z2777 u56 56),Z3789⟩,⟨(R u85 Z1112 85),(R u101 Z1996 101),(R u121 Z3026 121),Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
