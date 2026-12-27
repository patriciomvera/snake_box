import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2692197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335363) (lf 57349) (lf 57349)) (lf 127005338427527) (lf 62128917192721) (lf 2039929)) (node (node (lf 9731907717) (lf 14227955796) (lf 9731907717) (lf 9731907717)) (lf 11745419407) (lf 1794139) (lf 3522841)) (node (lf 47830433718291) (lf 12685107355) (lf 1153045214564941984) (lf 3539285)) (node (lf 105014166282391) (lf 13356277897) (lf 7584211047) (lf 3473789))) (node (node (node (lf 4630585349) (lf 16107462768) (lf 4630585349) (lf 4630585349)) (lf 101716168335525) (lf 15101206673) (lf 138004414546106)) (node (node (lf 87420906365063) (lf 136354475212896) (lf 87420906365063) (lf 87420906365063)) (lf 7583703081) (lf 6241869909) (lf 3457321)) (node (lf 1253401) (lf 4094042145) (lf 1603340847750348836) (lf 3490145)) (node (lf 6509830161) (lf 1794255) (lf 62129856946257) (lf 9664225296))) (node (node (node (lf 1543577607) (lf 1597620) (lf 1543577607) (lf 1543577607)) (lf 1417379) (lf 1744981) (lf 3187075)) (node (lf 1543675923) (lf 12148170899) (lf 6510338139) (lf 3506487)) (node (lf 828746454143238280) (lf 55531042086981) (lf 127008828350631) (lf 3539303)) (node (lf 811043) (lf 14027432077) (lf 9445818464107209818288) (lf 10201096216))) (node (node (node (lf 7305658333200028598407) (lf 15301640259) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 1761367) (lf 3178761)) (node (lf 117108257235091) (lf 20804157478) (lf 1004422578034032798) (lf 3227975)) (node (lf 14832328853) (lf 56630687948871) (lf 2056427) (lf 3359091)) (node (lf 6641602578041397330052) (lf 7449731087) (lf 2056419) (lf 1597598)))) (node (node (node (node (lf 1204357) (lf 14362001443) (lf 1204357) (lf 1204357)) (lf 1035923583015338118) (lf 16174948559) (lf 3080313)) (node (node (lf 92919001391241) (lf 123159664394326) (lf 92919001391241) (lf 92919001391241)) (lf 16040452239) (lf 12765570287955625000986) (lf 3211553)) (node (lf 5838659603) (lf 16845889723) (lf 1859683) (lf 3473751)) (node (lf 122606218043535) (lf 13289160840) (lf 7584210991) (lf 3383707))) (node (node (node (lf 78582687194285503361908741) (lf 11274838056) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 97318121808009) (lf 1728595) (lf 25502122044)) (node (node (lf 113811198828687) (lf 131956697071716) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 6241820749) (lf 3244331)) (node (lf 18143619751945) (lf 21475229728) (lf 1062975421309026468) (lf 3309923)) (node (lf 15100813471) (lf 1053962173398220994) (lf 1657386792662171696) (lf 123154966773776))) (node (node (node (lf 4764917767) (lf 15302295652) (lf 4764917767) (lf 4764917767)) (lf 1532079) (lf 1531274456545771540) (lf 3260675)) (node (lf 10403094675) (lf 99517816152213) (lf 6376087639) (lf 3350935)) (node (lf 155035032051730) (lf 14295867589) (lf 1108016365720846502) (lf 3211631)) (node (lf 1859747) (lf 15906611405) (lf 811059) (lf 123155503644696))) (node (node (node (lf 13745036271621) (lf 876611) (lf 13745036271621) (lf 13745036271621)) (lf 12684992653) (lf 1540282755446358038) (lf 3227925)) (node (lf 10268876933) (lf 101716973658265) (lf 1585320401457348688) (lf 3244363)) (node (lf 12684796045) (lf 14430101703) (lf 62129722662957) (lf 3408249)) (node (lf 25841275035655) (lf 16040730831) (lf 1859763) (lf 15302115428)))) (node (node (node (node (lf 1335431) (lf 15301640227) (lf 1335431) (lf 1335431)) (lf 26940786663433) (lf 132505178595473) (lf 141303956283577)) (node (node (lf 6198790635083801870468) (lf 15772336214) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695688745) (lf 14832853147) (lf 3309861)) (node (lf 118207768879251) (lf 499771) (lf 8634112179769926238370) (lf 3178845)) (node (lf 8191210140627843104918) (lf 745549) (lf 132507192058063) (lf 3506559))) (node (node (node (lf 13221568645) (lf 123156577386536) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 6107619411) (lf 3129454)) (node (node (lf 114908697043081) (lf 131956831289446) (lf 114908697043081) (lf 114908697043081)) (lf 132503030833297) (lf 14832853205) (lf 3178801)) (node (lf 1261025489527685128) (lf 581699) (lf 1892455) (lf 3457381)) (node (lf 10805780625) (lf 7315529805) (lf 141303419363505) (lf 15771762704))) (node (node (node (lf 10134560903) (lf 16107602032) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 121510330785989) (lf 3350935)) (node (lf 7748434236364146507923) (lf 134702322458773) (lf 123710025195679) (lf 3506497)) (node (lf 14698143899) (lf 14295801989) (lf 9076870067985174806694) (lf 3342703)) (node (lf 10773096719422698307588) (lf 1695823) (lf 2056437) (lf 15771828248))) (node (node (node (lf 84122371432583) (lf 16107044931) (lf 84122371432583) (lf 84122371432583)) (lf 3288719399) (lf 122609976631495) (lf 3211543)) (node (lf 117108257235077) (lf 101716906541208) (lf 1585320401323032608) (lf 3178833)) (node (lf 846764701211852940) (lf 14430036103) (lf 7315693613) (lf 3506553)) (node (lf 56627600613383) (lf 16040845519) (lf 16712114389) (lf 16107421808)))) (node (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333088032240467976) (lf 132506252353741) (lf 136905708437688)) (node (node (lf 11610988677) (lf 126458870415456) (lf 11610988677) (lf 11610988677)) (lf 62125695672361) (lf 9224371956933029675162) (lf 3326247)) (node (lf 118208171532435) (lf 103916332548268) (lf 59930162274341) (lf 3375457)) (node (lf 1318945) (lf 1695949) (lf 1080995317913796814) (lf 9663963152))) (node (node (node (lf 13221666949) (lf 15771959336) (lf 13221666949) (lf 13221666949)) (lf 483375) (lf 14295916691) (lf 17249009904)) (node (node (lf 7674566190327676371080) (lf 16643981419) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 14832804045) (lf 3359031)) (node (lf 101715094462601) (lf 1630403) (lf 1612349146651181094) (lf 3408231)) (node (lf 1335331) (lf 7315628109) (lf 141303419117745) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 1098999269653364884) (lf 3514795)) (node (lf 1243006692703223812) (lf 9002839869819446395028) (lf 122610245099679) (lf 3227973)) (node (lf 120407194820755) (lf 125907840311429) (lf 876643) (lf 3457393)) (node (lf 125906229469349) (lf 6375989319) (lf 2056439) (lf 1335454))) (node (node (node (lf 10268778631) (lf 117661971955796) (lf 10268778631) (lf 10268778631)) (lf 12819243183) (lf 1108007568553951382) (lf 3408153)) (node (lf 14295670933) (lf 4094124083) (lf 141302345474257) (lf 3391829)) (node (lf 990895282450497676) (lf 127007486173319) (lf 130307497500845) (lf 3375485)) (node (lf 88859811084653856798556166) (lf 62128917192783) (lf 16443416757) (lf 1474595))))) (node (node (node (node (node (lf 155655) (lf 1597603) (lf 155655) (lf 155655)) (lf 783718705347707014) (lf 12396644407632502292496) (lf 3080313)) (node (node (lf 92919001325701) (lf 15772319828) (lf 92919001325701) (lf 92919001325701)) (lf 16040452263) (lf 6376104027) (lf 3195163)) (node (lf 1677910023) (lf 16845873339) (lf 9445746397716005126304) (lf 3359063)) (node (lf 105014032031895) (lf 13960265924) (lf 62129856897103) (lf 3506557))) (node (node (node (lf 2483200005) (lf 16643981347) (lf 2483200005) (lf 2483200005)) (lf 101716705222823) (lf 16174948497) (lf 7315628093)) (node (node (lf 96217938927759) (lf 126459138850916) (lf 96217938927759) (lf 96217938927759)) (lf 7583703057) (lf 53332555767885) (lf 3522857)) (node (lf 18143619768341) (lf 21475328048) (lf 134706081079493) (lf 3514795)) (node (lf 1297089471455625232) (lf 1925327) (lf 62129856946225) (lf 13087408144))) (node (node (node (lf 2617319431) (lf 14228553812) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 46734814781461) (lf 3195139)) (node (lf 3422724115) (lf 12550824083) (lf 53332690001999) (lf 3522871)) (node (lf 828750302635278472) (lf 55531042021381) (lf 131407143297191) (lf 3178861)) (node (lf 1351843) (lf 14832738501) (lf 1153054011731607728) (lf 13087473688))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 52232641470535) (lf 3227913)) (node (lf 12147925139) (lf 20804157462) (lf 1843297) (lf 3342663)) (node (lf 12684845197) (lf 56630687883271) (lf 1941613) (lf 3391859)) (node (lf 8412490009117514285188) (lf 100949364644900102929432590) (lf 2056403) (lf 14228373588)))) (node (node (node (node (lf 1335429) (lf 14362632278) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 14027448465) (lf 3080313)) (node (node (lf 10268844169) (lf 125358687682646) (lf 10268844169) (lf 10268844169)) (lf 8781505959783715618958) (lf 14967087323) (lf 3326241)) (node (lf 5838659591) (lf 12550824091) (lf 6913040483) (lf 3490135)) (node (lf 122608365592727) (lf 13960265864) (lf 7449927759) (lf 3408255))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (lf 101716705222793) (lf 5839167571) (lf 208914457788476)) (node (node (lf 927837190414786694) (lf 136354743648356) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030849681) (lf 12839366271999406669900) (lf 3260715)) (node (lf 10330320810210796666888) (lf 175925887369248) (lf 1099004218327990436) (lf 3375461)) (node (lf 88521357598865) (lf 1679437) (lf 1657386792661942320) (lf 125353990062096))) (node (node (node (lf 4765048839) (lf 15436513382) (lf 4765048839) (lf 4765048839)) (lf 1925295) (lf 1531270608053633044) (lf 3293443)) (node (lf 10403111059) (lf 103916265447589) (lf 6376054863) (lf 3375425)) (node (lf 155037179535378) (lf 15369609413) (lf 1071983720075411622) (lf 3244399)) (node (lf 1351717) (lf 14832738445) (lf 679987) (lf 125354526933016))) (node (node (node (lf 22541666164741) (lf 1925187) (lf 22541666164741) (lf 22541666164741)) (lf 15906349229) (lf 1540278906820018198) (lf 3277077)) (node (lf 12147957909) (lf 136901614280873) (lf 1585320401457348640) (lf 3293515)) (node (lf 14832279693) (lf 15503843527) (lf 7584194637) (lf 3424633)) (node (lf 56628003282983) (lf 14966972615) (lf 1728691) (lf 15436333158)))) (node (node (node (node (lf 1597575) (lf 15302156388) (lf 1597575) (lf 1597575)) (lf 26940786647049) (lf 15101206733) (lf 140754200477940)) (node (node (lf 9731940485) (lf 131955757547606) (lf 9731940485) (lf 9731940485)) (lf 3288719377) (lf 14967070931) (lf 3326245)) (node (lf 87421443301511) (lf 499757) (lf 1876069) (lf 3211615)) (node (lf 8191210140627843104910) (lf 647235) (lf 132507192058031) (lf 3539327))) (node (node (node (lf 11074117765) (lf 125355600674856) (lf 11074117765) (lf 11074117765)) (lf 828755251310133384) (lf 5839151123) (lf 3129438)) (node (node (lf 97317584773257) (lf 136354877866086) (lf 97317584773257) (lf 97317584773257)) (lf 132503030800529) (lf 123709890928845) (lf 3211569)) (node (lf 1261025489527668744) (lf 680003) (lf 61029808365639) (lf 3506533)) (node (lf 15100813465) (lf 5436448781) (lf 132507191877809) (lf 131951059927056))) (node (node (node (lf 11208302727) (lf 16644472952) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 121510330671253) (lf 3416479)) (node (lf 1220629) (lf 6936804533563976614036) (lf 123710025162959) (lf 3522881)) (node (lf 14698111123) (lf 15369543813) (lf 1925227) (lf 3375473)) (node (lf 10773348923200854310916) (lf 5436465223) (lf 2007267) (lf 131951596797976))) (node (node (node (lf 92918464454791) (lf 16107724912) (lf 92918464454791) (lf 92918464454791)) (lf 7449485359) (lf 122609976533143) (lf 3227927)) (node (lf 117110136316053) (lf 136351858458792) (lf 141302345490653) (lf 3211601)) (node (lf 990879889287708812) (lf 15503777927) (lf 110016382146554406048989228) (lf 3539321)) (node (lf 3154436103) (lf 14966972559) (lf 16712114357) (lf 16644292728)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 1333091880732508168) (lf 123709085556881) (lf 140754200477880)) (node (node (lf 13758472325) (lf 15033262176) (lf 13758472325) (lf 13758472325)) (lf 3288702993) (lf 1810525) (lf 3375401)) (node (lf 118208171532423) (lf 12819316910) (lf 1603340847750594628) (lf 3408225)) (node (lf 2214797329) (lf 1679555) (lf 1080995317913600174) (lf 10939924496))) (node (node (node (lf 13221798021) (lf 131952670539816) (lf 13221798021) (lf 13221798021)) (lf 876591) (lf 14698602707) (lf 17249009888)) (node (node (lf 7674638256168252850316) (lf 16644923512) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 483379) (lf 1008927827197329612) (lf 3408183)) (node (lf 6789122479188201341064) (lf 1728707) (lf 1612345298024710182) (lf 3424615)) (node (lf 303139) (lf 14027432133) (lf 1153054011731837136) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 1098995421161226388) (lf 3547567)) (node (lf 1243039678052057092) (lf 9002857884217955877012) (lf 122609976598687) (lf 3293509)) (node (lf 981886983952621714) (lf 125908377182341) (lf 1941739) (lf 3482023)) (node (lf 125905424130181) (lf 7449731143) (lf 2023651) (lf 11275583528))) (node (node (node (lf 11342520455) (lf 123159530176596) (lf 11342520455) (lf 11342520455)) (lf 11879702671) (lf 1108003719927611542) (lf 3424537)) (node (lf 117110136283269) (lf 1414163272303001626) (lf 141302345474209) (lf 3424597)) (node (lf 990895282853150860) (lf 127008023044231) (lf 1080994218401956012) (lf 3391869)) (node (lf 96218610196615) (lf 53331750412305) (lf 16712130791) (lf 1474723))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583082487970) (lf 12396716465226540220432) (lf 3080313)) (node (node (lf 10268778629) (lf 131955623329876) (lf 10268778629) (lf 10268778629)) (lf 12819226767) (lf 6241869907) (lf 3293467)) (node (lf 47830433718279) (lf 12819325107) (lf 1153045214564843680) (lf 3408215)) (node (lf 105014032031887) (lf 114362498449544) (lf 62129856897071) (lf 3539325))) (node (node (node (lf 4630683653) (lf 16644333688) (lf 4630683653) (lf 4630683653)) (lf 97318121824393) (lf 132506252353681) (lf 25502253148)) (node (node (lf 113810124972175) (lf 15301697636) (lf 113810124972175) (lf 113810124972175)) (lf 91882494582086001678942224) (lf 6510321749) (lf 3162411)) (node (lf 13745439023113) (lf 21475328032) (lf 1099008066820260036) (lf 3539297)) (node (lf 10805829785) (lf 1794243) (lf 62129856716849) (lf 116557896908816))) (node (node (node (lf 4764803079) (lf 14362771542) (lf 4764803079) (lf 4764803079)) (lf 1925293) (lf 51132995510293) (lf 3227907)) (node (lf 1812127763) (lf 837768498751226002) (lf 6510338135) (lf 3359035)) (node (lf 828750302635262088) (lf 11953868503918561476612) (lf 135805189808295) (lf 3309933)) (node (lf 1368227) (lf 15906480325) (lf 1153054011597390000) (lf 116558433779736))) (node (node (node (lf 13745036271623) (lf 15435874371) (lf 13745036271623) (lf 13745036271623)) (lf 11611185293) (lf 52232641372183) (lf 3326217)) (node (lf 14295408787) (lf 170427658059798) (lf 53332690051153) (lf 3162443)) (node (lf 14832328845) (lf 12027664488512300269574) (lf 7584194661) (lf 3252619)) (node (lf 1368103) (lf 14027448519) (lf 2056371) (lf 14362591318)))) (node (node (node (node (lf 1597573) (lf 15033172003) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 132506252353743) (lf 3080313)) (node (node (lf 11342585993) (lf 126458199326806) (lf 11342585993) (lf 11342585993)) (lf 1450033) (lf 14832853203) (lf 3178789)) (node (lf 10256777027746147745798) (lf 9224227824150620029082) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 7010483411371519295630) (lf 13960249480) (lf 7449927727) (lf 3441023))) (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 6107603027) (lf 208914457788476)) (node (node (lf 1187857) (lf 15435915366) (lf 1187857) (lf 1187857)) (lf 97318390276241) (lf 123709890978005) (lf 3309867)) (node (lf 1261025489527685140) (lf 1597507) (lf 9003074083391570215076) (lf 3391845)) (node (lf 123705863954585) (lf 5436448837) (lf 1657386792527724592) (lf 126453501706256))) (node (node (node (lf 79187223900077411688054791) (lf 1474667) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1925307) (lf 12544200348022960848916) (lf 3318163)) (node (lf 12013723795) (lf 101716973625493) (lf 12913153249393756520526) (lf 3408193)) (node (lf 10671579283) (lf 13758931077) (lf 1108012517094375590) (lf 3285391)) (node (lf 55528357437477) (lf 15906480269) (lf 203416228479026) (lf 126454038577176))) (node (node (node (lf 22541666230281) (lf 1597547) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 1540282755446259734) (lf 3293461)) (node (lf 14295441557) (lf 136901614280857) (lf 12986944728738600452128) (lf 3342667)) (node (lf 14832607381) (lf 13893165191) (lf 7584194605) (lf 3449251)) (node (lf 2751782919) (lf 16040714439) (lf 9224480056518695862450) (lf 1294443)))) (node (node (node (node (lf 1335443) (lf 15435874339) (lf 1335443) (lf 1335443)) (lf 10920688686960707141640) (lf 16174948557) (lf 1153058410315284664)) (node (node (lf 11611021453) (lf 136353804124246) (lf 11611021453) (lf 11611021453)) (lf 7583703087) (lf 16846151899) (lf 3211559)) (node (lf 118208171548823) (lf 12685107381) (lf 59930162520133) (lf 3318163)) (node (lf 8191210140627843072142) (lf 745539) (lf 132507191861423) (lf 83572547584016))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 828759099802173576) (lf 14430150867) (lf 25636487262)) (node (node (lf 114910844690577) (lf 16107044971) (lf 114910844690577) (lf 114910844690577)) (lf 797232803100295312) (lf 15101305045) (lf 3309873)) (node (lf 101715094462613) (lf 811075) (lf 61029808136231) (lf 3539301)) (node (lf 15100813457) (lf 6241755205) (lf 141303419347153) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 1098999269653364932) (lf 3449251)) (node (lf 46730922074131) (lf 9002857885867424759972) (lf 123710025162911) (lf 3547567)) (node (lf 14698373275) (lf 125908377247941) (lf 893035) (lf 3408241)) (node (lf 99517413531813) (lf 6376005711) (lf 2007251) (lf 136349643374616))) (node (node (node (lf 9731907719) (lf 16643981379) (lf 9731907719) (lf 9731907719)) (lf 7449468967) (lf 1108007568553951430) (lf 3326231)) (node (lf 12147925125) (lf 136351858360472) (lf 141302345490641) (lf 3293521)) (node (lf 990895282853200020) (lf 127008023109831) (lf 132507057823949) (lf 3187075)) (node (lf 6912598055) (lf 8781650092566125265038) (lf 16443547861) (lf 11274616867)))) (node (node (node (node (lf 1409359877) (lf 1925283) (lf 1409359877) (lf 1409359877)) (lf 1333091880732491784) (lf 132505178579089) (lf 140754200461496)) (node (node (lf 13758734477) (lf 15772418144) (lf 13758734477) (lf 13758734477)) (lf 7583703085) (lf 53332555817045) (lf 3408169)) (node (lf 711652314142883974) (lf 12819316894) (lf 1603340847750594596) (lf 3440993)) (node (lf 53328528744465) (lf 1794253) (lf 1076488969238724782) (lf 92368640737296))) (node (node (node (lf 7231862348606289805445) (lf 136350717116456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380318609442) (lf 14430134419) (lf 17248944352)) (node (node (lf 7674638256168252850312) (lf 136355548954736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 417811) (lf 1826911) (lf 3424567)) (node (lf 720660063086346376) (lf 1859779) (lf 1612349146650951718) (lf 3457383)) (node (lf 319523) (lf 14832771277) (lf 1153054011731837104) (lf 92369177608216))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 9003002017000365523092) (lf 3358983)) (node (lf 10268876947) (lf 9002857885867424645268) (lf 1008928926708973774) (lf 3162439)) (node (lf 14832378011) (lf 8412670172895966150788) (lf 1958123) (lf 3506545)) (node (lf 125906229502117) (lf 7449862223) (lf 2023635) (lf 1474718))) (node (node (node (lf 84122371432581) (lf 125358553464916) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 1108007568553853078) (lf 3473689)) (node (lf 1237015) (lf 12819341499) (lf 1153045214564942032) (lf 3473749)) (node (lf 88521357615247) (lf 8486466157489704943750) (lf 1067481769849749676) (lf 3416479)) (node (lf 127005338443943) (lf 62128917192781) (lf 16712130775) (lf 548899))))) (node (node (node (node (node (lf 1106053) (lf 14228414548) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 15101206735) (lf 3080313)) (node (node (lf 11342520453) (lf 136353669906516) (lf 11342520453) (lf 11342520453)) (lf 16040583343) (lf 6376087635) (lf 3326235)) (node (lf 5838675991) (lf 12819325083) (lf 1153045214430625952) (lf 3424599)) (node (lf 105014031999119) (lf 114362498449544) (lf 7584211023) (lf 3359103))) (node (node (node (lf 4630814725) (lf 12080971816) (lf 4630814725) (lf 4630814725)) (lf 101716168335497) (lf 8855446076609906966672) (lf 25502253116)) (node (node (lf 113810124955783) (lf 15772450916) (lf 113810124955783) (lf 113810124955783)) (lf 97318524493969) (lf 6510321741) (lf 3195179)) (node (lf 18143619768329) (lf 175925887369248) (lf 1099008066820260004) (lf 3228003)) (node (lf 10805829777) (lf 1925339) (lf 1657386792662171728) (lf 117657408552976))) (node (node (node (lf 2617434119) (lf 15033860192) (lf 2617434119) (lf 2617434119)) (lf 1433763) (lf 1531274456545771588) (lf 3252619)) (node (lf 10134659219) (lf 101716973740197) (lf 6510338127) (lf 3391803)) (node (lf 1269787) (lf 11953940561512599404548) (lf 1108016365720846534) (lf 3342701)) (node (lf 1466531) (lf 13758931085) (lf 811091) (lf 117657945423896))) (node (node (node (lf 22541666164743) (lf 15436636262) (lf 22541666164743) (lf 22541666164743)) (lf 15906218149) (lf 1540282755446358086) (lf 3178773)) (node (lf 117110136283283) (lf 20804059158) (lf 53332690051105) (lf 3195211)) (node (lf 14832607393) (lf 12027736546106338197510) (lf 62129722662989) (lf 3375481)) (node (lf 3154452519) (lf 14966989007) (lf 1859795) (lf 15033679968)))) (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 123709085573265) (lf 141303956299961)) (node (node (lf 11342651529) (lf 14362173526) (lf 11342651529) (lf 11342651529)) (lf 3288719401) (lf 16846135515) (lf 3227941)) (node (lf 87421443301523) (lf 1548349) (lf 15504023779) (lf 3391835)) (node (lf 8191075032088930599054) (lf 647245) (lf 110620845065368920025317422) (lf 3473791))) (node (node (node (lf 11074084997) (lf 117659019165736) (lf 11074084997) (lf 11074084997)) (lf 828759099802173604) (lf 5704933395) (lf 25636487262)) (node (node (lf 44533509398537) (lf 15772467302) (lf 44533509398537) (lf 44533509398537)) (lf 132503030833321) (lf 15101305051) (lf 3326251)) (node (lf 1261021641035644936) (lf 565315) (lf 1099008066820014244) (lf 3424613)) (node (lf 123705863954577) (lf 6241787981) (lf 141303419363537) (lf 9664552976))) (node (node (node (lf 9597689991) (lf 1925300) (lf 9597689991) (lf 9597689991)) (lf 1053944579064430754) (lf 1531274456545656852) (lf 3326211)) (node (lf 12013756563) (lf 134702859460773) (lf 123710025195735) (lf 3440961)) (node (lf 12550660251) (lf 15369674949) (lf 1108016365720617126) (lf 3309935)) (node (lf 55528088969221) (lf 8707854109071898083468) (lf 2023669) (lf 10201423896))) (node (node (node (lf 9740061023700435124228) (lf 1925315) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1433647) (lf 12617996332616565440534) (lf 3326229)) (node (lf 99516071190661) (lf 136901614182553) (lf 1585320401457250336) (lf 3359055)) (node (lf 14832607373) (lf 15503909063) (lf 7315693645) (lf 3473785)) (node (lf 6912548903) (lf 13893165199) (lf 16712114405) (lf 1925278)))) (node (node (node (node (lf 1597587) (lf 15436374118) (lf 1597587) (lf 1597587)) (lf 1333091880732508196) (lf 14027432081) (lf 1153058410315284664)) (node (node (lf 13758505101) (lf 125359358771296) (lf 13758505101) (lf 13758505101)) (lf 3288703017) (lf 14967070875) (lf 3227943)) (node (lf 118207768879239) (lf 12685058221) (lf 59930162520101) (lf 3342687)) (node (lf 8191210140077751713934) (lf 12175328519692063703106) (lf 131407143362735) (lf 10604380176))) (node (node (node (lf 11074183301) (lf 11275165736) (lf 11074183301) (lf 11074183301)) (lf 828759099802157192) (lf 14698586323) (lf 141303956250849)) (node (node (lf 6493974569610265067656) (lf 16108052592) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1080961229026328744) (lf 15101305037) (lf 3326257)) (node (lf 101715631349911) (lf 1614019) (lf 1612349146651181126) (lf 3359079)) (node (lf 123705863905425) (lf 7315497029) (lf 141303419347121) (lf 10604445720))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 990909030104334484) (lf 3457285)) (node (lf 46730922074117) (lf 9002857885867424759956) (lf 123710025097375) (lf 3178821)) (node (lf 102815008776339) (lf 117111747289221) (lf 909419) (lf 3441009)) (node (lf 99517145063557) (lf 7449747535) (lf 2007219) (lf 1294371))) (node (node (node (lf 92919001325703) (lf 16644595832) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 999917328870719638) (lf 3375385)) (node (lf 14295408773) (lf 1531963) (lf 141302345490593) (lf 3375445)) (node (lf 990895282853200012) (lf 118211393151111) (lf 132507057823917) (lf 3219847)) (node (lf 6912532487) (lf 1712209) (lf 16443547829) (lf 11275624488)))) (node (node (node (node (lf 2483101701) (lf 16107044899) (lf 2483101701) (lf 2483101701)) (lf 97318121824421) (lf 16175079633) (lf 16846119099)) (node (node (lf 918828891648401540) (lf 131956428636256) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288670225) (lf 6510321755) (lf 3424553)) (node (lf 963853893275631750) (lf 12819218590) (lf 1603336999258325028) (lf 3473761)) (node (lf 6509830169) (lf 1695939) (lf 1974385) (lf 12080775184))) (node (node (node (lf 1105927) (lf 1474627) (lf 1105927) (lf 1105927)) (lf 1433773) (lf 14698569875) (lf 3162371)) (node (lf 7674638256168252833928) (lf 12550840499) (lf 53332690034775) (lf 3473719)) (node (lf 828750302635278484) (lf 1613893) (lf 13208364209366475784230) (lf 3506535)) (node (lf 417827) (lf 15906513101) (lf 1085498367919390896) (lf 12080840728))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 1098999269653250196) (lf 3383707)) (node (lf 99516071190675) (lf 3422871575) (lf 1008928926708908190) (lf 3211591)) (node (lf 12684845205) (lf 1630279) (lf 1925347) (lf 3539313)) (node (lf 125906229436549) (lf 6375989263) (lf 2023603) (lf 1294403))) (node (node (node (lf 92918464454789) (lf 126458065109076) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 9076798001593970114710) (lf 3490073)) (node (lf 1677910035) (lf 12685107379) (lf 1013431976714698912) (lf 3490133)) (node (lf 122606352326811) (lf 14027382981) (lf 1957999) (lf 3441021)) (node (lf 127004935774343) (lf 53331750395921) (lf 16577781975) (lf 1597475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22fe33d876d0e39 0xb4e16985d705b9 0x11a216ec0f503ae 0x9940b845d78856) (w 0x1741fa48c184c6 0x9f40ad84d7032a 0x1cb2461c24904f2 0x231e3aa88c58efa)) (q (w 0x23262fb85f906b9 0x1ae2465c7890e05 0x233e33b88cd8f12 0x1c6c468c77d0ef5) (w 0x12469c4eb0c4a 0x14ba46ac06700d6 0x4b2294c5290ba6 0x1604318452f820e))) (q (q (w 0x5ec180815a91af 0x232c33b48d982e6 0x23763c6863291b7 0x238638388df8caa) (w 0x238e26b84d10751 0x62472c5cb08d1 0x115422c803901ca 0x117c2ea845691cf)) (q (w 0x117e2f1845888af 0x1122474c2c30635 0x1e243c348eb8856 0x5c2477c77911db) (w 0x62478c14d01c6 0x11f2479c10f0226 0xda423bc4770bba 0xd4422d447d89a6)))) (q (q (q (w 0x1d5247bc0fb11eb 0xbac30c48f991a2 0x23f60d6814291f7 0x1d9a47fc50b0a6d) (w 0x240630387870f12 0x1822481c0f308b1 0x1c74482c6550ed6 0x24263be86cc920f)) (q (w 0x186e30e85cf0c35 0x1c6230ec7770dcd 0x1732485c7870f12 0x184a3b0c65f0ec2) (w 0xbb441e490d8be2 0x1e1c319490f85d2 0x244e36589118cbe 0x1c2248ac37100c1))) (q (q (w 0x1be2384c73d0eb6 0x246638d89178efa 0x1c8248dc36f0a99 0x247636887218e46) (w 0x1bea48fc36f08f5 0x19643c849218eda 0x24961a484549247 0x1be432987690c11)) (q (w 0x10ac494c44b124f 0x209c17788529257 0x17e4481490f921e 0x764453824e9207) (w 0x11da496c1c303aa 0xbac30d492f86e2 0x24ce0ff80609263 0x1b3a49ac7890d95))))) (q (q (q (q (w 0x24e61948937920a 0x1a0a49dc41f0715 0x1b2c19446838eee 0x18c449ec7870cbe) (w 0x25063c48778927f 0xb844a1c8cd0d95 0x3ac3ee49458652 0x13142764947834a)) (q (w 0x25262ef82d689db 0x115a338c6710219 0x6940c7494b8692 0x253e20f8506929b) (w 0x221a4a8c7890ea5 0x1baa4a9c85301e6 0x8f41cb86ad0e2a 0x185e2fe861692ab))) (q (q (w 0x255e07382c105ad 0x621f0c3e10c5d 0x1944357495986e2 0x10d422c46af847a) (w 0x25760d287dc92b7 0x257e41782e91089 0x210a339c7650ce5 0x18d24b0c0eb01da)) (q (w 0x12e41d449638b02 0xeec1c549658962 0x194433a49678712 0x50c4a381408ceb) (w 0x209443b8018928f 0x1cc43ad86fc90ef 0x25a628f844b0dfb 0x1e1a4b5c37108f5)))) (q (q (q (w 0x24f431a4935926a 0x1bfe39186fe92db 0x1f9a4acc33912b1 0x8ca4b7c1b3034a) (w 0x1daa4b8c1c3038a 0x25d636789738eda 0x24ba4bbc9170ed1 0x135423b4979899e)) (q (w 0x25f63c4873692f7 0x624bfc4d50fb5 0x1ab411e498181ba 0x1e1e4a887869307) (w 0x18c24a8c4910a01 0xfb42ce49858f0e 0x26261e285ba930f 0x12624c5c1a90f6d))) (q (q (w 0x235a0a9c43f02a6 0x1f8400c493d927a 0x45c08887e18fb2 0x23cc3f2498d822a) (w 0x23ce4c6880b10b6 0x1dfa473c96511cd 0x123c2f649658eda 0xd2407b8456931f)) (q (w 0x10e41d480190972 0x252a4c8c8e7086e 0x10dc1d489938972 0x26060748980932b) (w 0x21124cbc08b0279 0x158c31349998be6 0x92424a86209337 0x23bc31344958496)))))) (q (q (q (q (q (w 0x267646687788c43 0x267e3e282ed1085 0x1dea4d0c4bd0c65 0x3a40a249099212) (w 0x1a7c3b686ce9347 0x269e1e2857a934b 0x17b24d4c34f0a55 0x3e44ca49ab8c3e)) (q (w 0x131423348e791ce 0x26b632f8703132b 0x239e2f881c511cd 0x26be1cb861d0e91) (w 0x237c35e49b18b1e 0x26ce26288df85c2 0x1e34383c76d0e0d 0x26de31989b588ce))) (q (q (w 0x26e626289b30b96 0x1e3435ec76d0d79 0x26f63b286449377 0x15ea4dfc0050d52) (w 0x2706292852b04ce 0x1ba234fc76d0d3d 0x26f61cb8005137a 0x1bda4e1c7650dd1)) (q (w 0x54424c49c5935a 0x27262e482e0938f 0xc6a4e5c1a70f6d 0xc1e0ca818f060e) (w 0x342327c6510c9d 0x16dc4d346518582 0x149c11b852b04c2 0x146a4d3c2eb03b2)))) (q (q (q (w 0x1be439684470b8e 0x1c84274472d8ca6 0x273e391870a939b 0x2041c649d18d82) (w 0x7941af89b893a7 0x26da4eac36f0f8e 0x10ac4db49d7898a 0x27662fd8612936f)) (q (w 0x276e275891d0649 0x16ea4eec42b08cd 0xca2130c5c304c2 0x9842be49df8542) (w 0x88c10142618b76 0x242431349e184ee 0x80c175884493c7 0x274417249e5838a))) (q (q (w 0x279e2b6862693a3 0x210a4f4c5a30c4d 0x196c34049eb85d6 0x17c44f582f08d03) (w 0x21e24f5c9d90be6 0x100427749ed86de 0x17c42f9884293df 0x27ae4f585fb0c2a)) (q (w 0x27924f8c19f0651 0xd7c30d89b906de 0x27960fe805f03ca 0x113c4f9c9210efd) (w 0x14ac2b1833f0c4a 0x191400249f58a4e 0x17bc29249f78c8e 0x158c2b2888b13f3))))) (q (q (q (q (w 0x10ac4e2844893f7 0x170c1df857c938b 0x146410c49fd8b7a 0x111c27586250252) (w 0x1a6c37b87190ef2 0x27144ca87030cbe 0xdbc422842b098a 0x17cc2f788271092)) (q (w 0x4a625281e506be 0x277a28cc9fb1125 0x4a43094703833e 0x27542fd89eb13ca) (w 0x271607e82e68253 0x16fa4f2c43b1355 0x18941fb89eb8ac6 0x1c6c3bf89fb89e2))) (q (q (w 0x1be437d86530caa 0x1de44fd46fb894a 0x18924fdc4a50e32 0xa3419449ff876e) (w 0x27ee36589fb1403 0x1a8a501c0d3089d 0x196c36146a38cb6 0x62361c2e10cb7)) (q (w 0x281616b82dd0582 0x18924dfc9bf0479 0x1aa411e4a078ac6 0x18944f984489413) (w 0x1ba637483969417 0x283618b8315049d 0x18b2502c2eb140a 0x1dec3144a0f9212)))) (q (q (q (w 0x1d62509c6531423 0x98c16b47598eb6 0x33e06782c4942b 0x1c62162c28d1289) (w 0x67c2778a179222 0x286e36783289433 0x287609988bf09e1 0x287e17388cf0261)) (q (w 0x12510c9170cf1 0xb9a31fc6410c7e 0x11ac38586590d82 0x1d6c3504641820e) (w 0x14bc46d846a8cb3 0x18ba350c42b020e 0x2652491c70b1246 0x27442354a238856))) (q (q (w 0x26de26289b693a3 0x7941af89b91331 0x1124510812c944b 0x28a61af89b6944f) (w 0x18f417088cd13f5 0x23ea4fdc19f09c6 0x21145128a2b8bf6 0x277a516c36f1452)) (q (w 0x1bec32988930d9a 0x12942e584490df2 0x20bc13b89fb033e 0x7940e28a2d0406) (w 0x4a4514854300be 0x80a094c9d506de 0x1b3237dc1c5140a 0x111a4efc3251426))))))) (q (q (q (q (q (q (w 0xe5c28c842d067e 0x21642b183b10b7e 0xf7c31283f7111e 0x1c7402684eb09e2) (w 0x19ec32f86550cba 0x1408181310cee 0x193432286eb11aa 0x8f435486ad0c8e)) (q (w 0x1dec50883130622 0x202442c84a50df2 0x4c2026c19f111e 0x235400283df8206) (w 0x8f435486470c8a 0x1b3419283130622 0x67c02686530cf2 0x9bc13b81fd105e))) (q (q (w 0x34c06a80d70df6 0x223c44888450252 0x289451488591012 0x17c0f2835f0672) (w 0xdbc4ea85410a86 0x4a63b6867a809b 0x211228cc12d0d9e 0x7144f045439372)) (q (w 0xd7c4dc89ec8c8b 0x1162026c04d03ca 0x236c09846478936 0x19561fb838c8c9b) (w 0x239a2d2c5a509dd 0x197602f833906d6 0x14aa32fc5f31455 0x172c235467b86b6)))) (q (q (q (w 0x80c125865c8d53 0x197602f81c50cbe 0x132356c4c509d5 0x1dec312465d8cba) (w 0x1be62b286538ca6 0x264237dc5ef0a4d 0x17c402f81c50672 0x23560a681748ef7)) (q (w 0x20ba46dc28d13d5 0x213c3bd48e7898a 0x1ab638c86ac8ef7 0x1341b5865d0ef5) (w 0xca448e84f0809b 0x150e17685428cbb 0x18623bdc07d0171 0x1e2434d491d8be2))) (q (q (w 0x5d235cc6b90d37 0xbbc30d499182a2 0x26040d2813e93ab 0x2786064818e9303) (w 0x18924c0c1151301 0x6940ca49ed8aca 0x2816177891c93f7 0x1862508c43508f1)) (q (w 0x12542f64a2585de 0x6340ca80cf08e2 0x1c4a067c249022a 0x1dea238c3970c3a) (w 0xc0418c44958126 0xc6604781448603 0x17cc30c461d85de 0x33a515c2ed0ef7))))) (q (q (q (q (w 0xa0413f87dd034a 0x71417786110406 0x26043ee40cf80be 0x17c19c81c5019e) (w 0x1342a085fb1456 0xd7c0f28542819f 0x27b22a0c0cf009a 0x28a442145438f06)) (q (w 0x17ec2a0891d1303 0x18f2067c0cf108a 0x28ac06745418b3e 0x16a2067c04d0bf6) (w 0xa44514c62f0f0e 0x267c30d42918b12 0x2662516c90d0242 0xd7c30989b706de))) (q (q (w 0x17ec02680cf145a 0xca44a182e6809b 0x250e26a84fe819f 0x266629583c50a4d) (w 0xcaa516c33f08ad 0x10d422d45198a32 0x28c60d2861c945f 0x14da4c2c9850b51)) (q (w 0x2f2519c46b0b8e 0x1db43c64a358146 0x17ec287854c946f 0x28ee4b2872e9473) (w 0x11d251ec4d308e9 0x1cfa51fc43b099e 0x1604385853d0e46 0x189c4a087369483)))) (q (q (q (w 0x250628585650a72 0x5ea521c3ed0b35 0x16344aa4a4584ca 0x126c27e4a478b16) (w 0x16a43b687569493 0x1e3431847578e76 0x14f4525c73b0eda 0x14e2526c58103de)) (q (w 0x25023abc5650eae 0x16043ab49418b02 0xbc16c47578a16 0x11ba527c0ef028a) (w 0x231c2d44a518b96 0x1c8c39f853a918f 0x14da385c70b0b92 0x1c2c4e8473f8b02))) (q (q (w 0x27cc315470b88d6 0x11361a0856f089a 0x146a315c76d0e5d 0x28dc39d46fd8dfa) (w 0x213c47187dc8e5f 0x1d6c39e48e39082 0x27ce25b85068e7b 0x28de26784af0a01)) (q (w 0x268a34dc69b0e6d 0x15943134737810a 0x1cc63ad873094a7 0x29560a1802d027d) (w 0x17ec52bc5ef0c31 0x296e31b861a94b3 0x18a43b5c9650ed5 0x232c3b349658c06)))))) (q (q (q (q (q (w 0x10ac301846914bb 0x29860a7830c94bf 0xb4a531c9010c65 0x1122016c02d005e) (w 0x10ac4bbc60312ee 0x22142c0887e94cb 0x21fc215888c94cf 0x29ae02a854c94d3)) (q (w 0x116a536ca5d0c05 0x23e42d64a6f81e6 0x17a416a4a718c4a 0x17a416c4a738ba6) (w 0x17fc2a84a758ba6 0x17e421a8a6e94ef 0x193e327800494df 0x2f23b5c76b0c05))) (q (q (w 0x28405e4a798842 0x17dc0ef82d894f7 0x29fe285853894fb 0xe2a540c7670c05) (w 0x285416c4a8386e6 0xa8414f87b2942b 0x1b4e36a86d2950b 0x14ea36ac03302f5)) (q (w 0x2941fa4a878a16 0x2a2e39786349513 0x140239dc76d0e75 0x143c2a3476d897a) (w 0x2a3e018845a951b 0x24ea310c6210c65 0x270c36c4a9186e6 0x78a36cc347072e)))) (q (q (q (w 0xce0e1803304ca 0x1672102c1c50409 0x15742cc459d8aba 0xdf619c837c8b33) (w 0xd72288c33d0a21 0xcdc464435d866e 0x80e0e282029193 0x81a104c1c50411)) (q (w 0x15742cd4207838a 0x15ee2ad857a8b37 0x78a2bec55b0af9 0x70c0f041e38386) (w 0x261e2ae898683c3 0x290a4e1c5fd1239 0x15542b94a438aba 0x7e60de81f88ae7))) (q (q (w 0xd921a3c32f068d 0xcc41b343658662 0x7460dd81d086cf 0x163a1a2c32f0689) (w 0x1564286458f8aae 0x74e0dd81d28a1b 0x12524d4c5f51351 0x17d433d44958362)) (q (w 0x2a4e2fd86188cf7 0xf82226c4a90899 0x155c52343e18996 0x9ee13d88c2948f) (w 0x12461c5f3134d 0x190c002464b8c96 0x1632480048c87 0x8f2014c6570051))))) (q (q (q (q (w 0x1a9c11e46498d4a 0x8f6355823c8caf 0xbea352c6c505f5 0x1b941cb42fb8d8e) (w 0x1aae37383968d4f 0xe5a362c6eb072d 0x1bbc1f143978dda 0x1226387848887c7)) (q (w 0x1432363c7270a19 0x1d8c2e6450d8e52 0x1a963c486a48b9b 0xbea1f1c78907c5) (w 0x1df424442fb8efa 0x17363be85cc8913 0x19fa014c75b0051 0x1dd436e467f8e46))) (q (q (w 0x19263ba86488dbb 0x190a353c7750d4d 0x1ddc32b46438eee 0x1aae3bb86aa8caf) (w 0x19a2331c7650cc5 0x1d9434746698eca 0x1a5e3b286968d1f 0x1b1a370c7650dc1)) (q (w 0x1d3400246c78eca 0x8f63a6823c800b 0x1a12336c7150cd9 0x1c5436d46858e2a) (w 0x1b9638a86f48db7 0x1b12325c7150c95 0x1b2434946c58e2a 0x1a1e36486868d27)))) (q (q (q (w 0x199234cc6c90d31 0x1b2433746658d92 0x1a2e364868a8cdf 0x6235bc6c90d6d) (w 0xe7c00c46c990de 0xcee19d8018873f 0x6219bc3370031 0x21b400c46e78ffe)) (q (w 0xcb619680188dd7 0x6219cc3390031 0xe6c00c433d867a 0xe961d280188737) (w 0x62376c82b0031 0x215c00c46ef90c6 0x1c3e43980188deb 0x6238ac85b0031))) (q (q (w 0x1f0c00c472390ce 0x1ca642f80188e4f 0x623a6c8410031 0x5c1d440198f46) (w 0x1d6e40183a8802f 0xea2006c00d0751 0x20743ad40138026 0x1b2640e86c88753)) (q (w 0x1b9a288c1c90a21 0x206c37541b98372 0xcb6400832c8dcf 0x143219ec1c90679) (w 0x704363450d8382 0x1bae3fb86ec8d8f 0x1bd2376c8130ddd 0x208438746ef900e)))))))) (q (q (q (q (q (q (q (w 0x1c3e40587148deb 0x1c9a38ac8170e45 0x203c39447238f76 0x1ca63fd874c8e4f) (w 0x9ea00cc79b0031 0x24dc195427b801e 0x1d6e03c8a908e9b 0xb6450a802f03c5)) (q (w 0x4c00b88768ec7 0x14723b2c8bb001a 0xd4c1c64775918a 0x196c1714777883e) (w 0x25d4192477d8f26 0x212a3cdc6070f13 0x24e23d1c8510b02 0x10e419b47c38546))) (q (q (w 0x200e47085d68fff 0x18c2415c33f08b9 0xae417148418afe 0x216e01b82d490af) (w 0xca242fc6d70689 0x18943c288638da6 0x219e0cf82a10aca 0x21b6217842d1379)) (q (w 0x147a437ca21089d 0x34c2e382d30396 0x245c462844f088e 0x7ac0f889be90e7) (w 0x1dcc369870283d7 0x79410b41f18c1a 0x25d607f89f68e07 0x142c2c081ef0a71)))) (q (q (q (w 0x26f61b78550934f 0xe5a548c4c10c65 0x1bba1fcc3f907fa 0x3140a54a9581c6) (w 0x2a5e0f78a7e818b 0x26fa54cc3c306b9 0x155c2d44a9b8576 0x6ec10b4a9d8aaa)) (q (w 0x4640684a9f837a 0x5341608aa1887a 0x48c1714aa381c6 0x48c42b82da954b) (w 0x40c3274aa781a6 0x4cc09880d701aa 0x3fc06a812c9553 0x1ac033864e9557))) (q (q (w 0x2aa65558aa9155b 0x13bc25184c7072d 0x2aa4557c3f909e2 0x2a4448584ea9563) (w 0xe5a485c49d0982 0x16b42d585670b0e 0x2ac41fc871f0eb2 0x3fc171471f9552)) (q (w 0x79c357864f0576 0x86c0e781cd03da 0xaf41714ab3843a 0x2aca55bc0ff156b) (w 0x1964556cab7155a 0x4a4466871d155e 0x242c38f86770cfa 0x183432c876e8cfb))))) (q (q (q (q (w 0x127426084ea8c1b 0x1c7650b84ea893b 0x19aa38fc5cb05c5 0x3e422c4005800a) (w 0x2ace4d08478955f 0xcb255cc1ef0a75 0xe1255dc0e701f6 0x268423a4abd86da)) (q (w 0x136c26c8764957f 0x1cfe285873e9583 0x2fa561c093017d 0x29ea562c0930102) (w 0xff42784ac780ea 0x25d6081897487fb 0x146a564c11b125d 0xcd44308acb8aca))) (q (q (w 0x12942784acd865e 0x15942528652959f 0x49e09382e695a3 0x182c3b986d313e1) (w 0x10d42fc8aae95a7 0x25ae08d896a95ab 0x21da56bc4db08ed 0x23da56ccac5158e)) (q (w 0x219c45548f78bf2 0x10d4557486783e2 0x129456a888695b7 0x22544338add8936) (w 0x9cc318486783e2 0xccc197844695bf 0x2b8e2ab863095c3 0x19c09880470431)))) (q (q (q (w 0x1482572c6a30d02 0x1a9c3784ae7804a 0xdbc23a4ae9880a 0xaec1704aeb8bfe) (w 0x4c410882e495db 0x1472108c6810cb6 0x163c3184aef8ab2 0x2bce2e4853a95e3)) (q (w 0xb9a35bc6b7072d 0x15543124af584e2 0x6f40df82e095ef 0x21c440f895495f3) (w 0x18ec318857f0b82 0x94c56f828d0622 0x6f40dd82188b83 0x158c2b785c095f7))) (q (q (w 0x138c4b284c10c4a 0x2bdc3b388ed10ce 0xf541fb876911a2 0x182c3b8872109e2) (w 0x2bf6129862c8b83 0x2bfe2b783410e59 0x1892580c3110c51 0x1406d4b038ade)) (q (w 0x2c160cf85c0800b 0x2c14583c19f09d5 0x2c1630587710e42 0x29fa584c0490a75) (w 0x4ca585c27304e2 0x1dba586c06b01ae 0x182428e8b0f8e62 0xd044364b118a16)))))) (q (q (q (q (q (w 0x2c4e5708449089e 0x2c561ec83dd0a6d 0x1dca584c0471611 0x18240988b178d02) (w 0x2c6e1d683449633 0x2b9a58ec50b0a35 0xee42904ae7839e 0x1d245784b1f876a)) (q (w 0x147458885590d56 0x23b43b488c5163e 0x18ba590c60b0ece 0xee428d4b238aae) (w 0x2c9e58b860a964b 0x151a594c4230b7d 0x142c5844b2b86de 0x2cbe2118386965b))) (q (q (w 0x131c27783d70c5d 0x2bbe2aa8aee9663 0x4cc06081030009 0x84e10981cf0262) (w 0x84c59086230649 0x127c252819f1662 0x1c843b986810da6 0x1d9c4768adf0ee2)) (q (w 0x2b5442a42138c16 0x10d407c882a9643 0x704402851f0bf2 0x145c3b0482b8376) (w 0x2cce01d83368a2f 0x84a59acad50fc5 0x1da44628b211056 0x2c1424d84a50c16)))) (q (q (q (w 0x2b5443e421390ce 0x20ae24d8213094a 0xf7a582c0d305b5 0x284443e43df80ce) (w 0x2cde01182189643 0x1ac451813303de 0x3fc590864b0bfe 0xf7c430881101fa)) (q (w 0xaf4035864a9643 0x260c59082110262 0x1a8c4308811114a 0xc92108c68107be) (w 0x67c1088b218622 0x1dcc3698297051e 0x74c57242118c16 0x260c504864b0d1e))) (q (q (w 0xb840f78af095cb 0x2aa457287510576 0xf541088b0d1556 0x1c8427584f1097a) (w 0x1dc432d868111da 0xa5c30587730ece 0x2044452819f051e 0x4c376421190c2)) (q (w 0x2bf2555c00d002e 0x20ac1084ae584aa 0x872108c8670426 0x247a109c1cf00d6) (w 0x84449c482b886a 0x219e593812c8423 0xd72306c60d0435 0x298a578c387078e))))) (q (q (q (q (w 0x3e422e4afd897a 0x842593c43508bb 0x70c5994211833e 0x3f425e84769667) (w 0x2cee26386329673 0x2cf62aa85590a35 0x182459fc73d0edd 0x29420880ba9683)) (q (w 0x2d1608d86ec9687 0x18925a3c0170671 0x1d142b94b498762 0x1d442c747458d8a) (w 0x2d3600686ec9697 0x4c24dfc313137d 0xa5c4c14b4f917e 0x2c841948b51851e))) (q (q (w 0x129c24f8b310d8a 0x1d9c47687730da6 0x202430587710e42 0xca25a9c88f10b2) (w 0x13ac3b986d30b82 0x222c30587710e42 0x8461088b530422 0x5c00680130e1d)) (q (w 0x67c10845c19122 0x2b660d38ad88423 0x242658089091641 0x269619489a50435) (w 0x4a409880ff0295 0xc9436586cf0d4a 0xa25a9c3110576 0xecc0e7806b15ce)))) (q (q (q (w 0xf7c27889f7075a 0x1a043158721156e 0x1dfc3c087830cb6 0x25542b786250f0a) (w 0xa614782971412 0x1894556856f072d 0x1b3c46688d10d3e 0xa419486cb0d9a)) (q (w 0x1c7448484c70982 0x22e44118add0053 0x84444a88ab10ea 0xece21684468423) (w 0x2ab609486cf0649 0x86a489c9130651 0x28ec28d469b8d36 0x28ee2b783ad0c4a))) (q (q (w 0xd9256ec43515d5 0xd7c23b4aeb8dc6 0xdbc1c54b5581fa 0x102420a876496af) (w 0x8460cf821096b3 0x13aa5adc4a50051 0x233c55b4b5d87aa 0x1ba41cb89f71552)) (q (w 0x2aa65568130919f 0x1d025afc0f908b5 0x278c19247418cb6 0x131c26086e893c7) (w 0xd0c1a088ce96c3 0x233e1d588ce96c7 0x2d962c8836b0a9d 0x2d325b3c8ed0c61))))))) (q (q (q (q (q (q (w 0x1c725a6c8a70026 0x1a6c29d4b69894a 0x1c9234dc50b03de 0x218e15084ef10c6) (w 0x13c25b5c4a509d5 0x70c16a4b6d87fe 0x179416c4b6f838e 0x3f41af847e8bcb)) (q (w 0x2dce45f84ee96e3 0x2dd623f85e70a99 0x2dde2f9849b15b5 0x21ce439830f1425) (w 0x2de625285650e59 0x2d1e1b48371168d 0x234419488db0c49 0xfc43c9878b0da6))) (q (q (w 0x11d425e84df0c66 0x126c1e184b1168e 0x23dc07c8b3508b6 0x1f643f78441086a) (w 0x236c5ad87e291b7 0x17f42f984e30846 0x1f5c3f687df0fd2 0x1f8c21a8abe91b7)) (q (w 0x2a443f58ab106de 0x23b40948721134e 0x1b2c36786d112fa 0x236c3f882a10652) (w 0x1fb43ef87e90bfa 0x5c246dc7970fae 0x1bd255fc2db0066 0x2cd645b80170026)))) (q (q (q (w 0xb8a46dc8db0421 0x23da5bdc6cb119a 0xd341c64b7d886a 0xcaa5c0c41716ff) (w 0x283e189856d141e 0x2e0e07e836f08ed 0x2e161b484db08e9 0xdc45c3c0750715)) (q (w 0x259c1ae83889713 0xd241d483369717 0x136408c80f908b6 0x2e145be847508f6) (w 0x12c41d44b8d886a 0x256c1a48b8f8672 0x2df45c680f908b6 0x17f45518435170a))) (q (q (w 0x17f421a896b0be6 0xcb43738b5a971b 0x6e637786ed0372 0x2e4621180810715) (w 0x15342a382830405 0x1e843d78b5a9727 0x2e563cc87ab0f4a 0x5c25c8c1b91722)) (q (w 0x2b140a882ab141a 0x2e660068b97834e 0x2e6e211800b1106 0x154c40c886b16b5) (w 0x286e0948a1a973b 0xd340058b9d1731 0x2041c680350072 0x2e5c5a64b998846))))) (q (q (q (q (w 0xd45cd8b99114e 0x2041c6834d0072 0x6e45ca800b0846 0x18f45518b9106d2) (w 0x2045c041b989c6 0x6e65c681b89703 0x1e94009807512cd 0x108c1c54b919106)) (q (w 0x2e425cbc075172b 0x10ec25e84db16d2 0xdc408d896b08ee 0x236c5c681b90bfa) (w 0x102426f41b98422 0x236e23a838b0916 0x2e4645784b1002d 0xa7c5c8869b0fd1))) (q (q (w 0xd7c1b78369171e 0x116c4ad834911b6 0x138c09080f90122 0x2b42fe85f30416) (w 0x2e3e5be843500da 0x11ec02888db15b5 0x17cc2718b8f06e2 0x144246dc4350bfa)) (q (w 0x236c31e45118abe 0x2445c548db89c6 0xe2c018838295b7 0x10ec26f8409171f) (w 0x2408e847b08ee 0x1a6c3f54b9195b6 0xd7c1b7806d053e 0x2e6e1ae83829733)))) (q (q (q (w 0x10ec26f83990812 0x2e2c028847b08ee 0x1fa45cc8b91000e 0x17f410584e30242) (w 0xa7c33e4b91815a 0x1fb43eb87f10fc6 0x236c5c887e90fbe 0x244a46dc1b90422)) (q (w 0x26925c8c475097a 0x2e7e43f8b9983de 0x2e4c5a6800d173a 0xa7c5c885e70876) (w 0x1054004806d0416 0x48456d8b8f0812 0x244a5c8c0ad0416 0x11dc25e8b9d853e))) (q (q (w 0x111a5c8cb910236 0x22b440a84a516c6 0x2d325b1c69b10ca 0x22944088861119e) (w 0x10a421e843b16c6 0xf7c58680fd08f2 0x1b3c48b81290262 0x131c26083290d9a)) (q (w 0xa7c5ce8b9f097a 0xd7c1b7836900da 0x13ba467c5fd1722 0x4a439081311672) (w 0xfdc19486cf0da2 0x82c0908adb171e 0x218e200886295b7 0x15344318b991161)))))) (q (q (q (q (q (w 0x11dc2f38053097a 0x1c08d896b1716 0xa7c03680ad15b6 0x22b440a867c90c7) (w 0x19f634d88b110ca 0x20444308ab11151 0x4a4390867d114a 0xca448586cf0da2)) (q (w 0x218c1af836f173e 0x236c5c688cf053e 0x8442fe81b900da 0x19f646682e68373) (w 0x18b2431c0e708b5 0x2464224462d861e 0x216c16b48cf89d6 0x236e0f7821690b7))) (q (q (w 0x1d5a48cc0510709 0x1d041734ab183de 0x6e43094adb8a76 0x6e610885f30bfa) (w 0x215a59cc43d0675 0x67c0dc4b4d8cb6 0x3e450682d68373 0xd241e885c096c7)) (q (w 0x116422b8397086e 0x216424d84a7093e 0xdb42e04b91911e 0x202c21c84370676) (w 0x116424d80289733 0xe2c1a483511732 0x1b43d38423071a 0x223c42c880900c6)))) (q (q (q (w 0x1a6c4464b9d833e 0x2d44029836516ca 0x1aac362838b0dbe 0x2e6401f83d10812) (w 0xd445a9870f0b82 0x177421c84370692 0x2e4422c84570d0e 0x202424d84a7093e)) (q (w 0xa40cf888f10b2 0x8442f980f9173a 0x222c44788591012 0x2d6a5a9c1b9033e) (w 0x17743234b5b833e 0x2d4c31e86130052 0x138c5ad887901f2 0x216440482110be6))) (q (q (w 0x6e4445819f111e 0x6e61508ab08053 0x1162108c35f0715 0x247407c86478bba) (w 0x2d4e1f4859a9563 0xc94096830f1609 0x2d6e07c82da960b 0x21525b2cb0b0651)) (q (w 0x2c542774b9195c2 0x2e660258364962b 0x2e7639986ff088d 0x14da5aecb5d09e1) (w 0x2c5658a83d707a6 0x7425cfc1cb05b1 0x249c5704ba184b2 0xd0c06b844e9747))))) (q (q (q (q (w 0x2e9e48384ea974b 0x1dc25d4c0cb02b5 0xd3c0f14bab8e42 0x2ebe07582d6975b) (w 0x135c5d8c4070a09 0x63c14280aa9767 0x2ede2688bb58322 0x2ee62038413002e)) (q (w 0x1e2a5dbc3a1176d 0x16045144bbb8b9a 0x2ef604581449453 0xc7618e8249063d) (w 0xdf218fc16b0171 0x17c422d4bbf87d6 0x26162b289849783 0x2f0e04280ef0289))) (q (q (w 0x2f1608781130dd5 0x29aa5e3c49b0a01 0x15d42944a6b80a6 0x1c6446584689793) (w 0x1f40a24bcb89d6 0x2f3e02a86ea979b 0xcea5e8c4010b59 0x44c0a14bd380f2)) (q (w 0x2f0c08786ea97ab 0x2f6625e8ac897af 0x2f6e09f80510289 0xd1a5d6c3511759) (w 0x13a25eec63f0dae 0x149a5efc6031756 0x18522bbc57703ba 0x1342a44be18bf6)))) (q (q (q (w 0x143c293404d8a8e 0x2f9628789f897c7 0x14e25f3c0e30dd5 0x143c0264be98e5e) (w 0x41c2344beb8bf6 0xf861f083e297db 0x14ea1f1c50b1595 0xdbc1c147098e12)) (q (w 0x1e1e3c385a69597 0x11525f7c58112c6 0x25f45194bf1886a 0x107c2e24a339196) (w 0x2fd637e844a97e7 0x29f25fbc8cb08d5 0x142c28e4a7d81ea 0x2f9e07a8be697f3))) (q (q (w 0x127c25f84311795 0xc4c572832a97f7 0x2ffe480863097fb 0xb8c55b81f51535) (w 0x246423e4a9b85ce 0x114c2598013080e 0x1412229c371095a 0x121c2244919883e)) (q (w 0x41c23544878906 0xcc4601ca6d1803 0x2c3c3014c058666 0x249c2234c07959a) (w 0x302e46687669813 0x303e1718c0d8c0e 0x1f7a608c1510fbd 0xe422c4c13822a))))))))) (q (q (q (q (q (q (q (q (w 0x305e2f88c1588aa 0x306635f873d0a75 0x268a437c86f0259 0x129457049a38106) (w 0xb5c1608b3295c3 0x67c0964c1b85a6 0x2fde5fb86ca983b 0x238260fc8e108dd)) (q (w 0xccc6008c21898a 0x6cc2804c238662 0xc8c4f48630984b 0xccc1988c0093d3) (w 0x26564ca8858984f 0x26b630389ad0ecd 0x2b82614c0ef0659 0xd4422b4c2b924e))) (q (q (w 0x3dc1964c2d81ee 0x2c3c28d4c2f8192 0x30c6187879a961f 0xcbc587cb0f0c09) (w 0xb6a619c565066a 0xdac2a34c3583be 0x30e628f8860986f 0x30ee17481d905a5)) (q (w 0x26b619983311359 0x2a8c15c8b3305b5 0x25842e685f914de 0xccc615883f10aa) (w 0xc941878859066a 0x181c3b487730da6 0x3a403e813c987b 0x1e840a6832d187f)))) (q (q (q (w 0x30f408a81990342 0x26b442c885d0fbe 0x26c46c4c3d90ba 0x2366435832d001a) (w 0x32494c0d31251 0x11f4620c4ff0826 0x13fa621c11509aa 0x2362622c4d3080e)) (q (w 0x21ac1968c4301d2 0x17fc59548d9988a 0x13fc26a87de9887 0x311446c80170826) (w 0x1f7a46cc1b310d6 0xcc42354c47835a 0x24ac42a4c498666 0x21409e80d301e2))) (q (q (w 0x311c62480fd065e 0x304461e88d910b2 0x312e0a6832c91b3 0x236653687df11b2) (w 0x313600b800d0659 0x126c5d14c4f881a 0x2e8c25a88549747 0x236661e88d91747)) (q (w 0x11aa61ec14d0fbd 0x21409e4a6d94da 0x314e2ff847a98a3 0x31562fa834f08b5) (w 0x78262bc50f1725 0x23c0a04c5984ce 0x247e2ff891e98b7 0x317619a83311571))))) (q (q (q (q (w 0x30a2627c419189d 0xdbc1c44c298192 0x300e601885898bf 0x116a5cdcb8f1735) (w 0x31862fb843506b6 0x13540d48c451881 0x2e44615849b10ba 0x245c1968c6110aa)) (q (w 0x181c3ef8769029a 0x1f04602885910d6 0x32407a832c9883 0x2162620c83f1882) (w 0x1f0441f8c0516fa 0x107c27f4c4591b2 0x217426a81a918c3 0x21545c88c2b0936))) (q (q (w 0x21c46028859188a 0x304462088611866 0x181c3b489170fbe 0xcb246cc8d90f82) (w 0x26a246cc8d9187a 0x75c17a4c418a1e 0x311655d82d705b6 0x514631c2ed107d)) (q (w 0x319e0d287de98cb 0x31a637b88cb1445 0x11ea30ac2ed0c29 0x11e2635c47907d6) (w 0x6ac4cb4c6d8bfa 0x31c617682d698df 0x4ea639c5cd0d75 0x116a63ac1ab0112)))) (q (q (q (w 0x319263bc4590786 0xcb4617808518ce 0x23d2632c8d910ea 0x21d41968c2f0be2) (w 0x19542784c6791b2 0x18c1a884570936 0x232c34087190262 0x21640838c010e1a)) (q (w 0xcc40cf8c67086a 0x1f041968c2f0666 0x195661e885d18ca 0x30d25bdcb7b0649) (w 0x1f04414802901ea 0xc3c42d82ed05d6 0x20fc6258c2f8be6 0xccc3b086290572))) (q (q (w 0x1bfc3c186f7066a 0x215442e8ae1094a 0xa7c1944c358fbe 0x312e2f98c70987b) (w 0x195446c8c3510e9 0x30d46348ae0986b 0xcc442e865510aa 0x30d64358c4e8cab)) (q (w 0x4fc0658bc30659 0x293a627cc29035a 0x32c5d4832d0616 0x313c0d98c29027e) (w 0xc2e631883f0be6 0x160446b872f0a6d 0x2ea619a8331149f 0x2ea44328a591599)))))) (q (q (q (q (q (w 0x313e2f9883e9853 0x236443a8c110615 0x1e3c319430b8caa 0xbac41f4c638e7a) (w 0x12f46318c5d1052 0x184a632c6370c36 0x319443285fb189e 0x57427e4c658c6e)) (q (w 0x3194633c6370a0a 0x293c4324c35986a 0x313c19a83311526 0xfdc24d84fe949f) (w 0xca42d686250332 0x1cc436987550f02 0x15945668735118a 0x126c4fa4acd90c2))) (q (q (w 0x19ec553817b10aa 0xcb40ef80f50126 0x66c3ef87a1029a 0xc8c194830f0332) (w 0x47a3d0c6d30cb6 0x1c4c0ca84cd08c2 0x66432b87df029a 0xc8c19483130622)) (q (w 0xe5443487fd0726 0xe4e185865509c6 0xb9c083836f10b1 0x9fc1c986cb119a) (w 0x15240f282030502 0x18cc318857f0b12 0x143c5c987a10f26 0x17ec41482a1159a)))) (q (q (q (w 0x2ea441f886505d6 0x30d44388c4f149e 0x304432a830b0f82 0x11ba1c9c8d910ea) (w 0x1f7c26a8859020e 0xcc4319878d0e0e 0x30a21cac4bd0666 0x1e86319878b118a)) (q (w 0x1f0432a83950725 0x17423c430b8616 0x1e40a1439388ea 0x1ff61bb84768cab) (w 0xe4a434cac90fbd 0x30e246cc5fd086a 0x67c5b44a4f83b2 0x12f46318c5c954f))) (q (q (w 0x30462f988fa96d3 0x20a42fe8c29907e 0x8c25b4c86916d2 0x2da41854c358566) (w 0xf9c21d801296d3 0xe2c4b3847b08ee 0x30e6029805b0bfa 0x184a627c11b08fd)) (q (w 0x137a631c5fd0c6e 0x16c24b854f07e2 0x17f423d83930236 0x1f02632c5e706f6) (w 0xe4c08b8c69872a 0x17f42f38c6508f6 0x30e42a64c6586f6 0x21941bd8c651873))))) (q (q (q (q (w 0x17f4185886b16d2 0x319602d847a96d3 0x15e6295857903c1 0x275e199833113ad) (w 0xe5615083951599 0x804566cb530715 0x143c51c8a6b0a8e 0xbac3e08829072a)) (q (w 0x17ec1b98a931456 0x20fc638c5f310e2 0x31e64eb885d0c6e 0x17c42f78a6b1715) (w 0x1c1b986130ba6 0x6a42804c7b8bf6 0xc2c63c8c7a98fb 0x21c263ccb6910b2))) (q (q (w 0x31fe31b8c7b9752 0x41c63384bd183d 0x107c52d82ed0f82 0xccc1988ba910e2) (w 0x31e4432885d107e 0x170a60fcb6910b2 0x13143194c678566 0x21644eb8c1e98f3)) (q (w 0x12f443449d796d2 0x10d422c849b09d6 0x21a42fc883e90d3 0x34c09e4869833e) (w 0xd74204838c96d3 0x31dc2488012983f 0x3cc2fc890306ee 0x18cc25e883f08ee)))) (q (q (q (w 0x23b421a811710d6 0x2152640c6070ece 0x21d41858c811856 0x26b442c4c8193ae) (w 0x26b64eb88751902 0x2162640cc050051 0x13ac24d8c0517e2 0x321626d8ac89907)) (q (w 0x30ac42a80f910d1 0x1dc43908c0510b2 0x1f04185883f0c0e 0x21a64eb8875135a) (w 0xe4a4d6c0790279 0x2b22643c5d90bc6 0x21643ef8c8989aa 0x3ac41f4c8b980a))) (q (q (w 0x323603c8117027a 0x34c49580ed10a9 0x6cc6468859065e 0x1f7a495cc8b0f82) (w 0x1e4495813d0226 0x21d464587c10366 0xc2c4eb886910ba 0x181c52e8c488617)) (q (w 0x24ae20c84fe90d3 0x3f408b8c4910b1 0x254624b895093af 0xe1252ec41309fd) (w 0x2ffa645c4130696 0x6a43ef4c8d8b02 0x107c57e84fe991f 0x3cc1a784569923))))))) (q (q (q (q (q (q (w 0x32566478c909927 0x34264bc1b30a0d 0x44406f82c1087a 0x11f44bc80129933) (w 0x300462387c092f3 0x1162623c3330662 0x2e8c64a4c9b8872 0x31360098c4c9747)) (q (w 0x313264ac4d70fbd 0x45c3fe4c4d90d6 0x327604287768ffb 0x45c1b88c8b12f1) (w 0x275c5b4497980f2 0x245c465844b188e 0xcbc19987690ece 0x25e442c80790c0e))) (q (q (w 0x101c55e49d790d6 0x12b4259834f189a 0x1e44eb88551926 0x2af6136857a93af) (w 0x101c1c64b698a52 0x77c5b4803c9917 0xc2c64c832d01de 0x1f7a64fcba313ae)) (q (w 0x143c4e04ca189a2 0x21ac1c48c9f06fa 0x2e8c4eb8c8b0bee 0x322c209838c9917) (w 0x4f407e8c489917 0x18243b388cb188e 0xcb406f8c9910b2 0x275c1858c8b06a6)))) (q (q (q (w 0x327e21c8c549917 0x3f43ef8bb909fd 0x2774624849b097a 0x245c4658b91188e) (w 0x215430487690ece 0x37c64c8859193e 0x322c0458085065a 0xc2c435833113ae)) (q (w 0x34408c87de93af 0xc2c160843d13bb 0x14aa5dccc0510b2 0xd4c5b44c478a1e) (w 0x13fc19683c103be 0x1f7c0b984d51912 0x323c48b8b910936 0x21645dc86070ed2))) (q (q (w 0x11045d1830b180a 0xccc49489d70f82 0x114c22a43c1865e 0xcc455d8c03086a) (w 0x2702229c33310d6 0x115c62a84b30bce 0xf0442a834f08a6 0x21ac2fb89d70f82)) (q (w 0x135c27f43c19746 0x2184619887088a7 0x4f21e0cba30782 0x275e07e892980c6) (w 0x20fa5b4c1b31921 0x23c1c543c18782 0x2e8e04283849723 0x12dc5dcc1b309fd))))) (q (q (q (q (w 0x185c0d684e09807 0x17cc1ce83990a0e 0x12f43d04c3385da 0x12dc619863710e2) (w 0x31a441f82ed1806 0x279e18989e68f43 0x12dc601c1a909fd 0x21d43d087df1867)) (q (w 0x325462647a18782 0x323c2824c499942 0x15ea634c7a11892 0xdac62b4c8b84d6) (w 0x1f04414839518e2 0x21c430c8a2b05d6 0x31ec43285fb0be6 0x21d46348637107e))) (q (q (w 0x123c27f4c578782 0xb0421f81a90bda 0x31346388353065a 0x143c4e087df18ae) (w 0xbac414839510d6 0x28ac3e085f30c32 0x21942fd88711892 0x1e8431b883f18f6)) (q (w 0x1e861e0887518d2 0x1262624c36f1725 0x10ec1c94c57895e 0x31ee515883e98d3) (w 0x2704638837f1725 0xbc45d4839510ca 0x21c463d87c10c32 0xf0443a886b083e)))) (q (q (q (w 0x31321cac20b0f42 0x179c62b4ba9880e 0x2ea418583950bc2 0x177462b43958f42) (w 0x315a638c30b0bb2 0x31c41ca85d10baa 0xe563d0830b1752 0xe541f38ca11899)) (q (w 0x30a443a43958f42 0x2ea61ca88290782 0xe544148931107d 0x219463f83c110ea) (w 0xf0443a8ba90bf6 0x247a1cac7a10826 0x30e45c943c1887a 0x143c3d0c36f0bfa))) (q (q (w 0x31544b58aba9753 0x30bc1964c29886a 0x2b243b08aa30572 0x2b8425e89df0dee) (w 0x30a442a8aa7094a 0x20a4014819f0fbe 0x28ac30c87c105d6 0x217419a83330be6)) (q (w 0x20fc2fe8461072a 0x1d8e047876295c3 0x5042ee85df18aa 0x3f451582ed01e6) (w 0x1c1c613846f0f82 0x26dc31988550f1a 0xcc441f85f3098a 0x21641ca885d0666)))))) (q (q (q (q (q (w 0x25c05f446f95c2 0x4ba613c41d15c3 0x30ac42e4a219442 0x30a62378875072a) (w 0x48415c8c311889 0x30a442a85f9033e 0x11bc43a839510ba 0xcd41998760985f)) (q (w 0x11bc43a8a81185e 0xcb416089dc985f 0x10d41858abb185e 0x293a4eecc2910aa) (w 0x2aee0e58335065e 0x2aec4148c551901 0xe5442e846f10ea 0x2aee6148855086a))) (q (q (w 0x7745d683710711 0x30a442a88291902 0xe5442e846f10ea 0x4cc0318a4f13ba) (w 0xcbc0e58abb01a6 0xe5442e819f066a 0x1da446287730d02 0x12f46438498949f)) (q (w 0x13c42778c4d0936 0x259c1c583f70812 0x2174185837100f6 0x30a442a8435072a) (w 0x27741ca885d033e 0xe4a55dc7710e42 0x26a464185db097a 0x2aec4148c81069e)))) (q (q (q (w 0x67c2378875149e 0x10d42fc839510ba 0x1c844ee8c2910aa 0x11bc43a86070ee2) (w 0x2774611885893bb 0x8ba4eec39510ba 0x277441f4a4f83ca 0xcb46428c4c93bb)) (q (w 0x39407b84b90962 0x10d462a84550fbe 0x215442c85f5069e 0xe5442e8c2b180a) (w 0x21c4603846f10ea 0x1f7e237887513ba 0x11dc03c83e70709 0x44419649dd822e))) (q (q (w 0x304c09e4abb822e 0xcb2602c7df0f82 0x29bc602803100f2 0x13ac42c81991932) (w 0xc2c199833108ce 0x1f04079839510ba 0x24bc1964c058fbe 0x10d464c88f71576)) (q (w 0x12f43ef87c10616 0x232c3b88721180a 0x11bc43a86070ece 0x21741998331132a) (w 0x181c3b388cb072a 0x126c41f846f10ea 0xc2c60488548617 0x21d419783330936))))) (q (q (q (q (w 0x80c2a4430b88de 0x1f7c64987c0872b 0xdcc2a3492f8616 0x179c21c832d132b) (w 0x115c48183510bba 0x20a462e88650b26 0xb6c16c8a0d05d2 0x146c0e585170572)) (q (w 0x1d9c462897d0a3e 0x301c30188710ed2 0xcbc199886b1002 0x11bc43a830b066a) (w 0x17e43ef87c101e6 0x30a442a892f10c2 0x3cc4ad430b907e 0x1f061a78bf088df))) (q (q (w 0x16723efc43b08f1 0x3164292486584fa 0x24be2ea85e70a56 0x327a55dc41f0719) (w 0x6cc09f40e181c2 0x301624584de97e3 0x301e07985f905b1 0xb62609c39d09bd)) (q (w 0x308e2fb81d901be 0x502614c08f0285 0x2041c247638ec6 0x30be47282e49857) (w 0x4c00680170ddd 0x3bc3774c319106 0xdec59c4c3981be 0x2ce62ff847708f2)))) (q (q (q (w 0x24ce1bd80a11265 0x311606e80e90ddd 0x313625b809702e5 0xb5262cc27d0b35) (w 0x29b262ec1d9057e 0x1541be4a6d8856 0x31c61c1838d07da 0x31ee1dc8483072d)) (q (w 0x234a415c5ff1055 0xec0f048d3894a 0x32062b28b0e98ff 0xb62641c40b1511) (w 0x6843cb4c8781f2 0x32460cf87b6991f 0x1c8a509c4a51425 0x1f440068013002e))) (q (q (w 0x278606389e09927 0x325620384130025 0x233408388e505c5 0xbf41274c999196) (w 0x22dc0068b34993f 0x1f062fa87c0966b 0x2492650c08b0275 0x1ae454f49258966)) (q (w 0x18dc40f82a105c2 0x31e235cc1bf037a 0x41c172865b0f26 0x6f435c880d0052) (w 0xbb43dc8513037e 0x11b235cc2eb0fea 0x2ab40964a9f86be 0x328e5498814955b)))))))) (q (q (q (q (q (q (q (w 0x2cfe3028b3f0a71 0x2c5e3038b170265 0x6fc0de8c0d05c1 0x32962f582d8981b) (w 0x208a653c43518a9 0x1cc4994823981a 0x2cae2878b2a9267 0x6f446b858117d1)) (q (w 0x2a2c29c4be98382 0x17cc17686169517 0x1ae45d488108c2f 0x17f42f988190c26) (w 0x2fa440f481985d6 0x20543098be98c6e 0x20662fe85f31032 0x14ec031835f1729))) (q (q (w 0x196439e87990432 0xb844a286bf053e 0x6f43098541103e 0x17cc0e081bb037e) (w 0x2064406819f0bfa 0xbac3fa82ed0f72 0xb844dd86308a83 0x15fc5cac1bf037a)) (q (w 0xa42a0881517d6 0x1fd43dc8819101a 0x150623082eb05da 0x15062a085fd0ef5) (w 0x30023bdc0d313e9 0x160465148198e0a 0x18c430d8637103e 0x17cc57c865b0f26)))) (q (q (q (w 0x19140518a7895f3 0x66402f87990406 0x15242a3806300da 0x1f5c2bf8215128a) (w 0x207c2878b950542 0x18dc3078811102a 0x1fd40dd86b917d2 0xb9435f865905d6)) (q (w 0x202417687b9020e 0x6fc0de8af90a82 0x6fc21585cc8377 0x18c49d42158382) (w 0x207c29d8afb06be 0x24342fd881511ae 0x1fd40e08215100a 0x1cf432c86bb05d6))) (q (q (w 0xb9432d87930d7e 0x202417687b9020e 0x6fc0de8af90a82 0x1dd434e41bb8376) (w 0x24742ef8c068383 0x1ae6262862e842b 0x20240df81bd1365 0x6ee0dd880d0a82)) (q (w 0x31d20dec5730c4d 0x6ec41141bf85d2 0x150625288ea8377 0x14923bac3bf0719) (w 0x6ec3fc4799877e 0x1ee6047813a8377 0x13a21fec4a307f9 0x23c09e44a3898a))))) (q (q (q (q (w 0x1fd61f385068faf 0x16b23fcc4c5160d 0xd7c1c44805875e 0xf0608883c09013) (w 0x16ea406c28d0b79 0x1cbc4b148118ac6 0x6d42108ac48e5f 0x143619a850c902b)) (q (w 0x2af219ac3350d8d 0x17c44ad43cd879a 0x207e21a8c6c8d8f 0x11ba411c0f31871) (w 0x17e4593446f8bf2 0x1362fd804c91d7 0x3132499c11b1265 0x155463d4945836a))) (q (q (w 0x26ce2fb8c5c92b7 0x85253cc2e91845 0x12a457f421585da 0x9ee1d0827a957b) (w 0x2d8a1d0c3af1475 0xa745074a3b8bf2 0x152c2ed854e941f 0x153e1608a788a97)) (q (w 0x2d2253cc3af1605 0xe45c54af98952 0x2343da4afb8712 0x1ec43b4aff907a) (w 0xf1c0bb4b03907a 0x6ec5ee4b278786 0x23344658c2e9693 0x2e5617c82e096c7)))) (q (q (q (w 0x4ba4e4c9c90a71 0x229c5554bdd820e 0x2ebe1748bae9557 0x2eae3018bab09e1) (w 0x2d241cb84a1088d 0xb925a4c1bb0c9e 0x111a5f4c109057a 0x234448b84a913fe)) (q (w 0x18a401289be980f 0x234448b8449088e 0x199c06c49bf8376 0x1ee2606c1bb0c7e) (w 0x9440e94c2385d2 0x9460778bcc83a7 0x2f3608880df027d 0x41c3028b630ecd))) (q (q (w 0x44c0878726985f 0xa2e2bf828a9873 0x30323fac7f50a01 0x313608381090216) (w 0x327a62ec3130c51 0x5cc0ba828504d2 0x432134c191129a 0x31b617182e1008e)) (q (w 0x31d602d805f08ed 0x31ee028805508ed 0x14741db856912a9 0x28fa64fc1bb0a3e) (w 0x30aa51fc5ff06de 0x1b8c1b34c2b86a2 0x13fc24d89769947 0x1324265895492ef)))))) (q (q (q (q (q (w 0x1b4c1914ca98376 0x13aa656c7851957 0x291a657c4ef075e 0x6ec0f54a478376) (w 0x18fe0dd863e83d7 0x21b2321c1bb0c85 0x6ec327486d8376 0x27de0dd89f68c9f)) (q (w 0x260a325c1bb0c95 0x6ec35749838376 0x28260dd8a088d5f 0x195a324c1bb0c91) (w 0x6ec11e46578376 0x2c4e0dd8b12847b 0x2d424aac1bb12a9 0x6ec0024b518376))) (q (q (w 0x25d60dd8974800b 0x30120ddc1bb1535 0x260a1f5c47b07d6 0x27dc3a54a9b8c96) (w 0xa6c4aa474b8b1e 0x16742df429b95d2 0x99c12e85be980b 0x142c2c08a8a84bb)) (q (w 0x1bc31f866084cf 0x3400987268cc3 0x3032658c89d002e 0x175c01280c10092) (w 0x1c1c224844708ce 0x1ae43c5878d122e 0x32ce262842b0616 0x14e265ac64f072d)))) (q (q (q (w 0x196c4be82e50b92 0x5ea65bc7730ece 0x15220bfc17902fe 0x5ea65cc5e90bbe) (w 0x4f2136c26d04d6 0x12aa63dc11718f6 0x169a65dc6a70e22 0x23b42c3862f07aa)) (q (w 0x32f63b787590ece 0x1ba265fc0c11819 0x163a660c4c3097e 0xefc27f4cc384e6) (w 0x3c422b4cc58792 0x1a7c3c64cc786a2 0x16040f78631042e 0x332e0e585269993))) (q (q (w 0x1d9c666c8ed18f1 0x15744ca4ccf8c06 0x3ac3e84cd18abe 0x1ba4370836699a7) (w 0x313e1bd8c4e99ab 0x51266bc0dd027d 0x18c266cc143018e 0x23b446b4cdb948e)) (q (w 0x337e2c0898499bb 0x2eaa665cccb042d 0x17f452b4ce1833a 0x339624d862899c7) (w 0x18bc1fb84bd0a09 0x1d9c47685810b56 0x22dc304876f0eb2 0x15b44aa4ce79176))))) (q (q (q (q (w 0x33a607582d88adb 0x1fba617c1ef185d 0x7bc10d4ceb822a 0x33be1af854a99db) (w 0x328a678c10708d9 0x17fc4de4ca38c9e 0x33ce2b285a8937b 0x3002668ccd10405)) (q (w 0x232c67ac2e50b96 0x181c3b987670cb6 0x151c0f2835f020e 0x157c62188910a92) (w 0x31fc2924cf78aba 0x157c2ad82450a4e 0x33e6084846898ff 0xc6406f80ef0d91))) (q (q (w 0x15c4fd4cfb86e6 0x16c10149fb80b6 0x33fe18782da99fb 0x16ea680c5f3109d) (w 0x13444e8637084a 0x340e2af855b0aba 0x157c668ccd10a91 0x3132682c24b0aba)) (q (w 0x25dc683c447004a 0x12d4441842b14da 0x12f40cc84ff0936 0x17fc44886331272) (w 0xa34435835f1a0a 0x1d9c4768769122e 0x340c45d84250c0e 0x92c12282b5056e)))) (q (q (q (w 0x12f40cc830694db 0x16c02b89390fde 0xa342a582030c66 0x1574303876711da) (w 0xad415b8d031176 0xc1a02bc24b048a 0x15a02cc05d00b2 0x69c02c4a6d94da)) (q (w 0x6644894d038496 0x32419c4d05851a 0x67c4894d098072 0x30842364d0b898a) (w 0x34246374d0d898a 0xe3468680fd0322 0x341468587d10116 0x13743f78d030846))) (q (q (w 0xe8c40e8461098a 0x29b444e828d074e 0xd7c12282b5056e 0x92c126831b00ae) (w 0x17fc1bd8394874f 0x92c2ae83a71122 0xce202bc0570abe 0x6c409e80e901ba)) (q (w 0xe9e2e582e0872b 0x149a26ec28d0645 0x93412588a7125a 0x1d9a496c55f0ab6) (w 0x3d419c4a6d9222 0x173c0c885470192 0x3f416982d50fde 0xb9c18782b90332))))))) (q (q (q (q (q (q (w 0xc6c19182e10652 0x7940ff8223043e 0x934125881d0aba 0x1b4c02b828d0abe) (w 0x3002064c7730cb6 0x1dcc32d81070e3e 0x33ea126c7671196 0x66412687d105d2)) (q (w 0x17fc1af88911272 0x157406485490a96 0x213c02b828d0abe 0x340430c40c98c0e) (w 0x17ec2a482230e3f 0x157c2ae80c91176 0x298c45d40c980ae 0x151c681c5fb19f7))) (q (q (w 0x32425e855f0aba 0x298c38f88ba9a0b 0x3241118545097a 0x152202bc0571a0a) (w 0x32425e80571a06 0x22ba02bc55f0aba 0x23b402b80c991ae 0xacc46b88b68a8b)) (q (w 0x23b402b88af0f62 0x340e1878bae8e3f 0x32ae3018cab0ee5 0x17dc4964d05851a) (w 0x1634654492d914e 0x21ac2a9863317fe 0xb9a684c057115e 0x34465438d0f88ca)))) (q (q (q (w 0xc4c1888abd1a11 0x1da442785f91106 0x3426301876711da 0x1f4449c819b0e3d) (w 0x180c3b3828d1a06 0x340e01181d08e3f 0xba409d82c90465 0x66407e81070fa2)) (q (w 0x196c146893905c6 0x180c38f82b90ee6 0x22444968d051a12 0x2f743e842c9909e) (w 0xb4c36480d300ee 0x18c1158229005a 0x342438f82c10592 0x1a044488d05061e))) (q (q (w 0x213c49686030ee6 0x95c12d851c8593 0x3ac08a813a8e3f 0x66c3e887ef05d2) (w 0x151445b82b30f62 0x213c14689390332 0xb2616486030ece 0x1f44039819b0f61)) (q (w 0xb4c07180eb0d92 0xc8c49c830f005a 0x1b4c164822b0452 0xa3442786030ee6) (w 0x1dc5e686c8805b 0xc440fa8ca88457 0xc8c17389e708d2 0x1b4c32d88d10e0e))))) (q (q (q (q (w 0x1e4c3c5878d180e 0x227431b88b711ae 0x22442158d0b020e 0x154c30d86190bfa) (w 0x15c457828d10d6 0x337c45b42c99a02 0x3416175884e8a8b 0x18dc2a242c98592)) (q (w 0x2244685889d0a8b 0xbac496861b1386 0xa341648883109e 0xb445d8057115e) (w 0x3ac0d281448593 0x213c3f78ce90452 0xbbc68086190bbe 0xb445d82c90fa2))) (q (q (w 0x22746858028805b 0xbc42f986130c6e 0x91415b828d0fa2 0xe2a164c8390496) (w 0xd7c3e88d098116 0x227444889b91a16 0x186431b85b90bfa 0x28622dcc28d0c36)) (q (w 0xfdc212889d098a 0x17f430788910b76 0xbb43e882c90b77 0x157442785f30b72) (w 0x91415b82b50ab6 0x15c45781ef0496 0x15742dd42c99072 0xdc45cb45bb8ab6)))) (q (q (q (w 0x342c448843d0676 0x184c2f68637113a 0xb1c17687d10b76 0x149c63f85b90076) (w 0x7bc16485ef13f2 0x157c2ad881d0ac2 0x20e402b88af051a 0x92c12282b7056a)) (q (w 0x2bcc17042b5805a 0x25f43b9865b03de 0x193c37142c98ece 0xaf423283db06ca) (w 0xb9c3188041003e 0x33b417082c9042e 0x1a8c32d81ef0c66 0x18143b388ed0ee6))) (q (q (w 0xb441c828d10d6 0xad445d8057115e 0xaf43218670805b 0x16e62508624856b) (w 0x196c0f78d11185d 0x16ee3b3897d0ee6 0x1812338c30f0645 0x177c16a481d8592)) (q (w 0x196c68749b98b9e 0x1dcc1648a6d1433 0x30be3058af383de 0x81e0298225040d) (w 0x149a112c05f18c9 0xb42af855b043e 0x92c1024c658bea 0x1d4263fc057005a)))))) (q (q (q (q (q (w 0xc4419347518d5e 0x96424183b9148e 0x147c28d8bab09de 0xe241c5833f07ee) (w 0x81c146886b0342 0x1dcc369850b0496 0x1dc43908769118a 0xacc3d88a8706be)) (q (w 0x25f453f8581116e 0xb40f2860b0ece 0x15c4578c65114e 0x24ec44e432798fe) (w 0x16041af88b7064e 0x1d9c4be8a7f150e 0x31fc63288a70c16 0x92c016820703ca))) (q (q (w 0x822193c057115e 0x81c20f838b00be 0x1ec602b824b005a 0x111a49dc21f0a51) (w 0xcfc25e86391492 0x171c1fb893b12c6 0x29fc29c85ab114e 0x1ec445b82b70b02)) (q (w 0x245c4be88ed0eb2 0x182c3b487670ede 0xa342ad824b048a 0x22bc300802d03ca) (w 0x916193888300ae 0x22723d8c6d31401 0x332c41c4245848a 0x157c2ad892d0bee)))) (q (q (q (w 0x144c01681e5051a 0x182c3b986a3109e 0x28062c289549277 0xc9c125820715f5) (w 0x1d9c4be8a8706be 0x22bc49d88a70c16 0x213c16981e500ae 0x81e0168223043e)) (q (w 0x220c103830f1425 0x9143058769064e 0xb402b824b040a 0x91618789de840f) (w 0x41c28c4327894a 0x270c10a88910fa2 0x22ec14683271106 0xb410f8223040e))) (q (q (w 0x334a193c30f01a6 0xc9e1938519833e 0x88c103861b1175 0x22ec1468545005a) (w 0x15c457892d040e 0x14640f282c48a8b 0xc9c2f982d50572 0x88c10f8545113a)) (q (w 0xb1610388bb005a 0xc9e16c85df0c31 0x81c45d85f3058a 0x213c016821f0446) (w 0x15c016824b040a 0x157c2ad86fa805b 0x15742fd8cd080af 0x15a102c55f0496))))) (q (q (q (q (w 0x1d5c66488a70396 0x81415088af03de 0x16f445b8d051072 0x186c2ad855d005a) (w 0x87e2fe8618840f 0x3084472877d0c69 0x20e2162c4c5020e 0x126c4e645198542)) (q (w 0x177431984590f22 0x16fc1fb891d01e6 0xb410384e30c7a 0x2244262855b0aba) (w 0x13a22a2c5f3043e 0x151444184a5142e 0x138c31e85bf07ee 0x156c2ae802d040e))) (q (q (w 0x17cc10f8891098a 0x15160e5822e843f 0x213a10fc21f109d 0x146210fc21f05da) (w 0x14665298323125a 0x177c18780eb1895 0x23444278519109e 0x235c3c9878b0da6)) (q (w 0x18dc45b85fb115e 0x87e103821f113a 0x87e10f8a2b109d 0x3434472853511bd) (w 0x41c16284c51842 0x20e42a2851c8a33 0x142c2b28cdf0542 0x235c3c588c5005a)))) (q (q (q (w 0x20e40ec80568a8b 0x15140f788a7109e 0x1e4c32d82e703ca 0x227431b88b711ae) (w 0x22bc44881070a32 0x81c30c85fb0bfa 0x1516680821f0fa2 0xbac41c85190051)) (q (w 0x22bc2a2821f0fa2 0x1bee2af855d009a 0x213a496c49f148d 0x2a9a37dc5130df6) (w 0x1fbc4418b3317b2 0x14644488435087a 0x1f442b082c70bda 0x1514308860f043e))) (q (q (w 0x157402688af040e 0x15c2ad855f13f2 0x87e42786fb114e 0x81441c81b9115d) (w 0x18dc45b854505d6 0x213c103821f113a 0x22bc1508cc8858f 0x151417582051072)) (q (w 0x87c44e8637116e 0x229c02b81cb040e 0x14e202bc84f058e 0x231439d8bf9041a) (w 0x1cf43c788d6840b 0x8360768bc0840f 0x87e2b4856712a9 0x18cc47088e50ef9)))))))))) (q (q (w 0x258a2a2c107058f 0x81c39f4561936a 0x45452a8b388acf 0x32b45294569835a) (w 0x235c49a83228c1f 0x156c2ae85bc8df7 0x1314678473d805a 0x147c5d0851a8efb)) (q (w 0x131c2c5862e926b 0x26d634881d09277 0x1d0a1d9c4a10765 0x107c31d49cd8c92) (w 0xb42ad855d0b7e 0x22dc39e88b700ae 0xab7 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3099350253504691224580),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(20,8412530502476195242009),(22,1925297),(25,125355601207437),(38,1121527164602957921),(43,2040043),(44,8191250680721137983623),(98,155037179535383),(100,210022493372529),(103,26390829465622),(112,125908376821907),(147,1396136777420578825),(148,3449113),(169,1126021967399051411),(191,8228238752157246062732),(220,62129320009769),(221,6287809451552621355508486398590980),(222,114861382597533571098312748),(223,54710129053215347442876561),(224,1337628469735735332),(232,1315075283132653572),(233,1315106070062211076),(240,810742502202318980),(241,1026915284316102788),(245,2150190453584585897409895756611588),(248,544997683828695065),(252,10847144907794660253702),(257,95668787273862),(258,8539926918379562255679575762018345),(259,24093007975),(260,126455515504774),(262,1121513419298078873),(264,13959757895),(265,10920927381589449711621),(266,1121513417351659673),(271,2292182188181463838263381710028846),(274,1108003719927357575),(277,4766898626692301447969743794413700),(286,1806001728584532012),(290,12684328992),(294,207263780880409),(296,6789217058628868120709),(302,1085498366040055973),(304,77380144857965164662227148),(307,508963389520461862),(308,38884422116383384638206446840648482964),(310,1067474069577007252),(317,557135889458790364289495687303),(325,7010555477762455486575),(328,508966137829384233),(333,18611342099260499994968268333337944110),(346,25994340321629033595977732),(354,60479649800217),(355,6308945942),(356,207264854622249),(361,846777897163456660),(366,846777897163497605),(381,1878034033922162714),(384,103915929829531),(387,8191138083033805144206),(389,67),(396,828755250907390100),(398,1564830),(399,66800826099900788803485832),(403,9187577528183652909204),(406,80273342496835),(410,218259904036963),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(418,1459212463857246212),(419,1459221259950268420),(430,1026937276964839556),(434,1468220762757849094),(435,1468229558850871302),(446,1035945575865442438),(457,1108007568553951367),(458,60150036960040899428024454),(459,15053020595190753755202),(461,923326993851793540),(463,932334193106534532),(464,55531914534989),(466,986377388634980484),(467,20804427814),(468,119860593524899),(473,186923084324932),(480,127008022667411),(486,16108069005),(495,1261030437799796743),(496,1022653928924204386568060395590),(497,1603343596663906372),(501,609134207402548785087855706262),(508,123314603042287727034376258),(510,12987016787981436035104),(550,3726625153942800531476),(553,8302025739450421870751),(555,120960574849172),(558,9003002017000365523125),(559,1130537661654278292),(567,990910129817165977),(568,12950091770787864870978),(571,122060220711062),(574,123709488226454),(579,1531276106215890964),(580,15385007946422381330458),(586,936832844864536709),(590,1585320401255964704),(593,1585320401323090000),(622,21476286524),(630,12986944727638753280032),(646,222108194734179),(648,15436906723),(651,15237501552774313558053),(652,56631359103001),(660,129757741613220),(663,1261055726567235604),(672,1531277205459083284),(673,235303072473180),(674,6308945945),(677,130857387475110),(679,1031423831812808851),(685,1925232),(688,4169428083102863474758),(691,62129320009798),(692,571996308418521753707340882073),(694,2292182188181057955849465059819566),(697,13429734148748914294828),(699,9003096601389706944685),(700,4949494796088970878297956299374724),(701,131957301805228),(702,130307430383788),(711,13503521126143398363182),(716,131957436235982),(717,131957436039342),(718,131407076245678),(722,106389641590200916993515552),(732,208914457780309),(733,113945723074670930222719001),(736,981902380337037398),(742,229254751731762),(747,1540282755446382614),(754,9261364504478491115668),(774,544961945942671368),(775,62129185456176),(778,9445854497302811943065),(779,1153058408234393753),(781,17181909176),(782,1121489226686472340),(784,7248527420),(789,3449189),(790,208919893737564),(799,1751936540138848260),(800,391858252255903769),(801,1769950938648330244),(802,101716705206406),(803,1112523263144796308),(804,1751958533056086060),(805,1823994134176776196),(806,1544752266052026376),(807,1842008532686258180),(808,7748447747163028619411),(809,27985281116),(810,828750302635278471),(811,1769972931565568044),(812,3481897),(813,3547447),(814,436899746758918176),(815,136904701288617),(816,19948751844240868136501252),(817,3252489),(818,3350793),(820,3252501),(822,3318037),(823,3350805),(824,21476384816),(825,3252503),(826,3350807),(829,1031448573777313925),(830,27716272150),(831,3514649),(832,3547417),(833,3219739),(834,3318043),(835,3350811),(837,3350817),(839,3252517),(841,3350821),(843,3252519),(844,3350823),(845,3800484181232660586504),(847,3449129),(848,3210116313278843133972),(849,3547433),(850,1860019635412680730),(851,14352044320389790793794),(852,1540278906014556182),(853,14499618272979467206722),(854,1855536378965319712),(855,1842030525603495980),(859,11252991316006586122306),(860,210014103674967),(862,3449143),(865,29058547750),(866,14942340130748496445506),(867,1121517267924459668),(868,129202415255684),(873,3547457),(874,8117414159882596286597),(876,262473514794756239832709087236),(877,3318085),(878,3187015),(880,3252551),(882,3318097),(883,80273342496875),(884,14610298737421724516418),(885,756685010740740136),(886,1026900988382969956),(887,954843394345042004),(890,1080944183911415920),(892,229255758520412),(893,62129319673904),(894,1535786853340037188),(895,3514709),(897,1333157302144147492),(899,3449175),(900,1544791303614152742),(901,3800421137436423536662),(903,963850593599782998),(906,1035908187637710950),(910,53332622934048),(911,1603336999258267693),(912,3514721),(913,684627416702812184),(915,1008886589873487968),(916,98965845491844),(918,15385071001765033975876),(919,197369921331294),(920,3481957),(923,101165808427141),(925,3449191),(927,1612350795918647366),(928,2941239),(930,2271899778577775274351287710793772),(933,2271904729128194831414527776571396),(934,66524480405536),(936,1652879341253935148),(939,508963389520085030),(940,3481969),(941,1085494518890045575),(944,227055728476210),(945,604183654732200676538203685012),(946,1117012568181407864),(949,3121273),(950,1153045214430232671),(954,130305886814344),(955,1085493419378278533),(957,73752924623181824370901077),(958,1540284404713701401),(963,1724940787072729168),(964,25300533280),(972,9003042556543770403012),(973,8120664096),(976,9187532518028922773672),(977,131956831846511),(984,29059588128),(988,6789163015433339715732),(992,125908847091925),(993,66528037044241),(1003,761196308224721044),(1007,1108007568822427798),(1008,86871217586308),(1018,1153045214430617760),(1020,1585320401323089945),(1022,999917328669024391),(1023,7859263343234412232836),(1025,51682885672982),(1026,13577312604387992510512),(1028,13154451527),(1030,1153054011731836977),(1032,1153054011731607661),(1034,123706870472837),(1036,1873545279245434905),(1038,66527366266921),(1039,1121518367436087446),(1041,815235655193903188),(1045,127008023158934),(1056,3129583),(1067,20805214230),(1069,9002857885867424759941),(1071,1747442840008957956),(1073,9002970490152766840979),(1074,131407076245681),(1075,544953148775776276),(1076,66526292500502),(1078,262468981064678267941168398340),(1079,27808430103891370167156756),(1081,126037305911851280644087876),(1083,1116972980930379896),(1119,2892057),(1120,779213455983067284),(1121,636376444459064147031975338120),(1122,3416421),(1123,1607847196761096240),(1124,1103494072113733764),(1125,3383639),(1126,3383607),(1127,29319919527918515347783700),(1128,3416445),(1129,486442092378890272),(1130,8117414157133750108307),(1131,25636511847),(1132,1121518367436087431),(1133,1333122117772058660),(1134,3440734),(1135,6308642854),(1136,2809950),(1137,123710025072820),(1138,1540282755446104086),(1139,963862685744357416),(1140,105015374364819),(1141,990910129817288885),(1142,3383679),(1143,3137917),(1144,6936791011218947203212),(1145,84122774044758),(1146,1098995421160833157),(1147,117112082702469),(1148,3121521),(1149,1121531563521515689),(1150,8301863582922177691784),(1151,1612349146651205702),(1152,3137657),(1153,990909030104211609),(1154,3448953),(1155,2891897),(1156,6174498848),(1157,53332421550112),(1158,140754200477909),(1159,101715094208552),(1160,3383390),(1161,6308626464),(1162,7932847631706153353351),(1163,3416405),(1164,1153054010859307168),(1165,1108012517094514854),(1166,136905708183736),(1167,127008023134358),(1168,3449173),(1169,23019241566),(1170,1099002018432434381),(1171,2793593),(1172,720660063086346249),(1173,8892344075504718553248),(1174,274853822140296724579724247084),(1175,8449559153044570308740),(1176,140754199945385),(1177,8523364128893101547655),(1178,107605171299158485924904964),(1179,2629753),(1180,8120565792),(1181,210013633912911),(1182,62129319575584),(1183,7382368288),(1184,508963389520183334),(1185,8302025743298779676831),(1186,1013422626436186257),(1187,101165338640520),(1188,9113790554088039424148),(1189,120960574922900),(1190,8191070525740457050254),(1191,1153054010859290784),(1192,1153045214363123867),(1193,1116976830227611732),(1194,262470492037476332793191841836),(1195,9002970478057333629075),(1196,968383332164452484),(1197,15053034108739421585474),(1198,12080914585),(1199,963872035351216168),(1200,10268876884),(1201,210014305050718),(1202,8120926268),(1203,13758939272),(1204,30528992889958886600376340),(1205,1108003719927292039),(1206,60479448154144),(1207,10805780576),(1208,101166412488840),(1209,3449209),(1210,1787965337627713540),(1211,557140120735975912753513250836),(1212,8634107674520225783943),(1213,1013428126947205270),(1214,3383655),(1215,1013432526134640680),(1216,954872534489899095),(1217,1819512527466643500),(1218,62129789771824),(1219,131407076188334),(1220,9445818464105330745541),(1221,123705863897112),(1222,118207768879236),(1223,74357940935342691024781490),(1224,8117553784115428581524),(1225,14295867540),(1226,1108016365720846471),(1227,720660063086346385),(1228,1099004218328064164),(1229,25503309884),(1230,3121463),(1231,1121512867863625752),(1232,3129567),(1233,828755250907390085),(1234,216195324652552200),(1235,1612350795918647337),(1236,125909249728676),(1237,74357940935341590908985522),(1238,720660063086346375),(1239,13540387581146570522690),(1240,2271904730338006202848682145497134),(1241,8449455565305607004329),(1242,1819478441398149124),(1243,53332153114694),(1244,1112492474403037348),(1245,3137847),(1246,1071983720075550886),(1247,69288159443513386879915960429847920646),(1248,73753330487615982296203460),(1249,136903627808952),(1250,20804984870),(1251,9224371956933029675167),(1252,1612459098283761702),(1253,88520887771160),(1254,1643872141999194156),(1255,3514711),(1256,3210102802481169088534),(1257,114362363814021),(1258,140754199847065),(1259,720660062951104521),(1260,140754200461543),(1261,436900847075950624),(1262,7933032305682778628231),(1263,6174507040),(1264,8191075032088595030158),(1265,7248248864),(1266,74357940935341591244529842),(1267,25502294061),(1268,1720583986340569148),(1269,1085498366040080493),(1270,208914793406556),(1271,12987016787982039646225),(1272,175928370397209),(1273,1153045213625295008),(1274,73752924623181820545638420),(1275,1787965337157812228),(1276,1121526064957112516),(1277,8191210144476133793927),(1278,77380144857965164661964972),(1279,208913383923781),(1280,18777597050402363529304283675741339692),(1281,1531305793096949828),(1282,1121531561441042585),(1283,25503309916),(1284,1783483730447679532),(1285,486439342995816468),(1286,1053946228801650850),(1287,62128581353504),(1288,1108007568553975958),(1289,229254684647484),(1290,9002839869819446468756),(1291,2891870),(1292,1950110871292796966),(1293,18857984032),(1294,29319845686869884097691656),(1295,171154379704025096),(1296,1535741218305245192),(1297,1540284404713824326),(1298,1121531563521417369),(1299,27808430166941764950343700),(1300,508966138433749040),(1301,136905707921561),(1302,120960574455877),(1303,1098996520874180756),(1304,1121489226619363476),(1305,15237506057473788264470),(1306,62870636662092569238446216),(1307,1153045214363574432),(1308,1121523316177813670),(1309,70730019589193056174588066),(1310,9076811512392852299974),(1311,127008694296791),(1312,1544796801507835942),(1313,131957435981998),(1314,8117414164280978440340),(1315,33551491928950896100589612),(1317,2941038),(1318,62129319755817),(1319,828759099802157095),(1320,12617996332615759978518),(1321,208914793406524),(1322,828750302635278469),(1323,136905708314808),(1324,136904701681848),(1325,136905372737720),(1326,1013431976714674336),(1327,544987237797502998),(1328,9224227824150620029087),(1329,991326),(1330,544986138285875220),(1331,1080990368634101844),(1332,1035945576267300947),(1333,1108012517093875847),(1334,3088478),(1335,968391031027835033),(1336,508966137695436848),(1337,1022420481855627428),(1338,1022418282630906004),(1339,8781690634858913120422),(1340,208913987936333),(1341,62870636594538024132477063),(1342,1031425481885761669),(1343,1612349146651205670),(1344,3375225),(1345,127007552766087),(1346,131951059410985),(1347,1612345298226036774),(1348,71939277558301698171330705),(1349,495452590437023782),(1350,1108016365720871110),(1351,9002970490149545255045),(1352,25636380763),(1353,136905574113464),(1354,7822234720708013883476),(1355,1612349146651205673),(1356,1026942225304035460),(1357,262463237744553761983627837444),(1358,202317723689008),(1359,1540340480276619286),(1360,7932901679850289528979),(1361,118209647992979),(1362,1396143374490345493),(1363,53332622876697),(1364,270233571506176008),(1365,1026940575633997924),(1366,270233571506176020),(1367,1098999269653364917),(1368,9187577547977009856693),(1369,1720510312015872150),(1370,20803928083),(1371,20803952659),(1372,1612345298024710185),(1373,132506252247176),(1374,229254953082957),(1375,4949472500775113761823840770670740),(1376,9150589481488032718968),(1377,7674638256168252801157),(1378,936845490254913669),(1379,7674638256169192398983),(1380,122060220391559),(1381,127008023118020),(1382,1080995315497418888),(1383,1585320400853270560),(1384,1878063173799256149),(1385,66526963433497),(1386,120960709206197),(1387,968387732626989206),(1388,74961075454362627395952760),(1389,463924642386853910),(1390,127008492937429),(1391,25635987503),(1392,7674768869354546274440),(1393,3129451),(1394,208913383694381),(1395,13134568224769045602309),(1396,277330608654923736974124138512),(1397,1837515932202229766),(1398,20804231206),(1399,195720251220004),(1400,68916594074378699415814276),(1401,207264854761513),(1402,170427591024662),(1403,25502244956),(1404,208912914194509),(1405,1026937276561793160),(1406,1826937),(1407,1116968032187777040),(1408,25502122043),(1409,9150242661430939549736),(1410,6491064393341687868195022208966678),(1411,1585320401457348633),(1412,1612345298024325127),(1413,1612345298225864751),(1414,10330559509787811454981),(1415,544994935318528068),(1416,544994935452770340),(1417,6896281739058667973788143892611076),(1418,108211847827261846859669536),(1419,544953148775759880),(1420,544953148775776264),(1421,1459212464192790532),(1422,1603340847884836932),(1423,1603336998922854436),(1424,21475319840),(1425,25636462686),(1426,13134536697925876686916),(1427,923346238124064922),(1428,1085498367919128721),(1429,1108016365720871127),(1430,1612345298225651719),(1431,1085476375001964680),(1432,1720568578212225056),(1433,108312969494662),(1434,1080983771162443888),(1435,10920657160112907026437),(1436,8523395679379461947524),(1437,25636380751),(1438,195720251220036),(1439,544996034964373542),(1440,2941049),(1441,72845418376549429549342860),(1442,68916704534140921744228452),(1443,70730204196258027511496836),(1444,462801633311871895403208335077465005277188),(1445,15053047628335000698926),(1446,29059604502),(1447,1589788262325731336),(1448,1819512527466668073),(1449,131957436063918),(1450,122060219670551),(1451,127008023117960),(1452,1117025213370474616),(1453,9002970478057132277924),(1454,1585320401323024416),(1455,1098995421161226421),(1456,14610298741271156064322),(1457,1860038328989302806),(1458,13209309965288424726560),(1459,3383406),(1460,1085491220019617913),(1461,1585320401457291296),(1462,12986944727638081798161),(1463,1098981675520925859),(1464,9076798001593969074199),(1465,1265564827913945120),(1466,74357461301979076122427542),(1467,1121514519010910301),(1468,15385093519763506372676),(1469,32988704538646),(1470,118211795656837),(1471,114362967720069),(1472,13758505093),(1473,127008492937239),(1474,1108003719927685279),(1475,114362498031751),(1476,118211459817607),(1477,1026937276561686660),(1478,1121514519010910367),(1479,13960265861),(1480,114362498228377),(1481,9076838540037124849798),(1482,170428396429350),(1483,132504439890055),(1484,1468220762757849127),(1485,1026937277233332422),(1486,1607835650211070020),(1487,9002839869819446263845),(1488,1315111017260556292),(1489,936857587298803845),(1490,12544240884268098854917),(1491,544988887534764064),(1492,9187532518029124100264),(1493,544988887400448032),(1494,959375034069352613),(1495,9002857884217955917977),(1496,1153045214564835488),(1497,1153045213557817503),(1498,549707643026093256057979797638),(1499,557139212270719285252192338054),(1500,1013431976714698905),(1501,210563054059570),(1502,828750302635262097),(1503,1035950524204638342),(1504,1121513419298078868),(1505,828761847977156741),(1506,6198822165229935296552),(1507,1153045214564450397),(1508,1085493418036592804),(1509,29319919527919614859411478),(1510,7932928713543084351635),(1511,7342560826347343609896),(1512,13577312604388260708369),(1513,7785255666367503343748),(1514,6789122482486937452679),(1515,3732411552146916763740283639742504),(1517,828750302635262087),(1518,1261055726097432584),(1519,544988887534764112),(1520,1153058410180960440),(1521,1099008066954502308),(1522,1121526065091354820),(1523,815243901531111464),(1524,170430141087763),(1525,1121527164602982497),(1526,1540282755446358041),(1527,508966138433749072),(1528,1013411081497002132),(1529,1153054011597529264),(1530,32644723813297375276466196),(1531,1445703314645237782),(1532,1603340847884836900),(1533,436899197472735254),(1534,1711543786435616800),(1535,991342),(1536,1540278906820018201),(1537,1013431976714698911),(1538,72846488530926476014780590),(1539,229253879316557),(1540,544986138151632964),(1541,3088695),(1542,2435078315666797805572),(1543,8120582166),(1544,136905707921577),(1545,1008928925903593630),(1546,1098999269653364869),(1547,1121517267790217349),(1548,1400676115538296870),(1549,73751743860435318383739014),(1550,1261061223655587860),(1551,72846193301955953478926468),(1552,23019135063),(1553,6678482550991082406036),(1554,1153045214564941977),(1555,8892253978219376681096),(1556,828755250907390102),(1557,959381083127947397),(1558,14765695109),(1559,66527366406185),(1560,981901280825409620),(1561,1013431975909367967),(1562,8892091843135501639816),(1563,1108016365720846543),(1564,8264857501485405077600),(1565,8449455562006065258644),(1566,175924612169745),(1567,720660063086321797),(1568,127008962683044),(1569,130857387704535),(1570,954847243642388564),(1571,1099005318040944804),(1572,9076838540038265700486),(1573,9187325324955051303060),(1574,391849453008625668),(1575,74357461301979076927676551),(1576,720660063086346373),(1577,1040449725517054102),(1578,125908377288852),(1579,9224385468831423414426),(1580,131957436039345),(1581,828755250437603476),(1582,25502122029),(1583,127008023019656),(1584,1085491220154384544),(1585,1121530463808921815),(1587,9445818464105330450577),(1588,1108007568822427783),(1589,1108003719927685270),(1590,11438233373678686634002),(1591,716156463458975889),(1592,1076486769141743812),(1593,170980635459634),(1594,122060220457095),(1595,1098995421161300116),(1596,25636380759),(1597,8191322730618124664967),(1598,1153045214564941983),(1600,544997684097597508),(1601,8781650092015765151889),(1602,118211392823431),(1603,9002970475858109022372),(1604,123709487833223),(1605,131957301805245),(1606,8121098343),(1607,86871083065377),(1608,86871619936289),(1609,981897982155882520),(1610,1053966022494265479),(1611,1153045214430625945),(1612,227055460081689),(1613,1098999269652856979),(1614,1085493419378417797),(1615,484580867991042345405566264820243863289892),(1616,6789122479188201341073),(1617,30830486412040401280090116),(1618,9002961468658854166676),(1619,125908511531156),(1620,262472003526792244406432153644),(1621,8120664112),(1622,25568968752),(1623,1585320401457225760),(1624,1008926177124515936),(1625,4058720595963330338840),(1626,262470492037476332790507159556),(1627,1697917539570728982),(1628,130857387319462),(1629,262472305979671137239970709570),(1630,207265526022223),(1631,2435078316766510759940),(1632,119687567288493311217205314),(1633,13503521126143398363185),(1634,1067476821644779680),(1635,120960574496901),(1638,27716755543),(1639,8120967255),(1642,262474119257666047147430658054),(1643,828750302635278483),(1644,828750302635253896),(1645,115456216207842022686933036),(1646,27716886631),(1647,62129320009776),(1648,4464548965584470220817),(1649,136904567349432),(1650,25503178812),(1651,633900262370426432755996614704),(1652,9002839869819446395033),(1653,129207045922967),(1655,130857387212871),(1657,1657386792662114352),(1658,103374594950228147397926934),(1659,1108014716452544537),(1660,1540282755446358035),(1661,16644923486),(1662,95668787273879),(1663,9002826357370357186621),(1665,1315075283132653589),(1667,841827035218026043280617299989),(1668,114362498097297),(1669,53332152811545),(1670,53332152991766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692197,get4 s2692197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29e44aa848314c5 0x32f431283110b12 0x159452985a90b5a 0x1dbc3ac886b0aa6) (w 0x234402b88bb13ce 0x15c67d473d8ed2 0x29262ff8b2a916f 0xc8c1888ca91122)) (q (w 0x16b42d5856b0b12 0x1b4c43585530aba 0xa843b787590ee6 0x182c3b488d113ce) (w 0x2cae02b88bb0ab6 0x126c31285a117fd 0x2cac5ecc3f70a06 0x1da446888b7097a))) (q (q (w 0xa8439e88a70332 0x156c02b88bb0c16 0x1cf467388ae8e7b 0xa8402b859f0332) (w 0x18e4194855b1072 0x1b4c44e859f0542 0x156c41c860b0ee6 0x189239ec0571176)) (q (w 0x7bc29e48a78952 0xf542c385aa8a7b 0x31961d78cba9657 0x1f4263fc42109fd) (w 0x332602b88bb15a6 0x332e50481ed13ed 0x20e439e82a11991 0xa84191473d8ab6)))) (q (q (q (w 0x13bc24f83f89993 0x4143274cd189d6 0x162450441018202 0xa741914cd392ea) (w 0x17fc67b4ce78626 0x33b602b88bb0fa2 0x33c603786631411 0x33d20a5c14b0d49)) (q (w 0x1a9608380450086 0x193a67ac4210a05 0x148267bc397156e 0x195c34a4cfb83a2) (w 0x12c0fc82bb0d2b 0x2ffc17382e30b12 0x154c4f3824d11ae 0x1f442ad873d0416))) (q (q (w 0x1dcc32d80571176 0x1d9c476876911a2 0x15c45d860b020e 0x169a39ec8910fa2) (w 0x23442b58625075e 0x169e3b787590ed2 0x1d9c4768ced0191 0x15c45d855b0c0a)) (q (w 0x1a540fc40c98e7a 0x15ac40286248ab7 0x154c19183111952 0x1d643b986d310d6) (w 0x1da446889e70ede 0x1d9c47686310b12 0x1a5602b88bb0c0a 0x1a542d18bc70c49))))) (q (q (q (q (w 0x1da4468859f0c72 0x18143b388ed0c62 0x168e25e80571176 0x86c085801f13ed) (w 0x9d41738be9042e 0x1aac3a4858f1986 0x196c43585530dd2 0x10ac60345538d46)) (q (w 0x13c04580aa8d2b 0xe8c12580f3027a 0x6b412583070192 0x6c3a5473d8192) (w 0x1b2415e81e703da 0x43c08982e305ce 0x1a54441873d01fa 0x1da44358af30aa6))) (q (q (w 0xf7425e87730cb6 0x6b42d184c90c62 0x23b431980c90fde 0x15c45d86050ece) (w 0x4ec03b80aa8aa7 0xba41d1824b037e 0x32418380eb0192 0x75c11640ab8496)) (q (w 0xb9c36481e50106 0x2ac07e810f0226 0x6b42a9883905d2 0x196c064802d0fde) (w 0x23b431984bd0ee6 0x15c45d86050ece 0xb241b788ae805b 0x18cc25e847706be)))) (q (q (q (w 0x1d9c476802d1122 0x2ae02b88bb0c0a 0xba40a18a550455 0xb444880ab1072) (w 0x33ac06440ab8192 0x6cc01688910156 0x26f4457402d8192 0x2274016884e8157)) (q (w 0x6fe2ea8478805b 0xb9a115c5ff1421 0x131445b422d83ca 0x3ac611402d805a) (w 0xe8e2538b6c8497 0x15740f281ef0155 0x14ec45740ab8abe 0xb841af836f0b92))) (q (q (w 0xb444880ab08ee 0x1d9c4be88b7097a 0x22ec30587730cb6 0x68461e405780ae) (w 0x15e02b88388157 0x316a2a9c4a512c9 0x15c06482e901d6 0xb44488ceb109e)) (q (w 0x12c10d402d8192 0x1f8202bc367008a 0x66c3e140c98352 0x740e7821c8abb) (w 0x168e02286608abf 0x404327836308d5 0xd0459284468d93 0x1d261ed862e8e7b)))))) (q (q (q (q (q (w 0x1ba3a5c4cb08ce 0xf643a447c38336 0xe5c332806e8e93 0x1f460d487da80df) (w 0x111a3f7c5710c4d 0x155c65a48058682 0x20e60f78a9717d2 0x1b7c1078aef0d55)) (q (w 0x20e4651836717d2 0x121c1da83430d4a 0x196c224844b17ba 0x231448b87730d02) (w 0xf64185897d0ed2 0x41c2eb842b1802 0x83e30487671196 0x35406b83d91945))) (q (q (w 0x20e60f682e68dbf 0x196c10785bb0dbe 0x10ac600830b0ee6 0x1d9c46581070bae) (w 0x1a94037420f8c12 0x121c1da83430336 0x1124225852f17ba 0x10ac60083d90616)) (q (w 0x6ea037c1070bae 0x1cf41cb848318ba 0x231428583630d92 0x30041ec830b11a2) (w 0x35c08385d70856 0x232c41b806f01aa 0x1a043b489170ece 0x83c30487730cb6)))) (q (q (q (w 0x16ee1858ca28377 0x175c2158c0107b2 0x1bc06a80d7020e 0x245c3b388cb106e) (w 0x1dcc32d86810ed2 0x1be0dd820f0c12 0x1bc0ddc04b05cd 0x196c46581071802)) (q (w 0x10ac30487730ece 0x83e025821880df 0xed41a186a519ed 0x11242258bdd090e) (w 0x175c2158c0107b2 0x41c52f46df820e 0x1a9c3a181bc909f 0x10841c341bd8942))) (q (q (w 0x139c36c889b0f5e 0xf64031806b00da 0x11ac097886706be 0xcfc19783b5020e) (w 0x10ac224844b090e 0x245c3b9868100de 0x18243b388cb0ed2 0xa8410d44e7909e)) (q (w 0xb9c0f68ca290d7 0x21a43b9865b15e6 0x1d9c465846b07b2 0x213c434c42b0c12) (w 0x139c06b80d5020e 0x8640e9821a89cf 0xf6401086d883a7 0x41c441c46b025e))))) (q (q (q (q (w 0x20a4037884f090e 0x232c3b98681106e 0x112422583b50ece 0x18243b489170856) (w 0x121c441406f89ce 0x112422583b50bae 0x220e083884f8856 0x18c4448c53505cd)) (q (w 0x6ec1ec8ca3113b 0x11ac2eb88ed1052 0x1dcc32d842b1196 0x41c03780d501ae) (w 0x1be27386090ece 0x13242658695072d 0x139e02287c28377 0xe0a3e1c3130fdd))) (q (q (w 0xb7c3b047ef883e 0x255418881bc915f 0xc4431341bd8942 0x22ee1508a9c916f) (w 0x8724dec01d166d 0x32fa10ec01d0046 0x29560248a118616 0x1ba252fc0a100c1)) (q (w 0x83a54ec4a90942 0x10410c420f808a 0x83e107846b008e 0x74c1a386db0d21) (w 0xf642358041008e 0xd1e00086d90002 0x94592c30b0db1 0x2ad60848ab4966f)))) (q (q (q (w 0x8641b382df08d5 0x1d8432780270042 0x232c215850d156a 0x8410c42df8996) (w 0x8665f4864f004e 0x1dcc32d8ab510d1 0xc2c0128c4d0c12 0x2db6287852490d3)) (q (w 0x230a127c02d049d 0xb44fe48c3805a 0x28360168a0c93fb 0x9824e0c02d1381) (w 0xb40064261805a 0x4e0168012801b 0x28ea00bc02d002d 0xb45a34a3b805a))) (q (q (w 0x25e60168978968f 0x2ea23d0c02d0f41 0xb464a4ba9805a 0xb60168268978f) (w 0x362134c2bb0ec1 0x335261ecbe9137a 0x193c0dd4c9587b2 0x18c414c8cc2997f)) (q (w 0x303415d821d1952 0x79c3a78ab50ec2 0x30f4362833503da 0x6ec2548a9d0cde) (w 0x1da4037830b0856 0x23b43b986a30cb6 0x298c24186090ece 0x7bc16f41ed8416))))))) (q (q (q (q (q (q (w 0x1ca210cc2190dc2 0xd1c10c4299801a 0x10ac0dd8a9d0d8a 0x298c26584c90616) (w 0x1a8c32d84a90ed2 0x180c3b388cb0ee6 0xb7e15085ac8433 0x18c4223855703d9)) (q (w 0x10ac265886915e6 0x23b43b4891714c6 0x112a0f6c6090ece 0x245c21584490432) (w 0x2b8c0f686090ed2 0x7b6304876711da 0x86610d804108d5 0x145406c80c30ec1))) (q (q (w 0xd0c0dd86250cde 0x1d9c48b88d1088e 0x298c21586030ed2 0x7b4105806f0616) (w 0x7a410c40c394ca 0x1a9c3248b5107b2 0x36460686670cda 0x7bc64a41e98616)) (q (w 0xc0848be908d6 0x1dcc32d830b0856 0x1d9c4658769157a 0x298c24181ed0c0a) (w 0x298c1858cbe8433 0xd0c06182190ed2 0x20e219ac1ed0c0a 0x1dcc32d83350216)))) (q (q (q (w 0x52c32b43358c0a 0xc940d186890d06 0x30342af828f053e 0xc2c28f820f0b92) (w 0x1dcc35186d300de 0x12943b388cb118a 0x8641058a630906 0x245c21583350896)) (q (w 0x7b42b886050ed2 0x7a20a5c0c30c46 0x52c01185170576 0x1dcc351806f0ae2) (w 0x120c3b388cb157a 0x30c10c820b14c6 0x245c21583350896 0x52e0f686050ed2))) (q (q (w 0x2b9c188831303d1 0xcd4225814b0c4e 0x10ac06184830432 0x1a8c1058a6300de) (w 0x234446289170ee6 0x1d9c4658769157a 0x25da061c1ed0c0a 0x129444d841f0366)) (q (w 0x2cf457b88b5088a 0x1d6406187cf1176 0x1da43b788c511a2 0x12f4037842b0c0a) (w 0x30e0f6820b14c6 0x3400b80130e29 0x1d9c4768ae28297 0x1bc3de41e98c12))))) (q (q (q (q (w 0x12bc649406f8186 0x83e009829883db 0x18b416d4219802e 0x14ac29485e90ac6) (w 0x3400b86ea8533 0xd1e2e78948866b 0xc6201ec0930079 0x142c28f45158366)) (q (w 0x3f4404846a8abf 0x102c1b583868c5b 0x6940d887968ccf 0x1a0e0d287b88cdb) (w 0x1e6a344c2b30469 0x159429047b98622 0x2de05180b69013 0x20e615482af049d))) (q (q (w 0x112a36fc6df1105 0x6941254869876a 0xb60a6802c8497 0x220e07180f50e45) (w 0xcd245dc34313ed 0xa5449c43358026 0x4041e983969293 0x35c277849d195e)) (q (w 0x2b9e19884c50246 0x2cf6293830f1335 0x1a0448b88cb0dbd 0x1dcc3b487670cb6) (w 0x44c09d46df8c12 0x43c0164be980ee 0x4fc5ed8bd6805b 0x7e434c81ba97af)))) (q (q (q (w 0xb9c29a82750096 0x1a66215846b0c62 0x1d9c47688cb0ed2 0x180c3b9865b1052) (w 0x126c0164c0d8186 0x30c3fb8a65187b 0x30f42234c9580de 0x245c2158c95004a)) (q (w 0x30c3fb86030ed2 0x26b43754c3d80de 0x6ec327801b187a 0x12f441486030ed2) (w 0x20c403787db035a 0x42c07580c3098a 0x196c55a8c0d01fa 0x298c03786030ee6))) (q (q (w 0x35406b864e80df 0x146c0118ba0981b 0x1f2c3e6850b0a3e 0x1da406186989743) (w 0xc2c3b388ed1196 0x1a6630187730cb6 0x188c61eccc30645 0x2e8429088090a62)) (q (w 0x29d459e4ba18f96 0xc8a59ec5f705a6 0x3256189862704aa 0x32fe46b858d0379) (w 0xae41378a0d05b5 0x143413487611952 0x144c2fb81d9197e 0x9401184471742)))))) (q (q (q (q (q (w 0x231448b80c30856 0x1eec037876711da 0x193c3498bff020e 0x42c32d8ab50376) (w 0x1a54362874f0d32 0x325418584cb0992 0x1dcc369876911a2 0x143c3e640238c06)) (q (w 0x32fc2fb81d90a56 0x112c19f83430f96 0x193c64a802314ca 0x10ac34a8bff0376) (w 0x1da446889170da6 0x132c037876711da 0x1dcc32d8ab50616 0x1a6408581070c06))) (q (q (w 0x1f34457853a8047 0x76429585090a1e 0x193c1a187cb0bee 0x1b7c55a84650216) (w 0xcbc1da83970d32 0x34c532844b067e 0x1dcc32d842b0046 0x1d9c4be8769122e)) (q (w 0x132c264806f0c06 0x14362c486308047 0x23f2016c0150059 0x25bc61146df811e) (w 0x1a6403784c501fa 0x298c01180eb0046 0x134426b82188047 0x107c31c850080df)))) (q (q (q (w 0x34c53289770936 0x41c3df81ad0fae 0x131434c884701fa 0x209c53187dd097a) (w 0x30c300842b0046 0x30e61e86308047 0x16a234ccadf0645 0x7a401147d78b12)) (q (w 0x7a607585148047 0x152228aca5b10a1 0x2b9c23348af9486 0x10ac4e787210bae) (w 0x23e647c8a5291fb 0x8cc0638051023d 0xaec654497785a6 0x9c414e8abd0b9a))) (q (q (w 0x160466f878b14fe 0x183c45e427191ae 0x2834117828d0552 0xb3e412830f059e) (w 0x299641c8b030469 0x2094105814f0196 0x27c046868895cf 0x2b9c0b881750796)) (q (w 0x1e2c46b88b28d13 0x1d94329808d0cce 0x126c257835d013e 0x144c0b881750796) (w 0x2a6428146678aca 0x2c0c02e8bc7070e 0x199c0a880cb023e 0xb4434488bd0c72))))) (q (q (q (q (w 0xb3c16e897703aa 0x7a40d485130416 0xa0413f8192859f 0x15fc2a382090ccf) (w 0x1e4c235863106be 0x1b0432d80cb139e 0x79402d82e7023e 0x1f542a284bd059e)) (q (w 0x10ac22081e90352 0x173c07e87f308c2 0x21da167c0230ba6 0x200a54cc10f0226) (w 0x34c4b44ba1898a 0x308e16a82d70396 0x18c57f819b1551 0xc3c50682a9046a))) (q (q (w 0xd72554c8250416 0x1741c38b27964e 0x1a24063811f1606 0xb744bb8ae703aa) (w 0x3f4105841f1552 0x1a260f487d50352 0xa341518aff0469 0x34c50549778416)) (q (w 0x32a465c84a905ae 0xc4c2bf85891166 0x261466f830f0622 0x22f42b289770c1e) (w 0xc2c21584410d12 0x15143f9851308c2 0x1a2601181e90faa 0x32c16b86671419)))) (q (q (q (w 0x16c08f82c1018e 0x1f542a284bd0d12 0x1fcc41281e90352 0x22840118461059e) (w 0x47e01180fd1742 0x183a167c4af0ec9 0xc3c55488bd12ee 0xa0413f81948ccf)) (q (w 0x199e4128a0d0cce 0x82c0a7814d14c9 0x38c5814689904a 0xb7410582d30466) (w 0x12bc053876494cb 0x5c40ba88770796 0x6a42ea82d101a2 0x164593838885a3))) (q (q (w 0xb5c0718b0310ee 0xa1418d82bf05a2 0x82c344818f0322 0xa1653282dd0352) (w 0x152c55e835f1031 0x15fc2c488b312aa 0x261466f83110626 0xa1445e89770c1e)) (q (w 0x144c185842b0882 0x12f433384cb0992 0x7a43ea81070a8a 0xa1601187f30352) (w 0x303415e88bb0895 0x10ac28583630b9a 0xb441694689922e 0xb04071814d05ae)))))))) (q (q (q (q (q (q (q (w 0x7f40ff830710ee 0x1ba423586891166 0x1b0455e81bb139e 0xa140f282e70d76) (w 0x1324265866705ba 0x1f540838545097a 0xc2c21581a903d2 0x1a0a142c0230fe6)) (q (w 0x2e8408387d501d6 0x8c3f982851142 0x1c24600411f823e 0xb462128506850b) (w 0x2eda333c4d70ec9 0x41c5d0415982b2 0x287c0cd8afe8d07 0x8dc11781e500c6))) (q (q (w 0x20941058a0d0552 0x8bc02988768d13 0xb7441c80e3046e 0x1f5434489b305a6) (w 0x1a260ec882503d2 0x15143f984bd18f9 0x2284384c7d50c72 0x19fc4e7884e9033)) (q (w 0x22ee35d86c1122e 0xb5406982b905c6 0x7a440c497785a6 0x2284455849b0d12) (w 0x2d3416c48198046 0x1c24314816d0f0a 0x25dc0ec830f0bee 0x20640f487d50d12)))) (q (q (q (w 0x22ac0ec85f70616 0x21da344c0231142 0x3ac5f4813b0106 0x1fcc3ea81ad0a9e) (w 0x228434480fd020e 0x1f52344c0231156 0x3f408387f30496 0x8c08f86891742)) (q (w 0x92e15c82d4823f 0x1a26376810f0fd1 0xb4a40cccdd0ef1 0x33024bbc0eb141a) (w 0xe6460f49b393ee 0x2e2c11a805f06fa 0x18f450681d70552 0x7a40758baf05b2))) (q (q (w 0x186c461808f12e2 0x23c2ed85df0bf6 0x17cc2308441144a 0x1b4c3af48c3823e) (w 0x147e5ce851e92e3 0x2996318857f0a91 0x2aa631b88d71151 0x1caa573cadf0fad)) (q (w 0x16045fc8b2796ce 0x30040258ca2969b 0x1cac32d88cb05ce 0xb8a5cec1070e6a) (w 0x11142e486530d76 0x35c5ce88090a3a 0x2ebe083842b01aa 0x4b409784e71801))))) (q (q (q (q (w 0x139e083867f139e 0xe5c54e83410a3d 0x35406b8c0d13ee 0xa340e58a4e8a3f) (w 0x26145a68539149f 0x16042858565040e 0x2d363e587cd0fa6 0x15940698b9f175d)) (q (w 0xa8c50d852e973f 0x13fc21087ad0336 0x2e7c505849b0352 0x15942a284bd0996) (w 0x10ac45188b10fd6 0x7dc385452f8616 0x132428f870b86c6 0x41c21585450996))) (q (q (w 0x2eec3184b9f8a16 0x2c9c64f4bb78576 0x2edc40184cb0992 0x2e7a593c1070856) (w 0x17cc06982d90396 0x1bd45e384fe973f 0x38c07a816d0932 0x17644dc82d902be)) (q (w 0x27da0afc5df0bba 0x1b041738ab703ee 0xd0c374866309ce 0x57c0e589690682) (w 0x6a425e84cb0992 0x41c21587f10a8a 0xa74654415f8a16 0x250466f844d03ea)))) (q (q (q (w 0x200c4dc830f0856 0x142c2c08bb7020e 0x1d0453f416d8856 0x72c59381f505ce) (w 0x1604285810702da 0x296c1058b9f02be 0x57e2f986190bbe 0x2adc42780d70d91)) (q (w 0x1a0448b81bb0e0e 0x1e2c3c685450cb6 0x41c0af8aa90f26 0x186c2ef8b4d0a5e) (w 0x10ac30c8a9314b6 0x47c46185f30616 0x328c1a1887282bf 0x26dc31983db0f16))) (q (q (w 0x42c08484c5094a 0x26fa0b6c4a51966 0x18cc3c588d11602 0x424085816d0b1a) (w 0x10ac5d084c51966 0x1f2425287cb0616 0x93a084c15f1186 0xb5c16982bf03aa)) (q (w 0x1aec42b416d941a 0x30340e581bb05b2 0x10ac285870b0a3e 0x41c40184c90996) (w 0x2a4c44c43db81a6 0x2a4a1edc5f307b6 0x108c51a444d8be6 0x6640cd87a9011a)))))) (q (q (q (q (q (w 0x12a4654451f8552 0x2ab451383110626 0x147e215826f0a3e 0x193c27386c1156d) (w 0x1bdc15c85168a5f 0x112c4b48bf51846 0xe5c331852f0686 0x145e21584a9153a)) (q (w 0x1ea4159842314f5 0x145c51381990336 0xb74071872700f6 0x1c2c28f8a0d02da) (w 0x82c22688990a16 0x132c3f3880f0be6 0x2e8421588030992 0xa744c1416d820e))) (q (q (w 0x337c3628bb71616 0x12a428582070b02 0x15945f08a0b1132 0xf6c0b6889f0c7a) (w 0x200c44b84cb0992 0x41c2f9842b1742 0x4240af811f0616 0x57e2528a268213)) (q (w 0x5b6293834b1915 0x296c2ed89b90a56 0xb760ec85f30c32 0x234422480d31679) (w 0x1314319878b122e 0x14e21edc4a50856 0x15b2226c58503ea 0xf6c3e445178ad6)))) (q (q (q (w 0xc9a1edc2dd03b2 0x92a193c1d90be6 0x7940fd82e5141a 0x3d4393807b0466) (w 0x203c08388bb01c6 0xf6c34180d30616 0xb740ec85130be6 0x42408f88c3064e)) (q (w 0x47e08787288213 0x92e25784b7002d 0x336408980e90e51 0x1f740d686df0c3a) (w 0x3f44a34327811e 0x1bf422343db9742 0x111c37f85428a3f 0xc9c1ed88468a87))) (q (q (w 0x4240118853011e 0x16b44b88328864f 0x1e7c1edc19b0546 0x300a2b6c3f70842) (w 0x161621585430936 0x1e7c600819b0c99 0xe0c031808d06be 0x15b42c2833f071a)) (q (w 0x15b6083842b0aca 0x6ec3838c0d109d 0x1e2c3c68681122e 0x212c38588d70f26) (w 0x12f42b6884914b2 0x296c42885450fba 0x8c429830b0856 0x42419387bf020e))))) (q (q (q (q (w 0x6ec5d088468377 0x42419387bf020e 0x1cdc66c87288213 0x112c00f8a208377) (w 0x3034297834312d2 0x12a454e83970cc6 0x10ac083870b0a16 0x23b41348cda864f)) (q (w 0x147c37b85710ade 0x14ba28fc50b088e 0xd0c1cb8665181a 0x132c193851f0682) (w 0x41c38588030992 0xc9e21580230faa 0x8c105890f0616 0x33ea28fc10905d6))) (q (q (w 0x19f2297c3130c46 0x30c2c786cb03e6 0x12c60045858c62 0x1e3432d870705ce) (w 0x14bc2c2861d8f26 0x35406b8c0d173a 0x41c40184cb0856 0x300435283668a5f)) (q (w 0x196c34088cb025e 0x14bc22587010dee 0x41c40184cb0856 0x18c413a858e8897) (w 0x139c360879105ce 0x1d3c2258343088a 0x1b14331868f0dc2 0x10ac2548a9d072e)))) (q (q (q (w 0x41c40184c90996 0xbac28f859f0faa 0x4241058023121e 0x15bc654444b8616) (w 0x18945808c5d04ea 0x23b43c182e70c62 0x1c0437b86ff0cb6 0xd7c111854a89cf)) (q (w 0x273c2b18c010b7e 0xb9c35d86c10ca6 0x18c42bf858f03e6 0x1d3c30e859f020e) (w 0xd041cb86c5181a 0x10ac27384470892 0x200c26484cb0616 0x82c48787d5020e))) (q (q (w 0x42417580231166 0x88e28f841f0896 0xfdc21083db0f69 0x159431c81a90a06) (w 0x126c01188bd0faa 0x41c40184bd0fe6 0x88c105890f0faa 0xbac01188ab1142)) (q (w 0x339c0e843db8212 0x2ebc1cb86d30d26 0x11245d283410f0a 0x139c2b2854313da) (w 0x1324265842b064e 0x8c3ea81071006 0xc2c11188bd07b6 0x2284455820b121e))))))) (q (q (q (q (q (q (w 0x88e011810905d6 0xc9e2d683d70b51 0x1f540838ba10445 0x424175820b121e) (w 0x300c3f942238046 0x107c01184bd0936 0xbac450870905d6 0x30d21edc49b0046)) (q (w 0x112e10587b515fe 0x132c66a8cbf0c61 0x2c12273c4a10952 0x79415c844b0336) (w 0x196c36982e705c6 0x2bfc118444b8d02 0xc94191819b051a 0xf6c2a2451f8416))) (q (q (w 0xf6e01182eb0faa 0x1b62297ca1b0261 0x16162238625076e 0x147a2c7c7010f0a) (w 0xb8c0f282b919fe 0x147e369865b05ce 0x1e14223833f0531 0x7642fb851f0e02)) (q (w 0x28418f87088533 0x112c3da87f30842 0x21dc38081990336 0x3d42248a271606) (w 0x10ac14c80d301c6 0x7642fb81070416 0x22841ed82eb0faa 0xa6218fc02305d6)))) (q (q (q (w 0x67c0af80d30046 0xc7c25281070856 0x88c01182eb0faa 0x82c0118109121e) (w 0xa6625e85448447 0x66c3cf842109fe 0x6a43ee431f8332 0x112e31b891887b7)) (q (w 0x214c0d4856d10a2 0x18c50f451f8046 0x12f428f87dc8adb 0x82c084890f0f7e) (w 0x15140118223108e 0x8c105890f0f7e 0x88c42482230212 0xa8c032852e8a3f))) (q (q (w 0x18dc21088510f3e 0x6a44fb850109fe 0x126c26587dd153a 0x187625e80d701aa) (w 0x12c46888ed09cd 0xb9c33c86770626 0x22ec09686a1155a 0x41c18f85450c3a)) (q (w 0x8c4298513108e 0x243c3df851f0936 0x88c105830b0212 0x14d4651431f8046) (w 0x23b460086310096 0x1bdc2c244e79196 0x196c17384e70ef2 0x10ac06a80d70b1e))))) (q (q (q (q (w 0x41c40184c90996 0x2341088c0089cf 0x1bdc3cf88cb0842 0x139c51384490336) (w 0x1efc18581070856 0x211c084820b121e 0x8c111851f0a26 0x1efc0838ba1063e)) (q (w 0x8c084890f0446 0x12dc16741098416 0x15d41a585288447 0x12bc125820e859f) (w 0x2f6c08786f4841f 0x1dc5ea431f97e2 0x268c18f80dd0dea 0xc7e27187f112de))) (q (q (w 0xdf2273c2950fad 0x147e1c4838d07ca 0x1d922c2c57f0a95 0x176c295458f8826) (w 0x76c1a9861d8b9e 0x19364b781428c47 0x30a2331ca4b14fd 0x9dc1044665834a)) (q (w 0x19f611b82330413 0x2552347c1b31345 0x15ca349c4a90942 0x168450546a1939a) (w 0x13a4252842b0d72 0x1bdc48b88ed0e36 0x1314252842b0892 0x1b6620c85068d83)))) (q (q (q (w 0x1b7e1b183611969 0xca237ec35f0b09 0x1c2e0d087098546 0x2f422c2c5851165) (w 0x6844f7484f8546 0x1996177866490af 0x4fa439c5df01a1 0x16442a548c392de)) (q (w 0x145628a88469233 0x14aa4a0c07910ed 0x15324a3c35303be 0x23b44b1496980b6) (w 0x22be457854c92e3 0x24624d1c00f1725 0xaac51a491986d6 0x25060428940937f))) (q (q (w 0x17542e881550931 0x27362c88c3682ab 0x2e237ec1e50df9 0x231c5fc49ef8816) (w 0x282e26b84fc918f 0x1b0a50dc0670261 0x1b0e54587930b92 0x28023b6c1b30ed9)) (q (w 0xdc2954a018b06 0x28860428353027a 0x276251ac0ed1889 0xba40f44a7b8bde) (w 0x2a2e2f7861283d3 0x21b24a3c5f7128d 0x17fc5ba43338666 0x566007815890db)))))) (q (q (q (q (q (w 0x33522b4c4d50ad1 0x155428b4aa98662 0x87e2aa821e8a2f 0x2802198c3310dbd) (w 0x4e431646df8aae 0x18b65778c9e8273 0xb72500c3331691 0x37401642dd85d6)) (q (w 0x2ab61af8382805b 0x186a577c1b10289 0x6943f04b0585da 0x50409f808500f2) (w 0x2cf60d68bb2964f 0x1b0e2c086c312c5 0x16ea333c4d10ccd 0x325a4c5870b02))) (q (q (w 0x27425a6c413080e 0xa1608382850b92 0x2dd61b982011471 0x2e76017803b0719) (w 0x14be036819b0a5d 0x140a4f7c0a513dd 0x26ec17345038352 0x25b62c4896c973f)) (q (w 0x232c09486a50261 0x1b2c36786a5919a 0x2eee45a8108975f 0x2f4614e82950d5d) (w 0x23f62628b2311f9 0x114a591c6fd0c69 0x5c3f04453880e 0x47e089811e97c3)))) (q (q (q (w 0x260a5f4c08f0fa5 0x22fc096496d92da 0x19ec01b8456917f 0x2d44194467b86b6) (w 0x248e491846697eb 0x932601c279049d 0x18c4303857f19de 0x41c466822d11da)) (q (w 0x2c8c5b1422d9502 0x394394477d8efa 0x2c8e07288d49503 0x41c46588ed0ef9) (w 0x1784532477d898a 0x5c19b4a658bb2 0xd6c1aa83a90026 0xd6e0cf879a86ab))) (q (q (w 0xce250dc1051435 0xd2421c84370752 0x11641b5837306a2 0xcea60fc38b071a) (w 0x10e42a68a6b038a 0x115c01883810bce 0x307e2fd8c1f08b2 0x4c2611c153002d)) (q (w 0xc405c4b7396e6 0x10c42344c29806a 0x10cc67c4c358992 0xa84151879c8867) (w 0x30dc542883a986f 0x30f605080b8950b 0x31161dd83e90025 0x2d2a121c243013d))))) (q (q (q (q (w 0xbbc5494b4b8d5e 0x328e65b8608993f 0x7241d484370bd9 0x41c3db4cb3838e) (w 0xb942e38c18996f 0x41c14285cb13a2 0xde42a8428583de 0x282a100c5970402)) (q (w 0xea419d4379881a 0x274613a89548b2f 0x1ca2505c28f0651 0x93a03ec07d00e2) (w 0x97c15b4c198556 0xe160458384856f 0x1fea65cc08b0719 0x7bc6514b6f96de))) (q (q (w 0x2b1c3754ca38b02 0x23fa562c1a7158a 0x115a2c1c58306c2 0x102c19a4ac781da) (w 0x10c4fb4cbf882e 0x171c231853699ab 0x7c010852088c7 0xefc1dd852499b7)) (q (w 0x33b6006833a99d7 0x26a60e181c91351 0x14f2677c58d0c61 0x3c4497453d9682) (w 0xe3402a83829683 0x102420a800c99ef 0x33ee0da8c7e99f3 0x28ce08283631465)))) (q (q (q (w 0x1ac615286490d61 0x220267fc1071a19 0x2bdc24d84a50f82 0x15642ab8b3e8f83) (w 0x2cfe2c88a8c8ab3 0x189a680c5d508e9 0x332a682c2bb0a2e 0x12b427f4ccb83ce)) (q (w 0x2d0422a4d0d89a2 0x7d43314b4188ae 0x151c02f82028cc7 0x6bc67a4d0f8a92) (w 0x344e143831a9a23 0x3456269836908e9 0x1f8268bc4d31761 0x2d1c3f74d1989aa))) (q (q (w 0x5c0068b35066e 0x179c23a4d1b8026 0x34062e78d009a3b 0x137a4c6c98d0285) (w 0x124e23b847b0926 0x131c68fc5870c69 0x4cc010844e9a43 0x245c392868101ae)) (q (w 0x740964d238e36 0xc44654401d8262 0x743274d258626 0x1b3c4668129156e) (w 0x2bc2774d278d96 0x326433b87190262 0x33540984d29820e 0x1a0455b82e7003a))))))))) (q (q (q (q (q (q (q (q (w 0xe5c1d187250cb6 0x28243578d290986 0xca418983110526 0x33560838bfb064a) (w 0x4c41d180431969 0x2adc17384c3003a 0x233464c81290e42 0x335436586cf0da2)) (q (w 0x282266ac10717f6 0x2fa694cbfd1602 0x2c4a695c4230562 0x2e9409681330082) (w 0x2a362fd8a8c9a5b 0x28a43c582050f19 0x159428589630b02 0x34be045879e840b))) (q (q (w 0x2143cb810f0031 0x51409f8bdb0116 0x17642f18ab29a63 0xebc12b89549567) (w 0x95e15085ad042e 0x112402080210665 0x34ce0968133089e 0x4c402180450a75)) (q (w 0xa545744b2d965a 0x302c57a4ae98526 0x2a6a605c9390c0e 0x4c415d8d358086) (w 0x302c17182e7003a 0x1dcc32d8ab70d02 0x240456f4c0b8c0e 0x177c2f584749203)))) (q (q (q (w 0xce419d84749a6f 0x129447586ee9a73 0x1dfc31348eb8936 0x1dac6724905920a) (w 0x154c377476b861e 0x1c3c187876b08de 0xe641dd8c048ed7 0x7140e4854c8777)) (q (w 0x301640585ff06de 0xea2672c63713b1 0x71453b4d3b895e 0x17cc6744a778392) (w 0x1ca417681c3038e 0x540058011104a 0x12dc69d4ce98f76 0x34f62bf8bfe9a77))) (q (q (w 0xb6a69fc023100d 0xc3c3fd89610bf2 0x2c37781c3038e 0x32ea6a0c011002a) (w 0x11c42664d438772 0x29de1b78a7688e3 0x294c661856f135d 0x234437683230c4e)) (q (w 0x1dcc3b48c410da6 0x1bbc6a084cb0992 0x70c0118a630c0a 0x205c5ff881b1002) (w 0x202c00580150022 0x310669e881714ee 0x443028af30dd5 0x8c26a2c00b002a))))) (q (q (q (q (w 0x1b4c6a2808f09ba 0x11046a086050ee6 0x310469f81c50386 0x203a26ecce90f76) (w 0x11bc16d876b096a 0x1bbc3fd88230bf2 0x5438781c3038e 0x25523b5c0110016)) (q (w 0x12a414782970576 0xb845ff83dd0906 0x23b431986290646 0x1d9c369865b11a2) (w 0x7bc30287730ed2 0xb6418782e90dd6 0x20040e181c705b6 0x13743b58c411036))) (q (q (w 0x2c3fd8ce90f76 0x1fea14bc0150022 0x3184407482381d6 0x1bd424d84a50332) (w 0x235c3148325097a 0x4400580150c66 0x1b4c0e182d3061e 0x23b43b488d10ee6)) (q (w 0x318662086050ece 0x2a1c1af89c508f5 0x318417486eb03de 0x1dcc3b3865b12fa) (w 0x17542fb86ed0c0a 0x1c3c41182970b9e 0x1dac008800b002a 0x33a462087fb09ba)))) (q (q (q (w 0x12dc52e42978f76 0x1dae217844889bb 0x11dc5da83ef031d 0x1eee1878b6e87df) (w 0x15ec0e481c31331 0x71c64348238a4e 0x180c43b49998386 0x70c1208822938b)) (q (w 0x2d6c3fd48238392 0x180c4b8876694bb 0x14e45cc8536950f 0x21dc1ad82968a6f) (w 0x2d6e00880150016 0x201c568cad10ed1 0xc3c16d85f90c16 0x70c0e387fb16b6))) (q (q (w 0x54005887701a6 0x266c2964b5b8022 0xb6c18781c9069e 0x266e0e181c70bee) (w 0x23444cd8a13100d 0xb6c187860b0ed2 0x2d6c40987fb0bee 0x21dc0e181c701a6)) (q (w 0x266e00880150016 0x2d6e30586530ed1 0x245c227833f0a51 0x2d6c2b181c30ed2) (w 0x204c4d48807094a 0x5400588771336 0x2c43b86070022 0x1baa5ccc011002a)))))) (q (q (q (q (q (w 0x2c43b829703e2 0x19820f8c011002a 0x10466d884f01fe 0x23143ac812d0266) (w 0x1dcc3b4876f0d02 0xa5c400819f0c16 0x21dc4cd8b990aca 0x82c00880150016)) (q (w 0x17bc41141f183e2 0x17f447d87f68cc3 0x2c00a870f0052 0x1594376484f8022) (w 0x2c00a859f0cc2 0x67c4f181f10022 0x201c215815e91f7 0x213c06980f9020e))) (q (q (w 0xc3c3fd85f305b6 0x71c2cf866111f6 0x57e0cf81f10386 0xa5a0f8c5e31965) (w 0x12d422b415f82be 0x7142cf88ae8bc7 0x7262fd82470392 0x1fea427c1a90fb1)) (q (w 0x6e437548af9332 0x540e4871505d6 0x16a247dc0110016 0x23e62b2858111f2) (w 0xa34150822f0fed 0x17cc47d87bb11f2 0x72438a81c50386 0x1ca4008800b002a)))) (q (q (q (w 0x726008800b002a 0x70c0e3830f14b9 0x72433088128f77 0x166c53b41c98b3e) (w 0x17542e78d15048e 0x1f6426a8c7c8cc3 0x23ee31c86290936 0x2666151819b0655)) (q (w 0x182c3b488d111f5 0x21dc0af880f0b3e 0x4400a800b0392 0x167c2fb882291f7) (w 0x3fc66d8a9a9047 0x219c09989490206 0x1dcc340881b1002 0x21dc3058769118a))) (q (q (w 0x4400a800b0392 0x16b41fb89429003 0x20040cc83210fb2 0x1dbc3ac815f101e) (w 0x126c18983110c16 0x72443b856516b6 0x200600880150016 0x205a222c4450c49)) (q (w 0x167c2228b1d0cc2 0x23142b2815f101e 0x34c16d876911a2 0xc3c0e181c71002) (w 0x72443b860b0dda 0x208c008800b002a 0x2b52222c80711f6 0x203c2228661896a))))) (q (q (q (q (w 0x7c2222c29702be 0x115c22c84530692 0x640da84b50fb2 0x180c3b986d31332) (w 0x17e407c82db061e 0x70c0e380230dde 0x72443b84451016 0x440058015052e)) (q (w 0x12d4323815f101e 0x8c37785f901f2 0x57c40784451016 0x5400581c910ee) (w 0x10c097415f8022 0x7c62ec89c68393 0x54005815f0e51 0x10844a1415f8022))) (q (q (w 0x191e2fe8474888b 0x16040f285510e29 0x3f431882e70afe 0xcec19c833d08fe) (w 0x4544bd455182be 0x235c2ff87149003 0x196c4768551102f 0x21dc30187730ece)) (q (w 0x57c19c833b0c8e 0xce423d45519a32 0x1c52323c15f0676 0x17f42ff8877191a) (w 0x67c64988f30c8e 0xe7c1d285511962 0x1546230815f0736 0x1892323c08d0711)))) (q (q (q (w 0x12f469c481b8ad6 0x57c15089131047 0x208a433c5fd0aa2 0x62411c5fd02be) (w 0x208c48982a30c8e 0xce419b88670dd6 0x2714323c55102be 0x18d42d28cb09047)) (q (w 0x11fa2d2c4bd09aa 0x3f43f085a5102e 0x1c84194829d1816 0x1d9c3b886d311da) (w 0xcb437388230ee6 0xe6c1cf8339074a 0x21dc2a8815f0676 0x3ac39445a58c8e))) (q (q (w 0x2240db82ef028a 0xa8c15080190dd6 0x1d9448886cb0652 0x11ec08a84df14c6) (w 0x324c2a8833b0672 0xe941cf839b0b4a 0x1c5226fc4bd02be 0x17f42ff8877150e)) (q (w 0x11fa26fc4bd09be 0x118419d833911e6 0x32342fe87648aa3 0x137c2a885ff0e2a) (w 0xe7c1cd85a51926 0x192a26fc15f074a 0x18922a8c0d501ae 0xa0c2cd45a58a2e))))))) (q (q (q (q (q (q (w 0x1da231ac54d0a8e 0x1b8429b46478df2 0x120c2548470902f 0x219e2f789c09047) (w 0x11762fc849b08b9 0x42437785f916bd 0x170419d83370dce 0xe6c1cf83a509be)) (q (w 0x1bba47dc72902be 0x1704394802316be 0xe7c1cd833b09be 0x25260af83a5066e) (w 0x7940f7854d0e29 0x17ec5c9497b867a 0x25f44d387151337 0x1bac19c89ed0ef2))) (q (q (w 0x1d9443386ed11f6 0xe6c1cf83a51292 0x167c19e815f066e 0x219c3ab86ec9293) (w 0xcf40af83370736 0x25ec38a82a10b3e 0x1bac19c833d1726 0x1c523abc15f11f6)) (q (w 0x1bac3ab85fb0372 0xcf443386ed11f6 0x57c19b839b0b3e 0x8c22e86ee8eaf) (w 0xcdc4a4875710ee 0xe9426f85c10676 0x1ca40af839b073e 0x1d5e01186ee88bb)))) (q (q (q (w 0x11742f985f910ee 0xe6c1cf84df0b82 0x1176394815f074a 0x9b429682631489) (w 0x14b6269839284db 0x270247dc4cf0725 0x347a3ccc3830f32 0x3bc38749499656)) (q (w 0x20c387497b81be 0x2ad400249c580ee 0x1d461e40058616 0x29761b58b9a948b) (w 0x13c253bc5fb1239 0xdd459f4a87894e 0x2d7e26c87de967f 0x1cc6398878114a5))) (q (q (w 0x2e4a5ccc4351781 0x12c4006496992d2 0xdd451e4bb58972 0x17e44314a3d8bfe) (w 0x1b6625986d890c7 0x2f0606380cb02e1 0x15a431c43910c5 0x15e234846b1656)) (q (w 0x13c427583d50809 0xb60d2802c9657 0xc060b9830102f5 0x311a61ec4cf0fbd) (w 0xdbc3f74c418bde 0x311e25884588fdf 0x13fa2f1c0ed0bc5 0x39c22c4c61896a))))) (q (q (q (q (w 0x78263ec5f90872 0xc43ff41e19182 0x178c5ed814508b2 0x3b42f1c1b3096a) (w 0x230614789f08fff 0x2eae2528af91755 0x11ea643c60710a5 0x34bc3df4cb38222)) (q (w 0x109a66dc1a1033e 0xda40064ce987ce 0xfa452e4b47968e 0x347e2a386350732) (w 0x122c1f383bd0431 0x126c4b084589a7f 0x10644714d418882 0x83a6a2c5010a0e))) (q (q (w 0x6b46a28419081a 0x141425b88e2841f 0x83e0d68d45041e 0x1be0378bb10431) (w 0x2ec60d684b7095e 0x2ec464b83f714e1 0x243c15088490aca 0x186c10788510c02)) (q (w 0x106c20782189763 0x83e10787dc8837 0x1e4a64bc1150fb9 0x235c3618a4d1432) (w 0x209c0f7820f10a2 0x211453d884b13aa 0x28662f786130bfa 0x29362c081ef1391)))) (q (q (q (w 0x17bc492834f10cd 0x42442185dd0bb6 0x18642fe8845109a 0x29344138601121e) (w 0x1e4c32d878d0e76 0x286431b885111ae 0x9b418048678bde 0x2702136c09b06b2)) (q (w 0x9b2180c50f06a6 0x9b62878301096e 0xf141e68c8b1781 0x32c0f08c410a4e) (w 0x4d402e826d0e52 0x327c2fd863712d2 0x29640d985ef0a1e 0x4d650c88671096))) (q (q (w 0x78653583811725 0x343c1c583e90c69 0x3743948b7506e6 0x18dc4e081e1027a) (w 0x17bc2878c9f0bf6 0x2864433884b0366 0x15e45f240dd826a 0x17bc64f80dd0696)) (q (w 0x2884433884b0a1e 0x212c28781b3026a 0x314206ec5ef10ce 0x120c12b413581d2) (w 0x1d643c989ed0c66 0x1afc32d88d10cb2 0xc442b282e70d76 0x26142c385890c1e)))))) (q (q (q (q (q (w 0xed465d41e18542 0x146c4f6842f090a 0x1aec46288d10b9a 0x152415e850905c6) (w 0x3f40f081e51996 0xc4c2bf8587026a 0x183c4c285650622 0x214441382a10366)) (q (w 0x213441f8ce5193e 0x6c06e884909c6 0x254410c42578bf6 0x26c0a286110fea) (w 0x6cc0bd81750056 0xfdc52e402b81d2 0x12dc2578a710432 0x17c4187802b0936))) (q (q (w 0x37442482a10aca 0x37442482a10c1e 0xdc0db81448057 0xa3415182370f3e) (w 0x243c34740378106 0x95c300802b104e 0x3a631b820e8057 0xae01581b790a2)) (q (w 0x1e8a12bca4b152d 0x1804487825701d2 0xac42580dd1092 0x21441038a9681d3) (w 0x374424861b0c6e 0x8cc0e588c684db 0x9b44138083006e 0x15941038a7f03ca)))) (q (q (q (w 0x186c31b88510f46 0x212c06e884901d2 0x2ec43ee402b8056 0xde279849b01ba) (w 0x6cc01b8637129d 0x1de447689a081d3 0x2124074885113da 0x307c42540e981ba)) (q (w 0x243c3948bc7040a 0x11642f18439086e 0x18043fd85f101da 0x12f401580dd1092) (w 0xc4c3494037806e 0x261430785870622 0x161c34942058542 0x1594148820484db))) (q (q (w 0x12f407480371086 0x20fc42680dd1092 0xc0626a87dc81d3 0x209c4268109108a) (w 0x6dc01b884301d2 0x29c2074cc25006f 0x214442485650546 0x141406e879f07ee)) (q (w 0x3a401b849b0366 0x6dc257841a836f 0x3a401b81b30a0a 0x269c48740e9841e) (w 0x269c41341b78c02 0x21444258207011e 0x37442480e90c6e 0x209c1468234841f))))) (q (q (q (q (w 0x6dc10781ef19be 0x1e8c1038a7f03ca 0x212431b88511096 0x1f720dbc0e901ba) (w 0x2974125420f823e 0x1f7401684f9096a 0x6dc06e803709ba 0xac39480e90366)) (q (w 0x26b40768b8a805b 0x374016837300f2 0x83c0d981b70056 0x205c504402b8056) (w 0x46c08c8d38805b 0x1cec4e440379672 0x106410c40dd8cb6 0x345410c40e9881a))) (q (q (w 0x17f42f88435124a 0x179c1808474836f 0x17f42cf85131a3e 0x83e51f81b706de) (w 0x29240fe82271599 0x83c4248ce31472 0x2a4a107c36f0b3e 0x347c2e9822785e2)) (q (w 0xdbc0db820f1752 0x17f4015859f147e 0x1e3439d8a4c836f 0x1e4c32d88271096) (w 0x1892107c84b11ae 0x212a11ac5170956 0xe061af836f0e7e 0x84a20cc2bb1995)))) (q (q (q (w 0x27620e0c1cf0382 0x25ac3ee441b8be2 0x46c3ee4485886a 0x39424287288957) (w 0x17c421a86c7182a 0x17f424d84a51086 0x15e632d82e6890b 0xd7c07e850b15b5)) (q (w 0x17bc68084791092 0x17360f785fd0baa 0x18c43c980dd0f19 0x107620e821881bb) (w 0x209a2f1c4c50a89 0x17fc59f46118212 0x1a3e2ba8b6c8c6b 0x12e422a435586aa))) (q (q (w 0x7c60f8847e902f 0x11da433c43508e9 0x9452a48c7992e 0x112422384670bae) (w 0x1c6c38c89171196 0x119e21584c509d2 0x24962038a3f0431 0x253e42384c517bd)) (q (w 0x126c1fb8219080e 0x34fc56e8845077a 0x2544256894e92a3 0x126c1fb8add108a) (w 0x123423a494f9a7e 0x12ec2ff8d3f06de 0x210c0118845124a 0x1f7a246c3bd129e)))))))) (q (q (q (q (q (q (w 0xc445234925992e 0x149442488ff0ade 0x25f4312856304b6 0x180c3b4876711a2) (w 0x1f7c2e785db12ca 0xdfc64b8481107e 0xef41af87fb168e 0x126c246884b1a7e)) (q (w 0x1d9a4a7cd3f118e 0x3234428495199ba 0x211a246c48d1096 0x108c20f879f19c2) (w 0xfdc4a787bf091a 0x12d4423448d8936 0x180c3b887210946 0x123442280231086))) (q (q (w 0x862246c49b07ee 0x211c25783bd080e 0x253e0cf8cd48947 0x4c431882731a69) (w 0x23b41948ab705ce 0x1c64369865b0d02 0x12c44218acf0e4a 0x277c00d83130622)) (q (w 0x3f43ee8119074a 0x20fc2fe8c690fbe 0x126c1fb87fb109a 0x128c0cf88531a7e) (w 0x178c42249a1891a 0x268625189a1134f 0x24924e4cccd0e31 0x4543ef49258bfa)))) (q (q (q (w 0x119c4224a198bfa 0x1f7425888431432 0x126c1fb89a10f7e 0x123442984a31a7e) (w 0x119c205821888cf 0x272425149a1877a 0x126c1fb81a109da 0x26843cf44ed8946)) (q (w 0x17f443344ed89da 0x34fc27688451343 0x214c25184e30976 0x119c10c83e5091a) (w 0x159416f4467877a 0x31bc09c8d30891b 0x111c224833f01a6 0x1e2c3c689170e0e))) (q (q (w 0x1efa09cc42b015a 0x301a251c19f124a 0xb8c52384ed8b96 0x12f446349258c62) (w 0x272626c87dc918f 0x862510c3c3070d 0x24e2526c4d909b6 0x4643944a558342)) (q (w 0x15fc52487a2952f 0x2b6e08a8c6e959b 0xdbc28782830a99 0x16662cc859b0bfe) (w 0x304a59fc08517a5 0x29410c4bb18732 0xd3404d83ce97a7 0x2f7e2118c66879f))))) (q (q (q (q (w 0x2aa609ca4d0fb9 0x2b2454b4c158da6 0x12f43ee8c5188ee 0x2b0e03f8ac298cf) (w 0x140218cc9610631 0x111a634c50508ce 0x314a199c0d70666 0xd2440b4c5386f6)) (q (w 0x173c3ee8a4d102f 0x10d41b8847b08ee 0x3c454744ab8956 0x2a3e10388fe81e3) (w 0x205e2f88435102d 0x304a540c0f71501 0x1fec5a34817902e 0x327e21a85f118ee))) (q (q (w 0x17b41a880cd0e51 0x116c22c8c9f091e 0x14442fe85f1086a 0x205c40f88d91342) (w 0x123e40b88d91502 0x329c2f6c4ab1501 0x207c0638338902f 0x123a540c9a111b2)) (q (w 0x12c410c448f902e 0x116460989a106ea 0x17c424785ed18ee 0x12e4609448f886a) (w 0x2a5e08d8a96902f 0x304a0abc1571541 0x1f7240bc8171296 0x12444394c9f834e)))) (q (q (q (w 0x314454b8b4708f2 0x12ac1a887290fba 0x124640b84350ff6 0x1f7423c8351152d) (w 0x10d424884590b9e 0xaec4e84491902e 0x13045ff82e305ce 0x18cc26384ab8c66)) (q (w 0x189407e825b0ade 0x126c23c884912ca 0x116c22b85cf0bea 0x196c46888ed0922) (w 0x182c3b987690ece 0x10d4426883f108e 0x12d440b848f10a6 0x126406583a4891f))) (q (q (w 0xe4c21a8b4706a2 0x173c2e88d0108f2 0x1fec247845908ae 0x1f72247c817086a) (w 0x115c1ab8491952e 0x31dc40b85cf08f2 0x123c25c8435091e 0x1dc43908b0686af)) (q (w 0x17b41ab448f8c06 0x17b625889c686af 0x205e26784d30431 0xd6c439c2530651) (w 0x1dcc369819f1816 0x2a0436349d18c16 0x166a540c435182e 0x2cb454d4b07850e)))))) (q (q (q (q (q (w 0x1bc2585c50b1616 0xa8c20183650dba 0x2fbc514804b07a6 0x16041038539151e) (w 0x300a36ec5650a16 0x291212fc2fd04be 0x841a24417882e 0xd1621f898e8043)) (q (w 0xb6a4c7c43f1355 0x17dc0ee852704d6 0x26ae011887a84d7 0x1bd22bbc5f70aed) (w 0x57c41046f588ba 0x20bc435889282bf 0x38c07a86f49043 0x214c011884490d7))) (q (q (w 0x14346924a8f9086 0x1b4c34a87910646 0x273e3868705139e 0x122621684a10911) (w 0x12b625684b30669 0x294c2c48a791a49 0xcdc1c4448d891a 0x10541c64bef8672)) (q (w 0x26ba60bc3491807 0x259431380c30772 0x1dcc36986290906 0x1d9c476876911a2) (w 0x2ffc53183dd0c0a 0xb5c160845c8187 0xee616985f703be 0x1eee3dd85f90ff5)))) (q (q (q (w 0x72417349af86b6 0x19a44ba89f701b6 0xcce199844e8393 0x19a666189010ea1) (w 0x64a320c42b0c81 0x17f45154751829e 0x255e2fc895698a3 0x55a50cc4d91431)) (q (w 0x10ec47d41578586 0x11160d7844491f7 0x17b2659c43d1965 0x17c460f45ed886e) (w 0xde2ff8036983f 0x346a5a5c5571695 0xf141dd4cbb8752 0x29761cc8a5c8777))) (q (q (w 0x2d02297c29f0a5d 0x8ec5744b418bea 0x2bdc694423b8536 0x2ba62fd8d1e8537) (w 0x111c2248af7166d 0x1a3e1a5868e966f 0x16fc2a482771a1d 0x12bc268850299ab)) (q (w 0x2cde34a8b368a07 0xfd24c4c98904c1 0x3437a4ce1881a 0x347e0a8814d1a37) (w 0x8d635387110469 0x18d451f834b1975 0x3042388c59f0fde 0x120c31447ef8bfa))))) (q (q (q (q (w 0xb4631b82d09823 0x4cc09881031819 0x1c6c48b8d068267 0x10ac5b588cf1796) (w 0xd4c29548cf894a 0xbe617c82e29977 0x246e2ff850f1235 0x309220bc097082d)) (q (w 0x103431c4c25895e 0x326a3fac7f509fe 0xdfc66a40e581ca 0x143c2ff854703b2) (w 0x2db62fb8b6d17c6 0x1ae03580d7025d 0xaf415d8c951995 0x81610289ec825f))) (q (q (w 0xb9a64dc48708e1 0x4be18582e3025e 0xf561eb83d50c5d 0x5340b8825f0325) (w 0x60418e4cd593c2 0x72c146822e8303 0x2aba18ec62d0b52 0x87c18e462d896a)) (q (w 0xc7625a8a80843f 0x31fa384c19b0e11 0xf0c5cd4a81896a 0x13745a34c7f8706) (w 0x315e0a88c569a53 0x2692695c0951a55 0x18f430d49a5853e 0x13644b4847e9a6b)))) (q (q (w 0x342269cc43b0bfe 0x5343284d0986de 0xa7c06746518872 0x3c40178ca49a7f) (w 0x310a078c5f901e6 0x17442f245b38b66 0x32962ea8ca48bcb 0x189232ac1170ca9)) (q (w 0x19a44aa8517094e 0xc2c5ff83111676 0x2a44480876911a2 0x94c305876711da) (w 0x182c3b986d30652 0x334c19f06b6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,11437373185048400936964),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,1261025489527685125),(16,1459212463857246217),(17,8120885333),(20,8412530502476195242009),(21,136904298627225),(22,59485184138905808780496886024922054700),(25,125355601207437),(27,8523395679379462021252),(30,7231862348606625349765),(38,1121527164602957921),(43,500952475217239648821273494983495706288150),(44,8191250680721137983623),(53,10330559509787341668357),(55,77379554472066317513130143),(62,810732055365296265),(85,175928370339857),(91,53199193144132843315757192),(97,4464616527276938903612),(98,155037179535383),(100,1013398436643389572),(103,26390829465622),(110,7382818854),(112,125908376821907),(114,134155184283795),(116,1085491219885858996),(120,7859141737247776252037),(128,15089828501747556081668),(132,92915846799445),(143,810735354369990788),(147,1396136777420578825),(148,3449113),(151,114859760175771107062890500),(153,123622995615119364820508680),(154,87971199107205),(156,948310432992139621643110244437),(165,1035947774888738918),(169,1126021967399051411),(170,1103503969262198971),(171,968376734893375635),(172,68010157747890537482051728),(175,1966243),(182,73753330465096332945629348),(191,8228238752157246062732),(192,12819112087),(219,9187519003930767294577),(220,62129320009769),(221,6789212555029240676486),(222,517247809061950487392145801443735809409068),(223,1108020213407473814),(224,32644723813277031559536645),(228,983018093274167091962553974788),(232,1315075283132653572),(233,89471284000404110582022148),(240,34156065568756749610303510),(241,1026915284316102788),(244,123707206213785),(245,2150190453584585897409895756611588),(246,8302030241950336221208),(248,549711876443429940326498033814),(252,10847144907794660253702),(256,9076838540037728886919),(257,95668787273862),(258,940868585922457776119982964777),(259,24093007975),(260,126455716831366),(262,1121513419298078873),(263,126455918166129),(264,13959757895),(265,10920927381589449711621),(266,1121513417351659673),(268,119860593524916),(270,1333091880732368901),(271,275402812962668633554824494050741078254990367977324590),(273,1117016417478754424),(274,1108003719927357575),(275,9187577554022109085848),(277,1040453574143418518),(278,127001713893401),(282,517247975215440056079584373178299851423790),(285,2271892346101135253292024943034417),(286,1806001728584532012),(289,918837137985609860),(290,12684328992),(293,123709890871443),(294,207263780880409),(295,102266259734690),(296,6789217058628868120709),(299,60480052568105),(302,1085498366040055973),(303,105016045478050),(304,9445818464106672947404),(307,508963389520461862),(308,227055728476219),(309,8449626698792509481108),(310,2292187139941325809354706210111532),(312,487303126926414805780419992389689188958274),(317,557135889458790364289495687303),(322,463918595072925721),(325,7010555477762455486575),(328,508966137829384233),(331,1335320),(332,14965989401),(333,14611532850164400504864),(346,25994340321629033595977732),(347,1080967826297438376),(354,60479649800217),(355,6308945942),(356,207264854622249),(359,132506520756388),(360,9187564039927376380049),(361,846777897163456660),(366,1121522216397611177),(367,1657386792527724585),(380,170428396429334),(381,1878034033922162714),(384,123710025162932),(387,8191138083033805144206),(389,67),(396,828755250907390036),(398,9187491980683735900322),(399,8855450566463155544176),(403,1657386792527716400),(406,80273342496835),(408,262474421489161483201370275844),(409,6896281736338326593711902633959430),(410,981897982156013608),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(418,74357940935342691024519315),(419,1112492474403037332),(426,604187585475324561788092661965),(427,14430150836),(429,66526963531801),(430,1026937276964839556),(434,1468220762757849094),(435,1468229558850871302),(444,9445818456959310487711),(446,1035945575865442438),(448,13208837140109411098725),(450,936857587298803857),(457,1108007568553951367),(458,60150036960040899428024454),(459,15053020595190753755202),(461,923326993851793540),(463,932334193106534532),(464,55531914534989),(465,1585320400316006417),(466,986377388634980484),(467,20804427814),(468,119860593524899),(473,186923084324932),(476,69217939977471082215030897),(477,8892366584155462828206),(480,127008022667411),(486,16108069005),(487,1062970472298815621),(490,25636249679),(493,15100969121),(495,1261030437799796743),(496,1022653928924204386568060395590),(497,1603343596663906372),(501,609134207402548785087855706262),(503,549710363109187388973622886534),(508,123314603042287727034376258),(510,12987016787981436035104),(523,923325895212671111),(524,262463237486290336104581316612),(525,140754200355029),(526,8892312543159561650321),(537,188022797295635),(546,1013430876867125393),(549,1121528813467713696),(550,1612350795918622767),(553,1013430876330262687),(555,120960574849172),(558,80273342496881),(559,1130537661654278292),(561,13208364209366274596947),(563,14832771252),(567,990910129817165977),(568,262472306053458114634320543810),(571,122060220711062),(574,123709488226454),(578,1121514516795629661),(579,1531276106215890964),(580,1878052727767605274),(582,63145794006325648258801755460020486185),(583,544988887534764057),(584,118209580818564),(585,74357203016031898994720918),(586,936832844864536709),(590,1585320401255964704),(593,75263823611785921140891681),(597,63476924645320394569289697831462207510),(598,8302030245798761267240),(622,123709957972128),(623,968354193227153521),(627,202317723697199),(630,229253879275571),(641,1153045214363517087),(646,25636511791),(648,15436906723),(650,1121497474365522016),(651,34156176199688194714189870),(652,56631359103001),(655,1035945575193837702),(660,129757741613220),(662,9076811512392852299911),(663,22541666271249),(667,108210888628097960200814670),(670,544996034964144169),(672,1531277205459083284),(673,4169419074803962888260),(674,6308945945),(677,130857387475110),(679,1031423831812808851),(680,14942245541958624911366),(681,66526963736636),(684,66527634972710),(685,262474118076930293647676858374),(686,66528036986897),(687,1603338098971279396),(688,4169428083102863474758),(691,62129320009798),(692,69823768085953089964859545),(694,617014041818374166),(697,13429734148748914294828),(699,1085493419445756077),(700,29058449430),(701,131957301805228),(702,130307430383788),(705,13208377720165559361615),(706,9150476864553676038246),(711,9150598490336890830968),(715,65894242622850078675615876),(716,1080995317578129614),(717,131957436039342),(718,131407076245678),(721,21460868448531279285133316),(722,940868585405899398611923845166),(723,207265526038605),(729,8892371099301170520241),(732,208914457780309),(733,3763487110841554223108),(736,981902380337037398),(742,75264672175524110662426665),(747,1540282755446382614),(753,6510272537),(754,1130504673687797908),(758,1126021967331893407),(774,544961945942671368),(775,62129185456176),(776,810706212882128936),(778,9445854497302811943065),(779,1153058408234393753),(781,17181909176),(782,135805055565988),(784,7248527420),(785,135805055344773),(789,3449189),(790,1099002018432434357),(794,1085494519158989007),(799,1751936540138848260),(800,391859901523345433),(801,1769950938648330244),(802,101716705206406),(803,207265525964892),(804,1751958533056086060),(805,1823994134176776196),(806,828746454143139936),(807,1842008532686258180),(808,7859128214354064998547),(809,27985281116),(810,968375085693083783),(811,1769972931565568044),(812,3481897),(813,3547447),(814,436899746758918176),(815,136904701288617),(816,123709488275637),(817,60480052568111),(818,1121489226619363478),(819,9150598493085333971064),(820,544993835874000921),(822,10805780496),(823,3350805),(824,21476384816),(825,3252503),(826,3350807),(829,1031448574247477381),(830,8486331029157569429638),(831,3514649),(832,3547417),(833,53332153114649),(834,3318043),(835,3350811),(836,8412404431376664789092),(837,3350817),(839,1099010815733571789),(841,262471398990104467996261335084),(842,229254013558861),(843,3252519),(844,210028196233263),(845,3800484181232660586504),(847,3449129),(848,277331515939669825596911108140),(849,3547433),(850,127254679916875366172639239),(851,14352044320389790793794),(852,1540278906014556182),(853,14499618272979467206722),(854,1855536378965319712),(855,1842030525603495980),(856,277330607474187983474303238160),(859,11252991316006586122306),(860,210014103674967),(862,3449143),(864,508960090045980692),(865,62129319952422),(866,14942340130748496445506),(867,1121517267924459668),(868,8296352310013454361379438493581316),(873,3547457),(874,8117414159882596286597),(876,9445818456958840709280),(877,3318085),(878,34155954888308803584573516),(879,279808000370424893023302664236),(880,3252551),(882,3318097),(883,80273342496875),(884,14610298737421724516418),(885,756685010740740136),(886,1026900988382969956),(887,954843394345042004),(890,131951194325124),(892,229255758520412),(893,62129319673904),(894,127001042673703),(895,3514709),(897,1333157302144147492),(899,3449175),(900,175929443950609),(901,175929444540433),(903,963850593599782998),(904,1085494519159070935),(906,1035908187637710950),(910,53332622934048),(911,1603336999258267693),(912,3514721),(913,684627416702812184),(915,1008886589873487968),(916,98965845491844),(918,15385071001765033975876),(919,197369921331294),(920,196270409687100),(923,101165808427141),(925,3449191),(926,107606942186589563183054925),(927,1612350795918647366),(928,2941239),(930,2271899778577775274351287710793772),(932,25636233287),(933,1720563079983022159),(934,66524480405536),(936,8191210155471317229710),(939,7822077086474584399959),(940,3481969),(941,1085494518890045575),(944,227055728476210),(945,604183654732200676538203685012),(946,1117012568181407864),(949,1531274456545263635),(950,1153045214430175327),(954,130305886814344),(955,1085493419378278533),(957,73752924623181824370901077),(958,1860113646207295513),(963,1724940787072729168),(964,25300533280),(972,9003092097790079713476),(973,8120664096),(976,1121523315976626344),(977,131956831846511),(984,29059588128),(988,8120655904),(989,14295523389),(992,1711493766911451233),(993,25502195757),(1000,123706333732904),(1003,1657386792527462447),(1007,1108007568822427798),(1008,86871217586308),(1015,136903627546793),(1018,9150598492536652292256),(1020,1585320401323089945),(1022,999917328669024391),(1023,9003024534996757266585),(1024,1013428126947205273),(1025,51682885672982),(1026,12544240884268099321933),(1028,1603343596529418276),(1030,1153054011731836977),(1032,1153054011731607661),(1034,123706870472837),(1035,1013432526134935732),(1036,25569402983),(1037,208914793332813),(1038,66527366266921),(1039,1121518367436087446),(1040,89469366052500624518725640),(1041,262472306053471625433672433730),(1045,127008023158934),(1052,1085469776657326242),(1056,3129583),(1063,15100829857),(1067,1585329197751713809),(1069,9002857885867424759941),(1071,1747442840008957956),(1073,117111143178387),(1074,131407076245681),(1075,1108007568553976006),(1076,12544204851622588293140),(1077,131953543258246),(1078,8523395679381877997718),(1079,27808430103891370167156756),(1081,175925954453536),(1083,1116972980930379896),(1089,815235105438089240),(1096,1396176914292989974),(1102,1720545488870629398),(1107,208914457731149),(1111,134154714284195),(1115,25502253115),(1117,6308091860250353609142682482032660),(1119,1589788262325731348),(1120,1441205210226958361),(1121,828746454143238240),(1122,3416421),(1123,968382783616655455),(1124,1103494072113733764),(1125,3383639),(1126,3383607),(1127,3579091736499086442528),(1128,3416445),(1129,486442092378890272),(1130,8117414157133750108307),(1131,25636511847),(1132,1121518367436087431),(1133,1333122117772058660),(1134,3440734),(1135,6308642854),(1136,2809950),(1137,123710025072820),(1138,1540282755446104086),(1139,963862685744357416),(1140,105015374364819),(1141,532373460936253588940776022109),(1142,3383679),(1143,3137917),(1144,6936791011218947203212),(1145,84122774044758),(1146,1098995421160833157),(1147,117112082702469),(1148,508963389520183344),(1149,1108009218089869447),(1150,129671387903038291399876629),(1151,1612349146651205702),(1152,8120573999),(1153,990909030104211609),(1154,8121057340),(1155,2891897),(1156,6174498848),(1157,53332421550112),(1158,140754200477909),(1159,101715094208552),(1160,3383390),(1161,6308626464),(1162,7932847631706153353351),(1163,3416405),(1164,132506654990502),(1165,127008962699430),(1166,136905708183736),(1167,127008023134358),(1168,3449173),(1169,495447641896403014),(1170,69293757928311292330800513529632096278),(1171,2793593),(1172,720660063086346249),(1173,8892344075504718553248),(1174,274853822140296724579724247084),(1175,8449559153044570308740),(1176,140754199945385),(1177,8523364128893101547655),(1178,107605171299158485924904964),(1179,2629753),(1180,8120565792),(1181,210013633912911),(1182,62129319575584),(1183,7382368288),(1184,1116976830026424440),(1185,8302025743298779676831),(1186,1013422626436186257),(1187,125909249466501),(1188,1720577375378989104),(1189,120960574922900),(1190,8191070525740457050254),(1191,3911146640623465078801),(1192,25300967527),(1193,1116976830227611732),(1194,262470492037476332793191841836),(1195,959370087072440467),(1196,968383332164452484),(1197,15053034108739421585474),(1198,12080914585),(1199,963872035351216168),(1200,10268876884),(1201,210014305050718),(1202,8120926268),(1203,13758939272),(1204,9076838540037124849815),(1205,1108003719927292039),(1206,1000289707808124489273134383136),(1207,10805780576),(1208,227056735281246),(1209,3449209),(1210,1787965337627713540),(1211,6789217066326187851929),(1212,1031448024155627655),(1213,7896021699202881994838),(1214,3383655),(1215,1013432526134640680),(1216,954872534489899095),(1217,1819512527466643500),(1218,62129789771824),(1219,131407076188334),(1220,9445818464106672947397),(1221,123705863897112),(1222,7932928701997742358660),(1223,74357940935341589365407891),(1224,8117553784115428581524),(1225,14295867540),(1226,1108016365720846471),(1227,720660063086346385),(1228,1441214007192264721),(1229,9187519004479382159494),(1230,3121463),(1231,1121512867863625752),(1232,1121518367436087494),(1233,9076838540037124849811),(1234,184668477590741000),(1235,117659824562201),(1236,15369674915),(1237,1008922872884494423),(1238,720660063086346375),(1239,959356338948546585),(1240,2271904730338006202848682145497134),(1241,2150175607069896720337864199553028),(1242,1819478441398149124),(1243,53332153114694),(1244,1112492474403037348),(1245,3137847),(1246,1333088032240345093),(1247,72845455265533977341075592),(1248,9003092097790079762628),(1249,136903627808952),(1250,7895967656007152246870),(1251,9224371956933029675167),(1252,122610245099700),(1253,88520887771160),(1254,1108018014988288207),(1255,849261023015312615280470409264),(1256,4464589500728956100630),(1257,114362363814021),(1258,140754199847065),(1259,720660062951104521),(1260,140754200461543),(1261,436900847075950624),(1262,7933032305682778628231),(1263,6174507040),(1264,8191075032088595030158),(1265,7248248864),(1266,74357940935341591244529842),(1267,25502294061),(1268,1720583986340569148),(1269,1085498366040080493),(1270,208914793406556),(1271,7637672709877039988872),(1272,175928370397209),(1273,1153045213625295008),(1274,73752924623181820545638420),(1275,1787965337157812228),(1276,1121526064957112516),(1277,8191210144476133793927),(1278,9445818464106672685228),(1279,208913383923781),(1280,56494340003890612084253989675800248324),(1281,1531305793096949828),(1282,1121531561441042585),(1283,25503309916),(1284,1783483730447679532),(1285,175925014896672),(1286,103915996954786),(1287,62128581353504),(1288,108099036849946628),(1289,229254684647484),(1290,9002839869819446468756),(1291,2891870),(1292,1121516718168203417),(1293,10330568516987066195975),(1294,29319845686869884097691656),(1295,171154379704025096),(1296,995409880617107592),(1297,1540284404713824326),(1298,1121531563521417369),(1299,27808430166941764950343700),(1300,508966138433749040),(1301,136905707921561),(1302,120960574455877),(1303,1098996520874180756),(1304,1121489226619363476),(1305,15237506057473787895815),(1306,84122639843412),(1307,1153045214363574432),(1308,1121523316177813670),(1309,7859141737249454276770),(1310,1040455223410835663),(1311,127008694296791),(1312,1544796801507835942),(1313,131957435981998),(1314,7674566198024459092103),(1315,33551491928950896100589612),(1316,130857387729111),(1317,2941038),(1318,1004420928095289503),(1319,828755243457372197),(1320,12617996332615759978518),(1321,208914793406524),(1322,66526963433489),(1323,136905708314808),(1324,136904701681848),(1325,136905372737720),(1326,1040456872476934351),(1327,59847953106111429574983815),(1328,9224227824150620029087),(1329,991326),(1330,210023567122598),(1331,1080990368634101844),(1332,1035945576267300947),(1333,1108012517093875847),(1334,3088478),(1335,968391031027835033),(1336,508966137695436848),(1337,1022420481855627428),(1338,1022418282630906004),(1339,136904701550776),(1340,208913987936333),(1341,140754200355045),(1342,1031425481885761669),(1343,1612349146651205670),(1344,1013431976244543633),(1345,127007552766087),(1346,131952670801969),(1347,1585320400517701664),(1348,71939277558301698171330705),(1349,140754200477925),(1350,1121527164602982598),(1351,136353804878004),(1352,25636380763),(1353,136905574113464),(1354,7822234720708013883476),(1355,968372886602702980),(1356,9150301217023463555192),(1357,262463237744553761983627837444),(1358,14610298739071461736514),(1359,1540340480276619286),(1360,7932901679850289528979),(1361,118209647992979),(1362,1396143374490345493),(1363,53332622876697),(1364,32040297760945562395926534),(1365,1026940575633997924),(1366,13960249415),(1367,1098999269653364917),(1368,9187577547977009856693),(1369,210023566991510),(1370,20804460563),(1371,20803952659),(1372,1612345298024710185),(1373,132506252247176),(1374,229254953082957),(1375,4949472500775113761823840770670740),(1376,9150589481488032718968),(1377,7674638261117061832837),(1378,62870636630566821218623528),(1379,120960574849177),(1380,122060220391559),(1381,127008023118020),(1382,1080989819080179823),(1383,1585320400853270560),(1384,1697919188704436309),(1385,66526963433497),(1386,120960709206197),(1387,968387732626989206),(1388,74961075454362627395952760),(1389,968361341327933585),(1390,127008492937429),(1391,25635987503),(1392,7674768869354546274440),(1393,3129451),(1394,208913383694381),(1395,1720577375379226671),(1396,75264487748622920126726342),(1397,1837515932202229766),(1398,20804231206),(1399,828746454008995976),(1400,68916594074378699415814276),(1401,207264854761513),(1402,170427591024662),(1403,25502244956),(1404,208912914194509),(1405,1026937276561793160),(1406,1826937),(1407,1116968032187777040),(1408,25502122043),(1409,9150242661430939549736),(1410,140754199945369),(1411,131957436039359),(1412,1612345298024325127),(1413,32704221383903586515657698018156219924666260799492),(1414,10330559509787811454981),(1415,544994935318528068),(1416,544994935452770340),(1417,6896281739058667973788143892611076),(1418,108211847827261846859669536),(1419,544953148775759880),(1420,544953148775776264),(1421,1459212464192790532),(1422,1603340847884836932),(1423,1603336998922854436),(1424,21475319840),(1425,8117526762517664358547),(1426,32040223973969267557703684),(1427,828746454143238290),(1428,1085498367919128721),(1429,871611341558262914637088686096),(1430,886449696736189497494751879175),(1431,1085476375001964680),(1432,1720568578212225056),(1433,108312969494662),(1434,1080983771162443888),(1435,69293717437767580764027276996855349326),(1436,8523395679379461947524),(1437,25636380751),(1438,1153045213557809305),(1439,950348592085876873),(1440,69219120699704437305049241),(1441,72845418376549429549342860),(1442,68916704534140921744228452),(1443,981902929958592674),(1444,4169464099250867585028),(1445,33854018585804027250196524),(1446,123709689569413),(1447,1589788262325731336),(1448,1819512527466668073),(1449,131957436063918),(1450,122060219670551),(1451,127008023117960),(1452,1117025213370474616),(1453,8121057372),(1454,1585320401323024416),(1455,1108005919286091926),(1456,14610298741271156064322),(1457,1860038328989302806),(1458,13209309965288424726560),(1459,3383406),(1460,1085491220019617913),(1461,1585320401457291296),(1462,72846562344937014544752821),(1463,134153036562595),(1464,9076798001593969074199),(1465,29319919473846178935914504),(1466,1121523316177625223),(1467,1121514519010910301),(1468,15385093519763506372676),(1469,32988704538646),(1470,118211795656837),(1471,114362967720069),(1472,13758505093),(1473,127008492937239),(1474,1108003719927685279),(1475,114362498031751),(1476,118211459817607),(1477,1026937276561686660),(1478,1121514519010910367),(1479,13960265861),(1480,114362498228377),(1481,9076838540037124849798),(1482,170428396429350),(1483,132504439890055),(1484,1121514519011033236),(1485,1026937277233332422),(1486,13959995525),(1487,25703006230),(1488,53332153114646),(1489,936857587298803845),(1490,12544240884268098854917),(1491,544988887534764064),(1492,1121523316177952936),(1493,14020070484906189889568),(1494,959375034069352613),(1495,11843201526082977316871),(1496,123160269267102),(1497,1153045213557817503),(1498,121510330744965),(1499,60479716868155),(1500,1013431976714698905),(1501,1080956826818371669),(1502,828750302635262097),(1503,1035950524204638342),(1504,846764701010518156),(1505,828761847977156741),(1506,6198822165229935296552),(1507,123709689569415),(1508,1085493418036592804),(1509,29319919527919614859411478),(1510,7932928713543084351635),(1511,7342560826347343609896),(1512,1842034377115516977),(1513,8043699249428066082959),(1514,6789122482486937452679),(1515,455616644549184175261265068072),(1516,940911809411379065446141403217),(1517,828750302635262087),(1518,1261055726097432584),(1519,1153054011731288209),(1520,8043708269821393158276),(1521,1099008066954502308),(1522,1121526065091354820),(1523,815243901531111464),(1524,1080956828496298008),(1525,1121527164602982497),(1526,1540282755446358041),(1527,729663413110751364),(1528,1013411081497002132),(1529,1153054011597529264),(1530,14906410421716085186592),(1531,1445703314645237782),(1532,1603340847884836900),(1533,436899197472735254),(1534,1711543786435616800),(1535,991342),(1536,1540278906820018201),(1537,132504910069896),(1538,15503482966),(1539,229253879316557),(1540,544986138151632964),(1541,36573917050347925769756694),(1542,15089819494548301324294),(1543,8120582166),(1544,208913585365052),(1545,122609976574132),(1546,238050777309201),(1547,132505447014536),(1548,8892168410377017901201),(1549,73751743860435318383739014),(1550,1261061223655587860),(1551,9187519001181854236820),(1552,23019135063),(1553,9224371956932157210771),(1554,1153045214564933785),(1555,8892253978219376681096),(1556,7674732831760427630725),(1557,959381083127947397),(1558,14765695109),(1559,66527366406185),(1560,981901280825409620),(1561,1013431975909367967),(1562,188022595969046),(1563,92368641335345),(1564,8264857501485405077600),(1565,8449455562006065258644),(1566,1108009218089869462),(1567,720660063086321797),(1568,1121523316177797284),(1569,130857387704535),(1570,1076480171736342663),(1571,1098998719897550996),(1572,9076838540038265700486),(1573,9187325324955051303060),(1574,391849453008625668),(1575,74357461301979076927676551),(1576,136903627546777),(1577,1040449725516660871),(1578,125908377288852),(1579,9224385468831423414431),(1580,131957436039345),(1581,828755250437603476),(1582,25502122029),(1583,127008023019656),(1584,1013431976244936864),(1585,1121530463808921815),(1586,262472305979671137240172052546),(1587,968382783616483423),(1588,1153045214564614304),(1589,1108003719927685270),(1590,11438233373678686634002),(1591,716156463458975889),(1592,1076486769141743812),(1593,170980635459634),(1594,122060220457095),(1595,1098995421161300116),(1596,25636380759),(1597,8191322730618124664967),(1598,120960574726291),(1599,1026942225304125638),(1600,544997684097597508),(1601,8781650092015765151889),(1602,118211392823431),(1603,25234964660),(1604,123709487833223),(1605,131957301805245),(1606,8121098343),(1607,86871083065377),(1608,86871619936289),(1609,981897982155882520),(1610,25503989805),(1611,118209580834967),(1612,227055460081689),(1613,56494339993990114379708428226505752596),(1614,1085493419378417797),(1615,12080914577),(1616,6789122479188201341073),(1617,544997684231348246),(1618,950360688592978068),(1619,125908511531156),(1620,262472003526792244406432153644),(1621,8120664112),(1622,25568968752),(1623,1585320401457225760),(1624,1008926177124515936),(1625,1108003719121936531),(1626,262470492037476332790507159556),(1627,86871619854359),(1628,114362363879569),(1629,1099004218327728261),(1630,207265526022223),(1631,981899629007347752),(1632,119687567288493311217205314),(1633,13503521126143398363185),(1634,1067476821644779680),(1635,120960574496901),(1636,175929444237353),(1637,262463237744544753136515039236),(1638,27716755543),(1639,8120967255),(1640,1010265461698437987236542169120),(1641,2292187139940329563565439112634372),(1642,549698878387692532639506481292),(1643,828750302635278483),(1644,828750302635253896),(1645,98965241208865),(1646,27716886631),(1647,62129320009776),(1648,72846562295392469364818062),(1649,136904567349432),(1650,1121530463808970977),(1651,21475762221),(1652,8855446084306689687696),(1653,1099004218328096973),(1654,65894242622850079749456006),(1655,25636429871),(1656,2150079032935904588249800676261892),(1657,1657386792662114352),(1658,9445746397716004733073),(1659,13960249479),(1660,132505782591621),(1661,123709958094993),(1662,95668787273879),(1663,53332152991769),(1664,134705074331846),(1665,1315075283132653589),(1666,940868585332058372524084715566),(1667,841827035218026043280617299989),(1668,1040449725382467729),(1669,53332152811545),(1670,8302021238599640678559),(1671,9076870067985174610088),(1672,9445746397716004724881),(1673,16040583354),(1674,1108009217821393103),(1675,1153045214095073440),(1676,8302039254093500825732),(1677,8855419053362740609158),(1678,1108010317802823878),(1679,8855365009064680710278),(1680,210014305001551),(1681,13023815693936053395461),(1682,32040039493016631397294126),(1683,123624508162546323916242950),(1684,68010268689594547740885152),(1685,1085462628690698376),(1686,56497869158021764166160151371535556628),(1687,98966315278352),(1688,828750302635261968),(1689,56497869158019043824780075127055523860),(1690,136905305620664),(1691,122060220711091),(1692,69823804997472680739668127),(1693,123709890871459),(1694,1958009),(1695,184668477590781969),(1696,1098995421160874077),(1697,269902968640626434002379194434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c3a6a2c36d0715 0x19d46364b0f8a16 0x172c216842f072e 0x1b145a889f098db) (w 0x2daa6a3c4bf0986 0x245c38d8d49898a 0x1a5438d4d4b833e 0x352c22383ad159e)) (q (w 0x210c422842b033e 0x286c2a88bf49a97 0x20fc42686d30d02 0x2c042158449033e) (w 0x35225fac8451086 0x21140cf8bf50e4a 0x26cc5b54bf59086 0x1e0c34087211436))) (q (q (w 0x35406b8bf50f0a 0x67c41f884d0892 0x352c42188450856 0x2dac5808d469367) (w 0x1bfc369871b0f06 0x352c4d98701122e 0x67c41f884d1086 0xfe454346ff908a)) (q (w 0x334426184bf072e 0x1c060768144897f 0x23142b8871f0c4d 0x19540dd457191a2) (w 0x32b431341bb9a5e 0x1c0c2a449b38622 0x15fc30288530bf6 0x212c28e8cf30a12)))) (q (q (q (w 0x1a8c4b9862b0eb2 0x1e143bf878111f2 0x15944f381cd0626 0x1c0e353885e839b) (w 0x211c3ee81a90a0d 0xfdc53c8955093e 0x27b416f87d70936 0x1dbc65e88d10eb2)) (q (w 0x7344d986090ed2 0x20fc42686010c72 0x1e0615085650b3e 0x212c105802b044d) (w 0x1e0442988430be2 0x167c31e841a844f 0x1e04429884b044e 0xdcc5c342279086))) (q (q (w 0xa4413689848faf 0x20fc42684ff097a 0xa4624d82a10aca 0xc44189884707b6) (w 0xfdc3138b790e5a 0x1bfa396c8d10aca 0x27b242fc441094a 0xf6c0e689b30522)) (q (w 0xcfc565885f108e 0x1efc1fb82a10e5a 0xca21edc8d10aca 0x1a9c37884030336) (w 0x213425284a10952 0x33cc1eb86cd107e 0x89c3df83db0eaa 0x1542378c2a11096))))) (q (q (q (q (w 0x1b8c2248057020a 0x1abc4c1842b1242 0x27b427388450efe 0x21340db81cd1366) (w 0x89c1508565107e 0x15e425878110a6 0x1341b784bd1a39 0x211c0cf86ff16d6)) (q (w 0x33cc2bf86f100ae 0x1a74382871b0eaa 0x17ec15087bf07b6 0x1e0442982270882) (w 0x10ac2a1404d9096 0x34241c68845067e 0x1294200879f1a5e 0xfdc026802b108e))) (q (q (w 0x212c3c08853044e 0x211c2528a70809b 0x15e2b282a10056 0x29c21edc19f159d) (w 0x1d2a200c5650542 0x282c42286930856 0xcac1888313036e 0x139e150883f109a)) (q (w 0x10840e689b30521 0x139c0cc819b0f3e 0x1efc1ed88470802 0x232c476872100ae) (w 0x1d7c3a9875d0da6 0x214c113804d0b5a 0x212c2b282a10f02 0x15e3238608809b)))) (q (q (q (w 0x126c2528ac71085 0x336402e86f4839b 0x2c6a02ec1430e6e 0x260c4aa86db0b72) (w 0x337c0264227875a 0x7bc06e404d8542 0x296442587a30523 0x145452d804d1092)) (q (w 0x82c17885e3108e 0x168c32044018242 0x2d3a273c107143e 0x1abc4fb84bf0086) (w 0xaec5bd45159412 0x16ec5fb45a38622 0xa540fa81f313e2 0x35406b84e70a2a))) (q (q (w 0x233c5138a0f0986 0x168c4a784a50856 0x12fa273c107033e 0x7cc28ac7211a4e) (w 0xa544f880cf0da2 0x1b420f9c19f020e 0x72228ac1070a2a 0x1a0455a801d09ce)) (q (w 0x1abc25f87250cb6 0x168c2008ce71412 0x20fc0f98107033e 0x1a9428a41c9909a) (w 0x67c0e486cb0d9e 0x726083883f109a 0x36a0f9c107175d 0x4b402180450c82)))))) (q (q (q (q (q (w 0x400181070262 0xb8c02586a8897f 0x19dc46688cb05ce 0xa5411e866b097e) (w 0x168c0f98ce70652 0x235c0fc423d820e 0xca414a8a090d2e 0x23b436882e719ce)) (q (w 0x213433b867f119a 0xa5467841f98b46 0x42400244bf8546 0x12fc19486cb119a) (w 0x4b409885a3104e 0x213411e81f9003a 0x1618981070802 0x233446586a905c5))) (q (q (w 0xf64608839683f3 0x32640fc88d10ad6 0x1b2c3668d2713c6 0x213411e8005064a) (w 0x11aa002c107107e 0x41c2158545139e 0x21342008610847b 0x210c14c8a808803)) (q (w 0x6640cd879f0802 0x160e48847000a 0x34942c386931035 0x143431886330622) (w 0x1dfc3c68ce70646 0x143df41c98d9e 0x1a4c2d240058056 0x12fe52882e28803)))) (q (q (q (w 0x12f43ee81a918d1 0xac3df854509cf 0x1600288510c6e 0x27ca28ac2b11831) (w 0x140c037856b8352 0x18dc20f87dd0352 0x16961f6826080df 0x2142308c5ef18c5)) (q (w 0x260a107c06f041e 0x92c27f46478aa2 0xd2c26f8817036a 0xdc41b4884906a6) (w 0x2341c5838d0702 0x1cec384879f0842 0x18c43c9878d0da6 0x21440db87a3041e))) (q (q (w 0x1efc002884500de 0x21c1c640058056 0xefc294402b86a6 0x6de31e861280df) (w 0x167c2fe80050bde 0xe060438b7e841f 0x6da26fc35f0acd 0x19ae2fe847b0baa)) (q (w 0x137e1b784df1095 0x167c0028a970cd6 0x83c26f88488cd7 0x1efc39083da89bf) (w 0x19f458e82ef0e66 0x159400288470a62 0x142e981b68cfb 0x19f44258ae90bfa))))) (q (q (q (q (w 0xd4401d83f71086 0x137c1c4838b067e 0x21242cf8007010e 0x19ac3ee403b841e) (w 0xee10788490076 0x2d1c2488b5f0fb9 0x2daa0dbc5fd0ff6 0x1994107c7bf033e)) (q (w 0x2ec431987910e42 0x12444218479097a 0x17f4002884706ae 0x6dc1b88729087a) (w 0x1c84512820e836f 0x210c23d87910baa 0xd5c63384910c66 0x17f40028847036e))) (q (q (w 0x10ec6098474836f 0x17f45c7896719f2 0x129425e871c841f 0x1442383571086) (w 0x124464b84788923 0x23b449244df8bfa 0x1c9438d87190cb6 0x292c0fa853e8bab)) (q (w 0x1e7c1ff8a4712aa 0x142c0a88171193e 0x21245a380350072 0xfdc0158381071a) (w 0xc4c26385d507b6 0x242438e890b061e 0x137c3df811d13be 0x21343fd847901fa)))) (q (q (q (w 0x1c00485fd107e 0x211c1ab8843094a 0xdbc425835f000a 0x2144043820f0922) (w 0xe02015c1b70076 0x128a1c0c00d19f2 0xe0421d802b1392 0x14423820f06d2)) (q (w 0x6dc043803b10a2 0xee53d884a8057 0x6de0028485108d 0x1124069807d0279) (w 0x32cc08a847b0852 0x327c3ee819f0f7e 0x1c84055879f09d6 0x1e2c3c886d3122e))) (q (q (w 0xd5c31988430f26 0x6dc2fe8005108e 0x1f625e802b104e 0x167c4b1863d0075) (w 0xee00288490ae6 0x14ec69680d503d5 0xdbc425850b1276 0x1f7452683ab0076)) (q (w 0xc4450586490e86 0x1a0448b897d11da 0x348c4ed825b0da6 0x234c392871b0e32) (w 0x21343df819f16d6 0x6dc0028847107e 0xd7c25e802b104e 0xee1ab884300fa))))))) (q (q (q (q (q (q (w 0x6de1b8808b0729 0x1fec24881a10f3e 0x1f42398005108e 0x30543c9403b8076) (w 0x3f40db847680fb 0x196c05582e70f3e 0x1fec31987930da6 0x7bc01d8005108e)) (q (w 0xac4138ba91096 0x11e41a5892e836f 0x69408a8b47026a 0x6dc46387dd1432) (w 0xec01585fd0ff6 0x1ca420a8b7e836f 0x10f459f8371168e 0x1fec23c84770fbe))) (q (q (w 0x21240268851192e 0xac41385fd036e 0x173430c41b78076 0xec41385fd05e2) (w 0xdbc42581b70056 0x3404178861883d7 0xec01585fd03d6 0x211c4d3802b836e)) (q (w 0x1774512403b800a 0xe342338b4108aa 0x17c401d87bf069e 0xd7c07e84be836f) (w 0x108c0d8838b027a 0x1c1c4b080ab0f3e 0x1e4c3c686d30cb6 0x13442884c518f2)))) (q (q (q (w 0xac4228005108e 0x2124220803b0f7e 0x2bec51841b7836e 0x1efc4db835f0fba) (w 0xac42288430076 0x7ae2898005108e 0x188c3ee811f0cc9 0x7ac42485ef144a)) (q (w 0x1bda08fc03b0f7e 0x2bba0f5c447199a 0x10ac223420f92c2 0x26041c44381894a) (w 0x21140028847036e 0x131438e43958056 0x211c0e6839519b6 0x243c0158845000a))) (q (q (w 0x736300803b0f7e 0x34bc03ec07d18f1 0xac4228005108e 0x180401d87bf121e) (w 0x129421581ea872b 0xcfc1ca81b71086 0x21140028847039a 0x18043df890f0056)) (q (w 0x4e43ee41b78076 0x34bc10781b1094a 0x211c63c807d0f3e 0x6dc01d87bf000a) (w 0x27aa09cc02b108a 0xc3431283ed1072 0x574468838b0432 0x60423384b102ce))))) (q (q (q (q (w 0x316c6a084590f16 0x17742ef8c790632 0x3b44c98d350bb2 0x47c50284410be2) (w 0x1fec09c8827011e 0xac4228005108e 0x160db803b0f7e 0x1d1c1cb85730b71)) (q (w 0xee0028c868057 0x18cc25e81a918c1 0x1184547411f8fba 0x1abc0154139800a) (w 0x1ba44ba84aa8057 0x213424784c1107e 0x1d145d2800510a6 0x123c26384c1107e))) (q (q (w 0x214c42184a5109a 0x2a94227415d800a 0x2eac60383b70b96 0x234448b800510a6) (w 0x1dcc32d815d094a 0x96c3b388ed122e 0x1da446886290c4a 0x129400288530c0e)) (q (w 0x31e4422415d9086 0x181c0c0c76711da 0x14ea0dbc00510a6 0x10a42e382e516e2) (w 0x327c0dd41cd8b96 0x2ac0ae879f0f7e 0x1dcc36982f30b3e 0x1441388530c0e)))) (q (q (q (w 0x2ffa0aec847036e 0x1344248a8f159a 0x214c413815d10a2 0xd5c0c0404d800a) (w 0x211c00288530c0e 0x4e2026c04d02bb 0x2b34424413982ba 0x1e7a0c0c59f13da)) (q (w 0x16f45ef828d14aa 0x158c0c088510c76 0x2ffc468857f0c4a 0x4e442286070ed2) (w 0x1340ae8843094a 0x136423800510a6 0x2f4a09cc4110839 0x22405f80bd012e))) (q (q (w 0x22609c81a50566 0x58439480830279 0x45404483ef029a 0x205c25782190ffa) (w 0x2263ee804d096e 0x1f7408a8ab318ad 0xc0427f80e90876 0x134303876711da)) (q (w 0x226044800510a6 0x107c630899311c5 0x211401189611086 0x13400288530112) (w 0xb24425408992ba 0x1fec400856906be 0x211430287dd009a 0x1442988430046)))))) (q (q (q (q (q (w 0x107c08f40bf904e 0xec3b388ed009a 0x22417980bf0077 0x9bc6874089800a) (w 0x2d5417340bf9696 0x1dcc32d81ef0592 0xdbc68e8c4281d3 0x15fc074884b0bfe)) (q (w 0x181c4228bff0602 0x13401d88430046 0xee413800510a6 0x162c31288b70d25) (w 0x2ffc2b18c950b1a 0xca40cd879e823f 0x2243df828d0566 0x47c2df403b8076))) (q (q (w 0x1b4c468803b083e 0x210c30387730ed2 0x13441f884d06ae 0xee00288531096) (w 0x1dcc126865b1121 0x2114083860717fe 0xea08fc00510a6 0x214c425811f1a7a)) (q (w 0xee04487bf000a 0x2c0425484a11361 0x2e0c173411f8472 0xf7408f8b4b04ea) (w 0x23b464a83010c66 0x1d9c369865b11a2 0x181c5ff87730ed2 0x8b442283571086)))) (q (q (q (w 0x167c026883f109a 0x2243df800510a6 0x189201dc03b0a62 0x1dca044c57f1022) (w 0x298a08fc1070af2 0x214c026863909ce 0x2d1a002c03b000a 0x17c422c403b8752)) (q (w 0x4e61da89fe809b 0x146c16f81cf044d 0x231446887590a3a 0x225430287690ede) (w 0x183c18783131896 0x143431883dd0aca 0xa8442c888f0c66 0x3ac15d85c90572))) (q (q (w 0x312c44a415d800a 0x25cc1918605061e 0x5743c9878d0da6 0x1415c82a101d6) (w 0x332c093882082bb 0xc8c19482130e3e 0x1b4c32d86a3118a 0x216444787930f16)) (q (w 0xaec15e85c90416 0x332c4ba81e0824f 0x58615d82bd1412 0x1b4c351821319ce) (w 0x49c2868859111e 0x167c150815d0f8e 0x5842b281c08303 0x223c0c087350e3e))))) (q (q (q (q (w 0x49c28685c910b2 0x167c150815d0f8e 0x1822093c2a10c1e 0x14b4009415d823e) (w 0x94381416191f6 0x6de28785768303 0x1a220ddc2bb05f5 0xbfc06841cf8226)) (q (w 0x2aac12786ed086e 0x63405280a30142 0xc0c12741eb9026 0x6240518aab0bda) (w 0x25c04a8813014a 0x13430388aa8313 0x25cc38384690852 0x83c3c68c78841f))) (q (q (w 0x64c25e80fd02de 0x24c0b481eb0312 0x25c0b181a7012a 0x134426b8aaa841f) (w 0x46c08c86ec8433 0x83c172c88b044f 0x6240c98219112e 0x25c04a81a703d6)) (q (w 0x6260b181690126 0x7ae26d84d91555 0x228c03885190f95 0x2aac1f38201017a) (w 0x179c21b84390676 0x333c455804d0bba 0x86444b81eb1116 0x2dea026c0a31026)))) (q (q (q (w 0x67c61084c511ca 0x80454088968403 0x1f2c17280fd061e 0x28c026818f039e) (w 0x62412f82fd0636 0x204c0b4816302de 0x1360498097034e 0x184058c0b107e9)) (q (w 0x6541bb827f050e 0x1bb40a8811b0026 0x24c0d38b2302ea 0x25c0f580a3009a) (w 0x594113818e82c7 0x25c0d381eb02c6 0x1f2a0b1c0a30126 0x63c0b4c1cf0bc6))) (q (q (w 0x59625a8165112e 0x342c162828d0515 0x103c13d80bc8313 0x83c0c48896841f) (w 0x73c028805b0f96 0x2c8c37680130306 0x1340d380a302ca 0x16e0a880970126)) (q (w 0x2f202ac0550161 0x9e402a806107ca 0x16c0ca827f050e 0x5d437681510026) (w 0x25c0d381651646 0x222c051804d0126 0x12c44c8405b82c6 0x1f2c0e78c6e8163)))))))) (q (q (q (q (q (q (q (w 0x16c10c88970bc6 0x24c04b81631116 0x222c0ab8b4480b7 0x63c0e787cb0bc6) (w 0x31bc3e54157829e 0x6320b1c18b0bc6 0x7ac445816302d2 0x5d425a889702ae)) (q (w 0x204c02d824f029e 0x2aac0528093012a 0x25c0d3804d0162 0x16e07c8004809b) (w 0x31342eb404d809a 0x1e3438384bd10c2 0x245c2248447004a 0x10ac2528c790f16))) (q (q (w 0x13443e8219112e 0x55e04b81eb1116 0x54c161816f14c1 0x2aac12786ed0c3e) (w 0x204c05280a30142 0x55c0498097012a 0x83c5d0889682a7 0x1bb408d80511116)) (q (w 0x53412780fd1556 0x64c3a8819502a2 0x2540d3881302a6 0x13443e8093012e) (w 0x1a0c445415382ae 0x225c0e7811b0f96 0x2f41f2840f00c2 0x344c13f827900aa)))) (q (q (q (w 0xd9a02ac813049e 0x300465486e103ea 0x1c1c64a82e70dd2 0x1b4c32d88d1180e) (w 0x18c43c9878b0f1a 0x103c26483f50afe 0x10ac34188970a8a 0x73c08d87cb1116)) (q (w 0xbdc02c830701fa 0x22941e880550492 0x13fa02ac03f10c2 0x10843418897095e) (w 0x1a0c44b8157034e 0x25c555804d10fa 0x73c08d87cb1116 0x1545558151031e))) (q (q (w 0x21f40498097034e 0x2540a98157009a 0xb5c1758abe80ab 0x17cc21084ff02de) (w 0x24c37680cd1092 0x1a0c44b80231156 0x73c08c888b0f96 0x1bb44f0814d031e)) (q (w 0x13443e81a700aa 0x1262026c1570126 0xc2418280d102d6 0x2aac12786ed087e) (w 0x29405180a1030a 0x55c0a9804d030e 0x204c04a80970126 0x1560718004809b))))) (q (q (q (q (w 0x2a844768c791115 0x225c31488e90ef2 0x5cc187849b0496 0x294051805502e2) (w 0x1860a6804d034e 0x2ec1de83e71555 0x5c40b9825f0916 0x1840c780551026)) (q (w 0x1860a6804d034e 0x225a04ac40f0495 0xc3c05d80950402 0x1f2c66a81731116) (w 0x62c06381191782 0x18407e81cf030e 0x53402681a71026 0x256187820080c3))) (q (q (w 0x92c05284d70325 0x5cc4458095112e 0x73c06381190f96 0x53402681a701fa) (w 0x1514445409580c2 0x54e5068004818f 0x204c04a818d0146 0x186030814d034e)) (q (w 0x18404ac8f10009 0x2912030c04d034e 0x12bc25b8aab081e 0x20437640a38352) (w 0x103c05d8cd50172 0x12bc55580a5009a 0x204c0d484b70432 0x314a026c04d0146)))) (q (q (q (w 0xaf420c40a3822e 0x55e03c8bd48173 0x2c4a0b1c1070bad 0x23d20b2c4a5174a) (w 0x291c5a540f781ee 0x5ae64486f482d3 0x1bd20c1c4d118ad 0x61e09a813d00f2)) (q (w 0x1bd20c4c4b31295 0x62e5e18bcd0caa 0x34b20c7c36d0705 0x306c517419396ba) (w 0x1a4c22441958bf2 0x7ae1e4857c839f 0x1f1a107c36f171d 0x2aea10cc7c50046))) (q (q (w 0x141a113c34d010a 0x202a124c5050916 0x30c212fc8070046 0x15f213cc5c10046) (w 0x8c43f427b847e 0x2d1c23f4287911a 0x157c1db80208517 0x129c49640219622)) (q (w 0xb34165817a8587 0x15ec1e483c51882 0x263c00b42e5879a 0xbde1ac800c85e7) (w 0xbee61680e508b9 0x116460f8437178d 0x17c407c84b505f6 0x11dc2f3896885f7)))))) (q (q (q (q (q (w 0xbf61ba84d3147a 0x1217fc3130d5d 0x1245a443018052 0x131451186b90bae) (w 0xc160d287e48607 0x274a184c5e7123d 0xc363eb872706a2 0xc6625b84af0019)) (q (w 0x152a13dc27b0b7d 0x2ed21abc59106ea 0x3dc61685e7139a 0xd6607a8a9481ef) (w 0x14c1c585af16a5 0x143c51c899b0506 0xdb657c895486cf 0x152c2d8827d056d))) (q (q (w 0x39c16d42b78c8a 0x3ec17843958582 0xe2a1daccc708ae 0x9418143c9988a) (w 0x23b44908433088e 0x963bc877f1196 0x92181c65f0009 0x1314360842b094a)) (q (w 0xbbc52d831e804b 0x2e846838540863f 0xc2c63c878b122e 0x2f8a1f7c4a50856) (w 0x158c2b287cb0bde 0x1f4c17d800487eb 0xd9a17dc5f119ca 0x143c2fd8d0f1486)))) (q (q (q (w 0x125c27f441594f6 0xd2c1bf81751926 0x11745f2836b0496 0x2dd4172886b1726) (w 0x17ec4a38415047e 0x29642cf850f0606 0xc3c3e4898b05cb 0xb2c172437f800a)) (q (w 0x1edc31381a907ea 0xbc466486cd11a2 0xc0c3de837f1526 0x1f4a172c5ef0f92) (w 0x1f242f782e519ca 0x186c2f982f085cb 0x1f24181863719ca 0x13740f684fe86ff))) (q (q (w 0x66452e8633097a 0x1e2c16f83f70652 0x159415086cd0eaa 0xdfc18187bd0fa6) (w 0x1f2417d82e50f96 0x26142c4820483db 0x2344102c2a10616 0x1f2c1bf87d303da)) (q (w 0xc0c3de87cf05ca 0x7b63e482fb0f8a 0xc2c17180b905cd 0x142f986148173) (w 0xbee515800485cb 0x7b60f6837f8bf6 0x2fe298857f017d 0x121fac30f0c1d))))) (q (q (q (q (w 0x65400242ed85da 0x106608a8ad6832b 0x96252802513d9 0x276220ecb770f8d) (w 0x1f12219c7a10ba6 0x106c3e2443f87de 0x7b4271863d07de 0x119e21b8c468837)) (q (w 0x106e3e3859f0835 0x7b418784c50c41 0xe5401988f088d3 0x3dc3eb84690e46) (w 0x17ec2f88a7705e2 0xce21185130606 0x1eda07bc3ef03d9 0x7b403e87950066))) (q (q (w 0x3dc3e283030f7a 0x272c3ca40338fa6 0x7b401980f780fa 0x106c3e383030f7a) (w 0x1ef407b81ec8067 0x19142df42f18606 0x1f5c64985911232 0x2c453b84231326)) (q (w 0xaac594446981f2 0xa5c2348a0d0b26 0x1edc03e87950fa6 0x158c17887bd000a) (w 0x7b421f830303da 0xce20d87c70066 0x1edc05883551925 0x17bc3de80f901ee)))) (q (q (q (w 0xa5c1818a0d0b22 0x10fc0f68beb0b26 0xcc3e5800503da 0xce3e3841b0fa6) (w 0x12058ca6b1505 0xdfc01940eb81d6 0xc0c31e84328067 0x3de01981ed09c6)) (q (w 0xbc6252841d0f89 0x2ec2184c3090f41 0x179c39184750232 0xc243eb8b8f1736) (w 0x1e5421187a106de 0x7b427185fb0156 0x3dc62887bd0a26 0xd5622083030066))) (q (q (w 0xaf408680410435 0x2d8417082e70ce6 0x2d2c2b7828f03ce 0x18c459d86250f86) (w 0x167c18585310c66 0x233418187bd0f9e 0x1b3c34f86cb11da 0xbc436688d11602)) (q (w 0xcc23080f718a2 0xd561aa82f183da 0x894322827b19f9 0x16441ab841118d6) (w 0x3e463b84671926 0x10d417880ab0f2a 0x1ef41aa87c50c32 0xc0c2fd85f318a2))))))) (q (q (q (q (q (q (w 0x144c07b803303da 0x314400240f7800a 0x1f2a13dc03303db 0xcc181827b1752) (w 0x2ac3d2403381ee 0x9ee150891281ef 0xbc65c084170735 0x93a181c5e30065)) (q (w 0x6dc347859305e6 0x266c16083ed0c7a 0x202c2f985fb0e1e 0xd9a179c50f128e) (w 0xa45f582f306e6 0xcc2718303105e 0x142f989d90cbe 0xc0e1b38a8c85e7))) (q (q (w 0xc4c32d8cd30171 0x1e144d981c1130a 0x142410285650c1e 0xc2c1818ae91116) (w 0xa8443c888f0066 0x332a0e0c82f1126 0x1a8c55b82e10426 0x1e144d983130cb6)) (q (w 0x8142b2860f024e 0x49e150888f0616 0x1f940cc830f11a9 0x81615083291992) (w 0x1f9407e814d032d 0x794140827f05ce 0x18c425e857f0a92 0x1b2c46688ed0c66)))) (q (q (q (w 0x251c19c824b040a 0x49c445850f082a 0x7041b5837310d6 0x21e44178ce51126) (w 0x197c019880b1112 0x49e2fd85f313b2 0x65e08381f90d95 0x70618c824b0671)) (q (w 0xc2c3f187ed0479 0x104c1e7839a840b 0xf341028d1f029a 0xc3c0e0817b02ea) (w 0x65c1948cc90332 0xd7c1b5837310d6 0x2e3a0cbc2a102be 0xa6426e4205969a))) (q (q (w 0x81422e8bc71736 0x9fe01981a902a2 0x18ac39e81e71a49 0x183c0f088031242) (w 0x1fb43f4842b0392 0xa84083830b0fc6 0x9fe0a6827e83c3 0x29740c68b070a95)) (q (w 0x2f1c028804f00a6 0x182027c2051716 0xcf40488abf07ea 0x8145c5804f10d6) (w 0x7840d4827f0306 0x17842f485e70a12 0x4840cb830315d2 0xbcc093865f0066))))) (q (q (q (q (w 0x142f989d90c7a 0x1434682404f8542 0x233447688d105c6 0xc2c19186cb0d9a) (w 0xdac1818a5c80c3 0x65e1818c7e831b 0x1f5c27f818d0382 0x12f43d981af0842)) (q (w 0x2214401852f0fe2 0x49c083865f009e 0x18f40af803305e6 0x13e00285f313b2) (w 0x16ea0c6c4070319 0x1af400e81f3156e 0x8f4384819b0252 0x108461b879d0392))) (q (q (w 0x63419a84af09fe 0x12f426581a909ba 0x20ec41688030fb6 0x14c431e804f106e) (w 0x17cc4ec865f0616 0x141798127020e 0xc0c5cd401d8066 0x4be035812e809f)) (q (w 0x1b2c3bc86770cb6 0x41c60081f90e1a 0x38c0b9418d8856 0x1c9c1e381a7029a) (w 0x2e3c1c18197009e 0x108c3eb818d06be 0x20c429787e70f52 0x7431b887b1136)))) (q (q (q (w 0x41c2f989d90cbe 0xcc00282f3024e 0x1ae03580b8803b 0x18f43938cf9041d) (w 0x1f9c08d811909b2 0xdbc3d085e708ea 0x20b2071c3090bf6 0x11840198029154e)) (q (w 0x179c23a84bd1752 0x17ec1b7865f0f42 0x166c14480ba824f 0xa0405d417398b2) (w 0x5cc2a58cfd0c8a 0x13c1e380510122 0x13dc1028acb0716 0x339451f82fd09ea))) (q (q (w 0x179c23a812701c6 0x743d0836f0612 0x276432f80330242 0x142fd85f30c32) (w 0x13e08387e4803b 0x18b205dca85019d 0x38e002801d0be6 0x2c460f80fb0675)) (q (w 0x49e21c85e70bf6 0x104c2038bc719d9 0x12cc1b5800c82e7 0x2c4093833b1336) (w 0x179c21b843902e6 0x17ec672815f01c6 0x74002865f0be6 0xdcc535838881c7)))))) (q (q (q (q (q (w 0x57e0068596824f 0x49c4cd836b0972 0x179c21b843908a2 0x1c3a0cbc5fb0cbe) (w 0x218c0e4c72719fe 0xd7c0e441e186be 0x72425880168393 0xdbc1b981e10692)) (q (w 0x65c47b803306d6 0xe5412e8bac83c3 0x18f418784090b22 0x197c2f989d913be) (w 0x5bc5a141f390c6 0x53455f863d056e 0x6640cd87e70f52 0x126c4ec803303e6))) (q (q (w 0x39c160800f03c2 0x197c1a784b1002e 0xd242fd85f30c32 0x4643ed400f90c6) (w 0xa4417830901cf 0x218c1a7865f0066 0x7ce3be86ac82df 0xcc007816f033e)) (q (w 0x7cc019400f8936 0xf2462f416f8936 0x894028848b0a96 0x20bc375830915ba) (w 0x197c01983030052 0x17ec47b85f313b2 0xa40cf816e8053 0x3c0f081970066)))) (q (q (q (w 0xa6002801d01c6 0x12e4186840b1961 0x66c3d480f908ce 0x79408380ba80a3) (w 0xfa456e854b1112 0x4c1f3840b0812 0x18f205dc033077a 0xd2402980131232)) (q (w 0x12c405d83830716 0x3c014872700a2 0xcc0cb88f703c2 0x142f989d90cbe) (w 0xed2007c0e3003a 0x31142a3402986a2 0x116422b85e7086e 0x1462fd85f301f2))) (q (q (w 0x14602880f9183d 0x31f4028833d1335 0x17ec2f986190052 0xdcc0e440518cbe) (w 0x31f4014805106de 0x186400e80e3001e 0x197c2f980330bf6 0x15ac270400f800a)) (q (w 0xa84030401d89fa 0xce0098d1a8053 0xca028c9750171 0x18625b824b095e) (w 0x13fa019c0170065 0x32d2026c1af009a 0x2c341ef80bb87fa 0x5be1ee847081c7))))) (q (q (q (q (w 0x2adc1ef8b0d1535 0x196c3408b211416 0x150a0cbc30b0da6 0x121a0e4c4a90682) (w 0x12c55485bb01ae 0x7e44908ab705ce 0x1e143bc877f0cb6 0xe9c223404b820e)) (q (w 0x19e433b8917119a 0x57e009815e83c3 0x28020f9c5870a2d 0x260a107c0d501ae) (w 0x131c27442259182 0x92e2ad82e0847b 0xca12ec0b11725 0x22fc567427f8826))) (q (q (w 0xade24d89de8513 0xbce24d877913d9 0x294a17ec2eb0009 0xc264b1830391de) (w 0x2cd4210808d15c1 0x66c26b84d10f66 0xc943f8828d0332 0x13d45c8430d8646)) (q (w 0xbbc4ea81b300ba 0x221202ec7d317d2 0xd1c08380f90bae 0xbac3f786191126) (w 0xc3418780050be6 0x1e4c3c686d30e0e 0x17602e84bd0c66 0x3e63f484d51115)))) (q (q (q (w 0x337a0f4c1e90009 0x15941338bf9149e 0x99e4b1878b118a 0x99a063c0c70f95) (w 0x2232186c2eb097a 0x31c18687cd0a8a 0x140f482dd0fde 0x1b7a063c4bd001e)) (q (w 0xc362d485ad075e 0x1202ec0c700b9 0x174063c6371262 0x8fc2be8bf280bb) (w 0x2e6c130898704fa 0x20644f6423f883e 0x14dc3708a9c84c3 0x6cc282427d87b2))) (q (q (w 0x13245db821e86ab 0x794285826708c6 0x81c2c1866314fe 0x1e3c3ac878b118a) (w 0x1f1c10fc5810c62 0xbac16e87ef0f96 0x3c3e6830b000a 0x31c3e941e983d2)) (q (w 0x132063c1e9063e 0xc2c10f404d8842 0x426452810883d3 0x42608481e91775) (w 0x52c4f6849b08a5 0x6a40c1804b09ba 0x1fac0e485450996 0x42445688b11146))))))))) (q (q (q (q (q (q (q (q (w 0x81c13e404b8856 0x142c13085810ace 0x223c446889304ce 0x17642ee804b1116) (w 0x1fbc52d86190616 0x142f982eb05ba 0x12e063805d001e 0x296c43e821f1109)) (q (w 0x21fc42a82eb05ba 0x1202ec005001e 0x17443c80c78fde 0x17625a804b8096) (w 0x142f882eb1561 0x3512025c04b00ba 0x27b2019c033178e 0xcd202ec8d10d26))) (q (q (w 0x141c2808413099e 0x2c1400241099a2e 0x87e42d800483d3 0x99e0fa81f70c8d) (w 0x1baa13ec3690831 0x2df456484770232 0xb7656486ea8233 0x20f4175c023105d)) (q (w 0x8f61ea823c863f 0x20b21abc36913b9 0x28cc41a436785d6 0x20f4312800f0b42) (w 0x1dc4236860709ca 0x19dc33f88d11196 0x1be4419437f8cf2 0x14ec416873918aa)))) (q (q (q (w 0x139421485c70856 0xfe4080846d0d92 0x29040698829106e 0xdfc09680430006) (w 0x20dc1fc8101008a 0x36a021c19f1052 0x20d4007883d0046 0x4b4001866f0086)) (q (w 0xfe4080804506fe 0xe0cf8829106e 0xd8c5fd837f0262 0x10e0828001033e) (w 0x20f458c8bfb0005 0x67c0218835001e 0x2f3a001c1050002 0x179c1c1838d0cf6))) (q (q (w 0x17d41a784550872 0x15841a58aac8087 0x13fc22984d1066a 0x36e56a8004808b) (w 0x20f2080cb670ecd 0x198400241058c0e 0x1604007883486ff 0x1baa1cac83b0c72)) (q (w 0xd245be896b10c6 0x2bd406743a7886a 0x6c3c989750cb6 0x291c37581f50c62) (w 0xc4c1888ac912aa 0x12f45b084c71546 0x129438e89df1216 0x20dc41483a7105a))))) (q (q (q (q (w 0x3c41a85fd0756 0x1462887bd033e 0x16c4c943a78fb6 0x243c0d28bd6875f) (w 0xed63ed80050c02 0xf6c03280030809 0x1bcc34087190262 0x11ac355870d1196)) (q (w 0xcc42618cc113ee 0x2fec5e580d701aa 0x1ef40cf8107144e 0xeac41b8829076a) (w 0x1294215800f106a 0xe9c41783af105a 0x67c4738b6a8007 0x20bc2a089170e36))) (q (q (w 0x19407587bc80cb 0xebc416800301a6 0x9f419a4003874e 0x46c5f343319432) (w 0x11dc1bb8be6874f 0xe9c5af833509b6 0x17f400180050fb6 0x19402d882c86ef)) (q (w 0x3ac3de837701a6 0x99c27682e080cb 0x196c4688bfd1602 0x20a4392871b0da6) (w 0x12940078835106e 0x2a8c3d88ac486ef 0x1e7431287db0f0a 0xf6c1d183f70762)))) (q (q (q (w 0xdde252882706ee 0x2d7c19a8b4715ad 0xeb414443af8fee 0x1f6c1d780fd10de) (w 0xa2625285fd06ee 0xcc63de83310fb5 0xcc2144c0030512 0x2e7c3184331833e)) (q (w 0xc4c3578a4703ea 0x1c7426389df072e 0xebc07e85a31216 0x3c41a88371052) (w 0x1f6c25283310bfa 0xc41683310512 0xcd426d87da8513 0x136c19a43318916))) (q (q (w 0x2d1c066834486ef 0x207c46c89a10dd6 0xcc42f885fd0fee 0x1b1c65383510a22) (w 0xc00782891732 0xb04002400380ca 0xa263288004819b 0x240c160c5dd0c31)) (q (w 0x142f88601121e 0x17c416084588663 0x3c28c88348583 0x276a198c3310f7a) (w 0x126c1984345893e 0xc41784a5105a 0x4fc1288bc48663 0x1f6c3008005121e)))))) (q (q (q (q (q (w 0x6843ce819900ca 0x1c72032c19f0f7a 0xc198806511ce 0x162456f85aa80cb) (w 0x5760f7815c84a3 0x20aa198c535023d 0xc5c00243af822e 0x7560ea8004862f)) (q (w 0x1216ac2d50009 0xb5c00242d985b2 0x3ce079800485af 0x1216dc2db0009) (w 0x232400242d385a6 0x3d607a8004876b 0x1206fc0df0009 0x3ec00240ef81de))) (q (q (w 0xb36166800481f7 0x121dec5f30009 0x17dc00243c78bf2 0xba617480048793) (w 0x120ebc1d70009 0xc5400242bf857e 0x7660ec8004862b 0x120eec1dd0009)) (q (w 0xb2c00241df83be 0xf3653780048597 0x121e7ca150009 0x29d400243ed94e6) (w 0x1016551800487eb 0x12205c8f70009 0x2e3400244139476 0x105e5f38004882b)))) (q (q (q (w 0x1220dcc3b0009 0x29f4002441d9836 0x10ce30b80048853 0x12228c7630009) (w 0x11bc002446396fa 0x11ae2a7800488d3 0x1210ac2150009 0x220c002446f9372)) (q (w 0xd1e1a3800488e7 0x1223fc9770009 0x23ac0024485928e 0x123e43180048917) (w 0x12248c9570009 0x15dc002426b84d6 0x12ae43580048947 0x121dcc3b90009))) (q (q (w 0x179400244b396da 0x130e6528004897f 0x12078c0f10009 0x25ec002418b8316) (w 0xd661ac800489bf 0x120dbc1b70009 0x46400244e1955e 0x161d380048233)) (q (w 0xe9e443800f10fd 0x4fc0a1807909bd 0x139e2878cba8287 0x18ca274cabd12a9) (w 0x25220b7c63102de 0x1dbc3ac876711da 0x4c0068be089db 0x9fe203827e89ef))))) (q (q (q (q (w 0x13f615f831505b5 0x141a0b5c40502d5 0x345c1118a370b1e 0x14460cd893c8a13) (w 0xbfa296c3f50a55 0xec23d42ff8622 0x34540b0811d187a 0x32e06584988077)) (q (w 0x22cc45180571161 0x12bc6948b8e80af 0x58620289430dde 0x12660d488071912) (w 0x126443c83310499 0x23b420f8633097a 0x2ffc30387e30ece 0x6a40b04331910a))) (q (q (w 0x322420f84d5100e 0x24146088d4282c3 0x18143b488d112ca 0x2ffc0b08a668933) (w 0x14d443f45378a62 0x2d8c3be846d0c5e 0x181c3b388cb11da 0x11b643c84c5020e)) (q (w 0x21fa29dc22d10f1 0x11b443d853b0662 0x3374116887e88db 0x11b443c86070ece) (w 0x18cc64a8ca888db 0xb842e48ab88a77 0xef4631453f92fa 0x15fc4068ad28a83)))) (q (q (q (w 0xcc4318887b0c76 0x1d9c476859f0c02 0xb0c43d45438c0e 0xcc431888b70626) (w 0x189c3b388ed10aa 0x181c3b488d10c4a 0xb0e2cf85430ac6 0xea15bc30f056d)) (q (w 0xee2ef85eb019a 0x274417f810315d5 0xf6443d858d06b6 0x207429b8a6317fe) (w 0x11b423088551102 0xc4c18880be8663 0x298c5ff80c307ba 0x167c42a88810a1e))) (q (q (w 0x21ea05fc87f0bfe 0xcc405f830102c2 0x2fe2368461105a 0xacc4998ac30ddd) (w 0x24e40cd87a5084a 0x21fc2cf8b4b15be 0x234464a876711da 0x101443d81a90ed2)) (q (w 0x1b4c24c831108da 0x2ffc1ee86050ee6 0x220442a8a630cd2 0x1fc614803c82c3) (w 0xd64052840f03ae 0x111449980610dde 0x584442855d0f4a 0x19a443d81a9080a))))))) (q (q (q (q (q (q (w 0x1fe43f846d1102 0x11120b0cd3d1491 0x1e945ad887b0936 0x22142ae85650602) (w 0x118403f882d017e 0x5843f1887d08da 0x299a03fc46d10fe 0x1fc2988bff0586)) (q (w 0x2fe2cc8a4880ff 0xb620b0c6370865 0xd52161c5cf0bbe 0x15d42924331880e) (w 0x45c09e43558696 0xedc636435b80f2 0x23ca207c449089e 0x108c6378cb906a2))) (q (q (w 0x18ca1a8c7a701da 0xb0c172453788e2 0xc0c46b454385da 0x153e2c082908607) (w 0xc140a1873711e5 0xc1644a82ed0287 0x5122adcbdb0771 0x3ac20d455d81d6)) (q (w 0x4ec0cc89388837 0x334479870f00f2 0x3ac16982d703be 0x158618783050792) (w 0x4ec2b4c1df11e5 0x2f405084df05a6 0x1e9c21181ab0116 0xa34150829f1126)))) (q (q (q (w 0x15863f2830f0ac2 0xc3c2b0841b105d 0x271414682368837 0xc12235c1d908d6) (w 0x11ae235841b1956 0x303a2b0c00711e5 0x137c16c82b901fa 0x15a41e483050ac2)) (q (w 0x158620d832489bf 0x3ac26f81991941 0xa7c19144df8ac2 0x20bc20d84df0f4e) (w 0x106e182893708d6 0x432235c8f30275 0xb841738049057a 0x2d2c33981ef0592))) (q (q (w 0x1263b9865b1412 0xe32076c0ed18a9 0xd3c07089a9167e 0xefc1f2815e89bf) (w 0xd3c2fa85250712 0x26a459f84370bce 0x38607684df01c2 0x2ce28280b30b85)) (q (w 0x3b60098409031d 0x57c0768485073d 0x264c62a84670bce 0x123c2fa89a900b6) (w 0x10dc0af40ed869e 0x16542df415f8872 0x264c2f389c0831f 0xd3c2fa805b18aa))))) (q (q (q (q (w 0x6a43fa434f81da 0x180425a87db09ae 0x57c1e38458877f 0xefc02d84ad0312) (w 0xefc6678830877f 0x7760ee82da877f 0xf96260849f09d5 0x36a1bbc4d906ed)) (q (w 0x10de1df882f0972 0x10dc1bb8b470231 0x4661df882f0fee 0x20bc08c84b101b5) (w 0xc7206dc7db077e 0x20f400188310fee 0xc418897f01b6 0x20c208cc0db107a))) (q (q (w 0x12d4160431d92fe 0x5cc27f42c180b6 0x12d407281a909c2 0x17c43fb805b08ce) (w 0x3963ed80db107a 0x20f407280651061 0x7a441e40e581b6 0xa64072417381b6)) (q (w 0x5cc3de8119105e 0x13cc27a80428233 0x20f403288310232 0x28b2021c0e501b6) (w 0x20ec27983e300b6 0xe54317878b118a 0x19441881190c6e 0x3c41a80e5097a)))) (q (q (q (w 0x20ca06dc0db107a 0x112021c0db0086 0x1114210882f0856 0x26643ed879d035e) (w 0x129441887930da6 0x258c3c588d10c52 0x30da022c043105a 0x1bec48780eb177a)) (q (w 0x180402287bd0366 0x234431484a51062 0x10c41689630f16 0x243c075855a808b) (w 0xf4420040db8366 0x25c67d8497066a 0x1c24361879d03ea 0x5ec0ba81470912))) (q (q (w 0x1e4c3698829106e 0xc443c588d113ce 0x11418780db0f7a 0x181441e80651062) (w 0x20b44b1878d12e6 0x134401940e58086 0x1f6c178807519f6 0x167c3fb87090f3a)) (q (w 0x167c25580651062 0x1e4c36980e500aa 0x11418780db0f7a 0x181441e80651062) (w 0x1f444b1878d12e6 0x181441e80651062 0xce4b1878d12e6 0x20c4022c2ed14b5)))))) (q (q (q (q (q (w 0x396019883b00ca 0x18cc3c689730209 0x20c2072c7bd01ca 0x20ba001c6110006) (w 0x181c41e80030a8a 0x394019883b12e6 0x3c18f403391ba 0x972072c043105a)) (q (w 0x143c51f871104fe 0x268a08cc36f0bfe 0x1bc21341478bfe 0x32fc1f48cf9005e) (w 0x1be1a98b8f0712 0x1bac0938c450161 0x17fc287814700de 0x1be08c836f1492))) (q (q (w 0x49e019883501ca 0x49c0a3cd390fb5 0x20d428780e506de 0x143c0a340338066) (w 0x1d4a037c06f06de 0x21cc3cd40e599ba 0x107c3e884fe824f 0x20b42528831097a)) (q (w 0x323441d41478086 0x20d4019814702e7 0x2b6c3ce414780de 0x113c0d087bd01a6) (w 0x1c4c2668bab07b6 0xe3c1c883b70762 0x118441b86a10cae 0x2c043b88721122e)))) (q (q (q (w 0x10c416876911a2 0x96c6468cef0fb6 0x144c0a386290c4a 0x23b43b488d10066) (w 0x1bc41a86050ece 0x51e165852680df 0x322c1a582cb0a55 0x1f446624147828e)) (q (w 0xb2c29441af9916 0xcd4065833c84bb 0x6bc12e834b06a6 0x179c68a84790726) (w 0x12f431e81470bc2 0x338c00185ef0066 0x1bc41e85fd1516 0x11e4073833c8197))) (q (q (w 0x51e2fe85e70726 0x77c08e800505b5 0xe4c0a38009121e 0x12f42f485e708f2) (w 0x17f467185ef0066 0x16065806f107a 0xe4c24280e708b9 0x20ec01984bd08f2)) (q (w 0x1bc41e85fd0006 0x2b243ed4009800a 0x17bc3cc40cb897a 0xbc3ba411d86a6) (w 0x27e408e852b168e 0x10ec065833b06a6 0xc0028009087a 0x1fdc037883d0bde))))) (q (q (q (q (w 0x10c41682eb0066 0x1e7461b85108007 0x12f42258cfb1076 0x1f6c0d4800f106a) (w 0x1417d87bc800b 0xc41e80651062 0x112c13f40058066 0x17642ee818309fe)) (q (w 0x20c40d484bd000a 0x1f6c001883d00ca 0x77c16d40038066 0xeb406b8b24800b) (w 0x34ca004c4470892 0x1e72017c44f075a 0x11c562833307fe 0xca417082e3051a))) (q (q (w 0x172c0178443080a 0x20bc1fb84c70012 0x1fe4278849d09d6 0x196c34089170e42) (w 0x1da43b887db0da6 0x144c41b86070ee6 0x20b40cf80030936 0x19441e40098086)) (q (w 0x1baa004c0090067 0x4d4075840506b6 0x20bc023c115034a 0x1ef4021882d07de) (w 0xb6a004c7db0012 0x58c3de406f9406 0x1c1c314830f01b6 0x258c3c5878d11a2)))) (q (q (q (w 0x3c41a80030936 0x244188023107a 0x2cda065c043105a 0x36e215891711a2) (w 0x144c06d878b11ad 0x3c41a80030936 0x20f406584cb0992 0x32e021882d0046)) (q (w 0x1f6c25e81a90895 0x296c48787bd0a8a 0x8c41e80cb1076 0x244188043105a) (w 0x20c463182f48197 0x476065882f0012 0x20bc08c81731069 0x51e00488310196))) (q (q (w 0xe2c21e80750675 0x1846948d15040a 0x1b4c384879d095e 0x13e427d86310f26) (w 0x20f42fe8a8b09e6 0x47441d8581028e 0x46441a80030fee 0x2441880cb105e)) (q (w 0xcd208cc3c90f7a 0x20c400184b7095e 0xb743ed411d8012 0x10a4065882f01ce) (w 0x2d1c23e84d31a6e 0x46425b84af023a 0x32c41780030fee 0x2e8a073c0091062)))))))) (q (q (q (q (q (q (w 0x11f408886eb06a6 0x12bc08e8b47080e 0x20bc0738979096e 0xc00488310196) (w 0x11c3ed40038fee 0x2c0411d8ad28013 0x13c43b488d1157a 0x1c8427584c7093a)) (q (w 0x20dc0cf86070ee2 0x167c00188331052 0x19441e80090f7a 0x20b42528043105a) (w 0xbd416b40478086 0x34dc4b28417061e 0x12bc41e8d291a02 0x6a44a1844b0936))) (q (q (w 0x1fdc3ed84d51912 0x11c418841f0012 0x32e06982da808f 0x10c4168ad10c0d) (w 0x11c41d80031066 0x126c4f640338066 0x20f2073c0031066 0x1b14007858717fe)) (q (w 0x20dc36e896d106a 0x20ec00188331052 0x20d4072830c8233 0x11c2072c829001e) (w 0x39441e860709da 0x1e7461b819b0232 0x22dc254831d19f6 0x20dc4f689e70b72)))) (q (q (q (w 0x1184021882d1052 0xcc41880090f7a 0x20ec00188330aca 0xe543184009808e) (w 0x1de447687d10212 0xcc41880470012 0x25cc00781048013 0x39c130877f106a)) (q (w 0xc41980090936 0x26d2004c0471076 0x8fa019c0d70aa2 0x8fa023c00f0c6e) (w 0x10c02340e5873a 0x12dc00e40478006 0x107c07280470732 0x20f431b800f0006))) (q (q (w 0x20bc021882d0046 0xc4402e401d8012 0x160c3c58295053a 0x16043178a290612) (w 0x81c1388565040e 0x20d4285801d1076 0x20dc011883d001e 0x10ac00188331052)) (q (w 0x10c4168009105e 0x1941b3883c8007 0x10c00480031062 0x1d94007814a8007) (w 0x76397873e8013 0xf542c584cb07c1 0x40c31f404391da 0xbdc5e4404781fe))))) (q (q (q (q (w 0x1e1c3184065801a 0xbfc56f832881cb 0xe8c1f283970f36 0x23b43b986d30342) (w 0x181c3b887210ece 0x41611b800281cf 0xa015cc070055 0x33416c410983b2)) (q (w 0x30145f7411981be 0xc2c11e8c6c823b 0x1d9c47687730cb6 0x4543f141478c0e) (w 0x58e3a08ab88297 0x5ce088811710ed 0xa0d7c0ed10f5 0x44466b407780ee))) (q (q (w 0x8ce119800283b3 0x47623083c10239 0x18c411bc3dd1695 0x3c446423d8c66) (w 0x98664887e684bb 0x1e9c3da80230f49 0xa5664787e684e3 0xa663ca819f0f51)) (q (w 0xb2e0cd81a10f91 0xb762b78139161d 0x16342c58d250931 0x1d9c476863114c6) (w 0xcfc1d942eb8c0e 0x53402a817485e3 0xc260cc8bd885ef 0xe7c19c880109ed)))) (q (q (q (w 0xe12186c39b074a 0x17fc624431d8846 0x133c26983a8863f 0x1b342a882248667) (w 0xf7c189831113ea 0x67c4ef81e10ca6 0x3b429186ef094a 0x1b9c2b183c50afa)) (q (w 0x1c540f78723065a 0xc37a833d063e 0xcdc1208b33067e 0xc041e4852683c3) (w 0x1c8c230800303c2 0x22ba0f0cb33067a 0x97c1a483b505ea 0x89609083370c02))) (q (q (w 0x18cc25e884f0895 0x7bc173865b0f26 0x894412800f0e2a 0xc37a870f020e) (w 0x1d2447f4225866e 0x6645908537148e 0x9641d98d1909fe 0x25f4476855f0a36)) (q (w 0x1d9c3698917118a 0x1b9c30487730ed2 0x107c271833f065a 0xf0c1d586ed0a16) (w 0xdfc377871506ba 0xcdc23086f5180a 0x18dc2ce89888483 0xd741cc8241104a)))))) (q (w 0xcdc2308c05048e 0x90637a841f06fe 0x2d6c2b183b50a4d 0x126c06484fe848f) (w 0x18441998877048e 0x1bd420f82410696 0x32619b8b33067a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1376296),(2,9003042535650968633477),(4,981897982155620454),(6,119860593524869),(7,2040039),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,508963389520461894),(16,881511235427155532821632942089),(17,8120885333),(18,508962289740341333),(20,4169369527509802360854),(21,4650222621702696875495171443328927911104593964),(22,59485184138905808780496886024922054700),(23,56497869158019043824793587025449263124),(25,210469755578031930928412139526),(27,8523395679379462021252),(29,8302003219251382698136),(30,7231862348606625349765),(33,1860043276791963718),(34,136905372737689),(35,1751936540608749572),(36,513164420760326127013436554006469949071384),(37,16711950505),(38,8412728729584176078948),(39,117658347577367),(40,983018086854619077424783237124),(42,1220755),(43,9150666050929645371484),(44,8191250680721137983623),(45,1745045),(46,69288301455047769355612546311119028268),(48,131956496638158),(50,8892362087703264919685),(53,767607453075401368266445365270),(55,841872978125832581925653094468),(59,84121834545192),(62,53332152754193),(63,116556353404953),(68,14020678550028976775260),(74,846764701547389068),(81,1040449725516685447),(85,175928370339857),(88,1108012517094457479),(89,633898146676410093217783095433),(91,53199193144132843315757192),(92,11437458731452430729220),(93,3925084980185476497832361012339828235668865028),(95,1080990919531618510),(97,4464616527276938903612),(98,155037179535383),(99,16711868585),(100,8302003215400877211780),(101,1098981675118133269),(102,1466515),(103,26390829465622),(109,126034206458020482953945166),(110,7382818854),(111,10268876947),(112,15369674905),(113,32156158279432902574545803394912750924600711520274),(114,62129789829200),(115,4464589500729761742865),(116,1697979119738609705),(117,1253525),(118,16175112405),(119,10268876933),(120,959367885968449669),(121,14295441557),(122,1220741),(123,11806871049466463027241),(124,1026944425064693846),(125,14295408773),(128,3088494),(130,828759099466383400),(132,15369281576),(140,1098979475155263635),(142,8523364120095464931460),(143,207263780618265),(147,175929980985376),(148,3449113),(151,7708108024714859078719221813944342),(153,123622995615119364820508680),(154,87971199107205),(156,25501999173),(161,117660093456470),(163,58488486248570948434103347171167928344),(165,968390478386094164),(169,12685000866),(170,1103503969262198971),(171,828750303037956231),(172,68010157747890537482051728),(174,544992185599467545),(175,117112150016204),(176,1121528813467656345),(177,1400676115538296873),(178,6896281739058852441228881323786246),(180,2271904725501417417617634327117868),(181,1080987620056752260),(182,73753330465096332945629348),(183,115456326915335760632184898),(185,9150553418602596302968),(191,8228238752157246062732),(192,262470492258846274375257702421),(193,1126023616599310495),(195,8855157815443671122066),(196,123709353992340),(197,1080982120418246809),(198,3911101603527948312601),(199,8892393607403165581487),(201,479174070493839378320782106385083955093524),(202,7933059321782179364998),(203,130870131065857394920914969),(215,1085493419310841940),(219,132506655170733),(220,62129320009769),(221,229252201406490),(222,517247809061950487392145801443735809409068),(223,1108020213407473814),(224,8302030241950000758918),(228,508962288934993997),(230,886458768956150412175601197094),(231,56494339966751504211282830064504635412),(232,1315075283132653572),(233,89471284000404110582022148),(234,11611218085),(235,11342749829),(236,968375085693083795),(238,9003042535650968838292),(239,15369281669),(240,532373762688120174876589850721),(241,1026915284316102788),(244,17181909145),(245,130307430523052),(246,16711868569),(248,549711876443429940326498033814),(249,34156250072239479542202414),(252,227054990180374),(256,436896996637483030),(257,95668787273862),(258,123709689479301),(259,24093007975),(260,126455716831366),(262,1121513419298078873),(263,56494340003890612084253989676270133254),(264,13959757895),(265,10920927381589449711621),(266,136903493189785),(268,963886878691368984),(270,1333091880732368901),(271,1098981675520901253),(273,1117016417478754424),(274,557137702478544356417756758041),(275,1085491219012984965),(277,1040453574143418518),(278,127001713893401),(281,828753601908244520),(282,517247975215440056079584373178299851423790),(283,33854018585813373099032620),(285,2271892346101135253292024943034417),(286,14093816931551348637740),(287,77380144821933068907086028),(289,918837137985609860),(290,12684328992),(292,1153045214363517088),(293,6287809451250094779732793865076742),(294,207263780880409),(295,102266259734690),(296,1720577375378997295),(299,60480052568105),(302,136903559790678),(304,123155906756641),(307,2150190459327278751536607739977749),(308,227055728476219),(309,1031448571428577428),(310,2292187139941325809354706210111532),(312,1117010369560313872),(316,8043744303019680432249),(317,62128715538464),(318,118211392823449),(319,131956496613585),(322,463918595072925721),(323,1035945576267456614),(324,959354141871866003),(325,609133602755144512689226924182),(328,7382818857),(330,123155906691105),(331,1335320),(332,1008889889078648848),(333,14611532850164400504864),(346,25994340321629033595977732),(347,14832607264),(351,1532083),(352,136904298897592),(353,135802035404948),(354,60479649800217),(355,6308945942),(356,207264854622249),(357,123155503128593),(358,12416491669),(359,132506520756388),(360,9187564039927376380049),(361,103366442385556),(362,1098981675520901284),(363,1098981675520901268),(364,1098979476094877844),(365,1098981675118133396),(366,1711434385767309389),(367,1657386792527724585),(370,140754200477849),(372,12416524441),(373,299613529841743486781506551874),(374,16711622809),(376,186930197913685),(377,226514227306597),(379,990895282853240979),(380,170428396429334),(381,16712122521),(382,16711622825),(383,224857241919534),(384,1026874047126118425),(385,62129320009788),(386,117658012811350),(387,8191138083033805144206),(388,940911809411379044005127528481),(389,67),(390,68010010182941848256954500),(394,1548475),(395,1548461),(396,123709890871429),(398,1085476375002030225),(403,1657386792527716400),(406,80273342496835),(408,1153045214564835481),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(418,436900847008841760),(419,135802304004244),(423,1876181),(424,72845676797599097536823312),(426,1099010815599329485),(427,968387732492722311),(428,116558232862804),(429,968361891083747463),(430,1026937276964839556),(434,1468220762757849094),(438,63140479958056390773754891123416219692),(444,9445818456959310487711),(446,1035945575865442438),(447,15101255893),(448,1531277205459083332),(459,15053020595190753755202),(461,923326993851793540),(463,932334193106534532),(464,55531914534989),(466,986377388634980484),(467,116556286443604),(468,119860593524899),(471,1040449725718012039),(476,8449455563653923258481),(477,8892366584155462828206),(478,2040053),(480,127008022667411),(483,2007253),(484,2007269),(486,118211795779737),(487,1098979476094951572),(493,1585320400853270553),(495,1261030437799796743),(497,1603343596663906372),(501,609134207402548785087855706262),(502,124807187726500),(503,6510272597),(506,124806919127188),(508,123314603042287727034376258),(510,12987016787981436035104),(514,14429708435),(517,14295908485),(519,462835528808358093695092139425322405920788),(521,959367887646474402),(522,136903627808927),(524,968387732626989209),(525,1031441974761300054),(526,9002898420463295430790),(532,125906430869637),(537,140754200223897),(543,954846690396528664),(549,1121528813467713696),(550,1612350795918622767),(552,73752887540550189452542100),(553,1013430876330262687),(555,120960574849172),(558,80273342496881),(559,1130537661654278292),(561,14430150789),(563,134155117174932),(564,120960709206169),(565,55616491349508645069029462),(566,963886876610691097),(567,135802304004260),(568,262472306053458114634320543810),(569,83572884029464),(571,122060220711062),(575,828757999954968729),(578,15369781381),(579,1531276106215890964),(580,1878052727767605274),(581,64986994585562434019008605),(582,63145794006325648258801755460020486185),(584,117110606332051),(585,74357203016031898994720918),(586,936832844864536709),(590,1585320401255964704),(593,132506520928429),(597,16107348102),(601,8892402629997194158295),(607,138001058660500),(609,116010826104980),(622,123709957972128),(624,134155184283858),(627,1099005318040682629),(628,69288159465797818855061835701138341932),(630,207265525784624),(638,134152969289876),(641,1153045214363517087),(644,9445849982156366151800),(646,25636511791),(650,1085469776657268881),(651,34156176199688194714189870),(652,56631359103001),(655,1035945575193837702),(660,129757741613220),(662,9003042540049417928852),(663,22541666271249),(669,7748821399742771661725687179853870),(670,544996034964144169),(671,15238406777398121275430),(672,136905372737751),(673,1153058404811612308),(674,6308945945),(677,130857387475110),(679,7584145449),(680,14942245541958624911366),(681,66526963736636),(684,66527634972710),(686,101165808427144),(687,1603338098971279396),(691,62129320009798),(693,1153045213625295007),(694,617014041818374166),(696,229254953189421),(701,131957301805228),(702,130307430383788),(706,9150476864553676038246),(716,1080995317578129614),(721,3959685142),(722,77380144812914873328042183),(723,207265526038605),(729,8892371099301170520241),(732,208914457780309),(753,6510272537),(774,544961945942671368),(775,62129185456176),(776,1121528813736173783),(781,17181909176),(782,135805055565988),(784,7248527420),(794,1085494519158989007),(800,391859901523345433),(801,1769950938648330244),(804,1751958533056086060),(805,1823994134176776196),(806,828746454143139936),(807,1842008532686258180),(809,27985281116),(812,3481897),(813,3547447),(814,436899746758918176),(817,60480052568111),(819,9150598493085333971064),(820,544993835874000921),(822,10805780496),(823,3350805),(824,21476384816),(826,3350807),(831,3514649),(832,3547417),(833,53332153114649),(834,3318043),(835,3350811),(836,8412404431376664789092),(837,3350817),(839,1099010815733571789),(841,262471398990104467996261335084),(842,229254013558861),(844,210028196233263),(845,3800484181232660586504),(849,3547433),(851,14352044320389790793794),(853,14499618272979467206722),(855,1842030525603495980),(856,277330607474187983474303238160),(859,11252991316006586122306),(866,14942340130748496445506),(873,3547457),(874,8117414159882596286597),(876,9445818456958840709280),(882,3318097),(883,80273342496875),(886,1026900988382969956),(887,954843394345042004),(890,131951194325124),(894,127001042673703),(896,959367886438342792),(897,262470492258846274375257702404),(899,3449175),(900,175929443950609),(901,175929444540433),(903,963850593599782998),(904,1085494519159070935),(906,1035908187637710950),(910,53332622934048),(912,3514721),(913,684627416702812184),(915,1008886589873487968),(920,196270409687100),(923,101165808427141),(925,3449191),(926,107606942186589563183054925),(930,2271899778577775274351287710793772),(932,25636233287),(934,66524480405536),(939,7822077086474584399959),(940,3481969),(941,1085494518890045575),(944,227055728476210),(949,1531274456545263635),(950,1153045214430175327),(955,1085493419378278533),(957,73752924623181824370901077),(964,25300533280),(988,8120655904),(989,14295523389),(992,1711493766911451233),(993,25502195757),(1008,86871217586308),(1023,9003024534996757266585),(1024,1013428126947205273),(1026,12544240884268099321933),(1028,1603343596529418276),(1034,123706870472837),(1038,66527366266921),(1041,262472306053471625433672433730),(1056,3129583),(1063,15100829857),(1067,1585329197751713809),(1074,131407076245681),(1075,1108007568553976006),(1076,12544204851622588293140),(1078,8523395679381877997718),(1083,1116972980930379896),(1096,1396176914292989974),(1102,1720545488870629398),(1107,208914457731149),(1115,25502253115),(1117,6308091860250353609142682482032660),(1121,828746454143238240),(1122,3416421),(1125,3383639),(1126,3383607),(1128,3416445),(1131,25636511847),(1133,1333122117772058660),(1135,6308642854),(1136,2809950),(1142,3383679),(1143,3137917),(1145,84122774044758),(1150,129671387903038291399876629),(1152,8120573999),(1154,8121057340),(1155,2891897),(1157,53332421550112),(1158,140754200477909),(1160,3383390),(1162,7932847631706153353351),(1163,3416405),(1164,132506654990502),(1165,127008962699430),(1166,136905708183736),(1167,127008023134358),(1169,495447641896403014),(1171,2793593),(1172,720660063086346249),(1173,8892344075504718553248),(1178,107605171299158485924904964),(1180,8120565792),(1181,210013633912911),(1183,7382368288),(1184,1116976830026424440),(1185,8302025743298779676831),(1186,1013422626436186257),(1190,8191070525740457050254),(1192,25300967527),(1193,1116976830227611732),(1194,262470492037476332793191841836),(1196,968383332164452484),(1197,15053034108739421585474),(1199,963872035351216168),(1200,10268876884),(1202,8120926268),(1203,13758939272),(1205,1108003719927292039),(1207,10805780576),(1208,227056735281246),(1212,1031448024155627655),(1214,3383655),(1217,1819512527466643500),(1218,62129789771824),(1220,9445818464106672947397),(1222,7932928701997742358660),(1225,14295867540),(1226,1108016365720846471),(1227,720660063086346385),(1230,3121463),(1231,1121512867863625752),(1234,184668477590741000),(1236,15369674915),(1237,1008922872884494423),(1238,720660063086346375),(1239,959356338948546585),(1240,2271904730338006202848682145497134),(1241,7248240688),(1245,3137847),(1246,1333088032240345093),(1247,72845455265533977341075592),(1248,9003092097790079762628),(1249,136903627808952),(1251,9224371956933029675167),(1259,720660062951104521),(1263,6174507040),(1265,7248248864),(1266,74357940935341591244529842),(1267,25502294061),(1268,1720583986340569148),(1270,208914793406556),(1271,7637672709877039988872),(1272,175928370397209),(1274,73752924623181820545638420),(1275,1787965337157812228),(1276,1121526064957112516),(1277,8191210144476133793927),(1278,9445818464106672685228),(1283,25503309916),(1284,1783483730447679532),(1285,175925014896672),(1288,108099036849946628),(1289,229254684647484),(1291,2891870),(1294,29319845686869884097691656),(1295,171154379704025096),(1296,995409880617107592),(1299,27808430166941764950343700),(1303,1098996520874180756),(1306,84122639843412),(1311,127008694296791),(1315,33551491928950896100589612),(1316,130857387729111),(1321,208914793406524),(1323,136905708314808),(1325,136905372737720),(1327,59847953106111429574983815),(1329,991326),(1330,210023567122598),(1331,1080990368634101844),(1332,1035945576267300947),(1334,3088478),(1340,208913987936333),(1348,71939277558301698171330705),(1349,140754200477925),(1352,25636380763),(1356,9150301217023463555192),(1359,1540340480276619286),(1364,32040297760945562395926534),(1370,20804460563),(1371,20803952659),(1372,1612345298024710185),(1374,229254953082957),(1376,9150589481488032718968),(1380,122060220391559),(1383,1585320400853270560),(1388,74961075454362627395952760),(1389,968361341327933585),(1391,25635987503),(1393,3129451),(1394,208913383694381),(1395,1720577375379226671),(1398,20804231206),(1400,68916594074378699415814276),(1401,207264854761513),(1402,170427591024662),(1403,25502244956),(1405,1026937276561793160),(1406,1826937),(1407,1116968032187777040),(1408,25502122043),(1409,9150242661430939549736),(1412,1612345298024325127),(1413,32704221383903586515657698018156219924666260799492),(1414,10330559509787811454981),(1418,108211847827261846859669536),(1419,544953148775759880),(1422,1603340847884836932),(1423,1603336998922854436),(1424,21475319840),(1427,828746454143238290),(1429,871611341558262914637088686096),(1430,886449696736189497494751879175),(1431,1085476375001964680),(1432,1720568578212225056),(1433,108312969494662),(1436,8523395679379461947524),(1437,25636380751),(1438,1153045213557809305),(1439,950348592085876873),(1445,33854018585804027250196524),(1448,1819512527466668073),(1451,127008023117960),(1452,1117025213370474616),(1453,8121057372),(1455,1108005919286091926),(1458,13209309965288424726560),(1460,1085491220019617913),(1463,134153036562595),(1465,29319919473846178935914504),(1474,1108003719927685279),(1476,118211459817607),(1477,1026937276561686660),(1479,13960265861),(1482,170428396429350),(1483,132504439890055),(1485,1026937277233332422),(1486,13959995525),(1487,25703006230),(1490,12544240884268098854917),(1491,544988887534764064),(1493,14020070484906189889568),(1496,123160269267102),(1497,1153045213557817503),(1500,1013431976714698905),(1503,1035950524204638342),(1512,1842034377115516977),(1517,828750302635262087),(1518,1261055726097432584),(1526,1540282755446358041),(1528,1013411081497002132),(1529,1153054011597529264),(1535,991342),(1537,132504910069896),(1538,15503482966),(1539,229253879316557),(1540,544986138151632964),(1541,36573917050347925769756694),(1542,15089819494548301324294),(1544,208913585365052),(1547,132505447014536),(1550,1261061223655587860),(1553,9224371956932157210771),(1554,1153045214564933785),(1555,8892253978219376681096),(1557,959381083127947397),(1559,66527366406185),(1561,1013431975909367967),(1562,188022595969046),(1564,8264857501485405077600),(1566,1108009218089869462),(1567,720660063086321797),(1574,391849453008625668),(1575,74357461301979076927676551),(1582,25502122029),(1585,1121530463808921815),(1586,262472305979671137240172052546),(1589,1108003719927685270),(1591,716156463458975889),(1592,1076486769141743812),(1593,170980635459634),(1594,122060220457095),(1595,1098995421161300116),(1597,8191322730618124664967),(1600,544997684097597508),(1601,8781650092015765151889),(1602,118211392823431),(1604,123709487833223),(1605,131957301805245),(1606,8121098343),(1609,981897982155882520),(1610,25503989805),(1613,56494339993990114379708428226505752596),(1614,1085493419378417797),(1617,544997684231348246),(1620,262472003526792244406432153644),(1623,1585320401457225760),(1624,1008926177124515936),(1625,1108003719121936531),(1627,86871619854359),(1630,207265526022223),(1633,13503521126143398363185),(1636,175929444237353),(1639,8120967255),(1643,828750302635278483),(1646,27716886631),(1647,62129320009776),(1648,72846562295392469364818062),(1649,136904567349432),(1651,21475762221),(1652,8855446084306689687696),(1653,1099004218328096973),(1655,25636429871),(1658,9445746397716004733073),(1659,13960249479),(1660,132505782591621),(1661,123709958094993),(1664,134705074331846),(1665,1315075283132653589),(1668,1040449725382467729),(1669,53332152811545),(1670,8302021238599640678559),(1672,9445746397716004724881),(1674,1108009217821393103),(1679,8855365009064680710278),(1680,210014305001551),(1681,13023815693936053395461),(1682,32040039493016631397294126),(1684,68010268689594547740885152),(1685,1085462628690698376),(1688,828750302635261968),(1690,136905305620664),(1693,123709890871459),(1695,184668477590781969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x892120c9a9066d 0x91e19b82970192 0xea212fc84f066d 0x126c12f8d0d08a6) (w 0x12c43b89650fb2 0x1eec37a841f048e 0x892123c349066e 0x8c41282970096)) (q (w 0x32438782470dde 0x31c001404b866e 0x13143878301018f 0xa5c0cf84a50e3a) (w 0x1bbc0258727066e 0x2cb401981648193 0x1a04285819f162a 0x25f43b489170ee6))) (q (q (w 0x180c3b887210ece 0x157c58e830104b2 0x1c543018769118a 0xcb43738c05052e) (w 0x21dc3768337067e 0x1bbc02587270192 0xcfc49383808067 0x21dc377804b0e4e)) (q (w 0xcda019c0330192 0x30441a240c9980a 0x1d3415286b30d56 0x1b4c0cf8b650f76) (w 0x25f43b488d10ee6 0x2c5407386030ece 0x2c7412c856f033e 0x25f4390855f0602)))) (q (q (q (w 0x1da43b38771118a 0x32438a850b0c06 0xcfc19686e708ba 0x1bb40258727066e) (w 0xbf44e140c98066 0x594180800282cb 0x2094019804b0e4e 0xa5c19b870f0192)) (q (w 0xa5c19b40c9866e 0xcc4d7833682cb 0xce025872702ca 0x12c112c5190e4d) (w 0x3c38a81650192 0xce19b8033104a 0x23f417e81e10e1d 0x34c3c5878305b2))) (q (q (w 0x158c4fa86530c4a 0x17bc14b85270242 0x1bbc2528337038e 0x2ccc019804b0e4e) (w 0x90401940c9867a 0xc3c06540c98192 0x129448b8a13089e 0xf240e386030ed2)) (q (w 0x1c9c599833f0dde 0xcc06488770096 0xcc19b89a9066e 0x12e20f827e8067) (w 0xa62064c05b06b1 0x6c461f40cb8596 0x71e1e384e082cb 0x14b20e0cd3b0381))))) (q (q (q (q (w 0xcc24541e18792 0x91e2c686628483 0x1d1212cc5571361 0xcbc381425f8aaa) (w 0x606197818084ff 0x2ca0f9c58903e5 0xd8402140b3884a 0xa662858b2c8087)) (q (w 0xb2e30d82ef0005 0xa156c2ad0005 0x75400142af855e 0xace159800283ab) (w 0xa154c2a90005 0x8a400142a7854e 0x23604680028453 0xa047c08f0005))) (q (q (w 0x1cc00140838106 0x1ee03d800280e7 0xa0ebc1d70005 0x7f400141fb83f6) (w 0x7fe0ff800283fb 0xa0edc1db0005 0x8840014087810e 0xb6617480028443)) (q (w 0xa174c2fd0005 0x8c4001422f845e 0x80e10582028007 0xbd20f1c20b03c5) (w 0x82c04842318416 0xc941298c0a8123 0xaec024420b9272 0x151c14182028093)))) (q (q (q (w 0xce419e85ff0a9a 0x301c2e781cc8507 0x96c2b1825f0a4a 0x154c49d84c10c4a) (w 0x1dcc32d8513094a 0x23b44be876911a2 0xe0a0e6c6050ece 0x734531425b8096)) (q (w 0xcf419681ef15fa 0x32c4141871508ba 0xe94019833904b6 0x3b4377839b073e) (w 0x42429541cd8dea 0xcf40e682838792 0x16d41c141cd8066 0x21dc4fc85fd1516))) (q (q (w 0x1bd4019833d039a 0x23c1c441cd8672 0xbd64838ace85df 0x28bc24d80d31439) (w 0x3f45b942fd88aa 0x173c680847b097a 0xcc17a86ef05fa 0x2cba17ac33b0672)) (q (w 0xfdc17a42fd811a 0x6741c4838300c6 0xbbc39182fd0032 0x1bd4019825b1962) (w 0xe7c1d2839b0672 0xa5c19d845a84b7 0xcc07983c70242 0xbd412d827885eb)))))) (q (q (q (q (q (w 0xa5c1cf83a50736 0xa5c18642fd8242 0xbd43ab870f0242 0xc74055801885eb) (w 0x1c9c30587730da6 0xce401986f505ea 0xbd617e8121052e 0xbf617a82ed10ed)) (q (w 0x1bbc0f683ef0e1d 0x186c31b8727041a 0xcec01986f505fa 0x48417a8877052e) (w 0xa5e6548632841b 0x2ca17ac19b0649 0x31c41c18091177e 0x296c20f82e9071a))) (q (q (w 0x18dc007820d0066 0x1c8c11284610dea 0x21dc0078715041a 0xef417486188123) (w 0x244063870e8167 0x70c295422590ee 0xef419e8033039a 0xbf6048870f10ee)) (q (w 0xbf418085410e4d 0x21dc048870f044a 0x24610687230dea 0x7043f081a91285) (w 0x1bd420f838306d2 0x2b7c35842258066 0xaec13a823c85fb 0x116a186c2e305ce)))) (q (q (q (w 0x10d41e380330192 0x1804118431d8dde 0xa6a18fc20d0122 0xa6614c8b6513ee) (w 0x67c0c980d50cd2 0xc7c14186ed174a 0xcf401986e7065a 0x1a04369831d0482)) (q (w 0x1da446889170ee6 0x1dc4390876712fa 0x24411287270c0e 0xa62019c20d0e46) (w 0x640ce819301aa 0x7141198715011a 0x2e9412d8c050386 0x1b9c19686ed0602))) (q (q (w 0x1b4c18e824108c2 0x234448b87730d02 0x1c843b3897d0ed2 0x89439386070ee2) (w 0xcc10687230122 0xc3c0cf87888033 0x641e481cd16de 0x89439386070066)) (q (w 0x66048820d0e46 0x6438780230121 0x64116870e8067 0x356048820d0e46) (w 0x2f720c9c27f1269 0x1dcc3408d03003e 0x1c3c10687230c12 0x2f720cec0910032))))) (q (q (q (q (w 0x6742af80210302 0x1a9c34886d70326 0xcc373832d0d8a 0x15c446287730d02) (w 0x1da446882dd0a16 0x1d9c06a87150086 0x24400c870f0c12 0x2fb2010c20d0e46)) (q (w 0x232c01084310992 0x83439186090ece 0x8604880190e1e 0x10e31887c30619) (w 0x23b4010810702ba 0x1da43b3865b11a2 0x1c3c22e86090ee6 0x83439180910032))) (q (q (w 0x3b437740198dda 0x6637a80190066 0x192a010c3c705b5 0x22b2019c5510ed6) (w 0x255206ac8b9001e 0x129c26384e504a2 0x60608a847682bb 0x64e15782a9049d)) (q (w 0x620cec08f0715 0x16641f480b1171e 0xdbc2ff8a490a1e 0x264c2338cb08163) (w 0x620e1c3c700b6 0x300a0e2c113021e 0xf0405841cd8696 0x90616c82d2841b)))) (q (q (q (w 0x29b2128c0ef0279 0x10a074c0e9097a 0x1d9c32d88d111da 0x149a021c7730ed2) (w 0xb4a12dc1050b6e 0xa0e077827f83ae 0x8ca14dc0830289 0xb0a104c1050412)) (q (w 0x43c28f8b330072 0x1f9c3268c390226 0xe6007846105f6 0x1f9c61c80df1185) (w 0xe403c80850122 0xbaa01cc2ed0c02 0x227c0d7889705ba 0x8c44d885d12a2))) (q (q (w 0x2284301876911a2 0x27a406140798072 0x8c070887a810b 0xa5a048c0391142) (w 0x15bc12c40e18ade 0x8e418888b713d2 0x1a645a5410f8c62 0x44e64a863113d2)) (q (w 0x148424681cb0481 0x14ec5a580e10272 0x32c2070c4cb192a 0x26404e8019014e) (w 0x5d40a8814f049e 0x26640782f702f6 0x644fd80590a95 0x166183814d030a))))))) (q (q (q (q (q (q (w 0x5c418d83cb0485 0x6c05680590322 0xe5c345864f0346 0x26424d8b5b0ade) (w 0x24e407e810b060e 0x9bc2c489010086 0xc3c4b780eb01c2 0x132c2bf810f0226)) (q (w 0x18c455a84bd0992 0x1d6404888970c66 0x196c46288d111da 0x1d9c3b787e70da6) (w 0x226430387730ed2 0x48444d885d00f2 0x2d4200dc0391142 0x754082403995da))) (q (q (w 0x14e0fd8053049e 0x8ba02cc3530031 0x3400c405380a6 0x1b64006c0170026) (w 0x5e26b800c8027 0xe5a03cc01b1111 0x20c00c409197a2 0xaa402981050133)) (q (w 0x464075847f09fa 0x27608482d90792 0x1e5a053c2d90835 0xb9a056c1b50352) (w 0x32070c12304ce 0x4411240a5814a 0x34a2085c0150016 0x33ec0da838b095e)))) (q (q (q (w 0x42e0858421011a 0x16e4193836d0b59 0xcfc2f4806e821f 0x1be1e485290a4e) (w 0x6cc2ae41138ac6 0x5d604782d902a3 0x17e119805f0411 0x44a0c2c0231111)) (q (w 0x1e43e44113861e 0xbbc1a9811c80f3 0x246c0ff836f011e 0x6460ed84e6823b) (w 0xf24293856316b5 0xb520d1c50f0212 0x2bc49c41af857e 0xc2c1fd83970266))) (q (q (w 0x67c30387730d02 0x46c52f413387fe 0x1ce1bd81ff00e6 0x46e07a86d505b5) (w 0x76e1e4831703b9 0x27920eec4ab0771 0x10bc3b04225857e 0x1a340e94239857a)) (q (w 0x11e4de8047024a 0x284c1908bab1655 0x129458089830dca 0x3072092c90711a2) (w 0xc2c325855101fe 0xa7c147812481ff 0x49646884a515ca 0x181c3b488d115ee))))) (q (q (q (q (w 0x108c6844241894a 0x96608480028487 0x5400580110031 0x10d40798c768017) (w 0x23c60b4011878e 0x2c8407382fc802b 0x309c05280bc852f 0x1fca052c2b3034e)) (q (w 0x1ed2157c7b515b6 0x2965ac8aff014a 0x3216ac2731695 0x4d400c42dd89b2) (w 0x6c44cb413586b6 0xbbe2fe8a8a85d7 0xc1e04787371319 0x250a04bc0970019))) (q (q (w 0x17640c1430d883e 0x2da18dc43b187a 0x160407240b7854e 0xc7625287c481cb) (w 0x9b218fc5ff189d 0x20c0b9426d8b12 0xb6226802c864f 0xcb625c84b10019)) (q (w 0x93a197cb5f0019 0x2c0a9424f8016 0xcce005839e82a7 0x2ce219ac00b0825) (w 0x2c01b43378016 0xce60058b3e806f 0x34a219dc00b0a29 0x2c145433d8016)))) (q (q (q (w 0xd1600587fe8517 0x2721a4c00b12b1 0x2c0c9409d8016 0x2e00580528327) (w 0x14e25e81810fe5 0x247c5ac833916ad 0xf042ff811516be 0x10241b4819c8303)) (q (w 0xcce6428332833b 0xcc4fb82390ded 0x33ac33340338616 0x7211cc5070a02) (w 0x117a00ec3610996 0x95435743398ba2 0x33bc590832b12b6 0x23b436886290c4e))) (q (q (w 0x19e433b867f11a2 0x108c1598ad884ab 0x294c4ce82e28657 0xd6631e82ca8697) (w 0x621b3c3050f8d 0x2a2203dc08700f6 0xde400940878822 0x4e25a81a90306)) (q (w 0x108c6158b970031 0x225c31b890c86db 0x6a416840ed81da 0x162c1b0892285a3) (w 0xb443d743618996 0xdb2168c89b0fda 0x33dc1be436d86be 0x133c00643778706)))))) (q (q (q (q (q (w 0xdee4c4838686f3 0x2d6a050c0a10031 0x18cc54881f302ba 0x1d643b388ed0c62) (w 0xda0aec6070ede 0x60c0064037840a 0x624229833902be 0xde20afc1a9096a)) (q (w 0x23408581cd09a6 0x28fc1b780368217 0x10f468a403789aa 0x2c62ff80bf0162) (w 0xcba0c4c1c11845 0x5ba0e0c11504fa 0xd720b7c4a90942 0x2ec41f883571492))) (q (q (w 0x45c1d783370926 0x1e1b785ff000e 0x620e6c3750831 0x19b4698407180e2) (w 0x3a6074860a840b 0x28c1ba8cb30031 0x894127427d8bfe 0xcde1748a56865f)) (q (w 0x29c3e343398bfa 0xd5e66787d4814f 0x149a1bcc2d90689 0xdf6187856307da) (w 0x821c0c1f31161 0xb8410b82b90396 0xc4416a8b4b03ce 0x23440618c95061e)))) (q (q (q (w 0x2bcc369865b0d46 0x18142ab87730ed2 0x14fa1c1c30b17fe 0xa5c4f84385919a) (w 0xc2c0cf8c951676 0x1da446887730da6 0xa5e303876711da 0x8f65058b210479)) (q (w 0x97a0afc05b02bd 0x145c16f425f8762 0x1014199832c8713 0x149a199c435038e) (w 0x12d40e3438f9916 0x18921c9c5dd0723 0xc74089c9650226 0x181c3b4891711a2))) (q (q (w 0xd3c16c87d50f8a 0x20c10443958212 0xdf44b242098032 0x2743ea831d16b6) (w 0xe54084834f0792 0xe5664687cc86fb 0x1f543e9831d0346 0xe6e1a782d90347)) (q (w 0xe2c4b380b519d1 0x414119805f18ea 0x474047818b0412 0xe6c08483c90232) (w 0x68c27180a706fa 0x6202fc34f06fa 0xf0424281c1000e 0xf2428785ff0d1e))))) (q (q (q (q (w 0x2d6074887e800f 0x236c05582eb0f59 0x72c0ef82cd11e6 0x2d409284a50226) (w 0x1a8c48b88d10f82 0x181c3b987690da6 0x138c003859f069e 0x177c0e087f2823b)) (q (w 0x68e1e482cf05b6 0x10140d2835b0031 0xc3c0d181df0fe6 0x68415741a381d6) (w 0x129407581a313be 0x17c1a7811d110e 0x12f40a58476823b 0x21fc40e835f14c6))) (q (q (w 0x43433a86e28297 0x14cc15e8b0906ca 0xb2417082e70b16 0x1dcc32d81ef0522) (w 0x2c9a086c76712fa 0x1fac0d0c0eb080a 0x72c0ef88db11e6 0x1f0425281250226)) (q (w 0x245c3b986a30b3e 0x52c303876911a2 0x4961a784e3000e 0x6820a5c3490715) (w 0x43430541a1822a 0x4940d087f28347 0x2ffa08ec05f023a 0x138c31d84a50112)))) (q (q (q (w 0x2263b488d10846 0x1dcc36980ab0f4e 0xd3c43c805f0c0e 0x181a08ec11d112a) (w 0x1f541a787c50112 0x1dcc36980ab0f2a 0x17c08e87d50c0e 0x2ffc54883808113)) (q (w 0x1d9c47680e916b6 0x181c3b488d11602 0xc2c10680b5094a 0x13040f940b5869e) (w 0x2d6c5318bff0622 0x2d43e9831d12ca 0x61a05ac34f0616 0x45407581a5080a))) (q (q (w 0x22405a805e823b 0x2ffc58081f2816b 0x23b454884a50c4a 0x181c3b4876711a2) (w 0x2d443c8893024b 0x2d6044834f0616 0x22f4106854f1165 0x2d444a87d500be)) (q (w 0x226667805f8112 0x2d625185e903b5 0xf240c881ff0031 0x6461f78886830f) (w 0x17e02f834f0112 0xa5a044c34f00fd 0xcbc00641db95c6 0x7ce524868f0b26)))))))) (q (q (q (q (q (q (q (w 0x18c40f78b311985 0x67c57183290072 0x1ad415240398e9e 0x4cc606855107f2) (w 0x2e9c27884c7005e 0x24041298103094a 0xca424e820b064a 0x1a04369819f15c6)) (q (w 0x23b43b489170ee6 0x181c3b887210ece 0xe2099c0890207 0x3fc0cf83290542) (w 0x1c8409983df161a 0x1b4c32d868111da 0x181c3b987670ee2 0x17c185819f0112))) (q (q (w 0x13c4260825e8073 0x62044cb3109d6 0x12944434005800a 0x281c03740ff869e) (w 0x5a2099c91711a2 0x18c456f82fd07fe 0x1c6c3c5832907b6 0x242c26381330d9a)) (q (w 0xc3c18883130e3a 0x5a6084819f13be 0x7fe16983ed0ef5 0x22e41a78169110d) (w 0x224312420b81fe 0x65c39287850f26 0x2260cf89df0626 0x2220ffc3c903fd)))) (q (q (q (w 0x22e41a788870a26 0xe4185820b01fe 0xff4048420b80be 0x1b3438d820d8652) (w 0xc3c18884c70266 0x22e407f89df0e3a 0xd3c443890b0212 0xe402f830b033e)) (q (w 0x2c3405d40ff8416 0x4a43908ab71a42 0x1b4401f88cd11da 0x242c0ee86cb0d9e) (w 0x67c15082310652 0x22e41a788870616 0x17c090820b0b3e 0x17c0cf82450072))) (q (q (w 0xd3c01c8887094a 0x23c12d403981fe 0x81202fc3c90212 0x176c02f807d12c2) (w 0x7a40f68a570836 0xd3c3e28885133e 0x2ee1f7836680bf 0xe430082e919c6)) (q (w 0x7b41f7841a81ff 0x4ce01c805f05da 0x645648c8505b9 0x7761e48355090a) (w 0x179c4b584730009 0x1edc20281dd0bd2 0x11e2105c3c9061e 0x77407e84bd0bce))))) (q (q (q (q (w 0x23b420282e70c66 0x1e143bc82610cb6 0x17f4105862913be 0x7bc02f84a509c6) (w 0x4cc05d800f0f9a 0xe402f860101fe 0x1f4c31e81e880bf 0x17e01c84e300be)) (q (w 0x77c03284d9138d 0x179c4b58b850032 0x126c20281dd0bc2 0x3f42b6838c81ff) (w 0x1942948b5f0b6a 0x2e1400c81df06a6 0x1960ee85e712d6 0x782099c315035d))) (q (q (w 0x41400c80f50062 0x101409981930016 0x12005c1090792 0x17a42f3896b0192) (w 0x10144ef81dd061e 0x21e43f185fd01fe 0xd3c0cf83c90bc6 0x1a0c4478168800b)) (q (w 0x141748ce3094a 0x2bdc4778ae28063 0xc4044c4a50112 0x7fa002c513000a) (w 0xc2c0024031861e 0x277a002c03900be 0x5b40f040318062 0x289c06982d307ea)))) (q (q (q (w 0x338c44981070856 0x22141e4810905d2 0x67c2528089069e 0x141a788850a26) (w 0x1601c830b00be 0x267c2cf84e31a69 0x17e01c8005069e 0x18f430082ef0175)) (q (w 0x1402f859f09c6 0x153c1d3405f8072 0xba43008089869e 0x153c17440bb99c6) (w 0x348407140c999c6 0x23b40948721156e 0x1b2c36786d1119a 0xa840cf83291216))) (q (q (w 0xba405d80c901aa 0x21e205dc60119c6 0x17c05d834f0a32 0x32601c830b000a) (w 0x3240cf84a50061 0xe402f810905d2 0x1d404080188063 0x142a7803080eb)) (q (w 0x21fc341888c8063 0xc2c1a780bb0062 0x17c0028039001e 0x2bcc0748878800b) (w 0xd3c3e2809d0c0a 0xd3c4cf8a5a8063 0xd3c04e87c48073 0xd3c5b4887a80bf)))))) (q (q (q (q (q (w 0x2061a78005110a 0x9dc67084f30b85 0xdac48c82030502 0x2ee2c8840d0eb6) (w 0x20425b84af001a 0x221443f800510f6 0x221c018805f069e 0x1f14442887b0072)) (q (w 0x822018c005069e 0xf2416c811912f2 0x3a445040398212 0x3340ee803a80bf) (w 0x12a40de403b8bd2 0x245c4688c950226 0x1da42c6858b0da6 0x144c3018bff0ee6))) (q (q (w 0x1f54084830b0f9e 0x143e483c918c6 0x186a040c031013a 0x38e31b80c985d2) (w 0x2043e380230faa 0xc4002809d0f92 0x1e40f6805e8103 0x1c202fc081000a)) (q (w 0x1c6075813d02ca 0x23441708c950091 0x16342c586d30cb6 0x181414887730ed2) (w 0x3fe0f785590046 0x2544a680a902a5 0xd5404f8667001a 0x5640a680d10bce)))) (q (q (q (w 0x26b46378019019a 0xf240d980eb016a 0x1fcc64e81c5008a 0x7bc1c24045808a) (w 0x17c07f8044812b 0xaa02fc0310102 0x1d2464a85cb0576 0x7bc16482e119de)) (q (w 0x23443b9865b0da6 0x18143b388ed0ed2 0x144c30887d50057 0x1f243e780310616) (w 0x206040800500be 0x60c0d48bb31925 0x17743db83c906aa 0xf2430985d90bb6))) (q (q (w 0x1f1c01187d50c6e 0x1402f87c90102 0x14c401c405f8062 0x1872040c005113e) (w 0x27e2ed846f02da 0xb6408483c905f6 0x8c04080a68153 0x1f4c01880a9117a)) (q (w 0x144c015408180be 0x335c00c40a9916a 0x2d60ab8737038a 0xbb43f880d1835a) (w 0x20405488bd0233 0xc2c02f889f0fa6 0x93a02fc031000a 0x1e2040c22504de))))) (q (q (q (q (w 0x22643e4889f000e 0x8da003c05f000a 0x298c5ff83110626 0x275c17340a98186) (w 0x6cc075865b0c1a 0x2a43b9828f03ce 0x80a0abc8ad0c0a 0x15244ca80a904de)) (q (w 0xc2c5ff857f0aae 0x55c28785ff02b3 0x17c003809d0616 0x85c0e582da813b) (w 0xa3c0f3830f0d46 0x181405480c30ee6 0x143c0ac85df01d6 0x274053888d111e))) (q (q (w 0x17c18583c90046 0x114003409d8062 0x2044aa4045813a 0x16e445b800d0952) (w 0x158c2ba83dd0c4a 0x23b42598c950c66 0x1d9c2bf86d311a2 0x181c5ff87730ed2)) (q (w 0x6dc287830b0792 0x1f1a040c5ff0c6a 0x3c3ea80230e22 0x17c01880450f9a) (w 0x2c44494045800e 0x22c400788bd0046 0xc402f8007008a 0xc64348448800f)))) (q (q (q (w 0x4241ee88230225 0x144c01586330c62 0x234448b889b0616 0x181c3b388ed0ed2) (w 0x141a7846110f6 0xaec02381ce808b 0x17e17082e70b96 0x1443d80450309)) (q (w 0xf240f94045869e 0x17fc31a81b70a1e 0x1444f80451132 0x141a7887b030a) (w 0x1400587e6808b 0x1641c6400b85d2 0x179c211807512d6 0x101403281dd0196))) (q (q (w 0x7bc09082ef0fce 0x17f400788990016 0x227c02288a1000a 0x32a005c007000a) (w 0x18c0f28a1f011a 0x4cc0c98105045e 0x4841e4810905d2 0x301c1074059820e)) (q (w 0xd8c35d88bb122e 0x41c0c682e706c2 0x144c02c81ef0856 0x3c44c889b0616) (w 0x22241a7800510f6 0x227c02288a10016 0x62005c007000a 0x120c31940458eee))))))) (q (q (q (q (q (q (w 0x155c0b7811280b3 0x2ffc48b88d111da 0x1fc30387690ece 0x196002830b069e) (w 0x3d402a8b030295 0x23b442085be813b 0xc944f186cb0ac6 0x13f416d8193061e)) (q (w 0xec3da819b013a 0xf2420f82cf0216 0x19430881090242 0x2c00384610212) (w 0x42e07a8018813b 0x101464480750089 0x8f43f5819b0f5a 0x155c64a80810056))) (q (q (w 0x2ffc36988d111da 0x181c3b987690ece 0xc2c1a7851300fe 0xae003800b013a) (w 0x101400c803b0851 0x1fcc26a8c891866 0x107c09086110462 0x1c005809d0056)) (q (w 0x7bc677805e8057 0x245c351865b0aae 0x1b4c3b488d1192a 0x23b431983dd0ee6) (w 0xee5ff86070ece 0x24641b981890031 0x326a022c54b14ca 0xb9c2e58123180e)))) (q (q (q (w 0x1140f2805f85c2 0x65c01d82870d1e 0x144c03281df0212 0x11b401180050792) (w 0x155c48b865b0afe 0x1da44688c950616 0xf7425e87730da6 0x181c3b388ed0c66)) (q (w 0x1c005834f17fe 0x1a54692403b8056 0x116265867904aa 0x18c27e819304b1) (w 0x114096813101a6 0x4241e481e503ea 0x83a022c545020e 0x1aec45d89170d2a))) (q (q (w 0x41c32082e706c6 0x2bfc15982588103 0x794022819b0f6a 0x132c45c85130102) (w 0x1161a788870a8a 0x61c127805509f9 0x27608483c903fa 0x27448c822309fd)) (q (w 0x6a402288b3036e 0x22542a287f3097a 0xec185841f01c6 0x116003800b0056) (w 0x170c0cc828d019d 0x18c425e857f0896 0xb9c32d87930c66 0x21e431b81ef020e))))) (q (q (q (q (w 0x44e20f8887074e 0x60a096c1ef0101 0x153400485d90bba 0x19c0e940099232) (w 0x35c3538aa90d1a 0x1afc45d86950cb2 0x240f282e70d76 0x4b4459850f0d1e)) (q (w 0x15141af84c90996 0x2254083818d0fe6 0xc2c1e485131172 0xec1a780450226) (w 0x26003800b0056 0x60c033cbb30019 0xca414f87e5015a 0x1e9a0a5c9110d96))) (q (q (w 0x6a40da804f1a7e 0x18dc0a584bd0896 0x5c3f2404f83de 0x107c0cc844b0492) (w 0xb4200bc04f0c6e 0x4b426480db0936 0xd8429785450d76 0x5c083842b05ce)) (q (w 0x2b4225401783de 0x41c2978545097a 0x17741aa8017111a 0x18dc54585d90bb6) (w 0x144c0898009001e 0x14185834f0792 0x1c005802b0076 0xbc42384009808a)))) (q (q (q (w 0x17a464582da802f 0x77c1a984850a52 0x6a40b584dd0956 0x1fc4015c4d51912) (w 0xee004800b0792 0x13742ed838f08dd 0x6a4084833705d2 0xd8425e87f1025a)) (q (w 0x22d41e485130a8a 0x22f400788b10856 0x224c1a788850046 0x1c00580090076) (w 0x13f412740078616 0x6a428180668013 0x22642bf8a488017 0x10cc4508c8d17fe))) (q (q (w 0x1c2cf87c90c7a 0xce4450403b800a 0x171c0188470808b 0x14f429c848707b2) (w 0x11c4be858112e2 0x192018c1ef1946 0x42401d804788c2 0x5a022c005008a)) (q (w 0xf444e0862f0b4e 0x292405f857f0732 0x143c476859f0792 0x1da448b80311132) (w 0x181c3b387730d46 0x226c230803b008a 0xc2c003834f10f6 0x226200bc0050a26)))))) (q (q (q (q (q (w 0xc6450800f0a9e 0x140038045002e 0x5c0c2887a802f 0x34d201dc005069e) (w 0x228417480070b3e 0xc201dc0050076 0x5c444803b0046 0x1c002834f10f6)) (q (w 0x1c01c8394800b 0xce43ea4017800a 0x2c40028039002e 0x5e00280070b3e) (w 0xc600b8109008d 0x1b4c0da87090f69 0x235c31c87930a12 0x1c01888b30b3e))) (q (q (w 0x5e00b80050672 0x6ec34380c505c5 0x25541cb82bb0622 0x167c05880168063) (w 0x143200bc005000e 0xac3f5403991da 0x1c2a7859f0792 0x167c0588005002e)) (q (w 0x86200bc005000e 0xd3c236834f02ea 0x8c03280a68057 0x42400b80050056) (w 0xba404f83368057 0xd3c1e488870077 0xf2401d40458212 0x5d43ea403b8212)))) (q (q (q (w 0x167c002802b0076 0x235c2c24047800e 0x23b40fc835f0c62 0x54c2bd806e809f) (w 0xa9c156849b096e 0x2bfc13880031a22 0x13c36586f70e12 0x12f42cf86390212)) (q (w 0x22541a781070a8a 0x34c066826a809f 0x22ec2878187013a 0x79404082e71166) (w 0x1fcc2a284cb009e 0x144c44a88b9020e 0x11400b80470616 0x1c2cf80050056))) (q (q (w 0xae003859f0076 0xcc41d58c2504f1 0x18cc31c8d25097a 0x1b4c47680391992) (w 0x11b43b987670f8a 0xd3c44088790c12 0x14003859f0616 0xee300802b002e)) (q (w 0x1494216833f1811 0x9b431285630a2e 0x2ffc2768ce70622 0xe4664888d0a1e) (w 0x1d9c36988d119ba 0x181415087730ed2 0xf2401d8023111e 0xac00b80070616))))) (q (q (q (q (w 0x11612e88948077 0x1fcc59e82230471 0x11e1e487d50366 0x36c35d867900d5) (w 0xa6014849b0626 0x132426582711a22 0x1fcc2a2852f097a 0x22cc2878047020e)) (q (w 0x3542cf85130c72 0x2241a7854f008a 0x1400b802b0076 0x2d43f54047800e) (w 0x13e00782ed0366 0x132c3d6802919f5 0x151429784bd0992 0x3c02787cd020e))) (q (q (w 0x11406a8513008e 0x1401580890a9e 0x1600b803b000e 0x99c32580690255) (w 0x4a455b89e71306 0x7d40fb88cd11a2 0x33c36586cd0d9e 0x66c2d182a30652)) (q (w 0x5e0a98170800f 0x6cc0a88327027d 0x2a014c2d901d6 0xbc278400b8ad6) (w 0xae33b86f70e32 0xbe3f580e90fe5 0x5c4187829513bd 0xf9c27e849502b6)))) (q (q (q (w 0x2ccc01a813707e6 0xdd46358cb310ce 0xbc2ff80a304fa 0x10d41e38467065a) (w 0x126c16c83cd01e6 0x51201ac7b708d2 0x674196403b82ce 0x3c401d404788d2)) (q (w 0xbc051827d032a 0x3cc21a832d008e 0x1fc401a87b708d2 0x76a01ac7e30fca) (w 0x1fcc303876711da 0x1f9c01a80050602 0x7042ef8450806b 0xf1c0798011022a))) (q (q (w 0x118c199403b800a 0xdbc0458966808f 0x21fc07b85ff0382 0x18143b9810d0da6) (w 0xdc451a404f8f8a 0xb64047814115f6 0x1f1408a804f000a 0x2b6c3da404f808e)) (q (w 0xd7c04a86cb0156 0xb6411584771166 0x4408a803b1582 0x13c44387d501e6) (w 0x1b4c05583508023 0x224c4af86050ee6 0x2d201dc7c706ce 0x1f1c43c803b034a))))))))) (q (q (q (q (q (q (q (q (w 0x11c01a40118022 0xec03f88868077 0xa5a01dc0350022 0xc0401d8895111e) (w 0x4600280350022 0x44444804710f5 0x87c0f14011806a 0x31ac0b38346806b)) (q (w 0x59c14d403b827e 0x45c088841d0032 0x10d41e3832d0076 0xb641e6846901e6) (w 0x339c45b815c8077 0x1b4c468804f8aca 0x1f2c30287730ed2 0x196002830b0f9e))) (q (q (w 0x10d42ff83eb0455 0x19401d802f08d2 0x118c00c402f8022 0x11c01781170222) (w 0x19a2017c01100ca 0x1fb401dc60b12a2 0xbe008802f008e 0xbe01780470fe5)) (q (w 0x4540d5840500e1 0x1dcc369870b0f4a 0x1f12032c7e30c0a 0x220444380650076) (w 0x13a017c011005e 0x1b4c3b488d1111e 0x1444586050ee6 0x44185802f112a)))) (q (q (q (w 0x222402387e68023 0xc1a008c01110f6 0xb6459d80e70cda 0x1edc303876711da) (w 0x1e5c12187ea805f 0x1fc401780ab0346 0x2b8c3b986d30f6e 0xc2c303876711da)) (q (w 0x75411489fc805f 0x34c0d282d30276 0x2cec207830f0afe 0x18944b28bff0c76) (w 0x245c3b9865b094a 0x23b4571876911a2 0x45418586070ece 0x1416c8011005e))) (q (q (w 0x362017c02f023a 0x10c33783430182 0x51c52383971812 0x2ffc55e8b3b081e) (w 0xc7462e86251602 0x245c3b9865b0882 0x1dc4390876911a2 0x23b457187cb1522)) (q (w 0xbc00286070ece 0x2842017c0110616 0x874173860d0082 0x2a459d840f03ce) (w 0x196c25286250482 0x234448b87730d46 0x1d9c4768ae30ed2 0x4d201dc1a30c0e))))) (q (q (q (q (w 0x11e08a840501d6 0xbc008830b0075 0x3bc1a48afa805f 0x13e047814101be) (w 0x25bc0234065800a 0xbe01787c90fce 0x44017830b0249 0x1f242cf811c80cf)) (q (w 0xbe01780670fce 0xc2c033c3010205 0xd042af4069800a 0x10b400184710396) (w 0x2e54319826903ca 0x2e92001c50b11da 0x162c0018b0b0d26 0x231448b86810c62))) (q (q (w 0x2b8c55b897d0ed2 0x49c192876711da 0x1b4c1948901051a 0x2a430387730cb6) (w 0xca4480840500f6 0x23b457187730da6 0x1444b86070ece 0x34ac2be85c48007)) (q (w 0x1d42118c270c76 0x66406584050566 0x227c090830b0006 0x4401780690fce) (w 0x49c0cb4003800a 0x1ae30387730da6 0x1415f80350265 0x35c09180b8806b)))) (q (q (q (w 0x2ffc55e83dd1936 0xc03586330f86 0x1da446889170616 0x1dcc034865b112e) (w 0x181c3b388ed15c6 0xe0028011005e 0x2dc1a68d1f002d 0x75c049803d13de)) (q (w 0x9b200bc0190956 0x49c4f68bff0f72 0x1b4c44b876911a2 0xf600286070ee6) (w 0xf40cc8405002d 0x1ea42cf8073011a 0x181c3b986d30e12 0xc4408740179132))) (q (q (w 0xe4664856519ce 0x234418580170542 0x1dbc3ac87670ed2 0x1dcc36987e7112e) (w 0x1a464680050c0e 0x1d9c4768ae30006 0xe008802f0c0e 0x4141fa85b316ad)) (q (w 0x5cc07781d70412 0x23c03281170222 0x37c050401785b2 0x2b6c21180bd04a2) (w 0xa343da81ab0116 0xbe08a83290156 0x2541af80531221 0x604459802f0d96)))))) (q (q (q (q (q (w 0x1f5400b88a10fe6 0x11c3f940178882 0x1f5400b802f8332 0x45416c804e802f) (w 0xdbc029403d800a 0xf40dc827b1166 0xbc45584410fe6 0x5c00288bd0faa)) (q (w 0x2bc200bc0030022 0xa2a017c0050692 0x26c2ef85eb1582 0x10140bd802f0236) (w 0x24540fd83ba807b 0xd740a7817d0326 0x64017838702f2 0x14202807b0692))) (q (q (w 0x11c0bf886c808f 0x8840eb8349005e 0x101403d803d05b6 0x2bc098402f96b2) (w 0x1b2c33b84ef0652 0xf60cf8911142e 0x7c2023c19f0e39 0x17ac23c404f8876)) (q (w 0x13c01780538bbe 0x260c6918032805f 0x142c12383db1412 0xc7c1c388b307ee) (w 0x11041ce843b06ba 0xc4418987f31172 0xfc455819f13be 0x288425d4033800a)))) (q (q (q (w 0x64017803316b2 0x101403d84410692 0x67c4ef830f0fe6 0x14c16d402f9142) (w 0x277c187802f03ae 0x6fa017c8a1033e 0x15fc1bd403f8b9e 0x23b4019863116b2)) (q (w 0x3d401583490032 0x10140cf88b901a6 0x24fa015c0050fe6 0xeac2bf89550526) (w 0x2d641c3835d1312 0x11041a480190066 0xc4c48588b90616 0x140cf89df0622))) (q (q (w 0xbe01f802e8067 0x197438d829309d1 0x33a01fc19f07b6 0x8ec4aa893f04ea) (w 0xbc07e803f07fe 0xac01981d705a6 0x277c18783130622 0x1ec0cf890b0c76)) (q (w 0x1ed402384c7097a 0x1fcc45e84050656 0xc2c45c88ab094a 0x832015c0051142) (w 0x1e0c18886d30e42 0x131c4f689df0f0a 0xc2c01584a50e3a 0x67c48588ab1172))))) (q (q (q (q (w 0x5c18080051142 0x1400880031142 0x23c141846a8007 0x3ac0d28553061e) (w 0x5e44482d90fca 0x234425289ed0075 0x1f1c00b86070ed2 0x2254008888b10b2)) (q (w 0x19c00280031112 0x2254008888910b2 0x9fa001c0050006 0x46248801901f6) (w 0xf6a00bc0550215 0x255455e83a10e36 0xc44189850b048e 0xbe06380028057))) (q (q (w 0x17741a382b7038d 0xba402d83bd0c32 0x180418287c7033e 0x277c263802a8067) (w 0x21e4252890b0e3a 0x67c44788590066 0x11444583050f8e 0xbc00280030c02)) (q (w 0xc06388888057 0xc043db402b8056 0x10544e1800505da 0xb9a017c0030056) (w 0x11d407e835f02c6 0x2e72019c1ef08f2 0x17ac21d82db19f2 0x2b2400b80190066)))) (q (q (q (w 0x1224362403b880a 0x1e2c15e83ab0292 0x136431988df1926 0x1edc01d84bd09b6) (w 0xc4418989830d0a 0x1f3c2fe83bd061e 0x91c28581ef0fa6 0x1f343e582570b16)) (q (w 0xc007802b0602 0x84404a403b800a 0x1de420280750846 0x277c31482610196) (w 0xc743e987cd0076 0xbb4180830b133e 0xc017802b001e 0x17f41de8619000a))) (q (q (w 0x6843f3402f8006 0xee001802f05da 0x1ea4065806d1349 0x2ccc004403f8f92) (w 0x26fc1c68d2b002e 0xef421180751712 0x1f9c01f81a7080a 0x22640f7803b113e)) (q (w 0xac001800f005e 0xfc2bf80868013 0x1f3200bc1ef01ba 0xbe00287cb0372) (w 0x3c017863d0865 0x242cf80030056 0xee002802b0602 0x225c00481b90055))))))) (q (q (q (q (q (q (w 0xc007803b1132 0xc043e34009800a 0x22240158601060a 0xe00280030012) (w 0x260028ccf1155 0x32015c2d906ad 0x545ac838b0b4a 0xf1c2338005011e)) (q (w 0x221c0018ccf01e6 0x18ec66783ef0faa 0x333c45e40158006 0xa00ac003002a) (w 0xf5c35b403b999e 0x13bc1528caf186a 0x94c1398a1711c2 0xb140cf8201007a))) (q (q (w 0xc2c26288b91a16 0xc00a8ccf020e 0x7ac204818e802b 0x71c1e782a9065a) (w 0x177c002805b066a 0xef417486190bba 0xf41ac87d2807b 0xfe00185e3002a)) (q (w 0x75c07e8a9f1715 0x23c07582c308a2 0xef430c80050bbe 0x1e34383843f05d2) (w 0x11e00184c50c66 0x11c027c5e30005 0x1c200ac015007e 0x6c407e87f30512)))) (q (q (q (w 0x254c03e87b5058e 0xfe26284410faa 0x13c00a80030076 0xc01d8190808f) (w 0xd1c48e403b808e 0x102c0f1404785da 0x11c029c5dd04c6 0x3cc176891d042a)) (q (w 0xdb455c4047800a 0x32dc285805b0512 0x11c3e587cd0f2a 0x11e00280fd001e) (w 0x1f4c17680f30409 0x1e34163873b008e 0xc262807d0c66 0x11e027803b002a))) (q (q (w 0x10fc17680eb0409 0xec023806580fa 0x560278003002a 0x1ed403b81b10e01) (w 0x1c8418788570022 0x333c31987910c42 0xd5c004802b0aca 0x5400185e3098a)) (q (w 0x178c667803e8023 0x221a008c0110006 0x94004402b999e 0x5400180110056) (w 0x150c02983468013 0xbc17680f305ca 0x178c002800f0192 0x167c31e80090006))))) (q (q (q (q (w 0xb2c21f4011802a 0x440048003009e 0x5600a859f0c7a 0x24001804f00c9) (w 0x10a004c0150022 0x41c31881f91122 0x196c2308079112e 0x181c3b388ed0ee6)) (q (w 0x4600280030012 0x2334476889d03f1 0x2403c8107002b 0x70a012c00308c2) (w 0xf4142835f002e 0x1e42a284bd0fce 0x2264001801b08c2 0x444508009001e))) (q (q (w 0xb8a008c009113e 0x8d409c8c810b92 0x1e40838c3505f2 0x226c42e844108c2) (w 0x232c3b9865b197a 0x2b9c3b488d114a6 0x1d642b2876711da 0x4400186030ede)) (q (w 0x5e0028009112e 0x13240728c6513d9 0x217401285450ef2 0x742b284411136) (w 0x225c001846100f2 0x5c450800f1132 0x4600280110012 0x5e00480031356)))) (q (q (q (w 0x217434988051951 0x21ec001842b1136 0x1400488970022 0x10ac63982e28037) (w 0x1e4083801110f6 0xae001800908c2 0x6c67781f5173d 0x1bdc64a802b0576)) (q (w 0x15141b086cb0ef2 0x3c44c850b004a 0x1e408380171142 0x21ec44b842b08c2) (w 0x1400180090022 0xc62004c37f0007 0xc3400c8b9b06d2 0x107c0d484051866))) (q (q (w 0x3e4008c0051912 0x2400188a90fd2 0x24e2004c0051116 0x138c480827500be) (w 0x245c3b9865b0006 0x18c431983dd0ed2 0x5e303876711da 0x1f2c00183c706f1)) (q (w 0x132c5314019800a 0x57c3f4401b8706 0x24001802310fa 0x7a43e54025800a) (w 0xae00280030c6e 0x17642ee80130fd1 0xc31b84e301da 0x4b40714013800a)))))) (q (q (q (q (q (w 0x4c43e842b06c2 0x228c45288610006 0x94455802b001e 0x2600288a90012) (w 0xf1c1bf83790f8d 0x12417040138006 0xf742ab81ef048e 0x1dcc32d8a6317fe)) (q (w 0x18143b488d10f86 0xae401040258012 0x85c17081cb00b6 0x2a4190830f03ce) (w 0x1f0c012823d0186 0x196c35188d111da 0x1da43b385570da6 0x4c3028bff0ee6))) (q (q (w 0x262009c0090616 0x6cc0a88c7b03b2 0x298c25e82d901d6 0xb640a140258006) (w 0x10415a4025804a 0x86c10b82e1003e 0x10c147802b83ce 0x196c18580e90152)) (q (w 0x23b457187730d46 0x9400486050ece 0x10c190802a8077 0x3fc04280a9047a) (w 0x1a8c32d86d30616 0x1da446887c30ee6 0x18143b388ed15c6 0xec43c8009004a)))) (q (q (q (w 0x443db40258026 0x1f1c0018633097a 0x18143b388ed0fa6 0xa009c013004a) (w 0x32012c1ed0052 0x22cc0e682231256 0x18c3da829f0d36 0xc6c202813d00e2)) (q (w 0x6b426a816101d6 0x1fcc400835f022a 0x94004800302c2 0xbb40d9818a801b) (w 0x36001800d117a 0x1f52012c0eb17e1 0xd9c00687d30a82 0xa62006c0030026))) (q (q (w 0x142c06b826901c2 0x2a464d842d00b2 0x138c00b8abd0062 0x1a0453183dd0006) (w 0x1d9c476897d122e 0x32541858bff0aae 0x2adc3b488d10da6 0x2430287730cb6)) (q (w 0xdfc03f4013801a 0x3600680030026 0x4c43c815f0fc9 0x42006c00d0006) (w 0xc1bf87f309aa 0x1a04468812e8023 0x1e4c3c586d30cb6 0x150400680108027))))) (q (q (q (q (w 0x15bc45340118006 0xa600887e4802f 0xa431b841f0015 0xc008800d112a) (w 0x22f2008c7f10017 0x2c449800d018e 0x5ac19e8b8e8053 0x10ec0d484d50096)) (q (w 0x22c428580330006 0x13542fe8009001e 0xc00688bd0022 0x2e014800b1126) (w 0xc011815f0f89 0x461e38344801b 0x1eda014c1750005 0x360058029001a))) (q (q (w 0x34015c0290fa9 0x10c29a824c801b 0x243038101023e 0xa018c00b020e) (w 0xc4006403382be 0xb9c37e86308077 0xf646688ed03f2 0xec01fc0330fe5)) (q (w 0x1ad417a82a48083 0x1cf469286c50646 0x1de437b872b0f86 0x142c12380150d96) (w 0x132c21581070012 0x11e00585450992 0x12656f89bb15e9 0x29456c84af05ed)))) (q (q (q (w 0x1ed415981a9083e 0x349402483290336 0x15143f98003061e 0xf43bc80170d96) (w 0x22e443a80471166 0xec0208887020e 0x13e004800b001a 0xc8c17a80490549)) (q (w 0x13c35a800b020e 0x1de400b87c30d8a 0x11c459803d0d96 0x41c2a284cb0992) (w 0x221c43a88b90012 0x34005803b0082 0x6e00d800a801b 0x1eda01dc23101e6))) (q (q (w 0xec00640338066 0xc00887b68077 0x4406880328023 0x1832008c0030076) (w 0x3f40f389611252 0x2a4265831105aa 0x18cc04286310086 0x1dcc3698023185e)) (q (w 0x23443e1876711da 0x2400586050ed2 0x1f1444087e3035a 0xc011830b0022) (w 0x46018800b001a 0x46c010826503c5 0x1402d83c702f6 0xce008803e8043)))))))) (q (q (q (q (q (w 0x250414f867105ed 0x2a64637813d04e2 0x6b45dc8667044e 0x291a01dc41f01d6) (w 0x5e00b87c31602 0x1de404a84650029 0x88c05d88b3002e 0x12f42648bb90936)) (q (w 0x21d400486330c62 0x3401988870faa 0xc008841f0016 0xd0c62680b8802b) (w 0xec24d84470892 0x196c48b88d1192a 0x543c9878b0da6 0x21d445c84610006))) (q (q (w 0x221c21587d50012 0x3400880330fe6 0x443f940098016 0x78c25f8c22802b) (w 0xbdc0a68317128a 0x6a440a8ad900aa 0x25a00bc0050446 0x53c01a817702aa)) (q (w 0xaac19d82b102a6 0x15fc6418223002e 0xd7c31887b5097a 0x107c009852f0a8a) (w 0x6a40af8887031a 0x340018231002a 0x4408381211172 0x82004c00b0012)))) (q (q (q (w 0xe4c486400d8bd6 0x4600180090c6e 0xf144c4886517e5 0x107c11f839906ee) (w 0x18dc007800b08c2 0x1400880030012 0xf1c00d83788013 0x22f4011888501e6)) (q (w 0x46004800b0006 0x22f400880310fa5 0x57c3f840118012 0x1f4a009c0090006) (w 0x2400880030232 0x320c0308cfa802b 0x1ecc25e87f10afe 0x14bc2a2829106be))) (q (q (w 0x540238107050a 0x22c445a88710006 0x4c4428011001e 0x153c004c00b0012) (w 0x12c24084cc8017 0xa8419481990a0a 0x27a417f871702ea 0x12f436988d111da)) (q (w 0x161c3b987690ece 0x181453185570b12 0xc00484e317fe 0x440d985088023) (w 0x242cf86390006 0x298c24d876c8023 0x222c1b3856516b6 0x242cf86390022))))) (q (q (q (w 0x172008c0050006 0x32f42c483110626 0x18145ff89050ed2 0x1f541bf85650f8a) (w 0x443e387cb0f9e 0x1418580090006 0x1400588a28023 0x18040f683668027)) (q (w 0xbc05940158022 0x17f40078009002a 0x46008860106ce 0x27b402b80370fd1) (w 0x32544f483110d26 0x161c36988d111da 0x1da43b385570b12 0x1fc3038bff0ee6))) (q (q (w 0xc2c2cf800306fe 0x440028009191a 0xc0da8508802b 0x1ed4004859f0c72) (w 0x9b200bc0090e12 0x18c44f389ed116e 0x1b2c36688ed11a2 0x5c00dc0090aca)) (w 0x22ac45c837f110e 0x44001830b002a 0x15800a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,224),(2,229),(3,279806489213127851238387531793),(4,112),(5,843817),(6,8117526775163927134249),(7,2040039),(8,704536),(9,15435857961),(10,16644759638),(12,117104699572248),(13,1445713761280892994),(14,508963389520404559),(17,8120885333),(18,123707407409302),(20,1253416),(21,136347495235608),(22,59485244996039046928677399369762684972),(28,27716886575),(30,227064653996054),(31,16644743288),(34,117655798071382),(38,8412728729584176078948),(40,983018086854619077424783237124),(45,1745045),(46,69288301455047769355612546311119028268),(65,84121834528808),(72,279806488733480985624857493553),(99,16711868456),(106,8053940326),(114,62129655570512),(117,1253525),(156,25501999173),(168,123707407409288),(175,15101239455),(220,62129320009769),(228,508962288934993997),(232,1315075283132653572),(259,24093007975),(265,10920927381589449711621),(278,127001713893401),(293,6287809451250094779732793865076742),(312,1117010369560313872),(352,136904298897592),(363,1098981675520901268),(364,12416393256),(367,1657386792527724585),(372,16711622696),(377,226514227306597),(385,62129320009788),(388,940911809411379044005127528481),(389,67),(421,508962287257010198),(447,15101255893),(452,7464206535796475983652724345782313),(456,15101239506),(464,55531914534989),(467,116556286443604),(483,2007253),(497,1603343596663906372),(555,120960574849172),(609,116010826104980),(630,207265525784624),(674,6308945945),(691,62129320009798),(775,62129185456176),(801,1769950938648330244),(804,1751958533056086060),(813,3547447),(836,8412404431376664789092),(873,3547457),(900,175929443950609),(920,196270409687100),(940,3481969),(1028,1603343596529418276),(1122,3416421),(1128,3416445),(1154,8121057340),(1194,262470492037476332793191841836),(1218,62129789771824),(1241,7248240688),(1270,208914793406556),(1284,1783483730447679532),(1329,991326),(1331,1080990368634101844),(1332,1035945576267300947),(1340,208913987936333),(1370,20804460563),(1419,544953148775759880),(1423,1603336998922854436),(1453,8121057372),(1517,828750302635262087),(1535,991342),(1586,262472305979671137240172052546),(1606,8121098343),(1620,262472003526792244406432153644),(1636,175929444237353),(1647,62129320009776),(1651,21475762221),(1658,9445746397716004733073),(1665,1315075283132653589),(1682,32040039493016631397294126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2692197 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x5200bc00b074d 0x84c0284021818e 0x282402e86bb0d3a 0xdfc2c4858714ce) (w 0x183c4c280d50626 0x26cc2cf80030016 0x4c00482a10aca 0x1804007830b0042)) (q (w 0x2c5a005c011002a 0x74400f8d030642 0x29e458f868d0b5a 0x231446887590c92) (w 0x1dbc188831312aa 0x120c2c485870ed2 0x2ffc5ad8605120a 0x2164008889514c6))) (q (q (w 0x222c0048565111e 0xb2008c0050016 0x39414e831107a6 0x159c1038cdf0606) (w 0x3c44685810a16 0x222c00485650022 0x46002800b111e 0xb7c241805d18c9)) (q (w 0x13b467389ed0622 0x1d64664856514c6 0x1dbc36988d10072 0x18143b987690ece) (w 0x4415081b9008a 0x2164004800309c6 0x14005888f1116 0x192434681d08017)))) (q (q (q (w 0x8c00c887c8023 0x92a00ac0050016 0x146c00885c90002 0x23144688139163e) (w 0x155c2c48ca90cb6 0xc4418987730ed2 0x24143028bff14c6 0x3234005856516b6)) (q (w 0x8b400a40018012 0x323400580011146 0xe22000c0050012 0x332419483110612) (w 0x132436988d10eb2 0x1dbc2768589097a 0x2ffc53187730ed2 0xc00086090542))) (q (q (w 0x242cf86390016 0x4a000c30b0c02 0x1400088ab001e 0x4417482c08023) (w 0x1400080031156 0xba416c87d48027 0x1bcc0138642802b 0x100c55a83e30a3a)) (q (w 0xa8c1d0865b118a 0x337c07287930f16 0x159400184e30c62 0xd8c2858581003a) (w 0x6600580090ace 0xfa00ec15f0fe5 0x202200fc2e90002 0xb5c0e5830f0e62))))) (q (q (q (q (w 0x115c2f584c3067e 0x2425a805b0722 0x4c00f8003078e 0xc3c0d4800c803f) (w 0x183c3f584b50722 0x3c00482a10372 0x7400f80130006 0xaa006c0010006)) (q (w 0x20c34440138002 0x6cc0a8802517b6 0x5400187cb01d6 0x1f3200ac0050002) (w 0x3c00a80290032 0x33d2009c0130616 0x12f4138803d05e6 0x1fcc2a287090352))) (q (q (w 0x41c00c801b1166 0x22e44558639110e 0x2c230859f0006 0x34004830b0002) (w 0x13200ac0050026 0x15143f487ab097a 0x229443e88a3000e 0x41c00780090006)) (q (w 0x2612001c0050016 0xc4469280910b12 0x400c80d50012 0x2c2a284c90996) (w 0xd2c15d8090800b 0x132c26480050c1e 0x21fc53485450392 0x41c001801901aa)))) (q (q (w 0x24000800b08c2 0x54009830b001e 0x7246544003801a 0x161c02e878b0c66) (w 0x261406a83130b12 0x15944d981b90c1e 0xa8400880170856 0x2c004800d0006)) (w 0x30b0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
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
  intro h14 h15 h26 h27 h28 h32 h44 h52 h58 h59 h62 h63 h64 h78 h91 h100 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3991,(R u1 Z3 1),(R u1 Z3 1)⟩,Z981,Z2031,Z3052⟩,⟨⟨(R u100 Z180 100),Z4118,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1167 85),Z2276,Z3439⟩,⟨Z516,(R u85 Z1481 85),(R Z2484 u108 108),Z3715⟩,⟨Z756,(R u100 Z1848 100),(R u63 Z2811 63),Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1017,(R u100 Z2055 100),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z331,Z4138,Z331,Z331⟩,(R u32 Z1200 32),(R u62 Z2335 62),Z3512⟩,⟨Z565,(R u32 Z1620 32),(R (R Z2567 u52 52) u58 58),Z3762⟩,⟨(R u32 Z797 32),(R u101 Z1895 101),Z2862,Z3904⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4037 u26 26),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1061 85),Z2117,Z3318⟩,⟨(R u1 Z408 1),(R u121 Z1271 121),(R u63 Z2385 63),Z3578⟩,⟨(R Z615 u108 108),Z1729,Z2636,Z3792⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1935 101),Z2909,Z3926⟩⟩,⟨⟨⟨Z139,Z4087,Z139,Z139⟩,(R u85 Z1106 85),Z2170,Z3351⟩,⟨Z489,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R Z2434 u127 127),Z3645⟩,⟨(R u78 Z704 78),Z1782,(R u101 (R u85 Z2746 85) 101),Z3833⟩,⟨Z930,(R u37 Z1974 37),(R u121 Z2939 121),(R Z3968 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3997,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z988 u91 91),(R u100 Z2043 100),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z184,Z4124,Z184,Z184⟩,(R u85 Z1171 85),(R Z2299 u61 61),Z3470⟩,⟨(R u27 Z528 27),(R u85 Z1488 85),Z2488,Z3721⟩,⟨Z768,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u63 Z2815 63),Z3881⟩⟩,⟨⟨⟨Z61,Z4020,Z61,Z61⟩,Z1027,Z2064,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z346,Z4144,Z346,Z346⟩,Z1215,(R u62 Z2346 62),Z3521⟩,⟨Z576,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R Z2590 u116 116),Z3773⟩,⟨(R u78 Z807 78),(R u101 (R Z1904 u69 69) 101),(R (R Z2881 u52 52) u64 64),Z3909⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4042 u26 26),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1066 85),(R (R Z2140 u44 44) u58 58),Z3323⟩,⟨(R u65 Z437 65),Z1322,(R u63 Z2394 63),Z3613⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1749 100),(R Z2642 u116 116),Z3820⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),(R u57 Z2927 57),Z3931⟩⟩,⟨⟨⟨Z152,Z4091,Z152,Z152⟩,(R u85 Z1110 85),(R (R Z2193 u44 44) u59 59),Z3415⟩,⟨(R u78 Z496 78),Z1434,(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨(R u78 Z714 78),(R u100 Z1796 100),Z2766,Z3859⟩,⟨Z942,(R u101 Z1987 101),(R u121 Z2943 121),(R Z3973 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,Z995,Z2047,Z3091⟩,⟨⟨Z188,Z4128,Z188,Z188⟩,Z1189,(R u101 Z2311 101),Z3495⟩,⟨Z542,(R u62 (R u32 Z1504 32) 62),Z2537,Z3742⟩,⟨Z773,(R u37 Z1875 37),Z2838,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4025,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1038 u116 116),(R u57 Z2076 57),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z392,Z4150,Z392,Z392⟩,Z1224,(R u78 Z2362 78),Z3545⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),Z2594,Z3780⟩,⟨(R u78 Z814 78),(R u37 Z1908 37),Z2894,Z3913⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4046 u26 26),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),Z2148,Z3328⟩,⟨Z455,Z1334,Z2412,Z3618⟩,⟨(R u78 Z648 78),(R u100 Z1753 100),Z2646,Z3825⟩,⟨(R Z904 u26 26),Z1958,(R u121 Z2931 121),Z3935⟩⟩,⟨⟨⟨Z172,Z4095,Z172,Z172⟩,(R u21 Z1130 21),Z2207,Z3424⟩,⟨Z500,(R (R Z1441 u91 91) u96 96),(R (R Z2461 u44 44) u64 64),Z3689⟩,⟨(R u78 Z718 78),(R u100 Z1800 100),(R u62 Z2771 62),Z3863⟩,⟨Z946,(R u101 Z1998 101),(R u121 Z2975 121),(R Z3977 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1013 u28 28) u52 52),Z2051,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u78 Z290 78),Z4134,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1195,Z2325,Z3506⟩,⟨Z551,(R (R Z1548 u96 96) u126 126),Z2560,Z3758⟩,⟨Z777,(R u101 Z1889 101),(R Z2853 u127 127),Z3898⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4029,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1050 21),(R u121 Z2100 121),(R (R (R Z3312 u96 96) u126 126) u127 127)⟩,⟨⟨Z401,Z4156,Z401,Z401⟩,Z1235,(R u78 Z2373 78),Z3572⟩,⟨Z599,(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u52 52) u59 59),Z3786⟩,⟨Z830,(R u37 Z1913 37),Z2905,Z3920⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R Z2166 u108 108),Z3337⟩,⟨(R (R Z480 u14 14) u26 26),Z1338,Z2421,Z3635⟩,⟨Z657,Z1757,(R u37 (R u21 Z2719 21) 37),Z3829⟩,⟨Z924,(R u37 Z1969 37),(R u121 Z2935 121),(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4114,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1157 85),(R Z2219 u108 108),Z3433⟩,⟨(R u78 Z504 78),(R u21 Z1452 21),Z2475,Z3708⟩,⟨(R u78 Z722 78),Z1810,Z2798,Z3873⟩,⟨Z959,Z2019,(R u121 Z2982 121),(R Z3983 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3992,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z983 u91 91),(R Z2033 u36 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z181,Z4119,Z181,Z181⟩,(R u85 Z1168 85),(R u37 Z2278 37),Z3443⟩,⟨(R u27 Z520 27),(R u85 Z1482 85),Z2485,Z3716⟩,⟨Z762,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2812,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4011,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1020,(R u100 Z2056 100),(R u62 Z3178 62)⟩,⟨⟨Z334,Z4141,Z334,Z334⟩,(R u32 Z1202 32),Z2340,Z3515⟩,⟨Z566,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2584,Z3763⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1896 101),Z2863,Z3905⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4039 u26 26),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),Z2126,Z3319⟩,⟨(R u1 Z414 1),(R u121 Z1280 121),Z2387,Z3579⟩,⟨(R Z616 u108 108),Z1732,Z2639,Z3810⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),(R Z2910 u116 116),Z3927⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u85 Z1107 85),Z2181,Z3353⟩,⟨(R u78 Z491 78),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2435,Z3651⟩,⟨(R u78 Z705 78),Z1785,Z2753,Z3835⟩,⟨Z932,Z1983,(R u121 Z2940 121),(R Z3970 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,(R u100 Z2044 100),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u100 Z185 100),Z4125,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1180,(R u101 Z2304 101),Z3475⟩,⟨(R u27 Z532 27),(R u85 Z1490 85),(R u57 Z2490 57),Z3722⟩,⟨Z769,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u63 Z2823 63),Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4021,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1032,(R u57 Z2067 57),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R Z349 u69 69),Z4145,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1218,(R Z2351 u14 14),Z3522⟩,⟨(R Z586 u28 28),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2591 u116 116),Z3775⟩,⟨Z808,Z1905,(R (R Z2884 u52 52) u64 64),Z3910⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4043 u26 26),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1068 85),(R (R Z2141 u44 44) u58 58),Z3325⟩,⟨(R u65 Z443 65),Z1325,(R u63 Z2399 63),Z3614⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1750 100),(R Z2643 u116 116),Z3821⟩,⟨Z883,(R u101 Z1940 101),(R u57 Z2928 57),Z3932⟩⟩,⟨⟨⟨Z155,Z4092,Z155,Z155⟩,(R u85 Z1111 85),(R (R Z2194 u44 44) u59 59),Z3417⟩,⟨(R u78 Z497 78),Z1435,(R (R Z2458 u44 44) u64 64),Z3668⟩,⟨(R u78 Z715 78),(R u100 Z1797 100),(R u62 Z2767 62),Z3860⟩,⟨Z943,(R u101 Z1995 101),(R u121 Z2944 121),(R Z3974 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,(R u100 Z2048 100),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u78 Z284 78),Z4129,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u32 Z1190 32),(R u101 Z2313 101),Z3496⟩,⟨Z543,(R u62 (R u32 Z1515 32) 62),Z2541,Z3752⟩,⟨Z774,(R u37 Z1878 37),Z2839,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1039 u116 116),(R u57 Z2080 57),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z396,Z4151,Z396,Z396⟩,Z1227,Z2366,Z3546⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z2606,Z3782⟩,⟨(R u78 Z816 78),(R u37 Z1909 37),Z2895,Z3914⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4047 u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),Z2161,Z3331⟩,⟨Z459,Z1335,Z2413,Z3619⟩,⟨(R u78 Z651 78),(R u100 Z1754 100),Z2700,Z3826⟩,⟨(R Z908 u26 26),(R u37 Z1959 37),(R u121 Z2932 121),Z3936⟩⟩,⟨⟨⟨Z173,Z4096,Z173,Z173⟩,(R u21 Z1133 21),Z2214,Z3425⟩,⟨Z501,(R (R Z1442 u91 91) u96 96),Z2464,Z3690⟩,⟨(R u78 Z719 78),(R u100 Z1801 100),Z2776,Z3864⟩,⟨(R u27 Z953 27),(R u101 Z1999 101),(R u121 Z2976 121),(R Z3978 u15 15)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R (R Z1014 u28 28) u52 52),Z2052,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u78 Z291 78),Z4135,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u32 Z1196 32),Z2329,Z3508⟩,⟨Z556,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z2562 u52 52) u58 58),Z3759⟩,⟨(R u32 Z794 32),(R u101 Z1890 101),(R Z2856 u127 127),Z3899⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1052 21),(R u121 Z2102 121),(R (R (R Z3313 u96 96) u126 126) u127 127)⟩,⟨⟨Z403,Z4157,Z403,Z403⟩,(R u57 (R u27 Z1248 27) 57),(R Z2376 u126 126),Z3574⟩,⟨Z612,(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u52 52) u59 59),Z3787⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R Z2906 u116 116),Z3921⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R Z2167 u108 108),Z3339⟩,⟨(R (R Z484 u14 14) u26 26),Z1339,Z2426,Z3639⟩,⟨(R Z670 u69 69),Z1758,(R u101 (R u85 Z2736 85) 101),Z3830⟩,⟨Z925,(R u37 Z1970 37),(R u121 Z2936 121),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4115,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1158 85),(R Z2220 u108 108),Z3434⟩,⟨Z505,(R (R Z1470 u31 31) u61 61),Z2477,Z3710⟩,⟨(R u78 Z723 78),Z1811,(R Z2803 u126 126),Z3874⟩,⟨Z968,Z2020,(R u121 Z3027 121),(R Z3984 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3995,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z984 u91 91),(R Z2034 u36 36),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u100 Z182 100),Z4120,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1169 85),(R u37 Z2281 37),Z3447⟩,⟨Z521,(R u85 Z1484 85),(R Z2486 u108 108),Z3718⟩,⟨Z764,(R (R u100 Z1866 100) u108 108),Z2813,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1021,Z2057,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z335,Z4142,Z335,Z335⟩,Z1205,(R u62 Z2341 62),Z3517⟩,⟨Z567,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R Z2588 u116 116),Z3764⟩,⟨(R u78 Z804 78),(R u101 Z1898 101),Z2869,Z3907⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4040 u26 26),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1064 85),Z2135,Z3321⟩,⟨(R u1 Z417 1),(R Z1282 u91 91),(R u63 Z2388 63),Z3589⟩,⟨(R Z617 u108 108),(R Z1734 u36 36),Z2640,Z3816⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R Z2911 u116 116),Z3929⟩⟩,⟨⟨⟨Z146,Z4089,Z146,Z146⟩,(R u85 Z1108 85),Z2188,Z3359⟩,⟨(R u78 Z492 78),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2437,Z3661⟩,⟨(R u78 Z706 78),(R Z1787 u36 36),(R u62 Z2764 62),Z3854⟩,⟨Z936,(R u101 Z1985 101),(R u121 Z2941 121),(R Z3971 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3999,(R u65 Z23 65),(R u65 Z23 65)⟩,Z990,Z2045,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u100 Z186 100),Z4126,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1182,(R u101 Z2307 101),Z3488⟩,⟨(R Z534 u15 15),Z1496,Z2511,Z3724⟩,⟨Z771,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u63 Z2824 63),Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4023,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,(R u57 Z2070 57),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,Z1220,Z2356,Z3524⟩,⟨(R (R Z588 u28 28) u44 44),Z1659,Z2592,Z3776⟩,⟨Z810,(R u37 Z1906 37),(R (R Z2885 u52 52) u64 64),Z3911⟩⟩,⟨⟨⟨Z113,(R Z4044 u26 26),Z113,Z113⟩,(R u85 Z1073 85),(R Z2142 u58 58),Z3326⟩,⟨(R u65 Z446 65),Z1328,(R Z2404 u15 15),Z3615⟩,⟨(R u78 Z645 78),(R u100 Z1751 100),(R Z2644 u116 116),Z3823⟩,⟨Z896,(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3933⟩⟩,⟨⟨⟨Z158,Z4093,Z158,Z158⟩,(R u85 Z1112 85),(R (R Z2195 u44 44) u59 59),Z3418⟩,⟨(R u78 Z498 78),Z1436,(R Z2459 u64 64),Z3670⟩,⟨(R u78 Z716 78),(R u100 Z1798 100),(R u62 Z2768 62),Z3861⟩,⟨(R u27 Z944 27),(R u101 Z1996 101),(R u121 Z2945 121),(R Z3975 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1010 u28 28),(R u100 Z2049 100),(R Z3100 u116 116)⟩,⟨⟨(R u78 Z287 78),Z4130,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u32 Z1191 32),(R u101 Z2316 101),Z3500⟩,⟨Z545,(R u78 Z1532 78),Z2547,Z3756⟩,⟨Z775,(R u37 Z1882 37),Z2842,Z3895⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4027,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1040 u116 116),(R u121 Z2093 121),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z399,Z4154,Z399,Z399⟩,(R Z1229 u96 96),(R u78 Z2368 78),Z3550⟩,⟨Z594,(R u37 (R u1 Z1678 1) 37),Z2613,Z3783⟩,⟨(R u78 Z818 78),(R u37 Z1910 37),Z2899,Z3915⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R Z2164 u108 108),Z3333⟩,⟨Z463,Z1336,Z2415,Z3620⟩,⟨(R u78 Z654 78),Z1755,(R u37 (R u21 Z2710 21) 37),Z3827⟩,⟨Z920,(R u37 Z1960 37),(R u121 Z2933 121),Z3937⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4097,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1142 21),(R Z2217 u108 108),Z3430⟩,⟨(R u78 Z502 78),(R (R Z1445 u91 91) u96 96),Z2469,Z3694⟩,⟨(R u78 Z720 78),Z1808,Z2791,Z3866⟩,⟨(R u27 Z954 27),Z2009,(R u121 Z2980 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1015 u28 28) u52 52),Z2053,(R (R Z3104 u108 108) u116 116)⟩,⟨⟨(R u78 Z293 78),Z4136,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u32 Z1197 32),Z2330,Z3509⟩,⟨(R Z559 u91 91),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z2563 u52 52) u58 58),Z3760⟩,⟨Z795,(R u101 Z1891 101),(R Z2858 u127 127),Z3900⟩⟩,⟨⟨⟨Z87,Z4031,Z87,Z87⟩,(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R (R (R Z3314 u96 96) u126 126) u127 127)⟩,⟨⟨Z404,Z4162,Z404,Z404⟩,(R u57 (R u27 Z1251 27) 57),Z2382,Z3575⟩,⟨(R Z613 u108 108),(R u101 (R u65 Z1704 65) 101),(R (R Z2619 u52 52) u59 59),Z3789⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),(R Z2907 u116 116),Z3922⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),Z2168,Z3340⟩,⟨(R u78 Z486 78),Z1340,(R Z2429 u127 127),Z3642⟩,⟨(R u78 Z701 78),Z1763,(R u101 (R u85 Z2742 85) 101),Z3831⟩,⟨Z927,(R u37 Z1972 37),(R u121 Z2937 121),(R (R Z3964 u15 15) u26 26)⟩⟩,⟨⟨⟨Z178,Z4116,Z178,Z178⟩,(R u85 Z1159 85),(R Z2221 u108 108),Z3436⟩,⟨Z512,(R u85 Z1475 85),(R Z2482 u108 108),Z3712⟩,⟨Z752,Z1817,(R Z2804 u126 126),Z3875⟩,⟨Z969,Z2025,(R u121 Z3028 121),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3996,(R u65 Z19 65),(R u65 Z19 65)⟩,Z985,(R u100 Z2042 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u100 Z183 100),Z4121,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1170 85),(R u37 Z2287 37),Z3449⟩,⟨(R u27 Z522 27),(R u85 Z1487 85),(R Z2487 u108 108),Z3719⟩,⟨Z767,(R (R u100 Z1867 100) u116 116),(R u63 Z2814 63),Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4017 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,Z2061,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z344,Z4143,Z344,Z344⟩,Z1214,(R u62 Z2343 62),Z3519⟩,⟨Z570,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2589 u116 116),Z3769⟩,⟨(R u78 Z805 78),(R u101 Z1901 101),(R (R Z2880 u52 52) u64 64),Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4041 u26 26),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1065 85),(R (R Z2138 u44 44) u58 58),Z3322⟩,⟨(R u65 Z434 65),Z1316,(R u63 Z2390 63),Z3591⟩,⟨Z618,(R Z1735 u36 36),(R Z2641 u116 116),Z3817⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1938 101),(R u57 Z2926 57),Z3930⟩⟩,⟨⟨⟨Z149,Z4090,Z149,Z149⟩,(R u85 Z1109 85),(R (R Z2191 u44 44) u59 59),Z3412⟩,⟨Z495,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2439,Z3663⟩,⟨(R u78 Z713 78),(R Z1788 u36 36),Z2765,Z3858⟩,⟨(R u27 Z941 27),(R u101 Z1986 101),(R u121 Z2942 121),(R Z3972 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,Z2046,Z3085⟩,⟨⟨(R u100 Z187 100),Z4127,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u32 Z1187 32),(R u101 Z2310 101),Z3491⟩,⟨Z539,Z1500,(R u121 Z2516 121),Z3735⟩,⟨Z772,(R u37 Z1873 37),Z2829,Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1037 u116 116),(R u57 Z2074 57),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z372,Z4149,Z372,Z372⟩,Z1221,(R u78 Z2359 78),Z3525⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R Z2593 u116 116),Z3778⟩,⟨Z812,(R u37 Z1907 37),Z2893,Z3912⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4045 u26 26),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2143 u44 44) u58 58),Z3327⟩,⟨(R u65 Z449 65),Z1332,Z2409,Z3616⟩,⟨(R u78 Z647 78),(R u100 Z1752 100),(R Z2645 u116 116),Z3824⟩,⟨Z899,Z1957,(R u121 Z2930 121),Z3934⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4094,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1129,(R Z2196 u59 59),Z3420⟩,⟨Z499,Z1440,(R (R Z2460 u44 44) u64 64),Z3680⟩,⟨(R u78 Z717 78),(R u100 Z1799 100),(R u62 Z2770 62),Z3862⟩,⟨(R u27 Z945 27),(R u101 Z1997 101),(R u121 Z2974 121),(R Z3976 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1011 u28 28) u52 52),(R u100 Z2050 100),(R Z3101 u108 108)⟩,⟨⟨(R u78 Z288 78),Z4133,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u32 Z1193 32),(R u101 Z2317 101),Z3501⟩,⟨Z547,(R u78 Z1543 78),Z2548,Z3757⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),Z2851,(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1041 u116 116),(R u121 Z2096 121),Z3307⟩,⟨⟨Z400,Z4155,Z400,Z400⟩,(R Z1230 u96 96),(R u78 Z2370 78),Z3551⟩,⟨Z597,(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u52 52) u59 59),Z3784⟩,⟨Z821,(R u37 Z1911 37),Z2900,(R Z3919 u15 15)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),(R Z2165 u108 108),Z3334⟩,⟨Z474,Z1337,Z2417,Z3632⟩,⟨Z656,Z1756,(R u37 (R u21 Z2716 21) 37),Z3828⟩,⟨Z923,(R u37 Z1961 37),(R u121 Z2934 121),(R Z3961 u15 15)⟩⟩,⟨⟨⟨Z175,Z4098,Z175,Z175⟩,(R u85 Z1156 85),(R Z2218 u108 108),Z3432⟩,⟨(R u78 Z503 78),Z1447,Z2471,Z3707⟩,⟨(R u78 Z721 78),Z1809,Z2792,Z3868⟩,⟨(R u27 Z956 27),Z2011,(R u121 Z2981 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4009,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1016,(R u100 Z2054 100),(R u121 Z3150 121)⟩,⟨⟨(R Z296 u69 69),Z4137,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1199 32),(R u62 Z2332 62),Z3510⟩,⟨(R Z562 u91 91),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z2565 u52 52) u58 58),Z3761⟩,⟨(R u32 Z796 32),(R u101 Z1894 101),Z2859,(R Z3901 u26 26)⟩⟩,⟨⟨⟨Z88,(R Z4036 u26 26),Z88,Z88⟩,(R u85 Z1060 85),(R u121 Z2109 121),Z3317⟩,⟨Z405,(R u121 Z1268 121),Z2383,Z3577⟩,⟨(R Z614 u108 108),Z1712,(R Z2620 u59 59),Z3791⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),(R Z2908 u116 116),(R Z3923 u26 26)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R Z2169 u108 108),Z3341⟩,⟨Z488,(R u27 Z1355 27),(R Z2432 u127 127),Z3644⟩,⟨(R u78 Z703 78),Z1765,(R u101 (R u85 Z2745 85) 101),Z3832⟩,⟨Z929,(R u37 Z1973 37),(R u121 Z2938 121),(R Z3967 u15 15)⟩⟩,⟨⟨⟨Z179,Z4117,Z179,Z179⟩,(R u85 Z1166 85),Z2222,Z3437⟩,⟨(R u27 Z515 27),(R u85 Z1478 85),(R Z2483 u108 108),Z3713⟩,⟨Z754,(R u100 Z1845 100),Z2806,Z3876⟩,⟨Z972,Z2026,(R u121 Z3039 121),Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
