import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2678450 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 1966187) (lf 548871) (lf 548871)) (lf 483379) (lf 6376104027) (lf 3490079)) (node (lf 14161240211) (lf 8389107757) (lf 193520556818512) (lf 3424599)) (node (lf 1368227) (lf 5839118407) (lf 1007723) (lf 117657408552976)) (node (lf 1532067) (lf 6510223437) (lf 16510681304) (lf 125356405981236))) (node (node (lf 10000343173) (lf 103916265447589) (lf 68725987057749) (lf 3309867)) (node (lf 116560313360530) (lf 4362592303) (lf 15504023779) (lf 3375461)) (node (lf 125906229469349) (lf 180325276237892) (lf 132507057627309) (lf 126454441230366)) (node (lf 15906218149) (lf 5704933395) (lf 68726792364093) (lf 138551351017536))) (node (node (lf 13355786375) (lf 12416622761) (lf 1008927827197329612) (lf 3391803)) (node (lf 102265185853586) (lf 106115557171361) (lf 1062975421309026468) (lf 3244399)) (node (lf 96218610196615) (lf 1053962173398220994) (lf 1076488969238724782) (lf 14362632278)) (node (lf 16040583343) (lf 117112149942421) (lf 7449862207) (lf 16912449603))) (node (node (lf 335881) (lf 1548349) (lf 6375989279) (lf 3490121)) (node (lf 7010483411371519295630) (lf 5704884293) (lf 9076870068535266164902) (lf 3506557)) (node (lf 101716705222823) (lf 5436465223) (lf 2056439) (lf 13087604776)) (node (lf 106114751766697) (lf 119311441748167) (lf 3514795) (lf 138552827412566)))) (node (node (node (node (lf 1335429) (lf 16913399932) (lf 1335429) (lf 1335429)) (lf 12148170899) (lf 14967070875) (lf 3211559)) (node (lf 3556941843) (lf 106115557138605) (lf 123710025113761) (lf 3211615)) (node (lf 29140078370853) (lf 6912794631) (lf 2056427) (lf 9664552976)) (node (lf 3288703013) (lf 132506252353743) (lf 15571026104) (lf 16107601972))) (node (node (lf 13221601413) (lf 846777897163571348) (lf 8389402717) (lf 3375413)) (node (lf 117657878806662) (lf 516127) (lf 59930162274341) (lf 3506533)) (node (lf 8412526040113757855906) (lf 180325276221448) (lf 8855504637150434525356) (lf 11274616867)) (node (lf 4228259887) (lf 14698586323) (lf 14020088513050138345532) (lf 14362894422))) (node (node (lf 11208417415) (lf 4228358203) (lf 1826911) (lf 3440961)) (node (lf 6241345557) (lf 869299194036617376) (lf 1612349146651181126) (lf 3359091)) (node (lf 783718705347707014) (lf 7315529805) (lf 1085498367919587504) (lf 15302156388)) (node (lf 35737416622121) (lf 121510330671253) (lf 210014103650366) (lf 125358553464916))) (node (node (lf 9961593105863934074886) (lf 4094124085) (lf 123710025162959) (lf 3244363)) (node (lf 8191210140077751713934) (lf 6778560517) (lf 128108608659625) (lf 3408255)) (node (lf 8560118005452542083208) (lf 7449731143) (lf 2056419) (lf 125355600674856)) (node (lf 132503030833297) (lf 122609976533143) (lf 3375385) (lf 15772418144)))) (node (node (node (lf 1597575) (lf 29140480991253) (lf 1810525) (lf 3408169)) (node (lf 696341) (lf 864795044787683500) (lf 1013431976714764496) (lf 3440993)) (node (lf 55528088969221) (lf 127008023109831) (lf 68726792233005) (lf 92369580261406)) (node (lf 7315234853) (lf 132505178579089) (lf 1007707) (lf 116561118134336))) (node (node (lf 7231862348606289805445) (lf 4228276263) (lf 8389369933) (lf 3506485)) (node (lf 18790645768) (lf 35738356260913) (lf 13134568224772871192612) (lf 3424615)) (node (lf 3154452519) (lf 1679555) (lf 7449927759) (lf 12885426211)) (node (lf 7449600047) (lf 8043744303020015894674) (lf 139105067180221) (lf 15302418532))) (node (node (lf 1122313) (lf 94905178124558541550665754) (lf 6510338135) (lf 3547567)) (node (lf 1279072875734794252) (lf 581699) (lf 131407277777095) (lf 3252619)) (node (lf 26940786663461) (lf 7315628109) (lf 1085497268139327664) (lf 1925283)) (node (lf 11215841098488869093392) (lf 990909030104334484) (lf 3227907) (lf 16107864148))) (node (node (lf 7674566190327676371080) (lf 4362575925) (lf 122609976598687) (lf 3375445)) (node (lf 123708011454609) (lf 125908377247941) (lf 16175145189) (lf 3539327)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 1859763) (lf 16107503656)) (node (lf 132504104607889) (lf 9076770979996205891734) (lf 3490073) (lf 15301697636)))) (node (node (node (lf 1089541) (lf 1387141674136010772) (lf 68725718605909) (lf 3522857)) (node (lf 5704687637) (lf 4362592315) (lf 1013430876934635680) (lf 3539297)) (node (lf 88255274414894044026257412) (lf 1035941177349128326) (lf 132507057823949) (lf 116558836432926)) (node (lf 12685025453) (lf 1080978823360118928) (lf 16846119099) (lf 126456722931776))) (node (node (lf 2617368583) (lf 20804255782) (lf 123709890928845) (lf 3424567)) (node (lf 3959676955) (lf 175926223028272) (lf 130307766132901) (lf 3178861)) (node (lf 56627600613383) (lf 1794255) (lf 132507192058031) (lf 1597603)) (node (lf 12819226791) (lf 1531270608053633044) (lf 139104999932092) (lf 1925187))) (node (node (lf 73733) (lf 12819325107) (lf 6376087639) (lf 3375433)) (node (lf 88521357615255) (lf 1630403) (lf 9076870068535266394310) (lf 3375485)) (node (lf 1333088032240467976) (lf 14832738501) (lf 811091) (lf 16912769148)) (node (lf 132503030849705) (lf 188022797295698) (lf 3350935) (lf 126458199326806))) (node (node (lf 10134659219) (lf 8389140541) (lf 1585320401457348688) (lf 3490133)) (node (lf 319523) (lf 954875284410613892) (lf 1080992019110461608) (lf 105562780467216)) (node (lf 1925293) (lf 16040845519) (lf 2023639) (lf 13087703092)) (node (lf 1466419) (lf 14564384981) (lf 3440925) (lf 15435915366))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1966315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 417811) (lf 14967087323) (lf 3522847)) (node (lf 7748434236364146507923) (lf 106115557187765) (lf 193520556802128) (lf 3473751)) (node (lf 1466531) (lf 6912860231) (lf 1941739) (lf 123154966773776)) (node (lf 1925307) (lf 53331750395921) (lf 16510681272) (lf 126455917625396))) (node (node (lf 11074084997) (lf 103916265447573) (lf 6510321749) (lf 3326251)) (node (lf 118208171532435) (lf 4362592287) (lf 8634112179769926238370) (lf 3391845)) (node (lf 125906229502117) (lf 1477224662940811272) (lf 139104127590605) (lf 10604077086)) (node (lf 15906349229) (lf 6107619411) (lf 1711436586065690716) (lf 14227767363))) (node (node (lf 10134610055) (lf 12953526441) (lf 1135030266232520916) (lf 3350935)) (node (lf 119857371898002) (lf 869299194305118384) (lf 1062977070777794724) (lf 3309935)) (node (lf 127005338443943) (lf 1679437) (lf 132507057856721) (lf 15033172003)) (node (lf 16040452239) (lf 121510599237829) (lf 210014909087838) (lf 16913031292))) (node (node (lf 92918464454791) (lf 35738222026805) (lf 105784551419033653416149022) (lf 3539273)) (node (lf 8191210140627843104918) (lf 6778626117) (lf 9076870067985174806694) (lf 3539325)) (node (lf 101716168335497) (lf 7449747535) (lf 2023651) (lf 116559507521576)) (node (lf 132503030833321) (lf 122610110881991) (lf 3547567) (lf 125359358771296)))) (node (node (node (lf 1597573) (lf 12550824083) (lf 14698569883) (lf 3309863)) (node (lf 5704425491) (lf 139101174472885) (lf 123709890961617) (lf 3318163)) (node (lf 55528357437477) (lf 56630687948871) (lf 1941613) (lf 15771762704)) (node (lf 4094042157) (lf 123709085573265) (lf 2056315) (lf 138550545711156))) (node (node (lf 11074183301) (lf 828761849185206420) (lf 68725718556749) (lf 3391797)) (node (lf 18790645768) (lf 106115691405471) (lf 1603340847750594628) (lf 3539301)) (node (lf 8412490009117514285188) (lf 647245) (lf 9298240007368015970476) (lf 11275624488)) (node (lf 7449485359) (lf 14295916691) (lf 14020088513050138345532) (lf 15033172035))) (node (node (lf 13355901063) (lf 4094124083) (lf 53332690034775) (lf 3473729)) (node (lf 6241624085) (lf 869298094524989600) (lf 1612349146651181094) (lf 3391859)) (node (lf 1035920284480454790) (lf 5436448781) (lf 8892402629997261095088) (lf 15435874339)) (node (lf 35737416605737) (lf 990910679573217476) (lf 1720442135247568958) (lf 126458065109076))) (node (node (lf 96216999387271) (lf 68723570860085) (lf 123710025162911) (lf 3293515)) (node (lf 106113677910161) (lf 55531042086981) (lf 16175145191) (lf 3441023)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 2056403) (lf 126455112319016)) (node (lf 106114751733905) (lf 9076798002144061571270) (lf 3408153) (lf 16107962464)))) (node (node (node (lf 1335443) (lf 1387141674136125476) (lf 53332555817045) (lf 3424553)) (node (lf 3556941829) (lf 1135012671898730668) (lf 1013431976714764448) (lf 3473761)) (node (lf 55528894341157) (lf 127007486173319) (lf 13429720636300764741676) (lf 98966650126366)) (node (lf 7315365933) (lf 132506252353681) (lf 1007675) (lf 117660629778496))) (node (node (lf 1105927) (lf 170428463464486) (lf 123709890978005) (lf 3522869)) (node (lf 2293768) (lf 1441187619047702576) (lf 1603340847750348836) (lf 3457383)) (node (lf 56628003282983) (lf 1794253) (lf 7449927727) (lf 12886237248)) (node (lf 11879702695) (lf 1744981) (lf 139104127525053) (lf 15435874371))) (node (node (lf 2751537159) (lf 12685107379) (lf 53332690001951) (lf 3293509)) (node (lf 1302559) (lf 680003) (lf 128108608413863) (lf 3449251)) (node (lf 22542605918217) (lf 14027432133) (lf 1007715) (lf 1966115)) (node (lf 11215908654132681342992) (lf 990910679573102740) (lf 3252619) (lf 138552693194836))) (node (node (lf 7674638247921714299016) (lf 68723839311925) (lf 1008928926708908190) (lf 3391829)) (node (lf 105563922088080) (lf 117111747289221) (lf 132506789388457) (lf 10939924496)) (node (lf 1433773) (lf 14966972615) (lf 1728691) (lf 138549740404776)) (node (lf 7084346957107568115856) (lf 9076798002144061472918) (lf 3522841) (lf 15772450916)))) (node (node (node (lf 1409359877) (lf 103916265447603) (lf 6241869909) (lf 3162411)) (node (lf 117110136283283) (lf 4362592303) (lf 1859683) (lf 3195235)) (node (lf 99517413531813) (lf 5436399685) (lf 132507057823917) (lf 117658348077086)) (node (lf 15906250925) (lf 1728595) (lf 1135045110511911098) (lf 12885778496))) (node (node (lf 4765048839) (lf 170428463464486) (lf 139103322218709) (lf 3473719)) (node (lf 10404369013426501148690) (lf 175926223011888) (lf 1062977070778040516) (lf 3309933)) (node (lf 6912598055) (lf 1925327) (lf 132507191861423) (lf 14227767331)) (node (lf 11745419407) (lf 12544200348022960848916) (lf 139104060407996) (lf 1597547))) (node (node (lf 2751602697) (lf 12819325083) (lf 6376087583) (lf 3408201)) (node (lf 105014166282391) (lf 1728707) (lf 9076870068535266394278) (lf 3391869)) (node (lf 1333091880732508168) (lf 15906480325) (lf 811059) (lf 98967321215016)) (node (lf 106114751783057) (lf 188022327492678) (lf 3416479) (lf 14362173526))) (node (node (lf 10403094675) (lf 4094074925) (lf 1585320401457348688) (lf 3539285)) (node (lf 417827) (lf 1026932878448541828) (lf 893035) (lf 9664225296)) (node (lf 1433763) (lf 14966972559) (lf 16577781975) (lf 116560312827956)) (node (lf 434227) (lf 15101272279) (lf 3522845) (lf 15772467302))))) (node (node (node (node (node (lf 1106053) (lf 16912449643) (lf 1106053) (lf 1106053)) (lf 3959840787) (lf 14832853147) (lf 3178789)) (node (lf 1220629) (lf 139101174472891) (lf 123710025212065) (lf 3490135)) (node (lf 1859747) (lf 6912925767) (lf 1958123) (lf 125353990062096)) (node (lf 1053944579064430754) (lf 6510223377) (lf 16510550200) (lf 12080472116))) (node (node (lf 13221568645) (lf 101716973625493) (lf 68725987057741) (lf 3178801)) (node (lf 118208171532423) (lf 516155) (lf 1876069) (lf 3424613)) (node (lf 125906229436549) (lf 180324605132808) (lf 139104127590573) (lf 16107421726)) (node (lf 1433647) (lf 5839151123) (lf 1711436586065690684) (lf 14228676692))) (node (node (lf 11208351879) (lf 105565532881064) (lf 1135030266232520908) (lf 3375425)) (node (lf 119859250970779) (lf 869299194305118368) (lf 1892455) (lf 3342703)) (node (lf 127004935774343) (lf 5436448837) (lf 132507057856689) (lf 15033720928)) (node (lf 8781505959783715618958) (lf 121510599237781) (lf 210014909087806) (lf 117661971955796))) (node (node (lf 92918464454789) (lf 4362575931) (lf 123710025195735) (lf 3162443)) (node (lf 8191210140627843104910) (lf 6778691653) (lf 132506789404901) (lf 3359103)) (node (lf 8560118009301034123428) (lf 5436465167) (lf 2023635) (lf 117659019165736)) (node (lf 106114751766673) (lf 119311441649815) (lf 3383707) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 837768498751226002) (lf 16846119067) (lf 3326247)) (node (lf 172037) (lf 139101174472877) (lf 123709890961569) (lf 3375457)) (node (lf 29139809902597) (lf 56630687883271) (lf 68726792429645) (lf 16107307024)) (node (lf 7315267629) (lf 132505178595473) (lf 1024123) (lf 12885450816))) (node (node (lf 13221666949) (lf 846776247694688404) (lf 6241820749) (lf 3424565)) (node (lf 18790645768) (lf 106115691307167) (lf 1603340847750594596) (lf 3359079)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 12080021539)) (node (lf 4228243495) (lf 14698602707) (lf 1711436585126035516) (lf 15033983072))) (node (node (lf 13356032135) (lf 4228341787) (lf 6510338139) (lf 3506497)) (node (lf 1279072873453092876) (lf 1597507) (lf 1612345298024710182) (lf 3506547)) (node (lf 1035923583015338118) (lf 6241755205) (lf 1085498367919390896) (lf 15436374118)) (node (lf 35737416605713) (lf 990910679573217428) (lf 3162371) (lf 14227955796))) (node (node (lf 96217938927759) (lf 8389107771) (lf 123710025097375) (lf 3342667)) (node (lf 123705863954577) (lf 55531042021381) (lf 132506789404841) (lf 3473791)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 2056371) (lf 11275165736)) (node (lf 132504104607913) (lf 8191327264458147414166) (lf 3424537) (lf 138553498501216)))) (node (node (node (lf 1597587) (lf 1387141674136125460) (lf 68725987057755) (lf 3457321)) (node (lf 5704425477) (lf 1564735) (lf 1013431976714698912) (lf 3490145)) (node (lf 55528894275589) (lf 127008023044231) (lf 13429788191944845393964) (lf 105563719991326)) (node (lf 7315234829) (lf 1080987069898670284) (lf 16980599003) (lf 123158187999296))) (node (node (lf 2617319431) (lf 20804255794) (lf 139103322218715) (lf 3359031)) (node (lf 18790645768) (lf 1441187619047702576) (lf 130307497681061) (lf 3506535)) (node (lf 2751782919) (lf 1925325) (lf 13503516619794991923246) (lf 548899)) (node (lf 12819243183) (lf 1531274456545771588) (lf 139105000063196) (lf 15436636262))) (node (node (lf 73735) (lf 12685107355) (lf 6510338127) (lf 3227975)) (node (lf 1288081174635470874) (lf 811075) (lf 127008828350631) (lf 3187075)) (node (lf 10920688686960707141640) (lf 14832771277) (lf 1007699) (lf 1966243)) (node (lf 106114751783081) (lf 1761367) (lf 3293443) (lf 123159664394326))) (node (node (lf 7674638256168252850316) (lf 4362575917) (lf 1004422578034032798) (lf 3424597)) (node (lf 123156108132496) (lf 125908377182341) (lf 15638241449) (lf 92368640737296)) (node (lf 1417379) (lf 16040714439) (lf 1126035161941164210) (lf 105565196386356)) (node (lf 8855301943827497320616) (lf 9076798001593970114710) (lf 3293467) (lf 16107995236)))) (node (node (node (lf 4630814725) (lf 101716973740197) (lf 8389369947) (lf 3195179)) (node (lf 117110136283269) (lf 4362592287) (lf 6913040483) (lf 3309923)) (node (lf 125905692598437) (lf 4765294601) (lf 139104396091597) (lf 123155906297886)) (node (lf 12684992677) (lf 5839167571) (lf 2072701) (lf 15772155968))) (node (node (lf 10134560903) (lf 106115288703145) (lf 139103322218701) (lf 3506487)) (node (lf 102815008776339) (lf 106115691389105) (lf 1062977070778040484) (lf 3342701)) (node (lf 6912532487) (lf 1794243) (lf 131407143362735) (lf 14228414548)) (node (lf 16040452263) (lf 1531274456545656852) (lf 8255299679) (lf 1966147))) (node (node (lf 139273) (lf 12550824091) (lf 6376054863) (lf 3424585)) (node (lf 122606218076303) (lf 1859779) (lf 8781695141208057757862) (lf 3416479)) (node (lf 1333091880732491784) (lf 13758931085) (lf 679987) (lf 105564391079976)) (node (lf 132504104607919) (lf 188022797295686) (lf 3449251) (lf 15772336214))) (node (node (lf 10403111059) (lf 68723570810925) (lf 193520556818524) (lf 3359063)) (node (lf 811043) (lf 1026937276495052932) (lf 909419) (lf 13087408144)) (node (lf 1532079) (lf 1712209) (lf 16577667257) (lf 117659824472116)) (node (lf 3959857203) (lf 15101272277) (lf 3359007) (lf 16108011622))))) (node (node (node (node (node (lf 1204357) (lf 16913358972) (lf 1204357) (lf 1204357)) (lf 12550840499) (lf 14967070931) (lf 3227941)) (node (lf 172051) (lf 139100906021045) (lf 123710025179297) (lf 3539287)) (node (lf 1351717) (lf 5839052807) (lf 1925347) (lf 126453501706256)) (node (lf 1417261) (lf 12396644407632502292496) (lf 135255501242552) (lf 15772057652))) (node (node (lf 11074117765) (lf 846777897163571364) (lf 6510321741) (lf 3309873)) (node (lf 86871553228934) (lf 516143) (lf 55531981545509) (lf 3457381)) (node (lf 6641602578041397330052) (lf 180325276237832) (lf 139104127393965) (lf 138549069316126)) (node (lf 3288719399) (lf 14430150867) (lf 1711436586065559612) (lf 14362001475))) (node (node (lf 13355835527) (lf 1531963) (lf 1135030266232471756) (lf 3408193)) (node (lf 119859250946194) (lf 869299194305052832) (lf 61029808136231) (lf 3482023)) (node (lf 127005338427527) (lf 6241787981) (lf 1085498367919587536) (lf 15301640227)) (node (lf 1450033) (lf 119311307415701) (lf 210014908956734) (lf 123159530176596))) (node (node (lf 112161729912964) (lf 68723839311931) (lf 123710025195679) (lf 3195211)) (node (lf 8191210140627843072142) (lf 5704818693) (lf 15638257893) (lf 3383707)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 2023603) (lf 123156577386536)) (node (lf 132504104607917) (lf 118211661586583) (lf 3293455) (lf 15033262176)))) (node (node (node (lf 1335431) (lf 1482805) (lf 9224371956933029675162) (lf 3375401)) (node (lf 434197) (lf 139100905971885) (lf 123709622460577) (lf 3408225)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 68726792429613) (lf 138548129792016)) (node (lf 4094009381) (lf 132506252353741) (lf 8389615675) (lf 13087801408))) (node (node (lf 13221798021) (lf 846777897163456660) (lf 8389369941) (lf 3473717)) (node (lf 2293780) (lf 1581121) (lf 1603336999258325028) (lf 3408231)) (node (lf 1368103) (lf 1695949) (lf 1957999) (lf 12080930868)) (node (lf 7449468967) (lf 14430134419) (lf 139105067180253) (lf 15301640259))) (node (node (lf 7305658333200028598407) (lf 3959840795) (lf 53332690001999) (lf 3522881)) (node (lf 1279072875734843412) (lf 565315) (lf 128108608643271) (lf 3539315)) (node (lf 1384489) (lf 7315497029) (lf 1085498367650955440) (lf 1335403)) (node (lf 35737416572945) (lf 972894631594852500) (lf 3187075) (lf 15772319828))) (node (node (lf 88520417992845) (lf 35738221977645) (lf 122610245099679) (lf 3178833)) (node (lf 123708011454623) (lf 97926681115943859833552900) (lf 15638257833) (lf 3506559)) (node (lf 876589) (lf 14966989007) (lf 1859795) (lf 15771959336)) (node (lf 132503030800529) (lf 9076798002144061571222) (lf 3473689) (lf 126459138850916)))) (node (node (node (lf 873787397950718084) (lf 1387137825643986964) (lf 6510321755) (lf 3506473)) (node (lf 5704687637) (lf 4362592315) (lf 1013431976446263456) (lf 3514795)) (node (lf 88255274378863047984037892) (lf 963883583311200390) (lf 139104396091621) (lf 10603749406)) (node (lf 11879686309) (lf 1008921229322190992) (lf 16980598971) (lf 125357211287616))) (node (node (lf 4764803079) (lf 20804157478) (lf 139103053766869) (lf 3408183)) (node (lf 1269787) (lf 175926223028284) (lf 130307766132933) (lf 3539303)) (node (lf 6912548903) (lf 1695939) (lf 132507192058063) (lf 1335363)) (node (lf 16040468655) (lf 1531274456545771540) (lf 139105000063164) (lf 876611))) (node (node (lf 2751537157) (lf 16845873339) (lf 6510338079) (lf 3342663)) (node (lf 1288081174635470862) (lf 1614019) (lf 131407143297191) (lf 3219847)) (node (lf 1333091880732508196) (lf 15906513101) (lf 1007667) (lf 16912449571)) (node (lf 97318524493969) (lf 1540282755446358086) (lf 3326211) (lf 125358687682646))) (node (node (lf 7674638256168252850312) (lf 68723839311917) (lf 1843297) (lf 3473749)) (node (lf 303139) (lf 1026937276964839618) (lf 16175145129) (lf 98965710602256)) (node (lf 1532077) (lf 13893165199) (lf 2023655) (lf 12080144436)) (node (lf 8855234388183685070992) (lf 123709622509781) (lf 3391773) (lf 138553766936676)))) (node (node (node (lf 9463472261) (lf 101716973740181) (lf 53332555767885) (lf 3244331)) (node (lf 98966046916740) (lf 532543) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 99517145063557) (lf 5436399625) (lf 139104396091565) (lf 125354929586206)) (node (lf 11611185293) (lf 6107603027) (lf 68727732019293) (lf 16107700288))) (node (node (lf 11208302727) (lf 12953526453) (lf 139103053717709) (lf 3522871)) (node (lf 120409073901723) (lf 106115557171377) (lf 1044961022799544484) (lf 3211631)) (node (lf 88859811084653856798556166) (lf 1925339) (lf 1080995317913600174) (lf 14362001443)) (node (lf 12819226767) (lf 121510599237843) (lf 8255168575) (lf 1966275))) (node (node (lf 2751602697) (lf 16845856923) (lf 6376054815) (lf 3457353)) (node (lf 122606218043535) (lf 1613893) (lf 9076843046387410583718) (lf 3441021)) (node (lf 101716168335525) (lf 15906611405) (lf 1666398938913718322) (lf 11274838056)) (node (lf 132503030849681) (lf 1540282755446358086) (lf 3482023) (lf 16107880534))) (node (node (lf 12013756563) (lf 8389107765) (lf 1585320401457348688) (lf 3408215)) (node (lf 1351843) (lf 1630279) (lf 876643) (lf 116557896908816)) (node (lf 1925295) (lf 6510223439) (lf 15638143161) (lf 123157382692916)) (node (lf 3557187603) (lf 123159866687700) (lf 3440927) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5a405c29d056d 0x1b4c348480d860a 0x11f4408c5ed101f 0x20562c685c69027) (w 0xe741ec48178552 0x206e2aa85c69033 0xf7240ec6dd0d45 0x207e2f485e50cfa)) (q (w 0x208e22988218166 0x852412c45307b9 0x20a60fd8827812e 0x1964415c6e70cf9) (w 0x13342ad8236905b 0x177c2f086b30c7a 0x4dc1ee86830d0a 0x1b9c31a45df860a))) (q (q (w 0x8d4418c5e9105f 0x25c419c1fb015e 0x20de22b8816906b 0x1a3c41cc6dd0db5) (w 0x11f441ec5a31077 0x21062868425107f 0x210e02980570005 0x5c415381310465)) (q (w 0x174c302861f022e 0xc2e685d10b9e 0x145c01682fa908b 0x16542da83cb079a) (w 0x1ec06048478752 0x212e41585e89093 0x174059884d87b2 0x171c2ab8234909f)))) (q (q (q (w 0x1784375863d10a3 0x214e34086850bba 0xf3242ac55d07b1 0x8d242bc5b50ad6) (w 0xe741db485983f6 0x217637386e490b7 0x214c1ec485f8db2 0xfb42b283f290c3)) (q (w 0xfce04880aa87db 0x9c4431c08f0429 0x1b942e448658aba 0x145c3c048678bca) (w 0x1f22434c7890f16 0x21ae3e887d30a2e 0x612436c5610b69 0x1322155c2ab055a))) (q (q (w 0x1b742fb486f893a 0x19f437386708bef 0x18b436985f890e3 0x21ce36e86468bf3) (w 0x1a32333c6d70ccd 0x21de37288758dce 0x1b242af48798902 0x1b942e346c98bca)) (q (w 0x18b243dc6450bca 0x1b1c341487d8da6 0x20bc314487f8d66 0x220e36e86729103) (w 0x13d43cb48858d1e 0x145c25d48878eba 0x21d643a867c9113 0x1a52433c8670d19))))) (q (q (q (q (w 0x21cc31546958d2e 0x1bbc34a847e9117 0x223e2c685c2911b 0x85a448c6d30ce9) (w 0x224e33c85e10c62 0x170a44ac46b07dd 0x1a3c24148978aaa 0x171a44cc6730bb6)) (q (w 0x16342e2487990f2 0x4843f981849137 0x171a44ec0ff0236 0x22862c6889f853e) (w 0xae2451c6e70c89 0x229637285e50c8a 0x612453c82f0c89 0x114423f48a98236))) (q (q (w 0x22ae2b3822888ff 0xae2456c1e10309 0x7b416548af853e 0x22ce0fd82169163) (w 0x19aa45ac5170b75 0x5c419686210d16 0x22e62bc8584916f 0x22ee04d82090451)) (q (w 0x16e245ec09b002d 0x9842dc48bf8516 0x176431148c18822 0x206c1eb462382e2) (w 0x23162ad84ae9187 0x612463c5970309 0x1b7431548c9832e 0x233628e85ba9197)))) (q (q (q (w 0x233e33c86970c61 0x19da449c8930771 0xee4468c6a70d8e 0x228c37248d3895e) (w 0x226644c83bc9147 0x160a46ac6970cf1 0x7b40b648d78482 0x236e28585ba91b3)) (q (w 0x1ab246ec19b0309 0x238635088df8dce 0x151a2c8c5910b8d 0x155c2e348e38a2e) (w 0x239e2ca840e91cb 0xee2474c43d0921 0x18840b848eb8aba 0x23b629785c88c43))) (q (q (w 0x832477c81b07b1 0x90c11f814902fa 0xa7c11c48f18202 0x23d645382b691e7) (w 0x85443ec87d0dbd 0x23c214827f0b4e 0x7ec47cc58d11ef 0x22f604e88bc91f7)) (q (w 0x169a47ec29f056d 0x16342d348ff8852 0x240e14f82329203 0xada482c5e50c6a) (w 0x23d411949078c8a 0x9c40fd88f5853e 0x21ce43986da9213 0x1b74308490b856e)))))) (q (q (q (q (q (w 0x184c3698648921b 0xf7c2f18686921f 0x16642ba49118c7e 0x244e22883d68b33) (w 0x86248ac55d0429 0x245e2ed81070c56 0x14d419686670d7d 0x230a48cc2a10d7f)) (q (w 0x17742f086eb0d0a 0x114411986390c7a 0x1b4c340491b853e 0xf5c48ec6eb0d03) (w 0x155c2ae889f123f 0x197248dc4511236 0x248e34889218da6 0x18e2492c481064e))) (q (q (w 0x8cc31cc6eb0da6 0x197419349278b8e 0x1b442e849298bba 0x24b6001861f1257) (w 0x12ec25f81a10a55 0xa1c1478184925f 0xc49586689263 0x20f423c492b865a)) (q (w 0x24ce41d85a6907b 0x22a411549358906 0x24de0fd82129153 0x24e633986dd0cb5) (w 0x61249dc4230905 0x148c25e493d840e 0x25062ad8232927f 0x12f24a1c1fb0465)))) (q (q (q (w 0x43c25749458242 0x252643b85c6928f 0x21e6151845710f1 0x12aa2ebc5d90bad) (w 0x1a8c1da85d98ab2 0x612351c5db0ce6 0x10342cd494b833a 0xf9c2c388f10aea)) (q (w 0x394073807d07ca 0x115c446494d809a 0x1a5c342488d906e 0x9124a7c63d0d0b) (w 0x1a3423e4951843a 0xf5c4a9c67d0bca 0x255e2ac83b892ab 0xeda4acc5950ae9))) (q (q (w 0x12ca4adc4230132 0x1b642d3495d821e 0x2586172879692bf 0xada4b1c39d07ad) (w 0x259610a888b9116 0x1602499c93308f9 0x5840a4496787f2 0x21cc2d249698366)) (q (w 0x7ec13988f492d7 0x90c3be879312db 0x4bc08081490482 0x25c62a787de92df) (w 0xc5c1b6896f0366 0x134c26b804d05b2 0x25ce4a7823692df 0x11444bac1fb07ba))))) (q (q (q (q (w 0x153c4bcc78912ef 0x5240d9831706da 0x40417f82d9047e 0x1e7a4bdc04d025e) (w 0xc5c1b6854f1236 0x5240d982ff05b2 0x25f6026812f0202 0x1a344bfc42908f9)) (q (w 0x25bc4bd897c9303 0x19824bdc4d309ae 0x261630b89838d2e 0x25d43ba4987864e) (w 0x90c4bac4511236 0xbfc4b7897b0482 0x25b43c8496f825e 0x4bc12082430ef6))) (q (q (w 0x9e40fc88f492f7 0x1c64074840d0aea 0xdf41ab88790682 0x6e40d9854f0a92) (w 0x4bc08081490376 0x17ca43cc58d0f9e 0x262605a85f38bc6 0x21e43e8498b8dc6)) (q (w 0x134c026857705b2 0x21e64bd84d509ae 0x1dec47bc1fb11ed 0x163443c8791047e) (w 0x259c1f083e307ca 0x15dc2c0896f0622 0x184494487989a6 0x25be03083269253)))) (q (q (q (w 0x160a4bdc98702b1 0x21e426989878aee 0x263617283bc90f3 0x263e28585490f11) (w 0x22ba4c8c2e50769 0x2444c64993838e 0x1a3c1be8482932b 0x1b6c3c485db0a9e)) (q (w 0x5844c7858d0b46 0x134c2bb85830482 0x1b7a4c7c42109ae 0x168c1de88919122) (w 0x12f425f850b05be 0x177433a898c932f 0x1e7a4ccc4210dbe 0x26642d1850b0a92))) (q (q (w 0x16344b689970f2e 0x108426a84d7025e 0xeda4b6c4d3012e 0x1b7c33c85a70aaa) (w 0x18b431885dd0bc2 0x90c4b6898e8bc3 0x15dc2c1816102be 0x1744001462d89a6)) (q (w 0x98441446798ba6 0x177433a83b692db 0x169c10a86df0aba 0x24e4191498f8bc2) (w 0x17ac05a4999877a 0x56448686729337 0x1e5c486c2e5077a 0x267e1cb8546933b))))))) (q (q (q (q (q (q (w 0x10842c6827f131d 0x2d24d0c879012e 0xdf42a348139026 0x142c3b889a38642) (w 0x177432d86df0b46 0xef433986750bb6 0x41c4cb876905ca 0x166c20680828ceb)) (q (w 0x8940928575002e 0x20e0bf817d043a 0x153c389837d1119 0xccc206892f01d2) (w 0xbc47885750b36 0x20c1228127000e 0x5fc0dd81b90366 0x4040a4817302fa))) (q (q (w 0xf8c1f285830b3a 0x265c2c083ff07c2 0x13423b857705b2 0xecc26a84d709a6) (w 0x268443c862d0842 0x18448640838b1a 0x153c1ab852c881b 0x10343b8488d8a92)) (q (w 0x5fc0d9888d0fea 0x404041814902e6 0x135c269804d025e 0x21e431684210b3a) (w 0x10842c689968107 0x2686030899a881b 0x1fd40b981b31119 0x269608087f30292)))) (q (q (q (w 0x176c4d0858d0ce9 0x269417283bd0ce6 0xbfc0418107081a 0x135426b84d3009a) (w 0x21e431684210b3a 0x10361be854e8107 0x20e43c80910105 0x1662316c45112a9)) (q (w 0x1841924599875a 0x21e617287808ceb 0x255604b8273131d 0x268616f84bf10f1) (w 0xc824d2c279056d 0x120c34885dd0cba 0x26a604283bc934f 0x184a4d5c3850ded))) (q (q (w 0x1862309c483101e 0x178c31f46198bc6 0x26b61048016901f 0x120a4d7c1430309) (w 0x177632e85dd0d22 0x25c459465d864e 0x18ce2f186329167 0x5c24d8c67b1166)) (q (w 0x1841f9492d925a 0x26ce28585a287e7 0x73c1c2861302a9 0x8520aac0610e1a) (w 0x9cc04b85570bc2 0x187c0b845e192aa 0x187e334832c8c27 0x26b2334c2830309))))) (q (q (q (q (w 0x25561178229023e 0x14242b682571151 0xed42aa85a684af 0x22a62ed86730db6) (w 0x153a4d6c0610ee1 0x22624dac10112d2 0x1b742f549b78846 0x674093462b8c56)) (q (w 0xbe41ac85bb0442 0x25424dcc4bb005e 0x1cc0aa495182be 0x16ec2a4841106aa) (w 0x26ee40e865a82ab 0xb944dec6750966 0x554285851d0fea 0x41c0958023004e))) (q (q (w 0x26fe29189b882ab 0x6ec0d981550ee1 0x149c28e85b1030a 0x165c284812f0202) (w 0x184048890c82ab 0xd542a387f50ee2 0x67409445278822 0x149c2dd85b18442)) (q (w 0x14241a089bf02aa 0xabc4a885750b2a 0x4bc08082ff05b2 0x160c0af81070766) (w 0x244030899c82ab 0x5cc0a445278eba 0x57c080823f0252 0x16ec20885270253)))) (q (q (q (w 0x4bc08089b90b62 0x149e0af81070766 0x1e5c4b089bd0eb9 0x4a60af81070252) (w 0x2544093800711e1 0xd042ca8575043a 0x142c0d081290a46 0xb640aa85270a06)) (q (w 0x57c026810105fe 0x15dc2c083e10b06 0xc4426a84d709a6 0x55630c81588253) (w 0x1b743398091076d 0x16c640e86108a4f 0x85a339c19d0451 0xaa441a48f1812e))) (q (q (w 0x38c0378030921b 0x96400b80a101d2 0x165405f85750416 0xbdc1a081850e2a) (w 0xe5c28f8517121a 0x58c4da854906ae 0xf8c1f283e102c2 0x1e743cf85810b06)) (q (w 0x134080847705b2 0x10442dc40318766 0xc2037c56d0906 0x50c094812f1212) (w 0x134c26b84d50622 0x21e444c40318aee 0xdf421180910a2e 0x160c0b089b50a92)))))) (q (q (q (q (q (w 0x1342bb80310f12 0x160a018c4d709a6 0x235c01840a18486 0xc62bb84d30142) (w 0x17bc05fc6c70cbd 0x82e03f820c82c7 0x227a17bc9390771 0x243438a465f8aae)) (q (w 0x254632482b89273 0x2676030805d0de9 0x120a4dcc90d0e21 0x149425e49bd9022) (w 0x12fc16f83b8937f 0x270e211847c9383 0x18fc03785e30d31 0x7e447a890304c2))) (q (q (w 0x179431a823880df 0x24405a85e90bc7 0x1dc4030879f053e 0x179431a82368c7f) (w 0x2d44e3c5e9138b 0x1e240fd80971393 0x1dc4030863f047e 0x2684486871e8c7f)) (q (w 0x26e43ad49a185ca 0x1844d089989373 0x3a420880911372 0xbfc11f820b081e) (w 0x5240dc81bb02fa 0x26862ca804d0202 0x25844ccc0911331 0x1bc3ae49cb80de)))) (q (q (q (w 0x16e420889cb00c2 0x15d44d082450436 0x147428b83410b2a 0x18fc4da854906fa) (w 0xbfc16c83e307ca 0xc4426b812f0aee 0x4040a481b302fe 0x4a40188987009a)) (q (w 0x240a018c4d309aa 0x20c4059412991ca 0x16024d0c2390c7f 0xc626985770062) (w 0x15dc01883e10b01 0x4bc11c403189a6 0x220c2f549cb853e 0x173c2e68002939b))) (q (q (w 0x173e21183bc8b9b 0x71c2a7837d1275 0xa7c322868d0572 0x179431a89ca9277) (w 0x202426b84d31276 0x24ee075894c8bcb 0xe5c49d890d0e4d 0x15242a7888d0a32)) (q (w 0x5f40dd81b90366 0x8fc0a4878b02e6 0x16042c183e30486 0x13408084770aee) (w 0xc4426a84d709a6 0x20242f287a1100e 0xe5e15482388377 0x6ea2f2c0970169))))) (q (q (q (q (w 0x2ba018c0830062 0x20ac31441bb8122 0x185636386148e4f 0x212c1ed493b8bde) (w 0xe744e5c0af129b 0x27464b983da939f 0x273405749d383f6 0x24024ebc3b713ab)) (q (w 0x23f432385db0db6 0x174442180b28bb7 0x1b4c2f645d18ba6 0x2bc2f6c6490ba7) (w 0xa7411c46db8572 0x27662ae82369087 0x16024b4c10112d1 0xc4269857707fe))) (q (q (w 0x1e4a018c4770766 0x276e3c883f912fa 0x25c24eec2d9062d 0x25624b8c36d0622) (w 0x14741be834100de 0xf843e8854f0a92 0xb644b889dd12ce 0x135426b804d025e)) (q (w 0x134c2bb85810062 0x25f61ea897c80df 0x6cc0a189db00de 0x160401884d702fe) (w 0x2d2037c4d30aee 0x18ac10b49db811e 0x4040a449df816a 0x1bc4f1c04d13c3)))) (q (q (q (w 0x153c1b6831693cb 0xbfc4bc49e785b2 0x25d24bcc3d513ce 0x4bc4f2824105fe) (w 0x25d626985770b06 0x4bc3c889090ef5 0x15dc2c182410062 0x24243be49e589a6)) (q (w 0x4bc4f283f90f26 0x160c120858112ea 0x1f7a484c4d30aee 0x24240a4497593ce) (w 0x1be026810100de 0x16041fc897912e9 0x21ac087897a9213 0x1f444da854906fa))) (q (q (w 0x24243b1877b00c2 0x1bc050823f12d2 0x4bc2bb82ff0b06 0xc426b84d3009a) (w 0x32c23e406f8b3a 0xf44012801690d7 0x8ac0b685730412 0x22f44aa811b0332)) (q (w 0x47c1d580169213 0x24f445e822b0aea 0xce419d84451212 0x95c1fc8317065e) (w 0x50c12089550b0e 0x22f426a84d30aee 0x95e16c8101009a 0x166a484c9d907b5)))))))) (q (q (q (q (q (q (q (w 0xb6418b833900de 0xbd425f493d809a 0x152c4be87de92ab 0xeac00b89550a5a) (w 0x86c110893d0aea 0x135c2698577047e 0x1bc12b810109aa 0x6cc0be817308ee)) (q (w 0xb6418b836d065e 0x134c2c1804d02fe 0x8fc14944d58aee 0x15dc26a83f90b0e) (w 0x5f40b9806f09a6 0x134c2bb896689ab 0x134c4be8970927b 0x13416c831709ae))) (q (q (w 0x6cc23b806f04ae 0x11141e844d7927a 0x15cc1048017005e 0x135c11f8229045e) (w 0x24f418b832f0672 0x40402688bd09aa 0x135623b806f05b2 0xaec26bc5ed0165)) (q (w 0x24f603080b2917b 0x13540a449718bd2 0x134080847704ae 0x10a42ed414980de) (w 0x1f4a26ac27904af 0xc40a4806f0106 0x25d608781588293 0xc43e988fb0ef5)))) (q (q (q (w 0x1f82018c14900de 0x155c2d3497792ee 0xf7443a848092f3 0x25ee0b180b290eb) (w 0x1d924bec0610169 0xe8c31649b588a2 0x1e2c097897693b3 0x1bc17f83110106)) (q (w 0x259c18b406f8292 0x262434c408385b2 0xc5e23e80850293 0x20a4bbc2790bb5) (w 0x134269803100de 0x16342d440318aee 0x20e373865880df 0x18d4269c6e70c1d))) (q (q (w 0x18d644582128b53 0x1634214827f1265 0x26261d383ee9117 0x279612f825d0ae9) (w 0x199e19686670d11 0x1a2611d894f07b5 0xa4a334c2890cd1 0x8e24a7c17302fa)) (q (w 0x20c405749e7914e 0x27ae1ad84bc93d3 0x2444e749ed897e 0x27c637386a093df) (w 0x27ce22f82a30b8d 0x263e13f842f131d 0x27d610b855b0959 0x216c4fbc8910b4d))))) (q (q (q (q (w 0x27ee1fc858693f3 0x2d24fec29f1341 0xc441ff49ff9276 0x280e030815a9403) (w 0x28161ed85590991 0xb2416281db0cd1 0x244217885a940f 0x16142b283ca9413)) (q (w 0x89a505c3fd0876 0x159c25cc5b70972 0x28362c485850ac2 0x89a507c3fb1171) (w 0x66c2db856d032e 0x284e42580ac9423 0xeda50ac0850159 0x27de2c6842f13ee))) (q (q (w 0x1b9250bc42f076d 0x273405646e593e2 0x286e36986ea9433 0x287640c891d0b95) (w 0x160a50fc3fd0b09 0x137a510c57709d6 0x288e2bb84e70942 0x28960488a190771)) (q (w 0xfaa513c46907d5 0xfc2514c3ad08ca 0x27da515c3f5090e 0x21c41db4a2d8122) (w 0x25841dc4a2f9032 0x81c09582269463 0xdd429f4a3382ee 0x26ee4dd8324946b)))) (q (q (q (w 0x28de2988533116d 0xc9251cc5590999 0x21c41ed4a3b905a 0xe74182885b147b) (w 0x290644885aa947f 0x1aa2352c6d30d49 0x23442554a438d2e 0x286e50d86b0948b)) (q (w 0xaaa523c68307ad 0x292616282cb03ce 0xee2359c6c70d65 0x125a525c39d10f2) (w 0x11ac24b4a4d8712 0xe242348496949f 0x134e26986ac94a3 0x1a9a529c8cf0775))) (q (q (w 0x139c2c346a78d8e 0x13ac2c446c78aee 0xaac0d982c894ab 0xaaa52bc2890cd2) (w 0x296616282cb03ca 0xaac0ed806d0389 0x2964144866914ae 0x26261fb898894af)) (q (w 0x860108023045d 0x1f6252dc5170b6d 0x1f7a52ec7cb073a 0x27c433e4a5f860a) (w 0xc1417283db095e 0x6d4464467d893a 0x8a411782071193 0x198419349f18596)))))) (q (q (q (q (q (w 0x1ba42e246618d2e 0x298e44885a294c3 0x8aa532c571044d 0xd5c24c4a678ae2) (w 0x175e2eb800294d3 0x8aa535c49d0995 0xbdc19246738ce6 0x193e328864e85ef)) (q (w 0x29b6182849d0999 0x12ba537ca430be1 0x2b42ac85f11486 0xaac1644a43944a) (w 0x20c1924a7181de 0x1b4c35840838d5a 0x1ac621d83cc8d5b 0x1b4e14682850309))) (q (q (w 0x1362539c099142d 0xe745174a758942 0x180e3288602945f 0x1ffa4f9c58d13e5) (w 0x79c1654a7784f2 0x15a42604a798512 0x16da53ec5b514f7 0x8a44f8856d0a06)) (q (w 0x1fda4f8c28b058a 0x67c0954a7f85ca 0x52a013c0ff004e 0x40c106414b8202) (w 0x836284859a833f 0xc622a0c5050a81 0xb74251431985b2 0xec616d83b08947)))) (q (q (q (w 0xbea17cc2d705f1 0xb5c17e42fb85ae 0x536080814c85fb 0x14a229fc5050a7d) (w 0x140c29545298a06 0x14b6281852c8a57 0x49a095c0ff0255 0x3fc096412781fe)) (q (w 0x166e2bc8966825b 0x27ea105c25d0415 0x3fc46449678af2 0x27ee2828a349193) (w 0x144a28ac4fb0a29 0x3e409f451389f6 0xbbe16782ee827f 0x14d2187c2d1061d))) (q (q (w 0x13fc24f453589fa 0x45e07b8116893f 0x284208cc0f70231 0x2644c74a11851e) (w 0x28ce0c08a32931f 0x211a51ac0eb14b1 0x13f451b4847867a 0x295e0758a56946f)) (q (w 0x2112521c0911485 0x1754001484581ee 0x175630d81708007 0x9420b8c61d02e1) (w 0x199419642518c82 0x1876335832c8c37 0x127a196c66d0659 0x1a6c24f46418d3e))))) (q (q (q (q (w 0x127e34e849e8ccb 0x157a335c6cb0abd 0x1b342af466d8d9e 0x17f637385fc8abf) (w 0x19aa128c6dd04a1 0x1a5c2f8466b8dba 0x180634b86008be3 0x17522fdc6510bf5)) (q (w 0x1b5430d45d58daa 0x5c636b81708c37 0x181a328c6d70cc9 0x1b4432a46078da2) (w 0x179e34585e68cab 0x194a2fac68b0be9 0x1a2c00146538d16 0x1876345861c8007))) (q (q (w 0x5a306c6430c19 0xb6c00b4337866e 0xb5e16b801685b7 0x5a321c7bb002d) (w 0xb6400b42cd859a 0xb7616e801685b3 0x5a198c331002d 0x1d8400b433d867a)) (q (w 0x1a2e3d880168ccb 0x5a34bc7a5002d 0x1f0c00b469b8f1e 0x1a7e3df80168d3b) (w 0x5a365c7a9002d 0x1eb400b46cd8f6a 0x1b463bc80168d9f 0xd0200bc6fd002d)))) (q (q (q (w 0x1ce41a04015802a 0x2e00583408dab 0x1b52008c0110681 0x41425143418ea2) (w 0x82e081820a8947 0xb32321c74f0c85 0x41416e42cd8e6e 0x190607e864085bb)) (q (w 0x194224fc0fd093d 0x1cac332465181fa 0x1a2e3a4868a8ccb 0x1a6a34bc73d0d2d) (w 0x1d6434e469b8e66 0x1a7e3aa869e8d3b 0x1b32365c7410d95 0x1d1436746cd8e9a))) (q (q (w 0x1b4639786d08d9f 0x211a00bc6f3002d 0x43c4fa46d58666 0x43c46282128daf) (w 0x8d236ec8cb103a 0x1bce37886e7901e 0x15442cb81e30521 0x13cc28b85bb0b6a)) (q (w 0x14a40d185b88dfb 0xf4c1ad856b0347 0x1cbe21d8857079a 0x8aa39cc2a910b1) (w 0x1d8609087518412 0x13ec0c6834f116d 0x1e0a3bcc4ad095e 0xc1c33c478f860a))))))) (q (q (q (q (q (q (w 0x1e961ec83dd074a 0x16d23d4c11f0455 0xe2424841a38346 0x1ec642988188f5b) (w 0xf423dac41108f9 0xac11347bb85be 0x1f0e51982070f7f 0xb1450881b5030a)) (q (w 0x24aa423c9f10596 0x2262495c3a1073e 0xef24f8c4230122 0x28ce05a89f5939a) (w 0x2a062118a598122 0x12ba2eec5dd0651 0x2142ac822f020e 0x14a2541c3bd076a))) (q (q (w 0x20745414a858342 0xd7c5424a839106 0x159c2db85b9044e 0x23ac10a4a878ac2) (w 0x231a475c8cb1106 0x66e2dd85b90336 0x231e2bc83f90b09 0x24b609981391259)) (q (w 0x4aa423c28b108d 0x89c114802b0342 0x2a262dd85b90ada 0x1f0e10387c30451) (w 0x76e0f281db0309 0xfc20f2c44d0b21 0x4dc53545918ad6 0x2a362f980b29517)))) (q (q (q (w 0x1c12547c0910771 0x2ba382c71f01d6 0x14c2eb4a918116 0x2a440598a9380ae) (w 0x2a5643b847c9523 0x2a5e209844d03ca 0x4c431182010469 0x2a660ae815b0216)) (q (w 0x2a6254dc2030469 0x11f2549ca9b1526 0x104e2098a99889a 0x220c42e881b076d) (w 0x2a7623e868f0d1a 0xedc54fc55d0469 0x17ac2f48883105e 0x165c2dc4aa1815e))) (q (q (w 0x2a6620b8a989547 0x1a6a033c35d00cd 0x4dc2664aa5813a 0xb32554c49d154f) (w 0x572555c09b013a 0x18645494aad80c2 0x2741e64a93901e 0x2ac60438002955f)) (q (w 0x2c00880150d35 0x2ad62ab82329567 0x2ade03082e50651 0x17a255cc0530165) (w 0x21744284abb90ba 0x214634c868d101e 0x168a55ec4210905 0x163c2d34abf8a02))))) (q (q (q (q (w 0x6a40d585c48b1f 0xb4c16783b49583 0x186c35c85149587 0x2b1e0c68ac589f6) (w 0x6a40d38ab51581 0x74c2ea8624956b 0x186e30d866e9593 0x19be16882cf0ce9)) (q (w 0x2b2e0d481a70471 0x56255fc4fb157d 0x16b2566c0f901ee 0xbac3514acf8316) (w 0x99c2c746a38a1a 0x6ac0d38a6a8b1f 0x15c04a80b495a3 0xd9c1b584c880af))) (q (q (w 0x2b4e24e84aa86cf 0x19e256ac37f0c3d 0x170a56bc61f010e 0x2b3256cc50109fa) (w 0xd442554adb80c2 0x12041b185c295bb 0xa6415b4adf88aa 0xd961b2848095c3)) (q (w 0xca2571c02f05ad 0x147c0954ae5870a 0x2ba622b847c95cf 0x2c00a80110d15) (w 0x2bb628985a295d7 0x8da567c18d159d 0x17c40574aef82a6 0x2a96552879095e3)))) (q (q (q (w 0x2b7a579c09d0d39 0x3fc5714af58aa6 0x2ace3ce8ab295c7 0x14d257bc4a90b45) (w 0x13fc2554af98d82 0x164c2e24afb89f6 0xf3c1ac844495fb 0x187435d851295ff)) (q (w 0x1b1636285349603 0x1882570c26715c1 0x1b2a581c1c90396 0x1f7400a800b0022) (w 0x248e4918328960b 0x243c0ad4b078902 0x9e44994b098572 0x4c414d8b089617))) (q (q (w 0x2c3e32782b6961b 0xa6415082750c41 0xada588c2b90576 0x164c132887b90f6) (w 0x2c42589c8b70532 0x135e030861d09ae 0x2c462e98649056d 0x17cc30f8a9b0ba1)) (q (w 0x177434c82e3101e 0x2c4a2e8c0610906 0x332589c1cb0392 0x17b405a40cd8696) (w 0x2a760488a9c8bdb 0x20bc42e865f0469 0x2c5615c86450cbf 0xca2269c4d302b5)))))) (q (q (q (q (q (w 0xe1458bc5ef017e 0x16c40ac4b198166 0x16c624e8137095e 0x1842418a8d0d31) (w 0x195455c830e951b 0x187c2f988df1516 0xb8c34c868d0b82 0x19742ee84830ba2)) (q (w 0x1746226845500c2 0x14d232ec13702b1 0x1a42e585e70d86 0xe409b81310aae) (w 0x217406b8397046a 0x2cc2f485fd105e 0xb9454040398552 0x7c407582c680d3))) (q (q (w 0x2cc41883968b97 0x13640de81848bcf 0x147c2b4859709be 0x20da58dc5bb0b72) (w 0xbea41bc3970c72 0x2c761e683cf06b2 0x111258fc0070136 0x242c48044458672)) (q (w 0x2c862cb85b69217 0x2a6a54aca951029 0x19e45488b239062 0x562548c61f065a) (w 0x147c2db4b259276 0x29a593c1851262 0x2ca61f783eb0096 0x15e41d383f9163e)))) (q (q (q (w 0xf3c16f83249657 0xb642f7809d017e 0xfac05282ff0166 0xe9c1fc8b1f07de) (w 0x16344994b2d8af2 0x2cc64b08a80965f 0xd64599c00b05f5 0x1de259ac3cd079e)) (q (w 0x54456f84af059e 0x155c2ad82010262 0x8e40f282b901f6 0x17ac40e829f046a) (w 0x19242f4885d105e 0x54605985d30d22 0x2cac0a887491659 0x1d2640786b682a3))) (q (q (w 0x25ac15b4b378466 0x1154226861c92d7 0x2c360e48b0c9673 0x2cee22a844d0c3d) (w 0x2cf61c084270ba1 0x2c8e33c8b230165 0x21ae15b886b0169 0x1bbc32785f30d2a)) (q (w 0xdfc4924b3f8de2 0x7942e4861f06d2 0xb8c5918b3b167e 0x2c0a59fc29f05d2) (w 0x1964549885d15fa 0x14d418786750cc6 0x2cec19686c30caa 0x113422a829f1672))))) (q (q (q (q (w 0x2cfc09b8b0d167a 0x22da361c9fd026a 0x1bbc12386951532 0x14bc29c85c9030a) (w 0x71c2a8854f0a3e 0x91e15b82b90316 0x21740f28b1309ad 0xdfc1c082470c8a)) (q (w 0x1b0c26bcb0706fa 0x4d43e584eb167e 0x1f4c58689fd026e 0x1f343d1829f09aa) (w 0x1cf43e4873b0f9e 0x2cb4595415182a2 0x54439987911527 0x1044519415180c2))) (q (q (w 0x1a441b280d69627 0x2cc2f485d30bfa 0xd962118a9c81af 0xe42e981cf12a1) (w 0x19d206bc0d70166 0x2c940594a9d817e 0x183a08cc6070232 0x219a482c159120a)) (q (w 0xdfc492848106d2 0xb845918a911676 0x1fc45408a9705ce 0x4d414f87af0e8e) (w 0x544598806913fa 0x104418b415180c2 0xe9c1fc83cb079e 0x2fc17f8324862f)))) (q (q (q (w 0x2d405285ef07e2 0x20bc42e812890cf 0xe9c1fc83cc8253 0x17a4346886a9523) (w 0x112414f81290c8a 0x14d437885c89647 0x195436080b30be6 0x1a4c4354535861e)) (q (w 0x198c05f864f0be6 0x2c1c1bf85350cea 0x112418b82df0a6b 0x138442e88ec8cab) (w 0x160412383e30c8a 0x2c1c1be837f0702 0x135459f84eb0fa6 0x1f3c3e687a30f96))) (q (q (w 0x4d42bc86550e7a 0xa7c07c812f0262 0x91e2248b23026e 0xfe432ac4eb0b01) (w 0x15e412387c90fde 0x2a92123cb23026e 0x11c459a808510ce 0xdfc01c871508de)) (q (w 0xc5c16f8b07070a 0x2c7c3ce84490af2 0x91c3c883a707f2 0xd9201cc15100c2) (w 0xe45988449053e 0x133201cc06102a2 0x54624e813709a6 0x91e31e85f10155))))))))) (q (q (q (q (q (q (q (q (w 0xd960ad893b0165 0x1d5454980690fa1 0x134e01c80610fea 0x17a429a81370251) (w 0x21434f80b50066 0x11c45998b3505e6 0xa7c06b872508de 0x1124586831705be)) (q (w 0xe9c1fc8b1f1006 0x1fd43cf80690fa2 0xe6269803900c2 0x19a206bc0911541) (w 0x28d452b8a070382 0x108423e412981d6 0x1a60308068862f 0x79e0f381dd0309))) (q (q (w 0x89a269c385160d 0x268229ac10301fe 0x79c09b82c3052a 0x1b0603087cf0f96) (w 0x4643488b3b08f5 0x2d417382e10ba6 0x61c21180911502 0x1c7c38282ab070a)) (q (w 0x4dc16182cb0bce 0x1fc43d787ef03ce 0x14d436080690fe6 0x1840a7820f0f86) (w 0x4a41c286fe8233 0x179c49987190ba2 0x1f4c09b858d0852 0x1f3c3e687a30f96)))) (q (q (q (w 0x8fc39e87c90e76 0x262c2d3418780c2 0x10842c686c18122 0xa2c0c380690fee) (w 0x231c030811904c2 0xe411f858309d6 0x79c16141198af2 0x16342e8883c830f)) (q (w 0x1f4403487f48e0b 0xe411f8119118e 0x1a649184788073 0x46640181290e19) (w 0x200c00a80110d3d 0x20f641782348e1b 0x26c16c48678c8a 0x21ce43982ba90d7))) (q (q (w 0x2782476c29f0cbd 0x248e26f84d9037a 0x128a49dc5d312a1 0xa7c58a49518a0e) (w 0xa7c09b8b089317 0x221644283b6940f 0x170a3dfc7bf0451 0x33a52bc47d10ee)) (q (w 0x13543c945fb8bf6 0x2cfc26b4a938072 0x27f409b81350fb2 0x1cfc3a087dd0d86) (w 0x2c343f087db0f4e 0x2a4c14f87d700c2 0x27f226bc0390f26 0x13ac3ec86c3826e))))) (q (q (q (q (w 0xe43c9806109ae 0x1a6226bc0390fbe 0x11f438284a902aa 0x10a40aac5d10bba) (w 0x1f6c3d3873f070a 0x1c0402d80390fae 0x4dc41b871b0252 0x1f742c185770fb2)) (q (w 0x135c11f80390e82 0xe1409487008953 0x1f7441b81550e36 0x1f6c3d3873f0e82) (w 0x1f640308429026e 0x61a0aac23f09d6 0x55425441878f86 0x55601c84d70fae))) (q (q (w 0x16dc3df8ae7044d 0x562254c5610ace 0x7e408382330b52 0xf1409b8229045e) (w 0x13ac1ff87d900c2 0xa5425485830b0a 0x1f841458a89030e 0x1f740a7847702aa)) (q (w 0x135c11f80390e82 0x14fa0aac0390fbe 0x195c187418786e2 0x174602e8ae4861f) (w 0x12aa2eecad10571 0x1e8a171c2e30a1a 0xd6c17d46579586 0xd9e1b384808e0b)))) (q (q (q (w 0x1884001813d046d 0xd8c1b084c893fb 0x1a6a1b3c36706c7 0x1d2032c06300ca) (w 0xaea00fc077003e 0x9cc2d24075839a 0x13441ba8318839b 0x1e400582d889a3)) (q (w 0xf2c1e784390866 0xccc2214a938096 0xe142404443888e 0x2a9633586e8888f) (w 0xf4a568c4850b71 0x145c2da4ae58876 0x2c1e12a80c695cf 0xf62492c3051249))) (q (q (w 0x1dca586c68d1056 0x15541ec4b158852 0x2c36586847c9647 0x2cae24e850b0955) (w 0x2cb61f783730631 0xebe2bc83af07e2 0x2cba254c4a9150d 0x15545864b2f936a)) (q (w 0x19cc0954b319266 0x28e44064b3d8456 0x146c09184bc9473 0x2cfe34684788a37) (w 0xc626c803109b5 0x160a5a0c4a10979 0x128425d4b4389e2 0xe9c1f84b4589ce)))))) (q (q (q (q (q (w 0x27404d8664968f 0x2d2e18283dc9693 0xc24a4c94908f9 0x2d362bb84e70942) (w 0x2d3e2bb84e70b05 0x13225a8c1911589 0x2d0a5a9c3dd10fe 0x13325aac51710da)) (q (w 0x840394b5790fe 0xf2a010c1bf0256 0x237c502412b85be 0x10ec2dd41bf9056) (w 0x286e50d85c4940b 0x12b25acca450771 0xe8c5864b5b893a 0x2d7e20a844b16bb))) (q (q (w 0x9dc567cacf0575 0x2cc02e86fa96c3 0x22c611e88b096c7 0xb2c162825b1191) (w 0x2a3e4418a8e9193 0x8525b2c4a10ae9 0xa7c11a4b6783f6 0x2dae578863096d3)) (q (w 0x2dbe0478b6d842a 0x19aa5b8c1fb04e2 0x1845404b738b1a 0x18404b82f696eb) (w 0xb4c16883f90f46 0x17cc05742f7859e 0x2de64ea83b896ef 0x2dee1e5802d0799)))) (q (q (q (w 0x2df631d86b30999 0x2ba54eca9d0bdd 0x24421189f593ea 0x2e0621785da96ff) (w 0x124c3d54b8384f2 0xb3c05380d916fe 0x1f41668b7b0f46 0x10142bc840907de)) (q (w 0x7ac37d4b858816 0x2e1e028805d02d6 0x1e8c5c4c2cf16fd 0x2e125c5cb8507f2) (w 0x2e165c587ab07f6 0x2b8a5c5c4211585 0x2e3611782290412 0x2e3e003876105f5))) (q (q (w 0x1b427b839500e5 0x2b8c060802902da 0x24c40eb8b8f059a 0x1ee439b8b8d04aa) (w 0x1ddc12083330672 0x1d7c37d83d1011e 0x144030805d010a 0x101420580b3015e)) (q (w 0xb4c1ed86870be6 0x2ba036c47705a2 0x7ec5b941d7811e 0xb4c1ed867f05aa) (w 0x1843af439585a2 0x2dca5c6c2410166 0x2e3c571822b03f2 0xb5405980610ebe))))) (q (q (q (q (w 0x17cc5c68aab0cfe 0xb4416983db0d0e 0xe543bb8aab07a2 0x2e243d1806d0f82) (w 0x1e9c202840b0666 0xff455583cc80db 0xe540dd87a2872b 0x1a1c2f9840b080a)) (q (w 0x1eac16882d307b6 0x1e8c1fe83cc96e7 0x1ddc0578085012e 0x17cc03687ab16e6) (w 0xb4c16883db0d0e 0x1b63d384050816 0xf7a5b9c9ef0f45 0x173a5c4c45f10a6))) (q (q (w 0xa7c42945cf8122 0x2a9c3af4b8f88a2 0x1ef427584f70f66 0x2e4635982d505a2) (w 0xf6a036cb8500d9 0x270a5c2c2d305a2 0x17cc0dd49c388a2 0x2b0a5c9cb850d0e)) (q (w 0x2e4c3d14ac3885e 0x233e4678214972b 0x173a5cbc26110c5 0x193c47e4b999106) (w 0x2b0e4418ac29737 0x31a5cec4af0f5d 0x257a5cfc2070412 0xb4c0fd82730d92)))) (q (q (q (w 0xb445c4495f85aa 0xdf41904b8985a6 0x5400582cc9743 0x8525d2c3891747) (w 0x15ec1f84a5394a6 0xb541678946974f 0x2eae0d081269753 0xb3c16980990771)) (q (w 0xb541688aa6975b 0x2e961c78ba4975f 0x29c2464c8c9045d 0xa2433480c503aa) (w 0x1ee439b88c904aa 0x232628b87bc8513 0x214a373c6e70d0d 0xb4c168891308a2))) (q (q (w 0x17a40fd883c9763 0x21455580af0eee 0xc4425182f5079e 0x2c4f2847107d6) (w 0x2dec21f80c70186 0x1e9c2bc83f9074e 0xa7c16687b91762 0x15ac58385b88947)) (q (w 0xb341fe843b16f6 0x20f425187aa907b 0x54c264813e8947 0x182404b88b31466) (w 0x9bc55a85bd02e2 0xae44a1859308fa 0x2174364868f056e 0x193c407863311be))))))) (q (q (q (q (q (q (w 0xed433d86711106 0x1edc39a82d305a2 0xa7c16a82cf0002 0x162c364400183f6) (w 0x16e42dec2d505a6 0x19c4319882904c2 0xb4c04b83b90cf6 0x27d239ac1fb059e)) (q (w 0x10443dbc2cf0122 0x2c1c063825f0b72 0x1e3403684a30f46 0x1efe11f87be8947) (w 0x25c2de86710771 0x16f60fd82cf05a6 0xe2c24b483d8f46 0x1e9c28b83fb03ee))) (q (q (w 0x1d7c0878b850f5e 0x18cc4158243042e 0x19ec33882c5058e 0x11041dd80ef08da) (w 0xb3c16983b30132 0x7de0fd835f0822 0x16240f684f50a51 0x1aaa1c5c2430586)) (q (w 0x2c1e10b89e58c66 0xb54167810f0962 0x232646485b68963 0x1d7c46484b10f5d) (w 0x16dc1af850b0716 0x212c057438b8b72 0x23264e587a68963 0xb44047838b07f2)))) (q (q (q (w 0x7dc3d181fb05a6 0x16dc3bb835f0016 0x97c12d87bf0b72 0x5dc0be825d04aa) (w 0xb3425180c70186 0x2092063c06d0f72 0x1ddc3d3808f0962 0x5de1688229118e)) (q (w 0x7de1f7837307e1 0x20943d3857907f2 0x23c05785e91056 0x1eac0bb823f0eee) (w 0x1e8a0bbc2d10876 0x2f438b81770f6e 0x1fc03e808100f6 0x1ee41af80150822))) (q (q (w 0xb2c0da88dc817b 0x5de3dc8737058a 0x3bc22088c71191 0x5dc3bb80c5011e) (w 0xd7c16982d10452 0x15e41fc83ee82ef 0xb4c16889ca836b 0xbdc0fb425b811e)) (q (w 0x1d7c12d87a70af2 0x5dc11f82430eee 0x16dc1af8015017a 0x20403d87b90b72) (w 0x11f205ec07f00fa 0x1eac38b829d10a2 0x5de224846908e2 0xfec3d180010f55))))) (q (q (q (q (w 0x15e40bb83ef036a 0x2a4439a87a28003 0x6000841104bb 0x16dc3d584b509ad) (w 0x10440bb83ef07f6 0x8b4120875f0b72 0x15d41ea80010eee 0x1102000c78d0af2)) (q (w 0x5dc1f781b507f6 0x15e403e80810822 0x1ddc12e87b9002a 0x20403d80010452) (w 0x543c6807f00fa 0xd7c2db40018f72 0x18b2000c0010b72 0x5de20882d305a2))) (q (q (w 0x97610a85f9019d 0x5dc3d5843b16e5 0x43d385b905a2 0xff45b94001817a) (w 0x18a410a40bd85a2 0x7ec13880990d92 0x1e8a0bbc2d505a6 0x20405e8b930d62)) (q (w 0x1b9425540bd80f6 0x142c29187af0b8e 0x11a400a843d0b76 0x1e9c1fd83ef0892) (w 0xb5416787b9017a 0x2f614f807d0102 0x171c378860301a9 0x97e3d5871708ae)))) (q (q (q (w 0x148c27883910aa1 0x73c01c86fb0f7a 0x1ddc11482410ebe 0xadc15c8271038e) (w 0x171c00a86f10c9e 0x1e9c3dc844908e2 0x8a4120875e85ef 0x5dc540877700c2)) (q (w 0x1e9c17b81b50f46 0x171a0bbc29f059e 0x97c0bb8451123e 0xb4414f80bd0f56) (w 0x20403d80b705a6 0xf7a05ec07f00fa 0x8fc3bb808f0962 0x1a0a0bbc2d305a2))) (q (q (w 0x5dc2c189131722 0x97e16982d108a2 0x20f217bc23f0451 0x1ac441e438b87fa) (w 0x158412f87ab0716 0x225212fc2f70eee 0x10fc548438b87f6 0x542de87a30947)) (q (w 0x15843dc83ef08e2 0x12c41fc883c8963 0x204062825f0f4e 0x1e3417b877700fa) (w 0x15842c58597017a 0x6000807b00fe 0x294a03fc5770b01 0x2f616782d30132)))))) (q (q (q (q (q (w 0xa7c15b8b990c8d 0x3141c587ab04bf 0x128c3d18579059e 0xfbc1f88373002a) (w 0x1f4040807b0f72 0x12c62bc825504c2 0x173c21185fb0cf5 0xfe43d587a30122)) (q (w 0x2dc16784b107f6 0x9845cd44b184c2 0xb4c16883db0d0e 0x1ac2258c4b10f4e) (w 0x108c05e44b587fa 0x128c238801489af 0x1eac26b87a3036a 0x96c3d385790716))) (q (q (w 0xa2c062877703f6 0x98412a84b10f1a 0x1ec040807d0002 0x603687b9018e) (w 0x7ec13f808f04b9 0x31e1ac83ce818b 0xe9c54883f915fd 0x31e06383cc84b7)) (q (w 0x2e1c0e382bb0f19 0x2e34030875f02d6 0x97605980511722 0x9721c5caff0799) (w 0x17cc3278683025e 0xb4416983db0d0e 0x1ddc555825b0f4e 0x1f0421480b7018a)))) (q (q (q (w 0x25e44e8425d8f56 0xf6c33f883904ba 0x96c3d382d105a6 0x10a406287771556) (w 0x96e05b87c10f56 0x9e43c68b9f05ed 0x1ddc555825b04c2 0x1f0421480b7018a)) (q (w 0x16344af425b8f56 0x4036825a84bb 0x19ac0fd877684b7 0x12c643382b68947) (w 0x1efc26bc2790f19 0x135a2dec2610f82 0x16f4166807b05ee 0x7e40fd82610eee))) (q (q (w 0xb4c2c686c90b4e 0x1b8433887c105aa 0x1eac5c5842111aa 0x412d87a30f82) (w 0x96e3dc8ba480f7 0x11242c68aa51141 0x135e0fd82d505a6 0x16f635a89830ce9)) (q (w 0x13dc2e3c75f175e 0x19aa2fcc2cf05a2 0x8fc25145fb83f6 0x1acc37688a10f1a) (w 0x163416a82d30d5e 0x1ddc26b878c8947 0x2ebc3af82410486 0x1e32251c4490946))))) (q (q (q (q (w 0x1ddc042875f0512 0x7ec1dc8baf1142 0x19ac44186b30dde 0xf5c33f86830d0a) (w 0xff424387a70f46 0x17e4251858907f6 0xb5416782d305a2 0x1dda144c4490b1a)) (q (w 0x17cc33581fb171a 0x1e9c1eb86870cfe 0xb5416982d107f6 0x13ac51085810b1a) (w 0x112414487b30aee 0x19fc4418a088513 0x1e9c3d184a387b6 0xb4c16883fb07fa))) (q (q (w 0x13dc2e387b289af 0xb4426b858914aa 0x15dc32a45f9859e 0x8fc4bb878c8c07) (w 0x124420880c50eee 0xa242fc84d7016e 0x139c03f40c584b6 0x1ec06287bc8513)) (q (w 0x600087c100da 0x1b616982d107bd 0x1e9c23587390e2d 0x19b4342880f00da) (w 0xb5416981fb0abe 0x157a03dc4490b1a 0x163416a82d303f6 0x2ea40878b06818b)))) (q (q (q (w 0x1c5c076849687bf 0x203c37d88430726 0x54427c86b7039e 0xb442628baf026e) (w 0xfba26bc7af029e 0x1ef22fcc3eb0096 0x18b65d787b309d6 0x184192865911be)) (q (w 0x1ef2336c2cf05a2 0x19b43af86e589ee 0xfec01c87aa8cdb 0x25c1ef403987aa) (w 0x1ebc01c877703f6 0xe9c1fc85f88073 0x4845ce43df8af2 0x3143bb4735820e))) (q (q (w 0x1cde2bc8580818b 0x1ef402881ef02cd 0x41c3af812f0df6 0x2ebc26685d1064a) (w 0x18cc46f80bf1166 0xee433d86710cee 0xfe43d587a3012e 0xb3c16982d107f6)) (q (w 0x1ddc2bc858105aa 0x1edc46b85c68f6f 0x19b42bc82cf05a2 0x15e41fd85808b8f) (w 0x1efe46b87768f6f 0x15e40528717121a 0x18c26986fa904b 0x11cc06e804f00a2)))))))) (q (q (q (q (q (q (q (w 0x20941fa84490812 0x1d7c0a284e10a6e 0x1cdc1fc87a30072 0x15bc18a8579059e) (w 0x1edc3de87ab0942 0x18e28b84bc809f 0x5645c581070f82 0x198c32d86191106)) (q (w 0x1e8c01c8061064a 0xb3c168873707f2 0x1ef42bc84df025e 0x5143af87b70f56) (w 0x1ecc18a804f09be 0x15e4000866d0b8e 0xb445c88a468073 0x20b41ed404f85a6))) (q (q (w 0x1ef206ec061064a 0x1e9a0a2c5770caa 0x5dc3c643f5972a 0x1ddc0fd8235053e) (w 0x160c40785f3171a 0x1144489804f0d0e 0xb441fa83fd0f56 0x5143d3857705a6)) (q (w 0x19f43d7404f8072 0x159c11581070242 0x2143de84f70b06 0x90416782d30772) (w 0x1a0c3598baf0ebe 0x19fc4418bad0eee 0x1eac1fe87a3170a 0x16e411186b0828b)))) (q (q (q (w 0x16042c485610aca 0x88425e41778876 0x171e224849089a7 0x1956002800d013d) (w 0x2b942b284b70b01 0x147417d466d90ae 0x20ac5c248258a2e 0x195e1d986570ce2)) (q (w 0x2d8a41ec05d0165 0x2e8424b489581da 0x1a0c2f980bf112a 0xb4c16883db0d0e) (w 0x44061846d059e 0x101432b87a30872 0x51400687b90822 0x2e8424c46578f56))) (q (q (w 0x1a0c2f980bf112a 0xb4c16883db0d0e 0x10240614895859e 0x30c5d084908187) (w 0x22541ed8683017e 0xb3c16982d10cae 0x1ecc0a287ab001a 0x5dc3d140c38f4e)) (q (w 0x13c06141459726 0x244a000c0010072 0x244a061c2d305a2 0xb445d786b50d0a) (w 0x7bc2a7440985a6 0xe1429786fb0f7a 0xb4419084c906fa 0x2e4432bc2d5059e))))) (q (q (q (q (w 0x30c34180bf0d66 0xe43d384090ebe 0x6000804f0f66 0xe62b0856b0bf1) (w 0x2692027ca690b75 0x4412d40c38c9e 0x10260088ba284b7 0x96a44ac5171641)) (q (w 0x102212dc3890f72 0x128425f44098f72 0x232623288e68f73 0x237623284690811) (w 0x10f43e0827f0179 0x244439c40bd8822 0x247e1a984989223 0xf2c4afc56b0b69))) (q (q (w 0x239a4bcc35306ae 0x272e4bc84090752 0x15e4523c6e50b01 0x7ec373806c94a7) (w 0x283c529824494d3 0xabc14f8a690f4e 0x91a529c449041e 0x90c3af885900b6)) (q (w 0x29a43d34247941e 0x23c1548449048e 0x3c407786fb0e2e 0x124424c8a530f1a) (w 0x1ec3e04247887a 0x10e405e87a280f7 0x2f403d8490817b 0x11d203dc1fb048e)))) (q (q (q (w 0x2f611f80ef141e 0x12643d384391729 0xcbc11f80bd141e 0x2e342c240bd8666) (w 0x2bc04280c70aca 0x1a1c2f98b930f46 0x17a45c6424780da 0x283c38b829d0cbe)) (q (w 0x1e3412387a708d6 0x1eca05ec449017a 0x1d7a123c4eb175e 0x283c2c082410c5a) (w 0x237c5c287a70af2 0x2441dd86711056 0x124420884390f46 0xb4c03d8777017a))) (q (q (w 0x7ec5b4407b859e 0x90c5b4878c817b 0x18b6337875e853b 0x119c32fc9110e2d) (w 0x19be22482d305a2 0x19bc204846d0cbd 0x1e9c22482d305a2 0x203c479465f91ba)) (q (w 0x1e3409b806d0d0e 0x1ddc120823f0ebe 0x112446e87a70cbe 0x13c403084d68cbf) (w 0x5144bb87c089af 0x1e3426b87b70f4e 0x516120823f0ebe 0x1bec047805b1391)))))) (q (q (q (q (q (w 0x1d7c122813701e2 0x1f0226bc77703f6 0x976208843b04ba 0x25c4e787b70f4d) (w 0x90c3c6825d0f46 0x9763bb82d109ae 0x1d7c5d788e1128d 0x97427884f70f5e)) (q (w 0x125c20881450eee 0xb54167865f0922 0x1ec3de86030f66 0x283c5c287a680f7) (w 0x1d7c5d786b50d0a 0x1ecc03d858909ee 0x28b203dc7bd0c06 0x26643d1414584f2))) (q (q (w 0xb3c16884110866 0xc8c561865a84bb 0xb44167807b06fa 0xe5406244d780c2) (w 0x260c26b87a30752 0x97416782d10646 0x31603d837d00c2 0xc8a12ec3ad0bf1)) (q (w 0x9743d383db105a 0xb4c1688061018a 0x31603d837d059e 0x31412ec25b0f79) (w 0x2b0c35740c580f6 0x1ecc21987a3175e 0x15842b28577081e 0x1ec12e80c50002)))) (q (q (q (w 0xe5621a825c818b 0x103c4e583ad07e9 0xe5412e83390b2a 0x3143e0807b0002) (w 0x1c5c1548b88818b 0xdbc3d3840908ce 0x31603d80c511ba 0x976120866f0eed)) (q (w 0xe560628a470ebd 0x263a26bc4ef0b0d 0x1e8c3bb865f8b1a 0x10d421982410f82) (w 0x96c27b840f0b12 0x1d7c03d80010f7a 0xe542b28561018a 0x97437285888003))) (q (q (w 0x1e9c000836f0812 0x3143af83950af2 0xe3c3de400180f6 0xfd2000c07b0002) (w 0x600083fb07fa 0x1ee2b3857d0451 0x31625f83c70455 0x235c2bb86570f65)) (q (w 0x1e345c3882084b7 0x274c0978451171e 0x96c3bb82d105a6 0x1a0c05f86b31722) (w 0xa7400087ab170a 0x203c12d877703f6 0x2e4435980bf0d0e 0x43d58b850d06))))) (q (q (q (q (w 0x2e1434180bf0c5a 0x97611f858284b7 0x1e9c2cd8a810f45 0x43d582cf04b6) (w 0x20c123400180c2 0xb3c16880610002 0x2eb43df40018f7a 0x166c3d3408389ee)) (q (w 0x43af84f704b6 0x17cc2f242478f7a 0x91c3d180830cf6 0x1ef412d87a70af2) (w 0x13dc3df80010ebe 0x1e9c2bc80010ebe 0x5b214ec7bd04b6 0xb5416782410e6a))) (q (q (w 0x20c33b86a709ee 0x17437d81ef00a2 0x4bc481878c872b 0x41c0b681670486) (w 0xe543bb81fb1166 0x14402e86fb03de 0x19ec4078633053a 0x13dc12387a30106)) (q (w 0x1e9c2bc80010ebe 0x2ba000c7bd04b6 0x14ec2a44083810a 0x96e18c83ea848f) (w 0x12ea14ec3ad07dd 0x19aa1cac4bf1756 0x10ec1e542118422 0x1026199847287eb)))) (q (q (q (w 0x8da1e3c3c7097d 0x5434b447390aa 0x18b63e780110016 0x89a0dbc1b70a7d) (w 0x22b232bc121040e 0x54c192466f83aa 0x22da372ca6d060a 0x160238bc2a5054e)) (q (w 0x165c4a5473587fa 0xbe41ac85b5116a 0x12ec25e81bd005e 0x1284511851709b2) (w 0x1e8e27585770e6a 0x6743d7c02f024d 0x15a43d9c4bd0976 0x1efe28b88b50b6a))) (q (q (w 0x1f06210858d14ad 0x2322416c4211151 0x8d2456c435075a 0x2326415882f10aa) (w 0x1c36401800b0e19 0x23762c6827f11fd 0x238614f845111dd 0x18f440786850de2)) (q (w 0x1d2c182891a91e7 0xf6a47fc0f90aee 0x18f439d8685073a 0x1d0c481830507fa) (w 0x3e42bb88ff0e96 0xe7433e48ff81f6 0x244643f83dc8cfb 0x114448dc30514da))))))) (q (q (q (q (q (q (w 0x20ac34689c29297 0x2b324c7c4511032 0x10a458549998c2a 0x1bc24e9c58d1397) (w 0x246c3a540c38186 0x2ba516c0f909de 0x13dc3a94a479622 0x3e418284cc94a7)) (q (w 0xb942574a6981fa 0x1ea604e87a8954b 0x2b6a555ca991589 0x9845234ac38c32) (w 0x2b6e28584ac959b 0x8aa44bc89707b1 0x14a42db4aff8ae6 0xc143444529887a))) (q (q (w 0x1cec162839d052a 0x1cfc3a583fd091a 0x15e42bb8589117e 0xa2c12e823f0ac2) (w 0x1cfa344c0fb01f2 0x283c2c4858311fe 0x3ec07c890491ff 0x23fc120872901ee)) (q (w 0x1ca403086890e62 0x1a2439888ff0482 0x20bc07d89028d13 0x3e403081590c1e) (w 0x271430748ff81ee 0x3e40308159120b 0x282a583c0f701f6 0xe74257873b05be)))) (q (q (q (w 0x1ad440e868507b6 0x1cfc53683050d5e 0x13bc50787470e96 0x2c1c394824109ea) (w 0x3f407b80f90d12 0x15dc4a5874a8d13 0x11445164a0b81f2 0xffa505ca0b0b06)) (q (w 0x16242b18567018a 0x1d1c27a81210b06 0x1d0c12083d51416 0x294c2c140c58d12) (w 0x904062873f0af2 0x1a264b983d8818b 0x1144182891114d1 0x15e42bb873f0e96))) (q (q (w 0x266431d47478b06 0x48c4df491180c2 0x314583872892e7 0x5542788752818b) (w 0x90447f87289333 0xbe247fc23f0e62 0x283c3a14a0b86b6 0x294c4cc8728945b)) (q (w 0x265e04289969333 0x15e41ea89990b05 0x23fe47f8a2d11fe 0x2666335867f07b5) (w 0xff439d858d073a 0x1d5c07e80fb0b12 0x28843a58305018a 0x31647f873f0ea6))))) (q (q (q (q (w 0x29a43948ac30d6d 0x28843a580c509ee 0x31647f873f0ea6 0x9043948911046d) (w 0x31607d80f9018a 0x3e607d80f9046d 0x1d2c53486b7101e 0x23fc39f875309d6)) (q (w 0x163422885c281fb 0x1cee47980f88e53 0x3143a1823f0e8d 0x1cec39840fd81fa) (w 0x1cfc062874301fa 0x217440b40c591fe 0x1cc61c2848281fb 0x195e11e82830cad))) (q (q (w 0x136c39dc37513b9 0x1d0e04782168e7f 0x31439688cb01ee 0x98446d40c581f6) (w 0x3e4062863681ef 0x3e61e18b44818b 0x244a07dc36f0931 0x1cb656f83610aaa)) (q (w 0x2823a3c4f70b35 0xdc42a040a189ee 0xbe23a5c5490aa2 0x10f40274753805e) (w 0xe9c1fb86b0809f 0x127e16a849e8eaf 0x1942320c2d50c81 0xe9c0da42d585aa)))) (q (q (q (w 0xc62bb8030836b 0x2d92328c35512f1 0x10dc36a48178aee 0x1a8e21586a28dab) (w 0x4621d7c00d075d 0xcbc22241198eaa 0x13742b184e0888b 0x13861d58b1e89bb)) (q (w 0x1efa0bbc3fd02ed 0x12744a347bf89e2 0x3140468ab091e7 0x7ec407823691ff) (w 0x7ec4824911826e 0xc742574905826e 0x24460ac89110d56 0x127409b84cd120a))) (q (q (w 0x24442664913821e 0x1b22488c49d026e 0x45410b46418c82 0x4e40298158928f) (w 0x4e627b858280a7 0x1d7404880611465 0x13c43c8896109ee 0x1b9425749798822)) (q (w 0x19dc46f80bf0d4e 0x12741ce89910ce2 0x1754102855e945b 0x162c49885cd034a) (w 0x24ac2da85bb0d72 0x444085850b0a2a 0x12ac1a483610612 0x1a9c55b8675095e)))))) (q (q (q (q (w 0x265433b88d5017e 0x1e343cd879d0e66 0x816062849d0b3a 0x2b1418185310991) (w 0x1acc25784ab0216 0x12742ce878d0d4e 0x17342f7897c8b9b 0x81420d842d0122)) (q (w 0x1d743c8896112f2 0x1e5c275879909ee 0xd6c2dd420589e2 0x27411182fb0b9b) (w 0x1e5425a83f50876 0xe9c46383f902aa 0xdf419346b98f26 0x1ad422489830922))) (q (q (w 0xc1409b8a6d0bbe 0x25e61fe843b00c2 0x25e43ca84511041 0x81435c83050f2e) (w 0x184275879909e2 0x2aca102c4f70eba 0x24c458d843f086e 0x4bc26e85390a6e)) (q (w 0x15dc417882b08e6 0x2cc3cc82ff0bd2 0x1ccc03085df1042 0x5dc3ca84510f3a) (w 0x1ae6102859b0f26 0x11ce417882b08e5 0x1e5a35cc6b90eb9 0x5b4097812114da)))) (q (q (q (w 0x14bc206497982d6 0x12745a98327081b 0x19404d87610f2e 0x1be40f7897900a2) (w 0x17cc05f86b3107a 0xc141ee86870d06 0x90446b85770f32 0x1e543c984510d72)) (q (w 0x19610281770b36 0x220c51885171289 0xc141ce83db0cfe 0x15dc2bc87990f26) (w 0x24410288d70ac6 0x2c20bbc0650f22 0x1ae60308305129a 0xe740bb875d0122))) (q (w 0x1e8a3b0c0650f22 0x20ac51883db05fe 0x2c42f585e91106 0x15dc2c083ff00c2) (w 0xf541ce87610f32 0x1e44048879d0e66 0x8140bb875d00ca 0xec3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,14942159955973048942596),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(15,7674638256168252850309),(16,20828717869472982687118714755260691850276870693004),(19,125355601207437),(24,1071984270166999137),(28,1130525566757953671),(39,9335065929974206136480),(41,1333122117302255623),(43,153937332477957),(49,9335137996365948010660),(50,9335137985918104150080),(51,108313439215748),(52,3579091739247529984008),(54,188022797295683),(55,1711436585126035516),(58,1441187618913361937),(61,1112508417590075540),(63,15571149016),(65,2293909),(80,135256105033897),(94,20804280373),(95,3481929),(97,210564865859646),(98,35),(99,972894631594926228),(102,10478165009568131923988),(107,6174711870),(110,391858252256149545),(123,139102985756733),(124,8707903660213745164501),(125,8302039256846978113696),(126,227057540513823),(139,10773348923201055662084),(140,8855306451275885043728),(147,810742502202318980),(148,70729281719430106718658705),(149,990910679573217349),(150,1026919682631049348),(156,135256104960169),(159,10847144907794660253702),(162,68725181661249),(164,23689592840),(165,126455112851590),(166,126455515504774),(168,3800484181232660586504),(170,1026920227353051177),(177,2695449),(184,14499618255385133416482),(187,9335137974372493762624),(195,131957436063918),(205,76473192157747075364536482),(207,102266662445202),(209,9335178533160573698252),(218,122060220833942),(219,131957436039345),(221,2293845),(223,1860047126156468294),(230,14020088513050138124341),(235,2293813),(237,8633945523490613641361),(242,210013231210558),(243,8892384591956164354210),(251,9076770979996205965462),(258,9335137996913220427840),(261,12081062043),(262,138555311210682),(264,126035018141776923609833493),(291,8892393620597305114799),(296,126035017979635242799349786),(299,68725986828348),(301,609136020754362200886062203014),(302,135255501054133),(303,436895897663053884),(324,15504023768),(334,9076798003793396162710),(341,8633945526239057166495),(358,80273342496835),(362,216060880781411),(363,887298196832829572),(364,896305396087570564),(365,950348591616016516),(366,124804368744580),(369,1603350193599430733),(375,11953940565911115702276),(379,869298094323679380),(380,116561924366468),(381,125358017388676),(382,125358554259588),(391,15053002578593220976646),(395,1585335794821480533),(396,126457663250566),(406,15053020595190753755202),(408,923326993851793540),(411,932334193106534532),(414,986377388634980484),(416,119860593524899),(433,1612345298024800335),(434,26391030841352),(435,13209454080476299665487),(453,76170591758970140204089492),(458,70126147164355531113824388),(459,20804059167),(471,1035946675980648595),(472,981902380739747986),(483,70126147164367078200475797),(495,122060220833927),(502,999917878962077846),(505,18791178281),(506,9335065929974743187652),(516,1008928925903593630),(518,1085495065357181009),(521,193520556793941),(545,138553499295956),(546,138553499295951),(547,193520556818449),(569,227055460081702),(575,1585320401323090000),(591,222108194734179),(593,562997787882045510),(596,76473671809121789301661864),(600,35738289143858),(602,1139534415078768788),(604,626473226339342499452137414834),(616,131407277514886),(617,71335183677961894706487477),(618,8389402689),(619,1108012516423172265),(622,1071984270166769830),(624,1026939476591943827),(649,1639370194458083372),(650,1639378441399271468),(653,8892375604550803300525),(659,229254349103186),(660,626473226597592433227891966124),(661,1135039063399170220),(662,1135037413527748780),(666,103366442524835),(671,131957436039342),(672,131407076245678),(687,1927607717301207090),(711,1711436584052072507),(712,9261373529272213880982),(716,9076816018191838306482),(717,15571017941),(724,2548009),(728,3800484180132679155720),(734,197367035363369),(739,1013430876934635615),(741,8892199942722308792465),(742,1139531665762721980),(743,186923486978116),(744,180326417072145),(745,3449113),(746,14352044302795457003554),(747,15089733908562725355524),(748,1603340847750471748),(749,68725651284028),(750,108210667235642776568184879),(751,56631157776425),(752,563000536660975669),(753,27716468774),(754,153937332576264),(755,2550390792),(758,21542109192),(760,3514649),(761,3547417),(762,3318043),(763,3416349),(764,9076798002144061571207),(765,1878068121400131637),(766,3383583),(768,3514655),(769,16175128792),(771,3252517),(774,3350823),(777,14610298719827390726178),(778,3481897),(780,3547433),(781,12433582936723997425730),(782,14942340130748496445506),(783,14610298737421724516418),(784,14905446625006743552034),(785,15089914065743839068194),(789,2531609),(790,981901280825409620),(793,3547445),(794,2398355985748044693540),(796,3137847),(799,2547720),(800,124836643967869845626306610),(801,80273342496875),(807,3547457),(808,1139529467276435661),(809,3318085),(810,12080816263),(811,1031430430090764457),(814,1333122117302255624),(815,8389304373),(816,235850613440520),(818,756685010740740136),(819,12950091770787864870978),(820,8633945525140149616802),(821,1878068121400131634),(822,626466879183601100468080238740),(823,8633945523490613698722),(825,828761849185280148),(826,180324605132841),(828,14647012050793696116740),(830,463926292795531300),(832,3449175),(834,3514711),(836,423386199231971366),(837,1026900988382969956),(842,3514721),(843,954843394345042004),(845,864771401797632064),(846,1134987379439861884),(847,131951194325124),(849,1878069770868924493),(850,3449189),(851,3481957),(854,3449191),(856,9335065929974743187604),(857,3481959),(860,463918595878232084),(863,274854729019115366590001463342),(864,4612235508165166727176),(865,56629211242504),(866,1837529677708247086),(867,127008962707640),(868,1860053722890649650),(869,963850593599782998),(870,1035908187637710950),(871,1008886589873487968),(872,810728206269186100),(873,9335106449725394895010),(874,1139543211574493397),(875,107605761626495690282967060),(877,35738289045524),(878,15385039458423552778281),(882,886464203846024866999950450725),(883,23018848306),(889,25703202866),(894,626470506108633892545824719017),(898,130307430326404),(902,131956026753228),(907,262470492037476332793527369762),(915,2810165),(916,1720443784515035223),(918,115465403821309382422569039),(919,76473413554725100480798868),(920,193520556802065),(922,135255501316309),(923,15571026135),(924,20804182047),(925,131406002446470),(927,609136625549358436973200851078),(929,169328347856932),(931,132505581297833),(932,2941239),(933,8892393620598848618670),(936,828761848245551251),(937,116561924366501),(939,1139534415213011092),(944,9335137974372493090880),(956,484578873986762150476164635482004518109218),(967,1035926876180766772),(978,119998505593084561080991748),(980,7859141737249454235781),(982,8892344075504718643407),(983,887308094182588581),(984,51682885673022),(985,71335183677961894706446504),(986,193528878342238),(987,15571099863),(988,1044962122512498852),(989,990909030103941189),(991,9335137994716076212392),(992,563010433071169621),(993,8412562077158187901096),(1029,175926223011871),(1030,1540287703718486098),(1031,3547447),(1032,2892057),(1033,436900847075622920),(1034,210015110283326),(1035,1126026915805282482),(1036,188022797295701),(1037,210013029818430),(1038,3416421),(1039,154487692648518),(1040,51682885550088),(1041,436896997308620808),(1042,1139543212782297220),(1043,1387155418501259314),(1044,169330495422517),(1045,3383639),(1046,15385147560759206117436),(1047,3383607),(1048,2547993),(1049,4161183764),(1050,5704761397),(1051,68725986607135),(1052,3416445),(1053,3121505),(1054,2293777),(1055,4612235516962065334364),(1056,4612235513113774637133),(1057,170428664692767),(1058,421967749281312230811522458248172875595780),(1059,5132029054578151165235470724776096),(1060,102265185853589),(1061,2810137),(1062,154487692648530),(1063,51682885648401),(1064,23690199102),(1065,23019110462),(1066,188022797295667),(1067,9335115471769868869780),(1068,20804255797),(1069,1531274456680013844),(1070,3383679),(1071,3137917),(1072,51682885648446),(1073,169328817643570),(1074,169330361245749),(1075,21542453298),(1076,1067452076055625780),(1077,64382642513860942950875268),(1078,139104798736604),(1079,1612349146651205702),(1080,2810197),(1081,209461327659056),(1082,436900846740570182),(1083,3137889),(1084,1026919676791791668),(1085,549490835948290108),(1086,3121461),(1087,2941271),(1088,2548021),(1089,3416405),(1090,1589821251701587988),(1091,1049444273005002792),(1092,9335137996365948010692),(1093,68725987065909),(1094,623994626362167588914137006252),(1095,210015110414430),(1096,3121493),(1097,25692699239112873404039188),(1098,1139543212245352635),(1099,1720563081526624343),(1100,3579082728199984545812),(1101,210015110414398),(1102,6863004042621361627236),(1103,210014908956737),(1104,210015110283329),(1105,3137857),(1106,210560839303216),(1107,2629943),(1108,15385147558010427047996),(1109,1112492474403037332),(1110,1139534415481462938),(1111,21475369008),(1112,8892199941622327484576),(1113,169330495365156),(1114,1139543212245614780),(1115,2150158270771006118241827568320546),(1116,14497276088),(1117,959370087072440467),(1118,35738154827784),(1119,1139548159443738805),(1120,139104998891581),(1121,14094852755069543694398),(1122,1603336997244919844),(1123,14430150840),(1124,227055460081726),(1125,3416373),(1126,1139543211641512124),(1127,1535760461839351828),(1128,2924885),(1129,30528992889958886600376340),(1130,3514709),(1131,135255500955817),(1132,72846340790327503502999688),(1133,139102986403949),(1134,208915598680117),(1135,3383655),(1136,1720563080654151745),(1137,9335137999664684245200),(1138,210013029646387),(1139,9335052421375286984858),(1140,9335065933273479381197),(1141,15384967400829514850324),(1142,27716730945),(1143,1720563080452825150),(1144,1387155418031472676),(1145,13134545706772720951337),(1146,35738154844198),(1147,68727664812085),(1148,68725986730034),(1149,8389402677),(1150,21475369020),(1151,222655533981702),(1152,208915598639164),(1153,170428664791078),(1154,163284389371945),(1155,226503757905980),(1156,1540401502702059558),(1157,563000535318773820),(1158,5704687647),(1159,2629929),(1160,108209781791927237704228900),(1161,1612345298225897513),(1162,1387154318989631508),(1163,1878091758349754388),(1164,2251609940124593083105291987853375),(1165,463926293265309734),(1166,3137879),(1167,8302025743848334467232),(1168,3449161),(1169,74357498236005667501834374),(1170,3800466180030908203016),(1171,549490835746865190),(1172,231452566929449),(1173,2150145892881844370974053398265860),(1174,17614360195764927671581866039235985412),(1175,623994323983129723818510745796),(1176,9335106447525834768546),(1177,4612235510914550038588),(1178,4612235510914415722556),(1179,169328817643556),(1180,864777995578507317),(1181,154485746286640),(1182,2293801),(1183,9335097462319832735908),(1184,170430946590758),(1185,170428463489062),(1187,11363649242107861958661),(1188,549492487162134590),(1189,463926293466636326),(1190,154487222845510),(1191,138551351550127),(1192,15436906723),(1193,188572754493532),(1194,8560320698775009263749),(1195,1531278304836354068),(1196,9335160511064878760114),(1197,1531277205324841013),(1198,13134568224770857803817),(1199,139104060408019),(1200,1026926273861558336),(1201,1540282755446382662),(1202,2398355985748044693524),(1203,127557778972856),(1204,101716705206406),(1205,4612235516959917588540),(1206,169337474949173),(1207,180325276237865),(1208,3375145),(1209,9335097462319832539309),(1210,10920927384338228887560),(1211,8389361729),(1213,2695176),(1214,18790817812),(1215,193522435891294),(1216,226507784724574),(1217,3514697),(1218,2695465),(1219,15571148984),(1220,9076811516241478590614),(1221,6308765744),(1222,1531279404817883156),(1223,6510272597),(1224,1531279404817883218),(1225,21476286529),(1226,186923755470933),(1227,4706086072895540253909463344054357),(1228,4501446954582872211506),(1229,27917451272),(1230,11275468809),(1231,596759038729728524000859619472),(1232,4161060872),(1233,99140809611029589585870916),(1234,175930249584702),(1235,436899746759098436),(1236,1531305793096949828),(1237,810727104274112564),(1238,16107503625),(1239,70730683680981960566825122),(1240,187472437223460),(1241,1711498158918287452),(1242,963862685744357416),(1243,436895898468384788),(1244,810740302507319336),(1245,196267523735560),(1246,154487894016080),(1247,9335097462319832473764),(1248,841869352861222924863956205588),(1249,193520556761173),(1250,27716370470),(1251,18858000422),(1252,27490340995080),(1253,563017030140936257),(1254,2793753),(1255,47834460635156),(1256,391858252256002086),(1257,68725987065921),(1258,2793492),(1259,50583239802900),(1260,436899747497435206),(1261,18790916104),(1262,117661570228358),(1263,238718270457413640),(1264,95668787273862),(1265,109413085282471),(1266,2924853),(1267,21542453286),(1268,2547732),(1269,8560320698774472663204),(1270,1044961022799618212),(1271,5839167558),(1272,53332018856004),(1273,1720443782971269151),(1274,50583239688212),(1275,562996688168910868),(1276,37783433282890147018801172),(1277,131957435981998),(1278,421967749342159459622477478531063248732164),(1279,19931496456),(1280,8523404687681584226503),(1281,162730942472230),(1282,1139540463198052540),(1283,463906498968625160),(1284,186925366042709),(1285,130306356584580),(1286,9335083944371574735029),(1287,15101255864),(1288,1139511872942645421),(1289,23018504200),(1290,18791702536),(1291,1531292598487629844),(1292,22884286472),(1293,197370525368382),(1294,4501501001627027021886),(1295,135255031455928),(1296,16175128760),(1297,127008962560166),(1298,46734747664392),(1299,74357239914028594649227462),(1300,9076811514592278274246),(1301,74357239909522245437104278),(1302,31133566511758590756814889),(1303,423388948346871828),(1304,102767107247278954608328724),(1305,414377899525832712),(1306,70729281737446154495582353),(1307,274853821881965740856030101538),(1308,108211478892378172974219302),(1309,188570942341128),(1310,187472571678790),(1311,463921344993206292),(1312,12581242475300793319484),(1313,454910296172298248),(1314,1535786853340037188),(1315,35738289143828),(1316,596757828217290738655873466527),(1317,102767107193236858792738836),(1318,8892344075504450134176),(1319,8302007728900270194847),(1320,8892344072205848141984),(1322,132506655064248),(1323,549499634189058140),(1324,50583239688200),(1325,1139548160853319868),(1326,1035945576267300947),(1327,131955757473863),(1328,228706606759998),(1329,1535796200598241372),(1330,1022420481855627428),(1331,1022418282630906004),(1333,1612349146651205670),(1334,1612345298226176038),(1335,2924825),(1336,579423947584183263095757750431),(1337,1531292598487629877),(1338,9076870068535266418886),(1339,1135033556780195901),(1340,8892199939423304261792),(1341,1130533264211607716),(1342,9335115476717939490980),(1343,1135032458745126981),(1344,53332018757640),(1345,1032498819066746063026261762116),(1346,1080994217999302821),(1347,76473671863186975331123381),(1348,76472970796818191319736488),(1349,1612349146651205673),(1350,53332488618025),(1351,229253879316548),(1352,120960709206164),(1353,38884482953724090928020864300525830295),(1354,563003286044246078),(1355,53332421550142),(1356,23623114843),(1357,20804255763),(1358,154486081880105),(1359,20804427838),(1360,50583239639060),(1361,139102986404027),(1362,1603336999258464292),(1363,1612345298024710185),(1364,1612345298226036777),(1365,871547268379142867151990833196),(1366,162730942472228),(1367,8117540287063797440645),(1369,981897982156210240),(1370,210027525054511),(1371,1477236208819634217),(1372,18790817799),(1373,3137817),(1374,1585335794821406800),(1375,208915598762076),(1376,210014908588079),(1378,37480722203628425615786028),(1379,37480722203628425615786033),(1380,262462633281657466569179283472),(1381,20804149295),(1382,103908211408916),(1383,114859759342597481028878381),(1384,9335178524913900683425),(1385,1603340847884836932),(1386,119687567288490562035482690),(1387,2150158270771006118228631750754308),(1388,25636462686),(1389,1603411766250586148),(1390,13134536697925876686916),(1391,1720568579890094159),(1392,175930249584699),(1393,108312969494662),(1394,9335065929974743072916),(1395,1139548160853319900),(1396,193520556802079),(1397,8634103167071704154212),(1398,940944446718709452741915803692),(1399,1396143375027314697),(1400,3514388),(1401,76170185763930494244798588),(1402,1720568578346590287),(1403,114852565098902885035974693),(1404,1783486482179801134),(1405,195720251220036),(1406,210014103388219),(1407,950360688592978068),(1408,269902968788186869195566759980),(1409,122105418783587037975224354),(1410,981902380337037398),(1412,2398355979150169522184),(1414,436900847076171858),(1415,238048629997628),(1417,995342251456626696),(1418,1134999471584419880),(1419,154486752968712),(1420,53330877489160),(1422,8412688192243149996164),(1425,188024743510103),(1426,1265534037829910536),(1427,626473226634512921529914081442),(1428,74357129233564152391516306),(1429,1603411766384828484),(1430,609136020532996765652402487430),(1431,64683730018394713165889576),(1432,4612122919274464075836),(1433,8634103167071704154309),(1434,579424855201029313284707827860),(1435,197366498344998),(1436,14942340134597927993410),(1437,14610298741271156064322),(1438,68915560935102388437680260),(1439,1855536379099578448),(1440,1062977070912282788),(1441,135256105328824),(1442,129757876101316),(1443,9076770979996407218326),(1444,7859128219301800099880),(1445,188023401332823),(1446,130857387728993),(1447,15504023736),(1448,37480722203628425615786021),(1449,4058747620860099223622),(1450,1139543212245614776),(1451,1544791303614152742),(1452,32644723813297375276466196),(1453,1603340847884836900),(1454,436900847076204631),(1455,68725987041367),(1456,14020966716625669070893),(1459,169328817643540),(1461,2531348),(1462,32988906012692),(1463,4026966066),(1464,532533),(1466,53332018757673),(1467,3547156),(1468,46734747664404),(1469,990910679573217413),(1470,1400676115538296870),(1471,6510256196),(1472,68725181521980),(1473,8389304385),(1479,188572754436161),(1483,169337474687026),(1491,8523368657784919343254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678450,get4 s2678450 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678450 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c2b4822114b5 0x18454082df0976 0x160c3ca81550a2e 0x1d843c985790f6e) (w 0x1943c881770eba 0xd643a94065840a 0x12ec102c4bd02ef 0x12ba3b0c51716aa)) (q (w 0x20623d1c21713ca 0x8ca425c0af1096 0x132a119c2490496 0xc14264424b9282) (w 0x25063f98aea8993 0x251628f828f0b75 0x21aa4bcc30507b5 0xaa4477486b813a))) (q (q (w 0x64428a49e588be 0x294e2ac84af0956 0x440058015002d 0x3ec2494a698e16) (w 0x2ac61fb83f481f7 0xad2561c2770b4d 0x219e14f81fb10ce 0x31422c845d116d)) (q (w 0x12041a3847c95d7 0x28de0628a36868f 0x1de2496c0c51259 0x3144954779818a) (w 0x175e06285d69257 0xa33cc0c50cf1 0x3143104003818a 0x188e06286228c43)))) (q (q (q (w 0x1752309c0c50c25 0x3140b845d5818a 0x1e9606287a482e3 0x2c0a45bc0c5116d) (w 0x3145644b03818a 0x2b5e0628ad69593 0x1c5a4fec0c513f9 0xdf42a840c5818a)) (q (w 0x2c1e1bf88b68e2f 0xa8c22b88e512c9 0xc305813e9617 0x11f406480d48c17) (w 0x193434a86450bfa 0x2c2c1518457056e 0x17f600186208193 0x2c2e3eb810f0ec9))) (q (q (w 0x1bc2588c5410a95 0xa8c0648b0f961e 0x2c00886ce8193 0xcb258dc7e9002a) (w 0xa5c5814b1f8bae 0x132a590c2b70576 0x203c46f82370ab6 0xd661ac85cc96c7)) (q (w 0x16dc2dd85950881 0x2d9608782168b9b 0x5925b4c6a711e5 0x26ba011c16b0046) (w 0x26ec25549af8202 0x5cc0be82909377 0x113c225861e96e7 0x2e1e453880a970b))))) (q (q (q (q (w 0x2c7a413c271104d 0x55458d4b8985c2 0x2e3627588029717 0xa5433d880f10b1) (w 0x140c28485b69723 0x2e563a984bc9727 0x141c28183350976 0x2e6e09784da9733)) (q (w 0x13625cec1ed1005 0x14145cfc4db009a 0x4dc4a14ba18a0e 0x2e9651b85c49747) (w 0xcd428281f1133d 0x2d24cfc5030676 0x2eae04b8ba980ba 0x26825d6c1370471))) (q (q (w 0x116c51b4baf826e 0x1fa222dc5c5102a 0xff45cc4bb1941e 0x1ebc11f8589133e) (w 0x5e427884bb097a 0x1fcc40185070a06 0xf7c1d3825a933f 0x24140ab4bb38af2)) (q (w 0x1e1c0abc137021e 0x1dbc4cf81c7047e 0x183c46f8912920b 0x2ab44cf876f1227) (w 0x1dbc4cf81c7021e 0x12945078b8a976b 0xcd419d833f160a 0x2e2c5da87869717)))) (q (q (q (w 0x2416482899f0ede 0x11cc11c85c114d5 0x56c307882f11be 0x7c4534813700b6) (w 0xcec19a81c71006 0x24144cf876f067e 0x267e2f881d6920b 0x1622482cb9d1209)) (q (w 0x2e343fd4a6992d2 0xfec5344b8b920a 0x2e8401889dd0fd2 0x14145c584db09b2) (w 0x1fec2bb85070676 0x188c3624905920a 0x29a608384bc8d8b 0x2e2e28185090b69))) (q (q (w 0x1ebe25e87af0975 0xc43f483930a8d 0x7d428385030a0a 0x5fc0bc890503e6) (w 0x262e228898a973b 0x2ed62288b8f07b9 0x5e40fa84eb1739 0x200a0bcc17f120a)) (q (w 0x1414018817909da 0x12f20fac7e90a0e 0x60c0bf87f3113a 0xf6a0bfc5070a06) (w 0xfec4ee4183953e 0x13640b08587113b 0x15dc27784db1742 0x5e4283833b0a0a)))))) (q (q (q (q (q (w 0xe9c558416183ea 0x10ec1d38b7a82f3 0x18240c7817083eb 0x2ac60d888b68677) (w 0x5fc17289a31005 0x203c05f88590f0e 0xa7c1ed86870d06 0x1f3c3ee839d060a)) (q (w 0x140c28283fd07f6 0x5843fd89050f3a 0x1c2c0f7880282ff 0x192449082e50ba2) (w 0x1e7414f81c70572 0x2e643f949a3920a 0x5fc3e787e91346 0xfe44c587dc9347))) (q (q (w 0x71c0bf87e91346 0x201a0bfc9050f3a 0x9c4433498b9716 0x24143ce81c70f0e) (w 0x219c120858890cf 0x10842f0417f82fe 0xa7c0308b088bc3 0x1fec3ce81c7026e)) (q (w 0x586482876f02c2 0x582433c4511249 0xb94479417f82fe 0x24161828a3891e7) (w 0x249620884211315 0x28ca303c6070c25 0x5540308787012e 0x249649287f305ca)))) (q (q (q (w 0x5844c5c4f71005 0x159c113416182fe 0x20ac46f890482ff 0x268e04b88ea920b) (w 0x14140b085491005 0x17a40574a398a06 0x1bac3408b4a9717 0x27ba394c4510e52)) (q (w 0x1bcc2e449ef860a 0x114414f8b8f10aa 0x259604789649697 0x249a5ccc30510e9) (w 0x2e3c5da8855098e 0x249e14f8b4b08a2 0x2e7614f81fb0c69 0x86431885f112f9))) (q (q (w 0x1fcc087808f1743 0x28e427784e70ede 0x15d40fc8b6c976f 0x142423b8441077e) (w 0x23c283833f066a 0x2e444ca43bf8b0a 0xff424687cf0592 0x9840b083bf0fd2)) (q (w 0x161414587870822 0x142428185b51726 0x17ac48b84c0877f 0x11dc22080b50786) (w 0x141c281833f066a 0xb245c8885a866b 0xfec24687cf0fba 0x18419a87e907fa))))) (q (q (q (q (w 0xefc3f984f50ede 0x28e40b08585011e 0x140c2da841104c2 0x2e4c14587870a12) (w 0xcfe4c58a38866b 0x4dc10989050c51 0x114419f876f021e 0x235442d433f83f6)) (q (w 0x1f3c04c82150c62 0x104419f87e90876 0x16d41308bb70ff6 0x15e43ee85090a06) (w 0xa2c3c3833503f6 0x13c440143359726 0x1fca1dfca39067f 0x28e219ac3bf066a))) (q (q (w 0x18443343bf971a 0x13dc2a6876f06fa 0x58428185051006 0x207447945079472) (w 0x2adc0aa865b0f0e 0x13dc2a6876f06fa 0x1f741fc87cf1006 0x140c28285850a0e)) (q (w 0x1fec2528a3902c2 0x10bc5164509877e 0xb9451c84f70ede 0xefc3fd8a1f0f9e) (w 0x283c3ee8335100e 0xcd640185090fd2 0x1f742bb85070ff5 0x1ad21dfc3350af2)))) (q (q (q (w 0x1c2c266805f0cc2 0x1dbc1be8393026e 0x200c27b854d060a 0x28e40b085030a0a) (w 0x1f741df87e9093a 0xcd42bb85790ff6 0xcd419f87f2866b 0x262c3b743359472)) (q (w 0x24a4348433f9472 0xdf42288481067e 0x58428185050a9a 0x13ac3fd87dd060a) (w 0x5421dfca391006 0xe4c385805f039e 0x1f7418283bf0fd2 0x1fec19f83350f3a))) (q (q (w 0x28e427887f309d6 0x140c40185050a9a 0xf54492405f82c2 0x17c46387cf067e) (w 0x2ec451c880309e2 0x229444f405f80be 0x1bca19ac58d053e 0xefe429833f90aa)) (q (w 0x2642283c29f1142 0x19862d185099122 0x25d2379c10f0425 0x8fc3c381371226) (w 0x554122478780be 0x14142a6837d10ce 0x1e1c0b0850300be 0x1fec27887f300c2))))))) (q (q (q (q (q (q (w 0x200c27b876f09d6 0x243c0ae405f9472 0x73c50347cf8576 0x17c3f483930e16) (w 0x1fcc03087870f3a 0x13c42a6876f0ff6 0x141440184f709d6 0x17e51c81610a06)) (q (w 0x28ca0b0c0470631 0xee2281c09105ca 0xac093450585ca 0xb1c13082148e17) (w 0x1dbe22883dc858f 0x1e1e22a85310b85 0x1e7604b82e511d5 0x1f7608581cb02b9))) (q (q (w 0x12ba1c3c61b070d 0x120a30dc11105da 0xd361c08329069a 0x184e30981350cf1) (w 0x2b5a3f4c2a515f9 0x107c24147f3812a 0xdc01a8908883f 0x5c60b886088ff7)) (q (w 0xa643104803827e 0x182409f42a18542 0x201e2a984ca8c13 0x219e0d681b10995) (w 0x22961758add0769 0x1712479c50f0b49 0xc740584905853e 0xc761ce83b907b6)))) (q (q (q (w 0x242613781130431 0x2c7a479c27711e5 0xb2a48bc2e70602 0x13fc36449258516) (w 0x42442249298a02 0x127a422c10f03f6 0x127e18083050c3a 0x245e1708307122d)) (q (w 0x262e084827b0431 0x8d409b85bf0c81 0x15a425d4641846e 0x16fe2df86c8945b) (w 0x2a6a364c4e50975 0x49a2dfc2030b7e 0x32c15b4a398a4a 0x1b2625086c88197))) (q (q (w 0x1e043c188690f12 0x61602f818495bb 0x2232155c05f0555 0x17c497488d80be) (w 0x19a602f8668925f 0x28d2524c05f1491 0x17c5384a3580be 0x1b4e02f86d294e3)) (q (w 0x2a498c05f1261 0x17c423400b80be 0x66e02f819a908f 0x420edc05f03b5) (w 0x17c00a401180be 0x2bf602f8b26802b 0x2cca593c05f1669 0x17c0944b3380be))))) (q (q (q (q (w 0x79e02f81e68253 0x19ba549c05f1525 0x17c4d7466f80be 0x64e0c9851280bf) (w 0x1b324d7c00b0da1 0x2cd600580150022 0x25e25c6c8831321 0x444d7487190e2)) (q (w 0x5433249af802a 0x165c2944b918016 0x2844337819b0cae 0xa2c49288b103aa) (w 0x14a627487b88337 0x9be131826f0c41 0xf6a32bc0970efd 0x127425747b9860e))) (q (q (w 0x2e4e04b87889163 0x78e0ec81e30309 0x2e425d8c19d0b75 0xa540734b918022) (w 0x7860f082aa81cf 0xa34142866f14e1 0x66e29a819a8cdf 0x2e225dbc1af027d)) (q (w 0x2542eb4b8985ce 0x28ec1eb4bb98116 0x145c51643d7860a 0x2eee57384f3145b) (w 0x29025dec18f022d 0x2906539842f04fe 0x21fe4bc887f14d9 0x13bc39fc73f09bd)))) (q (q (q (w 0x270c2118884977f 0x13bc4c34885873a 0x47608e89be9387 0x142621785091201) (w 0x5125e0c20115d5 0x10845864145873a 0x136a5e1c39d08a2 0xe745bc4bc58a72)) (q (w 0x2d5e5ab83da96f3 0xe7404889d5142d 0x285e29d854c93ab 0x26425e3c09113ad) (w 0x28ba438c39d10e2 0xc724c8c4510122 0x220c2f88bc98d0a 0x18225e5c6370c7a))) (q (q (w 0x13cc25e42d585aa 0xa7c52346098a2e 0x2f3e27b8588979b 0x136a1ebc44907ad) (w 0x26625e8c5c50a5e 0xc1424e88090b1a 0x7e611581f90ffa 0x26661828a3d0771)) (q (w 0x1ff451ec39d05ca 0xe740fc4bd3810a 0x7e646b84f717a6 0x1fbc251c3050945) (w 0xe740fc8bd38fee 0x14261ce850883f3 0x14220fcc9c303f1 0x25e43ff450984c2)))))) (q (q (q (q (q (w 0xee4338882b0a12 0x5fc2bb839d05ca 0x7e42b3822b010a 0x1fbc2178a3e8a13) (w 0x8ac28480850fee 0x7e60fc85670aee 0x41c4e1867d0ff9 0x142609c87f503f2)) (q (w 0x18342e28bb70475 0x143c286832d018a 0x2064259830108b2 0x217435387b907b6) (w 0x19dc2ad880f1056 0xee4469867b0ce2 0xe7433e858d0122 0x8ee17281070002))) (q (q (w 0x41c11d867d0ffd 0x14240fc814f0aee 0xe74284857717a6 0x8ee0488b7883f3) (w 0x1aec28a44b385ca 0x15dc26b45098006 0x2541838ad689af 0x1e5c1308bcc8c1b)) (q (w 0x1fd25dbc8bf0b72 0x10445db85610272 0x2444e187ef147e 0x282a0fcc1f90966) (w 0xb625f84bd005a 0x282e2b185670456 0x2ede27a812111ae 0x6120fcc3b303f2)))) (q (q (q (w 0x8a411782070236 0x3160628ba497a7 0x2e9645f85610b05 0x1e0c3c78a3b12f1) (w 0x270c251878297ab 0x128e0fc878b073a 0x1e22522ca450769 0x1440b48bd789ee)) (q (w 0x21fc5ea8107025e 0xe743c088790cfa 0x2a3c33f41698f06 0x19f61ce878f07b6) (w 0x129416f88690975 0x13d42c185630cfa 0x128c2ce89c302d2 0x245c4e7416983f2))) (q (q (w 0x21442541f996f2 0x19f649d80b28947 0x10045e58a9b03f1 0x2f1a0fcc0910f62) (w 0x9040b447b1873a 0x1ee41838a3a9277 0x28ee22485068f73 0x24ba547cb170165)) (q (w 0x40fc4b1785f2 0x5a41218775053e 0x2eda0b4c7b11276 0xb9452241f98482) (w 0x61402f8bc48f63 0xaaa49dc5690b2e 0x29162db82c50a4a 0xc04450891d12c5))))) (q (q (q (q (w 0x14bc26e491d88ba 0x2ede14f883492c7 0x20ac2f888d50639 0x20a418ec6290c62) (w 0x2f565db8168978f 0x29aa5ecc563097d 0x2644424a1b9436 0x2742535c7ed110b)) (q (w 0x1ee618387b9006a 0x8da5edc3b1102d 0x13d42c34bdd825e 0x2f861c7849897bf) (w 0x2f1a2f6c5ed056d 0xb945bc4bc7812e 0x13d42c14b79812e 0x1c5e285871697c7))) (q (q (w 0x5925f2c3ff0b11 0x2efa5f3c0ff0202 0xc2c58f4bbf8aee 0xbfc4b1430b861a) (w 0x1b9e373881892c7 0x212a08bc607022d 0x117c4254607812e 0x2fae1c2832697d3)) (q (w 0x1d52460c8c10429 0xb12304c0ff0c12 0x7841624bed8556 0x16e4319896c83c3) (w 0x28bc1ec84110d0e 0xb2a4b6c097073a 0x3bc33781e183c2 0x273e18289ce8cdf)))) (q (q (q (w 0x7825f7c169012e 0x117c39041e181de 0x1d345e3826103c2 0x181c5f787990fca) (w 0x7864e18169110a 0x220c2b481071381 0xc7433f85b91166 0x25e42088797110e)) (q (w 0x25c1ce8a3f147a 0x90c0a78bc704c2 0x4fa303c16903c2 0x22cc15282a70676) (w 0x203c3198859046e 0xb9451887b90cf6 0x7ec04b839d094a 0x1417c433b978e))) (q (q (w 0x4bc294893f177e 0x12844598237020e 0xcec3cb831d1796 0xecc303879909de) (w 0x7ec0a7809707aa 0x7860b481e10486 0x211219dc8df1221 0x230451f410d821a)) (q (w 0x43c17288928a53 0xdcc1b684948c0f 0x13ac27887ee908b 0x1a8430c833a910f) (w 0x127408784ad0d56 0x211c2468a888677 0x284415548938516 0x12e2460c925058a)))))))) (q (q (q (q (q (q (q (w 0x28440c28597040e 0x1cec49144b98a6a 0x54c25387688e77 0x220c05888b30772) (w 0x1a142af85f30c66 0x1a242c586870cfe 0xe740fd896d1032 0x13ac3c484a7812e)) (q (w 0x16142c0823f09ce 0x7841ea83b307fe 0x16124e0c45108ee 0x1d6a508c23f07fe) (w 0xecc50887830bbe 0x2214228847707aa 0x1d4a4e0c1e11382 0x1efc5a284bd087a))) (q (q (w 0xffc25384a10a2e 0x13ac10783d50766 0x25c1ce8606947b 0x188c320460783f6) (w 0x22cc05881090bd2 0x2f2c18e864180c2 0x20d415282a70c0e 0x2efe04b839d03f6)) (q (w 0x44c0b84a3d947a 0x22cc15282a7027e 0x203c3198859046e 0xb941dc87b90cf6) (w 0x44e0fd8097073a 0x128428b8a691165 0x28f40898769063a 0x131404b84eb0b02)))) (q (q (q (w 0x17cc0a980b0827f 0xc7434486871166 0x25c1ce81fb1032 0x5c6509881882a7) (w 0x1ee617f812f1445 0xc7415282a70c81 0xe740fd88351796 0x6f40c34641812e)) (q (w 0xbfc24a8a2309b2 0x20ac42d83db0822 0x2c42f585e91106 0x61e2508097073a) (w 0x157a24acbbf02a5 0x1a1401a82a705aa 0x1a2437384a50b16 0x129c4b6881902e2))) (q (q (w 0xd60fd8097073a 0xa94153818f022d 0x61c42c88b300b2 0x1da45e5831d09ce) (w 0x1c440778bc70226 0x1d9c01a844908be 0x4fc2628097092a 0x44e3208152806b)) (q (w 0x125408bc9cf0ed5 0x5c201ac035012e 0xb3c5c4413f88be 0x61e11f858482a7) (w 0x292a0c7ca110efd 0x129403082cf9432 0x14d4449858485ab 0x129416a823f0516))))) (q (q (q (q (w 0x114073823885ab 0x288c491812f0092 0x20bc41583db05fe 0x1c4c22485e901de) (w 0x128409f81710162 0xe743c0806109ce 0x16142738892808b 0x8fc145853504ba)) (q (w 0x11604882d5008a 0x39e3c1813710fd 0x12e216ac6b90f05 0x3bc49282c5055a) (w 0x18409f87250516 0x9742c288931686 0xb5411f828b0a6a 0xecc0c780450122))) (q (q (w 0x11601a839d07aa 0x16144498b430ee1 0x1d6c3958767047e 0x7844e08035008a) (w 0x11442ef8782806b 0x10440428a2e808b 0x11414588bf05ee 0x11442bb85670ac2)) (q (w 0xbda022c885006a 0x1143ad828b0946 0x159c0f08451110a 0xc742944045806a) (w 0x25c24a876b03f6 0xd42bb856103c2 0x8fc14584a8827f 0x63c0738780831f)))) (q (q (q (w 0x2ba073c577073a 0x4a4381805b164a 0x41c517845f0e3a 0xbdc1138411010a) (w 0x4dc11f828b117e 0xab63a287e50efe 0xb161ce809105a9 0x28bc522845f0e49)) (q (w 0x296c208848d010a 0x14d445f82f7141a 0xab4162823f0516 0x15dc2b3856101ce) (w 0x4fc022803503c2 0x29145f4871081cf 0x63c506848d010a 0x8fc14588bf05ee))) (q (q (w 0x39c3ad872b0ece 0x15842b38045027e 0x86201ac1e1006a 0x3dc36b40458c66) (w 0x18450c40e78432 0x4fe1ce8a3101ef 0xb8448b849f0b7d 0x220c41583b907b6)) (q (w 0x18405885eb0bd2 0x116409f84a51796 0x2443c6839d1096 0xd601a81e10eba) (w 0x22ca09fc2e516b1 0x18a431b80b115de 0x7ec494866b0bd2 0x13fc28082430eda)))))) (q (q (q (q (q (w 0x1ae43fc41e1812e 0x2f8c156c4e70eda 0x7842c1813f0fe2 0x25c27f84fb073a) (w 0x1fc40fc82ac83c3 0xecc12e8091027e 0x4fe27f84fb073a 0x1e6c09f81e10f09)) (q (w 0x19fc1ec413f806a 0x8fc25188aa83c3 0x7842fd87850516 0x13fc280839d08a2) (w 0x17ec35784c883c3 0x13fc27e8501073a 0xb160778bec855b 0x1c8c22f82a91439))) (q (q (w 0x5fc2db81a1058a 0xab43c2823f0516 0x15dc3fc81e10fce 0x13f43cd813f0ac2) (w 0xd601a874f0a02 0x2c209fc10d042d 0xa3409640b18c56 0x78628f82aa82ff)) (q (w 0x1c42156c5b70586 0x67409342c581de 0xc76032877485ab 0x125625d8a39097d) (w 0x20a224fc52f0a91 0x128e30288b3177a 0x79a253c62b0431 0x7bc2a844a9912a)))) (q (q (q (w 0x132628e85508973 0x152227fc51f0309 0x9142c145298366 0x16fe29d85468abf) (w 0x2392294c1bd0a51 0xa7c47a82b71146 0x12841028b448bf7 0x1ecc52d420589e2)) (q (w 0x13c428b85610ac6 0x190609789628c0b 0x44e30387f10225 0x44c0308091059d) (w 0x12f41ac87528227 0x145c52d85690976 0x18142af42cf89e2 0xabc089855f89e2))) (q (q (w 0x2de43ad4113806a 0x181c2af87688c0f 0x44e01a82af0226 0x1122afc4e51681) (w 0x11b4248404584c2 0x1a16002873a8c0f 0x68e2da83570345 0x141abc2f90929)) (q (w 0x14945d889be8d13 0x1b9e0ce84c08daf 0x12523a7cbb70069 0x1d3c3c4449585be) (w 0x102c1d841138226 0xa403340818102 0x7d61fb81f480cf 0x1822205c23f1749))))) (q (q (q (q (w 0xb4c4954609820a 0x1d4e1fc8bb28e9f 0x66a3c6c59d15b9 0x14d45e9419b847a) (w 0x206616889168f67 0x1d82185c2d10615 0x43c488476189e2 0x12dc5bd82fa906b)) (q (w 0x15941e5835b0b12 0x158421d85b507fa 0xa2c0cd484b943e 0x216e0488be88337) (w 0x1d865a185630ec1 0x145c16782210abd 0x1fc451187f890ff 0x4bc1dc82ff1032))) (q (q (w 0x141411c8a9b07b6 0x1164441882f1056 0x1ae40b885eb0bd2 0xe74030829f12fa) (w 0x21fc3b44171806a 0x5c41d98a210966 0x5c408b81710ee2 0x165c27f41138226)) (q (w 0x5a208bc5b90b76 0x2f520b8cbb70f0a 0x141433b86a715f6 0x12e227fc39d05ca) (w 0x5c401a44b98726 0x1e0c510878882e3 0x5c60b881128d73 0x2f5227fc4ff0069)))) (q (q (q (w 0xecc0fc84ff0fe2 0xd60898171006a 0x44e46f86151069 0xd20b8c6bd0a29) (w 0x14ec0c240358122 0x2d5c2ad89d089ff 0x14ee02d867c8a2b 0xaca33ec2870f85)) (q (w 0x1fec05942b384ea 0x1924417882b0ba6 0xd4c17c47c38c8a 0x10d423384928ff7) (w 0x24c455181849033 0x213642680ae90ff 0x206c2e18adf1231 0x1a64378834715b2))) (q (q (w 0x277a169c2d30aaa 0x221603085c3821e 0x43c465881d01cd 0x23961d2884c81cf) (w 0xada40fc81f015d 0x39c4cd49118542 0x1efc07c83fe922f 0x81248cc6030a2e)) (q (w 0x145c3df89190e6a 0x2e42102c4e70aee 0xf4a48cc437087e 0x1cb4240402b8056) (w 0x24961b48ab08e5b 0x24a621a843d0c59 0x59401181a10259 0xf641d182d29257))))))) (q (q (q (q (q (q (w 0x17a42f9882b08a2 0x15dc277873485a7 0x25b612189c292c7 0x26fe13282750c41) (w 0x4544a382e91189 0x23161a982fa822b 0x182a4e0c1fd0429 0x190444b460b874a)) (q (w 0x1e42320c76f08e6 0xa9c305496392c6 0x20ac464847307b2 0x20bc05e460b8002) (w 0x19024efc0af0bd2 0x1906228882b10ba 0x13bc3ca8a119716 0x25b401a89df12c6))) (q (q (w 0x1cd4508877e92c7 0x258c3bd857709de 0x277c3cf4963806a 0x277e4b182451442) (w 0xa941ec83a5027d 0x8dc09a800108a2 0x19445c8413f83f6 0x3bc40c849901f6)) (q (w 0x1d8c38883fd0876 0x3ec32889409423 0x1c7c07788190932 0xff421d828901ce) (w 0xdd40db82c69427 0x139c1028a2309b6 0x3bc5b287c90942 0x27945088a130e32)))) (q (q (q (w 0x277c2bb803507aa 0x217441585eb1196 0x8dc0978859052a 0x7ec4b185e9105e) (w 0x45430541b7815e 0x1dbc273803b0ed2 0x2074415864108e6 0x2bc2f585e91196)) (q (w 0x8163b384c508a2 0x277419280050929 0x288c26d82ff06ea 0x15dc3f184a109ce) (w 0x114456c813e858f 0x216411b812f058e 0x20ac42e80bf16ca 0x17a42f788cb105e))) (q (q (w 0x8144be80610bd6 0x6dc0fd896307aa 0x131412286b8836f 0x26ba102c963036e) (w 0x206424c80fb0ca2 0x10ec4f2871301de 0xb1e01a877b07fa 0x1dfc32084eb0f11)) (q (w 0x17a4415885d058e 0x6dc3ad820512fa 0x162c5e841b792c6 0xb5a102c5610ad2) (w 0xbc41a08011002a 0xb6c1e842c785ea 0x440058b33002a 0xda457c42f18682))))) (q (q (q (q (w 0xda61ee88970f4a 0x125602a83071041 0x206a3d2c08f036d 0xda444b83d90362) (w 0x20661bf8ad686d3 0x11cc305803b0edd 0x1cba01dc4511056 0x23ba305c3fd0512)) (q (w 0xa7c05e8b8f0c72 0x21741b440bd88a2 0x180c30543699056 0x17a4059460b87fa) (w 0xd1c54c88188c73 0x190424a868d0902 0x1e143c484eb011a 0x182c3bf84510eee))) (q (q (w 0x6dc04280350ef6 0x23fc15041b78f4a 0xa40128070892b 0x1e961d183d880e3) (w 0x2b5240cc3a507b1 0x258e1a384811532 0x277e15381311285 0x39c36e80850f75)) (q (w 0x1eee17d83f48dbb 0xb2416581b90da5 0x27961d483ca8373 0x185441ac6b31069) (w 0x18ac5b34a118c76 0x7ec5b74a13815e 0x20ac42a8214943b 0x75c2f585e91196)))) (q (q (q (w 0x28c6097892a945f 0x216642c899f0c79 0x23244b8499f8552 0x147c0cc854c9473) (w 0x29161218be2947b 0x4416d809f07a1 0xb1c1a080150016 0x1c141e54a4b8a46)) (q (w 0x2212534c5b516f6 0x27f401d4aa3811e 0x11cc4648947035a 0x17ac2f488cb105e) (w 0x9ec13488e5015e 0x1db43b48a1d011e 0x40fd83d5136a 0x6b655187ee8077))) (q (q (w 0x20bc415813f1191 0x2bc2f585e91196 0x251e228808f027f 0x7ec01d8aa30fe2) (w 0x15241b8800a8077 0xa3415f81270aa2 0x12ec261856914b6 0x10dc21f85810786)) (q (w 0x145c27886051686 0x160201dc03b0f7e 0x129c05a42bf8c0a 0x2ac6138808f094f) (w 0x594011817f0b6d 0xf0c25d417f9256 0x2e2a495c51716aa 0x15f45344ad588e6)))))) (q (q (q (q (q (w 0xc9a2bec5610aca 0x1654163497b92f6 0x2b9a534cae71776 0x14dc1e182c70b2a) (w 0x180c28b8b4d168a 0x8dc2ac8b7c95af 0x2f7426f4ad993a2 0x4fe228813e95bb)) (q (w 0x145628a855d15b1 0x8fc2c28a0d031d 0x2a142db4ad98516 0x150c01080f4950b) (w 0x16dc1568afd0a3e 0xbdc117856d004e 0x9740f383c50586 0x211c0c7867d1512))) (q (q (w 0xa2c11f853515b2 0x2d0c2b1892a8043 0x8fc56c802109e2 0x15b4542402180ca) (w 0x10fc1e282f7045e 0x2b64145823f1512 0x19600a809e804f 0x142c1e882df12b9)) (q (w 0x2b6c2da40f58ad6 0x1b74379856b0ab6 0x63e087881d0876 0x98450280f50b71) (w 0x10ec0738085031e 0x2c03240e7903a 0x3ec36a838f05e2 0x19621d82c10932)))) (q (q (q (w 0x216207ac56b0795 0xf420c7c2c3052a 0x285a156c4c10e16 0x14d614286d303ce) (w 0x29b2073c8cb01cd 0xba4257467d826e 0x1b4c08b42e98222 0x10dc21f8b1a822f)) (q (w 0x78c12381848dbb 0x145c2b48597023a 0x1474178424789e6 0x1eea178c6d510ae) (w 0x29a2379c43b16f6 0x4dc28a4247848e 0x4dc18285148e17 0x211e2f989da8f77))) (q (q (w 0xf5409b8a5f0a29 0xe8c58f48598ffa 0x257603c809e8747 0x245e030808f122d) (w 0x2ac231cc8c90c71 0x15a42694a17821e 0x2b9c5aa88b50f7e 0x1f92269c4f10a2e)) (q (w 0x15ac3794a69860a 0x28142dc851d150b 0x1262032c43b00ca 0x16e40d18adb8582) (w 0x194456d835895df 0x2bbc2b586f30796 0xfd2032c43b00ca 0x16e43828adb8ad6))))) (q (q (q (q (w 0x2bbe111809d140a 0xf2c31782df16d1 0x17403986f495f3 0x26ec012802906f6) (w 0x151416f87050922 0x215c57283890a16 0x21324ddc43b05e2 0x1bcc248839b0892)) (q (w 0x213621d851d0a86 0x19440cc85410a99 0x2dcc3798291065e 0x28142da856b0b2e) (w 0xc144dd8085109a 0x66624e82af0876 0x73c37d87091259 0x5740ac81fd03fe))) (q (q (w 0x18cc03082130fba 0x9841bd86ab00e6 0x2d6c00c80250052 0x151438285b90922) (w 0x2b942b583890a16 0x160425a82f110ae 0x43c1fe843b0afa 0x6642580e70c22)) (q (w 0x1aac2b5804515a1 0x2d6c37984910932 0x10ec285851d0a86 0x2be410c4045821e) (w 0x28142da82610ad6 0x43c00c8085008a 0x10ec2be85810332 0x661fe86031096)))) (q (q (q (w 0x643b58061142d 0x124200cc3fd0c06 0xe6c1c482df07ae 0x10ec25a82f115ca) (w 0xe24303404587fa 0x941bd80728333 0x1c14033849101e6 0xe2407d81990a8a)) (q (w 0x10ec178885715ca 0x84e21d8aee81f7 0x203207dc94501f5 0x12441fa84490736) (w 0x25bc192837d05be 0x17a42f7882b017e 0x1840228085016a 0x15f42c08887060a))) (q (q (w 0x1da41fe884b0876 0x68c3288a848523 0x158439a42f18876 0x10ec2788ae707af) (w 0x10ec33684b48c0f 0x12dc56d461187fa 0x12de21d8a050b72 0xb1c525895f07e9)) (q (w 0xd0416d43f58876 0x16e425b83d68683 0x3ca1ebc3fd0876 0x125a25bc37b00e6) (w 0x18e2328c38908da 0xbfc0c1463988be 0x17a426e882f1056 0x13764d080b3025e))))))))) (q (q (q (q (q (q (q (q (w 0x2082336c94510fd 0x15840bf46fb88be 0x13dc12181ed0272 0x1c2604680ae82ff) (w 0x2c823eec1b70f05 0x109c241484d937e 0x72415c48878702 0x2136426829b8536)) (q (w 0x23ba496c28b1511 0xcfe1548853067e 0x16e2477c1df0309 0x117c19f40f581ea) (w 0x2174415872c867f 0x9d40e582ba8e5b 0xe6c0958324928b 0x2b72095c80d060a))) (q (q (w 0xc7c1ee480d85fe 0x19e44438b850902 0x238200dc01b010e 0x6a18fc82b10ba) (w 0x2cc05783dd006e 0x214c2f484fd00da 0xa7c3208b4b10a2 0x14cc2e2401b88a2)) (q (w 0x1b637382ac806f 0x26fa156c2c50eb9 0x2a7c4bc42c591fe 0x10ec1238ae68dcf) (w 0x2145bb42478c12 0x6040be866c8c13 0x59c110816a90a7 0x1d7401d877091c3)))) (q (q (q (w 0x1eec0d6403b8ece 0x1d6a01dc03b03f6 0x26ee3c1895f8f76 0x1eec3b3403b8076) (w 0x26ec01d80bd0fca 0x7442ea86248077 0x26ee0308ab08c4b 0xff4425857d0b01)) (q (w 0x64032875c9497 0x2a263b483fd1096 0x11407380851335 0xec54480610522) (w 0x13e421d8a4a81cf 0x13e2073c03b01ce 0x19439a87990032 0x1fbc1fe884b0afa))) (q (q (w 0x6601d843b01ce 0x2fc1c785c70255 0x17a42f789af1056 0x21438980b50332) (w 0x1b5403080450df6 0x212c2be873509f2 0x1e0c3ad878f07fa 0x6601d843b0032)) (q (w 0x841828bb50ecd 0xee18280190e16 0xc1401d870b0ee1 0x2cc18f85e88077) (w 0x1dac03087e50042 0xee01d80190ffa 0x11444938b8f1645 0x39e14c88b6808b))))) (q (q (q (q (w 0x15f439780fb0e69 0xff44258ad90426 0x6601d843b0032 0x18d201dc2d30165) (w 0x72c58182a103fa 0x64275801a81f7 0x14e436e866c8037 0x18414f84dd0a6e)) (q (w 0x6dc00d87450ece 0x1fac00dc01909d6 0x13144d6803a8257 0x6e00d812b0032) (w 0x6c0db80270f3d 0x840db40278032 0x6e00c801b004e 0x212c3058213036d))) (q (q (w 0x6600d801907fa 0xb943d1855d11a5 0x2344569401b821e 0xe9c1fb83ea8043) (w 0xee1728afa804f 0xeda095c53714e9 0x25c05741fd922a 0xa46228888a8427)) (q (w 0x184a064c2710191 0x11c418c41318262 0x286a14cc3ef07e2 0x1362169c2a70276) (w 0x16aa305c4db13c6 0x264217821510fa 0xa0c0f345ab84fe 0x79e53c8a4914e2)))) (q (q (q (w 0x184e2f888d51791 0x18d604c88cf14e5 0x36403e82550181 0xce436a839881b3) (w 0x29bc5d446fb8666 0x1f5c04882e515a6 0x150c39b87010fb2 0xce41cc860315ce)) (q (w 0x10d42da850b0666 0x1bec3e2470b8b2a 0xe6438585430e6e 0x10d42da83330672) (w 0xc144bd470b8b2a 0x180c37f805d0f96 0xccc19c83990df6 0x1244385803506fa))) (q (q (w 0xe6621a849301da 0x3041f6800d0631 0x3062dc825501b2 0xa742fc807d014d) (w 0xeb445680c10af6 0x124c1cc85950672 0xe4c385407d886a 0x10d4248807d0fbe)) (q (w 0x95442440c1806a 0x16541d486b1081e 0x150c3e840d9886a 0x9562da84910b02) (w 0x180434086ef1185 0x117c18280d50bfe 0x103c3e580b70552 0x1f1412a85650aee)))))) (q (q (q (q (q (w 0x1f42dc80d90e32 0x3041cc84350b2a 0x40c082857480fb 0x147c14685ba816f) (w 0x1dec01a877c8183 0x36616085b881ab 0x9563a080350e79 0xfdc0fa809f0d61)) (q (w 0x69c0ae429d874e 0x576087806112ea 0x16ea1ccc2c10b75 0x133c4a843ed8a46) (w 0x2b4a207c3eb0aea 0x142c2ec44cf85ca 0x220c40e85bb0772 0x2c1401a862c8bb3))) (q (q (w 0xdb400883188bff 0x1ac6232807c8c03 0x1bee1f8846b014d 0x16462da85610b21) (w 0x1452385c005014d 0x1f3a09ec13d061a 0x2baa186c1cb04ee 0x175a3c7c27704ce)) (q (w 0x20bc2e98a9b0e12 0x1da2ebc6450c92 0x139c26c407781e2 0x24ea3e7c5770942) (w 0x299c4aa44ed89da 0x139c25f4849824a 0x230e097891a915b 0x2f3a432c86512f1)))) (q (q (q (w 0xd4c58848cf87f6 0x20ac43248d3865e 0x2bc2f585e91196 0x13dc46c4865811e) (w 0x24560aa876491b3 0x156428249278efa 0x13c41ca401b8036 0x212c5078254872b)) (q (w 0x24ee27b8be684ab 0x157a4aac1ed17cd 0x3c39f49758a2e 0x118a39fc1050202) (w 0x3fc25e44638cce 0xc0c1904667820a 0x145c260432186c6 0x118a1b1c10501fe))) (q (q (w 0x21f446e44638a62 0x266e1b6831891bb 0x41608280ff13d9 0x1d4c05b83390419) (w 0x26b61d381810af2 0x18ba00dc0970035 0x1d0a089c6290226 0x1c9c1ed462f83f6)) (q (w 0x43c4d8801a8e4f 0x1d0e13f89368037 0x6044d684650419 0x2de2bc83a7016e) (w 0x293a06cc0d90925 0xd5424949ad81de 0x278e21984929363 0xaa411a49ed88ca))))) (q (q (q (q (w 0x211642289dc9437 0xfaa46dc8db0955 0xa524c57907f6 0x14fa045c08b012a) (w 0x6f626f84d9037a 0x283a26fc3f9079d 0x1842f24a4b847e 0x29241fd86fa8bcb)) (q (w 0x299e1fb83ca8df7 0x1412537c20f013d 0x29c61ce897d139a 0x17e2539c4690bf1) (w 0x154c3d84a7588ca 0x17723d8c5a30aaa 0x20a22eec49d10ce 0x18d2393c39d0e4e))) (q (q (w 0x1844397463584fe 0xc04410486787fa 0x10942414a79889e 0xc440954a898702) (w 0x65c0d0874a8257 0xbc015419782e6 0x113c1bf88748057 0xb240ce82aa8e97)) (q (w 0x6760758a3503d6 0x14fa26fc3a709bd 0x18432e4ab182e6 0x2b4602a80b28cbb) (w 0x289e2bd8311144d 0x2f823d1c49d0f45 0xd141774ad38872 0xd16278858885df)))) (q (q (q (w 0x236a3d1c10f0f45 0x268c1dc82610ab2 0x22b246dc883103a 0x7b40b248ad8942) (w 0xe941d149a3847a 0x2074257866b0222 0xafe27882be8747 0xe961d5809b0799)) (q (w 0x12be2ab855d1481 0x12bc31a85550b55 0x16ae0fd8964895f 0x19ae13c8635853e) (w 0x18820b8c62302e1 0x24f24b2c29b1672 0x2b6e2408a419022 0x1a9636f86a5099d))) (q (q (w 0x183a56ec1690ef5 0x1143ba45e38bc6 0x1143c1460f8486 0x1e22575c78b036e) (w 0x230c0bf4af99686 0x13dc2b1892b0f02 0x1e0c3c48bcf0272 0xf5406a8451036e)) (q (w 0x5fe3c58aeb0eea 0x6457c86050f11 0x1e2c1ea80d502fe 0x1d6c22885de82ff) (w 0x1e0a2efc78b0fba 0x5fc2ef81b70c1e 0x13dc39b417f8f16 0x183e12185848bbf))))))) (q (q (q (q (q (q (w 0xfe42efc5df0f11 0x21e23eec17f0efa 0x173a461c2df1776 0x230c3c0850b0042) (w 0xe3422086fd0aa2 0x7bc3bd8477065e 0x13261c884c88883 0x7bc2648441135d)) (q (w 0x21e401089948883 0x1e2c285851710d2 0x2dcc2a040218f12 0x110419c85cd0a92) (w 0x131423b81ef0992 0xe144de8ba88883 0x108c01084410dee 0xabc3c484f70122))) (q (q (w 0x11063ee877b0f16 0x1dd412181390f11 0x5fc3be85790882 0x265416f878c8883) (w 0x26fa37ec4230b9e 0x221c23e8ab51672 0x217434782b9056e 0x19c4441864f101e)) (q (w 0xa7c21186fd0cf6 0x13bc3ba859b0ef6 0x1ddc220878312da 0x5fc3be878b0f0a) (w 0x1e2c50c86fc8883 0x1bf6220875b00c2 0x1e3622080f70eb5 0x41c2f786150cb9)))) (q (q (q (w 0x21e427884c3016a 0x843c685cf05be 0x11043ad80610dfa 0x863c484230122) (w 0xc645938005013d 0x15e41f881f7075e 0x2a9a37ec3a707f2 0x1e0c3c0849d05fe)) (q (w 0xafc49e85e911be 0x1dec1fc87890c06 0x1df4220875b0042 0x2dea3c6c78b02fe) (w 0x1df41d383f90f6a 0x257458e47b582fe 0xfac22487b50fbb 0x24f42f986990f1a))) (q (q (w 0x180c15f86d50dfa 0x1dec1fc83a70f12 0x1df42bc878b0042 0x86220875b02fe) (w 0x5fe40786ad0495 0x220c40e8a530a09 0x1aec5dc80b50bd6 0x1332125c61d065a)) (q (w 0x26ba15fc49d0b7a 0x2892220c389071e 0x26bc1a1824b073e 0x21e403087850eee) (w 0xecc06a86b1094a 0xe6c512424b8f16 0x21e412584691492 0x35403083fb094a))))) (q (q (q (q (w 0x843bf878b0766 0xafc17f83090606 0x92e09b84a510f2 0xff442580650489) (w 0x1dfc0a7824b0ef6 0x92e252878b0042 0x843bf83fb0bbd 0x1cd22dec24b0eb6)) (q (w 0x10ec425857d17ae 0x92c3ad85bd01aa 0x843bf878b094a 0x35430387888497) (w 0x1e04010877f0f16 0x13c43c440d58496 0x15e41fd85bd8b02 0x1dfc125878101aa))) (q (q (w 0x180c3c440d58042 0x6dc3be83fb0497 0x843bf80d50f06 0x22444ca40218f16) (w 0x1264232844081ab 0x25741d745df8926 0x2a445bd8603013e 0x1044217877b074e)) (q (w 0x9e42ed809f8042 0x181e01087750f12 0x1dec04882a91541 0x26bc4d684390e26) (w 0x11062ef8a510882 0x125c17f837d12dd 0x110423283ad1492 0x1e0c1548bac8883)))) (q (q (q (w 0x110407787130c06 0x17bc05f85e9105e 0x90c3ad80610166 0x135a04fc09f0c0e) (w 0x27c3c444418486 0x257a2efc3fb141e 0x1df43c1878909ee 0xff456e46078bbe)) (q (w 0x1df43c282430b12 0x1df44af86070bbe 0x5822efc7830bbe 0xc24192416186ee) (w 0xe5e2d4839686ef 0x98414a88a914c1 0xb2e2c682cb0592 0x1dba2d4c9ab13e1))) (q (q (w 0x2d8c36c460792a6 0x80409846fd8dc6 0x2ae409a89c68f1b 0x92c3c147b58aba) (w 0x21a6121875b0f76 0x16f2448c4f10b01 0x37c03848c38af2 0x1bdc14c83eb01d6)) (q (w 0xdf41c2871305fe 0x4dc0348837057e 0x2c743c18061000a 0x230c3c087890c06) (w 0x1dec1d384df05be 0x1d6c01080850122 0x21a43be85790486 0x28c00f86d080e3)))))) (q (q (q (q (q (w 0xfc41f580a501be 0x1dec50c83ba81bf 0x3ac06f839b074e 0x20dc15f871305fe) (w 0x21a43be8579026e 0x1d6c030802100e2 0x2bdc32e40df8486 0x1adc35786191072)) (q (w 0x127406f831b099a 0x7c43018783026e 0x16341be83850dee 0x37e12180210eb6) (w 0x18406f814908f1 0x1e2403882430eb6 0x37e2de878080e3 0x21a43be857900e2))) (q (q (w 0x526214802080e3 0x3121ddc87916e9 0x169c287850d0466 0x203c41c86ed0b46) (w 0x163435b86af0d66 0x8e45c68636818b 0xfac1cd83a70ef6 0x2a2c26685c105fe)) (q (w 0x1e143bb849d018a 0x1e0c09b85790042 0x112422684550496 0x21a43be814900e2) (w 0x1baa038c2430eb6 0x3162e286f102fe 0x1df42bc807101bd 0xba43a7407190d2)))) (q (q (q (w 0x22e44a5877c81bf 0x1e242c484f10f02 0x1c435c8071026e 0x1d6c5e787888293) (w 0x2cfa038c0710292 0x153c415842906fa 0x1ca4182852f0ede 0x15e43c1877d08a2)) (q (w 0x90c0108be3169e 0x15220a4c4f703da 0xc1429785151462 0x261c3be87830e52) (w 0x90c038802107f2 0x5fe0a484f703da 0x1e0c28586a50f61 0x7b41218a210a92))) (q (q (w 0x92e010842109ee 0x115c38980eb0b51 0x92c29782cb0f82 0x5fc3bd842105ca) (w 0x5243c081ed0486 0x1eec3c141498042 0x1df40a4875b1442 0x20520bfc07107f2)) (q (w 0x19044b8424b877e 0x15fc3dd87830597 0x1c41fc877d02fe 0x1f020bfc1490eb6) (w 0x1a21dfc0210a5e 0x2d342a7887906fa 0x5fc3bd8421077e 0x184038857f0042))))) (q (q (q (q (w 0x1bf2034c1490eb6 0x1e0c29785a7026e 0x172c034854f04c2 0xdf41c286f703e2) (w 0x1634154871315b6 0x1dec21081490eb6 0x1c42bf802102fe 0x1a4428831680d3)) (q (w 0x1a6010817f0ef6 0x1b0218bc3851519 0xc5c37b85cb04c2 0x163403484570e26) (w 0x840bf877b0842 0x1a60a4875b00c2 0x168c2e2850b093d 0x17ac2f4883910ba))) (q (q (w 0xa5415e83f30b1a 0x84210857f00d2 0x5243ad817f0ef6 0x2d0c1dd406980e2) (w 0x845e1877d0af2 0x5fc3bd81490eb6 0x2112034c78900d2 0x12843e784db009a)) (q (w 0x25a2038c57709ce 0x13626c84db009a 0x177c1fd809f14a9 0x27e3c480690efe) (w 0x21e4048842f13e9 0x13ac39a877b0042 0x1dfc2ef85770f12 0x3dc504414980d2)))) (q (q (q (w 0x29143ad80f78122 0x13ac39a877b0292 0x15dc04f877d0f12 0x84034877f0bbe) (w 0x77436984a880d3 0x4ae2bd812a813f 0x19e20a4c5190d91 0x27e20bfc05900aa)) (q (w 0xe9c1f541dd8122 0x25da15ec57907f2 0xcbc20443178822 0x4ae272812a8777) (w 0xefe22a837f08f1 0x25604a874f0769 0x9121dac315174d 0x231c2cd878909ee))) (q (q (w 0x11143a943f380d2 0x6d403c82d88813 0x227a03cc2bd07be 0xeec17d447990ba) (w 0x12a620885da893f 0x19e2266cb3b12c5 0x133604684cd15a2 0xfe45bd80791521)) (q (w 0x70429f4519874e 0x1284274811c8aff 0x13a6228872c823b 0x1d522d4c08f0ef9) (w 0x25622dec0ff12ea 0x243c55645c1875a 0x1d8c01a87648bbf 0x27ec0be820c8c33)))))))) (q (q (q (q (q (q (q (w 0x10cc21c8b908cf3 0x6a41a488b68d4b 0x163c15d82b70b5a 0xa2c460458f96c2) (w 0x5dc4ba45ad81de 0x2c1a0bbc5170d92 0xd1c23e8481082a 0x25604a83bc868f)) (q (w 0x9dc15a818d0b49 0x20540d8888e8d73 0xd8e1b187548363 0x1b72360c43b1251) (w 0x24ec3aa46d18876 0x1bde4aa87548dbb 0x236237ec09d1091 0xeb453a47138486))) (q (q (w 0x6e608081b8875b 0x672276c56109d9 0x13f4362419d81fe 0x1cb61ad88d28d8b) (w 0x14ea180c3010e95 0x25c46d453b839e 0x163e55f858e8e97 0x152c26d81b30c15)) (q (w 0x1d613b80748367 0x9722a5c00b0d3d 0xe244a0475b89ee 0xd43e4477f871e) (w 0x1ae457647818fae 0x1bc432784210b1a 0x107a3c1c6e91072 0x2ee4057441f8702)))) (q (q (q (w 0x218a3c4c0b300aa 0x29ec52d47b184fe 0x44c49b47c18a2e 0x2c3c4824113821e) (w 0x1fec0d947cf853e 0x12842bd81250242 0x6ce27286c90abe 0x135a2afc4f10f6d)) (q (w 0x1ae409844d78482 0x80c10085570462 0x11ac4d88a4e8263 0xcbc01c825a8463) (w 0x8e201cc56b0ac2 0x414f82350262 0xc9c17783248263 0xbbe23389e284b7))) (q (q (w 0x2022233c2710b55 0x15ee08787f70abe 0x16ae2498355092d 0xdda364c9cd0bc9) (w 0xc8430f874f02fe 0x26621bbc39f0742 0x20341ed474f873a 0x41c45947fb9056)) (q (w 0x29fc27a8be317b2 0x220c04b83b905be 0x1a1c33f81690c66 0xee61ce880512f2) (w 0x1dcc1dc89c30ffd 0x20221dcc7e10fa6 0x1dcc1dc83fd179e 0xee446788088773))))) (q (q (q (q (w 0x9c425843b98ee6 0x20de27b87b6901b 0x7ec121880d0f41 0x1dcc1dc82410f16) (w 0xee412187a1053e 0xa7c51c43b98ee6 0x24453887f6901b 0x8ee53f823a908b)) (q (w 0x1ffc424c6031011 0x21a61dc87bb10c7 0x241243cc5f10165 0x155c09784db0a5e) (w 0x18f437782350472 0xa7c25084e710f2 0x1843ff823b0aee 0x21a41fe87d30f76))) (q (q (w 0x2ebc3ff423b8772 0xee4030860310d3 0x8ec3f0829f07f6 0x15ec32e423b9012) (w 0x7ec11b863b0c2a 0x1eec3f08a4b0f16 0xee409b823b0f42 0x8dc41a863a8af7)) (q (w 0x61c010478b9226 0x218e2bd8862906b 0x17a427384a10ff5 0x25c2f287f71796) (w 0xe742bb81fb0036 0x8fc5a788448ff7 0x1f843e987fb0042 0x1ffc43183fb07fa)))) (q (q (q (w 0xee411d87a10af6 0x159427389228477 0x1a6427443b98ade 0x1202274c5e90be6) (w 0x1458b448186fe 0x12840de8923065e 0x8ec4c887ec8af7 0x1fee11d87ed0846)) (q (w 0x54a422c23b14d5 0xef41db839f0742 0xe7e21187d282a7 0x15643da836101bd) (w 0x2fc2828ab70cea 0x17bc2168883103a 0xb9405a8a330bd6 0x10ac1c340df80c2))) (q (q (w 0x24406f43878832 0x1fca20cc7db01bf 0x19d624e830905c6 0x204a187cbb9061d) (w 0x11440d847f380c2 0x143421586608363 0x19862c689048857 0x12c2409c4510a0d)) (q (w 0x60a431c2670402 0xf4a0c1c82f1056 0x10c419642f385e6 0xadc2ed87c30bae) (w 0x141c22e845904f2 0x843bb8785053e 0x24123bbc0690eea 0x7a447747858de2)))))) (q (q (q (q (q (w 0x1a45c1877483d3 0x1ddc3be83f30ef6 0x115c4a440218042 0x23ca034c58d0546) (w 0xfce13b81cb10e6 0x206040820b0ae9 0xcb23bac68f083d 0x2b0c15047778f12)) (q (w 0x163437487831072 0x1a8c3ba477b8d76 0xdfc18189a68d47 0x168c5618b0086ff) (w 0x25422688d50dc2 0xc241c0831b13a6 0x188204ac58d0606 0x54c04582a1006e))) (q (q (w 0x99c13b888310ba 0x2af449a868f0d1a 0xc2404a80378b1a 0x163c241408b8606) (w 0xc2a04ac42904f2 0x5320a9c3dd0e12 0x17cc41e414d807e 0xc2e33480208543)) (q (w 0x2c1206bc42f01ad 0x821eec435087a 0x10643e2458f8516 0x19a604d8af28c43) (w 0x1c261d68a730021 0x139625084e50a35 0xf2a28dc3f713d9 0x9423bac439123e)))) (q (q (q (w 0x8062c98201054a 0x1eec3ff8a211011 0x2022128c23f0ee6 0x164e2bc83f91122) (w 0x1fb412887e102aa 0x8ba128c7730476 0xe7a1e3ca65078e 0x2154258439f8852)) (q (w 0xbca3becb8f08a2 0x80c3c642f38872 0xa2c5068a868407 0x131c3b747838b0a) (w 0x16e02d8ac88f1b 0x1e2a0f5c1eb02d9 0x8cc02d478b826e 0x56427d818d13be))) (q (q (w 0x55c4898a110226 0x16e09b810f0676 0x276a0abca111745 0x1d9219dc7b10c56) (w 0x2f3a315c7630b36 0x232c3d848738486 0x1ec4440873890f3 0x223e2ae89d69103)) (q (w 0x21e60fd88790bd5 0x1ec244fca370d89 0x23060fd808f16d6 0x114458685551291) (w 0x233e46e87429187 0x1f423c5c1fb0f15 0x203c54f48d3806a 0x35e15480d691b3))))) (q (q (q (q (w 0x386071837b01c1 0x14b2071c1d70041 0x23c01041d786be 0x1de0f8807686bf) (w 0x182a296c00d1139 0x23760b988db8a7e 0x2b9a477c19f0b81 0x47608e84ed02ee)) (q (w 0x153a276c17709a5 0x123e247854f809a 0xbe425e81250f5d 0x2774197892f0a56) (w 0x136c26c8173028e 0x2c82092c4a10c16 0x1ac20a3c29b04de 0x8ec3f6426f87f6))) (q (q (w 0x17ac20885d88a57 0xed22ecc0b51466 0x6c3c843b5814a 0x10bc52c490f8f2e) (w 0x193434c80949227 0x6c3fb40959072 0xd7e1af85c2923f 0x5540308a170041)) (q (w 0x24be0aa80209253 0x6c3f149378036 0x1c424a5c7671277 0x10844ca49538036) (w 0xd1c1a68b3892ab 0x228e4518814868f 0x25662bb84eb04b9 0x1a22477c00711dd)))) (q (q (q (w 0x27ec29f8923065e 0x50c5e246898942 0x139c2bb88d692bf 0x1e9622587a492d3) (w 0x25be1d383f90795 0x17c441c864d159d 0x221a4b8c2770bd6 0x187c288806f1076)) (q (w 0x21c4b880b302fe 0x1be13b816f0852 0x24120b7c29710c5 0x122c038451190ba) (w 0x139c25085770a9e 0x912245c289169e 0x219c425828915de 0x153e1fe86030876))) (q (q (w 0x411a82030471 0x218e27380189077 0x25d621d82f10931 0x13430581731119) (w 0x115c1548948809b 0x15dc12e81b68c17 0x24b611f892c9293 0x139c2bb853d0d11)) (q (w 0x261e4f588ac8d13 0x108454182611059 0x1ebc3df8ab0905b 0x266617287629323) (w 0x269e22886411301 0x17a440780570261 0x60c34386450db2 0x1a1e1ce829f07b6))))))) (q (q (q (q (q (q (w 0x26ae2c682790f9d 0x208c39249af8f26 0xd02411c7eb0fbe 0x25dc3ca43418016) (w 0xa7c46149778a56 0x26c613c87729187 0x1f524dec6030d3d 0x1e7a06ec76701ba)) (q (w 0xc42758915176a 0xbd411f837501ba 0xf4c57f89dd05be 0xac1cd856f074e) (w 0xbfc4de8aaf013a 0x1e7a018c3a509ae 0x55422883d9171e 0x13ac3f5877105eb))) (q (q (w 0xee457f8923047e 0x274015839b0ade 0xc426b8577155e 0x1a7c27589228773) (w 0x15dc01883b905ba 0x1faa018c3a509ae 0x26d443043b989d6 0xbd43ae8765053e)) (q (w 0x135c1cd83a70772 0xbd611f84e709d6 0x17cc0308a790129 0x2d7c05785eb0be2) (w 0x20243b8800102aa 0x23410189a0812b 0x413c84b100c2 0x1ba046c001092a)))) (q (q (q (w 0x20245af808d0602 0x1dc40aa8801012a 0x2452037c0010f3e 0x25ba037c06f0032) (w 0xe9c15e83b5093e 0x1afc52b408d800a 0x10a45af88410602 0x11442c688010fea)) (q (w 0x256228824b054e 0x1bc4968251122a 0x13ac26b8001098a 0x13ac01987eb09ce) (w 0xc4046806f8062 0x14bc3e7408d89ce 0x135c16589148407 0x1d7440987728597))) (q (q (w 0x15dc2c3823f0596 0xb2e26b89150032 0xee61e982251159 0xee2046c08d00fd) (w 0x3721dcc6c7058e 0xea41dc82df0596 0xbfc01883150626 0xbd426b839b011a)) (q (w 0x1426b83c1167a 0xc4c1d483b90ae6 0x1ba06ec031011a 0xbd6018808d062a) (w 0x1d9c3ea894d12f9 0xf4c04282f50596 0xe6c1d483b901ba 0xc5418982ff09ae))))) (q (q (q (q (w 0x25f206ec031011a 0xb2a17ac767153a 0xbfc26b82f500de 0xb7c018808d062a) (w 0x3741e680850796 0x213c37c40318512 0x11d407687df0a0e 0x1be199832f0892)) (q (w 0x1cc0e383350f3d 0x28ac079803d0086 0x1bc1d38315076a 0x2b543ef40438892) (w 0xdcc1bc84e3025e 0xf4c2b78011010a 0xbec1e5896f13ca 0x124424c84490086))) (q (q (w 0x14ac14486030aee 0xc423b84d70a9e 0x30a021c0050042 0x236450806f853e) (w 0x10e010823f0085 0xe9c4b7835d0e11 0x8fc301879e8187 0x112428387de81bb)) (q (w 0x10c06180dd0922 0x153c29586030aee 0xc423b84d7047e 0x171c40d40438042) (w 0x10c3cf829f00de 0x8fc2a7852b0c06 0x84018847709ae 0x1be13c8a468087)))) (q (q (q (w 0x11dc2a7852b053e 0x23141e980850f3e 0xa2430180050086 0x8401884d7047e) (w 0x138c4a789e08087 0x135c2bb836d06e2 0x1242061c021047e 0x1f7c23b852b1476)) (q (w 0xd04061879f0c06 0xea41d382f3045a 0x27401585730ade 0xe94021869f155e) (w 0x135c11f854f0c06 0x1e7a015c0210062 0x26c43ae403184f2 0x30e13c87928087))) (q (q (w 0xae2bb802b0b09 0x10ec23b80310a55 0x176c3cf40318c06 0x10ec23b852b0822) (w 0x152a018c0310c06 0x61c01840dd8022 0x24543ea40318aee 0x42628094830f)) (q (w 0x1e0c26b82510fd6 0x25611f89590d8e 0xc4165c9590fd5 0xbcc0aa877085e7) (w 0x8fc4ac86c7012a 0x187204ac03109ae 0x20241a6884d16be 0x200405f864d0d32)))))) (q (q (w 0xc042f785f10be6 0x40aa80b30f3e 0xbce3b887eb00c2 0x1e5405588ed0bd1) (w 0x2143b8815500c2 0x11c40538005163a 0xc440fb82bd0892 0x10fc0c380dd074e)) (w 0x13841798019086e 0x135c04a80310aee 0x8401586030512 0x57))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,1823994134176776196),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(12,1139536064345866327),(13,55531041890345),(15,7674638256168252850309),(16,1474612),(17,8560118009301034123397),(19,9076811516241478590662),(21,127008090267700),(22,8560320698774942154901),(26,16979255381),(27,170158797820741759219176854559187347709958),(28,9261301474976778084557),(29,195720251220053),(33,1135012670488420392),(34,56631359103041),(38,41875671936746386889544283434568327336),(39,9335065929974206136480),(41,1333122117302255623),(43,153937332477957),(45,463926291251765289),(47,1040433780048076967),(49,9335137996365948010660),(50,626466576952128180761667248308),(51,13221855373),(52,563003285909807135),(54,39216871107069651019518920144669016232),(55,68723839320084),(56,71939609694280514199535776),(58,1441220604597739537),(59,72846082603469412171366536),(60,8191322759755786788996),(61,1112508417590075540),(62,1139534415682822360),(63,15571149016),(64,75566940541929766276989083),(65,2293909),(69,20771337624603172408548354283484495937),(70,8389378113),(79,9335137994714264248482),(80,135256105033897),(88,20736802824),(91,9298194964773397504163),(94,53332152950837),(95,3481929),(96,1139543211641413805),(97,963875881762865213),(98,549499634591449126),(99,972894631594926228),(100,53330676457503),(101,1441203012411834389),(102,10478165009568131923988),(106,209463743840341),(107,8389304351),(108,626473226044163086669726621881),(111,58280894963753),(112,7637807818416556556438),(113,2293940),(115,2150158270771006118245676999884844),(122,9335043411976606220476),(123,68725315903529),(124,8707903660213745164501),(125,1000287590675154024491852832804),(126,227057540513823),(130,127558718431395),(134,6287809440369762416709180925820934),(137,463926290983329833),(138,13135468944695324999685),(139,9335137989766461898914),(140,8855306451275885043728),(142,76473450461726245536473250),(146,41875671934270506810973523433720807592),(147,810742502202318980),(148,7121271974299998347409),(149,1085494519158989007),(150,1026919682631049348),(152,940931155360002513189132902404),(156,135256104960169),(158,6912925703),(159,3911146640622592794644),(162,68725315903553),(163,14906410421716555046953),(164,1085494519158907076),(165,126455112851590),(166,126455515504777),(168,3800484181232660586504),(169,6937277362911205770398609581899794),(170,1026920227353051177),(171,463926291117547561),(174,1333121018596024361),(176,15436669071),(177,2695449),(180,761166616981053492),(183,8389140539),(184,37480722275684918933962796),(187,9335137995816192155860),(188,1139534415213011140),(191,218257487446025),(193,227054990180414),(194,102266259734690),(195,8412724221587978780758),(199,869298094524989493),(201,1639370194458083389),(203,1085495068981567653),(204,8892344074404938506399),(205,9335065917328211648672),(206,7121271967703129907345),(207,102266662445202),(209,9335178533160573698257),(214,8486529150700084412457),(216,1720443783642538031),(217,596759038729724023150615363765),(218,122060220833942),(219,139103724535895),(220,9334921797191997907104),(221,2293845),(222,74357793388417197140459718),(223,1860047126156468294),(230,14020088513050138124341),(235,1135037413527888044),(237,869296994543485073),(238,4612235508165301149756),(240,76473450488728050682052767),(241,1085469776657326242),(242,210013231210558),(243,596755108134178589692453453983),(244,1085469776657268881),(245,70124818809616195195641992),(250,1139534415213011077),(251,9076770979996205965462),(252,125908309942441),(254,102770058275970783923052564),(256,229252201406490),(257,131399827333180),(258,14094443003379419758654),(261,12081062043),(262,138555311210682),(264,126035018141776923609833493),(265,18791178293),(280,8302007728900068868255),(281,170428396429350),(285,16913277052),(291,9335137994716412027049),(293,68725785681982),(296,9298118385985264091260),(298,139103321915555),(299,68725986828348),(301,99143871148965503038455812),(302,135255501054133),(303,436895897663053884),(311,139103322202327),(324,15504023768),(328,68725987008565),(332,609136020532996765649718132870),(333,175926222905385),(334,9335065929424987127954),(336,3547153),(341,869299742987010207),(342,8301791526421677801502),(345,1441187619047604269),(350,122060220833990),(351,3800484181234002763814),(354,32038969482772916761436166),(355,1031444175731146949),(357,1040454672178389088),(358,80273342496835),(359,1139543212245549244),(361,549499634591768623),(362,851279296895164548),(363,887298196832829572),(364,896305396087570564),(365,950348591616016516),(366,124804368744580),(369,1603350193599430733),(372,1603336999258103813),(375,8302021240249243664543),(376,76473413554725100480798929),(379,869298094323679380),(380,116561924366468),(381,125358017388676),(382,125358554259588),(384,6510272591),(389,869298643609600052),(390,4611978777144930369544),(391,252565763055637102945328340998),(395,14832083009),(396,126457663250566),(398,1139543209761308724),(399,227055661408321),(400,13209345994085242626116),(406,15053020595190753755202),(408,923326993851793540),(411,932334193106534532),(413,68723033915400),(414,986377388634980484),(415,712735),(416,8043730788922128744582),(418,132506520846520),(419,551315927096674714156757061080977154342920),(427,5132024103121443089840328007811204),(428,139101979844796),(431,6641282759238216917000),(433,139103590449315),(434,26391030841352),(435,13209454080476299665487),(436,15237470023728966942724),(443,487338849928801524487330248098301910466564),(447,463924094107770948),(451,2535563672762438451610998977085456),(453,76170591758970140204089492),(458,72846230258488446756913284),(459,19931643935),(460,9335115471768325136545),(463,138552692973661),(465,38091746912690274739511429004406053445238100664326),(466,990910679572979859),(470,9076811514592278274183),(471,1035946675980648595),(472,981902380739747986),(477,123160269267102),(479,193520556802127),(483,574473397238435683150463410340),(491,1139536614907355324),(494,9335065932723589333078),(495,122060220833927),(502,1139536614571745468),(505,4612235513111626752041),(506,626466879183592093268825456820),(516,76170813146923921554727125),(517,1139538263839088821),(518,1085495065357181009),(519,5071211537840587720849703134970034),(521,193520556793941),(524,963825851366547497),(527,193520556744781),(533,4612235513112969232461),(544,127008090103977),(545,138553499295956),(546,138553499295951),(547,193520556818449),(557,63473172402018691619650015179443634207),(561,18445188631978360631351094354817597470),(563,4362584117),(569,227055460081702),(572,227057339187265),(575,1585320401323090000),(576,193520556818511),(581,72846562322417916627828896),(583,40878649520430228065156597014517457057),(593,117277168147375130568622084),(595,270245117116448776),(596,121504424009788),(599,68726725189685),(601,6778708053),(602,1139534415078768788),(603,4523492387239660730238015038914696),(604,8892393620598513016977),(612,9335137996364336988305),(614,871594416375427372147363979282),(615,1603340847884836949),(616,131407277514886),(617,1139543212245614760),(618,8389402689),(619,127008090005673),(622,8781695141198728511496),(623,118211795779732),(624,1026939476591943827),(626,1085494519158710445),(628,154487893975119),(630,9335137995816192082088),(639,8892407117650882560162),(641,55531511914504),(642,1531279404348096532),(643,68725785681985),(644,307042075775561167789715668996),(648,227057339318337),(649,1639370194458083372),(650,56630687875110),(652,999920077985456290),(653,1013430327111753888),(659,229254349103186),(660,1085497268139057319),(661,16912449632),(662,1013429226996031635),(666,626470506366834265832541364386),(669,35738288988177),(671,131957436039342),(672,131407076245678),(687,132506520920279),(701,5111776359163658860515331640180904),(702,9335165015764084891833),(703,131957436039359),(711,139101174472756),(712,76473265944738765915865238),(713,1135033014608896124),(716,9076816018191838306482),(717,15571017941),(724,117659824472085),(725,1013431976446238880),(726,76472859994754359898685599),(728,3800484180132679155720),(734,139103724937379),(735,8892393620597372477615),(736,9335160511064878801074),(737,3726481021160122384392),(741,8892199942722308792465),(742,9335115473968623616188),(743,186923486978116),(744,180326417072145),(745,3449113),(746,1751958533056086060),(747,1842148723640483846),(748,76471494521307306263740424),(749,68725651284028),(750,13209309965288424874031),(751,176474837819428),(752,563003285440045109),(753,19931840550),(754,153937332576297),(755,2550390792),(758,292768064666238984),(760,3514649),(761,3547417),(762,3318043),(763,3416349),(764,9076798002144061571207),(765,51681409073190),(766,262463237744553761983627837444),(767,9335034403677772824780),(768,1035947775090065607),(769,16175128792),(770,9335165022911514181800),(771,436900847076171846),(772,3547285),(773,67076719607839),(774,2150158273491421307821162794336277),(775,135254427312297),(776,1139536614907355284),(777,235851083325460),(778,3481897),(780,1139528367697362984),(781,13134536697925339521029),(782,14942340130748496445506),(783,14610298737421724516418),(784,963886875268530217),(785,1842030525603495980),(786,32038674262801896899411984),(789,1044927478298738728),(790,981901280825409620),(791,20669964324),(793,3547445),(794,4362567733),(796,47832916811784),(799,2547720),(800,1860114204955779159),(801,80273342496875),(807,3547457),(808,8892344072205310886047),(809,3318085),(810,12080816263),(811,1008905279020638229),(814,162734633459748),(815,8389304373),(816,210015110414401),(818,756685010740740136),(819,129757943210147),(820,9298118379386046562428),(821,8389140533),(822,9335137989765656592546),(823,76472859994754359093379231),(825,828761849185280148),(826,484582861833040975446227158294701095272469),(828,9298289548613520146631),(830,1612345298226176041),(832,3449175),(834,609138741206458775317888958597),(835,37782842964560689658077225),(836,5132043913184570748967629949927592),(837,1026900988382969956),(842,3514721),(843,954843394345042004),(845,864771401797632064),(846,1134987379439861884),(847,131951194325124),(849,563005485268770893),(850,8302030245798761267240),(851,3481957),(854,3449191),(856,1139534415481471191),(857,3481959),(860,114859759342613973703311405),(863,274854729019115366590001463342),(864,1139534415615606868),(865,56629211242504),(866,4095636594410358423596),(868,187472437223465),(869,963850593599782998),(870,1035908187637710950),(871,1008886589873487968),(872,1139532216055480416),(873,1139516821281816738),(874,1139543211574493397),(875,9335097462319832858797),(877,35738289045524),(878,101166882300067),(882,886464203846024866999950450725),(883,1540401503775940670),(889,76472970819351584565772492),(891,1044941228771451043),(893,74357239909522245436981382),(894,8560320691626237665413),(898,130307430326404),(900,74357239914028594649202823),(901,86871553228933),(902,131956026753228),(905,1085473624411111560),(907,1085495065357164625),(915,391859901523525685),(916,563010433473847383),(918,72846340956972236466946222),(919,76473413554725100480798868),(920,193520556802065),(922,135255501316309),(923,15571026135),(924,20804182047),(925,609138741206458775317888958598),(927,1108013067185864867),(929,169333179719716),(931,132505581297833),(932,2941239),(933,126039851738173837559758901),(935,463918596079779860),(936,828761848245551251),(937,1035949974516048078),(939,1139534415213011092),(941,1108018012437782697),(944,1139543212245549240),(951,188022998622278),(954,8302007727800893153440),(955,84628718488138369597014082),(956,59152694578462176571797440854736879652),(957,67133782259533500216765199228315729985),(958,436896996973330492),(959,8892357587952733921380),(960,1139536064413335652),(962,237502699782209),(963,1720442134777831503),(964,224868919058498),(965,56631627259945),(966,12618072902607330533415),(967,2535563672459985595237813312790574),(974,1878056575655444533),(977,31133566403653505653219348),(978,188022998655063),(980,7859141737249454235781),(982,8892344075504718643407),(983,71335183677961894102401192),(984,169333179719730),(985,6936804533563708219540),(986,5570371591),(987,15571099863),(988,127008961519655),(989,6912925737),(991,9335137994716076212392),(992,9335137994714465665188),(993,21542658055),(999,67077591801916),(1006,68916741670855886916214916),(1012,25636487227),(1017,436900847075794964),(1021,138546787311701),(1025,262474118076930293647676858374),(1027,1612356293946564646),(1029,175926223011871),(1030,51682885509161),(1031,3547447),(1032,2892057),(1033,68725987008577),(1034,210015110283326),(1035,1126026915805282482),(1036,188022797295635),(1038,3416421),(1039,51682885550100),(1040,51682885550088),(1041,8855446079355463712776),(1042,1139543212782297220),(1043,1387155418836803634),(1044,169330495422517),(1045,3383639),(1046,1032497610029993782376032542788),(1047,3383607),(1048,2547993),(1049,4161183764),(1050,1108004268541968436),(1051,132506252402857),(1052,3416445),(1053,11437458741348236861444),(1054,2293777),(1055,4612235516962065334364),(1056,4612235513113774637133),(1057,170428664692767),(1058,1134975281657454645),(1059,29058572296),(1060,138553969016956),(1061,139103322153144),(1062,1819630178432196649),(1064,23690199102),(1065,1139543211641364661),(1066,188022797295667),(1067,9335115471769868869780),(1068,131956831084585),(1069,5839167519),(1070,3383679),(1071,3137917),(1073,9335101967018099015767),(1074,56630687834165),(1075,1139542662221308052),(1076,9298194909237791236104),(1077,7859209291242790887558),(1078,139104798736604),(1079,1612349146651205702),(1080,463926293131092053),(1081,132505648242857),(1082,436900846740570182),(1083,3137889),(1084,18858614837),(1085,549490835948290108),(1086,3121461),(1087,9335043392732535292066),(1088,68723033915423),(1089,3416405),(1090,454892702778335252),(1091,23623114829),(1092,9335137996365948010692),(1093,68725987065909),(1094,76171219038349435975631020),(1095,50583239548948),(1096,135256105328856),(1097,5132014198391870860210784898973858),(1098,1139543212245352635),(1099,1720563081526624343),(1100,3579082728199984545812),(1101,210015110414398),(1102,1013429226996031622),(1103,274849892430330135542183084076),(1104,210015110283329),(1105,176480005636158),(1106,107606942186589563183054925),(1107,2629943),(1108,15385147558010427047996),(1109,1112492474403037332),(1110,127008962543780),(1111,21475369008),(1112,1603338098971279396),(1113,169330495365156),(1114,1139543212245614780),(1115,262470492037476332793191841836),(1116,14497276088),(1117,959370087072440467),(1118,35738154827784),(1119,1139548159443738805),(1120,1024053),(1121,53332488675393),(1122,125358352932996),(1123,14430150840),(1124,227055460081726),(1125,3416373),(1126,1139543211641512124),(1127,68725986730020),(1128,2924885),(1129,139104328777815),(1130,3514709),(1131,135255500955817),(1132,29058818110),(1133,609139043437913678974645813416),(1134,609139043437913678974645805224),(1135,3383655),(1136,70124671222156655263531144),(1137,9335137999664684245200),(1138,51682885140499),(1139,9335052421375286984858),(1140,9335065933273479381197),(1141,15384967400829514850324),(1142,27716730945),(1143,626472017155223446638296465541),(1144,1387155418031472676),(1145,14020088513049668362285),(1146,35738154844198),(1147,68727664812085),(1148,68725986730034),(1149,8389402677),(1150,21475369020),(1151,222655533981702),(1152,208915598639164),(1153,170428664791078),(1154,210014909087809),(1155,226503757905980),(1156,11363649248705133256724),(1157,563000535318773820),(1158,5704687647),(1159,8412670166289969750057),(1160,14906410421716555104300),(1161,68725181546504),(1162,8412679167448890220630),(1163,1139531658782220329),(1164,9335047913926496157736),(1165,463926293265309734),(1166,562997787882020929),(1167,9298185902040080097321),(1168,3449161),(1170,2251609936497299083896645445173292),(1171,8412679160297299820596),(1172,8412170214506005798953),(1173,626470506219354899282011005112),(1174,9335079442971306139816),(1175,1026874047126208553),(1176,1139514621721690274),(1177,4612235510914550038588),(1178,4612235510914415722556),(1179,8412170214506005962793),(1180,864777995578507317),(1181,8412724156710349348905),(1182,2293801),(1183,9335097462319832735908),(1184,1026940575633997924),(1185,170428463489062),(1186,175926222889001),(1187,477434892654125097),(1188,1139538264577286231),(1189,8412724196293506408501),(1191,138551351550127),(1192,15436906723),(1193,6198817633038575771678),(1194,1531292599561494613),(1195,1531278304836354068),(1196,132506654875829),(1197,1531277205324841013),(1198,98966181159044),(1199,74357830281905344559308969),(1200,1026926273861558336),(1201,14611406631727425896514),(1202,53171270007003704406999214110458347561),(1203,127557778972856),(1204,127008962420905),(1205,4612235516959917588540),(1206,15503728809),(1207,120960709206212),(1208,1265580220942393389),(1209,9335097462319832539309),(1210,76473413554725100480798880),(1211,1135030264285364316),(1212,188023401275474),(1213,5369282568),(1215,193522435891294),(1216,226507784724574),(1217,3514697),(1218,2695465),(1219,8560329707624404197540),(1220,9076811516241478590614),(1221,1387137825308483604),(1222,1531279404817883156),(1223,6510272597),(1224,42041683446971061919678080153808175272),(1225,21476286529),(1226,186923755470933),(1227,4706086072895540253909463344054357),(1228,954855486757838888),(1229,126457864577158),(1230,11275468809),(1231,434207),(1232,4161060872),(1233,72846340790325854235574436),(1234,175930249584702),(1235,1044962115532365911),(1236,1531305793096949828),(1237,8389509185),(1238,8302007728900270465183),(1239,963875881763061846),(1240,1134999469436674088),(1241,1711498158918287452),(1242,963862685744357416),(1243,436895898468384788),(1244,810740302507319336),(1245,35737685008420),(1247,1819512527936528430),(1248,1387141674538803220),(1250,27716370470),(1251,18858000422),(1252,27490340995080),(1253,563017030140936257),(1255,56630687997972),(1256,391858252256002086),(1257,68725987065921),(1258,8389320789),(1259,50583239802900),(1260,436899747497435206),(1261,18790916104),(1267,21542453286),(1268,2547732),(1271,6912925781),(1273,1720443782971269151),(1274,50583239688212),(1275,562996688168910868),(1278,51509735027119074660946957828498800644),(1279,19931496456),(1280,8523404687681584226503),(1281,162730942472230),(1282,1139540463198052540),(1283,463906498968625160),(1284,186925366042709),(1285,74659729681894428019957924),(1287,15101255864),(1289,4026966036),(1290,18791702536),(1293,20804157471),(1294,491573),(1295,135255031455928),(1296,16175128760),(1297,127008962560166),(1299,8523409190731657134287),(1300,9076811514592278274246),(1302,9335183037310225391812),(1303,423386197755600916),(1305,414377899525832712),(1306,7121289990347775271057),(1307,33551491928950896100589612),(1310,9335137999663073304749),(1311,463921344993206292),(1312,2891817),(1313,454910296172298248),(1315,35738289143828),(1316,1013431976379171014),(1317,123709488111797),(1318,8892344075504450134176),(1320,8892344072205848141984),(1323,549499634189058140),(1325,1139548160853319868),(1326,1035945576267300947),(1327,131955757473863),(1329,1535796200598241372),(1330,1022420481855627428),(1331,8302025743299115630788),(1332,1035951066040688711),(1334,1612345298226176038),(1335,81923415244853),(1336,454911396824817684),(1339,1135033556780195901),(1340,53332153065480),(1342,9335115476717939490980),(1343,1135032458745126981),(1344,53332018757640),(1346,76473819383094722090934476),(1348,193522435891277),(1351,5369266184),(1352,120960709206164),(1353,4564077015301645584507787325751447),(1354,563003286044246078),(1355,53332421550142),(1356,23623114843),(1357,20804255763),(1361,55528894382121),(1362,1603336999258464292),(1363,1612345298024710185),(1364,1612345298226036777),(1365,871547268379142867151990833196),(1369,981897982156210240),(1370,210027525054511),(1372,18790817799),(1373,3137817),(1374,1585335794821406800),(1375,208915598762076),(1376,210014908588079),(1378,37480722203628425615786028),(1379,37480722203628425615786033),(1380,32038895664264827462058000),(1381,20804149295),(1382,103908211408916),(1384,2293767),(1385,8892344072205713907872),(1387,9335137995816192090209),(1388,1139529465934028968),(1389,53332622835753),(1391,1720568579890094159),(1392,175930249584699),(1393,108312969494662),(1394,9335065929974743072916),(1395,1139548160853319900),(1396,193520556802079),(1400,3514388),(1402,1720568578346590287),(1406,76473782548131927001776290),(1408,269902968788186869195566759980),(1409,14905446628855839596585),(1410,981902380337037398),(1412,2398355979150169522184),(1413,8412679160296561352741),(1415,210560839303228),(1417,995342251456626696),(1418,1134999471584419880),(1419,623994323909329235074583462020),(1420,53330877489160),(1421,1008926177124515936),(1422,8412688192243149996164),(1427,68916815471344631917691028),(1428,74357129233564152391516306),(1429,1603411766384828484),(1430,609136020532996765652402487430),(1431,64683730018394713165889576),(1432,4612122919274464075836),(1433,1026940575633998021),(1434,1035947774888738918),(1435,197366498344998),(1436,14942340134597927993410),(1437,14610298741271156064322),(1441,135256105328824),(1442,129757876101316),(1443,9076770979996407218326),(1444,7859128219301800099880),(1446,130857387728993),(1447,15504023736),(1448,37480722203628425615786021),(1449,4058747620860099223622),(1450,1139543212245614776),(1454,436900847076204631),(1455,68725987041367),(1458,11363649242107862130708),(1459,169328817643540),(1462,32988906012692),(1464,532533),(1465,105565801316527),(1466,53332018757673),(1469,990910679573217413),(1471,6510256196),(1472,68725181521980),(1473,8389304385),(1475,170978420686879),(1480,981897982156013608),(1481,131953475624981),(1482,71335183677961896250147013),(1483,169337474687026),(1484,463924094242054224),(1485,9076870068535266394151),(1486,35738154868772),(1487,9076870068535266394247),(1488,270245117452124180),(1492,18790645777),(1493,153937332576273),(1494,170431215026217),(1495,56629009915912),(1499,5704785973),(1504,262472003526792244405962391596),(1505,68725987008597),(1510,4362567700),(1511,132505648169129),(1517,619039843558363570424115511442),(1519,1108011416911544489),(1520,8892344074404938490016),(1522,1044958273215299768),(1525,1477234008789229576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2678450 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc63f181550ed1 0x37a04ac6210fad 0x139c3e887f51002 0x8426b87710056) (w 0x4943428b168057 0x5143fd40dd8942 0xae015807e828b 0x259203fc8d30fbd)) (q (w 0x1fa42e482b90396 0x17a42f8885d0c9a 0xbce49e829f0002 0x244a015c6030055) (w 0xbd658d814905be 0x1a0411c87b907b5 0x241437886eb101e 0x23643784311853e))) (q (q (w 0xc4614f89050622 0xc443ae80f70f21 0x1634120852f135e 0x122a189c0211442) (w 0x139c2508577091e 0x904276852b0626 0xac1ff80211442 0x139c25089868627)) (q (w 0x205c33c857a862b 0xccc1d88315043a 0x90439d800d01ba 0x3762bb84e70942) (w 0x148c21e82210b75 0x16542ff4335927e 0xd3643f85b90a7a 0xd3421a85af17b5)))) (q (q (q (w 0x22b45a2821d0442 0x3744b9833505f2 0x128439d800d000a 0x90427385770e7e) (w 0x1e4401a879281bb 0x37403f8124843b 0x139c01085770482 0xc4c5a7802b07fe)) (q (w 0x3762c6831080ff 0x6cc285827912d5 0x842c6829f0fd6 0xbd2092c02b07f6) (w 0x14e40c282070b32 0x4943f584e50256 0x1d1425085770a56 0x25a43b380610f8e))) (q (q (w 0x49601583fb0042 0x1e5409284ed0fd5 0x8403f83fb12d2 0x37c3b3407f8056) (w 0xac1fd87ea824b 0x288412081248257 0x1f1c3f380210256 0xac1fd807f0fc6)) (q (w 0x2ae402b85fc824b 0x17cc570829b1536 0xa7c000864f101e 0x90451087de80af) (w 0x8425984190eca 0x1f5c01a81448257 0x49403f812b0f2e 0x1842f580b28257))))) (q (q (q (q (w 0x203c2978784828b 0x154c24d8235009a 0xa7c27585770ab6 0x203c3788660809b) (w 0x143c2a3883b0a5e 0x6ce14f84eb0a16 0x12b4085863f1075 0x167402682e90366)) (q (w 0x1843e4814f0f9a 0xa7c29d86ff0726 0x14e4360866c809b 0x13429584dd0a6e) (w 0x842758a21053e 0x1f1c03087c50e7a 0x1363e88145103a 0x1d8c1208a210fa1))) (q (q (w 0x4940958791009a 0x1e4a026c02100fe 0xba203fc79507f6 0x20e411a81310ab6) (w 0x1ba4327880f103a 0x37448287e30de2 0x37614f858d0fce 0x374030852f09b9)) (q (w 0x1f543ca8767053e 0xff43f584eb07f2 0x175a06ec02b009a 0x10c419682b70f86) (w 0x1f9c000826112ee 0x116422e829f0b3a 0xfe43ea87950a0e 0x496015804d07fa)))) (q (q (q (w 0x1b3c5cf82790405 0x49445d87b3013a 0x9042c6879512be 0xac02683fd09d6) (w 0x1ba095c5770042 0x494114406f810a 0xa7c095857100de 0x1e5401080dd0482)) (q (w 0xac02683fd0fd6 0x145c07c84d280df 0x14ac51082410032 0x1f5401087eb00de) (w 0xac02683fd07f2 0x1be01082cb009b 0x13401089590fa1 0x2754015806f07fa))) (q (q (w 0x1d544b688930a56 0x13411f8b4f12b2 0x376015806f0042 0x2d3c06e80950ec9) (w 0x1bc52583fd12da 0xac010804d047e 0x8411f8b4e809b 0x1be010804d02aa)) (q (w 0x1bc01089590ee1 0x269c128406f92da 0xf541ff80211292 0x13423b802b00de) (w 0x1a6423f40dd92da 0x1bc1c2883d0be6 0xc6c1d140f9809a 0x11ec2aa85590702)))))) (q (q (q (q (q (w 0x20ac34c885507b2 0x17a42f98453060e 0x1c944118a790bd6 0x1fd408c8061127a) (w 0xf5423b88010ee2 0x256411f800101f2 0x13403780dd09ce 0x944214802112da)) (q (w 0xf541ff80dd10c6 0x13423b802b00de 0xd02037c02112da 0x13ac32040dd8022) (w 0x3e6026893d0bd2 0x213444387a50c39 0x1a6407c879f1002 0x17c42f9882b0c9a))) (q (q (w 0x18449e8a790bd2 0x3e6026806f0002 0x1bc3ae831f0099 0x2cc043817e824b) (w 0x187c09285e9015e 0x2d72092c76d0002 0x230a095c44b082e 0xc040958125084e)) (q (w 0x13403780f90eba 0x2b5c4d787e081f3 0x24545a6852f0fbe 0xac01083ff01f2) (w 0x3e6037804d08ee 0x49654082e105e5 0x1844d588050fa6 0x4c60268b4d0a5e)))) (q (q (q (w 0x13b43e888010249 0x18401583f90262 0xf540aa8b4d0a5e 0x496026802101f2) (w 0x2acc0c282070b31 0x1e7c29b85390292 0x2a0416f88ad0246 0x2d3409287330f22)) (q (w 0x15dc03081550942 0xf54026806f0042 0x48e01580f907f2 0x1dcc021858d0f9d) (w 0x1d745a684ed0a5e 0x4c64cc8b7e824b 0x11dc01081250062 0x1d8c02683d500de))) (q (q (w 0xac07c83f90246 0x27d2015c1230ee2 0x235c010403185ca 0xac2778577009b) (w 0x17a406580ae8057 0xc6211803080df 0xd5a065c007033d 0x7ec11b40f991de)) (q (w 0x7ec2d485c28247 0x25b43b280610fae 0x496015820f036e 0x6dc0928b710f25) (w 0x1d2a092c02b041e 0x14b40cf41458822 0x16e440b81bd04a6 0x17fc2ca840715ce))))) (q (q (q (q (w 0x1284243807106f2 0x83c09283ff09ce 0x1c6a0a4c5770056 0x15fc074882f0e72) (w 0x12c5cf80470c52 0x6f4130889d1052 0x165457380810b72 0x1f1427384a10bfe)) (q (w 0x83c0db812507fe 0x11e0a485770056 0x3a61ba8b9b0245 0x3a4511812f0245) (w 0x9844148629105e 0x139c25085770b72 0xac10781b70f8a 0x2434077871a8247))) (q (q (w 0x136c0388143048a 0x48c2cb81850a7a 0x2d3c3e28741008e 0xffc27384a10dae) (w 0xac10781b7024a 0x1ba410240478aee 0x9843c988eb053e 0x16d44b6815f05be)) (q (w 0xc543d78b450b76 0x128436b80470a46 0x6dc3e2809709ce 0x4945a7802b041e) (w 0x12845ca8b44808f 0x57c344407189ce 0x20bc0748a2309b2 0x15dc08388b30c52)))) (q (q (q (w 0x6dc3e284e70942 0x1c6a074c02b041e 0x1ce40cf825901c2 0xec4054880f102e) (w 0xef400380050cf6 0x3a445682df05f2 0xf7403885af0102 0x10d421e848d02ee)) (q (w 0x25c5a780470822 0x6dc2bb87c507fe 0x494250802b041e 0x1f5456b87de808f) (w 0x6dc092804707fa 0x288a023c02b041e 0xd5c1f1852500be 0xfe419988e700e2))) (q (q (w 0x15cc27384a1008e 0x83c0cf80070416 0x148c2da405f8056 0x17e2b6805f0e1a) (w 0x217447889050f21 0x7ec2f585e91196 0x2b443e6880280e3 0x240c478818b04c6)) (q (w 0x203c31988af056e 0xa7c48286f10c9e 0x162c038879f03f6 0x25b40d283e1102e) (w 0x41c29f81bd029e 0x1c3429183151322 0x15dc262805f0b82 0x14bc1fc802b041e))))))) (q (q (q (q (q (q (w 0x11c27384a1169a 0x1c65b8879e80bf 0x205a040c02b12da 0x148c2d783570196) (w 0x6f40b983e10f5e 0xac10785770a7e 0x139c250804707f2 0x17e5a6805f0102)) (q (w 0x11c1fc811d09d9 0x2dc43ca40818b7a 0x20402f896d0153 0x17e015804707f6) (w 0x1eba065c0f90e19 0x17c065852311ba 0xfe4015820f0aee 0x20427384a1008e))) (q (q (w 0x12842bb88da80bf 0x2a2065c17d09ce 0xfec015853f169a 0x17c065896d02fa) (w 0x38a02fc0470102 0x4bc11b863d0be2 0x83c02f8a011446 0xfe41fd802b03f6)) (q (w 0x2dc43c8405f808e 0x206023802b07f2 0x25b43b1806106bd 0x7ec10787c90102) (w 0x17c02383f90056 0x17340f085ca8103 0x7c441484c904c2 0x2a0433d899d0c66)))) (q (q (q (w 0xb944c689530e56 0x2a621180970036 0x1ed441482690219 0x20bc10b895b0742) (w 0x17ac2f488cb1106 0x1fc43b48061016a 0x7ec000890d0152 0x11c1fc83fb012e)) (q (w 0x13ac015808100be 0xac4b6894b12da 0x20402f804707f6 0x32e5db87948153) (w 0x2a406580970061 0xac02383fb0102 0xc45b887968063 0xc6015805f0152))) (q (q (w 0x1fd2023cbb70f3d 0x11c4b687710036 0xac02f80810062 0x7ec55187708063) (w 0xc422086030056 0x1e7c5b8802a808f 0x11e0188603008e 0xc430182890fe9)) (q (w 0x20c42f24031808e 0x17e0778230808f 0x1ce2040c9e90e71 0x23dc01540a9808e) (w 0x1c9c3b240cb8b1a 0x90c0f540e18ec6 0x1743b9870f09de 0x38e018805100c2))))) (q (q (q (q (w 0x2a0416f88ad14fd 0x22cc3d0810701c6 0x1f4c5788631104e 0x23c01881fb0196) (w 0x230401540e38056 0xc4071852b01d3 0x10e41638b3281c7 0x262428c8a930866)) (q (w 0x180c3aa8577004e 0x1c9207cc3a7144e 0xac07c846b0e72 0x18a441787df0c06) (w 0x180c01581fb0f62 0x180c3f540f981c6 0x3e6018852b01f2 0x3e41fe83f90fa9))) (q (q (w 0x32c3f040f981c6 0x2122086c0f90062 0x3e408683f90196 0x2d9a065c03101c6) (w 0x9fc071c5a510fa 0x1dca07cc58d011e 0x2f43d0896d128e 0xc4015852b100a)) (q (w 0x82015c0e90196 0x119c01040318482 0x1d4205ec29f0482 0x28a2065c2410136) (w 0x25c51f40e98af2 0x1bd406d801e821b 0x10442a28731038a 0x86c57e85b90b6e)))) (q (q (q (w 0x1614395840f040e 0x4762bc858109e2 0x2faa00fc1e9003d 0x19b2091c6f5133a) (w 0x153406d85af038a 0x165c09181e9003e 0x266c0b084d1023a 0xf9c01582ff0e56)) (q (w 0xfa42bc83e50b02 0x28c33286990cc6 0x267458c401f8096 0x1754251404b8dea) (w 0x4ec4cc82e70c62 0x9f44e8874f0c26 0xe74422809704d6 0x1db43b1861901c2))) (q (q (w 0x36e3b2830503f6 0x142c2d085bb0ee5 0xef426782610822 0x25c441881d0f3a) (w 0x47611f802081c3 0x16545c8838d0a69 0x14343b985b50b76 0x496285872b0686)) (q (w 0x8404785eb015d 0x5c20a1c4d3125a 0x33c10a8195049e 0x50c2fb88cb01a2) (w 0x6941308021011e 0x134c08b85bb125a 0x142c395876d0ee6 0x50e01088fb022f)))))) (q (q (q (q (q (w 0xe1424182a10d31 0x8fc39581290dea 0x52430587108293 0x45e08b858d0286) (w 0x1da4496850d0ee5 0x1d944da8b988287 0x8fc0a18b430af2 0x50e1a4802b0ed6)) (q (w 0x158c3d781970979 0x5260158b4309e2 0x26742e888470cc5 0x841a781250dea) (w 0x23e43b941258286 0x7ec092876909a6 0x45e08b81430042 0x181a092c9550ec5))) (q (q (w 0x18ac4da8143860a 0xac3b584f10b36 0x9b451b41558766 0x24cc42089d90a1e) (w 0x26d41828729107e 0x10a42c6875f0eca 0x820afc02b0ed6 0x5c6463823f11ee)) (q (w 0x5c40af81550ed1 0x1d920aac4290b1a 0x57e5a185791786 0x19dc3538117099d) (w 0x8fc0af8769024a 0x1d8c221865f0042 0x1dac2ce842902aa 0x1d8a08bc7670056)))) (q (q (q (w 0x1f7414c41258262 0x24641dd865516f6 0xac5c88753164e 0x1d941fc83a70af2) (w 0x172c09141318032 0x85415e826105fe 0x29c46580bf08e2 0x1414a85eb0bde)) (q (w 0x1f7441980af000e 0x7ec047813103ee 0xfe411f88350daa 0x1d942bc88c7074e) (w 0x12943b987670032 0x26e2091c767024a 0x70c160828b01ca 0x1d8c16787610382))) (q (q (w 0x24642a08403080a 0x15241aa83711722 0x134c28b809f0aa2 0x1dcc091876909e2) (w 0x27e08b802b0e56 0x52a072cb7b0cc9 0x134c03240498092 0x45e11f83fd0876)) (q (w 0xab402f8a511721 0x38431b87390e22 0x157c137876905ca 0x45c3b1861907f6) (w 0xabc04f802b0ed6 0xca2091c23f0042 0x26b41be8393133a 0x18dc32d87390e22))))) (q (q (q (q (w 0x157c3b482e501c2 0x1dac1d980db07f6 0x8fc010809f0056 0x2b4c3288b9081b7) (w 0xabc38882ad05de 0x1d8c1fe888101c3 0x7ec091877301b6 0x36e04f823f0042)) (q (w 0x208402880771339 0xc141c4849706f6 0x1d9422f802b0ed6 0x36c1fe80e1118e) (w 0x23141e54077813e 0x1dc352849916f6 0xff41a28a1f0aca 0x208203bc09f01b6))) (q (q (w 0x117c03b80f1133a 0x231c0708765060a 0x27c015876b07fa 0x283c3b2407781b6) (w 0x27c15782ad10b6 0x38603b876301b6 0x48e04f80db141d 0x1d8c091885b0ec9)) (q (w 0x10bc086412380ee 0x283c3b286190ff6 0x48c38881e70042 0xac3b5872b01c2) (w 0x1dc3b180db013e 0x27e16383ca80ef 0x25fa03bc0770ee1 0x2443b140db936a)))) (q (q (q (w 0x1d740218b8081c3 0x1674021410d8b3a 0x2e4421e8be08247 0x11a43d6412594a2) (w 0x52e1c788e88263 0x99c2f48a370a21 0xcb42ed878904ee 0x10844e9844d08aa)) (q (w 0x1dac3b6875f0ec6 0x1dc3ae858d0056 0x1d4c22489ca82ab 0xac1a1832f02aa) (w 0x55603b875d0b1a 0x1bc432780431015 0x21bc33a80ae82bf 0x1dec2f9881d0d5a))) (q (q (w 0x171437886e90dd6 0x242c13b8267146e 0x2ce414f84210b1a 0x5c64e9844d08aa) (w 0x36a0aac1550ee5 0x25fa06dc64d0d2a 0x25c445b8699089e 0xa5c041812b0be6)) (q (w 0x36c15b82bb0352 0x1db43af81230852 0x20e3b280770eba 0x17cc415881902a5) (w 0x1db44bf86990d1a 0xac3b5834316be 0x1dcc0aa89b50eca 0x1dcc03b810c81b7)))))))) (q (q (q (q (q (q (q (w 0x202c15188a282a7 0x11245c8846f0e22 0x1dc3ae81b503ee 0x228a0aac3a70af2) (w 0x5ce40582a308ae 0x2945a4866b0041 0x1d740aa81730e22 0x54c3b180770246)) (q (w 0x20a0a9c0db0ee6 0x10a406884830696 0x17dc03b80850246 0x2bc2f986990bd6) (w 0x4343b14083810a 0x20c0a983f900ee 0x15401b40838ee6 0xac3b5876d0ebe))) (q (q (w 0xde03b84210eba 0x248401b808b0645 0xb8420f83810d22 0x1dac3b6875f0d46) (w 0x108403b875d0056 0x5c201bc7730656 0x1db4015876b0ebe 0xdc3b980770eba)) (q (w 0x11c45c840378ec6 0x1c44204840300ab 0x1d74015877300d2 0x104406d847700ee) (w 0xde04180371522 0x2cba034c2090041 0xdc58a80770086 0x46c01040838ee6)))) (q (q (q (w 0x34611380208117 0x8206dc22b0041 0xa0c010410d8452 0x54e11680208237) (w 0x820aac22f0041 0x88c010409b8136 0x27604e802082e3 0x820b9c2250041)) (q (w 0x47c0104177847a 0x65610f8020823f 0x820cfc2070041 0x48401041a9850e) (w 0x6ce10782448243 0x4b2093c20f024d 0x884010412d841e 0x6f61478020836f))) (q (q (w 0x820e0c6730041 0x299401041c39262 0x7862708020838b 0x820f5cb490041) (w 0x46401041298252 0x7c617b80208233 0x82101c8bf0041 0x1ea4010420584ba)) (q (w 0x82610787be840f 0x8203dc07b0041 0x83c5b9420b90d6 0x87e10786568437) (w 0x82110c20f1725 0x22ac010419b8336 0x89620580208447 0x82113ca0b0041))))) (q (q (q (q (w 0x83c30241f983f2 0x8ae56c80208453 0x1b2032c20f00c9 0x83c1fa406d841e) (w 0x8be4708020845b 0x8211ac8530041 0x1bf4010423d8cda 0x79e0f38020847f)) (q (w 0x2572120c20f0729 0x83c14e4245841e 0x9461d28020849f 0x82129c20f05a9) (w 0x268c01042599496 0x98e45d802084bb 0x82141c20f0fb9 0x1d6c01042878b5a))) (q (q (w 0xa2e10786548513 0x82147c3c70041 0x20b401042978cd2 0x61e0c380208533) (w 0x82065c0cb0041 0x83c0a4401f803e 0x52601587ca8043 0x22da107c1090431)) (q (w 0x276a0aecb0102ba 0xa86380829d80ba 0x1f7a156c7b10fc1 0x2d943eb84c309e2) (w 0x86408385b303f6 0x934564421984c2 0x33c4a1815b0ba2 0x17dc4178615017e)))) (q (q (q (w 0x2d42f585e90bde 0x1f5410c82df00c2 0x20a40d287c50876 0x1d043ed82610da6) (w 0x104401587d9026e 0x474157808f1316 0x1602067c2430eca 0xb3c27882290786)) (q (w 0x1f5c121811d0fbe 0x4740fd808f16ca 0x69606782430eca 0x85c08387c10fbd) (w 0x4740fd8b650fae 0x296a10bc2430eca 0x85a10cc4f1145a 0x47404780cf034a))) (q (q (w 0x696047811c819f 0x1f5c06782090fbd 0x4740fd81a50f46 0x1f6416f82430eca) (w 0x8dc31b88cb0056 0x1d9409b811d03f6 0x33e01587d90486 0x23c10a8261042d)) (q (w 0x4740fd86371196 0x4740fd8237019e 0x1f641218765026e 0x271431440cf8056) (w 0x4dc08e81a583f6 0xac3ec82430eca 0x7ec06787e10f62 0x8a415640cf823a)))))) (q (q (q (q (q (w 0x33c58587df1686 0x826317814f03f6 0x104426788d11329 0x85e2db85b90a16) (w 0x8a6337890d0e35 0x69609b81a50411 0xa82104c02b0fb2 0x1f7c0f682c901d6)) (q (w 0x1d940678943052a 0x1c6c31885f10412 0x936314882f0e72 0xa740b2819d0e01) (w 0x18c412685f1025e 0x1d9427b80cf03da 0x98452d419d8412 0x41c0cb84a7025a))) (q (q (w 0x5ac0b2802300a2 0xa545cb82c28047 0xa742f4882f1286 0x4bc0dc80eb0e02) (w 0x6743d887e10046 0x7b42b081fb0056 0x8243b284f7019e 0x20438d4023811e)) (q (w 0x8e3ef808f0046 0x33c10482290ec9 0x33c50f87c50e82 0x1f5c5a187de8103) (w 0x1622096c023019e 0x1c6a0cec5810afa 0x1f620dcc719006a 0x27a114c149006a)))) (q (q (q (w 0x239204fc3f7074e 0x163422d424d810e 0xa8620e8462852b 0x1e1c21284151601) (w 0xab62c685a70b4a 0x28140fa882502f1 0xb2e01a87fa8587 0x7f216ac56701b5)) (q (w 0x120a0fec8cb1106 0x17d421380bb019a 0x115c22a89bf116e 0x20bc4768acb1536) (w 0x9942f585e90bee 0x1f6c52380af04ea 0x79434c80850f4e 0x1b6c14f86090de2))) (q (q (w 0x1e4a05dc29f010a 0x261412d40cd84e2 0x194c001830900a6 0x3ec2ef405380c2) (w 0x24c0448053028e 0xab2029c061094e 0x1914323885d1072 0x7341a885128113)) (q (w 0xd1a07dc2730b4e 0x1b7c37089210d2a 0x2b8431186bd01f6 0x424044829b028e) (w 0x9cc2c6806100a6 0x4dc14f80c480a7 0x3ee35388b08113 0xadc14d894501cd))))) (q (q (q (q (w 0x426104876481cf 0x2d0c0c38a1f0129 0x51e3b287df019e 0x51a0c3c0ef03cd) (w 0xea406e41478212 0x16fc0e140dd8756 0x20ac2288896839b 0x11bc02a41e790ba)) (q (w 0x28c48c80e480ab 0xaf41f88471014a 0x2962bc83f9074e 0x45425581ff0a11) (w 0x18a435082151212 0x9840b8858b08f2 0x127445c85bb0b6a 0xb7c163835b0ed2))) (q (q (w 0x31c1e58033010a 0x15448c83190686 0x1d7c224846f08e2 0xe9c03b875d0ed6) (w 0xac052859d07f2 0x193c4c980728067 0xa4012801f0096 0x27426f877105be)) (q (w 0x231c33281b30ece 0x266c05180490876 0xcc2fc83ef0a32 0xac39580a502c2) (w 0xfe41d380770eba 0x1c053401f8af2 0xe9c5938b1d03ee 0x1cdc278801f0af2)))) (q (q (q (w 0x7aa014c3f90daa 0xce03b875d0192 0x1c4401980290ee1 0x9141d74029803e) (w 0x12d40fa81eb0cca 0xce1fc83a70056 0xa601980290ecd 0xf2c208885115d1)) (q (w 0x1423b83bb05f6 0x15e401485f90892 0x7c38882a3074e 0x1cdc27880770eba) (w 0x5c200fc77107f2 0x7c3b382c3049e 0x1cdc45c84f1163a 0x341fc83a70ee2))) (q (q (w 0x1d72006c029000a 0x10c20887730bb6 0x3403b872b0a32 0x20540918b0e803f) (w 0x112423587110546 0x1dcc03b875d003e 0x3600680370ece 0x21419181631751)) (q (w 0xc141e583cd05be 0xe3c37a899d01ba 0x124c24880ed06fa 0x1d94015876b0f5a) (w 0x12a400fc3fd001a 0x10c03b875d0ee2 0x1dc2014c59d00ee 0xa411d843b003e))))))) (q (q (q (q (q (q (w 0x12441c980f2803f 0x7c1fe80770ee2 0xce0af89f28053 0xa61fe80290925) (w 0xa421d80330ee5 0x1dc3ae801f0e22 0x1daa00fc00d0eca 0x1d743b2802b008a)) (q (w 0x7c3b3800d00ee 0xdbc1bc8546803f 0x13c428b84d31232 0x1d9400c8771003e) (w 0x141c3ae4029801a 0x1dcc00f844900ee 0x3600687650052 0x7e2af80370ecd))) (q (q (w 0xfec07483ad0631 0x134c00f40298af2 0x124401c8600803f 0x1dc2019c56b07d6) (w 0x69c403401f803e 0x10bc0ee40379582 0xb2c03b858d0086 0x1d8c00f87650c32)) (q (w 0xce4014401f801a 0x27bc3b240298056 0x343b187710abe 0x7a01cc02b0ed6) (w 0xe42ce800d0886 0x7f42f581ba8087 0x1dc3ae82710093 0x104400687630132)))) (q (q (q (w 0xb7c12f401f803e 0xb3c13081b70986 0x1dc428b84f10ec2 0x1dcc00f80770eba) (w 0x1d8c01c87670086 0x26a40a9401f801a 0x10e35881248073 0xb2a025c5a10779)) (q (w 0x34070405593aa 0xd44d889f70133 0x343b182cb073a 0x28c03b875c8147) (w 0x26644fa87628147 0x29600f8769001a 0x133c1908ac70575 0x207446f80bf0c9a))) (q (q (w 0x17ac2f485ef0be2 0x12742ec80b504c2 0x147456685ba814f 0x1c4423482a31722) (w 0x26741c980ed0922 0x1dc3ae875f014e 0x104400f87691332 0x1dcc021842d0836)) (q (w 0x343b180a5085e 0x1d9401483fb0ee2 0x244015876b0146 0x2aaa021c00d0ec6) (w 0x1a3c2678aa50322 0x19dc44183810d4e 0xdfc04c898d1132 0x1d9c04184230b3a))))) (q (q (q (q (w 0x1d8c3af89990086 0xac3b5849d001a 0x2332006c01f0ed2 0x1c385401f887a) (w 0x10e0118080800f 0xf5c03bc2611425 0x1dc2dc4081810a 0x21404086f30ad6)) (q (w 0x287203bc43b065e 0xf342b585b904c2 0x1de1fe843b00ee 0x206337833f0371) (w 0x95409687bb001a 0x1eec006408380ee 0x20e04180cf0486 0x29241cd86c9076d))) (q (q (w 0x26b4249836d0822 0x25c1fd846901de 0x11e02382368133 0x3409b81fb0fa2) (w 0x283c03b855f0486 0x2a438f40838106 0x283c121800d0132 0x1dc04187810f92)) (q (w 0x2a404c87208107 0x15e41fd860f001a 0x52401a802b0fb2 0x10a041c0770106) (w 0x6c0068243141e 0x1e2c0064099806a 0x296121866e8147 0x1cf40a487190146)))) (q (q (q (w 0x1dc0418099133e 0x20e0158b3480ef 0x28e01a87bb0291 0x15ac2ca82c700d9) (w 0x145c45a8ae70ad2 0xd436080a30032 0x1b603b8109001a 0x33c051c0230271)) (q (w 0x212c04040a780da 0x2060f682430dba 0x1b2054c45f103d 0x18b2036c0a70102) (w 0x2061c7877f0036 0x1dc31680991281 0x14741cc84988133 0x340408099087a))) (q (q (w 0x20dc137855f022e 0x1dc03683fb141e 0xee01d87f080db 0x10ec1ac83fd01e9) (w 0xff411689748103 0x264160884a8133 0x204199806d00ee 0x266067884a8103)) (q (w 0x1f40428449145d 0x16e4130886707fa 0x264040870d0b2a 0x1f621d806d00ee) (w 0x1ac411680651095 0x19603b807d07ee 0x160416083ed09f1 0xac2bc8a0f0c1e)))))) (q (q (q (q (q (w 0x1b41fd807d887a 0x204014870c8103 0x1642040c06d00ee 0x94c00280070632) (w 0x148c24c835314fa 0x1c3427c843d009e 0xfec137860f0b02 0x1b403b802b0af2)) (q (w 0x17c38640058102 0x1dc00283fb04de 0xd4021400580da 0x29438c4043800a) (w 0x5243dd800d067e 0x19400280430f8a 0x892002c06d0eaa 0x1f4443984f7091a))) (q (q (w 0x5243dd800d0336 0x1412c80050f8a 0x22d41fe86f28087 0x15ac2c78a050a3a) (w 0x10c002843b0406 0x140bb884a80bf 0xf5c00c40658086 0x142c780650132)) (q (w 0x1c2416b40658086 0x7d41fb835904a2 0x17c3aa806502f2 0x10ec10185610ad6) (w 0x10e002858f0086 0x2eba02fc00504b1 0x34154806580c2 0x6e401587d903f2)))) (q (q (q (w 0x1d04002811d050e 0x17c02183b3006a 0x1c0402e8a4280ef 0x66c06880f1020e) (w 0xb9410b800d0ada 0x1f6403b8781012a 0xd402f802b023a 0x142c780430766)) (q (w 0x2bc16282b6800b 0x40c186450bd2 0x4ec14f80350f9a 0x10e1828515027a) (w 0x17e01582170451 0x17c2b081390fbd 0x1410e80430f8a 0xac018884b0452))) (q (q (w 0x10e018884b0f02 0x1b9a02fc0311095 0x20ac02f8149053e 0x98447e8645105e) (w 0x1e4203bc043006a 0x1401a807700be 0x1642168376806b 0x235405a89950a0a)) (q (w 0x1aa42f988df1306 0xb9424e86ab0d42 0x14a40b240598122 0x41c3ef81e309ee) (w 0x1642678aa50a16 0x17c3ec87c5093a 0x1f6c000802b0062 0x1d043eb81c30e82))))) (q (q (q (q (w 0xd602181a9006a 0x2142488449103d 0x13dc182872f05e2 0xff4015819d0f32) (w 0x10e10e87930876 0x140218b710069 0x16e41ac8a84806b 0x12da021c43b01ea)) (q (w 0x9424c84910332 0x1c142a28543160a 0x2b9442b806706b6 0x13e40de81710daa) (w 0xff40ce80430366 0x10ec00c802b1096 0xac3dd8228804b 0x14012809500bf))) (q (q (w 0x19da012c035001a 0x19e4c682e501f6 0xadc2ae85270c8d 0x1de14f826111ea) (w 0x13c425e85690b6d 0x104403b40818a2e 0x1f14493808109a6 0x6cc3b0878080ef)) (q (w 0x2560a782af02ae 0x134c1ee83890399 0x1d0428b808109e2 0xac3ec8095004a) (w 0x13c40124081829e 0x238c44a84fe8133 0x2041c481cd032e 0x134c21d83dd012a)))) (q (q (q (w 0x1d0414f80250a2e 0x53c00287930132 0x1c02040c02b0fb2 0x18c42f88bab0972) (w 0x1f140fc82711052 0x3401a8517048e 0x1404c87930102 0x13c449487d6806b)) (q (w 0x1622040c0350faa 0xf0c1ff40958366 0x2c2c28b84d30986 0xabc04a89bb020e) (w 0x256040814f006a 0x158c2c083c300ed 0x134c28b84c3097a 0x53c01a87d5125e))) (q (q (w 0x1f640408095026e 0x27fc32e40778056 0x6dc3b0408180c2 0x23fc4264095859e) (w 0x18542f8864b1572 0x41c32e80810c2e 0x1f643d387db00ee 0x279c47e40778056)) (q (w 0xa7c042810d04c2 0x8cc29887788103 0x23f445781e50996 0x1bbc35486b50bba) (w 0x204578864d0c7a 0x16e2040c49d053e 0x2662b0807b078a 0x8bc2e980510165))))))))) (q (q (q (q (q (q (q (q (w 0x70c47e81d90c92 0x204097809904c2 0x4842c485670fae 0x1d043d38031009a) (w 0x1f6427b80350faa 0x41c03b800d0056 0x20415780cc8103 0x2060838081173a)) (q (w 0x1dc00680bd179d 0xc416a804c814b 0x13dc05283c516e2 0x2960408077001a) (w 0x81c0b281410d95 0x8d411e856703c6 0x1d04018804d0196 0x20431a80a789ee))) (q (q (w 0x9c40528077001a 0x3404080a5014e 0x2ec111408180ee 0x13dc1388031009a) (w 0xd43ea8077001a 0x2445e6407784c2 0x1de03b80810f8a 0x16e42b08139028d)) (q (w 0x20603b8793019e 0x2960068b0b1741 0x9842c7808f0146 0x1e4c0678b550102) (w 0x163c0f8408180ee 0x159c1ff83c50046 0x33c01a8139179e 0x8e04080770f26)))) (q (q (q (w 0x16cc04780210149 0x1e4c06782610b1e 0x86011808100ee 0x8ac1ff8099028d) (w 0x1dc3c980210212 0x863ef8023006a 0x8e0ed80eb0591 0x43201ac16d0019)) (q (w 0x48400640778b1e 0x28e03480da8103 0x32052c749154d 0x10a449a40a797be) (w 0x2f601587d88177 0x24ba063c4f31111 0xbf2064c68b0f16 0x2de015855f016e))) (q (q (w 0x343dd802b0e99 0x1a7a065c6cb05ae 0x167405b40cd8abe 0x22e205bc69f05ae) (w 0x10c3ab824f02e2 0xbf41fb80b70eb2 0x151a05bc2d7019a 0xac2a080cb09ee)) (q (w 0x2dc16b817b0d3e 0x3361ad8353065e 0x32a067c4f10d3d 0x14419d40dd816e) (w 0x7b412e816703f6 0xb5c0808ae301ba 0x1434e80cf0d3e 0xbea06ec0cd05f6))))) (q (q (q (q (w 0x38c01840cd819a 0x9e42c680850196 0x159434e850b079a 0x13c439a80630cce) (w 0x2b8c16e869f068a 0xb5c06e8733016e 0x3e40a940b7819a 0xf2434e850b0526)) (q (w 0xff405b80630cce 0x2b8c16e869f09e2 0x3740c0810302ea 0xbe205bc0cd05ae) (w 0x1a7c27880cb820a 0x2dc17e82d7016e 0x3363a3869e816f 0x1b3c06680c90019))) (q (q (w 0xbf401586cd016e 0x1eec36640c98d96 0x37606480cd8056 0x14438980450e65) (w 0x32405b86cf15c6 0x1b3406e800d0d3e 0x111a070c2d70056 0x7bc05f80170d26)) (q (w 0xbec182872d064a 0x1a7c27b817b05be 0xac36680dd001a 0x1b3c22880e105ae) (w 0x1bda00bc0c9016e 0xa7c4b540b78486 0x32c16b40c98b1a 0x142c06440cb802e)))) (q (q (q (w 0x2dc3998279097a 0x13c4031869d05ae 0x1a7c16e8ae3002e 0x1eec2cd86ca8193) (w 0x1a7c27880c9001a 0x32c00b802b0d9a 0x5e00b869f09e2 0x1ccc0bc89290d9d)) (q (w 0x5c1b1868b07aa 0x6436540c9801a 0x326064801706c6 0xd8c345864301bd) (w 0x340648697002e 0x2edc39940c98d3a 0x13dc2cd804d0d2e 0x136064869f0af2))) (q (q (w 0x1b3402280250d9d 0x1ccc02686cb0056 0x13634e801706c6 0x1a7c05bc4f7016d) (w 0x29bc26f40c9809a 0x1b2c49780cb802e 0x3400b83630032 0x32439e80050d9e)) (q (w 0x32064c04d0d3a 0x3241658937016e 0x5c1b1868b0d3e 0x1a7402680050d9e) (w 0x2de497800c809b 0x1b2c20884510285 0xb6c00b84df07a2 0xcc419b833d0106)))))) (q (q (q (q (q (w 0x1a7400286cf009a 0xa2404c8bce8193 0x86446386cb0032 0x324537858f023a) (w 0x6634f869d002e 0x1a6c1fe80450d9d 0xcdc19e80830032 0x1b42041c04d0662)) (q (w 0x20c1e584111186 0x6434d82db002e 0x6602683370d3a 0x13dc05b8a6f079d) (w 0xb6c2cd83f909e2 0x5e4367869f009a 0x64365869d002e 0x27d40a285ea8033))) (q (q (w 0x1a7417280970426 0x902041c0190d2e 0x2840064099818e 0x264041868a8143) (w 0x1a7400b82dd0d3e 0x26601881388107 0x3449786fb0d9d 0xb6434f85790132)) (q (w 0x1a7419e85ff05b6 0xb2c02683370662 0x6604180190d2e 0x1d4a026ca090595) (w 0x14cc16940838056 0x2de168830e8133 0x2c02063c4fd0d7d 0xa7c3be40c989f6)))) (q (q (q (w 0x37e48e82ca81bb 0xe1a01bc1ab006d 0x3dc16540e18842 0x3960c68b0081c7) (w 0x842019c5610065 0x127443884cf0b3e 0x2fc372800d02d2 0x129401d86830d66)) (q (w 0x19fc40e88b10e9e 0xb94165839d12f2 0x3ae27b800c81d3 0x32045c08b0019) (w 0x7b400640f183aa 0x3de27a800c81eb 0x3207cc4f30019 0x5dc00640fb8486))) (q (q (w 0x40e0f7800c8203 0x32082c11f0019 0xc400641098282 0x4560b2800c8063) (w 0x49a006c16b0019 0x53c0f94117829e 0x4860a784f8823f 0x12ea091c14f0365)) (q (w 0x5c34f851709e2 0x6600c869d05ba 0x1a6a092c081097d 0x166c07d86970bc2) (w 0x15e400c81250b06 0xcf434f855f1636 0x5c16e8331066e 0x15c3714127819e))))) (q (q (q (q (w 0x642c686430b46 0x137c0b98966825b 0x184186812d0d2e 0x45c21482050d36) (w 0x142c0d08107024e 0x157c25d84bf1636 0x1a7c00b82dd0af2 0xcdc19e83310032)) (q (w 0x68408b40cf819e 0x492093c4bb097e 0x13c4093412581f2 0x5c34f801b0d16) (w 0x142c257412785ba 0x5c06780ff0986 0x6434f812701f2 0x133c025879c825b))) (q (q (w 0x2074441809705ca 0x133c38b83288097 0x19dc01a86a700a2 0x19c4c6865b020e) (w 0x3d407d82e50096 0x642f084210d36 0x1b3434f80eb012e 0x1edc367404b8056)) (q (w 0x3ac096868b0096 0x1a5a025c69f024e 0x3aa025c04b0196 0x1b342b285810f76) (w 0x1a7c00b802b079e 0xff402586cb14de 0x1d603a89108197 0x12c36582910031)))) (q (q (q (w 0x1b2a065c0cb0d9e 0x1a5c04b804b139e 0x12e01586cd0196 0x33409280e90d15) (w 0x12c16e80170d3e 0x452065c02b0d9a 0x4bc2a4888d0342 0x1ca448d80cd8a5e)) (q (w 0x114228869b01ea 0x3ac01881250d16 0x167416e80170d3e 0xac366804b0032) (w 0x49e01586cd0f76 0x3ac096c0310b11 0x49c36783fd0f76 0xac366804b0d3e))) (q (q (w 0x1dda065c0cb0d2e 0x17ac34781278826 0x1a8c172837f0532 0x1a2c36786970852) (w 0xc409287b712ce 0x6432182cd01d6 0x12c16e80170d3e 0x32c365802b0d9a)) (q (w 0x13c407f84be824b 0xb7400b869f019e 0x25ba067c0cb0d96 0x1a6c00b8019062e) (w 0x49449786cf04b2 0x12c06586cb019e 0x73c07088a8802f 0xd944d085eb0562))))))) (q (q (q (q (q (q (w 0xafc18180b3151e 0x18400b869705ca 0x4dc36782590d36 0x494067868b125e) (w 0xac36680cb0d96 0x12c00c8643059a 0x665608624802f 0x5a025c02b0ff1)) (q (w 0x2e00a80110016 0xfec2d58a510052 0x561fd81308023 0x2ca065c3a714cd) (w 0x2cb45a340cf90f2 0x10742878a3681c3 0xe9c07040ff8862 0xf40208b4681c3))) (q (q (w 0x10613589c0807b 0x2d42092c0eb0b05 0x127426788b10642 0x6140458034825f) (w 0x1532045c109007e 0x4262a08a3d023e 0x45a08fc0050f21 0x247c3e9402f805e)) (q (w 0x4e63dd87fe822f 0x15320a0c08b0229 0x2a0a1c38f0a42 0x2944005414595a6) (w 0xfdc077823105de 0x294428d8144828f 0x11b4005414587ee 0x15c401c414f85de)))) (q (q (q (w 0xe626184bd05be 0x5a016c1c50059 0x260098009001e 0x2412003c0070505) (w 0xd9a007c50109fa 0x1a6435b86f115ea 0x54e0d586c48027 0x3820abc0eb0e6d)) (q (w 0x2a445bd82450516 0x160a070c3a707f2 0xac070415f81ee 0x58620880e18af2) (w 0x15a4031802f0975 0x13c439b402f95ce 0x13c428b802e82c7 0x1b5a0b2c93b005f))) (q (q (w 0x1f8c2da84f10ad2 0x59e0b2801b0a3e 0x6142a081e90285 0x16d410d81090b2e) (w 0x2c28e838f003e 0x24137802b002a 0x7e217852a802b 0x52c35881310015)) (q (w 0x23c0fd88848213 0x108c0b241318f92 0x38448780c10262 0x10440ab873709e2) (w 0xe7c3e3413196e2 0x50e098841101c2 0x52e3ca84210f41 0x59607580fb0b11))))) (q (q (q (q (w 0x59408b84211275 0x50c1d9814b1122 0x45e2bc8b710262 0x4c63ca84230f21) (w 0xbc21189170f91 0xbe20880c107f2 0x28401781670f8d 0x15e45b884110262)) (q (w 0x1e42017c11707f2 0x7c3e340c18296 0x45c1fc802f073e 0xbe21187d0803f) (w 0x7c3f5801f02c2 0x202421087d0803f 0x4c613e820e822f 0x27e2328469013d))) (q (q (w 0x283a0a1c461116d 0x68a0a5c01f01f6 0x24e20b0c4910066 0x160407b816108d6) (w 0x1e44217852b04de 0x15e4015847701c2 0x2dc40a5841107f6 0xcc06c414b803e)) (q (w 0x130408384a68067 0x16d41a982610ad2 0x1842918499009e 0x15e42c0812100fa) (w 0x283c01984690016 0x23c137802b07f6 0x38421787d08067 0x10440a580330476)))) (q (q (q (w 0x10bc3c84033803e 0x1e7a027c41101c2 0x129a019cb710066 0x157c3e4827f021e) (w 0x8ec047816500c2 0xcc1fd80e1000a 0x8ec2178411003e 0x55a03ec01f000a)) (q (w 0x8ea00ac3fb002a 0xcc03e8015009e 0x7e5b88411003e 0x20bc4fe801d1165) (w 0xa9c1d0827b1196 0x275c2f585e9054a 0x2dfc057883316da 0x12200ec1fb011e))) (q (q (w 0x2a240ae4033812e 0x1a6409880410b46 0x17cc46588390c2a 0x113422a85eb0bde) (w 0x163403087f3016a 0x12600482aa8083 0x28d2027c0090615 0x240e1407d8012)) (q (w 0x4c6004820a81b3 0x146203cc00900f1 0x24094414b8012 0x57600481868253) (w 0x502011c0090045 0x2404541418012 0x1e1c43b83be8013 0x1f44400801c8117)))))) (q (q (q (q (q (w 0x1f20b0c0010ffa 0xa7410a870304c2 0x265433d85f30c66 0x23c0b087c70fc6) (w 0xfec07d802b03f6 0x3ec2bc815f07f2 0x586015816082cf 0x5843e3890d0e39)) (q (w 0x1e7c1fc83fb02ce 0x1f44138803282c3 0x5861fc801f02c2 0xde099803702b5) (w 0x22dc46f885d0c2a 0x115422685e90bde 0x2d4170826904f6 0x1845ba80330fe6))) (q (q (w 0xac3fe87bd1002 0x1fac1fc87d10442 0x4ce00f816107f6 0x4cc2bc80fb0b09) (w 0x4dc4e4407180e2 0x1ff4099c06103f6 0x16020b0c08f0056 0x58403841678242)) (q (w 0x10ec04f807880e3 0x10e4005407983ea 0x33a04fc469013e 0x3ec5a140cf80c2) (w 0xb3c130803282c3 0x55c1fc87910067 0x1e820b4c57902c2 0x5840fd816911f2)))) (q (q (q (w 0x157c0b087950af2 0x2843cc41618af2 0x17320b4c5790056 0x1be428581030992) (w 0x20a42e884cf04c2 0x19dc31980bf0d4e 0x25c4b0898d0cf6 0x55c3cb83f90f22)) (q (w 0x11dc07585790142 0x259c00e87d282d7 0x3ac3d0880501f6 0x5840b4816b0002) (w 0x76038801f11f6 0xf54050807f02ad 0x76038801d0af2 0x1fe08a814d0069))) (q (q (w 0x7ec278802b0359 0x18404789c8829b 0x7409b801d03f6 0x53600e8071029a) (w 0xac3f7801b0f95 0x7ec02387c88037 0x6e00d878b026e 0xce01580330f95)) (q (w 0x25c01980410ffd 0x401587f90f96 0x6c047859b0266 0x7400f814d0b36) (w 0x16c3f1401f80e2 0x121400381b48067 0xe9c0a3814501c2 0xcc3f2400787f2))))) (q (q (q (q (w 0x13c400d802b000e 0x1f1c10f8132800f 0x6c015855f0fca 0x1c400f80070b36) (w 0x10ec00a4007803a 0x23c0588742802b 0x243c08780150a56 0x7c3ca855f0f2e)) (q (w 0x74038800700c2 0x43c467400796e2 0x20f44088446802b 0x79c0d880c68037) (w 0x762f484e910ba 0x202444584510fbd 0x9fc509401f800e 0x106047881e8067))) (q (q (w 0x114401587fd14be 0x7c3f580070042 0x143cf401f8fd6 0xcc00f84770a56) (w 0x21943ef401f811e 0x7c01580070ffa 0x11e01087e0803f 0x11c165805f0fa5)) (q (w 0x1f640d2879280b7 0x1f5202fc02b000e 0x1e4c0b283fd11f6 0x1c600f8007008e) (w 0x1c4003866b008d 0x17c038c0070f8a 0x1f6c3d3805280bf 0x11c038802b0fb2)))) (q (q (q (w 0x1c400a805f000e 0x1f5a00ac007008e 0x7c09183450226 0xff4003802b0fb2) (w 0x17c157804704e6 0x1f1400a87d500e2 0x197c0234015800e 0x63a003c015000e)) (q (w 0x287413080f501f6 0xc140204015803e 0x543ca879908a2 0x11ca00ac0070056) (w 0x114441581e70f1a 0x1584573857c8083 0x47c42587350876 0x7c07580150476))) (q (q (w 0xcc16540159182 0x2dc400a8007012e 0x2b9c2b48062802b 0x24c1b485e88067) (w 0xac3fc813f127a 0x1c2288001002a 0x14e00380150f76 0xac3f2806d0f31)) (q (w 0x5400387bb003e 0x7c0678138803f 0x54015800700a6 0x53c526800a800f) (w 0x561fe8ad305de 0x2a003cb71000d 0x3b400a401f8722 0x158c4958588802b)))))))) (q (q (q (q (q (q (w 0x12401140539686 0x8e03e8285051a 0x422024c17f12c5 0x187202fc3f70876) (w 0x221c54c8b390902 0x1b6263890480c7 0x1c603189bf01cd 0xfc14b80a3002d)) (q (w 0x3d411f8115006a 0x1c080808101f2 0x29a03ec7a11012 0x15e4047c0070062) (w 0x1e43ab409387f2 0x25e03086c280f3 0xdc54c888700e1 0x185432686990026))) (q (q (w 0x17c42f988df10ba 0x1e7c49e85e90bde 0x1843de88010ffa 0x4e01583f902c6) (w 0x58c00980790fd5 0x4e049859307f2 0x1c009811d118d 0x1c602287fe8027)) (q (w 0x11c03e852b0056 0xac09c40798026 0x1e6009804700f2 0x1c07b803100a5) (w 0x212c0b883d680fb 0x122051c0070c22 0x1dbc41588210d1a 0x93400083051002)))) (q (q (q (w 0x1fac024c7fd08a2 0x4c023802b00fa 0x203203ec0790146 0x1eec3f240a788a2) (w 0x14c08e831d014e 0x1c051802b09e2 0x14c015885880a7 0x1e4009804700fa)) (q (w 0x1c018815e8027 0x1a404d80da80a7 0x1e65c3884280d3 0x241a034c00700d1) (w 0xd24064407d8306 0xe1431381d28147 0x56c24180630312 0x185434c80370cba))) (q (q (w 0x17bc2f988df10ba 0x4dc03080010bd2 0xde21480610166 0x10c420080e512d5) (w 0x176c2fd8b0906d6 0x413c829f0112 0x18e2031c58d026e 0xfc00b40898552)) (q (w 0x3d401a8115047e 0x1c040806901f2 0x1f943f38062806b 0xac252806109aa) (w 0x52a01fc0130126 0xfc014809f062e 0x3dc2c4403f8026 0x18a04fc0070062))))) (q (q (q (q (w 0x4c252806380c2 0x27c01587d90fb6 0xb5402940a7807e 0x2cec0bf85ed010a) (w 0x20bc34a8a9b1512 0x21ec15b86450c9a 0x4c3ed858d053e 0x98400380810062)) (q (w 0x20401880f7051e 0x29c1fe87d50002 0x1f6404b8007007e 0x1e4a01fc02b007e) (w 0x1c0498031006a 0x2c61fc8162814f 0x16241fe80370fa9 0x1f6c3ec8793023a))) (q (q (w 0x4c27880a70162 0x29e003803f0056 0x502058c0070259 0x13e08d804f01e2) (w 0x8fc00b80b1051e 0xc407b80690f26 0x24e00380810126 0x1fac0098801006d)) (q (w 0x1e7a058c02b0ffa 0x29c00380b104b2 0x29c3ef803f0126 0x374534807c807f) (w 0x98401f802b053e 0x27c040828f07fa 0x24e003803101ee 0x5bc1b581cb02a5)))) (q (q (q (w 0x1843e788bd0496 0xfc2ce87bb14ee 0x4c2c680930056 0x1044c04093853e) (w 0x29e3cc84510083 0xac0098031006a 0x4e003803f0126 0x6c39081290e0d)) (q (w 0x1e6408e8451067e 0x24c01580130f76 0x122009c007007e 0x4e009803f0056) (w 0xd404f83fd0f29 0xd1201ac0070062 0x1e643f2811d07fa 0x1c01580350f76))) (q (q (w 0x5c0278794806b 0x1a4147823f07fa 0x20401880f7013e 0x1eec01f404f800e) (w 0x1ff40498013009e 0xfc0158013006a 0xe0400e40138126 0x11445af893d15b6)) (q (w 0x120c22680a2803b 0xe201acadf08fa 0x1c44188391366 0x641c1889e8073) (w 0x22bc55e8905156a 0x191c31b868f0dd2 0x2a5454b84550072 0xa7c130826704ee)))))) (q (q (q (w 0x1c2c680810bb6 0x5540e289968033 0x1bc401a85a28073 0x9dc02b86990dc6) (w 0xe201ac58d0bb6 0x64c2d34039800e 0x1aec2f588390b46 0x11f45448b39024e)) (q (w 0x271a01fc3bf0b1a 0x1e42027c0af111e 0x1d842c78031012e 0x4c0a487d3059e) (w 0xb40aa4057800e 0xc40488bcd04c2 0x15c00984f10102 0x184434402d800e))) (w 0x2442f64069853e 0xa7c03482cf04c2 0x15c03080130056 0x2d805a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,1823994134176776196),(2,16980385985),(3,53),(4,574460400068223072287630721064),(5,14631420108),(6,8560118009300832550952),(7,25636462657),(8,1085491220154343584),(9,1876181),(10,1085491219549905041),(11,9798992004),(12,38552256859078846481385073265630257192),(13,6510329873),(14,4612145438921532653609),(15,1085487370991157393),(16,16980295766),(17,1139516820946149521),(18,139103523578070),(19,9076811516241478590662),(20,15101288663),(21,231),(22,132506520092737),(23,131955623207005),(24,12415565864),(25,9335137996365947961508),(26,2535563673971511876705613437739049),(27,4612163456619248091177),(28,4706086061411482904887428976967765),(29,195728371441749),(30,9076770979996406718599),(31,871547570499930827612343672898),(32,563006584780472407),(33,9335079445721628975292),(34,56631359103041),(35,14362312790),(36,131956831166551),(37,876646),(38,22817726549),(39,50583239442452),(41,16510656552),(42,712789),(43,132506520092756),(44,13171452706820748648514),(45,117661972267049),(47,9335137992517187461333),(49,4612163456619449425961),(50,6912720937),(51,3800484193329771479060),(54,14093861968098250727463),(55,1855658974578745406),(56,9298194909240140423233),(58,122113314260292952658509841),(59,9334921797192131969076),(60,35738154745887),(61,1112508417589805108),(62,391851654850789436),(63,70126183868681498664402984),(64,125905154768936),(65,122060220833998),(68,5838725128),(69,549495785898344527),(70,8389378113),(71,135255299915816),(74,9335137994715539218484),(75,6912745513),(76,67077122334767),(77,117107988783156),(78,117107988668468),(80,135256105033768),(82,1400676115538296873),(83,8486367033760835887168),(84,47833453682708),(91,30830781623002576042762246),(93,563017030140821564),(94,14362132566),(95,3481929),(96,9298167936027263213632),(97,963875881762865213),(98,549499634591449126),(101,1013430876867567812),(102,5111763977345266581832408299274279),(104,846777896962129972),(106,209463743840341),(107,8389304351),(108,139100905914420),(109,828760198978109492),(111,47834460708929),(113,5839167529),(116,56631627538517),(117,16175145000),(122,132504104607784),(123,15638241320),(124,132506789388328),(125,12953526312),(126,227057540513823),(127,309518561534693509046259433530),(129,132503030603816),(130,90718635196456),(132,76473450434700800018809047),(134,846777896961998900),(139,1135039061720571997),(140,8855306451274407772176),(142,12953526324),(144,1080992019110461481),(146,135256104960040),(147,871594416375427377095972061250),(148,869295893823758388),(149,6510305367),(151,487343506729533698696953833369639345225794),(152,959376132037197876),(156,1135033558256771113),(158,6912925703),(161,2150170653798176430888464083681311),(162,1085491219684565152),(164,14227914836),(165,122060556394709),(167,68010305574074396729147551),(168,3800484181232660586504),(170,846777896022474804),(174,8892344059559383654452),(178,132505648242728),(179,9076879074634808098857),(183,8389140539),(184,103916265185332),(188,1139534415213011140),(193,227054990180414),(202,101716839276596),(207,12550823988),(223,1860047126156468294),(224,828760199582089268),(235,1135037413527888044),(240,1026939476591665204),(250,1139534415213011077),(256,229252201406490),(258,135255501054004),(262,138555311210682),(267,9335178504564881793109),(273,1112492474402766900),(274,1139538263839088692),(275,74659729681894428019818548),(285,16913277052),(299,68725986828348),(300,123709488111668),(305,959370087072161844),(330,7748189984737403504464144032432159),(332,1032497607963850357529677168692),(336,170159628649101210092318668321037805436958),(345,1441187619047604269),(351,3800484181234002763814),(353,9335137992516717682876),(354,32038969482772916761436166),(357,8322211925),(369,1603350193599430733),(398,1139543209761308724),(406,15053020595190753755202),(415,712735),(453,76170591758970140204089492),(459,19931643935),(495,122060220833927),(505,4612235513111626752041),(518,1085495065357181009),(527,193520556744781),(533,4612235513112969232461),(546,138553499295951),(614,871594416375427372147363979282),(615,1603340847884836949),(618,8389402689),(623,118211795779732),(641,55531511914504),(642,1531279404348096532),(643,68725785681985),(650,56630687875110),(661,16912449632),(669,35738288988177),(672,131407076245678),(687,132506520920279),(711,139101174472756),(728,3800484180132679155720),(743,186923486978116),(745,3449113),(749,68725651284028),(753,19931840550),(755,2550390792),(760,3514649),(761,3547417),(765,51681409073190),(771,436900847076171846),(772,3547285),(773,67076719607839),(774,2150158273491421307821162794336277),(778,3481897),(781,13134536697925339521029),(782,14942340130748496445506),(785,1842030525603495980),(807,3547457),(814,162734633459748),(830,1612345298226176041),(835,37782842964560689658077225),(842,3514721),(849,563005485268770893),(851,3481957),(856,1139534415481471191),(857,3481959),(860,114859759342613973703311405),(889,76472970819351584565772492),(898,130307430326404),(939,1139534415213011092),(954,8302007727800893153440),(960,1139536064413335652),(964,224868919058498),(967,2535563672459985595237813312790574),(989,6912925737),(999,67077591801916),(1027,1612356293946564646),(1029,175926223011871),(1031,3547447),(1033,68725987008577),(1038,3416421),(1047,3383607),(1052,3416445),(1053,11437458741348236861444),(1056,4612235513113774637133),(1061,139103322153144),(1069,5839167519),(1070,3383679),(1071,3137917),(1075,1139542662221308052),(1078,139104798736604),(1082,436900846740570182),(1085,549490835948290108),(1089,3416405),(1091,23623114829),(1101,210015110414398),(1104,210015110283329),(1106,107606942186589563183054925),(1107,2629943),(1111,21475369008),(1115,262470492037476332793191841836),(1121,53332488675393),(1122,125358352932996),(1123,14430150840),(1124,227055460081726),(1130,3514709),(1135,3383655),(1142,27716730945),(1145,14020088513049668362285),(1152,208915598639164),(1153,170428664791078),(1161,68725181546504),(1165,463926293265309734),(1170,2251609936497299083896645445173292),(1175,1026874047126208553),(1178,4612235510914415722556),(1191,138551351550127),(1192,15436906723),(1195,1531278304836354068),(1203,127557778972856),(1205,4612235516959917588540),(1213,5369282568),(1215,193522435891294),(1223,6510272597),(1229,126457864577158),(1234,175930249584702),(1243,436895898468384788),(1281,162730942472230),(1283,463906498968625160),(1287,15101255864),(1290,18791702536),(1293,20804157471),(1295,135255031455928),(1305,414377899525832712),(1312,2891817),(1323,549499634189058140),(1326,1035945576267300947),(1329,1535796200598241372),(1334,1612345298226176038),(1336,454911396824817684),(1339,1135033556780195901),(1351,5369266184),(1354,563003286044246078),(1355,53332421550142),(1356,23623114843),(1357,20804255763),(1364,1612345298226036777),(1373,3137817),(1375,208915598762076),(1376,210014908588079),(1378,37480722203628425615786028),(1392,175930249584699),(1400,3514388),(1409,14905446628855839596585),(1417,995342251456626696),(1422,8412688192243149996164),(1427,68916815471344631917691028),(1428,74357129233564152391516306),(1429,1603411766384828484),(1432,4612122919274464075836),(1435,197366498344998),(1449,4058747620860099223622),(1469,990910679573217413),(1472,68725181521980),(1473,8389304385),(1494,170431215026217),(1504,262472003526792244405962391596),(1522,1044958273215299768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2678450 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x814016831d0f41 0x15c16580470af2 0x3a016c00709e2 0x108401a8abf10be) (w 0x8142bc8be4801f 0x1be201ac007023a 0x24d403f83850206 0x163401c8261129e)) (q (w 0x30401580810062 0x13c401a87910b3a 0xe6003801308ee 0xda01fca41007d) (w 0x13543cc80390f36 0x13c401a802d0056 0xba016c01308ee 0x107c093402f8026))) (q (q (w 0x192432685d30d2a 0xbc048804e806b 0x11c2bc8053026e 0x1ff400987d10596) (w 0x3dc00c402f8056 0x4c3e884211002 0x3c000802d005e 0x1f44000802f094a)) (q (w 0x812007c013005a 0x4c04080f7044e 0xb4007879f023a 0x2004252803f000e) (w 0x1f44000802f0842 0x11a007c02d0026 0x1c06840198596 0xbe00380da805b)))) (q (q (q (w 0x47201bc0070219 0x1c0aa4039800e 0x15e003809a807f 0x272034c00702e1) (w 0x1c0ca407f800e 0x26e003819e8127 0x70204ec0070b1d 0x1c06c409f800e)) (q (w 0x2c600381e08147 0x462060c007125d 0x1c03d40c7800e 0x326003831c80f7) (w 0x88a067c0070261 0x1c11240d1800e 0x36e003822681b3 0x98a06ec00704b1))) (q (q (w 0x1c10240e1800e 0x39e003829881cb 0x572078c0070251 0x1c04a40f7800e) (w 0xc60038030812b 0x1da040c0070101 0x1c0824077800e 0x1e00380088203)) (q (w 0x2c4a004c03901ed 0x130c019809105be 0x145c029809500c2 0x13c42bc80130f8e) (w 0x202c4538bac8067 0x2e0c3e34095853e 0x1e5401987ed0026 0x1fac278857901ca))))) (q (q (q (q (w 0x1543e34033801e 0xcc3ea8013001e 0xce2af800f801e 0x4c01880db00a5) (w 0x522029c0f90102 0xac04b87d901c6 0x206019801300a6 0x13a07cc0fb01ed)) (q (w 0x14c09b8091085e 0x6600987910032 0x3dc32e83970e35 0x39406d87bb020e) (w 0x14c09b84f10072 0x20401980130032 0xac3cc4019801e 0xac07187d8809f))) (q (q (w 0x4c00c814900a6 0xfec04740198066 0xa7c032800f0af2 0xcc01587fc8067) (w 0x3743cf40338032 0x3e00c800f0066 0x1f7c00980550fa1 0x283a007c019001e)) (q (w 0x2cdc40340138062 0x80200cc0c50aae 0x3743c840338172 0x19606e879880a7) (w 0x7a040c0390b11 0x133200fc073071a 0x2a6c34a8af1110e 0x1924326882f0ba6)))) (q (q (q (w 0x1fc00b40738c8a 0x404017405780ae 0x2aec560408f80fe 0x2b8419688b70f12) (w 0xae40c5858d0d46 0xd614f8035056e 0x5c03f8101007d 0x2dc282401781c2)) (q (w 0xbb44ab861a807f 0xa04136862280ff 0x143453185ce816f 0x4ba05cc42905d6) (w 0x169a062c8df017e 0x2de19686e1016e 0x3ac01885790b05 0x1a3c54c812e81b7))) (q (q (w 0xe0446f80bf0d4e 0x26dc33886771106 0x2402070c0910b9e 0x30c12b40d581aa) (w 0x36e06d8793008e 0xd2071c00f0fe9 0x2a5c54a84551002 0xa7c07187d10842)) (q (w 0x231c00088090f3e 0xd606d87df0062 0x1f1c13c842f01a9 0x1f8c01880eb12ce) (w 0x14ac3f5800f0faa 0x231a01ac0350f2a 0x35601a80210062 0xc42bc81250fe9)))))) (q (q (q (q (q (w 0xb9407040db801e 0xac3de87fd0fa2 0xc42bc81250b3a 0xd401080d501b6) (w 0x842bc81250fd6 0x20a01ac031006a 0x1a6206ac14b088a 0x11bc4bf838b0c12)) (q (w 0x182c39280d50892 0x16341d383f90852 0x15e405087eb1012 0x2a6446a80b681ab) (w 0x1a3c04c85cf0172 0x45c172808b01ce 0x1ff42c680d50fa2 0x1ef43f588010fea))) (q (q (w 0x284018802b1012 0x22e01a800f0af2 0x19c2b681070059 0x1f440488423042e) (w 0xac3f587f50ffa 0x231c007809d0062 0xc42bc80a10116 0x2854068402d806a)) (q (w 0x2ec34c82610be6 0x1c041c2805d0906 0x10a4305871b01e2 0xd401887df0142) (w 0xb402387d50b1a 0xbfc0528238805b 0xb201ac13707d6 0x19e00780478182)))) (q (q (q (w 0x642fd850d0541 0x9e44b585db012a 0x6609b829f0b1a 0x106c21683031589) (w 0x28cc15f84cf0216 0x24417280590b62 0x4dc3f387ab0fc6 0x1f92045c00f00c2)) (q (w 0x19c3ca802b012e 0x10b40624095805a 0x28cc2f485ef0836 0x2de09b85e6814b) (w 0x184519842f0115 0x3c04887e305ca 0x25401c88c70f8e 0xb401580670fca))) (q (q (w 0xb402387d4805b 0x3ac2c4402d801e 0x1c43d040478062 0x1fe4039806e80cf) (w 0x114461829f11da 0x401584510192 0x1143cf406f805a 0xb4033806f0ffa)) (q (w 0x204c05340458056 0x116022802b005a 0x181c12482811249 0x2cc44208a9514ae) (w 0x163422884290256 0x3641e2807a80cf 0x2840b280eb013a 0x3c3fa87f700df))))) (q (q (q (q (w 0x21d42068b5280e3 0x1ce3ff8305093a 0xe406c83c500ed 0x3d4075856700e6) (w 0x12401580a102ca 0x126015845100e2 0x6c39080230e0d 0x12409c87bb067e)) (q (w 0x6e01c802b08a2 0x1f42011c0cd16a5 0x6c1ff805b008e 0x114016898f07aa) (w 0x3c02087ee8037 0x1274011891a8083 0x19a011c00f060a 0x3ac02080230ff2))) (q (q (w 0xe4015845101ea 0x19c3fa40418b3a 0x12600780011002 0x12402087bb0039) (w 0xb4022801b0002 0x4ec16280ae8037 0x145403e813d0bd2 0x1eac14f83050306)) (q (w 0xb401587e50fce 0x1eec037401d8036 0x1fb43f5801d0f2a 0x6c016802b0fca) (w 0x60c0368238803b 0xa7c016882f10ba 0x3404d80068083 0x2140288017006e)))) (q (q (q (w 0x2bc05981c704c2 0x1e5414f88af056e 0x191401880eb0036 0xac3f280410bd2) (w 0x742c6801b0f2a 0xac3f2802d0f76 0x1e00d87eb0036 0x237c0df80cd14d9)) (q (w 0xf42006c00f060a 0xb7c04f855103ae 0xc9c192808506fa 0x342f48659015a) (w 0x1c74078870300ba 0x15942b3802308be 0x1eec05080f501d6 0x1fac01c801d0b3a))) (q (q (w 0xac3f2802d060a 0x3c003801b0fc6 0xac07487e4800f 0x6c00387c70fc6) (w 0x4a003c00f005a 0x143cb87d7012e 0x1fba006c00f000e 0x1fdc007800d0056)) (q (w 0x1eec018400d801e 0x1e04015884b0fde 0x1c3fb800d07aa 0x18c3cb400d801e) (w 0x283c06e87ef0062 0x343f880070056 0x269200bc00f0fae 0x4dc11c882f0c8a))))))) (q (q (q (q (q (q (w 0x1fbc00383fd008e 0x6e007829f0056 0x5c00d80550f91 0x36007800d0fea) (w 0x1fbc1fe87bb02c9 0x1f2200dc00f0056 0x3dc38f801b10b6 0x5c00687970072)) (q (w 0x3600780070fea 0x3c1d380b11651 0x1ac0ef801e802f 0x15c079886d007a) (w 0x1bcc051870506ba 0x5e43ab843b028a 0x1ac41d382c303ea 0xcc581401b801e))) (q (q (w 0xc240438003058a 0x2aa405581110392 0x1acc2f8865d1406 0x18dc31d863d0c2a) (w 0x1f345d6813700c2 0xe14f80010292 0xaca00dc3f70035 0x1fc01d883b0396)) (q (w 0x220c40e882f0c9a 0x2bc2f585e90be2 0x34c00d80030122 0x14ac14f8013000a) (w 0xe007800708ee 0x24405a80590149 0x1c6403082e50e42 0x14ac391801b0056)))) (q (q (q (w 0x178c501401b88ee 0x4dc07686ff039e 0x4623581490022 0x42420880610a05) (w 0x11ac02f801107f6 0xa7c00980030036 0x11dc2958005001a 0x140648001000e)) (q (w 0x8400384770a56 0xe00384770a56 0x107428781af0285 0x1e43e7887b0862) (w 0x5bc13c85db12d6 0x17a422480fc800b 0x21446280ab0922 0xe9c06583cd16f6))) (q (q (w 0x6e007800707ee 0xc942ae8361007d 0x220c41780bf1436 0x4d42f585e90bde) (w 0x179c05980b7151e 0xa5200ec2e500c2 0x203c40e86f105c6 0x12745d6816f0c6e)) (q (w 0x52438c829f07e6 0x42c6800700a6 0x1c5404b8720803f 0xac006801f003a) (w 0x1c8200ec00701ba 0x18400d8715140e 0x5f42a0854d038e 0xd6c0498575041a))))) (q (q (q (q (w 0x12140058b270196 0x51400b84690912 0xc2ce801d074e 0x11c50780dd0af2) (w 0x2544003802907f6 0xd2005c00f0056 0xa7c2ed8a77093a 0x2cac2a640178b3a)) (q (w 0x54435781c7103a 0xb7c00b80651552 0x33c4cd841109be 0xf7c04182ff06ea) (w 0xac1d380270296 0x1c1fd80470af2 0x6e1728912802f 0x184003829f0022))) (q (q (w 0x4400d80528023 0x2c2358061002e 0x3400383fb008e 0x1634002400b8006) (w 0x35c3e240058552 0xba008c00707fa 0x5640558107010a 0x18ec31e86150be2)) (q (w 0x4dc5d680610ace 0xe400880470b0a 0x1c6c15480050f26 0x1f6c3d3800d0006) (w 0x1f12002c00b017a 0xff43c980c31702 0x46003804701f2 0x5e00384770031)))) (q (q (q (w 0x4400b80090f25 0x1e9c0068003000a 0x2c00380bd0fb6 0x1f7c00980068007) (w 0x15e40b340058006 0x3c01587df07f6 0xe0018007000a 0x226a002c00f0049)) (q (w 0x21740c18239098e 0x1d40e84009905e 0x1e3c30e82b50c4e 0x19c435088f3114a) (w 0x26400486450db2 0x163414f800d093a 0x141c22c845d073a 0x9411d400b8006))) (q (q (w 0x1c82008c00f07aa 0xcfc38c87230016 0x3d4011400b8006 0x19c402681490f22) (w 0x3a439040139192 0xaa400940178e32 0x34005801708be 0x11c1fe80310056)) (q (w 0x442ce80eb0002 0xada005c0070006 0x1a8404c82e30f1e 0xa7c24e80090c8a) (w 0x163400081490f9a 0xa004c003001a 0xff4046800900aa 0x1c0018011008e)))))) (q (q (q (q (w 0x13c07487908013 0xff400580f90012 0x1c001800d008e 0xb8c5e088a08013) (w 0x20e437686b91206 0x1acc327880f103a 0x4dc04c86b70d5e 0x5243e6849d0cfa)) (q (w 0xa7c006858d0006 0x1c1c00a87208017 0xa7c3dd853b067e 0x2400180070056) (w 0x16002823a8023 0x1164343842b0c19 0x141c0258a5d14e2 0x343dd800b01be))) (q (q (w 0x163400080090056 0xc1ea8011000a 0x2243904001800e 0x1eec3cc803901ee) (w 0xc030802b000e 0x10a000c0010012 0xff4425886700d2 0x160078001000e)) (q (w 0x25ac2ed80ff0f9d 0x1ff43de827902de 0x4006858d0056 0x1c002823b053e) (w 0x125c1be897a800b 0x31c3ba814f00ba 0xc14054872501de 0x2c7404280030ffa)))) (q (w 0xac090808f0aca 0x287c2b383fd0102 0x143cf8039000e 0x1f42002c00f0002) (w 0xac3fe800501d2 0x680030002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h11 h12 h14 h16 h27 h28 h36 h44 h52 h56 h58 h59 h63 h64 h122 h124 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2678450 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4154 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2278 37),Z3465⟩,⟨(R u65 Z450 65),(R u14 Z1520 14),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3719⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1770 36),(R u37 (R u21 Z2720 21) 37),Z3908⟩,⟨(R u85 Z1069 85),(R u36 Z2022 36),(R (R u124 (R Z3099 u122 122) 124) u128 128),Z4042⟩⟩,⟨⟨(R u65 Z63 65),Z1325,Z2341,Z3524⟩,⟨(R (R Z508 u76 76) u78 78),(R u63 Z1562 63),(R u121 Z2516 121),Z3775⟩,⟨Z924,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2795,Z3974⟩,⟨(R u85 Z1109 85),(R u57 Z2074 57),Z3178,Z4077⟩⟩,⟨⟨(R u65 Z118 65),(R u124 Z1435 124),(R Z2377 u78 78),Z3591⟩,⟨(R (R Z665 u69 69) u78 78),Z1644,(R Z2592 u122 122),Z3821⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),(R Z2858 u127 127),Z3998⟩,⟨(R u85 Z1170 85),Z2152,(R u63 Z3231 63),Z4099⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1500,(R u63 Z2402 63),Z3658⟩,⟨Z771,(R u36 Z1723 36),Z2645,Z3878⟩,⟨Z1020,(R u37 Z1959 37),(R u121 Z2935 121),Z4021⟩,⟨Z1219,Z2198,Z3337,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4163 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3500⟩,⟨(R u12 Z462 12),Z1537,Z2470,Z3752⟩,⟨Z894,(R u36 Z1775 36),(R u101 (R u85 Z2746 85) 101),Z3912⟩,⟨(R u21 Z1077 21),Z2045,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R Z4046 u56 56)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1337 u122 122),(R u14 Z2345 14),Z3563⟩,⟨(R (R Z562 u76 76) u91 91),(R u63 (R u27 Z1572 27) 63),Z2560,Z3782⟩,⟨Z931,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2802,Z3981⟩,⟨(R u21 Z1131 21),(R u121 Z2096 121),(R Z3182 u64 64),Z4084⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1449 21),Z2382,Z3616⟩,⟨(R u14 Z678 14),(R Z1657 u128 128),(R (R Z2615 u52 52) u59 59),Z3833⟩,⟨(R Z983 u91 91),(R u37 Z1908 37),(R Z2907 u128 128),Z4002⟩,⟨Z1187,Z2161,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4116⟩⟩,⟨⟨(R Z323 u5 5),(R u14 Z1506 14),Z2413,Z3665⟩,⟨Z776,(R u36 Z1728 36),Z2677,Z3882⟩,⟨Z1039,(R u37 Z1970 37),(R u121 Z2939 121),Z4026⟩,⟨Z1224,Z2214,Z3432,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1296,Z2329,Z3509⟩,⟨(R u14 (R u12 Z472 12) 14),(R Z1547 u78 78),(R Z2482 u128 128),Z3760⟩,⟨Z899,Z1808,Z2773,Z3963⟩,⟨(R u21 Z1083 21),Z2053,(R u63 (R u57 Z3117 57) 63),Z4068⟩⟩,⟨⟨Z87,(R u27 Z1352 27),(R u14 Z2349 14),Z3569⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z1608,(R Z2566 u58 58),Z3787⟩,⟨(R u27 Z941 27),(R u101 Z1890 101),(R u63 Z2823 63),Z3987⟩,⟨(R u21 Z1144 21),Z2112,Z3193,Z4088⟩⟩,⟨⟨Z141,Z1470,(R u63 Z2388 63),Z3620⟩,⟨(R (R u14 Z697 14) u16 16),(R u37 (R u1 Z1672 1) 37),Z2626,Z3854⟩,⟨Z990,(R u37 Z1913 37),(R Z2911 u128 128),Z4008⟩,⟨(R Z1205 u56 56),(R Z2168 u122 122),Z3321,(R Z4120 u56 56)⟩⟩,⟨⟨Z401,(R u14 Z1512 14),Z2426,Z3707⟩,⟨Z823,Z1755,(R u124 Z2684 124),Z3886⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R u121 Z2943 121),(R Z4030 u56 56)⟩,⟨Z1228,Z2220,Z3437,Z4142⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1314 u28 28) u58 58),Z2335,Z3515⟩,⟨(R u14 Z478 14),(R u63 Z1557 63),(R Z2487 u128 128),Z3764⟩,⟨Z908,(R Z1814 u100 100),Z2791,Z3970⟩,⟨(R u85 Z1104 85),(R Z2060 u100 100),(R u121 Z3150 121),Z4072⟩⟩,⟨⟨(R u1 Z100 1),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2366,Z3575⟩,⟨(R u14 Z621 14),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2580,Z3810⟩,⟨Z946,(R u101 Z1895 101),Z2839,Z3992⟩,⟨(R u85 Z1166 85),(R (R Z2141 u44 44) u58 58),(R (R Z3207 u122 122) u128 128),Z4092⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u85 Z1484 85),(R u63 Z2394 63),Z3652⟩,⟨Z751,(R u101 (R u65 Z1698 65) 101),Z2641,Z3873⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1936 101),(R u57 Z2926 57),Z4014⟩,⟨Z1215,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3328,Z4126⟩⟩,⟨⟨(R u65 Z434 65),(R u14 Z1516 14),(R (R Z2456 u44 44) u64 64),Z3713⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1760 u100 100),(R Z2696 u100 100),Z3903⟩,⟨(R u85 Z1064 85),(R u101 Z1998 101),(R u124 (R u121 Z3028 121) 124),Z4037⟩,⟨Z1235,(R u124 Z2252 124),Z3454,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4155 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2304 101),Z3467⟩,⟨Z455,Z1527,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3721⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1771 36),(R u101 (R u85 Z2736 85) 101),Z3909⟩,⟨(R u85 Z1073 85),Z2026,(R (R u124 (R Z3100 u122 122) 124) u128 128),Z4043⟩⟩,⟨⟨(R u65 Z64 65),Z1326,(R u14 Z2342 14),Z3525⟩,⟨Z551,(R u63 Z1563 63),Z2537,Z3776⟩,⟨Z927,(R (R u36 Z1840 36) u44 44),Z2796,Z3975⟩,⟨(R u85 Z1111 85),(R u57 Z2076 57),(R (R Z3179 u58 58) u64 64),Z4081⟩⟩,⟨⟨(R u65 Z125 65),(R u124 Z1438 124),(R Z2378 u78 78),Z3613⟩,⟨(R (R Z666 u69 69) u78 78),(R Z1654 u128 128),(R Z2593 u122 122),Z3824⟩,⟨Z969,Z1905,Z2897,Z3999⟩,⟨(R u85 Z1171 85),Z2154,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4100⟩⟩,⟨⟨Z173,Z1501,Z2404,Z3660⟩,⟨Z773,(R u36 Z1724 36),Z2646,Z3879⟩,⟨Z1023,(R u37 Z1961 37),(R u121 Z2936 121),Z4023⟩,⟨Z1221,Z2201,Z3339,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1280 121),(R u101 Z2320 101),Z3505⟩,⟨(R u12 Z463 12),Z1539,Z2472,Z3756⟩,⟨Z896,Z1782,Z2753,Z3913⟩,⟨(R u21 Z1078 21),Z2046,Z3105,Z4048⟩⟩,⟨⟨(R u65 Z69 65),(R Z1338 u122 122),Z2346,Z3564⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z1582,(R (R Z2562 u52 52) u58 58),Z3783⟩,⟨Z932,(R u37 Z1873 37),Z2803,Z3982⟩,⟨(R u21 Z1133 21),(R u121 Z2100 121),(R Z3183 u58 58),Z4085⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1452 21),Z2383,Z3617⟩,⟨(R u14 Z690 14),(R Z1658 u128 128),(R (R Z2616 u52 52) u59 59),Z3835⟩,⟨(R Z986 u91 91),(R u37 Z1909 37),Z2908,Z4003⟩,⟨Z1193,(R Z2164 u122 122),(R u63 (R Z3237 u59 59) 63),Z4117⟩⟩,⟨⟨Z332,Z1507,Z2415,Z3668⟩,⟨Z811,Z1729,(R u124 Z2678 124),Z3883⟩,⟨Z1040,(R u37 Z1972 37),(R u121 Z2940 121),Z4027⟩,⟨Z1225,Z2217,Z3433,(R Z4137 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1310 u28 28) u58 58),Z2330,Z3510⟩,⟨(R u12 Z473 12),(R Z1550 u78 78),(R Z2484 u128 128),Z3761⟩,⟨Z901,Z1810,(R Z2776 u56 56),Z3964⟩,⟨(R u21 Z1085 21),Z2057,(R u63 (R u57 Z3118 57) 63),Z4069⟩⟩,⟨⟨Z88,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2356,Z3570⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R Z1627 u16 16) u28 28),(R (R Z2567 u52 52) u58 58),Z3789⟩,⟨Z943,(R u101 Z1891 101),(R u63 Z2824 63),Z3988⟩,⟨(R u85 Z1156 85),Z2117,Z3204,Z4089⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1478 85),Z2389,Z3639⟩,⟨Z724,(R u37 (R u1 Z1677 1) 37),Z2630,Z3861⟩,⟨Z992,(R u101 Z1932 101),(R u57 Z2923 57),(R Z4009 u56 56)⟩,⟨(R Z1206 u56 56),(R Z2169 u122 122),Z3322,Z4122⟩⟩,⟨⟨Z402,Z1513,(R Z2432 u127 127),Z3708⟩,⟨(R (R Z824 u76 76) u78 78),Z1756,Z2686,Z3899⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),(R u121 Z2944 121),Z4032⟩,⟨Z1229,Z2221,Z3439,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1315,(R u14 Z2336 14),Z3517⟩,⟨Z495,(R u27 Z1558 27),Z2488,Z3767⟩,⟨Z920,(R u36 Z1819 36),Z2792,Z3971⟩,⟨(R u85 Z1106 85),Z2064,(R Z3155 u127 127),Z4073⟩⟩,⟨⟨(R u1 Z104 1),(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2367,Z3577⟩,⟨(R Z644 u5 5),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2588 u122 122),Z3816⟩,⟨(R u27 Z954 27),(R u101 Z1896 101),Z2842,Z3995⟩,⟨(R u85 Z1167 85),(R Z2142 u58 58),(R (R Z3210 u122 122) u128 128),Z4093⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1487 85),(R u63 Z2398 63),Z3653⟩,⟨Z756,(R u101 (R u65 Z1703 65) 101),Z2642,Z3874⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1937 101),(R u57 Z2927 57),Z4017⟩,⟨Z1216,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3331,Z4127⟩⟩,⟨⟨(R u65 Z437 65),(R u14 Z1517 14),(R (R Z2457 u16 16) u44 44),Z3715⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1761 u100 100),(R u37 (R u21 Z2710 21) 37),Z3904⟩,⟨(R u85 Z1065 85),(R u101 Z1999 101),(R u121 Z3039 121),Z4039⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u124 Z2255 124),Z3458,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4158,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1254 57),(R u101 Z2311 101),Z3488⟩,⟨Z459,Z1530,Z2465,Z3722⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1773 36),(R u101 (R u85 Z2742 85) 101),Z3910⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2029 36),(R (R u124 (R Z3101 u122 122) 124) u128 128),Z4044⟩⟩,⟨⟨(R u65 Z65 65),Z1328,Z2343,Z3545⟩,⟨Z556,(R u63 (R u27 Z1566 27) 63),Z2541,Z3778⟩,⟨Z929,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2797,(R Z3977 u56 56)⟩,⟨Z1129,(R u57 Z2080 57),(R (R Z3180 u58 58) u64 64),Z4082⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1441 u76 76) u91 91),(R Z2379 u78 78),Z3614⟩,⟨(R (R Z668 u69 69) u78 78),(R Z1655 u128 128),Z2594,Z3825⟩,⟨Z972,(R u37 Z1906 37),Z2898,Z4000⟩,⟨Z1180,Z2156,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4114⟩⟩,⟨⟨Z179,(R u14 Z1503 14),Z2409,Z3661⟩,⟨Z774,(R u36 Z1726 36),Z2674,Z3880⟩,⟨Z1037,(R u37 Z1962 37),(R u121 Z2937 121),Z4024⟩,⟨Z1222,Z2205,Z3341,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1282 u91 91),(R u101 Z2322 101),Z3506⟩,⟨(R u14 (R u12 Z470 12) 14),Z1541,Z2474,Z3758⟩,⟨Z897,Z1785,Z2770,(R Z3914 u56 56)⟩,⟨(R u21 Z1080 21),Z2047,(R u63 (R u57 Z3106 57) 63),Z4065⟩⟩,⟨⟨(R u65 Z70 65),(R Z1339 u122 122),(R u14 Z2347 14),Z3566⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z1587,(R (R Z2563 u52 52) u58 58),Z3784⟩,⟨Z934,(R u37 (R Z1888 u5 5) 37),Z2804,Z3983⟩,⟨(R u21 Z1140 21),(R u121 Z2102 121),(R (R Z3184 u58 58) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1461 21),(R u63 Z2385 63),Z3618⟩,⟨(R (R u14 Z693 14) u16 16),Z1659,(R (R Z2618 u52 52) u59 59),Z3840⟩,⟨(R Z988 u91 91),(R u37 Z1910 37),(R Z2909 u128 128),Z4004⟩,⟨Z1196,(R Z2166 u122 122),Z3317,Z4118⟩⟩,⟨⟨Z334,(R u14 Z1510 14),Z2417,Z3670⟩,⟨Z812,Z1732,Z2680,Z3884⟩,⟨Z1041,(R u101 Z1985 101),(R u121 Z2941 121),Z4028⟩,⟨Z1226,Z2218,Z3434,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1311 u28 28) u58 58),Z2332,Z3512⟩,⟨(R u12 Z474 12),Z1553,(R Z2485 u128 128),Z3762⟩,⟨Z903,Z1811,(R Z2777 u56 56),Z3966⟩,⟨(R u21 Z1086 21),(R Z2058 u100 100),(R u121 Z3137 121),Z4070⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2358,Z3572⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z1628 u28 28) u64 64),Z2574,Z3791⟩,⟨(R u27 Z944 27),(R u101 Z1892 101),(R Z2829 u56 56),Z3989⟩,⟨(R u85 Z1157 85),(R (R Z2138 u44 44) u58 58),(R (R Z3205 u122 122) u128 128),Z4090⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1481 85),(R u63 Z2390 63),Z3645⟩,⟨(R (R Z747 u11 11) u16 16),(R u37 (R u1 Z1678 1) 37),Z2636,Z3866⟩,⟨(R Z1010 u28 28),(R u101 Z1933 101),(R u57 Z2924 57),(R Z4010 u56 56)⟩,⟨Z1213,Z2170,Z3325,Z4124⟩⟩,⟨⟨Z403,(R u14 Z1514 14),(R Z2434 u127 127),Z3710⟩,⟨(R (R Z825 u76 76) u78 78),Z1758,(R u124 Z2688 124),Z3900⟩,⟨(R u85 Z1061 85),(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122),Z4035⟩,⟨Z1230,Z2222,Z3447,(R Z4144 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1316,(R u14 Z2339 14),Z3519⟩,⟨Z505,(R u27 Z1559 27),(R u57 Z2490 57),Z3773⟩,⟨Z922,(R u36 Z1822 36),Z2793,Z3972⟩,⟨(R u85 Z1107 85),(R u57 Z2067 57),Z3158,Z4074⟩⟩,⟨⟨(R u65 Z116 65),Z1431,Z2369,Z3578⟩,⟨Z656,Z1637,(R Z2589 u122 122),Z3817⟩,⟨(R u27 Z956 27),(R u101 Z1898 101),Z2851,Z3996⟩,⟨(R u85 Z1168 85),(R (R Z2143 u44 44) u58 58),(R u63 Z3225 63),(R Z4095 u56 56)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u85 Z1490 85),(R u63 Z2399 63),Z3654⟩,⟨Z765,(R u101 (R u65 Z1704 65) 101),Z2643,Z3875⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1938 101),(R u57 Z2928 57),Z4019⟩,⟨Z1217,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3333,Z4128⟩⟩,⟨⟨(R u65 Z443 65),Z1518,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3716⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1762 u100 100),(R u37 (R u21 Z2716 21) 37),Z3905⟩,⟨(R u85 Z1066 85),Z2011,(R u124 Z3088 124),Z4040⟩,⟨(R u57 Z1242 57),(R u124 Z2261 124),Z3460,(R Z4150 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4159,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1268 121),(R u101 Z2313 101),Z3491⟩,⟨(R u14 (R u12 Z460 12) 14),Z1533,Z2468,Z3724⟩,⟨Z883,(R u36 Z1774 36),(R u101 (R u85 Z2745 85) 101),Z3911⟩,⟨Z1076,(R Z2035 u56 56),(R u124 (R Z3102 u122 122) 124),Z4045⟩⟩,⟨⟨(R u65 Z67 65),(R Z1336 u122 122),(R u14 Z2344 14),Z3550⟩,⟨(R (R Z559 u76 76) u91 91),(R u63 (R u27 Z1571 27) 63),Z2551,Z3780⟩,⟨Z930,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2799,Z3979⟩,⟨(R u21 Z1130 21),(R u121 Z2093 121),(R (R Z3181 u58 58) u64 64),Z4083⟩⟩,⟨⟨(R u65 Z127 65),Z1447,(R Z2381 u78 78),Z3615⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1656 u128 128),Z2613,Z3830⟩,⟨Z981,(R u37 Z1907 37),(R Z2906 u128 128),Z4001⟩,⟨Z1182,Z2158,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4115⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1504,Z2412,Z3663⟩,⟨Z775,(R u36 Z1727 36),(R u124 Z2675 124),Z3881⟩,⟨Z1038,(R u37 Z1969 37),(R u121 Z2938 121),Z4025⟩,⟨Z1223,Z2211,Z3388,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1288,Z2325,Z3508⟩,⟨(R u14 (R u12 Z471 12) 14),Z1544,Z2479,Z3759⟩,⟨Z898,Z1791,Z2771,Z3916⟩,⟨(R u21 Z1081 21),Z2051,(R u57 Z3112 57),Z4066⟩⟩,⟨⟨(R u65 Z71 65),(R Z1340 u122 122),(R u14 Z2348 14),Z3568⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z1606,(R (R Z2565 u52 52) u58 58),Z3786⟩,⟨Z936,(R u101 Z1889 101),Z2806,Z3984⟩,⟨(R u21 Z1142 21),(R u121 Z2106 121),Z3192,Z4087⟩⟩,⟨⟨Z139,(R u21 Z1464 21),Z2387,Z3619⟩,⟨(R (R u14 Z694 14) u16 16),(R u37 (R u1 Z1666 1) 37),Z2623,Z3841⟩,⟨Z989,(R u37 Z1911 37),(R Z2910 u128 128),Z4007⟩,⟨Z1199,(R Z2167 u122 122),Z3318,Z4119⟩⟩,⟨⟨Z381,Z1511,Z2421,Z3689⟩,⟨Z813,Z1737,(R u124 Z2682 124),Z3885⟩,⟨(R u21 Z1048 21),(R u101 Z1986 101),(R u121 Z2942 121),Z4029⟩,⟨Z1227,Z2219,Z3436,Z4141⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1312 u28 28) u58 58),(R u14 Z2333 14),Z3514⟩,⟨(R u12 Z475 12),(R u27 Z1554 27),(R Z2486 u128 128),Z3763⟩,⟨Z906,(R Z1813 u100 100),Z2790,Z3967⟩,⟨(R u85 Z1103 85),(R Z2059 u100 100),(R u121 Z3138 121),Z4071⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2361,Z3574⟩,⟨Z618,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2579,Z3792⟩,⟨(R u27 Z945 27),(R u101 Z1894 101),Z2838,Z3991⟩,⟨(R u85 Z1159 85),(R (R Z2140 u44 44) u58 58),(R (R Z3206 u122 122) u128 128),Z4091⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1482 85),(R u63 Z2392 63),Z3651⟩,⟨(R (R Z749 u11 11) u16 16),(R u101 (R u65 Z1692 65) 101),Z2639,Z3868⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1934 101),(R u57 Z2925 57),Z4013⟩,⟨Z1214,(R (R Z2191 u44 44) u59 59),Z3327,Z4125⟩⟩,⟨⟨Z404,Z1515,Z2435,Z3712⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1759 u100 100),(R u124 Z2691 124),Z3901⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),(R u124 (R u121 Z3027 121) 124),Z4036⟩,⟨Z1231,Z2250,Z3452,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1317,Z2340,Z3521⟩,⟨(R (R Z506 u76 76) u78 78),(R u63 (R u27 Z1560 27) 63),Z2511,Z3774⟩,⟨Z923,(R u36 Z1825 36),Z2794,Z3973⟩,⟨(R u85 Z1108 85),(R u57 Z2070 57),Z3166,(R Z4075 u56 56)⟩⟩,⟨⟨(R u65 Z117 65),(R u124 Z1433 124),Z2372,Z3579⟩,⟨Z660,Z1643,(R Z2591 u122 122),Z3820⟩,⟨Z959,(R u101 Z1901 101),(R Z2856 u127 127),Z3997⟩,⟨(R u85 Z1169 85),Z2144,(R u63 Z3227 63),(R Z4096 u56 56)⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1493 85),(R u63 Z2401 63),Z3656⟩,⟨Z768,Z1712,Z2644,Z3876⟩,⟨Z1017,(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4020⟩,⟨Z1218,(R (R Z2196 u11 11) u59 59),Z3335,(R Z4129 u56 56)⟩⟩,⟨⟨(R u65 Z449 65),(R u14 Z1519 14),(R (R Z2459 u16 16) u64 64),Z3718⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,(R u37 (R u21 Z2719 21) 37),Z3907⟩,⟨(R u85 Z1068 85),(R u36 Z2016 36),(R u124 Z3098 124),Z4041⟩,⟨(R u57 Z1245 57),(R (R Z2271 u76 76) u100 100),Z3463,Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
