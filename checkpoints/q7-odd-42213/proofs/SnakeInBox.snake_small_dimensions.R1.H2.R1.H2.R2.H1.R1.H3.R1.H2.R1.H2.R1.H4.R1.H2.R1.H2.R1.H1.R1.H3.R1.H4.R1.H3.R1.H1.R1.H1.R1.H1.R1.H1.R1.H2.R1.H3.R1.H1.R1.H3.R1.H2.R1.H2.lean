import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2751832 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452239) (lf 51682885648454) (lf 141304224751841)) (node (lf 11342585993) (lf 139100906021045) (lf 123710025212113) (lf 3211631)) (node (lf 101165137297544) (lf 127008023109831) (lf 1925227) (lf 117659019165736)) (node (lf 1035923583015338118) (lf 7449862223) (lf 2056371) (lf 136353669906516))) (node (node (lf 2483101701) (lf 483379) (lf 8255168603) (lf 3178773)) (node (lf 936845489248256136) (lf 811075) (lf 59930162520101) (lf 14362476630)) (node (lf 990878240020267148) (lf 110514274869385) (lf 68726792429613) (lf 125356405981236)) (node (lf 8560081976655523119240) (lf 62127843434569) (lf 140754200477880) (lf 1835120))) (node (node (lf 7231862348606289805445) (lf 846777897163571364) (lf 139103053766869) (lf 3309867)) (node (lf 46732801122323) (lf 117111747322053) (lf 1892455) (lf 14362574934)) (node (lf 29139809902597) (lf 1925325) (lf 69826438291503) (lf 15301640259)) (node (lf 1053944579064430754) (lf 6107603027) (lf 2072701) (lf 139653412798566))) (node (node (lf 13355901063) (lf 549472143847866394) (lf 69825364451415) (lf 3293515)) (node (lf 14295670933) (lf 47834058006599) (lf 9076870067985174806694) (lf 14228414548)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 62129789829168) (lf 15034024008)) (node (lf 15906218125) (lf 50583239802948) (lf 1153060608667254972) (lf 15906218125)))) (node (node (node (lf 1106053) (lf 7583703087) (lf 423386199232135190) (lf 141304157634784)) (node (lf 86321394720901) (lf 139100905971869) (lf 1153045214564942032) (lf 3342703)) (node (lf 12349259912) (lf 7896134315035445444742) (lf 1007723) (lf 11275165736)) (node (lf 26391030841380) (lf 14027448519) (lf 1126035161941164210) (lf 125358687682646))) (node (node (lf 4630814725) (lf 837768498751226002) (lf 16846151899) (lf 3195173)) (node (lf 3422724115) (lf 1859779) (lf 59380406698020) (lf 1925264)) (node (lf 221207) (lf 1044949476249747652) (lf 139104127590605) (lf 12080513076)) (node (lf 385069) (lf 123709085573321) (lf 8523849851) (lf 126459138850916))) (node (node (lf 4764803079) (lf 846777897163456660) (lf 139103322218709) (lf 3277117)) (node (lf 1243039680132456466) (lf 117111478853765) (lf 60480052543558) (lf 1278059)) (node (lf 55528894275589) (lf 1794243) (lf 140203773452495) (lf 876611)) (node (lf 7315267629) (lf 102157552558725185994768402) (lf 68727664902236) (lf 16912449643))) (node (node (lf 40134925950983) (lf 12550824091) (lf 6376054863) (lf 3277139)) (node (lf 117110136283269) (lf 56629748359175) (lf 136904835915977) (lf 15436374118)) (node (lf 56628003282983) (lf 13758931085) (lf 1007699) (lf 15772221512)) (node (lf 3154436111) (lf 50583239688212) (lf 8523825262) (lf 3154436111)))) (node (node (node (lf 1204359) (lf 11216124826914795126824) (lf 999917328870719638) (lf 3227907)) (node (lf 918828891648401540) (lf 1135011022429847708) (lf 140752589668560) (lf 1278096)) (node (lf 102265051635858) (lf 44535120453701) (lf 2056427) (lf 138549740404776)) (node (lf 128104447402149) (lf 14966972615) (lf 17114783975) (lf 14362214486))) (node (node (lf 11074084997) (lf 32988906012692) (lf 1810525) (lf 3211559)) (node (lf 12013707411) (lf 55531042054213) (lf 130307766132901) (lf 17046831230)) (node (lf 417827) (lf 1044949476249731208) (lf 1135037413930401964) (lf 13422362691)) (node (lf 1417379) (lf 114912724066449) (lf 8523833403) (lf 136354743648356))) (node (node (lf 9597689991) (lf 3355754518) (lf 139103322218653) (lf 3211591)) (node (lf 99516339626131) (lf 125907840311429) (lf 135805726957799) (lf 16912711804)) (node (lf 99517413531813) (lf 5436448837) (lf 1076488969238724782) (lf 1597552)) (node (lf 11879686309) (lf 14698602707) (lf 141304224653533) (lf 16643981424))) (node (node (lf 9731907719) (lf 8389107771) (lf 123710025195735) (lf 3342685)) (node (lf 188423) (lf 98531217785703672605851654) (lf 136904835899561) (lf 16644333688)) (node (lf 6912598055) (lf 8707854109071898083468) (lf 679987) (lf 139651399532616)) (node (lf 12819243183) (lf 120960574963908) (lf 9445881521099734106302) (lf 12819243183)))) (node (node (node (lf 1597587) (lf 1466419) (lf 9076798001593970114710) (lf 3350935)) (node (lf 113261375774854) (lf 1597507) (lf 106993846205060452603936802) (lf 1179715)) (node (lf 86322065875085) (lf 43985364631560) (lf 62129722662957) (lf 109963242962996)) (node (lf 128104447385737) (lf 14966972559) (lf 136905775456441) (lf 15302656100))) (node (node (lf 13221601413) (lf 101716973740197) (lf 1567320846287716428) (lf 3162411)) (node (lf 12013756563) (lf 46734412128261) (lf 1062977070778040484) (lf 1278019)) (node (lf 1466531) (lf 12175328519692063703106) (lf 62129856897071) (lf 14362001475)) (node (lf 1532079) (lf 941365585509941392) (lf 16980598971) (lf 15772467302))) (node (node (lf 10134610055) (lf 16711622837) (lf 139103053652125) (lf 3162443)) (node (lf 12147990677) (lf 8412634141899923931268) (lf 9076870068535266394278) (lf 548899)) (node (lf 125906229502117) (lf 7315497029) (lf 62129856946225) (lf 17046683715)) (node (lf 12684992677) (lf 1744981) (lf 1153060609606910172) (lf 139654620758136))) (node (node (lf 9731907717) (lf 8389107757) (lf 140202833862863) (lf 3309923)) (node (lf 14429642899) (lf 113812943986823) (lf 1117020816129425576) (lf 11274838056)) (node (lf 127005338443943) (lf 7449747535) (lf 2023635) (lf 126458065109076)) (node (lf 11745419407) (lf 120960574849172) (lf 9408965512754617893054) (lf 11745419407))))) (node (node (node (node (lf 155653) (lf 8781505959783715618958) (lf 51682885648406) (lf 141304291885304)) (node (lf 13490069641) (lf 139100906021021) (lf 141302345490653) (lf 3244399)) (node (lf 10067542152) (lf 118211393151111) (lf 893035) (lf 15033761832)) (node (lf 1384489) (lf 6375989263) (lf 1859795) (lf 138552693194836))) (node (node (lf 4630585349) (lf 417811) (lf 14967087323) (lf 3227925)) (node (lf 936845489248239752) (lf 1614019) (lf 55531981545509) (lf 1835152)) (node (lf 990895282651873428) (lf 128107132035269) (lf 110016382146554406048989228) (lf 126455917625396)) (node (lf 8560118005452542083208) (lf 62127843418185) (lf 136905708339384) (lf 16644833400))) (node (node (lf 1105927) (lf 846777897163571348) (lf 121510733455517) (lf 3326251)) (node (lf 46732801122309) (lf 125907840344261) (lf 61029808365639) (lf 1835164)) (node (lf 55528894308389) (lf 1695939) (lf 110620845065368920025317422) (lf 15302418532)) (node (lf 1417261) (lf 5704933395) (lf 68727732019293) (lf 917611))) (node (node (lf 13356032135) (lf 12819341499) (lf 6376087639) (lf 3342667)) (node (lf 99516339626117) (lf 56630151028807) (lf 136904835916005) (lf 14362632278)) (node (lf 1368103) (lf 15906513101) (lf 62129789599792) (lf 125357748158536)) (node (lf 1433647) (lf 50583239802900) (lf 2089087) (lf 1433647)))) (node (node (node (lf 1204357) (lf 3288703017) (lf 122609976631495) (lf 3162371)) (node (lf 95118293082253) (lf 139100905906333) (lf 123709958095056) (lf 3252619)) (node (lf 12349243528) (lf 8486430125394151096454) (lf 1941739) (lf 15771959336)) (node (lf 22542538801160) (lf 14966989007) (lf 17114800375) (lf 126458199326806))) (node (node (lf 2508919334607006007301) (lf 1482805) (lf 14967070875) (lf 3227941)) (node (lf 5570207763) (lf 1613893) (lf 55531914428452) (lf 1179760)) (node (lf 778263) (lf 936859236700815496) (lf 139104127590573) (lf 136351522422836)) (node (lf 483373) (lf 114912858284177) (lf 8389615707) (lf 15301697636))) (node (node (lf 2617434119) (lf 3422871575) (lf 123709890928797) (lf 3350935)) (node (lf 10537312403) (lf 125907571875973) (lf 60480052543526) (lf 1925276)) (node (lf 88253503491431971867082756) (lf 1925339) (lf 140203773452463) (lf 1925187)) (node (lf 4094009381) (lf 14430150867) (lf 68727664902204) (lf 16913358972))) (node (node (lf 40134925950981) (lf 16845856923) (lf 8523604055) (lf 3178845)) (node (lf 1237015) (lf 56630687948871) (lf 136904835915945) (lf 1335403)) (node (lf 2751782919) (lf 15906611405) (lf 1007667) (lf 13422690376)) (node (lf 7449468967) (lf 121510330785989) (lf 8523825246) (lf 7449468967)))) (node (node (node (lf 1335431) (lf 97318524493969) (lf 1108007568553951382) (lf 3252619)) (node (lf 918828892453707908) (lf 12819316910) (lf 140752589652176) (lf 1335440)) (node (lf 119857237680274) (lf 44535120437257) (lf 1941613) (lf 139649252048936)) (node (lf 101716705222823) (lf 16040714439) (lf 17114783959) (lf 136353804124246))) (node (node (lf 13221568645) (lf 29140413874196) (lf 68725718605909) (lf 3227943)) (node (lf 10403111059) (lf 46734143692805) (lf 128108474179749) (lf 1335452)) (node (lf 811043) (lf 647245) (lf 1957999) (lf 13423370312)) (node (lf 1532077) (lf 123709085556881) (lf 8255135803) (lf 138553766936676))) (node (node (lf 10134560903) (lf 311318) (lf 139103053717709) (lf 3227975)) (node (lf 117108525670547) (lf 125908377182341) (lf 131407277777095) (lf 17046929534)) (node (lf 99517145063557) (lf 6241787981) (lf 1144045712696787118) (lf 16644595832)) (node (lf 12685025453) (lf 14430134419) (lf 141304224653501) (lf 16912449648))) (node (node (lf 110510650499207) (lf 68723570860085) (lf 140202833862875) (lf 3211615)) (node (lf 5838659591) (lf 98531217821735768159698950) (lf 128108474212521) (lf 16912769148)) (node (lf 6912532487) (lf 1695823) (lf 67076786634802) (lf 117661971955796)) (node (lf 11879702671) (lf 120960574963860) (lf 9445881521099733975230) (lf 11879702671)))) (node (node (node (lf 873787397950718084) (lf 434227) (lf 1794139) (lf 3178761)) (node (lf 792713258540826760) (lf 565315) (lf 15504023779) (lf 1597584)) (node (lf 103914386186381) (lf 43985364615176) (lf 68727060930637) (lf 116560312827956)) (node (lf 128105521225897) (lf 16040714383) (lf 141303956185273) (lf 15436873830))) (node (node (lf 11074183301) (lf 103915996995749) (lf 123709890978005) (lf 3195179)) (node (lf 14161240211) (lf 55531042021381) (lf 1044961022799544484) (lf 1597596)) (node (lf 1859747) (lf 1695949) (lf 69826572574799) (lf 14362894422)) (node (lf 1925295) (lf 1008921229322190992) (lf 17114816731) (lf 15435956326))) (node (node (lf 11208351879) (lf 16711622825) (lf 9298167940976811278492) (lf 3195211)) (node (lf 14295474325) (lf 8412670170696942895236) (lf 8781695141208057757862) (lf 1335363)) (node (lf 125905692565637) (lf 7315628109) (lf 62129856716849) (lf 17047249022)) (node (lf 11611185293) (lf 51132995625029) (lf 1153060609606910140) (lf 139654889193596))) (node (node (lf 110510650499205) (lf 68723570810925) (lf 140202699612375) (lf 3178861)) (node (lf 14429642887) (lf 127008023060679) (lf 1049465172316979368) (lf 13087604776)) (node (lf 127004935774343) (lf 6375989319) (lf 2023603) (lf 14227955796)) (node (lf 16040452263) (lf 1761367) (lf 141304359002361) (lf 16040452263))))) (node (node (node (node (lf 155655) (lf 1450033) (lf 47834259308566) (lf 141304291885280)) (node (lf 13490266249) (lf 103915996946589) (lf 141302345490641) (lf 3285391)) (node (lf 12349259924) (lf 127007486173319) (lf 909419) (lf 125355600674856)) (node (lf 26940786663461) (lf 7449731087) (lf 1859763) (lf 139652204838996))) (node (node (lf 2483200005) (lf 12550840499) (lf 16846135515) (lf 3293461)) (node (lf 1204243) (lf 1630403) (lf 59930162274341) (lf 15302000740)) (node (lf 990895282651873420) (lf 114912455598217) (lf 110016824881924623630434348) (lf 12080472116)) (node (lf 8560118009301034123400) (lf 1513254010252525640) (lf 140754200363192) (lf 16913268860))) (node (node (lf 1543577607) (lf 828761849185206420) (lf 139103053766813) (lf 3178801)) (node (lf 1243022085866012676) (lf 112713432342661) (lf 56631493189671) (lf 15302099044)) (node (lf 55528088969221) (lf 1794255) (lf 110621361578709332567638062) (lf 15435874371)) (node (lf 3288703013) (lf 6107619411) (lf 68727731888189) (lf 1925232))) (node (node (lf 7305658333200028598407) (lf 12685107355) (lf 8523604059) (lf 3178833)) (node (lf 117108525670533) (lf 56630687899719) (lf 128108608659657) (lf 1835171)) (node (lf 3154452519) (lf 14832738501) (lf 62129655382064) (lf 126457259802696)) (node (lf 3288719399) (lf 46734747664404) (lf 69827243663455) (lf 3288719399)))) (node (node (node (lf 1335429) (lf 7583703085) (lf 122609976533143) (lf 3187075)) (node (lf 112710479126669) (lf 851282596235411612) (lf 140752589668572) (lf 3187075)) (node (lf 120407060603027) (lf 8486466157489704943750) (lf 1958123) (lf 11275206696)) (node (lf 26391030841352) (lf 16040730831) (lf 16712130791) (lf 14362173526))) (node (node (lf 9463472261) (lf 33538661720085) (lf 14698569883) (lf 3309861)) (node (lf 10134659219) (lf 46734412161093) (lf 59380406452260) (lf 16644178040)) (node (lf 303139) (lf 1044945627757707400) (lf 130307497500845) (lf 138550545711156)) (node (lf 10994736881380318609442) (lf 123709085573265) (lf 8389615675) (lf 15772450916))) (node (node (lf 4764917767) (lf 409638) (lf 139103322218701) (lf 3178821)) (node (lf 12147925139) (lf 125908377247941) (lf 56631426072614) (lf 1278064)) (node (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 131407143362735) (lf 1925315)) (node (lf 7315234853) (lf 14698586323) (lf 68727664771132) (lf 17046683755))) (node (node (lf 1188972292462395396) (lf 1548349) (lf 8523604047) (lf 3277149)) (node (lf 188435) (lf 56630687883271) (lf 128108608430249) (lf 1925283)) (node (lf 6912548903) (lf 14832738445) (lf 811091) (lf 136352864600136)) (node (lf 495422350444249102) (lf 117112149942421) (lf 8523726942) (lf 495422350444249102)))) (node (node (node (lf 1597575) (lf 97318390276241) (lf 1108003719927611542) (lf 3293443)) (node (lf 113809185431687) (lf 499761) (lf 1859683) (lf 11275468840)) (node (lf 119859250954395) (lf 43985364631620) (lf 68727060930661) (lf 12080144436)) (node (lf 101716705222821) (lf 13893165199) (lf 16577781975) (lf 138552827412566))) (node (node (lf 10000375941) (lf 32988905898004) (lf 68725718556749) (lf 3309863)) (node (lf 12013723795) (lf 55530236715013) (lf 130307497435301) (lf 11275567144)) (node (lf 1351843) (lf 876621) (lf 69826572574823) (lf 14227767363)) (node (lf 1925293) (lf 123709085524113) (lf 17114833147) (lf 139653278580836))) (node (node (lf 11208302727) (lf 12416622761) (lf 121510330736797) (lf 3293511)) (node (lf 117110136283283) (lf 8412670172896167502018) (lf 128108608413863) (lf 11275624488)) (node (lf 125906229469349) (lf 7315529805) (lf 9372022478413690945710) (lf 16912449603)) (node (lf 11879686285) (lf 14698569875) (lf 141304224522429) (lf 17046683760))) (node (node (lf 11342520455) (lf 4094074925) (lf 123710025162959) (lf 3318163)) (node (lf 712727) (lf 118211393167559) (lf 136904835670185) (lf 17046986878)) (node (lf 88859811084653856798556166) (lf 5436465223) (lf 2056439) (lf 15034122324)) (node (lf 16040468655) (lf 117112082825364) (lf 9445881521099197104318) (lf 16040468655)))) (node (node (node (lf 1089541) (lf 3959857203) (lf 6376104027) (lf 3211529)) (node (lf 936828446616682632) (lf 581699) (lf 1876069) (lf 13422952520)) (node (lf 121506572181645) (lf 114912455614661) (lf 68727060930605) (lf 117659824472116)) (node (lf 128105521160329) (lf 8781650092566125265038) (lf 140754200477928) (lf 1835115))) (node (node (lf 13221666949) (lf 103916265447589) (lf 139103322218715) (lf 3244331)) (node (lf 7748434236364146507923) (lf 97926681079912863791333380) (lf 1062975421309026468) (lf 13423050824)) (node (lf 1351717) (lf 1679555) (lf 69826572574767) (lf 1835075)) (node (lf 1532067) (lf 1728595) (lf 17114816699) (lf 136354877866086))) (node (node (lf 13355835527) (lf 136351858458792) (lf 9298154428528259072156) (lf 3244363)) (node (lf 12147925125) (lf 8412670172895966150788) (lf 9076843046387410583718) (lf 1597603)) (node (lf 125906229436549) (lf 7315496973) (lf 62129722499121) (lf 116561655005256)) (node (lf 15906218149) (lf 51132995624981) (lf 1153060609606779068) (lf 15906218149))) (node (node (lf 11342520453) (lf 11658900734477227950124) (lf 140202699579599) (lf 3309933)) (node (lf 117657878806662) (lf 118210990497927) (lf 1117020816129196200) (lf 109962437656616)) (node (lf 127005338427527) (lf 7449731143) (lf 2056419) (lf 15772319828)) (node (lf 12819226767) (lf 52232641470487) (lf 141304359002337) (lf 12819226767))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288719401) (lf 51682885550102) (lf 141304291852512)) (node (lf 7379454313395251101828) (lf 139100905971885) (lf 141302345474257) (lf 3309935)) (node (lf 101165137297544) (lf 127008023044231) (lf 876643) (lf 126455112319016)) (node (lf 22542605918217) (lf 4058707078566841466894) (lf 1728691) (lf 15034138710))) (node (node (lf 4630683653) (lf 12148170899) (lf 14832853147) (lf 3178789)) (node (lf 1543675923) (lf 1728707) (lf 59380406698052) (lf 15436218470)) (node (lf 990895282651824268) (lf 128106595131529) (lf 110016824868412175078228012) (lf 15772057652)) (node (lf 8560118009301034107016) (lf 1513271052884099148) (lf 2056315) (lf 17047486590))) (node (node (lf 2617319431) (lf 846776247694688404) (lf 123709890928845) (lf 3244337)) (node (lf 1243039678052057092) (lf 125908377215173) (lf 61029808136231) (lf 15436316774)) (node (lf 55528894341157) (lf 1925327) (lf 110621361574202983892762670) (lf 15436636262)) (node (lf 4094042157) (lf 5839151123) (lf 68726792364093) (lf 16644923512))) (node (node (lf 1122313) (lf 12819325083) (lf 69825364418639) (lf 3211601)) (node (lf 117110136348821) (lf 47833655336967) (lf 128108608659625) (lf 15302156388)) (node (lf 25841275035655) (lf 15906480325) (lf 1007715) (lf 13422649416)) (node (lf 7449485359) (lf 414377900465750036) (lf 69827176546398) (lf 7449485359)))) (node (node (node (lf 1597573) (lf 7583703081) (lf 1108007568553951430) (lf 3195139)) (node (lf 112710479093893) (lf 1135011022429913260) (lf 1153045214564942032) (lf 3219847)) (node (lf 120409073885339) (lf 1646665) (lf 1925347) (lf 136350717116456)) (node (lf 26391030824968) (lf 14027448463) (lf 16712130775) (lf 15772336214))) (node (node (lf 10000343173) (lf 32988906012708) (lf 9224371956933029675162) (lf 3326245)) (node (lf 10403094675) (lf 55530505183301) (lf 130307766132933) (lf 16912613500)) (node (lf 319523) (lf 1044949476249747592) (lf 1067481769849749676) (lf 139650057355316)) (node (lf 1433773) (lf 123709085556937) (lf 8523833435) (lf 15301738596))) (node (node (lf 4765048839) (lf 409622) (lf 123709890863261) (lf 3227973)) (node (lf 14295408787) (lf 117111747289221) (lf 60480052314150) (lf 16644276344)) (node (lf 88255274414894044026257412) (lf 1679437) (lf 1144045712696983758) (lf 917571)) (node (lf 7315365933) (lf 14295916691) (lf 68726725247036) (lf 17047576702))) (node (node (lf 1188989884648439812) (lf 4094124085) (lf 12913288357382577635406) (lf 3293533)) (node (lf 5838659603) (lf 98530627489893313900199942) (lf 136904835899593) (lf 1335408)) (node (lf 56627600613383) (lf 15906480269) (lf 811059) (lf 138551887888456)) (node (lf 11879702695) (lf 121510330671253) (lf 9445881521099734106334) (lf 11879702695)))) (node (node (node (lf 1335443) (lf 97318457409704) (lf 1108007568553853078) (lf 3326211)) (node (lf 113811198713999) (lf 491568) (lf 6913040483) (lf 12080775220)) (node (lf 119859250946194) (lf 40136872591368) (lf 62129722662989) (lf 13087703092)) (node (lf 101716168319113) (lf 16040845519) (lf 2039929) (lf 139652339056726))) (node (node (lf 11074117765) (lf 103916265447603) (lf 1567303803656110156) (lf 3326247)) (node (lf 14161207443) (lf 55531042086981) (lf 1062977070778040516) (lf 12080873524)) (node (lf 1368227) (lf 745551) (lf 62129856897103) (lf 14228676692)) (node (lf 1433763) (lf 1008921229322191048) (lf 16980599003) (lf 15435915366))) (node (node (lf 13355786375) (lf 136901614280873) (lf 139103053717661) (lf 3342663)) (node (lf 10537312389) (lf 7822338331541218279556) (lf 9076870068535266394310) (lf 12080930868)) (node (lf 125905424130181) (lf 6241755205) (lf 62129856946257) (lf 16913031292)) (node (lf 15906250925) (lf 8043744303020015894674) (lf 139104127525053) (lf 138555109113976))) (node (node (lf 13490004103) (lf 8389107765) (lf 140202833862871) (lf 3228003)) (node (lf 5838659591) (lf 127007486189767) (lf 1117020816129425608) (lf 98967321215016)) (node (lf 96218610196615) (lf 6376005711) (lf 2023651) (lf 125358553464916)) (node (lf 12819226791) (lf 990909030104334484) (lf 9445881518900173848766) (lf 12819226791)))) (node (node (node (lf 1409359877) (lf 3557187603) (lf 6376087635) (lf 3227913)) (node (lf 936845489248256140) (lf 680003) (lf 59930162520133) (lf 14228258900)) (node (lf 846763051944411276) (lf 128106595147973) (lf 68726792429645) (lf 15033860148)) (node (lf 6789194545579406164104) (lf 1712209) (lf 1153058410315186360) (lf 1925344))) (node (node (lf 13221798021) (lf 101716973625493) (lf 123709890977949) (lf 3260715)) (node (lf 1220629) (lf 97926681115943859833552900) (lf 1062977070777794724) (lf 14228357204)) (node (lf 55528357437477) (lf 1794253) (lf 69826438291535) (lf 1835203)) (node (lf 1925307) (lf 5839167571) (lf 9372081034554964132026) (lf 138553901154406))) (node (node (lf 11208417415) (lf 4094124083) (lf 1826911) (lf 3260747)) (node (lf 14295408773) (lf 1630279) (lf 9076870068535266164902) (lf 13423108168)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 62129789829200) (lf 117661166649416)) (node (lf 15906349229) (lf 51132995510293) (lf 1139548160517701820) (lf 15906349229))) (node (node (lf 13490004101) (lf 103916399665309) (lf 1144036915530088654) (lf 3342701)) (node (lf 12416376981) (lf 127007083520135) (lf 1117020815994978472) (lf 116559507521576)) (node (lf 783718705347707014) (lf 5302181903) (lf 2056403) (lf 14227996756)) (node (lf 16040583343) (lf 52232641372183) (lf 141304358969569) (lf 16040583343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9223eec2e50801 0x17aa3efc0e302a6 0xefc20147e18b52 0x7640ed811e8fc7) (w 0x17242b483e08fcb 0x1fa62b485ea8fcf 0x103a3f5c1b9022d 0x9423f6c59308fa)) (q (w 0x101a3f7c4cd0ade 0x594126440785ca 0x15ec2c284d88fe3 0x1fd629a85e88fe7) (w 0x1fde2bc857f0bdd 0x4840938265022d 0x1fee2b5824e8ff3 0x15c420147fd8bd6))) (q (q (w 0x20062bf83f28fff 0x86c12748038bb2 0x1762403c0f5100b 0xefc1f148098b6a) (w 0x20362c984129017 0x1012407c5a90b99 0x204e1df881181ea 0xefc07a846b0805)) (q (w 0x10442bc8416902b 0x105e23a82f50823 0x205e07482c907e9 0x1cb439785fb1011) (w 0x125c26448198e56 0x207607083f29037 0x96c40fc4f50b49 0x208e347865a9043)))) (q (q (q (w 0x1c3a412c5b50bb9 0x1772413c25504b2 0x20a62fe85b5050e 0x12aa415c2fd00c9) (w 0xbec26e482d8ada 0x20c617d8414905f 0x20ce20085690bcd 0x1caa41ac2c107e1)) (q (w 0x209e41386f704b6 0x104241bc5b50bb5 0x20ee23b883985fa 0x1afa412c5fd1049) (w 0x90a41ec6b701c2 0x7a4126483f8af6 0x210616083f883d3 0x1e5a421c21b0465))) (q (q (w 0x1cb2422c58b0b1e 0x1e12423c78301c2 0x1dfa424c72f01c2 0x1982425c72901c2) (w 0x6b419c86410cea 0x213e2c785a0909b 0x90a428c76d0ebe 0xe144194853844e)) (q (w 0x13d42d1437f86fe 0x20ce17e801a870b 0x190e0d686190c85 0xfca42ac58f0b45) (w 0x15bc25548578796 0x216e14485dc90b3 0x217638082550e39 0x20f406c80db0e35))))) (q (q (q (q (w 0x217e22b83f2907b 0x2186196835f065d 0x1d4e37887530035 0x68a419c2a51065) (w 0x1782431c135026e 0xefc1f248658a26 0x21a6238883890cf 0x10ba435c5af0bd5)) (q (w 0x15c41f2486d8b6e 0x190632081ac90df 0x124a438c58b0b41 0x96c3d1487388a2) (w 0x114442d48758e06 0xf54086842e90ef 0x100e3f4840287ab 0x21e618082f70ebd))) (q (q (w 0x40a43dc4551081 0x19c085487d8106 0x220613b880e90ff 0x42a441c143045d) (w 0xb1c25d488581ae 0xce44118680910f 0x17ba411c5430d03 0x1a2c30848898b6a)) (q (w 0x2236003863d1117 0x12dc25d81dd0a61 0xa0414381c0911f 0x1c445865c8503) (w 0x86c117488b8672 0x224e2b384a89123 0x12e244ac529096d 0x15bc12648978a52)))) (q (q (q (w 0x226e10d824c9133 0xa0e141828b0381 0x12aa44ec1f90131 0x186430b489f8286) (w 0x18662dd85888c2f 0x129a450c5710499 0x22961f088a38ada 0x622429c0d110a5)) (q (w 0x16a42e448a78286 0x22ae2db85889153 0x172a456c2770461 0x22c613b88af8a3a) (w 0xf82459c5590b95 0x184400348b58562 0x14543b546118c26 0x3ac12946138ec6))) (q (q (w 0x1c641588720916f 0x22ee1ac85c89173 0x8c2446c88d0359 0x18f40d648bd8ad6) (w 0x22fe2b384a68c7b 0x70232ec65d0671 0x1732460c28504fe 0x23161f088c38ad2)) (q (w 0x91a463c2b10629 0x6cc14948c98b02 0x233610788a69197 0x8a2467c1d90485) (w 0x22409340b98172 0x234e29584b891a3 0x93446ac56b0bd5 0x1834305800691af)))))) (q (q (q (q (q (w 0x183615583e08c17 0x12ea46cc21b04a1 0x15c420248db85a6 0x237e13b85ca91bb) (w 0xeda470c2d307f1 0xede04d80a1011a 0x1722471c0790139 0x96c2d148e58a2a)) (q (w 0x23a61e5841291cf 0xa3a475c08911c5 0x21408548ed84ca 0x42a478c25b11df) (w 0x9642d148f380fa 0x23de2c6859c91eb 0x9dc14b48f989aa 0x83c30087db11f7))) (q (q (w 0x1f542d1825b0e26 0x23e43d384d50b1a 0x23fe15583f891fb 0xe44480c3890915) (w 0x23d439749038896 0x23f626a858d11fa 0x1c7a482c5130971 0x1e8410787a511f6)) (q (w 0x17ec26a858d11ea 0x241e47c88fd0bfe 0x168a484c3cb07e9 0x13542c6859710ea) (w 0x241c47c88fd0bfe 0x21d623585ea89ab 0x23e6119856f0951 0x176c2c081d10481)))) (q (q (q (w 0x14d42f341d183ae 0x138c24d84dc83af 0x152c0e048fd8b1a 0x242e23a840e920f) (w 0x24361e88471081d 0x132a487c2ab0979 0x4f41244911892e 0x24561c985529227)) (q (w 0x213248bc1db024d 0x133248cc53f0a82 0x13a42d1491b8ada 0x247e23587e0923b) (w 0x124a490c5670991 0x179a491c44d075e 0x113c24949258b52 0x24a621f848c924f))) (q (q (w 0x1fc442492b88e2 0x24be28a85ca925b 0x412498c5150959 0x168a499c109005e) (w 0x92249ac58d09c6 0x246c202493781b2 0xbc01882489237 0x244e05f89129273)) (q (w 0x24ee0fb805f02fd 0x137249ec2e50809 0x3841fa493f80ae 0x250e27084fc9283) (w 0x13724a2c5850481 0x161412249478b22 0x252e2ca84e09293 0x124a4a6c3cb1281))))) (q (q (q (q (w 0x185c003494f86c6 0x254623884108c2f 0x24f24a9c4770821 0xb942674955877e) (w 0x255e17f832e899f 0x2032467c8cf0489 0x2407e495988ee 0x14d42b0495b8016)) (q (w 0x257e10786aa92bb 0x13324b0c037024d 0x25961728963892e 0x12324b3c44907e5) (w 0xcc1fa496988be 0x17a24b6c10b12d7 0x15f425e496f8b52 0x17d42ba85f692e3))) (q (q (w 0xdc0ed81608beb 0x16e02d889c8bef 0x17da44ec1371275 0x4e411445f7826a) (w 0x16fe28885be8453 0x153a2aac50d0aa9 0xa94186454f8a1a 0x15462868550861b)) (q (w 0xc22185c2a50615 0xa8c16a4309854a 0xf5e15383d685ab 0xb5a16ec2a305b9) (w 0xa8c16c42d78546 0xb6e15182da85b3 0x6020bfc13702fd 0x14342a94181826e)))) (q (q (q (w 0x14be285852e8aa7 0x582298c50b0a61 0x4d40af4161826a 0x2e613480b882bf) (w 0x149a134c50d1229 0x140c29245278a06 0x148e28185228a4b 0xf220bac12f02e9)) (q (w 0xa6c15f43c9853e 0xaf614d82bc857f 0xbca177c29d05dd 0xa7417842f3853a) (w 0x52e096814a85e3 0x151a2a2c5050a89 0x14142a145478a0a 0x126628384988a87))) (q (q (w 0x53a0a6c12d0299 0x163448e412d825a 0x245607a8252829f 0xdfa0e8c28703a1) (w 0x141448c437f88ce 0x185630a80069233 0x6b2003c60f000d 0x18ec0d6460f8c72)) (q (w 0x6b631f81ac8c73 0xce231dc6590671 0x197c19c463f8cb6 0x196e33083388cb3) (w 0xf2219cc6630671 0x19dc24c43c98cd2 0x126633c84988cbf 0x18ea307c68d0c1d))))))) (q (q (q (q (q (q (w 0x1a3c314463b8d1a 0x1e34780068c53 0x18fa31cc68f0c71 0x1a2c30f463f8d1e) (w 0x188e34586228c3f 0x18ca315c68b0c55 0x1a2c32746338d16 0x194e34586528c9f)) (q (w 0x6b232fc68b0cbd 0x1a1432c41ad8d0a 0x189633a86248cb3 0x19ba32ac6750ca9) (w 0x19d430a46618cea 0x196e33a865a8c2b 0x18da317c64b0c5d 0x1d3400d46378c96))) (q (q (w 0xd0e1a1801a8c97 0x6a153c2a70035 0xa6400d42a38546 0xa96152801a8533) (w 0x6a154c2a90035 0xd2400d433d867a 0x198e37d801a8693 0x6a334c7430035)) (q (w 0x1cdc00d466f8e66 0x19de3ab801a8ceb 0x6a33cc75b0035 0x1cec00d46858ea2) (w 0x1a363a3801a8d17 0x6a347c73f0035 0x1a6c00d46fb8e2e 0x6e35d801a8d37)))) (q (q (q (w 0xd3200cc0190699 0x3c1a646bb8dba 0x5600a834c801f 0x192a1a6c6ed0d75) (w 0x4e405c464b8dda 0xa6636d82988173 0x1262154c13b0551 0x4cc32f44998266)) (q (w 0x197e36a86628267 0x19ba331c6e70cd1 0x1b8433a46698dbe 0x19d637986768cdf) (w 0x1a1233bc6f50cf1 0x1b8c34546798dde 0x1a2e374868c8d0b 0x1bea346c6e50d1d))) (q (q (w 0x1a4c34d468f8dae 0x6e359801a8d27 0x8ca34dc0110fd5 0x50c47c46bb8ade) (w 0x1b7e0a184ac8dbb 0x1bee0a18859045d 0xfe41e782c9054d 0x1b4238bc44907e6)) (q (w 0x874446473384ee 0xc40b04737843e 0x1d4a39dc245119e 0x1f1c00780150032) (w 0x1d0e07a824e8e7f 0x1d1e23984790029 0x14bc3a6c1df0bb9 0x1d5e1b3857f0ea3))))) (q (q (q (q (w 0x112440183f307f2 0x1f1e10d82308eb7 0x1fae0aa82270489 0x22242f981ff0525) (w 0x118c32d48598b6a 0x14d4391488d88d2 0x54c12248f98e52 0x24ee13b86b6923b)) (q (w 0xa8a3a8c7510bb1 0xfe440e8973879e 0x25de22b85e092eb 0x25e6497856b1105) (w 0x93a4bdc5b10bd5 0x7f404d497d8432 0xec12041f183e2 0x12a42b385c883fb))) (q (q (w 0xf0c1e0888a92ff 0x92409e84aa9117 0xfa41f080bf0ada 0x260e0ee852e9303) (w 0x17ca4c2c86f0461 0x5b426549878b6a 0x10524c4c4970a6a 0x5b4488498b8afe)) (q (w 0x140c2828560931b 0x264602182a8931f 0x264e32d867d0a4d 0xf924cac223049d) (w 0x164c4c34997817e 0x266e21888649333 0x1cfa4cec36b0a5d 0x15c4127499f88f6)))) (q (q (q (w 0x268e09e82469343 0x6b613e81ad0c91 0x91c13ec03f05b1 0x5b4266464986ce) (w 0xbe419549a5892e 0x117c07587fc934f 0x26ae20784151353 0x17724d6c0e707e5)) (q (w 0xbd43f649af86d6 0x26ce22988349363 0x125c4dac5350991 0x26e62b5824c936f) (w 0x1f3c00780150ced 0x22403d80a29377 0x26f621883e280f7 0x1b1a4dfc5130abd))) (q (q (w 0x129a4e0c6bd05f6 0x172c3e449c38a2a 0x24ba4e2c5030a12 0xe416c49c78b52) (w 0x39c09383f706d2 0x272e28485c89393 0x17e24e6c5ad0b99 0x79c2f449cf8b26)) (q (w 0xa7c14d83e093a3 0x228645083e293a7 0xd5431d867b0a49 0x19124eac5030392) (w 0x9c25646458c1e 0x199631d866493af 0x27662ca82fb081d 0x12a2292c1c90a49)))))) (q (q (q (q (q (w 0x15bc26649db8a0e 0x277e0f2825293bb 0x22924e5c5031395 0x27324f0c51f056e) (w 0x13426649cd84e2 0x79c0f2891093c7 0x279e24b84a893cb 0x278a4f4c3810991)) (q (w 0x184432349e38096 0x27b61aa852493d7 0x275a4f7c497094d 0xd6c25649d7828a) (w 0x190c33f49f186ae 0x179a292c5030a4a 0x129a4f9c5090a0a 0xbec26b49f586b6))) (q (q (w 0x27e628985d893ef 0x172a4edc50313b5 0x26b24fdc521038e 0x12842b949ad8796) (w 0x172a2e1c5c30943 0xfc15149fd917e 0x148444989fa93ff 0x2806012818a93f7)) (q (w 0x20c2501c6090be5 0x4d44ff4a058796 0x281e22f841093ff 0x281a504c5870825) (w 0x141c2534a0785be 0x16c42f44a0b8a06 0x283e00c82a4941b 0xd461a883550fcd)))) (q (q (q (w 0x19f632d867d0a45 0x1902508c6890a85 0x1a12509c2070416 0x1e3c00c800f002a) (w 0x285e1e083e0942b 0x125c4c6837d0999 0xb7c2084a1982da 0xbec1974a1b81d6)) (q (w 0xfd41b282d8943b 0x2c06a8a1f87e6 0x288e15583169443 0xb62512c01513fd) (w 0xfd41b28a27801e 0x644dd4a2987e6 0x17ec41b49bb8f9e 0x28ae2c08244906f))) (q (q (w 0x28b607582df0831 0x283e17a82fd141d 0x1f1400c80150cf1 0x28c606a82a4945f) (w 0xcba40bc3cb102d 0xb741964a3380e6 0x22ac1a64a3590c2 0xaa615482a50272)) (q (w 0x137426b81fb02fd 0xcbc0198328946f 0x7f60fe82429473 0x22242a8c1ff0aa1) (w 0x26bc41b49999332 0x28ee21285be935f 0xcaa51ec3d3054d 0x2340934a3f85ba))))) (q (q (q (q (w 0x290e30285a09483 0x27a2522c2930bf1 0x147c25349e985c6 0x274c39a4a47855e) (w 0x292e1b382d89493 0x842177c04f05dd 0x5c412646458c8a 0x293e0b98250949b)) (q (w 0x29461bc83750991 0x1cc2529c2df0629 0x295614e829b062a 0x103a52bc5130b9d) (w 0x7340a54a5988f6 0x135626a84d88297 0x134e26983930615 0x90a52dc0f702e9))) (q (q (w 0xea42484a5d81b2 0x298629a892494bf 0x21c2531c6010b41 0x4740494a658bfe) (w 0x2840ea803506da 0x14542b04035813a 0x1fc06e810a83ab 0x299e22483f886db)) (q (w 0x42a534c4af0ea1 0x14544fe473b8e76 0x29b6158831694d7 0x29aa49fc055127d) (w 0x14542e74a6b84ee 0x144c2534a6f84ee 0x29ce03c810a94e3 0x1dc1534a7581ae)))) (q (q (q (w 0x29e627785a294ef 0x105420983910615 0x197a53dc58f07a6 0x14d42f64a7d80f2) (w 0x2a0607a87e294ff 0x2a0e01f84b302c1 0x2a1608280530215 0xaf6305864d0579)) (q (w 0x2a1e12288cf02c1 0xdf429e85b11099 0x2a2620085ed0bd6 0x2a2e06580d70cbd) (w 0x2a36271849b096d 0xe1a547c53b0bcd 0xdfe29d82e106fe 0xfc21c3c2ab07e1))) (q (q (w 0x233c5414a918796 0x2a4e15884aa919f 0x178254ac2c707e1 0x107c1f14a978892) (w 0x4c41264a99883a 0x126c2c4412f825e 0x25e613b89788263 0x2a6e1f8803d07e5)) (q (w 0x27fa442c07d1109 0x2a761248243044e 0xa6254fc46b0811 0xa744084aa1815e) (w 0x2a82551c739053e 0x17a2550c3f31536 0x86c2b948b39166 0xa8414d84a6954b)))))))) (q (q (q (q (q (q (q (w 0xe7c1da8a54954f 0x10ac34c848b14ab 0x135a554c73d084e 0x2aae2c8854905ee) (w 0x2ab612a81550491 0x1d3a550c3cb1541 0x1d643a284c90a6a 0xa8414e85930b2a)) (q (w 0x2ac61cf848a955f 0x1fe2480c4751201 0x44c0078ab3811e 0xc5a55ac74b0532) (w 0x2cc0818ab780ce 0xa744d58901156a 0x2ad24d5c7310536 0x256420780b31202))) (q (q (w 0x26ac3ac4ab988ee 0x1a624d5caaf1572 0xa9c08987f90112 0x265c36d89ab07a6) (w 0x2a8439a829b053e 0x11d41d4848a9357 0x44c06b8ab49543 0x1a6255acaa10532)) (q (w 0x2bc05981030106 0x2a7a4d5c9ab156a 0x2a7e07a829f053a 0x2ad614f829d0809) (w 0x2ade14d829d156d 0x2aa439e89ab1545 0x6400782989357 0x26ac22586b88533)))) (q (q (q (w 0x10c44e94aa98e7a 0x26ae4d58aa90e6a 0x10524e9c2cb0655 0x16544184aa98b2a) (w 0x2ae616383f49063 0xe1255dc4570bbd 0x9640fe438584b6 0x49c016810283fb)) (q (w 0xeb42484abd81ae 0x104c1c88414957f 0x2b0e2c784129583 0x1d62562c2590485) (w 0x13a447b4a9f953e 0xfcc1b283f4958f 0x2b2e18087ec9593 0x2b3613582670be5))) (q (q (w 0x2b3e23b88070e71 0x117c56787e10eb1 0x2b4613b892e959f 0xfe2569c4e311ed) (w 0x1842094ad5888e 0x10ac08b4ad7881e 0x2b6e181841095b3 0x2b7600884510225)) (q (w 0x2b7e2c783cb15ad 0x135c0be83970aa5 0xf4400a4ae189ba 0x218420a84110716) (w 0x15402f858f065e 0x2b8e07d841480ab 0x17c4a98ae10821 0x2b862c7830709ba))))) (q (q (q (q (w 0x57a572c54b0525 0x1fd2296c4bb0a5a 0x12bc2ce4ae78b52 0x2ba64018a670af2) (w 0x2bae2f785510be5 0x90a576c0bf0461 0x25041fc85870baa 0xf2c4d94aef81c2)) (q (w 0x2bce06d885e95e3 0x265c0814af58796 0xfca57bc29b053e 0x2a7a57cc42d084e) (w 0x25a42004a9f8bfa 0x1ae4228829f053a 0x2a7e39e8a9f0e7a 0x1d02089c42b0225))) (q (q (w 0x2b5a3a0c529154e 0x1782553c5750afe 0x144c3a04afb929e 0x1144132826b0bbe) (w 0x11d40898117002a 0x9ae008874b0856 0x17f43a789b50eb1 0xa8414e8add091a)) (q (w 0x3ec20883070e8a 0x10b45578ad68857 0x2a7c39c826b0856 0x1c52135c73d1356) (w 0x1044567811301b2 0x4407d82fd0206 0x9ac3aa8aa300ee 0x1ce2089c9ab0e7a)))) (q (q (q (w 0x10ae07580fb156a 0x36c38a893b0f8d 0x2bdc05f873501c2 0x1cc42158ab70206) (w 0x26ac13587550226 0x9ae1d7848a8227 0x10ae1d782c30655 0xfe23a0c1550489)) (q (w 0x26ae070874f858e 0x2f24dac3910915 0x3e4066822707a6 0x105c4348014817b) (w 0x2a7e1e783f290d3 0xa663a580150531 0x21a2551c0fb15b5 0x1dc07d82fd0856))) (q (q (w 0x21a60f085308857 0x12ea557c3cf1571 0x11c44364ab58936 0xa6c14f899690db) (w 0x11d414c49978e6a 0x117c200873908e2 0xa7434c8a550916 0x23434c4299853e)) (q (w 0x10c435c81210532 0x1a664cb81131492 0xfe409083690531 0x1a64225811301b6) (w 0x11cc2dd842e8227 0x44e08986b88533 0x176234cc085065d 0xd7c1b183f10afe)))))) (q (q (q (q (q (w 0x265e03f832a8d73 0x1682457c279115d 0x77c2984a4984b2 0x2ade1e88ad694ab) (w 0x1682567c4eb0b45 0x96c4274adb84b6 0x2bde107856295bb 0x20c257ec2770b9d)) (q (w 0x15426e4aff87a6 0x13a417d858f146e 0x2c0606d885680ab 0x19163a486d90c89) (w 0x1cf236cc13d097d 0xc2c20741138226 0x2c1607582509607 0x104a583c0e110ad))) (q (q (w 0x33c5574b0987a2 0x2c2e03b8108955f 0x2c362ef85130ac9 0x1682587c1eb0a89) (w 0x2141984b118bf6 0x2c5622483f09627 0x112458bc5fd1011 0x2c6e07082449633)) (q (w 0x91258ec45f0915 0x42258fc155019a 0x76c0af4b21810a 0x3c00c866e9647) (w 0x19ba592c77d002a 0x28f2593c0cd01ba 0x16542088413060e 0x113c0468120947b)))) (q (q (q (w 0x21fe43f818c9653 0x9020fac1f50aa5 0x1012595c155044a 0x164426b4b2d877e) (w 0xd6c20e8338965f 0x28162ca8a049663 0xc52599c03f02bd 0x146c1d185c906ae)) (q (w 0x3040618616966b 0x10f41e8886c966f 0xea41d7801490db 0x1ffe3ff824e9673) (w 0x17640ef82630381 0x3c5174b3b8bba 0x1cdc1184a2f8f8a 0x164c1e88a588e6f))) (q (q (w 0x20d6223883494b3 0x9ec11781cd0b9d 0x6bc0dc828e967b 0x9440278404967f) (w 0xdd41784b4181ee 0x2476074891c9687 0x2c1a5a2c601109d 0x161c1224b478892)) (q (w 0x5660ac88d29693 0x144c5a5c26d0bbd 0x27de24d89f6969b 0xf225a7c3590629) (w 0x96442743c98cb2 0x2d4e1b382d696a3 0x167a5aac25910a9 0x2c6a2cfc58b0bfe))))) (q (q (q (q (w 0x172a5abc5a30af6 0xe4c1844b598a46 0xbfc26e4b5b89b2 0x9b44324b5d82f6) (w 0xdbc0f0852e90cb 0x2d8622885dc96bf 0x23fa5b1c57f07ed 0x21408148ff817e)) (q (w 0xe2e1c5849296cb 0x12325b3c2df0659 0x9b44cd4b6988ee 0x2bfe07c8afe9337) (w 0x2bea5b5c03f05ad 0xf2c4b34afb889a 0x1266150849896db 0x21a2099c2a10265))) (q (q (w 0x15744f642a186de 0x27b61e58ac290d3 0x2c42561c0e1164d 0xd8435c4b118b16) (w 0x4c62c681308d73 0x2c7a593c5031661 0x9645ab4b1f84aa 0x27562ae89d49663)) (q (w 0x29ea4f0c43513c1 0x16d44d74a7b8022 0x1a6e1a2869a935f 0x264a4bac0e112e9) (w 0x164c4cc49938a06 0x27ee0e289fa9333 0x280a1bfc46706fd 0x15dc26f4a038b22)))) (q (q (q (w 0x89c58f44db89b6 0x28861e78a2089bf 0xd424d7c5fb135d 0xe841bf4351886a) (w 0xcb401e8a3486ff 0x2d5e0a18842963f 0x28925b7c497113d 0x200442d4a258032)) (q (w 0x1b7a5b8c45701ce 0x266e37d88b51336 0x17845afcb5f024d 0x27964f2818896e7) (w 0x141431e85190a89 0x8ca341c12f0d06 0x4bc15e4b758292 0x2dde2fe8888857b))) (q (q (w 0x15ec4a088cf1635 0x96407085a10af2 0x84432289ea919f 0x97c1264645825e) (w 0x226644c84ca93d7 0x12cc16c4b7983ce 0xb942644b7b807e 0x1e6c4c6870296fb)) (q (w 0x2e0624b8b7c96ff 0x14ba52ec25514b9 0x3e433b4b8386c6 0x3a45184b8581f6) (w 0x164c1e8841881d3 0x3bc11182508833 0x10d445d83e09463 0x2e260f58546970f))))))) (q (q (q (q (q (q (w 0x4bc30586210189 0x29ce06e8a729717 0x2e3607c80cd0209 0x100e07a846b0805) (w 0x241a449c893125d 0x241e2c884e10a1a 0x2e2a1c5c38b0919 0x177a5c7c0ef01ee)) (q (w 0x7ac2b14b9188a2 0x15a45474b9383ca 0x2e5613c85cc951f 0x1fae06a87eb1441) (w 0x2e5e02f80630821 0x2e6602980570821 0x12a41ac85191099 0x24325cdc12f0956))) (q (q (w 0x179a5cec59505f6 0x17a25cfc5af08c2 0x195c1784ba18ff6 0xecc1d6800e9747) (w 0x24660978918974b 0x1a305c12f0c15 0x4bc4454007825e 0x185e09786169117)) (q (w 0x1852308c12f0c21 0x4bc3204615825e 0x190e09786428c83 0x183a31ec12f0c79) (w 0x4bc31c460f825e 0x2136097884c8c73 0x6b2509c12f1425 0x4bc29241ad825e)))) (q (q (q (w 0x2a260978a888a4b 0x2cda39bc12f0e6d 0xabc253412f825e 0x14fc3dd42af909a) (w 0x35c3a94b378a76 0x18d40ba4ba78196 0x13944fb4ba98c2a 0x2eae30a864093ef)) (q (w 0x2eb63c481430e01 0x186a5d7c081033d 0x18543164bb18c16 0x16343e0462d829a) (w 0x543464bb38b16 0x2ed63cf8019001e 0x132a5dbc6170671 0x226a5dcc2510ade))) (q (q (w 0x50c1194bbb82e2 0x7840ef8126977b 0x3ec5cc8102977f 0x2e5c5cc882a9783) (w 0x19ac21b482b81f6 0xc2c2084b978c76 0x943164bc3947a 0x157a316c22f0462)) (q (w 0x2f1629d85e706ee 0x2e2a5e3c147045d 0x79c2a14bc9814e 0xdac1b1848a9797) (w 0x2f3e1568bb6979b 0x2f4616480df07f1 0x2f4e28585110bb5 0xd0425b8b6b0971))))) (q (q (q (q (w 0xc225b5c50f0a16 0x2fc4214bd580ae 0x3ac0c3810117af 0x19c10d824f1136) (w 0x2a742c3894097b3 0x2f6e0708a850486 0x2f7626c806309ad 0xbc25efc50f0a1a)) (q (w 0x1b2a5f0c65d0ca6 0x2f4c3e54be381b2 0x424056810a97cb 0x2fa60b6889a97cf) (w 0x17a43f084651231 0x243e09e890e97d7 0x1e3a53cc58f14f1 0x17d42c9845f1502))) (q (q (w 0x2fb628685110be2 0x94a5f7c51d1099 0x2fce0758bf182da 0x23ba5fac16d0319) (w 0x185c5d14bf781c2 0x1f2c55d86ca9747 0x142c28885d897f3 0x50c25c87ac97f7)) (q (w 0x143c285818f027a 0x12e459984b697fb 0x143c28581b51667 0x33406e864a97ff) (w 0x300e02f817e9803 0x2f7e26c8bdf02fd 0x301601e80af0549 0x40c06b80cb0549)))) (q (q (q (w 0x9b413b8be4980f 0x30265c886ca97cb 0x2a6a605c3cb1629 0x2fe2606c4490796) (w 0x142c288826d04ee 0x303e09e889097f3 0xfa2608c0610619 0x11dc2fc4c13845a)) (q (w 0x94a60ac50d0a22 0x73c2544c1787fe 0x2043544c198396 0x30763f487dc9837) (w 0xa4260fc6010f3d 0x3086120824501b2 0x932611c083065d 0x1ba4eec16d13ba))) (q (q (w 0x3dc48d4bb19762 0x18ac31e491b85da 0x16ac21985c8984b 0x30a613b87c6984f) (w 0x235a615c4490925 0x305c46b4c2d88be 0x305260bc16d13ba 0x164c0df81bb0526)) (q (w 0x30be3218688982b 0x17ba618c0630615 0x16345ef4c338b16 0xa34228879e97bf) (w 0x17640df81b504b2 0x142c28887cb17a6 0x30d60a189e697a7 0x143c0dd850d17bd)))))) (q (q (q (q (q (w 0x1eb428a8c3497bf 0x964385872717fe 0x2f4c12d8bdf0f72 0x16a42e54bd38f8a) (w 0x2f4e5e985a497bf 0x2b9c3dc4c37983e 0x17fc3e787c50b1a 0x30dc3e58bd30f3e)) (q (w 0x17fc4e387ce9873 0x30e447a872704ee 0x30dc3e5879f0f8a 0x239c5ff4bd397a6) (w 0x30e447a8bd30f5a 0x2ffe29a8b8097a7 0x1f3c5ff884f0f1d 0x30e6532879e986f))) (q (q (w 0x13d43b48871186d 0x1ee427887ad0f8a 0x1e7a438cbd309d6 0x30de38588710bfe) (w 0x21c63858c1f10e1 0x1f3c4388ae70f95 0x13ac3dc87c5186e 0x2692438cbd30e16)) (q (w 0x175440e49a585ca 0x213260fc2490b0e 0x1f3a61bc5190a2e 0x298c3e58c39123e) (w 0x2f043254c3b8f3e 0x1b2c35480d914e6 0x1f3c3f0845f171a 0x1eb44bc87271872)))) (q (q (q (w 0x30ec3c788710f8a 0x30ee3cf8a630f96 0x1ee261ec26d052d 0x21c43e2858d1312) (w 0x30ec3d68c390f9e 0x1f3c57387c49313 0x262427187b91872 0x1e7c53187cb17a6)) (q (w 0x1e3c0b684ce9877 0x1da429a8c3b0b1e 0x262427184ef0f72 0x1f145e98c390f9e) (w 0x2f9414b487190e2 0x9643858727041e 0x21c42cd87c504b6 0x174185487197a6))) (q (q (w 0x2f4e10782969313 0x12f25f2c2b107c9 0xec0af4c39827a 0x12ac0a584a69877) (w 0x30fe110824c8297 0x31061588433142d 0x310e01280a71755 0xe9a622c60f0cf5)) (q (w 0xaec25543a78cca 0xbb44b14665828a 0x7ac321416f82de 0xdd4547840085db) (w 0x14441448b90951f 0xed42454c478a16 0x312e0b586109893 0x83c2b24c4d8c7a))))) (q (q (q (q (w 0x31460b687b8989f 0x314e2d5841d0b91 0x9ce2d682730b95 0x270a5fdc44917f5) (w 0x8642c44c558562 0xf2c47480eb049e 0x315262bc50f0a22 0x83414b4c55892e)) (q (w 0x213262dc27918b3 0x142c25e4c5d8412 0x13c30b4c5f8a1e 0x318e31c863098c3) (w 0x157a632c3530ac9 0x319e28d85c906a6 0x30f2631cc6302e9 0x24843fa4c69841e))) (q (q (w 0x1f2c62386ca9243 0x1172635c91f188f 0xee462b8079180e 0x165451e82fb060e) (w 0x180c3dc848d0922 0xd1c1a086ed15ce 0x21c42e085e30696 0x1f143f0845f0822)) (q (w 0xd2e6238c6b0f1e 0x1a2431e88af0a85 0x2fcc0b586170c22 0x8842d4874b0a02) (w 0x94c0f5824f0446 0x3e4325801d01d6 0x9544794bf381f6 0x30043258bf30e16)))) (q (q (q (w 0xe041a580fb01f2 0x311c2d485e90fc2 0x30221a5cc6b0f1e 0x306c081464b84da) (w 0x93c07587c7017e 0x201c39348f38436 0x30063cf834b17e7 0x142c288864b11e5)) (q (w 0x13fa325c34b0e4e 0xbec5fc82d718be 0x57c5fe859509c2 0x24cc5ec87b9052e) (w 0x1c2c12e8be9041e 0xd0428681b50c96 0x3ac44d81630a1e 0x1c9c10d8871049e))) (q (q (w 0x30043c787c50696 0x2e5a1a0c79f0f96 0x1074593804b025e 0x1f1c12785e90702) (w 0xd6c10d889b0fc2 0x16a413b85cb101e 0x1c9c3a585010682 0x23821a0c79f0696)) (q (w 0x83c3e2434b81ca 0x1c2c0b18067031a 0x192e1498bec8a03 0x13f462a8b6b0f59) (w 0x1df43b488710f72 0x192c3be47278f8a 0x6fc0dd85fd17f6 0x1aa604186a88c97))))))))) (q (q (q (q (q (q (q (q (w 0x6d43938bd5120d 0x143c1a381bf0dda 0x1aa428083d907f6 0x192c3e58be30206) (w 0xc5c48787ac8ddb 0x5b417289650316 0x1da45ea84e10f72 0x142c1a3850d0d52)) (q (w 0x142e03383fb0a1e 0x5b414889a30315 0x16441f987b90896 0x140428585790af6) (w 0x2f8c0df81b500ce 0x40c3be870b0c96 0x31420dacbe30dda 0x17e444e825309c2))) (q (q (w 0x1c2c287850d0a22 0x2fc43dc41bf81d6 0x117c16f81bf0b22 0xd043e787e3165a) (w 0x1b2a0dfc0eb0e16 0xc7c1fc85018896 0x138426c80610612 0xd1e28783470a1a)) (q (w 0x1ee4285c16d1229 0xfca1a3c3fb068e 0x300c1a385790a02 0x1c2c0da81bf0efa) (w 0xd043e78be30376 0x306c08541b58f3e 0x2fcc5f181b504aa 0x6d460a878e836b)))) (q (q (q (w 0x6d63cf83410f9e 0x2e2a0ddc5670995 0x3d43ff41bf82d6 0xd1e07b86108683) (w 0x140614b81851135 0x288a286c1731235 0xacc1f4450f80ce 0x192e0e785648a23)) (q (w 0x1842354c2b11059 0x4fc32046cb8186 0x13c0c646ed8cb6 0x158a385c2f10092) (w 0x63a393c38106ee 0x17f44c3474b828a 0xadc4fa83e08ed3 0x1e3e1be89248efb))) (q (q (w 0x196632c866d0871 0x173219bc3370871 0x1e7e219866d8b56 0x2eda3d6c5210b95) (w 0x5b44c68a310a0a 0x1f16027818a8f73 0x2d623e5c66b0871 0x18ec426867b0b5a)) (q (w 0x16b42e5467b8866 0x18ec33d87ca8f9f 0x9d40a382348f97 0x1eb613c87ac828f) (w 0x6164f381851221 0x1f2a416c0770ce9 0x1f2e219884d04e2 0x2eda438c2710f9d))))) (q (q (q (q (w 0x251a470c2b305c2 0x263a479c4e50936 0x246e3e1890f841e 0x251e17581691099) (w 0x1ebc3b588f30f75 0x268e00f8a0091e7 0x27d600f8025031d 0xb8617083a70635)) (q (w 0xe9e28485070ae5 0x1262500c53d0bd9 0x9dc3e44a238cb6 0x10cc32e4b59938a) (w 0x11443624b6b886a 0x114435e4bd58f32 0x2ec40c54bd98ec2 0x44c308863d03ca))) (q (q (w 0xcce199833697c7 0x18f219bc12904c1 0x17225f6c18902ca 0x17f43d04bf18ad6) (w 0xab417388e097e7 0x2fe62db89ba85cf 0x62a3e2c0490f89 0x1f14202804b008a)) (q (w 0x19641ad8c648f8b 0xde01b8b2297f7 0x10745fd4b23897a 0x3bc2024bfb8e4e) (w 0x81c107867a97fb 0x226a33dc297086a 0x23845f04c0182ca 0x1d0c202816d0446)))) (q (q (q (w 0xefc07a8469122a 0x2a6448a816b1236 0xefc1f183e506ae 0x300e077899491c3) (w 0x2e2a604c11311c1 0x3056089820f13ea 0xb9e01382e71745 0x23cc5d1c01f0635)) (q (w 0x19641a987d51716 0x30543e182e707c2 0x300c0b1816b02da 0x101416f8113122a) (w 0x11ac60483bf01ea 0x57a173c46308d2 0x201c17348f38a56 0x6d40e042e79502))) (q (q (w 0xa0e0da82828383 0x223a460c1b51181 0x6d4140488f836a 0x3e0da800e8503) (w 0x6200ac1b50029 0x6d43a34019836a 0x28a60da8a288e8f 0x283a513c1b5144d)) (q (w 0x6d42154a0f836a 0x2cee0da8b3a8857 0x2ce202ac1b500a9 0x6d45d24b39836a) (w 0x6d60da8a24974b 0x4b2512c2210ae5 0x16b45124c09839a 0x3056007868e944b)))))) (q (q (q (q (q (w 0x19ee33d820b052d 0x15cc0c484c50931 0x9e42e28a13025a 0x196c315867b04e2) (w 0x2a4202837b16d6 0x201c1df8b8b1792 0x10d4540841d0226 0x245460181be8933)) (q (w 0x201c1df83e1004e 0x5ac48a41bf8226 0x12660df8499098b 0x82c10784690f95) (w 0x10d424c89f5040e 0x246c0898a81037e 0xb9c540811311c2 0x6340228404837f))) (q (q (w 0x21344a389e48417 0x2f24202837b17c2 0x16b425285210f8a 0x2a043cf85cd0b9e) (w 0x22d44f08113100e 0x6fc1df83e10576 0x15cc0548b8a85cf 0x314c252849f0f8a)) (q (w 0x63224cc1130842 0x196c30f8a1300de 0xdec5f089470cba 0x44c00280a7080a) (w 0xdec0b3820a800b 0x189431d860f1426 0x44c0628b8b0c42 0x9e424c800500df)))) (q (q (q (w 0xf844e682e70576 0x2a041df880b116a 0x160df89e1100e 0x129438588711425) (w 0x3cc0b787c5080a 0x197432d86530c22 0x59e0b2818881e7 0x2894105cbe317d9)) (q (w 0x44c308849f0a42 0x44c308820a85cf 0x12943e282e68417 0x9c413c820a85cf) (w 0x1f1425485670b96 0xe040b281ec8417 0x2dac31e8a130706 0x3ca1c1c6110c2a))) (q (q (w 0xe0c07b840506f6 0x82c09f84a3144a 0xefc15d82b105ce 0x10740df89e10226) (w 0x3ce0028c031502 0x12ac105c56f0e85 0x1ba173c1bf01e6 0xb9c01285c30442)) (q (w 0x10744f088070a42 0xf940028c031502 0xb9e0df83bf01e6 0x275c138827900dd) (w 0x3cc1f282e713fa 0xefc002841d1806 0x6fc4f088071502 0x19943dc40059236))))) (q (q (q (q (w 0x125c50c816f0efa 0x1be0df8113077e 0x2f82079c5fd0919 0x22d4089806f098a) (w 0x6fc1df83e1056e 0x19d2037ca8106f6 0x82c3be42e78032 0x6fc08983bf0cb2)) (q (w 0x16540841d000a 0x6fe1d783a91375 0x3c00c80150d15 0x118c03784048417) (w 0x1be54083bf01ea 0x2a0403784690009 0x86c5a040059236 0xdec1bb831480df))) (q (q (w 0x126600a8c148707 0x4d4122449f8032 0x6432f44a38272 0x89442c44c5801e) (w 0x88432145218af6 0x183e04480408b8b 0x94a30fc56b045d 0x10146018b8b009e)) (q (w 0x8ac0898665971e 0x202c1df83e1004e 0x300c63084048cf7 0x118c19c80f5122a) (w 0x139c55a470b88d2 0x3c00a82e68f73 0x8bc252862c85cf 0x86c57e8277167a)))) (q (q (q (w 0xf841f180c100de 0x44c0028665077e 0xefc1f183e1004e 0x18b40e2829680df) (w 0x9d43204665845e 0x201c39647cb84de 0x1be33d806f10b3 0x1c2a30fc61f0b99)) (q (w 0xadc15d8113077e 0x238624b84aa8cf7 0x19ee1df867b07c1 0x14860aa85210489) (w 0x16d42fe88770d69 0x275e00287130e06 0x14844a485d30979 0x148612a8155155a))) (q (q (w 0x1e642fe88770d89 0x1d0a4f2c5b50a42 0x5541228a198432 0x275c12a89e50f6a) (w 0xf8415580bf08be 0x1bc1df867b07c6 0x22c046852e80df 0x101233dc1270bbe)) (q (w 0x1c2a4ebc0eb16ce 0x201c1df8721056e 0xf8c1f080270226 0x2d924f2c3bf00de) (w 0x275e04284f313ae 0x275c38c82ad0e15 0x2fc08980050dee 0xf8c1f080270556))))))) (q (q (q (q (q (q (w 0x201c4f283bf00de 0x275e403872e80df 0x15824f2c0810215 0x7ac14b8ab58b8e) (w 0x1a8a59ec84d13be 0x95436180d913ca 0x2cf25a0c0050e06 0x1d0c110870d18b6)) (q (w 0x10d4234841d122a 0x1ee259ec00501ea 0x316c4264b6782aa 0x13c5f0876b02e2) (w 0xa5c55a82e0971f 0x5d443389df003e 0x1417282b31712 0x2dac3198435083a))) (q (q (w 0xb86596804f00de 0x1d0c3858221171e 0x3644778b2d122a 0x95407a841d077e) (w 0x10d44468687167a 0x219e037811308d2 0x1a441708c490d79 0x3d443389150e16)) (q (w 0xefc21a888d0d0e 0x44c037843108be 0x1ad2170cb4108d2 0x1c442da85fd10b6) (w 0x1c2e0378431000a 0xb5c3b785210ec5 0x1df400e88ef0636 0x15bc5c580bf003e)))) (q (q (q (w 0x300c1f28405009e 0xd4c1ab89150e86 0xefc1ec8659069e 0x1c2c12a80f50226) (w 0x117c2348b4105c2 0x1712290c06f083a 0x1d0c19c8c5b1726 0xe7c3948469122a)) (q (w 0x117c21a871f0916 0x1c54037841d0862 0x148438f45c58a42 0x117c2e2872d01e6) (w 0x1486290806f0862 0x171606580d70d19 0x1bf2290c8070a41 0x275a385c6951892))) (q (q (w 0x242170c52105c2 0x54433d85df06de 0x2ab409382490b02 0xa2406c87df14ba) (w 0x10c4369836f84aa 0x1c4c17087db00de 0x14844eb8521000a 0x6400a801a80df)) (q (w 0x20408142e1801e 0x12a609e84a88a43 0x2a023bec5fd0fa5 0x13cc5c1406f80de) (w 0x1f7e042832d0656 0x131242dc275178d 0x144c25644c5802a 0x275e1598bce90cf))))) (q (q (q (q (w 0x2e8a4efc46b00dd 0xbc42a183e50746 0x1c32a86890572 0x18c431a86370c7e) (w 0xdf426381eb02ea 0x3bc2f688d70b5e 0x100402680050bd6 0x1be03787e3077e)) (q (w 0x1fd215cc53d0bd1 0x1ba2a1cb7d0ace 0xefc4ef8401053a 0x17a45e5829680df) (w 0x18de29e85608c6b 0x195606080c31755 0x8cc11881cb0299 0xd4e1a983148fc7))) (q (q (w 0x277e1f280bf0485 0x1edc1588b670f55 0x1c24283850516fa 0x2976155800500de) (w 0x1d9c540c0d911dd 0x9b436489df14ba 0x1438485030b96 0x14242b982190e4a)) (q (w 0x277e0378507077e 0xf943d580bf0e81 0x12a415e47419416 0xaf605f8027048a) (w 0x17f441487df0bb1 0xaf440584310f3a 0x1d041558a5d0ece 0x140c4ef87c90b6a)))) (q (q (q (w 0x143848749066a 0x86440a87cd0e4a 0x141c28485730446 0xefc20282df00de) (w 0x13c48a42bd81ea 0xefc15e80f7080a 0x14384872504aa 0x1424552400580de)) (q (w 0x1bc0028507077e 0x1be5ad84dc800b 0x9a426c42bd89d6 0xefe278859e866b) (w 0x101625f82a10081 0x12a61d782c50655 0x19623a0c5150e51 0x18045b0474986ae))) (q (q (w 0x1f7e21f873e8f57 0x202e1d683b30e7d 0x145449782b1117d 0x24de14489369053) (w 0x7024efc52b0381 0xa04595894511a6 0x234e0d181a703de 0x19d2505c8bf11c9)) (q (w 0x14c252ec07d00ea 0x12ec25c8aa586ce 0x2ad65a984b8955b 0x2cae06c88c10491) (w 0xcec1c482dd0661 0x11fc2444b2d946a 0x176419d833f06c6 0x14bc41b4b3d8ea2)))))) (q (q (q (q (q (w 0x14cc26c452f935e 0x66408548378bd2 0x55443188d29683 0x2d6e4e8863691a7) (w 0x2a92567c58d159d 0x92425d84b903be 0x77e0aa84f11292 0x12ec25c803d16a5)) (q (w 0x15dc2bd8245154b 0x2d860f181c096a7 0x2dae29c81710995 0x207a5c1c51b17dd) (w 0x113c00c4b8f8c02 0x159c5cd4ba3887e 0x15941bc85609757 0x162c2ff859c978f))) (q (q (w 0x2f8616b888e979f 0x2dda5f1c1ff0505 0x1f7a5f6c5490b22 0x11e439f47df889e) (w 0x29943ea4bef88e6 0x2e8c24c4c1b8f42 0x113424f4499887e 0xf7c1184c47887a)) (q (w 0x9dc5358c5195fa 0x18da535c21b0a2a 0xe2418646378412 0x136a62bc32d0662) (w 0xebc39f4c5f8a66 0x2616014898498c3 0x68c0c0c1ef0301 0x10cc42641ef834e)))) (q (q (q (w 0x31142914433886a 0x319612d8a64988b 0x317a15ec58d0579 0x84c0e04c5f85be) (w 0x1d241f14213842a 0x1b418d474987ca 0x31b612d85a498d7 0x1592637c3a30cb1)) (q (w 0xe5c4c34c71852a 0x275a2f8c5b50be2 0x219436e429b8536 0x17dc46446dd846a) (w 0x23260ec815e90cb 0x2eaa4c3c0c316e9 0x17b42f5853d0a76 0x23cc25d49d792f6))) (q (q (w 0x1dc3a948f3896e 0x31ce02f84dc9757 0x1ee2431c08510c5 0x13723dcc2cb02ae) (w 0xb0c44a4c75866a 0x2eae03f8baa912b 0x317a63bc1431121 0xac437d4c5f82c6)) (q (w 0x31ee228882498f3 0x1f1a63ec26d18f1 0x253c3a84c7f84da 0x32062da894f8bb2) (w 0x2332641c6150f95 0x162c2ce4c8582ca 0x16e62dc89de990f 0x277e29484590bb1))))) (q (q (q (q (w 0x2cca643c5fb190d 0x17b2644c5d90afa 0xd544c94c8b88be 0xcc01884ba9327) (w 0x323e1b18750991b 0xa0c2ee85b90bc1 0x16e664785d88507 0x17aa647c513189d)) (q (w 0x2341b84c918b4e 0x14a416184590762 0x234606b88d09927 0xf5a64acba70205) (w 0x63205dc0bb085a 0xc1426e43d780d2 0x325e0388752885b 0x27da20cc47b0831))) (q (q (w 0x95454049f78b2a 0x2c8612d8b209503 0x1492445c29f1115 0x44c5c545258392) (w 0x2fde12a8bf69717 0x2f225d8c1131761 0x95c0ef4bc98226 0x2e0e2818b8283bf)) (q (w 0x2de261bc503186d 0xa744a34b7982e2 0x251e1bb8a8e853b 0x2e6a547c98f17f5) (w 0xa244294b9b93b6 0x90c2c383f297f7 0x326614480e708ae 0xfc41b38a690b49)))) (q (q (q (w 0x15d422485d90af2 0xdba64dc6010b42 0xac44cd436f88a2 0x32763008ac69337) (w 0x2eda64fc0eb049d 0x264c2b14bb780d6 0x328e1d684c49943 0x31b2652c25b159d)) (q (w 0x11ac53f4ca78c02 0x16dc21e8b3c9953 0x32b603b832e9957 0x32be1d783a9001d) (w 0x297a2a3cc2f0a8d 0x5f447e4c2f88f2 0xa4c2f84cb185fe 0x32ce03c81028be3))) (q (q (w 0x2ed40d781b30be1 0x49c4328b908be3 0x2196144845116be 0x11cc3a380191829) (w 0x2cb46088a34982b 0x235c62f85ec946b 0xc741af82d6965b 0x304617f82a4863b)) (q (w 0x18b262fc0c31905 0x201265ac1ab04de 0x2143b54cb781d6 0x1b760a186dc9973) (w 0x51c11a81490e6d 0x1cde300859c828f 0x299a3a8c5b70ea1 0xb1c44388f30076)))))))) (q (q (q (q (q (q (q (w 0x217a65dc49b09ca 0xfe265ec0d3079e 0x1d344044cbf8076 0x394093474d8b6a) (w 0x113459240e58112 0x13944434809887a 0xb3425e48878936 0x55c46d4cc18a52)) (q (w 0x114435f4cc38936 0xae46414cc58892 0x8d4119856b043e 0x9b414a8b0c843f) (w 0x331e10e8230961b 0x226a664c2750f8d 0xb6252dc80514b6 0xd7c1c483b9174a))) (q (q (w 0x15f42d388369997 0x1d5c40148378aea 0x1d5e22b885f07f2 0xd3400a80190545) (w 0xfda666c2d3059a 0x3c5138019054e 0x2d8a513c34d002a 0x2b4c3ad4b6385b2)) (q (w 0xf346664ccf8c02 0x19ec0468b6299a3 0x19ee22b812701ca 0xa321eac3d50031) (w 0x8245d4428d84ca 0xa5c44d80f7041e 0x18cc52d4b63900a 0x188406346338c7a)))) (q (q (q (w 0x313a063c1130c16 0x17642498513073e 0x1fa42d78a888c43 0x296e58683a30bd6) (w 0x289c47183990915 0xb3c01c82d3174a 0x238e1f983cd07f2 0x296a544c3970915)) (q (w 0x21d414b85a704ea 0x2d2c14b4a5b88d6 0x334e1dc848a9697 0x335640384030e5d) (w 0x335e1af838d0029 0x2d8a66cc0db0d85 0x86c3e3822f004a 0x8d25b1c80501de))) (q (q (w 0x1e640a186fb11fe 0x190c50848ff8e06 0x8bc01280c69423 0x2c5266dc21b0f8e) (w 0x1ae42bf8cdd85b2 0x37c2718493167a 0x1cdc2248601193a 0x40a667c58d199e)) (q (w 0x24447e807100be 0x2ed45df8b5f060a 0xe41b48abb0d1a 0x32f41fc8af90afe) (w 0x115c091812715e6 0x2be613686c301b6 0x1d5a66fc4030f09 0x233c2d2475781b6))))) (q (q (q (q (w 0x33861e683f0919f 0xf342c44ce38882 0x339609c813b069a 0x232a673c0f51279) (w 0x292c1f848cb835e 0x15d42bc85d91536 0x233e12c88ce9497 0xfde25e8c3b07ed)) (q (w 0x2ed2674c4570d85 0xb62675c44108a6 0x9545338587123a 0x33b6224881d01c2) (w 0x33762248a9b19b9 0xa32677c2a71629 0xf3414c881d15e6 0x1382146c449104a))) (q (q (w 0x5f62a6817d060a 0xa34182c38b145d 0x135a2a6c4490e9a 0x201c38f4cf1871a) (w 0x11246408cce99e7 0x333e2bf8cdc9903 0x333a67ac57f1629 0x333e22485b90d72)) (q (w 0x259a67bc5750e6d 0x33d2574c44915d2 0x112454b85dd095e 0x2a5e1a682a6895f) (w 0x11242ee84af19ed 0x2fb623c8bec895f 0x33d63a185711279 0x14a45924cf781ea)))) (q (q (q (w 0x2dc43614cf98bb2 0x14d40c24cfb8e3e 0x169c4fc418592ba 0x33f62b487dc93f3) (w 0x5f400a4cff83ae 0x2ee60b68bb89a03 0x340e3818c690f41 0x75e0eb89f912b9)) (q (w 0x15fc27e82c707ed 0x144c2ec8c890afa 0xfde2cb84c112ba 0x1e9c2da8ce90bb9) (w 0x84096457d9a06 0x27e629a8bb8825b 0x2dc42be85e319a9 0x1c4080457d8d86))) (q (q (w 0x115c5af8aba96e3 0x14dc175881a9773 0x26ac5e888f285d7 0x36c1fc48f3858e) (w 0xef41c383169913 0x13121c3c7dd05ca 0x26ea681c3b10756 0x3222682c3b10756)) (q (w 0x341e36982c708ae 0x9d42f681eb0c65 0x27cc4bd8cdb1136 0x214279833093e7) (w 0x2ebc3494cdb858e 0x340098135026e 0x3bc1a34baf802e 0x34260238610868f)))))) (q (q (q (q (q (w 0xc6418a8023057d 0x1c1e38bfc857f 0xc64011806d0c3a 0x44c172850d062a) (w 0x2ff62c188948047 0xcb24dfc9bf096d 0x21455782c71822 0x304644381351986)) (q (w 0xc3400a8bfd1365 0x336c671832d0712 0xa9a4d9c2c7010a 0x11ac67e4bfd801e) (w 0x142c381446b90ea 0x333c24948758f36 0x342e43a8cfd8892 0x1312686c0e10eb5))) (q (q (w 0x1d34294838b051a 0x33fa3a6c4491632 0x1c343a6871312d2 0x14a42a6474d8892) (w 0x11ac3ea454d9632 0x16d4310446b8a9a 0x188435c8bf88a9b 0x2fe6224838b0926)) (q (w 0x2e7c4c9c1c31325 0xdfc1fb895d15ee 0x83c2a68bf90a6a 0x127422485c108d6) (w 0x264a235c1130e9a 0x257457b8b9f08ce 0x1dc429a81d707ee 0x1bf43b5820f0a9a)))) (q (q (q (w 0x11242e0811308d6 0x75e6858875093a 0xfde224854d17f1 0x299c1e6838b1999) (w 0x75c22480e1103a 0x1c4a0ebc8751a16 0x11ae3868705136e 0xb9423589a50f69)) (q (w 0x305c43a81d70bfa 0x75c2fe82e508d6 0x283414e446b90ea 0x26dc2658b9f053b) (w 0x14d40c285190a2e 0x1d9c3b18771092e 0x17f423586fd0ed6 0x150a0c2c87503ae))) (q (q (w 0x1c34389846b8a6a 0xe7c58e87dc8a87 0x1d365be8af70ada 0xaac25b85831629) (w 0x264e62783150a26 0xf141e389e3176d 0x1f7420383870ada 0xe7c1d1848b08be)) (q (w 0x11243a685371326 0x44c48d87d505ca 0xe1e2fe8543182e 0xf1e31f86670749) (w 0x257457b8355128e 0x1dc429a820f173e 0x1bf4398876b0ece 0x75c2fe8185070e))))) (q (q (q (q (w 0x61643a859709fa 0x75e3e085fd07ed 0x9b405f867b0d8d 0x50c44f86fb0d76) (w 0x2fc10f43878f52 0x1a9c1c382ab14ce 0x50c0c7806b00d2 0x75c10787b70e8a)) (q (w 0x75e3dd87650f52 0xa5c13686490bbd 0x2074533857f0b0e 0x11240eb872301c2) (w 0x61438387bb041e 0x17f42a641d790ea 0x296c391421f8892 0x83c3db87450892))) (q (q (w 0x1eec3b2821f0f82 0x87e43a81850e0e 0x85c144869b0245 0xeb404e80a10126) (w 0x25d4353809500e2 0xb341698159199a 0x20745338583079a 0x165c27e821f01c2)) (q (w 0x21d40c286e90892 0x17f44a7409383ae 0x61622481598b6a 0x1c340c28ca90e25) (w 0x322435a41d78e06 0x1c0c22481d7058e 0x2d344f341d78126 0x87e3cc814311fe)))) (q (q (q (w 0x27bc01086110d05 0x30fc1558a310312 0xfe40b68bf516d6 0x87c38f80e116fe) (w 0xbac0b784970e7a 0x178c0eb87a1041e 0x165c3cc86070b6a 0x1b0a0b7cce90afa)) (q (w 0x33a4163821f9912 0x212a0b7c09302de 0x2fc00287af0dba 0xfde59c8cac870f) (w 0x32ac4db868f05be 0x2f446868849019e 0x1d6c224800507f6 0xe1c05f86dd0a9a))) (q (q (w 0x1b121c3c4490eb6 0x13e43ad838701b6 0x24c0eb816f0b2e 0x101e60b87d4870f) (w 0xcb41d48b390619 0xaac0338ce30662 0x14de0a18b6f031e 0x2e7c28c85170539)) (q (w 0x23e44ae89b71222 0xa7648d820f0e5e 0xaac4f785131695 0x38440e8a670afe) (w 0x14dc14e820f0892 0x5bc2fe809307f6 0x1ed214ec1d7041e 0x17f4203829d182e))))))) (q (q (q (q (q (q (w 0x13e40b781d7070e 0x1124310429d8b2e 0xc142248a950afe 0x14a40eb82c719c6) (w 0x24c54a857f0bb2 0xc1614e816f0892 0xe1e1638c890d99 0x12f42ef81d91875)) (q (w 0x8ac683895d0a26 0x177a203c20f058e 0x542948cc11192 0x1dc59c832b05f2) (w 0x338c5e889ab0d1e 0xf3c2c1857f058e 0x101c28bc449152a 0x160c2bf874f070e))) (q (q (w 0xc142fe8449152a 0x24c0eb816f053a 0x32b417c820a82df 0x1c5c1e682c11672) (w 0x75e374896714ce 0x75c14ec0db0d8d 0x1e6c049859709f2 0x322436341d782de)) (q (w 0x1e6c0eb8449058e 0x15ca049c09302de 0x2e0460e85e507fa 0x259467a824b092e) (w 0x75e4038cfa82df 0x1b0a125c3ff1741 0x307c58d43059772 0x2bbc15584ab027a)))) (q (q (q (w 0x201c38f80e104aa 0x24c0eb8799092e 0x3ac287810683af 0xb9467a825514ce) (w 0x143b8872f1092 0x26dc1258a7e870f 0x5bc3b585350497 0x2fdc397416f870e)) (q (w 0x1ca447c824a870f 0x201c0b7838717ee 0x5be0eb8093030a 0x92e2b383ff0991) (w 0x6143d78ca90f69 0x25720b7c1d702de 0x13cc4d941d7841a 0xa346668a66870f))) (q (q (w 0x14ac22485fd0716 0xd3467744079632 0x33c06f8015199a 0x17f4203838b051a) (w 0x2c6429585290892 0x1fd41258a7e851b 0x3264361424b8a6a 0x101e403871f04aa)) (q (w 0x9545a444ab8126 0x2124397896702aa 0x201c002828d0806 0x5be049816f0956) (w 0x18da255c21d1969 0x6a60d482091942 0x5bc3cd81850f81 0x81414b450f8806))))) (q (q (q (q (w 0x118429e81a88a57 0x9bc13a89f30c66 0x20145b1804b01de 0x142e0837f1136) (w 0x12743db87450306 0x1e6c14687c10f76 0x24c28783870eca 0x2c6a077c16f07f6)) (q (w 0x55440e82550b0e 0x24c28780ef0e46 0x24e0b7879b0892 0x3be2bd8585146d) (w 0x3364117826d0609 0x5be3cc81430436 0x59414b8c190359 0x1d0c48a856f0442))) (q (q (w 0x83c3ce85c10353 0x1e9c2da816f17e6 0x100c38187990afa 0x56466a416f880e) (w 0x2d720acc16f0892 0xc162c1857909da 0x1f543e6820f0351 0x8ac2e087130f6a)) (q (w 0x5bc0ac8d0d0bfa 0x289c66589b48353 0x38400482cf146e 0x20741e685830af2) (w 0x10021c3c59709fe 0xd7c245845f165a 0x24c0d4838705b2 0x20741de80e114ce)))) (q (q (q (w 0x13fc0b781590892 0xbfc1fb41a98b2e 0x28dc17b8ce4870f 0x15fc2bc838712ea) (w 0x2f4440e83cd0b06 0x177c4c18246870f 0x1c5c680828087ef 0x339454484e0880f)) (q (w 0xc8c1fb8407026e 0x6a41608387063e 0x15fc2c38583079a 0x38440e8a670af2) (w 0x5bc0ac84490126 0xc8e2bf8bb88353 0x128c1678a850545 0x9546768a2114ce))) (q (q (w 0x3840d4815902de 0x95425142cf82b2 0x3844b383050e2e 0x24c0ac81a9059e) (w 0x29c063415982de 0x5be25a8246818f 0x223434341a98bbe 0x3d448a87ff1712)) (q (w 0x15942b083a30742 0x178c2da8abb0a26 0xa243d08607041e 0x1cf426085970d86) (w 0x1d8467987030f3a 0x1a32167c0930afa 0x95426f88d300ea 0xb3c2738cc319e6)))))) (q (q (q (q (q (w 0x12f2167c09302b2 0xa3466a430585a6 0x5f4140428d82b2 0x2f4c377417d8546) (w 0x9b40be86d5070f 0xf341698ccd0352 0x15e42bf8587079e 0x126c070881d14ce)) (q (w 0x574182417d8892 0x24c0be828c8353 0xb3a0bec2cf02b2 0x5ec216428d851a) (w 0xf3c1e682a7199a 0x126c4b38a670af2 0x38425184e71986 0xb3c0be828d04aa))) (q (q (w 0x15f20bec09302b2 0x32ec146c8f30ba2 0x304424d82c7096e 0x5f40ac809309ca) (w 0x12dc28b828c859f 0x1394608849b058e 0x8ac0be81590126 0x23343cc4093859e)) (q (w 0x1c7c3cd816d0f42 0x24c3d141598e06 0x337419d847e82fb 0x32ac59e84890afe) (w 0x1f42146c449199e 0x1ec4167c7d917fe 0xfec0c2828d0c02 0x1cda146c1590126)))) (q (q (q (w 0xc163008a4b09f6 0x1124049828d0f7a 0xc143b6428d82b2 0x5642248093051a) (w 0x564467817c82b3 0x1ec44d2870e851b 0x17541f943058126 0x96447a8579107e)) (q (w 0x13ec18283f781c2 0x562182c159051a 0xc1404987bd119e 0xfde27d83f6880f) (w 0x24c18287bd080e 0xfdc146430582b2 0x56404983050eda 0x1ec416787bc82b3))) (q (q (w 0x342c30085fd0eda 0x1b0a0acc09302b2 0x21ac4eb428d8eae 0x2504564827c859f) (w 0x3841248ac50b0e 0x161c5418b1a84fb 0xa1c2ea881d07f2 0x168c66a80e104fa)) (q (w 0xa342fd81590b1a 0x2be4441427d82fa 0x9f412c871f0436 0x5f4381879902b2) (w 0xfec3008c8082fb 0x5f20acc17d02b2 0x2194367427d99fa 0x5f4049815901c2))))) (q (q (q (q (w 0x5f413e85fd19aa 0x18e4137822e82fb 0x5d45d486310292 0x300c12780f710b6) (w 0x103a13ec21b1136 0x13b426e428788ee 0x50c549428d85f6 0xfde1e5840e860b)) (q (w 0x101e28285090bd1 0x10b628385050995 0x1ada23fc91f0e39 0x59462644a384b2) (w 0x143e3998bd28a0f 0x96c35a86cd0946 0x14de0b889108a2f 0x136426b806302fd))) (q (q (w 0x15362fe89988a87 0xc2c10180130381 0x2c2420885951862 0x10f42464203868a) (w 0x179604c809a8afb 0x188609c813b0b11 0x18ce38d80050e39 0x192604980050cdd)) (q (w 0x27ba33dc2f5081d 0x6ec2f446838562 0x19ee23a867a8d77 0x1b8237dc47514bd) (w 0x2c9238bc6e3000a 0x1382398ca15000a 0x1654207874d8b06 0x1f762c1840e8eaf)))) (q (q (q (w 0x302a425c59316ed 0x5400c834d0546 0x21d61d98ba5164a 0x15f244fc475157d) (w 0x164c14348c988e2 0x234e2ba898a850f 0x23ce2a48301165d 0x1da247fc98f0f85)) (q (w 0x181a3b4c59308ee 0x251e2f085df0b6a 0x163424d84e309ad 0x25960e5818892bb) (w 0x260e2bd8587081d 0x262e15282a7081d 0x1f842308467172d 0xaa420a498f800a))) (q (q (w 0x2dcc57d857f01fe 0x6c22887ab0716 0x19d4300858f04da 0x198c12d865f12f2) (w 0x21d461542a98cf2 0x1a4c44f8c790cde 0x19d430088c90552 0x19e412d865f12f2)) (q (w 0x19fc29342a98cc6 0x20f412147ab8c86 0x12ea4c9c22b04da 0x29943ba499989c6) (w 0x1404987749357 0x160c61c82349367 0x144c3a78a95017e 0xb1c2e685cb0862)))))))))) (q (q (q (q (q (q (w 0xc142b68be4936b 0x4dc09d84dc860b 0x275e371859505f6 0x27ce38e80930c65) (w 0x220e10d82771105 0x1c5a513c43f0699 0x1a2a38bcc9b168a 0x252a518c6ef0a6a)) (q (w 0x14c24a5c13b026e 0x1b9c25d84b90586 0x6c464386f312f2 0x292e377813b026a) (w 0x292c27788a70cc5 0x1a2c377816d041e 0x96432f80550d1e 0x3400b813b04b6))) (q (q (w 0x6c46104a4b8026 0x296e0de81350272 0x13d4042828d03dd 0x296c34789790daa) (w 0x2c4433186f30dde 0x4dc09a8a4b14f2 0x4c00680170276 0x154518428d8b1e)) (q (w 0x4c006801704b6 0x53c5184a4b8276 0x292c009800d002e 0x1a2a146c28d0dea) (w 0x1543478a3197d2 0xe1432f813b04b2 0x5c009800d0b1e 0x198c4c6868a9497)))) (q (q (q (w 0x197c5258a79029e 0x4c0068017070a 0x21fa0a7c28d0b1e 0x1a2c0b68231017e) (w 0x25e410786e7126a 0x86c009800d002e 0x8145d7428d84ee 0xa3436a88fb10ff)) (q (w 0x296c34786f30dde 0x4c00680171622 0x1b9c2718aac851b 0x4d40d885c112f2) (w 0x1b82525c6ef0276 0xf2c331852f18fa 0x16d4643862109c6 0x6c43748a4b0de6))) (q (q (w 0x197c0a786690b1e 0xa3412c868f04b6 0x2fa400b800d0026 0x96c12c865f0d1e) (w 0x4c0068017051a 0x4c5738678851b 0x1ba252fc017001a 0x4ec09b8a5f18ea)) (q (w 0x163c14686f5036e 0x13ac525865e9507 0x3400b8a5f0dd2 0x96452d4a5f8026) (w 0x17045418a5f0dae 0x6a146c28d0dea 0x3400b8259126e 0x1b9252dc1350026))))) (q (q (q (q (w 0xaa43724a5f968a 0x3452d868f093a 0x28c2154c0170026 0x1b9c372860115a6) (w 0x197c52d868f0552 0x5c009800d04b6 0x19a414686f314be 0x4c0068017029e)) (q (w 0xa365f4865e829f 0x96412280051585 0x1b8c09a80130272 0x9dc44842a9829e) (w 0x96c38b86e49463 0x1bbc3788ae70de6 0x4c154868f051a 0x1c5e3788017001a))) (q (q (w 0x1bc41548be90d1d 0x296e009800d002e 0x23ec37985fb15b5 0x296c36a825b10fe) (w 0x19dc2c582a90d1e 0x3400980170e2e 0x13ac43147178de2 0x4dc00982bd04b6)) (q (w 0x17ec63a42bd8276 0x4ec09b8ac709d2 0xcd2431c58d036e 0x56427188fd190e) (w 0x1bcc002866f10c6 0x163415e865f1496 0xaa434787170dd2 0x4dc378814f0dc6)))) (q (q (q (w 0x3400b81b70276 0xf2c310414f8026 0x13740db826882b3 0x1924342859509b2) (w 0x4c00b800d0de6 0x21ca154c1370276 0xe7c37286b30bfa 0x2040d082050ac6)) (q (w 0x5c3498137026a 0x124215ec013001a 0xe7c37284770bfa 0x1a1415e865f15ee) (w 0x4c00b800d0c92 0x136429982a90dde 0x1bcc32486850b2a 0x4c006813b026e))) (q (q (w 0x113c51342a9802e 0x3400b801b057b 0x12fc37343358026 0xecc18e88c70a62) (w 0x11dc19a848b073e 0xb7c2e081350362 0x13740db82690602 0x165426c86e10d26)) (q (w 0x3400b81370276 0xb62370c6e50026 0x2504564843b199a 0x86c36b8ac3103a) (w 0x11dc47480eb049e 0xf2c1ec8013001a 0x1b844b786770dca 0x137426c83010a66)))))) (w 0x19a409d81370b2a 0xaa400b8013001a 0x2a98dd2 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712789),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(17,463918595744276520),(26,8154397711225463095432),(27,98967322140813),(42,9187519004480523280552),(45,13825794191),(55,609136625549358436973267959942),(61,7674750854955835465861),(73,139102516093015),(92,12081062043),(93,117661972979867),(94,118209647952019),(99,378315014492176388),(114,8117526762517462917253),(116,7859209291242790887558),(119,8560329690578819547270),(121,1148557008301703388),(137,67),(150,10773348927599370608649),(151,15089819494550180372486),(152,9224493560170953719986),(153,218259904036963),(163,262473816140686350512724017158),(165,88255311515560969450618884),(166,10773348923201055662084),(167,1335416),(172,1126035161202991267),(175,810742502202318980),(176,1026915284316102788),(179,26391433519140),(183,71637304308265030409142420),(186,10847144907794660253702),(190,9335079439123485098071),(191,95668787273862),(192,126455716831366),(194,1148557008503054549),(212,8707894651364685815941),(214,37480611392548597437677612),(218,981897982156251301),(221,67627347927078),(223,9371959419221405409406),(224,102266259734690),(232,9445872477612233072813),(234,563012083211083824),(235,572019282331623469),(239,9298280535363058737300),(244,3355828239),(247,70126183868677649702387846),(248,860283745827127432),(250,139654017433777),(254,1121499673456427141),(257,323985703827996526502515824529388394954894),(261,1035947774888738918),(265,837766848812695697),(271,123160068006084),(276,102266662445202),(293,572019281995948055),(308,139654017376430),(309,1013431976714674377),(313,68726724976693),(318,262474119663534943666920865832),(320,1139514621721690274),(321,77380587539282836839481501),(323,1148541614467727558),(326,6198763607988143710261),(332,9408852908469007302810),(333,262470492295739760873408970758),(334,126458132602982),(336,16913375373),(337,887298196832829572),(338,896305396087570564),(339,950348591616016516),(340,8560257634083219120230),(343,147019596829555599771721415410340885545004),(348,69827176570927),(350,1013431426018992285),(351,97926681115946059326627910),(359,38387564214362226802835492),(362,1026937276964864197),(363,954875284611965060),(364,1026932878649892996),(365,1026937276696404100),(366,1026937276964839556),(368,119860593524892),(371,1135026966690889852),(373,508963389520404559),(374,15089936610131060293671),(375,12027664488512367419431),(376,12027736546106405347334),(377,12027736550504854511622),(386,3726625148993387438100),(388,963883583378350214),(389,1035941177416278150),(390,1035945575865442438),(398,954878033323925636),(401,76472970765305638580101268),(409,191323345494095),(410,123709890871459),(411,549472143847866391),(412,15053020595190753755202),(414,923326993851793540),(416,770135),(417,932334193106534532),(419,1787976885251268612),(420,986377388634980484),(421,1031445275242373253),(422,119860593524899),(424,68725181653069),(425,418877101442646084),(438,110513268105349),(439,1139534412930949277),(447,572019280922140745),(449,52232104517700),(450,136905708085417),(451,10939236393),(453,140752589652175),(467,7181320242),(475,554659404659050865896937603208),(479,9408960999808268959913),(483,32039854998555396720361538),(484,2150158273189152981948456065581074),(490,75566055071188231870718099),(491,328789163828887559),(507,1108007568553976006),(513,1040471),(514,623991905946860888497117528197),(515,1040491),(520,122060220711062),(523,1013428127551529110),(524,1148538315932745878),(533,1031448024156020871),(534,7181492262),(537,2535563671855448907461402672087084),(565,572019281995948105),(575,963869284827635764),(588,68010231742057156204273716),(591,981897982156111924),(592,4501496501875354517541),(593,136901614075956),(596,8301958181607116439685),(597,30225580726324976785965062),(599,77380587629359780612186300),(610,981897982156013608),(615,495452589698654246),(617,1076488417469587590),(618,616568497283720817802066059390),(621,1071984270166769830),(623,125906229469331),(640,32988905938981),(643,262463237744544753136515039236),(645,6912925737),(646,6912925703),(647,1134992875588067369),(648,414377899861377029),(651,138555176722588),(656,92918800089233),(657,13429734148748914294828),(658,37480832969660160073408558),(659,13429788191944442740780),(661,1450044),(662,4807505549463016331527576549130372),(663,9408979025202096079020),(664,138554371571884),(667,60480052568111),(673,74357719601440902301991080),(674,13503584177088541343790),(675,311994441502579288907440308268),(678,77078356088885531173904590),(679,139654017630414),(680,131407076245695),(681,139654017433774),(682,1144045712428351662),(702,1153060607929073883),(719,1148554809748234424),(732,9445872513899271258321),(735,1144052860663316666),(737,37782953708079925550268453),(738,123155839623302),(754,62266173747773407411372166),(760,633902378470275643323539095725),(762,1153061708313116862),(763,125355601207437),(773,1751936540138848260),(774,108308070047826),(775,59243416400319521383055493),(776,1787965337157812228),(777,1026930674592751688),(778,1823994134176776196),(779,1842008532686258180),(780,9408947487359716966578),(783,563000534983155748),(784,137455463973027),(785,3252501),(786,3318037),(788,3219749),(789,3252517),(790,2028404386586195586886435954900998),(791,3350821),(793,117661972725812),(794,110621398517234025747824700),(795,69826572550191),(796,1769972931565568044),(797,14352044320389790793794),(798,1783483730447679532),(799,14499618272979467206722),(800,1819512527466643500),(801,1842030525603495980),(802,2271773491464582780508344156209156),(804,9334710100518767632471),(805,508950742452011053),(807,3252549),(809,3252551),(810,2150145887743171664255145149112326),(812,37480611536681379444654146),(813,14942340130748496445506),(814,14610298737421724516418),(815,756685010740740136),(816,3318109),(817,1026900988382969956),(818,247607957346947703477079523334),(820,900800198816596040),(822,68725651497020),(823,954843394345042004),(826,1134987379439861884),(827,1143994578694602878),(828,80273342496880),(829,9076811512392852299977),(830,2271899778577775274351287710793772),(832,13540387581146570522690),(833,486445391383535689),(834,963850593599782998),(837,1035908187637710950),(838,123155101302916),(839,810728206269186100),(841,80274013601924),(844,1044949476249747625),(845,113811198795911),(852,454910297179234340),(860,1153060607123661005),(861,69826371182630),(869,119989023840511190087385094),(876,1062977070777794597),(878,77380587498685011130130452),(879,486444289657053225),(886,17614319690372888063741565640026431525),(893,1153045214095073481),(901,8302034753244128411688),(915,62128782958640),(920,981902380739707084),(921,138548934582325),(923,1139547611433074913),(925,8412544059460740776084),(927,1117012568181407864),(928,810716659719118900),(929,712754),(931,1148541615004549255),(932,307041169597790880169370075156),(933,454889953395015685),(934,9076870067984168173734),(935,1031445275242733716),(936,9445872501804106473676),(937,1116972980930379896),(939,8781690632659889864870),(941,9445872501804441968788),(948,1148557008301646014),(958,1157565307067269232),(967,572025878461669447),(975,68725584339004),(981,307042076882518952194490089516),(982,68727664844845),(988,1040457421494231173),(994,391858250309730311),(995,4026966036),(997,1819512527668027438),(999,68726724984891),(1006,1108010317802823878),(1007,9150598491985956544632),(1008,8523849822),(1009,88255274419400942389723140),(1010,779213455781740692),(1011,563009333223923780),(1012,8523595859),(1013,7859213796492960931987),(1014,1148536116574019782),(1015,56629546762262),(1016,3355828265),(1017,1071984270166614182),(1018,69827176570983),(1019,1153061708313116883),(1020,8117549263472565567628),(1021,1007638),(1022,8523595798),(1023,6308945942),(1024,138003474981012),(1025,9445872506202152935572),(1026,434198),(1027,712757),(1028,9335065932723455115348),(1029,9150598490336890331256),(1030,1148539965200285846),(1031,69827377725500),(1032,5839142982),(1033,5839167558),(1034,8523538517),(1035,968391031363379333),(1036,71334740735372763992096820),(1037,60480052568134),(1038,120960574963893),(1039,1153058407294894249),(1040,140754200109225),(1041,2271904730338006202848682145497134),(1042,1148557008301686972),(1043,101712879058984),(1044,4612194980716322824252),(1045,999917328266281095),(1046,9298064316948259307644),(1047,74357498236005668642955430),(1048,1040449725517078678),(1049,7933005284632488460420),(1050,1013427028241260745),(1051,1130531065322324095),(1052,999917328266346631),(1053,9408852905719019782279),(1054,9999908916),(1055,1112492474403037332),(1056,990909029768831124),(1057,3557064724),(1058,136905774579798),(1059,1134989028035821620),(1060,1143996227424780340),(1061,9408979019154581078231),(1062,262470492037476332793191841836),(1063,140754200223928),(1064,9445633786827888050248),(1065,846777897163399315),(1066,136904768676024),(1067,120960709206164),(1068,138550545711191),(1069,55528894382125),(1070,963872030854643752),(1071,1139527817807241364),(1072,1044947826982305928),(1074,76472970819332340091953300),(1075,130298906443812),(1076,1639378441399312433),(1077,8523595867),(1078,1139534415481462938),(1079,46733808001044),(1080,8389492795),(1082,626465669999504546960073957460),(1083,9445872513899069612189),(1084,1040445326731427912),(1085,959379434061930644),(1086,110510986133649),(1088,69827377725493),(1089,68726255165481),(1090,101166412439685),(1091,1040457422299799716),(1092,9445881522749001547998),(1093,32039670540121858879045636),(1094,14942340133497879494722),(1095,9298203974172413624516),(1096,4026966052),(1097,4612194984565687156772),(1098,9335097462319832735945),(1099,9335097462319832735908),(1100,7382818854),(1101,434214),(1102,105014636109975),(1103,1153045214095073425),(1104,50583239442452),(1105,59380406575172),(1106,486444291267928132),(1107,454892702644117542),(1108,69827377856604),(1109,9335160511064878760114),(1110,68723033915412),(1111,68727664943149),(1112,563017031214342189),(1113,4686036011753440510001),(1114,454914145604223049),(1115,1237030),(1116,8412616116498780954676),(1117,563017029805252677),(1118,67623992074260),(1119,67627213692996),(1120,851279847053607069),(1121,68725651431484),(1122,563000536661000252),(1123,454910296977907782),(1124,1153060607929049303),(1125,1564845),(1126,508962286787174438),(1127,1153058408100176040),(1128,990895282651799685),(1129,138003139313814),(1130,8523595827),(1131,8523595814),(1132,3557081110),(1133,8560320698775009263749),(1134,47833453846550),(1135,68727664902197),(1136,56631627382820),(1137,68010194880092005005926533),(1138,563017031214735452),(1139,136905708339369),(1140,1108007568553975958),(1141,936835043887792261),(1142,1135011022027194523),(1143,110513268007060),(1144,136902687924372),(1145,9408884439714182652111),(1146,136905708339381),(1147,140754200363239),(1148,1035926878865449012),(1149,8389042224),(1150,1121523316177813670),(1151,876592),(1152,1013430876867518663),(1153,1013427028039884957),(1154,1044961022799282285),(1155,631419243840446821342454792354),(1156,118211795779732),(1157,9076811512392852299974),(1158,1108009218089869510),(1159,7584178217),(1160,60480052568102),(1161,846777897162416149),(1162,712742),(1163,8117414164280978415764),(1164,314470321470415540720478142508),(1165,876585),(1166,7859141737249454235781),(1167,8523849815),(1168,572019282465841222),(1169,1153060607928934601),(1170,69827377872990),(1171,1153045213625295005),(1172,1153045214564933789),(1173,1153045214363574429),(1174,110513267908741),(1175,563017031214735420),(1176,563012082606833700),(1177,12349259909),(1178,136904701681848),(1179,1139511872942538909),(1180,846777897163235461),(1181,98966516506685),(1182,463918595878494230),(1183,9076843046387410083975),(1184,117112082825397),(1185,5030646720144626139966433471561894),(1186,1022420481855627428),(1187,9335169523762027266236),(1188,1022418282630906004),(1189,1071983719337214115),(1190,118211795779765),(1191,9445872513899271299292),(1192,1013430327111630998),(1193,1148541614467629206),(1194,463918596079820822),(1195,8560329696077853819015),(1196,1148541614467727510),(1197,14362534021),(1198,1121527164602982598),(1199,9664077865),(1200,8117414159882394960005),(1201,56631627399206),(1202,274745968568901670),(1203,1139534415078768788),(1204,140752589652063),(1205,959382179284066437),(1206,959382181700075653),(1207,8523849838),(1208,1130533264211607716),(1209,7859263343234412232836),(1210,8117526758669507674244),(1211,9445872506201682968733),(1212,563012082606710825),(1213,8523595835),(1214,1466390),(1215,563009333827960868),(1216,56826302738913760392159300),(1217,122060220711091),(1218,3136216737647807332357),(1219,454910295165779973),(1220,1035941177416278159),(1221,74357129229031411410845828),(1222,60480052568105),(1223,38388006936215597315883074),(1224,124804368728071),(1225,828761849184550973),(1226,180243),(1227,936859236700815493),(1228,9187519006130528878756),(1229,633901768398830479986183807017),(1230,130307430523052),(1231,77078171589914098054824056),(1232,679958),(1233,22542538678277),(1234,463926292795433001),(1235,7674777890300112208007),(1236,14966513791),(1237,1148554808405721172),(1238,990910129817165981),(1239,1148557009912176828),(1240,1148536116574019785),(1241,139103254290519),(1242,69218862391205173286895669),(1243,572019281996062790),(1244,1007654),(1245,1144034165945630846),(1246,121501739794452),(1247,70126147164355526617055312),(1248,968383331761438792),(1249,563012082607079492),(1250,16912310332),(1251,572025879736918076),(1252,564567156693471051244407005341),(1253,8389484636),(1254,8389361723),(1255,9408965508355497582782),(1256,69827176046639),(1257,8449545644995674964101),(1258,37480722203630075017445425),(1259,1044962120633180246),(1260,1040453574143393993),(1261,7181475876),(1262,6912786473),(1263,9445872513899338244253),(1264,68726255427661),(1265,56631425687559),(1266,101166412365969),(1267,59380540940324),(1268,463924644064911433),(1269,4094124070),(1270,1121518367436087446),(1271,59380540940356),(1272,55531578957860),(1273,1139528365549494324),(1274,26391030702085),(1275,1071983720276877513),(1276,572019281995571222),(1277,68726255132717),(1278,563009333827764284),(1279,108312969494662),(1280,69826572435503),(1281,631425591586668718407550746814),(1282,1040449725718405270),(1283,118207567093831),(1284,1108007568553697430),(1285,4612194984565687418948),(1286,8523726907),(1287,65894390187793823386845316),(1288,277332120402588641210264829996),(1289,1819512527466668073),(1290,981902380337037398),(1291,50583642480708),(1292,1466455),(1293,122060219670551),(1294,8560329699926614810760),(1295,8412674679794329354372),(1296,1026937826452086931),(1297,262474119626695511910847709250),(1298,68726054076475),(1300,68916815457832183499653268),(1301,1130504673687797908),(1302,9076798001593969074199),(1303,119860593524848),(1304,8389042212),(1305,8560226109437932347527),(1306,4706088549381926692653258597531780),(1307,74357498236005667501834374),(1308,1044949476249747589),(1309,1144052860663341242),(1310,8523395679379461947524),(1311,564564738657337360201624387716),(1312,8117490733720443977873),(1313,9372081033456257859768),(1314,77078245480485829779865774),(1315,563005485335814217),(1316,140754200477877),(1318,6912622639),(1319,56628204453895),(1320,56631426162767),(1321,109406776270916),(1322,138554371571901),(1323,130300517253180),(1324,140202431144134),(1326,1135000024628928636),(1328,572025879736934494),(1329,1139547611433017528),(1330,140204444491960),(1331,1139534415078654100),(1332,633901773896644844117984641221),(1333,563012082606972981),(1334,454910296508121096),(1335,563012082607030325),(1336,130298906689604),(1337,101167217647749),(1338,101165607035013),(1339,7785431311700773118084),(1340,1121522215726686392),(1341,9187514494832574906515),(1342,6198763614035793461288),(1343,69826572509278),(1344,110513066680477),(1346,12349243527),(1347,68915560935102388437680260),(1349,756691059061342248),(1350,1121526065091354820),(1351,4575301489270905651248),(1352,120960709206212),(1353,454917444139032612),(1354,1031445275242807497),(1355,65894242622850078675615876),(1356,52232909922324),(1357,120960574963845),(1358,7268863942938726662278),(1359,120960574455955),(1360,1013430876867518665),(1361,122060220784775),(1362,70126147164364328548991125),(1363,138003609215111),(1364,1040449725517054102),(1365,9408884439714182586569),(1367,125908377215123),(1368,123709958094929),(1369,66498963782544987180384389),(1370,574473397570472579475550011524),(1371,1108007568822427783),(1372,1031441426750709908),(1373,9335178530960543547549),(1374,990895282651840645),(1376,1108003719927685270),(1377,99515802632276),(1379,140754200355017),(1380,117112082899092),(1381,1148544913002610895),(1382,9445881518899099820187),(1383,136904701313193),(1384,563017031214735413),(1385,140754200355045),(1386,1013427027905642644),(1387,1108007568553951367),(1388,122608030015634),(1389,140754200477865),(1390,140754200223913),(1391,1121518367436087431),(1392,75264192600716641195188359),(1393,1108003719927611527),(1394,1148549312122708154),(1395,69827377897575),(1396,77380587629359780612186260),(1397,77380661420849021262217422),(1398,81917643235378),(1400,1139528917520589001),(1401,139102516822173),(1402,139102651064477),(1403,62129789599785),(1405,1153060607928934588),(1406,68726725247029),(1407,127008023060627),(1408,120960709206173),(1409,609136020754357694537387278470),(1410,10133848102),(1411,120960709206197),(1412,1108007568822427798),(1413,110513267851399),(1414,9335178522157738754109),(1415,13503584177088541343783),(1416,140204713124024),(1417,1044949476249731241),(1419,1148557009039925468),(1420,1148557009039925461),(1421,959367887847833764),(1423,70126110207819738898407560),(1424,136902687924374),(1425,71335072983970160288530573),(1427,15053034108739421585474),(1428,8301958157414907936913),(1429,6789217066326187851933),(1432,1121523864859746468),(1433,71335183677961894102401192),(1434,4612235519709502054470),(1435,126452360929359),(1436,1013429776953188487),(1437,77380587633858430155210914),(1439,138551150149807),(1440,1049439879589830804),(1441,12027736547755672788998),(1442,1139547610023649464),(1443,1139534415213011125),(1444,950360688592978068),(1445,1139548160517701680),(1447,490936345016475718),(1448,140754200223925),(1449,611612505554079163135789801636),(1450,136904768676021),(1451,55528894308372),(1452,16912310325),(1453,572024230469533743),(1455,8744783632612264747156),(1456,102266125434927),(1458,110512261218452),(1459,1040457421158785193),(1460,1153061707440685271),(1462,1139534415213011092),(1464,828744804741554311),(1466,454892702778163205),(1467,9408979023553500029150),(1468,6912614447),(1469,1049450876786745509),(1470,495452590436966473),(1472,495452590638293065),(1473,309519165997544756919495245870),(1474,1144032512986611838),(1475,563017029335531597),(1477,234198726703366148),(1478,118209849499795),(1479,9335174021312796885161),(1480,9335178530961348853917),(1481,62127776063527),(1482,68727664771117),(1483,32039965719555534293139522),(1484,122060220211335),(1485,2292162378722577750530310229311524),(1486,1040455223679312073),(1488,8523726870),(1489,1013431426018943123),(1490,1013429776952729733),(1491,1116979029250982008),(1492,252559716987521837668862312452),(1493,1117003218305491064),(1494,8412679160296561352741),(1496,324269069379354628),(1497,136905774579814),(1498,123159933731020),(1501,6912647215),(1502,454892702778335252),(1503,1067474069576982676),(1504,122060220301447),(1505,549710364806472495737670254724),(1506,572024230469533775),(1507,62129655373872),(1508,234199826416320516),(1509,13503521126143398363185),(1510,130307229204685),(1511,140204444549345),(1512,120960574890117),(1513,7583793193),(1514,139103523545188),(1515,9999654948),(1516,139103053611080),(1517,117110606332085),(1518,9076870068535266394247),(1519,69827377856572),(1520,623991905946996022877976330372),(1521,9335128966624020021405),(1522,454910297112125460),(1523,12349235336),(1524,6912647209),(1525,314474553411819013518708391980),(1526,1148557008704381135),(1527,9408956494009484279928),(1528,68726725247027),(1530,56628070391816),(1533,1139511872942481555),(1534,65894242622850079749456006),(1536,3557154857),(1537,712723),(1538,7342691439533838475398),(1539,7342533810797765787782),(1540,10773389486384832880644),(1542,1139534415213011077),(1543,11073454133),(1545,3394583752918373408805),(1546,77077323039681759478710324),(1548,55531914371117),(1549,136901546721392),(1553,1044949476249747601),(1554,1319612968828518444),(1555,68726725238869),(1556,8389042196),(1558,14966317094),(1559,1153061707440578761),(1561,9445881521099935432926),(1562,486445391383273513),(1563,279807395833728110513388732462),(1566,1548336),(1567,483366),(1568,563005484866117705),(1569,2150098843603384418180325745795078),(1570,277331515939669825596911108140),(1571,9335065932723052249140),(1572,1013431976714641553),(1573,14647012054643396198404),(1575,62129655382057),(1576,37782916742520988477333554),(1577,68726725271643),(1578,4612194981816908292169),(1579,70126184003803232857030790),(1580,7583793197),(1581,8389533741),(1582,2292174755704676234238832587186220),(1583,2150145887743282344719585862893574),(1584,74961702832839809687953528),(1585,262474118076930293647676858374),(1586,140204444491945),(1587,563017031214809165),(1588,12684501033),(1589,79792055902417477936660484),(1590,140754200363177),(1591,2515298597341651348065471387213890),(1592,62129655382077),(1593,74357498236005667501695111),(1594,76775866388575340004229286),(1595,55529364168745),(1597,1148557008301424797),(1599,12684009492),(1601,262463237855265752722788368388),(1602,508962286787223593),(1603,140204713124072),(1605,14966317166),(1606,1044961022799061125),(1607,130299711848489),(1608,16845365342),(1609,9335083938325132976273),(1610,9150292208173934755960),(1611,9150242665829321703544),(1613,1139547610023633080),(1614,1139547610426384585),(1615,1237042),(1617,68010121075103512023670824),(1618,16711999657),(1619,1139547610493493417),(1620,69826572509271),(1623,1013429776953188485),(1624,9187519006128850985095),(1625,82473305383045),(1627,1237045),(1628,92917927379016),(1630,139102516387987),(1631,990909029164556421),(1634,139103322218580),(1635,32989308690452),(1636,3557138452),(1638,1031444175731146949),(1640,1031441426817859781),(1641,68010268698596799529156752),(1642,17047126103),(1643,1076480171736342663),(1644,15034130581),(1645,1031441426616492201),(1647,139652204519508),(1648,120960977641668),(1649,139102919499972),(1650,9224480039474923405475),(1651,56630687973449),(1653,1139533865859850446),(1656,74357498236005668240351430),(1659,6912925769),(1660,5192923331761019356561456697557076),(1662,9445872501804441968840),(1665,8043721778971679006760),(1666,9371927889075674161278),(1668,14647012053542475210756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751832,get4 s2751832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ec09b801300dd 0x164420186f480df 0x1ba415486e300de 0x192448f86f280df) (w 0xaa6009800d002e 0x9dc36b883d048d 0x1b8609a813904da 0x192437988c31021)) (q (w 0x19dc2c884e105be 0x1ba40068013002e 0x1002378c1370276 0xd4a38bc3c5083a) (w 0x27ec62e435386ae 0x1b5427386630dde 0x4c00680171426 0x204637586db0cb6))) (q (q (w 0x19e428a855d057d 0x1b8414b88110f9e 0xd4c32e864f000a 0x138416f87170db6) (w 0x4ec37486770b22 0x4c32486f3026e 0x1bc4375800d002e 0x4c32486f30dc2)) (q (w 0xdcc002800d002e 0x5c03786690552 0x263a154c013001a 0x16a440785cb06b6) (w 0xc2427085910dea 0x1437986e10552 0x4ec09b86e30c92 0x3437486eb0db6)))) (q (q (q (w 0x2e5a154c0170026 0x172c232855d86b6 0x25bc3f08381101e 0x1bac36d86e10b52) (w 0x1bcc57a801a8c9f 0x34337864f0de3 0x562327c013002e 0x1f1c34741598b6a)) (q (w 0xd3456480bf01c2 0x4c00680170b76 0x11dc52247178796 0x1bcc37087170dca) (w 0x6dc327867702b2 0x5c006866f037a 0x323c32f41598026 0x193e37384e7097a))) (q (q (w 0x1acc15e86030919 0x17043f0845f0dca 0x193a38bc5e30b2e 0xe7c18e86ef118e) (w 0x5c228831d8916 0x4ec09a8013001a 0x6c327c3d905be 0x4c006801708be)) (q (w 0x193c205862090c7 0x218c2f585a70d66 0x56438b86f30dca 0x1ba42ca894b0602) (w 0x34334806f0552 0x212a205c0170026 0xaf418e464f88ee 0x3400b86e508ee))))) (q (q (q (q (w 0xb7c09d81350026 0x6c1ec894b0602 0x19dc009800d002e 0x252c18081590816) (w 0x19a437482a90b2a 0x1bc00b8013001a 0xaa61d9848a82b3 0x11dc1a68693066a)) (q (w 0x3400b854914b2 0x139c37342bd8026 0x2bdc2af86d50a2a 0x19dc15e86e4863b) (w 0x4c006801712de 0x3ac5d042bd8a66 0x1bd464583358822 0x564299806f09a6))) (q (q (w 0x11dc372440b8026 0x12341b0834c8e2f 0x1b942fe88c90922 0x1bcc20585490e2e) (w 0x56400984d3057a 0x339215ec6e900de 0x12f466682cd0b76 0x197c10785610a26)) (q (w 0x4c006801709ce 0x2042205c13b026a 0x24bc2b087cf0b56 0xe8420586630a2a) (w 0x1524377831d0746 0x14cc009800d002e 0x247c37a431d89a2 0x1bcc33786e1063a)))) (q (q (q (w 0xaf43718649000a 0x5c334806f02b2 0x1be3748013001a 0x1bbc32f820f03a9) (w 0x5c27284ed0cc6 0x1b520acc013001a 0xaac107839f1626 0x14544fe85610abe)) (q (w 0x1b8444386630cf2 0x5644eb80050cde 0x4d4009800d002e 0xaf603781598dd2) (w 0xa4c18ec7690dc9 0x192434281bd036e 0x102e0098017001a 0x1bd42a983970669))) (q (q (w 0x192434282fb0816 0x6dc29982bd0de6 0x1ba4009800d002e 0xbec4a542bd80de) (w 0x2f2c28f86808817 0x198c14b85cb125e 0x1b842338461110e 0x4d400287e10cde)) (q (w 0x1ba40ac86eb0db6 0x4c32486f30b52 0x102c371800d002e 0x10c42e741598dd2) (w 0x1b5c561846787f2 0x19bc37089790a2a 0x1433186ef0cbe 0x138427284ed063e)))))) (q (q (q (q (q (w 0x56433b859109b2 0x102c37186490de6 0x4dc374806f057a 0x4c00680170276) (w 0x198c497867880df 0x8c42b589b5026f 0x5c05f80e10d1e 0x4da0acc013001a)) (q (w 0x5c2e684310e9e 0x1d0a09bc013001a 0x1b840ac81370ad6 0x192437980050cde) (w 0x4de009800d002e 0x12e20acc5150cf1 0x1bca15ec13b026a 0x5c009864902b2))) (q (q (w 0xd1c32e4159801a 0x16ac49e84010702 0x27bc2e582b50ad2 0x125c5c08a4702b2) (w 0x1b8417286eb0db6 0x4c32486f3000a 0x14c20acc00d002e 0x1b9c15e84bb059a)) (q (w 0x4ec09a81b102b2 0x4c32480050cde 0xa5a0acc00d002e 0x19342a282bf0ab6) (w 0xe0432d863b0d0e 0x2df4266840103d6 0x15a42d485ab06a6 0x1b6c2e585cf0ace)))) (q (q (q (w 0x1bcc00282e50dd6 0x3400b80130c92 0xaf62ab8678856b 0x10c422f848b0dc9) (w 0x159c2b685cd0802 0xaac18a839f0992 0x1b8415a8513097a 0x14373813b026a)) (q (w 0x5c00986490de6 0xc5415e82e5001a 0xad428984bd0556 0xb9409d81350dce) (w 0x192437980050dc2 0x53c03781370cd2 0x4ee009800d002e 0x13042cb849d09ed))) (q (q (w 0x4dc334813b02b2 0x4c006801700de 0x12942334137829e 0xb8c18a413b8556) (w 0x2b2416c415994a2 0x169c2c98620856b 0x10c440785cd0cee 0x1b843e380bf07e6)) (q (w 0x5c006866f0796 0x3433786f10026 0x5c3428013002e 0xa4215ec013001a) (w 0x91c37284490896 0xaf436b8ac3160e 0x4d409c81b10cde 0x3400b8685037a))))) (q (q (q (q (w 0x3400d42bd8026 0x197a15fc0170026 0x9141368255070e 0x1b5c09a8139048e) (w 0x4d600b8013001a 0x5b44ee8a0711ad 0x1b5c06c82be8273 0x14a425e4135826a)) (q (w 0x34146806e857f 0x9aa146c0170026 0x14a45af426b889e 0xa4a171c4590bbe) (w 0x213218fc1bd036e 0x159c2d784c906f6 0x1b6c3fa853514fe 0xc7433b43478dd6))) (q (q (w 0x9d437986ef068e 0xd3c3e3827704de 0x4c006821b149a 0x5cc44d431d802e) (w 0x1bac36d87cb0c2a 0x20404685e4868f 0xcec0db82050d26 0x53c09a86b3051a)) (q (w 0xa5c00b8013001a 0xc7406080c3068e 0xc7c15e821b149a 0x1bc09b8685026a) (w 0x4c0068017029e 0x8463238210851b 0xc760828b6504b9 0xb7408584f304b9)))) (q (q (q (w 0x2a84611832b023a 0x28c0508099072a 0x4c00683b50106 0x3ac290411d836e) (w 0x2fc5f4824f0daa 0x86c03786930f8e 0x5c009800d029e 0x47434942dd826a)) (q (w 0x158c07582050406 0x15543778535049e 0x122c2fe839f0dea 0x11c446482930132) (w 0x6f40db81b1069a 0x3403784c10b2e 0x1be22880170026 0x11d44808cb70821))) (q (q (w 0x8ac1ec845100de 0x304365406f8436 0x1acc03786e4823b 0xa3416e82770de6) (w 0x4dc34282bd026a 0x4c0068017029e 0x4e1748610801b 0xf8a00bc3890615)) (q (w 0x146c3f3406f9186 0xbbc2644135855a 0x112c1fc41378996 0x6c623b88e8829f) (w 0x23f426c8bcf04d1 0x124a0dbc58d09c6 0xe8444541bd8766 0xa3622589ac8407))))))) (q (q (q (q (q (q (w 0xaf62d488b3052d 0x1a3c4fc836f0cbd 0x1654075868b100a 0x34152898b0822) (w 0x165453f868a85bb 0xb7422f89a9082a 0xd0c152834905c2 0xb7600682a7067a)) (q (w 0x19dc2c984771315 0x19da16ec00d05ba 0x16542c9868b15ce 0x3415382a5081e) (w 0x19da177c2dd0cea 0xbbc22f84770fc2 0xd245da82dd0cea 0xb76006833d0686))) (q (q (w 0x154a09ac4350269 0xbbe26e84d703f6 0x1cc218fc44b07e1 0x1450a434785ba) (w 0xcf41a1834905ba 0x2504337434d801a 0x285415382a3000a 0xcf41a1834905ba)) (q (w 0x16a44724387801a 0x12f40ec89168817 0x13ac4734467977e 0x19bc18f801a894b) (w 0x3415182a7069a 0xd2419e8343176a 0x14d45be431f801a 0xf146298400867b)))) (q (q (q (w 0xf162388ad6869b 0x2492200c5fd0af9 0x1902268c7270a76 0x37c1fa45219402) (w 0x8c4061814c8a8b 0x536137821d045e 0x1a1210ec0e10485 0xc7a2aac07500fa)) (q (w 0x642f2ca2f001e 0x11cc310c3af1672 0x17fc246838b0926 0x2b245bd83f48c8f) (w 0x26ea326c2490c93 0x1d6a331c3ad0766 0x29a42ce466995d2 0x200c2bc857f06ce))) (q (q (w 0xf82337c3f307f2 0x9645ed46878d52 0x8ec12c873a8d17 0x83c0c4423b8d16) (w 0x1f040b687d50d17 0x96409e823b126a 0x23bc16c423b8e26 0x168c2bc89411592)) (q (w 0xad44a0469384b2 0x54c5a08692856b 0x212412c823b02aa 0x8ee3ec872f0f0a) (w 0x32fa349c16d11b1 0xe3c04d403f807e 0xc4085438f8146 0x25dc36946b381be))))) (q (q (q (q (w 0x76460782770fb6 0x776115815f03ba 0x772365c9790fb5 0x1e9c3008449007e) (w 0x1b6e10788fa83bb 0x774370ca310fb5 0x1b820eec7d9027a 0x1e9c09e825b1936)) (q (w 0x24ba0eec1dd0fb2 0x77411d46e18ad6 0x210c42441dd8f0a 0x1b4a11dc0bf027a) (w 0xf2c11d83f30896 0x333211dc7a70f0a 0x28f420a84230722 0x10421c8c5950796))) (q (q (w 0x28da1cbc393072e 0xc0448546e398e6 0x8042a946e78b2a 0x2b4059811e8dd7) (w 0x45e21381168ddf 0x42a378c0770ced 0x1f6c518872f04aa 0x12cc37147178126)) (q (w 0x49c0b685f70f82 0x245403085790b06 0x9744ba881d047a 0x112c085810307f2) (w 0x12ce38980db0dea 0xfe01f844b0f4d 0xfc2cb84b30f4d 0xd7401544b38f2e)))) (q (q (q (w 0x196c30a80c906b2 0x16ac3e283730c4a 0x173446189bb1426 0x110c4e6861f0b9e) (w 0x1d643e6843108aa 0x24c3ed818f052a 0x7743c2823b0f2e 0x2941e783f3027a)) (q (w 0x19c35880710cee 0x8ec06d803f0966 0x1b4c38981dd0f0a 0x36c09e87168057) (w 0x23b4093403f8da6 0x20435840c98242 0x7743c2802b007e 0x40a015c23b0f2e))) (q (q (w 0xfe0338187160a 0x2c22090c3a118dd 0x126c4cc418788e2 0x8ee164854483bb) (w 0x1f6a1acc44307e5 0xd7613b86d315e6 0x122a0a7c0db029d 0x13544ae44b38896)) (q (w 0x57a26ac49b1766 0x29943d245458fca 0x1e435745ab9622 0x17de39982968b9f) (w 0x189664d80db0da1 0x1e5238bcc9b0fa5 0x13c442a875b900e 0x297408547c59936)))))) (q (q (q (q (q (w 0x25b41c282d88f9f 0xf2c484858f1592 0x326c3e288070f2a 0xcc4b947c58c4a) (w 0x53c542810b07e6 0x143c38847e58896 0x18943e287e50e2e 0x1b42287cc9b0de6)) (q (w 0x1fac3e746258fca 0x143c423872d070a 0xb621c2c3d91936 0x2b244a0891d11e2) (w 0x77c1c285790af6 0x326c28788470e5a 0x30f441f41df87b2 0x1f4c10783d9108e))) (q (q (w 0x77c388850f0e5a 0x192458d41df9936 0x42c1518327016a 0xb664a08105150a) (w 0xb641e78a85054d 0x1acc5a4896c85b3 0x77c2d182d985b2 0xf64287872d108e)) (q (w 0x10520efcc9b0de6 0xbd4007432781f2 0xb3456a4385941e 0x143e454872e859b) (w 0x19261d983ad093d 0x2baa359c4f118d9 0x15fc3fb84d30606 0x3ac23b84130822)))) (q (q (q (w 0x5b448a82530e3a 0x2b4c39186b30dee 0x1cba181c58b09de 0x2b4c391830315ce) (w 0x77c31943038e52 0x20f433444d3909e 0x1cb438e8633000a 0x5c20847178606)) (q (w 0x1f1623a8aa30922 0x176440c85a70fe9 0x1cb4623849f0a52 0x1f3c45b87c48f9f) (w 0xc0c39687171192 0x5b42cb84ef0e52 0x2b4c39186b30dee 0x1c5e57387288607))) (q (q (w 0x32a439447c58e46 0x2f3c2c7872f0e3a 0x2b4c39183030b3a 0x17fc38b872e8607) (w 0x1c5e18186010e5a 0x28f43e7c45f0fc1 0xb4423380c88fcf 0x1f9c06b8467811e)) (q (w 0x1b5c0c3849f089e 0x2aca3f3c49b0e5a 0x49a3f5c33f089e 0x27fc01c84b914aa) (w 0x1fac24f888f087e 0x1f9c07c80ff05ba 0x1ca45708a370602 0x32942c685ff0e5e))))) (q (q (q (q (w 0x24d425184e30936 0xc0c30087170e46 0x14c40d785428fcf 0x27fc18484b90726) (w 0x1b8c030888f0596 0x119a401c00b0936 0x119e24d8803089e 0xd9c1508a550ddd)) (q (w 0x2cc2a281dd0972 0x3fc03084670d1e 0x126c652858d0dc6 0x1c8c49a84a309c6) (w 0x1f9c18186010e2e 0xc2448182d688cf 0xc8649f8a370642 0x150c197838d05dd))) (q (q (w 0xb5c3478cb105fe 0xc8408180db0196 0x32942c685ff111e 0x24d425184e30936) (w 0xc0c30087170e46 0x6da190c4670fce 0xc245998063035e 0x126c27182c306ce)) (q (w 0x14b454640638676 0xc8419d82ef00c6 0x32942c683030bfe 0x1c5c391849b09c6) (w 0x323408140638fce 0x128c233806301ae 0x1c8c271849b126a 0x10c445440638e2e)))) (q (q (q (w 0x141a181cabd036f 0xc0c0758253132a 0x1454136827104f2 0x1804251872d138e) (w 0x168c39787290dee 0x1c545e78ca511ee 0x7403187210e4a 0x35c08143038b1a)) (q (w 0xc8610080988613 0x165c41388f91319 0xc0c39180630e42 0x1c82233cbcf0e5e) (w 0x279a251c063131a 0x1bdc03e81a3027a 0x145448881630946 0x1cbc233872911f2))) (q (q (w 0x1c8c0318721179e 0x112454d43038606 0x16742bc858f0c66 0xc0e181872d0c02) (w 0x1c743198bd102f9 0x1cb4300849288cf 0x14b632486968947 0x96c23388c90946)) (q (w 0x1cb4031860109a6 0x119c22886b688cf 0x145428744678e5a 0xe34394840f0fee) (w 0x119c23a84910712 0x166c2cc80630e42 0x112c35b44a38606 0x12441cc803489a7)))))))) (q (q (q (q (q (q (q (w 0xd1403c8ba50206 0x166c251895b0d2e 0x126201ac4310606 0x1adc00580d70fd6) (w 0x29943974035806a 0x1c8428a80351152 0x1ca403184670862 0x1adc2cd892c806b)) (q (w 0x1cbc530845f091a 0x13a439487230c8e 0xe6601a84670606 0xee224cc0790d2d) (w 0x9b44688127011e 0x166c4e384930716 0x18c39084990216 0xe6401a84670606))) (q (q (w 0x1fac60a430381ae 0x1cbc2ff848d0716 0xd400580d70606 0x124a01ac7290d6e) (w 0x17fc181c6970c92 0x113c35b43998e5e 0x11cc23c849f0732 0x119e3e783998e5e)) (q (w 0x119c39684490c65 0x1f84396449987f6 0x126438e8475188e 0x10ca1ccc39908be) (w 0x271c29d827104f2 0x10ca24cc20f03aa 0x16dc24f44a38a76 0x124c1c585b90d72)))) (q (q (q (w 0x1cb4300839900c6 0x2324181450f88ce 0x1cb4300850f0c66 0x1234181c39908ce) (w 0x1cbc1c68c328733 0x1724454849f0b4e 0x124435b8361087e 0x1ca4181872d0a2a)) (q (w 0xe6421880630e42 0x1a3c1e986e688cf 0x2b74551859d09f6 0x311c319858f0df6) (w 0xd4031839908ce 0x134c24643998606 0x1a3a1ccc3990606 0x1c8a233c0fb01f2))) (q (q (w 0x28f416f850f936e 0x11fc36b84670822 0x17fc39786010e5a 0xd418183990e52) (w 0x172201ac0630e42 0xd438f40638862 0xc0e3008cfc806b 0x123424984710c91)) (q (w 0x227c227849e8733 0x27ba1ccc399087e 0xbec28745438a2a 0x884283450f85be) (w 0x166601486148a8b 0x2c420984290b11 0x2d42c440b1815a 0xfcc1fa84250722))))) (q (q (q (q (w 0x126c2ca83cb0162 0x2adc18540b18016 0xe6c190439194b2 0xea45ce849e8643) (w 0x127c21f86b6884b 0xeb434b442986c2 0xfda214c71f0852 0x1fdc3f646338b2a)) (q (w 0xfda35cc38d0712 0x14d449047178b1e 0x9b4072893a8fcf 0x1fde4f18a4e81cb) (w 0x200e29989f711f1 0x2d407787b9063d 0xf4420c858900be 0x13742a48895093e))) (q (q (w 0xbec4fb849b09ca 0x1cac4f985930e52 0x1c7a05ac5b5006a 0x14cc401872f0c9e) (w 0x3be01a872b13e6 0x1da42fe86fb0aa1 0x2d44f9871f0c9e 0x137205ac0350e56)) (q (w 0xbec24d84e503f6 0x7ee2a785530b2a 0x1c8a2a7c0770655 0xcd416f82fb0fce) (w 0x2d439785ed08be 0x1cac4f9872901de 0xcd44f940b5806a 0x143c22f80350e56)))) (q (q (q (w 0x1cac05a872113e6 0x1bb2077c5ed006a 0x1c6c25386f7056e 0x28145cd8c3709da) (w 0x3ac2b385af09b6 0x1ff44bd85eb02c6 0x1c84392871511ae 0xbec29d853d0a66)) (q (w 0x2d44f980ef11f2 0x104205ac0350e56 0x3bc47c833585f6 0x117c01a872b13e6) (w 0x58c3ab450f816a 0x143c075855184a6 0xbec29980b508be 0x1cac4f980ef11f2))) (q (q (w 0x17f41cc40b5806a 0x1c7c077c6b70d2e 0xe6601a872b13e6 0x29da287c4770a99) (w 0xe64397454d80fe 0x17aa05ac729016a 0xbcc18b4399917e 0xc6c02482f28ddb)) (q (w 0x10a424647b9862a 0x2ac1e448038922 0xc1c55440ab883e 0x33c26983f28793) (w 0x37c4b5441f8d1e 0x1ada20fc3cb083e 0x134e2338033029e 0xf2437b81390e45)))))) (q (q (q (q (q (w 0xf2c20f80fb00ea 0x1cbc26989588273 0x4e638f83cb0272 0xd2c2e587410e41) (w 0x1adc38f844b01ca 0x3ac127856b0d2e 0x2bd435b40e588ce 0x40a072c0e50e5a)) (q (w 0x4e435b834b81b6 0x2b415240e581ca 0x2b638b8adf13da 0x10ba09cc1cb0959) (w 0x127a20fc3f1180a 0x2baa233c47108ea 0x7fc44444ad8b76 0x134e2da85f31676))) (q (q (w 0xf2c54d80ad10ad 0x2c06b87ea815b 0xe41b482d68def 0x1c6406c86bc85af) (w 0x14544518be48e2f 0x96c38847418562 0x206659183709023 0x22aa33cc31f0cf1)) (q (w 0xb4415f482787a2 0x10215fc15d001e 0xb4425e483f81c6 0x295425e484782ba) (w 0x215648f87129097 0x19e2431c4530bbd 0x1c02068c0d101c6 0x21fe37f8873800a)))) (q (q (q (w 0x228e3c080050f25 0x1f8431b8c531099 0x229615888a49157 0x15641c0841d1045) (w 0xa5c2f585e903ce 0x237c1ad85c1138a 0x79e13b880f0b52 0x208e06780df0685)) (q (w 0x22ce21d84470989 0x172c31a835b0d01 0x173420e85a9101e 0x25bc3f083810b52) (w 0x135627184d48c6b 0x5741218227063d 0x2c3c40d431f8492 0x164c0d8468192c6))) (q (q (w 0x11442fe84d28363 0x230e2948b4a917f 0x22e43908c370731 0x16bc426820d1186) (w 0x17ac29e853b0b4e 0x25ec623834f0bda 0x1c9422f847508ce 0xe66072871b0e2a)) (q (w 0x9e414b81c90b95 0x22a41aa8b4e88cf 0x11c4248435586a6 0x202622488088e43) (w 0x1352461c44919d5 0x11cc20044d58982 0x231e3008ae88803 0xf12257c601095d))))) (q (q (q (q (w 0x180433443c587a2 0xc9e1e983268cd3 0x21d235cc47d0d71 0x140c3d54875875a) (w 0x2e00587ea8f57 0x2842212c3af0849 0x16d417147eb8a0a 0xad607082b485c7)) (q (w 0x238a343c2b10d0d 0x276c16748d997a2 0x2740f98098859f 0x144c36c48e38146) (w 0xaac1ef8afd0c3e 0x764093461f84ee 0x32201bc0370192 0x15ca0ecc2a1177e))) (q (q (w 0x2ad21d3c3a71446 0x1b6624d8b6702aa 0x9ec5ef81cd1121 0x2e0c21b88a884f7) (w 0x1dda21bc63b0cd6 0xa74478463b800a 0xa24093429d8eca 0x3ec346466b88a2)) (q (w 0x97c12748e581f2 0x126c272882e84bf 0x247415a482f8b2a 0x214400286b30eba) (w 0x16842bd85790b2e 0xe1a15ac71904b2 0x924542810b0062 0x1af442987170af3)))) (q (q (q (w 0x1dac38c825904da 0x24d430985ca8d67 0x1d92309c5a904b2 0x1dac359861315ce) (w 0x29943b886010ede 0x1d72309c71904b2 0x214415a88cf000a 0x1c642cb82590c26)) (q (w 0x3ce23b80f2856b 0x184e2c9847715ad 0x2a7a359c6030715 0x95c56740d381a6) (w 0x126624c840a8e2f 0x124c428c3b30415 0x1de2476c92b113e 0x23b43c5800501b6))) (q (q (w 0x1de2476c4510c02 0x21d2477c0050126 0x21d622884931256 0x23bc3c58af50ef1) (w 0x26c109825c9203 0x2f04084811901b2 0x104400b805700ba 0x1c8c14488d0802f)) (q (w 0x3ac07d88050692 0x43c30083b5002e 0x21b4086892b0916 0x1e2c22886e908e2) (w 0xeb44284017800a 0xaac2948370821b 0x196445a83e10f52 0x17b43f485af166e))))))) (q (q (q (q (q (q (w 0x17043db87450bd6 0x159208cc765069e 0x30dc333820d074a 0x14f459b863f109a) (w 0x25ec2f585ed0b5e 0x1f043dd87b70e8a 0x46464987a9061e 0x11d4105834f011a)) (q (w 0x5c086848b08be 0x1e2c22880f30f82 0x11d42454017800a 0x24043de410d875a) (w 0x46600b88750c02 0x1ef430088ed0cdd 0x1de408c878b0126 0x5e3538451002e))) (q (q (w 0x2a9c20783af0615 0x15fc2ba833b0912 0x84e1bd878e8233 0xd2638880930dfd) (w 0x1b421d2ca490069 0xd8435c82e71252 0x11dc2ff848d0922 0x19be35c84908ccf)) (q (w 0x3ec16e88850da1 0x1f6c65487be8dd3 0x1c446328ca50fa6 0x2f9c37447458f2a) (w 0x1f4c35780810212 0x1ba640887110e8a 0x162c2ff88070749 0x77c12c88588e8b)))) (q (q (q (w 0x1ede40a87828f1f 0x1d163a287db0f1e 0x1efa3c7c1df0f6d 0x1d143ca47b797d2) (w 0x1e52333c6670fd3 0x199e33387db102a 0x204642781df0f06 0x204412c875b0e59)) (q (w 0xb9c22786d08eb7 0x1d6c248872108ea 0xecc35747218926 0x1234238884f85ce) (w 0x2146390875b0716 0x216610d8c9f1611 0xb9c43ac3ad0d5d 0x2144240836110b2))) (q (q (w 0x1cb43ad858f0e42 0x1aba240c81104b2 0x19d4136873311a2 0x1c8607d80f9052e) (w 0x83c3908187109d 0x21d42c784870fa6 0x199e33386e90902 0x19d45cc878f0f29)) (q (w 0x4240828933019a 0x96424085ff0fb6 0x3ec3f44721806a 0x19d453986ae8eb7) (w 0x1d6c3a28795171a 0xd4390874584b2 0x199e24084850cce 0x3ac40287450069))))) (q (q (q (q (w 0xb6c2df81308e43 0x49c1b882650172 0x764043808d1652 0x17dc3df80cb1062) (w 0xb9c22f848314fe 0x19d41e98ac10826 0xf64374820f0306 0x17fc3ed822b0cce)) (q (w 0x1c840c384810fa6 0x1c435742db8b1e 0xdc42e782da86e3 0x2b842c183c885b7) (w 0x32c06b86750f6e 0x42408185170b36 0xb6c24087210dd2 0xc2603f830885b7))) (q (q (w 0x19d216dc2db0fd1 0x41449980cd06e2 0xb6c01a82590212 0x215c3f442db8e42) (w 0x77c28b80db0896 0x242216dc2db0f06 0x5b43f7437185a6 0x120e13583848903)) (q (w 0x16fe1e6843b1529 0x17de06e80cd0ce9 0x28dc19d800917c1 0x20b2333c49b05de) (w 0x10c446846e980fe 0x1e403886748e43 0x3ec07c86748e8b 0x25d43a386028ceb)))) (q (q (q (w 0x112c46c848b0926 0x1bcc19d86af0da2 0xd023a3c25901c2 0x122c3ca875b88be) (w 0x20723c7c447160e 0x1e3a3dbc3cd0876 0x111c07083f906be 0x38437986248f1f)) (q (w 0x1abc1d687468c4b 0x18943db878f05ce 0xc843ab46258f4a 0x23ac3df847505ea) (w 0x2240b1816d11c6 0x1c443578253076a 0x3ec07587a51502 0x143ca867500fe))) (q (q (w 0x1d1e36886250f06 0x29723c7c0d90da1 0x143ca810b171a 0x1fa612a86250f06) (w 0x95406e86750211 0x1e543f480cd14ba 0x1fa63128783000a 0xf8c1e083c30535)) (q (w 0x3ec585481187d2 0x213e4ee87be905b 0x1abc3a2878f0205 0x143ca80fb0022) (w 0x1d323c7c6250f06 0x1efc418859505f6 0x17b40b1816d0a66 0xbec427474d91ae)))))) (q (q (q (q (q (w 0x1d3422f841105be 0x1c4400287950e8e 0x1d3631287830fd2 0x28f406e85cf0205) (w 0x104416f89dd0f7e 0x1c4400287950de6 0x173e31287830fd2 0xa6c05287450d5d)) (q (w 0x19c18c831706f2 0x160c20a429b8f92 0x40c14d82df09c2 0x5b429987bf0b2a) (w 0x17b42d7804b02c6 0x117c2f587fd11ae 0x17dc00287950b9e 0x1e0c3f487110f1e))) (q (q (w 0x1f6c3a6876f0c4a 0x11945c587488537 0xe042b8822302d6 0x1ff41278253003a) (w 0xa6c07586751742 0x1e5411587550f92 0x1fa438887db000a 0x256214dc6250f06)) (q (w 0x40a1bcc0f907a6 0xde4374883b0bee 0x143ca829b0f4a 0x173e3a386250f06) (w 0x1abc136872107c5 0x7414b86d11716 0x88c11086151426 0x94c127816b0ae2)))) (q (q (q (w 0x7438887550f92 0x1fa411580eb0cea 0x18943c180050f2a 0x19c1078bf48ceb) (w 0x17bc3df81030efa 0x2a8c1cb83010bee 0x254c23b87e90e22 0x164c33a89590afe)) (q (w 0x143ca829b0f4a 0x1eca1cbc6250f06 0x1d140438a6d108e 0x1fa40818bc100ce) (w 0x160c2e7876f06f2 0x2f344a982df12b2 0x19d40c3839705ce 0x1e5414d84770b26))) (q (q (w 0x1e943128783000a 0x42411f84bc8dd3 0xf9402b87b30556 0x1ba405f85f717ca) (w 0xef44a985cf0ede 0xb9c5e689590b06 0x164c33a8187072e 0x143ca829b08ee)) (q (w 0x8fe3d286250f06 0xfa45f2835b1115 0xbb4344429b8562 0xf14551849e85cf) (w 0x127c185890c85db 0x173e17f8a32872f 0x24b45f380610cf1 0x5a426545f78212))))) (q (q (q (q (w 0x237412741698a72 0xeb41e283968997 0x12fa1cbc6490766 0x20c603462586c6) (w 0x290a33ac41105fa 0x148c61346898b1a 0x1822291c67f0672 0x35c65946e98b6a)) (q (w 0x1c8632185228de7 0x15b41288a2d0999 0x200a266c571077a 0x286c129474588ee) (w 0x1d360b6874793ba 0x1c6c21483cd07e5 0x1c7c296871d000a 0x10a406d86b68853))) (q (q (w 0x10a638e80050e36 0x1438d84b30d6d 0x1d6c214871f0e3a 0x31c42e544298e3a) (w 0x10a238ec3a30a36 0x1d1638f872f0e8a 0xb7c00e8d090631 0x18f455b890d0d1e)) (q (w 0x2e4c11182210c92 0x94c1278c5b0d2e 0x1c94212871906f2 0x164c38f84770e2a) (w 0xe7c394872f0852 0x1c7c1da8396884b 0x1a5c39784290b26 0xd142564397884a)))) (q (q (q (w 0x160c25c82d4884b 0x1fb451c85310082 0x97410a81950336 0x23ac08580a3072a) (w 0x1a3c03c80d70112 0x113c21f82ed093e 0x3941bc848b0d6e 0x164c38f8477006a)) (q (w 0xe5c2e0872f0852 0x3bc39642ed8d2e 0x1cbc38f842905da 0x40c0ce84fc81df) (w 0x2fc180888f020a 0xf8c24f82ab1172 0x1c6c218844f07c2 0x2c244a980350362))) (q (q (w 0x160c1de859308ee 0x10a407780eb12b2 0x122a0cec71f0e5e 0x17f4584819d0a5a) (w 0xc3c2c984770e8a 0x1cbc21480ef01d6 0x254a0cec7190e3e 0x1b5c0ce8b090906)) (q (w 0x10a42c9871f08ee 0x1adc07780eb0e5e 0x3ac1cc841081df 0x3bc4f987290e3e) (w 0xd4395872d016a 0x14cc2a888f8833b 0x1ca438f8ba10732 0x1cac05a80ef13e6))))))))) (q (q (q (q (q (q (q (q (w 0x6760ce872d006a 0xbb62ab83df1151 0x1d5c2088163116d 0x67407787cf0a66) (w 0x3bc3e2819c872f 0x25bc1cb847e87bf 0x676077819d07be 0x26521cbc47f01dd)) (q (w 0x7c08180c501d6 0xc5a062c0bf00ce 0xb7c062831905da 0x31639480ef033a) (w 0xe7c2ab81b70915 0x71c5128432836f 0x2f7c454856507b6 0x222a176c53b0a7a))) (q (q (w 0x884512824f008a 0xc5415982ed1706 0x1d0409981b70632 0x117c29e871f018a) (w 0x14ec32e86230fc2 0xd5438a87250e52 0x11940ce82df01de 0x39417d871b0e32)) (q (w 0x13040ce87e1072e 0x116077896f01de 0x2ac2062c88b07c9 0xe640ce8301188e) (w 0x27cc05a872901de 0x11439680350e56 0x2e441341b78e3e 0x122c34b864910da)))) (q (q (q (w 0x6dc18a88b90936 0xc0438d8c470732 0x27cc38c80e50b2a 0x1c7c022872d016a) (w 0x1ca401a872b01de 0x17a201ac19d05be 0x1c8c47c84c90ace 0x3bc0ce82df006a)) (q (w 0x1161ca8988806b 0x213205ac12b0fc1 0x15c411081eb170e 0x25bc05a824f04a6) (w 0x119423685a908ce 0xdec26440b58fc2 0x3be239857c81cb 0x28520cec3571175))) (q (q (w 0x17a20dbc47308f2 0x241a176c16d1372 0x16ec2f94357860e 0x88413043978b22) (w 0x20412e42618b62 0x18ea1ccc103020a 0x140444843db8126 0x10a623e899e87bf)) (q (w 0x19e223fc17f1285 0xf2c4b38c0d019e 0x12b607d83c8893f 0x19e2280c2230a89) (w 0x1e0a296ca87019a 0x10922a2c795000a 0x2de40f6442588f6 0x5c60f4854102e2))))) (q (q (q (q (w 0x7a604980050efd 0x2bfc17d854f0cf1 0x40c03b867883db 0x11ec584454f8612) (w 0x111c42045518b26 0x20b433c457d81c2 0x24221b6c36d171a 0x11d41ce45f3953a)) (q (w 0x143c2462385ea 0x1afa324c7970c77 0x1de2347c6c1000a 0x213234bc78b000a) (w 0xbc1a1427384e6 0x1ade477878a805f 0x1e2236bc9b30f0d 0xdc25c43db87b6))) (q (q (w 0x1c5622580db03b2 0x3a38cc6011191 0x6bc13442d185a2 0x1c7e16d87a48e37) (w 0x249a391c4510bc1 0x38416c47258766 0x1ca606d87e485b3 0x1cea395c2790c85)) (q (w 0x25e43ca472d81b2 0x1cee28a88928e5f 0x3a3a2c117023d 0x1e5a3aac44f087e) (w 0xd44426475b800a 0x199c38d853086a3 0x4f40ee84b906ce 0xf642c68277045e)))) (q (q (q (w 0x126c2e081830436 0x220c3da84d509c6 0x124c33186b08ccf 0x1b4c300871908a2) (w 0x1d6c33387db0f4e 0x198c65287128cc7 0x2e1461e89388cc7 0x96406c81050216)) (q (w 0x1c5c389820f0da6 0x198c01a875b0faa 0x121451c8b848cc7 0x103c4188ac709d2) (w 0x163465280550b06 0x1e9c3ad866305f6 0x163427488e680ab 0x50c1ae822e8cc7))) (q (q (w 0xf3c38980350436 0x221c3da866311ea 0x1e142c684e90056 0x354123466780aa) (w 0x2d5c42440d5844e 0x181422083f3017e 0x173c68283b5079a 0x221c3da84e9158e)) (q (w 0x1c4c02a87850056 0x338c30245cf8cc6 0xb241988d05076a 0x2b1c27485cf0cf2) (w 0x1ac433380550f0a 0x121c67081be8b9f 0x1e1456383250f4e 0x19da0dfc5cf00aa)))))) (q (q (q (q (q (w 0x13a419482ff00fe 0x6fe0df86670b9e 0x173c0df82c90de1 0x6fe02a87850cce) (w 0x40c3798071054d 0x9645a483f2864b 0x212402a87850056 0x1f6a194c0550456)) (q (w 0x33343da89790606 0x1bd405686e708e2 0xd43d387d5037e 0x1543c283ed0652) (w 0x1ed40be86ca815b 0x1c5428b45cf8306 0x138c49a87370cc7 0x2b43cb85cf0936))) (q (q (w 0x1f540df858d0306 0xd402a87850f4e 0x129438940ad8652 0x2b62c680ad094b) (w 0x173c27186631269 0x1e5c2c18ca50e26 0x2b442b83f30cd2 0x1e9c3ea8329006a)) (q (w 0x2b60df80550f0a 0x10ec194c6e71451 0x6fc1f583ef0f4e 0x198e02a8785015a) (w 0x42a333c5151415 0x5f4302844b0a2e 0xcc3318797194a 0xfbc1f581bf143e)))) (q (q (q (w 0x198e02a8785015a 0x28dc00882590451 0x28ec09888e70b1a 0x14c40d781b304d2) (w 0x135449a84b90ba2 0x1634331849b09c6 0x1543c283eb0056 0xd2098c0ad06ca)) (q (w 0x1f544bc822984b2 0x1f6c33487a684d3 0x16342d083ef04d2 0x13ac3898ad30f6a) (w 0x1e14056813111ee 0x233c01a40ad80aa 0x1f543c281830b9e 0x7740df858d094a))) (q (q (w 0x4c602a802b015a 0x37c5c283c90ced 0x9a61e58909019e 0x2b43c281310f2e) (w 0x2b4134413180aa 0x1c4a134c0550f0a 0xfd44248ca50b9e 0x1f541348797037e)) (q (w 0xac05681dd0f0a 0x173c01a43eb80aa 0x53c28b87131636 0x2b40ee81bf194a) (w 0x180413487970056 0x1543c287d50262 0x1c4a098c3eb0b0e 0x96401a827718ee))))) (q (q (q (q (w 0x1e5c0be87db0d12 0x9a40988785194a 0x2b401581dd0f6a 0xcba02ac055037e) (w 0x2b619684db19ae 0x9ca098c1e504f9 0x3c462f41bf9162 0x44c402822f0466)) (q (w 0x3ec33c41dd8436 0x75429e84988467 0x94a134c20f0226 0x9ce089824f0a02) (w 0x9f634682270a59 0x9f454280d90d85 0x25e401a86a314e6 0x2c4438f89350f32))) (q (q (w 0x17c213ec7030f42 0x17744d7852f088a 0x16343618c7704da 0x25e438f85fb0b6a) (w 0xd438187a10f32 0x1c7a1f5c27d04b2 0xfac2718c8711f6 0x83c13e8259006a)) (q (w 0x9f665287030f42 0x18142c682770749 0x1e621f5c5c104fa 0x18141f589c715a6) (w 0xfae13e80550b82 0x1e8224cc8f50069 0x138c0be43eb87d6 0x18437144a589d2)))) (q (q (q (w 0xe404882a7064a 0x2aec1b38127177e 0x2bcc1fc857f0b06 0x1b0c06d845701a6) (w 0x16340028775094a 0xdac2ed403984da 0x15fc2cd8bb50bba 0x104420989330602)) (q (w 0x2462c68b09147a 0x93c01a821903f9 0x34e07588e5100a 0x32145de816b0ca9) (w 0x86c1378275114e 0x2420fec20f0226 0x3064157409184da 0x14f429d8c37055f))) (q (q (w 0x17ac2f685670b5e 0x1e64048845f12f6 0x44c27484e30ec2 0x24613680d30f3a) (w 0x163447a8b570069 0x2c240078a3c864b 0x17b4599845f0a52 0x31d41808533035e)) (q (w 0x1e6424d88fd09b2 0x2bd43ba811d064a 0x1b0c31e816302d6 0x9bc13a889b1802) (w 0x34c04888f5006a 0x163413680390f0e 0x1e8402a879d0226 0x1e8410782970e06))))))) (q (q (q (q (q (q (w 0x9f41f5871f0e06 0x16e201cc00d194a 0x1234249845f1922 0x1a3c44f86908123) (w 0x10f4226845105c2 0x327402a8cfd0122 0xd1a048c60115a6 0x112400780150032)) (q (w 0x2b4c4a780d3889a 0x10042da8bed0c02 0x28bc226894e84fb 0x2fb42da840104fa) (w 0x2463008ad30122 0x1c7c13ec27707bd 0x1c3401c809105c3 0x8cc51e4325994a))) (q (q (w 0xd1c53986aa868f 0x20543c8436b971a 0xb643bf87cf06d6 0xd412c88f51836) (w 0x24438f858d064a 0x9a2192c00d0072 0x75610781d50a0a 0x89c1c380790d49)) (q (w 0x3643968a850216 0x15e20eac1d50d8a 0x9b435f8853107a 0x8ac0ea8777138e) (w 0x24e413689c683ab 0x2a140858227070e 0x1c1435a80d90e5a 0x163447a82d903aa)))) (q (q (q (w 0x34048871f064a 0x75601c8935194a 0x1c12134c277138d 0x75401a82690db6) (w 0x24438f8325126a 0x145a0eacca50072 0x126c27184b9006e 0x271c28984310e0a)) (q (w 0x9dc2d488df0b9a 0x1b6c38f8259006a 0xd413b87c7017e 0x1c7c19281d504b2) (w 0xde65280390122 0x8c4104804b1885 0x316c44d824f045e 0x9dc10d8113052e))) (q (q (w 0x1c243828ad10b5a 0x17fc524803515a6 0x292401a86db0b1a 0xc9401b80550bfe) (w 0x32942c680910e3e 0x17cc01a40378072 0xd1c07c8a3c8073 0x2461e6835880ab)) (q (w 0x14544fe813b0e75 0x75649f89568277 0xa5a16cc0db0d69 0x2a1416e432583ca) (w 0x9645c680d914e6 0x140be877684b3 0xd1e201877285bb 0xd6637e82b10dfd))))) (q (q (q (q (w 0x28e212cc2590069 0x80404f436b995e 0x2ff20fac1f50aa6 0x8061d783a91672) (w 0xe1e17f893f0659 0x2b2007c00f152d 0x5ba029c05300be 0x1792056c58707da)) (q (w 0x2e8c21f816f802a 0x640b743af889e 0x6f4495889f02df 0x1f74371841087d7) (w 0x24c4136891287db 0x115e15888290e82 0x12962a4847d1111 0x2fc2007c015001d))) (q (q (w 0x135612782730a3a 0x5ba271c53b1705 0x31d2222c44508b2 0x13040b18c6303c6) (w 0xe2c239816e88b3 0xeba0dec1bd091a 0x13a62ff8647185e 0x1dc212bc2570069)) (q (w 0x2b9c36344eb94c2 0x1b4c16d80370a03 0x1f843ea451798ca 0xb6c22f8c650a2e) (w 0x17dc24286988a2f 0x13d465c825b1042 0x1d92296c5170ed6 0x117c632803709d6)))) (q (q (q (w 0x2142fb869889d7 0x13d412d881f090a 0x14b428b82db09d6 0xd454082b4890b) (w 0x145e62889fc89d7 0x2d143ae80050ebd 0x121412d852d9936 0x121624286011042)) (q (w 0x1dac297cae705b5 0xdc3b2825b0a5a 0xa72296cc650ee2 0x1c7a14ec03715ce) (w 0x14b427a829d194e 0xdc27586c6853b 0x29e4403878a89d7 0x13d42fb88f1163e))) (q (q (w 0x1b1c01b825b010a 0xa74653852f09d6 0xa7629684f5006e 0x20b40f7803b1315) (w 0x23c427a80370b1e 0xee12d808517ce 0x96c5c7891f05b5 0x1214296803b0f22)) (q (w 0x315a0f7c00d053a 0xed4358403d807a 0x13d433b80610d32 0x96c0428be71642) (w 0xa74004803c853b 0x7bc04288f10076 0x12146328037001a 0x145a01dc52d09ea)))))) (q (q (q (q (q (w 0x1a2a01ec5150dc2 0x2f3c38941ef82da 0x13a435a429d8e06 0x163c48642db8e06) (w 0x24ac39284c4890b 0x107c1f944e9913e 0x1d4220fc5b70882 0x2a4219fc441067e)) (q (w 0xe4c4444441999a 0x13ae2c9847d0fda 0xfd228bc0db10f5 0xd3c262452d8afe) (w 0xd2600283488a5f 0x215c2a9c44b0d69 0x2fc456457985b2 0xa3401a458d8436))) (q (q (w 0x3642c68034851b 0xd22cdc6b50b1b 0x17fc52440e781ce 0x2a1407c8a7c8b5b) (w 0xd22dbc1050216 0x11ec1c840d981b2 0x89c01a4391868a 0x14f44e88562844f)) (q (w 0x173e2d482b88b73 0x243c21b83a3189d 0x44c1bf85cf1706 0x173c23087e08b9f) (w 0xa1614280348b9f 0xd20a8c1510069 0x91401a42418482 0x90e1218034848b)))) (q (q (q (w 0xd2070c0e10069 0x92401a4247848e 0x38e07180348493 0xd2066c0cd0069) (w 0x95401a40dd81ba 0x54e0a9803484ab 0xd211bc2370069 0x89401a42398472)) (q (w 0x9fe13f8034844b 0xd20aac1550069 0x8ac12e415d82ba 0x57e115815e84bb) (w 0xd2147c22b051d 0xa2401a423d847a 0x174640e80348513 0x2e22f2c8c10069))) (q (q (w 0x250401a40b98456 0x17ce4a680348be3 0xd20e8c1d10069 0x251401a42818502) (w 0x17ee4a480348bef 0xd2323c9810069 0x288401a46559392 0x1a2643b80348cc7)) (q (w 0xd205ec0bd0069 0x2d1c01a468b96a2 0x1b2e58d80348d33 0xd2370c22b167d) (w 0x2c1c01a46e3902e 0x137e26f80348de3 0xd237acb310069 0x29cc01a4715971a))))) (q (q (q (q (w 0x3a607480348e2f 0xd238dcb670069 0x2cac01a436f86de 0x1cb65a980348e4b) (w 0xd239dc9370069 0x2fec01a475190ca 0x1df61158cd48eb7 0xd20d4c1a90069)) (q (w 0x8ac18e478f9326 0x1ece5aa8034863b 0x32210ec21d0069 0x193401a40c98456) (w 0x1f1641f80348c9b 0xd215fc2bf0069 0x8ac40c46d98db2 0x34606880348f9f))) (q (q (w 0x76218fc31f0069 0x1edc01a41d98456 0x19ae33580348f6f 0xd211fc23f0069) (w 0x2d2401a47dd9456 0xdb61b680348fcb 0xd2115c22b0731 0x15f401a40d581aa)) (q (w 0x2b605680348733 0xd222bc4570069 0x21bc5ba40358b5a 0xdc3bc42bb8576) (w 0x2d6c0df457d8f02 0x16a428a8bc5184e 0x30c4c28234837f 0x16b606b860e846b)))) (q (q (q (w 0x1156221845502dd 0x16442fc86e90be9 0x15f4002878a8beb 0x16f411285888dd3) (w 0x18861d486208fd3 0x10cc42682b70ccd 0x91a15bc515184e 0x45213fc22504fe)) (q (w 0x31842494115884e 0x109e37d87df1256 0x7b237dc2710e55 0x17e20f6c2fb132e) (w 0x15242768757113a 0x160c2bf84111556 0x1cae17d8595081e 0x200e28383d70c29))) (q (q (w 0x145428e8c251811 0x20561e589b08a3b 0x20d240bc4770915 0x150c3ed48198796) (w 0x105c4a88014903b 0xa8c07d881f85fa 0x2f44067800d07e2 0xa8a067c8190796)) (q (w 0x33c1f942a3801a 0x1ccc3e340cf8796 0x20862d48bea9033 0x10ec00c80f9082d) (w 0x1eea414c0cf088e 0x1efc3e087a90816 0x1ed440e87d48f53 0xcac5cc802e903b)))))))) (q (q (q (q (q (q (w 0xf2c1638ab9005f 0xbe1f7802e9063 0x20c440a8ba11039 0xf2c1fa82ab001a) (w 0x16431185330f52 0xbc1fa82c90cf2 0x11d437380eb1062 0x18841c28815082e)) (q (w 0x10c41e5800d02de 0x33c223843b0892 0x11341c2402f9052 0x9541244059887a) (w 0x7ec4fb40cf81ba 0xfbe2bd82448593 0x11ba1fac4770cdd 0x49a237c63f0ce6))) (q (q (w 0x4a412746238e8a 0x5ac07882508253 0x19be035874a84a3 0x19ce03b80fb0205) (w 0x12ac332827518c5 0x180439787908e8b 0x1d2e4f286a08e5f 0x9dc36087230f29)) (q (w 0x144c63b872384da 0x1e2c380872f186a 0x2b6a397c789006e 0x2b9c3cb88450bfe) (w 0x1ea601b878b0f22 0x144c2ec84510d81 0x298c3b985750d06 0x1ea43ca81df0c02)))) (q (q (q (w 0x1e24397803b04b6 0x77e3c980370f16 0x1e542bac36f0d81 0xdc3c586830a2a) (w 0xee3c8803b0f12 0xec3b980e10e95 0x14d43c8403b8452 0x1e5c01b878b131a)) (q (w 0xec380822914ca 0xee3c981df0f12 0x1e443cb85350d75 0xdc3c5816d14ca) (w 0xdc5f4878a83bf 0x77e38081df0452 0x203c2f5843112d1 0x77c3c945d98b52))) (q (q (w 0x1804573879483bf 0x13c43c887970b4a 0xec0ef825b077e 0xee3c980370f16) (w 0x36412141df8f0e 0x7ac44d43bf8512 0x1a840758b708b4b 0x175c29846bb849e)) (q (w 0x89c35d86848baf 0x924121815d0432 0x1aee06c86c08d0b 0x42a342c26d0d0a) (w 0x1aec080472f81b2 0x67a35dc4df0aaa 0x1aec07e805f0a56 0x1a140aa84df0aaa))))) (q (q (q (q (w 0x137e5e9879081fb 0x14ae1228219193d 0x1a1407e84df0e01 0x137e06d8ab881fb) (w 0x1a164ad825d020d 0x56c25e81e10081 0x1ccc22587a482b7 0x1a1415241e184ee)) (q (w 0xcc427782f91046 0x153466d82c70656 0x1a1600683cb155e 0x5740d485d7048d) (w 0xa943a7815b0d0a 0x161c19d82f91046 0x342a6832b0b06 0x40a0adc2c7155e))) (q (q (w 0x56c186806101c2 0xcac19884e50796 0x2abc006854d058e 0x18412e81088353) (w 0x13940ad81a9061a 0x336c198832b09de 0x342a683cb058e 0xd8422d4061955e)) (q (w 0x3c1d586a282b7 0x34030820106c2 0xb1c10f8aaf079a 0xf3400680610402) (w 0x14d41764061955e 0x2ce44d3816e8353 0x2a5416385bf088e 0x8ec557867900ee)))) (q (q (q (w 0x18426f86c300c2 0x80622486d680c3 0x87e1e783cd001d 0x215211dca57097d) (w 0xd2435a84b308f2 0x1a541d685790e02 0xd7c10f83f2854b 0xa9445982d907f2)) (q (w 0x49c136813a843f 0x5bc66683690e0a 0x124c245860308e6 0x24c2cb80db029e) (w 0xd2438682a51166 0x1ad410f85790e02 0x3ec560421f8e06 0xb1e2bc8702854b))) (q (q (w 0x122216cc5ff0e25 0x215438842f98c42 0x1c0424686010bfe 0x154c10f870f058e) (w 0x1884249430d8e06 0x1804224833f0693 0x1c0c030821f0e1e 0x8a405f8c7e867f)) (q (w 0x1c0c64d8669095e 0xb1c380833f02fa 0x1c4a163c21f0e1e 0x1c44186845f0fc2) (w 0xb6c27d433f858e 0x1c0c01b833f179e 0xfe210fc21f0e1e 0x11cc4598ccd0b36)))))) (q (q (q (q (q (w 0xc3410f833f08f2 0x87e16387030e22 0x1c32163c26f198d 0x11dc26942db94fe) (w 0x21fc186c5fd0b26 0x131219fc21f0daa 0x122435c8aeb0232 0x46623b8593084a)) (q (w 0x31241c8810d0989 0x1a5415484770b26 0x2134219866c86c3 0x130423b836086d3) (w 0xd8616d87130e06 0xf3610f80050dfd 0xd861b0845b8e02 0x12be04480e3024d))) (q (q (w 0x1634402815d0c1d 0x3ac18a82ab0d6a 0x2e9452c855105be 0x11dc02a848b00f2) (w 0x21fc36a87e10e26 0x1bf41b087070e06 0xe7c40b44df843e 0x1c0c3f084df0e26)) (q (w 0x137e34a821f10fe 0x18fa0e2c1c51121 0x138431883010a5e 0x14ec0b18175030e) (w 0x3ac02585af0a66 0x28042f585ed11ae 0x1c0c19f87130ffa 0x165424d86f90e12)))) (q (q (q (w 0x1c1c10f870d10fe 0x5d626f871106c2 0x2e7431081d5146d 0xbec2ca84e50936) (w 0x16540088a3689bf 0xc431283ba8023 0x28e41968d03071a 0x335c0ea432d8596)) (q (w 0x44196865f070e 0x27dc2ca84e50936 0x1c0a008c4df05f6 0x1c1c0ba845b09be) (w 0xf44207417586c2 0x4417d859508be 0x8dc468401182ea 0x10bc2c487e90222))) (q (q (w 0x2e9438b83d10b76 0x1c0c1bc80550916 0x126c0ba845f0daa 0x44634a87130b2a) (w 0x1b5402a80d70b6d 0x1c407d8100865b 0x1ad422f832c86c3 0x5d4088825d0d2a)) (q (w 0x155c18c4111806e 0x22bc63188ab008e 0xafc02a4319826a 0xc0418c8711104e) (w 0x8840b184e105be 0xae429983810432 0x20143fd824f04a6 0x1b5438480eb1742))))) (q (q (q (q (w 0x13040ba845f0df2 0x1bf438685950936 0x44410f86ff0022 0xc0415f8bc28633) (w 0x58c41384e1060e 0x93c12985330432 0x117c36a8ba1100a 0x442ca849b02ea)) (q (w 0xafa196c1110632 0x104451e81870602 0x5d422f86d50e06 0xc6618c85950936) (w 0x144c2d38b910c0d 0x78c31b82b90506 0x1274332874504da 0x149c31b42838bc6))) (q (q (w 0x9bc63182ad0cfe 0x1f1c66483e50c5e 0xc05383c30fc6 0x86c02586b50506) (w 0x1c4419683191136 0x127437c86d50e12 0x4437e870d0982 0x44401b821f0dfe)) (q (w 0x1bfc37c8709016a 0x158a001c111043e 0x4629a81c91562 0xc5400f83c30025) (w 0xe8c1f483e10636 0x190c3d58b27055a 0x1c245c180110c7a 0x87c37f845f0df2)))) (w 0x23 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8523427207329189527592),(2,712789),(3,1769950938648330244),(5,1013422626637512837),(6,163),(7,981900731069595794),(8,1379410625670912368547548792245574552509231885069683376168),(10,119860593524871),(11,1139537164662710374),(12,119860593524883),(13,85771705958532),(17,463918595744276520),(21,139649050722388),(23,123709488275657),(26,1148554810687758388),(27,2040039),(28,64987621964039613358063668),(29,123709420404822),(30,4612194980716322717749),(31,666560235393294345),(34,126457260597391),(41,70126220915305778919956615),(42,1040453574143000708),(44,76472860120872193237770402),(45,13825794191),(48,15369674953),(49,121504424476780),(55,563000536660934676),(61,7674750854955835465861),(72,120410818715796),(73,139102516093015),(85,2150170652589545835751205056823317),(86,71637304380335269904613428),(88,69823915677937124003561619),(90,572025879267024962),(92,12013756469),(93,117661972979867),(94,118207835955252),(98,262468980880201815603684622340),(99,378315014492176388),(100,76170443977819527712964661),(102,10000425012),(103,846769649685143604),(104,86321663098932),(105,9335065932723857768561),(106,959370085729984564),(108,10537312308),(110,10000310324),(112,14295408692),(113,86321663090740),(114,495452590437032015),(115,117108525670452),(116,7859209280796557885492),(119,1153061709319774427),(121,1148557008301686999),(126,1031441974760751156),(134,1013430876867518609),(137,67),(138,121508518396059),(139,121508518387858),(140,633902377621630838141500063784),(142,14647097636781151133702),(144,307043285808307049324398321730),(148,409627),(150,10773348927599370608649),(151,15089819494550180372486),(152,2150187988283678258519415934222375),(153,218259904036963),(154,563012081533165641),(155,98531513046213137300832328),(156,486444289657118765),(157,7858979576872180686908),(163,262473816140686350512724017158),(165,88255311515560969450618884),(166,88255274563521079140515880),(167,123709353918621),(168,95119098552372),(169,92919806599220),(170,125905424130100),(172,463924642991120452),(173,9298167940976811319452),(174,125905155432500),(175,774711505958502453),(176,1026915284316102788),(179,26391433519140),(180,508963389318750249),(183,14631420108),(184,69825900986415),(186,1031445272221958184),(190,9335079439123485098071),(191,95668787273862),(192,126455716831366),(194,1148557008503054549),(195,1108009218089869462),(206,68727664648261),(212,69826572509225),(214,37480611392548597437677612),(216,1148541614467752086),(218,981897982156251301),(219,9408852910117939150934),(221,67627347927078),(222,1153061707440685201),(223,2576175538829649057677223014187061),(224,102266259734690),(226,32988906004525),(232,9445872477611964604468),(234,74357498236005668173193351),(235,572019282331623469),(236,9298226487218117181493),(238,3911092578734896873490),(239,14362280022),(240,1135028616426922037),(243,572025878998433845),(244,139096342003799),(246,1040449725382860996),(247,62129319518244),(248,860283745827127432),(250,9372022464118428672140),(253,9372022475663905243337),(254,34156065568767196313067561),(256,1139532216122646649),(257,2292174754193703449684779915591684),(261,1035947774888738918),(264,14610325736477352624168),(265,69827377619015),(270,959370087072415796),(271,14295564328),(274,12550823988),(275,12013690932),(276,16711622708),(277,1116975180893265973),(281,118207634620548),(282,46733271146501),(283,103916265431092),(284,101716839407668),(285,70126147029229946415054908),(286,103916265316404),(287,16912449588),(288,846777896962129972),(289,846777896961998900),(290,828760198978109492),(291,846774597487591476),(292,846777896022474804),(293,572019281995948055),(296,3355779079),(298,12416524340),(299,136901614182452),(300,9187446908948635852852),(302,136351858360373),(303,4094124054),(304,69823015378970),(308,572025879736918069),(309,1013431975708008605),(313,477405752508727300),(317,69827377405997),(318,8389042217),(319,842263300809064500),(320,1139514621251829812),(322,103915459944500),(323,1148541614467727558),(324,139100905775156),(326,1013428127953821748),(327,1135011022429847605),(332,9408852908469007302810),(333,2211045120614873819911350741155844),(334,1121523861839396904),(336,16913375373),(337,108311694327940),(338,1108003719927685255),(339,950348591616016516),(340,1013431976714674321),(343,147019596829555599771721415410341086969902),(346,1121520015695740980),(347,20771479608898339994623588610886451244),(348,69827176570927),(349,454910295165534213),(350,69827377897532),(351,76473007717344430653481012),(355,3959857172),(356,9371986446866886279369),(358,1031448024021835924),(359,4685981957011764953124),(360,1031444175261311109),(362,1026937276964864197),(363,116561655931021),(364,9482747973900258230312),(365,756674563299590184),(366,9335079431974511476823),(368,138555175641129),(369,9408979001010155659412),(371,13540410107939457957927),(373,508963389520404559),(374,69826371182633),(375,76775866388575340004491462),(376,12027736546106405347334),(377,12027736550504854511622),(380,9445746397716005208265),(385,9335174022963675177160),(386,3726625148993387438100),(388,110511455912069),(389,1035941177416278150),(390,9408979012007419895970),(398,1117003218574016565),(399,69217939977452939333476404),(400,16040190086),(401,76472970765305638580101268),(402,4026916903),(403,135254360244371),(404,4685801187111571103467229456957588),(409,191323345494095),(410,1040453574143320214),(411,549472143847866391),(412,15053020595190753755202),(414,4685981958111545188425),(415,9408979012007419510824),(416,770135),(417,932334193106534532),(419,117661972291668),(420,1153045214430707913),(421,117108525678728),(422,563009333156831302),(424,20771337592412197324946041076980236332),(425,51132458672198),(426,572025877320769606),(427,5172586445541567549735895783719047),(428,7822320299544079278120),(430,9371905371622259269685),(432,968375084887711879),(436,20771337580030681127386425495774412844),(437,8560302679977648242821),(438,118210990374964),(439,1139534412125544500),(440,1031442526463230085),(444,140202833797267),(447,572019280922140745),(449,52232104517700),(450,8043748802220925706402),(451,74357498236005667703390343),(453,140752589652175),(455,932341889620869256),(456,9408947489558740263112),(459,9445881510652762874046),(460,1013427027905683508),(466,140754200477748),(467,2474706541639984282934696663859250),(471,123709890871453),(475,554659404659050865896937603208),(479,1139511872741154868),(482,1108009218089869447),(483,32039854998555396720361538),(484,1040449725516660871),(486,11275001896),(490,75566055071188231870718099),(491,328789163828887559),(493,1139536064412590180),(495,4026966057),(501,9445746396616157536401),(502,74357498236003469619675304),(503,1112490274037334068),(506,1153061707440644303),(507,1108007568553976006),(512,140204712927451),(513,1040471),(514,623991905946860888497117528197),(515,1040491),(517,572025879736918108),(520,122060220711062),(523,1013428127551529110),(524,1148538315932745878),(527,626464763342024317485643481222),(530,9445881518899636953303),(531,77380403053824954267312248),(532,9408956492909435781240),(533,1031448024156020871),(534,7181492262),(537,2535563671855448907461402672087084),(539,172884213875445634454806026741069583433774),(544,8449599697538193727694),(546,139103053660317),(554,121510330744989),(555,55615199897253658359308340),(556,345767763258634889695437556463690940997638),(557,14362673192),(563,8389607469),(565,572019281995948105),(567,311992929939422362203222278210),(575,41211057931424777338605022999437705350),(576,56629546786838),(577,557140121105158536195325837469),(578,1121520016971980998),(588,136905708339252),(591,1139534415213011078),(592,4501496501875354517541),(593,172884213875458018691234231915361341915180),(594,77380661434359820211380431),(596,8301958181607116439685),(597,30225580726324976785965062),(598,127008023134343),(599,8117414155483543019572),(601,1013431976244936861),(610,981897982156013608),(613,5839044630),(614,9076798001586788524070),(615,495452589698654246),(616,572025879736737840),(617,77380661434359819607441570),(618,37783101304549960856027140),(621,1071984270166769830),(625,2576175538829833561149505236582446),(628,77379554458535725878091816),(629,9445881522746920943823),(640,1035913684726030449),(643,262463237744544753136515039236),(645,6912925737),(646,6912925703),(647,9408979014756534509774),(648,414377899861377029),(651,117111747322013),(654,2535581007852476854415173825634308),(656,122106193763037307189280812),(657,67793163363561775000773786327532978220),(658,37480832969660160073408558),(661,828752501524299828),(662,138003005079700),(664,138554371571884),(667,60480052568111),(673,563012082741321796),(674,138552828133500),(675,311994441502579288907440308268),(678,950370033166598281),(679,905309846831792274),(680,140202431144086),(682,963863238788849750),(686,32947139713126520442175554),(698,9335065928872277753908),(702,116556286443604),(716,14942173484365392265222),(719,1148554809748234424),(722,7449518127),(725,140204444156028),(726,7231862353554427674757),(731,7932928706395453399080),(732,572024230469304367),(737,37782953708079925550268453),(738,123155839623302),(743,314474553079705566996414808105),(744,120960574963764),(748,1153045208188821564),(754,851275997957562420),(760,117112082825268),(761,118211795779636),(762,77078171657476889766510782),(763,1022420481855488052),(765,1022418281489924148),(773,1751936540138848260),(774,108308070047826),(776,1787965337157812228),(777,1148541614467727495),(778,1823994134176776196),(779,1842008532686258180),(780,9408947487359716966578),(783,70126146709430938404036629),(784,123709689569481),(785,6936813527567078408332),(788,3219749),(789,3252517),(790,2028404386586195586886435954900998),(793,1040453574143418566),(794,38388006963244342912237628),(795,69826572550191),(796,1769972931565568044),(797,139652204838999),(798,1783483730447679532),(800,1819512527466643500),(802,2271773491464582780508344156209156),(803,56826302378620841930293300),(804,139652339761278),(805,508950742452011053),(806,576944441355415021356473024564),(807,1148557009174143191),(809,3252551),(810,564567156693471051244406808628),(812,37480611536681379444654146),(813,14942340130748496445506),(814,14610298737421724516418),(815,756685010740740136),(816,3318109),(817,1026937826451808308),(818,247607957346947703477079523334),(819,563012082607030340),(821,9335065897534787518516),(823,454903697760395269),(825,118210990080135),(826,67103315993876210384027793),(827,1143994578694602878),(828,9798992004),(829,9076811512392852299977),(830,2271899778577775274351287710793772),(832,110621361578704934185582662),(833,486445391383535689),(835,454914145604149284),(836,9445872513899069415476),(837,140754200223796),(838,123155101302916),(839,14363033756),(841,56628405936150),(843,126458200227942),(844,1139534415213010996),(845,113811198795911),(852,454910297179234340),(857,9372081032905092726991),(859,1139537163924217958),(860,1153061706769506511),(869,959367887646392372),(875,139103255052409),(876,574474002144062851230515363892),(877,68727060471849),(878,77380587498685011130130452),(879,486444289657053225),(880,138551150108725),(881,968391031362986036),(883,1040455223410835663),(884,1035945576267448422),(885,139654017433743),(886,807167736395659413863899660294),(887,846763051743076492),(888,120960709206068),(889,86321730297989),(890,1121523864859607092),(891,123708816728197),(893,1842040974185308206),(901,8302034753244128411688),(906,118209849221172),(907,101164801630260),(908,1139547610023682263),(909,1040457421158686772),(910,563017031214538825),(911,16913473660),(912,170159794802593252241393799204344600838188),(913,77379960331966627763953717),(914,6789185535631103860788),(915,62128782958640),(916,1013427026496077981),(917,9408879931166014693577),(918,611612505554079163135789662260),(919,101165606961204),(920,981902380739707084),(921,138548934582325),(923,1139547611433074913),(925,1139511871801630772),(927,1117012568181407864),(928,4612194980716322824212),(929,712754),(930,144296673259828550656315061170883338059782),(931,999917321688784934),(932,307041169597790880169370075156),(934,122060219932713),(936,76472970819325192528101428),(937,1116972980930379896),(938,1013431426018943109),(939,8781690632659889864870),(941,1139511871331786804),(948,1148557008301646014),(958,17046364213),(967,828760193608687668),(975,68725584339004),(982,68727664844845),(985,136904768675892),(987,123709756710964),(988,98531217821736868141146180),(994,59243416400315122732539956),(995,4026966036),(997,1819512527668027438),(999,4787215711312213236697871265628213),(1006,1130504672546816052),(1007,9150598491985956544632),(1008,8523849822),(1010,950360687451996212),(1011,69826572509254),(1013,33854018585804027250196524),(1014,1148536116574019782),(1015,56629546762262),(1016,3355828265),(1017,1071984270166614182),(1018,69827176570983),(1019,56631425908743),(1020,8117549263472565567628),(1021,1007638),(1022,8523595798),(1023,6308945942),(1024,138003474981012),(1025,67294317402788548294547841876412743684),(1026,434198),(1027,712757),(1028,1139534415615606868),(1029,9150598490336890331256),(1030,1148539965200285846),(1031,69827377725500),(1032,32039928803546089866297350),(1033,5839167558),(1034,1148536116775346377),(1036,138548934516756),(1037,60480052568134),(1039,8302003219252859027591),(1040,38388006922695451175501868),(1042,1148557008301686972),(1043,9335160511064878801074),(1045,999917328266281095),(1046,118210990375047),(1047,1040457422434017446),(1049,7933005284632488460420),(1051,1130531065322324095),(1052,999917328266346631),(1053,9408852905719019782279),(1054,9999908916),(1057,3557064724),(1060,1143996227424780340),(1061,76170776262433076107780260),(1062,262470492037476332793191841836),(1069,55528894382125),(1070,963872030854643752),(1071,1139527817807241364),(1072,1044947826982305928),(1073,9335178530960543686844),(1075,130298906443812),(1076,1639378441399312433),(1077,8523595867),(1078,1139534415481462938),(1079,46733808001044),(1080,8389492795),(1081,117659019157544),(1084,1040445326731427912),(1086,110510986133649),(1088,69827377725493),(1093,32039670540121858879045636),(1094,14942340133497879494722),(1096,4026966052),(1098,9335097462319832735945),(1099,9335097462319832735908),(1100,7382818854),(1101,434214),(1103,1153045214095073425),(1104,50583239442452),(1105,136353804877944),(1106,486444291267928137),(1108,69827377856604),(1109,21104030014093089727837533786511720492),(1111,68727664943149),(1114,454914145604223049),(1115,1237030),(1118,67623992074260),(1119,77078356160943125211398301),(1121,139103053717710),(1122,563000536661000252),(1123,9335174023513430990996),(1125,1564845),(1126,508962286787174438),(1128,990895282651799685),(1129,138003139313814),(1130,8523595827),(1133,8560320698775009263749),(1135,68727664902197),(1136,56631627382820),(1137,7674773355910401163398),(1138,123159731953796),(1140,1108007568553975958),(1141,936835043887792261),(1145,9408884439714182652111),(1149,8389042224),(1151,876592),(1154,1044961022799282285),(1156,118211795779732),(1159,7584178217),(1162,712742),(1164,314470321470415540720478142508),(1165,876585),(1167,8523849815),(1169,1153060607928934601),(1174,110513267908741),(1175,563017031214735420),(1182,463918595878494230),(1187,9335169523762027266236),(1191,9445872513899271299292),(1192,1013430327111630998),(1193,1148541614467629206),(1194,463918596079820822),(1197,14362534021),(1199,9664077865),(1200,8117414159882394960005),(1201,56631627399206),(1202,274745968568901670),(1203,1139534415078768788),(1207,8523849838),(1208,1130533264211607716),(1213,8523595835),(1214,1466390),(1215,563009333827960868),(1217,122060220711091),(1219,454910295165779973),(1224,124804368728071),(1227,936859236700815493),(1229,633901768398830479986183807017),(1230,130307430523052),(1232,679958),(1233,22542538678277),(1234,463926292795433001),(1237,1148554808405721172),(1240,1148536116574019785),(1243,572019281996062790),(1244,1007654),(1246,121501739794452),(1247,70126147164355526617055312),(1248,968383331761438792),(1249,563012082607079492),(1253,8389484636),(1254,8389361723),(1255,9408965508355497582782),(1257,8449545644995674964101),(1258,37480722203630075017445425),(1260,1040453574143393993),(1262,6912786473),(1263,9445872513899338244253),(1264,68726255427661),(1267,59380540940324),(1268,463924644064911433),(1269,4094124070),(1271,59380540940356),(1272,55531578957860),(1274,26391030702085),(1275,1071983720276877513),(1277,68726255132717),(1278,563009333827764284),(1279,108312969494662),(1280,69826572435503),(1281,631425591586668718407550746814),(1283,118207567093831),(1284,1108007568553697430),(1286,8523726907),(1289,1819512527466668073),(1291,50583642480708),(1292,1466455),(1294,8560329699926614810760),(1295,8412674679794329354372),(1304,8389042212),(1306,4706088549381926692653258597531780),(1308,1044949476249747589),(1311,564564738657337360201624387716),(1312,8117490733720443977873),(1318,6912622639),(1321,109406776270916),(1322,138554371571901),(1324,140202431144134),(1329,1139547611433017528),(1330,140204444491960),(1331,1139534415078654100),(1333,563012082606972981),(1334,454910296508121096),(1335,563012082607030325),(1336,130298906689604),(1338,101165607035013),(1341,9187514494832574906515),(1343,69826572509278),(1346,12349243527),(1349,756691059061342248),(1351,4575301489270905651248),(1353,454917444139032612),(1356,52232909922324),(1357,120960574963845),(1360,1013430876867518665),(1361,122060220784775),(1362,70126147164364328548991125),(1365,9408884439714182586569),(1368,123709958094929),(1371,1108007568822427783),(1373,9335178530960543547549),(1374,990895282651840645),(1376,1108003719927685270),(1380,117112082899092),(1381,1148544913002610895),(1382,9445881518899099820187),(1387,1108007568553951367),(1388,122608030015634),(1391,1121518367436087431),(1393,1108003719927611527),(1394,1148549312122708154),(1395,69827377897575),(1397,77380661420849021262217422),(1398,81917643235378),(1400,1139528917520589001),(1402,139102651064477),(1403,62129789599785),(1405,1153060607928934588),(1407,127008023060627),(1408,120960709206173),(1409,609136020754357694537387278470),(1414,9335178522157738754109),(1416,140204713124024),(1419,1148557009039925468),(1420,1148557009039925461),(1428,8301958157414907936913),(1434,4612235519709502054470),(1435,126452360929359),(1436,1013429776953188487),(1441,12027736547755672788998),(1442,1139547610023649464),(1451,55528894308372),(1452,16912310325),(1455,8744783632612264747156),(1456,102266125434927),(1460,1153061707440685271),(1462,1139534415213011092),(1467,9408979023553500029150),(1470,495452590436966473),(1472,495452590638293065),(1473,309519165997544756919495245870),(1474,1144032512986611838),(1475,563017029335531597),(1477,234198726703366148),(1480,9335178530961348853917),(1481,62127776063527),(1482,68727664771117),(1483,32039965719555534293139522),(1486,1040455223679312073),(1488,8523726870),(1491,1116979029250982008),(1492,252559716987521837668862312452),(1493,1117003218305491064),(1494,8412679160296561352741),(1496,324269069379354628),(1498,123159933731020),(1501,6912647215),(1504,122060220301447),(1506,572024230469533775),(1507,62129655373872),(1508,234199826416320516),(1513,7583793193),(1514,139103523545188),(1515,9999654948),(1516,139103053611080),(1518,9076870068535266394247),(1519,69827377856572),(1521,9335128966624020021405),(1522,454910297112125460),(1523,12349235336),(1524,6912647209),(1526,1148557008704381135),(1527,9408956494009484279928),(1530,56628070391816),(1536,3557154857),(1537,712723),(1545,3394583752918373408805),(1548,55531914371117),(1549,136901546721392),(1555,68726725238869),(1556,8389042196),(1558,14966317094),(1563,279807395833728110513388732462),(1567,483366),(1568,563005484866117705),(1570,277331515939669825596911108140),(1572,1013431976714641553),(1573,14647012054643396198404),(1575,62129655382057),(1578,4612194981816908292169),(1580,7583793197),(1581,8389533741),(1585,262474118076930293647676858374),(1587,563017031214809165),(1588,12684501033),(1589,79792055902417477936660484),(1595,55529364168745),(1597,1148557008301424797),(1601,262463237855265752722788368388),(1610,9150292208173934755960),(1611,9150242665829321703544),(1613,1139547610023633080),(1615,1237042),(1617,68010121075103512023670824),(1625,82473305383045),(1627,1237045),(1630,139102516387987),(1634,139103322218580),(1638,1031444175731146949),(1640,1031441426817859781),(1641,68010268698596799529156752),(1644,15034130581),(1647,139652204519508),(1651,56630687973449),(1656,74357498236005668240351430),(1659,6912925769),(1660,5192923331761019356561456697557076),(1662,9445872501804441968840),(1665,8043721778971679006760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157c1d181d71099 0x14d437c87090022 0x11940ba40118e06 0x1c1c24e81750022) (w 0x12544df40118006 0xe0c4f483a10556 0xc3c0ba84fd0022 0x4600187070a6a)) (q (w 0x163c24283c50615 0x1c6465184888027 0x2134388834f0c02 0x1a540e484651706) (w 0x1be438485630abe 0x11b4558870308be 0x5d422f87030022 0x4600187070a6a))) (q (q (w 0x7e38385351419 0x14d42dc8b930375 0x1c0c22f8ab08223 0x7c008811102ea) (w 0x4638680030e0e 0x19f462283811419 0x11942368338803f 0x1c0c62486948223)) (q (w 0x4437e817508be 0x159c32881368023 0x4de50685e90c72 0x1a520ddc4ef0539) (w 0x1f3c15f41c99a06 0x1bdc35a41d78a52 0xe1457581d70c12 0x724165858305ea)))) (q (q (q (w 0x15fc1e881bb0daa 0xc00887130b26 0x7244cb817508be 0x10420ddc3d10596) (w 0x6ec15382fd01f6 0x5d422f86d507a6 0x46c4be82468377 0x23c26285bb085e)) (q (w 0x5d422f815d0f8a 0x26c406b88050596 0x3e432f807f01d6 0x117c2c98ad7101a) (w 0x6ec008871302ea 0x13f425b408f8d6a 0xcfc38885c90a26 0x165c00887130e06))) (q (q (w 0x26fa08dc08f0006 0x165c1bb870d09fa 0xdec1c084c9092a 0x1c1c0ba83830556) (w 0x6ee04786fd0006 0x1c4c00185ff0231 0x264208cc7030022 0x15cc0548b8b06f2)) (q (w 0x46c25f849502ba 0x187c15582b30a26 0x108454c8a17184e 0x4d423783c1083a) (w 0x1c3c0dd870d09fa 0x1c0c19f87110232 0x44389808f0dfa 0x1be438483fb0006))))) (q (q (q (q (w 0x21cc0ba821f0dfe 0x4a001c21f0dfe 0x2d2008c037068a 0x87c37f86f90e12) (w 0x1ad400184510e22 0x17940ae82468027 0x11404b825d1306 0x1b5434a88eb0b6e)) (q (w 0x2a8c1bc865f1516 0xfd42ff848708ea 0xc227843f098a 0xf3438080130e26) (w 0x7e41ce40458d6a 0x23cc2a484e108fe 0x121c022849b0602 0x1c4c2c983f50bfe))) (q (q (w 0x1c0423a80131546 0x113c21f84c5079a 0x2012009c0030d6a 0x1c0a022c89b0096) (w 0x13bc3d940138026 0x113c21f84c48097 0x265a047c7030006 0x105c07c865f0596)) (q (w 0x10fc04783850752 0x1c0421586b5089e 0xc0098703079a 0x199c38640038daa) (w 0x197c03f832b0556 0x105c23a8aa301f2 0x1c4426283850752 0x10c4228844f087e)))) (q (q (q (w 0x4e00187050daa 0x2c26284710e15 0x2a8418780f90cbe 0x1c3203fca8b0026) (w 0xc38282df136e 0x117c16d408f8e0e 0x1c1c389808f0822 0xc2432f8aff06f2)) (q (w 0x28040a3407f80fe 0x6fc38885df04da 0xd3c19583670e1a 0x3643898b3908be) (w 0x1044469881f017e 0x1dc339883b12a2 0x1fc02182fd01f6 0x1bfc37c87090026))) (q (q (w 0x1c0c0018705043e 0x114420587108027 0x1de00187050862 0x21c431b8bc5056d) (w 0x1fe28a85a9115e 0x83445281210ac9 0xe0c2f6408f8a32 0x1c1437e83590a76)) (q (w 0x179a054c21f0006 0x30dc2d78a17083a 0x28342af85630412 0x52c0608616816b) (w 0x2a4c25380210536 0x195c26b8629092a 0x1c1c3dc85950ca2 0xb7c05a85330a6a)))))) (q (q (q (q (q (w 0x1c2418d83150092 0xfec10f86ff0df2 0x2132024c0030e0a 0x117c4bd8a0110d6) (w 0xe8c38180770916 0x1c240548049073e 0x165c27f83590df2 0x1c1400986fd043e)) (q (w 0x10742f540498006 0x23c45280778b5e 0x1c2403f80490a32 0x1bf410f86ff0df2) (w 0x12600187050026 0x193c3b48be30bc1 0xaea03fc4510bfa 0x1fc381408f8186))) (q (q (w 0x1b5428985150e22 0x12438980030e0a 0xe7c52983ec80ff 0x165c27f84770916) (w 0x1c1c02487130b26 0x1fc45284310d06 0x1bf410f86ff06b2 0x1c0c00187050026)) (q (w 0x13a457382d88093 0x163c39b87110d2a 0xc01b84fb0e0e 0x1c0c024870f0026) (w 0x159c53885de8007 0x73c09c40138b4e 0x1fe60986868093 0x29b2054c2f314d9)))) (q (q (q (w 0x1c3205ac31b06ea 0xe35a845b0006 0x11dc2fe840105f1 0x34e21e80d28233) (w 0x2e643680b9104d 0x46e39f80370415 0x190209cc4710e7d 0x1a3a0a3c1131006)) (q (w 0x161c2e8414b86de 0x52c2248255043a 0x1a3c12b8c9a8297 0x15d434780930d9e) (w 0x1df20a5c14b0512 0x5d61878cfd0bfa 0xc3c0ba83030f25 0x299466f41758296))) (q (q (w 0x228c0ef800504b6 0x53c360417582ea 0x6ee15582b10ee6 0x36c55d857f10bd) (w 0xa6c360826d0ee6 0x6fe289878d0462 0x8142aa84f70341 0x165c4b38297079e)) (q (w 0xa5c4348c6a8343 0x30433f80070c3a 0x58c0d08773025e 0x6fc05f824d045a) (w 0x23840ac813d0292 0x125c3fb81bb13de 0xc3c2e081130982 0xf6c0a5821b0306))))) (q (q (q (q (w 0x13c536415982ea 0xc945d441a1808e 0x29b20dfc1130342 0x187419982f300da) (w 0x1c03f86570ce2 0x226c0d081bf025e 0x1704089808f0182 0x219c2ef40078376)) (q (w 0x6fe136822d025f 0x7940e4c0451751 0x75e08981cf852e 0x29e10d80a7049d) (w 0x2244053814903ad 0x259c2bf889b037e 0x2fc00387730892 0xfca003c1bb0306))) (q (q (w 0x6fe22880db0646 0x19843c885210c91 0x196421c85fd0706 0x129c289835b0e46) (w 0x2f941f4856d0782 0x9b413781bf0ee6 0x6ec00382310d82 0x86c42d85c10226)) (q (w 0x1e340ba83db0296 0x52c10d874302b2 0xb744d2857c800f 0xc3c01d800502fa) (w 0x209201dc0070006 0x1d420a5cbed1012 0x14003868f107a 0x5d606c875082b3)))) (q (q (q (w 0x51a0acc80702b1 0x7f413789f10a4a 0x23c36f87f10182 0xc1442d8c7700fe) (w 0x1e34001821b175a 0x5d4360407f8562 0x17040ac877300fe 0x1fe01d800707b6)) (q (w 0x1b020acc20f0f21 0x56414b826d037e 0x1c001807f0126 0x83c0f440078076) (w 0x1a3c1368c7a8077 0xec20182970c92 0x9bc283403b8126 0x55406786d880ff))) (q (q (w 0xa5c136814b0efa 0x33e002809309ce 0x33c0a5ccf70d6d 0xec0018007061e) (w 0x2fb44048cf8819f 0x24c66f85b501de 0x86c33240ef800a 0x3bc0a541598226)) (q (w 0x9540d340ef800e 0x1b640aa871b0066 0x11ac35b84e70efa 0x3bc2fe877f0f0a) (w 0x24c18780cf040a 0x14003803b0006 0x3ec41c876c8077 0x176c4ce85dc819f))))))) (q (q (q (q (q (q (w 0x52e241841081df 0x1a820bac2fb050d 0x77a0bec69f000a 0x14544bf41bb8b2e) (w 0x69e0d38002837f 0xcaa0ebcb870e41 0x90a0f2c36706c6 0x55400141f98b0a)) (q (w 0x7f62c3824282ab 0x82e06682270489 0x83607c80fb0ea5 0x41c02b81fd0829) (w 0x1604121405781f6 0x42c018867883fb 0x1d40014031950a 0xdc07c8a7a80eb))) (q (q (w 0x68e0d18002843f 0x170a121c3410f0d 0x4c444d425787ba 0x2bc420f83848263) (w 0x1faa141c2fd0796 0x23542f4829b8702 0x94063429d8ad6 0xab64028045018f)) (q (w 0xa1404586ef0c45 0x34409342858366 0x22a42ab896e856f 0xaee1cf848f0862) (w 0xafe23d847d02dd 0x6da007c019001d 0x1adc374401988ee 0xb662c98424836f)))) (q (q (q (w 0xe4216dc5910949 0x113c15442dd8b26 0xbd623e872a85e7 0x15217cc0790b59) (w 0x14142a34055801a 0xc0e01b8a0285fb 0x14da182c2770f1d 0xa7c055430b8a82)) (q (w 0xa7e01b85f48157 0x147218ac53d09c5 0x6ac0a643198a06 0x6ae12d8002829b) (w 0xa10ac2150005 0x13c4001415182a2 0xc8e27a800284b7 0xa192c4e70005))) (q (q (w 0x13b4001432d89e6 0x66e0cd80028667 0xa0c9c1930005 0x21400140818102) (w 0x1f603e8002810b 0xa0a9c1530005 0x5e4001417782ee 0x5ee0bd800282f3)) (q (w 0xa0abc1570005 0x6640014195832a 0x65e0cb80028333 0xa0c8c1910005) (w 0x67c001425584aa 0xe0d28002833f 0x5820bfc18302fd 0x60c0af41618306))))) (q (q (q (q (w 0x6960c1821682bf 0x13ea10bc18309fd 0x60c27c43398306 0x21e0c18086867f) (w 0x12ea0c1c18304b9 0x6ac2d1425d82aa 0x6a1a2c58f0683 0x6e151868d029e)) (q (w 0xa721acc1f702fd 0x93c129822103d6 0x7ae2d485e90f5a 0xa761fd803b0dad) (w 0xd6e0ab82cb0809 0x27a09cc4750271 0x1d72028c0a300a2 0x10ec0b7409f8126))) (q (q (w 0x3ac03a834a86c7 0xd2e2cb88050306 0x4221b7c27518b1 0x33c424543758102) (w 0x75451c867886ef 0x139424d81fb071a 0x75617d859513ee 0xc72048c0911769)) (q (w 0x1a8a0fdc597196e 0xe241ca88e511d6 0x164c1e587ed1582 0x36c04887750f0e) (w 0x36c1e58ac90eea 0x6aa048c7750f0e 0xdc2d0859d0672 0xd1612d83448707)))) (q (q (q (w 0x9b418285870c99 0x96c2c58340860b 0x2fc45e80e0870b 0x136a1c4c13b125e) (w 0x42a1c8c2ff02f6 0xe7633c839580fa 0xc9424d815711b5 0x29fc50387e6873f)) (q (w 0x1e6c57f81d48777 0xf3e16985f2879b 0x320a1edc5c50d85 0x30b43a643dd81da) (w 0x3740a9824887db 0x89c0aa8244880b 0x4ea205c2550cc6 0xc1409d441584ee))) (q (q (w 0x162c2d585a3082a 0x1e9a182c3d90356 0x3364182433d867a 0x1e6c24b8761067a) (w 0x1e9a182c7a1006e 0x1e641c2833d8806 0x204c3ba4305860a 0x1e6c3b082e5060a)) (q (w 0x6040d14305806e 0x162c19e4181834e 0xc1419181ab0b46 0xc1601b879b0a16) (w 0x91a19ec0050ee9 0x9540b2824d0432 0x81c0b343858492 0xcf20b3c13d02a2)))))) (q (q (q (q (q (w 0x24540b28255043a 0xe140b381c1044a 0xcf20b3c1e30dca 0x1794361433d81c2) (w 0x78c372833d02ce 0x2934098866482cf 0xf7c02282971806 0x1cf40b382770436)) (q (w 0xfec36b87a50f3a 0x210a098c3050f46 0x319a013c029004e 0x82c33c402985fa) (w 0x59e03a807d0332 0x141a0cccc3f1425 0x9121c2c27104f2 0xcf40aa82551432))) (q (q (w 0x196a19ec799100e 0x118c11086410e3a 0x3d462d87fb0e4e 0x1e7439e82430e86) (w 0x1b5c3d2820f0262 0x1dd4030876107f6 0x1e8c3d0833d000a 0x279a121c799060a)) (q (w 0xbf428689ef0b32 0x19046018561178e 0x14544388279052a 0x141c48774867b) (w 0x1b5c3d287a10486 0xcf418287a307f6 0x4c4201879d0e7a 0x1b5c3d287a10486)))) (q (q (q (w 0x4c618287a307f6 0x266a121c54112dd 0x3ba19ec1430d52 0x3be14988cb04c6) (w 0x19e2131c16d1131 0xf4c415854d13a6 0x113421e816e882b 0xb6c20ec4d3082f)) (q (w 0xb6e23b800d0b26 0x7fc2da841501dd 0x105c1cd84eb0d72 0x46402c84770c9e) (w 0x2c0a02cc769001a 0x3be2c984770c26 0x258c40d82e70d01 0xfcc56483628233))) (q (q (w 0x11e40b741ff81d2 0xd8e03e867885cf 0x4c43c3439b80ea 0x71e0e3864a882b) (w 0x841e081210635 0x9c42183e907ca 0xc6a20bc1130186 0xac405a85b313aa)) (q (w 0x53419b82970d06 0x189c31e87cb00da 0x182c30886150c36 0x5cc402836f01da) (w 0x105c52681131136 0x3b431640b58436 0x20141b7827714d6 0x1e8444d80b502e6))))) (q (q (q (q (w 0x1e743ba879b0ec2 0x13da0a6c21b0226 0xe0cf800302aa 0x1a3218dc7dd0bdd) (w 0xa243ad8361080a 0x1e1c12a86c301b2 0x4021b0c6a30262 0x1b0c0aa80d90a56)) (q (w 0xd8411f84570f32 0x1e8412a86a30102 0x5360a687750ec2 0x56644d817302b1) (w 0xd862fe83f50a1d 0x17f445f89df0031 0x1f2405a43f58b6a 0x2d220fc3610fa6))) (q (q (w 0x1420f87910f1a 0x5c36340b5829a 0x2d60a680b50f7e 0x2fc20fccb70205) (w 0xde41cd8c290843 0x10be0608158884b 0x1e4434b803d1852 0x5340028277084a)) (q (w 0x10843e3403d816a 0xe3424740b58736 0x17f4287864f08a2 0x11440de438d88ee) (w 0x2f6418641bd8bfa 0x143af876f001a 0x2d61bc80b4861b 0xc3413b80050ebe)))) (q (q (q (w 0x8fa01ec14d007a 0x95407e430d86c2 0xc342a280070843 0xc3601e814d000a) (w 0x95406c8bc10739 0xaa4086816e873b 0x1f9407742a98d22 0x1174037833b017e)) (q (w 0x1b140aa82a90862 0xe7412a82dd0b82 0x422037c47706f2 0x101433c80fb00ea) (w 0x95462a806f04da 0xe7436686c706f2 0x11dc186803d06f2 0x2540b7406f829a))) (q (q (w 0x25602880a1011a 0x2861d983ad02dd 0x10843c442a9812a 0x1a5c002879118aa) (w 0x1be01e830d00de 0x11dc1bc839d0d79 0x534002803d0ebe 0xe3435f403d80de)) (q (w 0x1be05a82770f06 0x11dc1bc839d0d7d 0x1be0a6803d00de 0x2df201dc03b0ee5) (w 0x15b447d88df0ab2 0xec3c18ce70ad2 0x1d743bf87790ee6 0xc0b184ce816b)))))))) (q (q (q (q (q (q (q (w 0x1a7c01180810ab6 0x165c12a8297040a 0x53405a87790efe 0xf43ae806f0ee6) (w 0x14e41a682ae8007 0x2e0417584970a2a 0x20f4124402385ca 0x8c3bb815504aa)) (q (w 0x1e0c001827104da 0x1bc3b980b50076 0x1dec39a87790efe 0xe0a6803d0eba) (w 0xba407881730fdd 0x11140f289468047 0x9b4208847d02de 0x35c3e385511066))) (q (q (w 0x165c05f80ff0196 0x30a441687a5001a 0x1b0c0fd80bf07b6 0x16201dc003010a) (w 0x3ac33a403d8bfa 0x30a439988050d5e 0xf423b800d0f8e 0x16405f81fa80b3)) (q (w 0x1e1a01dc0030076 0x1be01d8059800a 0x1a3a05ac42f0f8d 0x9b413b854518f6) (w 0x6f40be40b5816a 0x2d453585450d1e 0x1bc00287910d2e 0x201c3b9406f8076)))) (q (q (q (w 0xee01d806f016b 0xec001825506d9 0x2f1c1a8856480df 0x1a2434740ff984e) (w 0x1a3a0a6c5fd0b6a 0x5ce04282550e5e 0x5ca0dec5b50d11 0xe01d800300de)) (q (w 0xee46282ab0475 0x1be04282550e5d 0x2e4c03683a10151 0x182c5d486570c36) (w 0x68440280ed0c2e 0x1e84036c08f1136 0xfec26087610f32 0xc82054c113064a))) (q (q (w 0x16c26c84dd060e 0x15840ca890480b7 0xedc1ed82090202 0x20429983070e8a) (w 0x136426e80eb01da 0x58c40280450d46 0x86c260805b1136 0x126c24e87a10f3a)) (q (w 0x1b0c2c8849b11e6 0x16c036879880b7 0x130405487610f42 0x10541fd81130006) (w 0x154416884ba80b7 0x2a62fe82da80db 0x1540ab8cb700d9 0x126c19288f308ee))))) (q (q (q (q (w 0x114316406d8006 0x1b6036805a8203 0x55e3628a6b0da1 0xe6c0ab80d7083d) (w 0x11dc1bc80550152 0x27f412b88c482af 0x1f4c6148a3104ee 0x1ebc10d80a90562)) (q (w 0xc03681570ed6 0x70c080406d80b6 0x76425f82d70192 0x2bb401d80c10862) (w 0x28c413b8c29027a 0x127419283f50a8a 0x44c0018591001a 0x16c347821b000a))) (q (q (w 0x29ac2a2403b80da 0x1e4401d8789000e 0x16c002806d0ebe 0x16e1cd81088077) (w 0x296417a886102dd 0x1b617d8333010a 0x32602c80030076 0xdac1e98053054d)) (q (w 0x2e7417d817512a6 0x100444a873080a7 0xb0c14c873082af 0x19e425f80b70166) (w 0xebc1ad81d90206 0x8bc34780bf027a 0x9dc10d80851852 0x126c55581570a8a)))) (q (q (q (w 0xec19980c900a6 0xbfc05bc00d0006 0xccc24d859109ba 0x2da0abc03b0006) (w 0x2de001815702f6 0x2fb406984010691 0x1e2453585450bfa 0xccc0298791016e)) (q (w 0x1400680030076 0xccc029403b8192 0x6441ab867880a7 0x10140fc822502a2) (w 0x3641df875b0e76 0x2f7205bc2550512 0x54433c81c10a96 0x1cec20281f9044a))) (q (q (w 0xa2406c83bf0eb6 0x922064c2550b22 0x12ec552836714aa 0x126c19281550972) (w 0x55e112824082a3 0x8fc00680b70d85 0x1b0a05bc0030076 0x3411f80b70192)) (q (w 0xe5a05bc03b0006 0x6bc0d9847b0526 0x23cc1b3853102de 0xc940aa84b904ba) (w 0x182401d80030936 0x3262cb80b70b82 0x3243cc825508ad 0x1e8405b803b0ec2)))))) (q (q (q (q (q (w 0x1e42036c00300da 0x1b420a40b7800a 0x17f45f6841c80db 0xe52064c4770b22) (w 0x11dc12a805501ba 0x5ee036803b0006 0x1b6036803b0299 0x646002803b0841)) (q (w 0x1d7a0cac85d08ad 0x1e2401d819502e6 0x1b42a287910322 0x1dd401dc00502f6) (w 0xc05480b480db 0x1b20bdc03b00da 0x5ec3c180b5084a 0x1c5c02a40b58076))) (q (q (w 0x1b423b869f04aa 0x5ee01d8003016a 0x5ec03680b50299 0x5544e1877680db) (w 0x78c5c987250622 0x15bc110804f18c6 0x245462d84cb0d7e 0x1dec00680f50e86)) (q (w 0x2d400184c104aa 0x1b43c1817b0ee6 0x5cc01d877f0eba 0x1e6a01dc17b016a) (w 0x1b601d804f97d2 0x104405ac2df13b9 0x11dc0a6c69301d6 0x1efa0b9c03b00da)))) (q (q (q (w 0x1eec36380170db6 0x5cc01d806d02f7 0x2f4c289872280db 0x83c5bb85330ac2) (w 0x2fa434b41738bfa 0x51a036c03b00da 0x20141b7826f01da 0x246c44d8bd302ca)) (q (w 0xcd43b08417041e 0x32dc01d891b00da 0x1fa0c8c03b0db6 0x23c466885b0182) (w 0x86c0898b5718ee 0x14a463485de80ff 0x1b0c3cc85b5088a 0x11ec23e816f0f4a))) (q (q (w 0x1b6c01d891b00fe 0x19e203fc03b0322 0x5bc1ea8419060e 0x1e820c8c16f0b76) (w 0xf741ef407f80fe 0x94444d8165100a 0xec5ac81958436 0x2a402a801d0226)) (q (w 0x1fe03f847700da 0x68602a801d0329 0x6be002807f0f0d 0x2ec20ecc529162d) (w 0x1b740c780470182 0x50c04788cd067a 0x5cc00c81d90f12 0x34c2fe820f000a))))) (q (q (q (q (w 0x11e2c88bed0076 0x1b402386db0a89 0x2dc03f803b035e 0x14e40d6404780fe) (w 0x5b413181cb13d6 0x246c5e9879b03de 0x642036c0470076 0xb8c22284af11ca)) (q (w 0x4f413f407f81b2 0x58c0fb81c10312 0x138424d821681a7 0xa7c46580d309b6) (w 0x164c03f85490602 0xafc03f82f501b2 0x9b436180d905c6 0x342cb86a317a6))) (q (q (w 0x1b4023803b041e 0x3fa036c047047e 0x2fd429c80210632 0x316c107826303de) (w 0x1cf403fcbd304e2 0x258412340d38f3a 0x34c3cd40e381c6 0x1b401d804701a7)) (q (w 0x22c5668b6082e7 0x171c093812301fe 0x17ba0c8c26d0862 0x1604112830315ca) (w 0x9cc0768384835f 0x58c417876100d6 0x6fc0c4818f0f32 0x6fe107879d0e7a)))) (q (q (q (w 0x9c41238191027a 0x316c5e980d904da 0x3435181af0d86 0x1e7439e85c10b26) (w 0x165c304803b041e 0x5cc03685c1008e 0x8941138ad882e7 0x10c40df813d048e)) (q (w 0x2341368a41023e 0x1b0c62d8bd301b2 0x5cc06982bf0d46 0x1b601d804700da) (w 0x692069c0c906c1 0x99c4e74097812e 0x1d5408b85490b7a 0x2423b82b7023e))) (q (q (w 0x1b9c0b741178112 0x273a08fc57f0b76 0x45c2f2854b03e2 0xde423b80790112) (w 0x45e37b811f01ba 0x9cc35380eb0de5 0x44c48d8c5b00fe 0x7cc0d24173803a)) (q (w 0x2f040b986788323 0x5ce1bc847701b2 0x2af420883010ea9 0x2f4c139826d01d6) (w 0x257c47f801d18b6 0x8fc01d8173022e 0x2f0433c800d01a6 0xde423b804701b2))))))) (q (q (q (q (q (q (w 0x316c139417380da 0x78e07581bf9236 0x79648d807f0d8d 0x6fc34880eb1965) (w 0x79402a80dd003a 0x1b1a0dfc4770226 0x5cc0df41e58e9a 0xec00680d3047e)) (q (w 0x52a036c06d008e 0x2a92069c4770aa2 0x34418f414b8bee 0x5ce2fe81bc81a3) (w 0x5ba0dec06d0f41 0x7b402a8a59058a 0x1d1a0dfc2fb05ea 0x7b63dd816d08ee))) (q (q (w 0x15400681170d55 0x1b40de81ed08ee 0x1b4366803b008e 0x144202cc05900db) (w 0xf0c2b9411793ea 0x4b40c441bd8446 0x19740b2862b031a 0x4b66138bc701fe)) (q (w 0x3b45e483851141 0x83c08b84d501e2 0xf5c5e4825283db 0x4b40b2866f0e82) (w 0x7b207fc13501fe 0x9e413880ff0b8e 0x143c6873917a6 0x2f4c01d40ff841e)))) (q (q (q (w 0xb0c30c81b4825b 0x2ec25c84b70472 0xebc09381230542 0x3f424d84e51556) (w 0x2ee2c880d902e6 0x309c6278bc7078d 0x2ec3c4851513c2 0x3fc3af812d04da)) (q (w 0x5cc2a2807f0f16 0x83c3c68739008e 0xec036800500b2 0x11e002806d0d82) (w 0x248c31080190921 0x2bda02cc5fd0802 0x11c05b407f86fa 0x1b63ba804780da))) (q (q (w 0x126c1c3854b02fd 0xb0c4fb882f09ca 0x6843bc40b78b26 0x11dc39a877b029a) (w 0x2ee01d804700da 0x32429982630ef1 0x11c00687830c9e 0x1bca064c06d0076)) (q (w 0x2f0433c801d03c6 0xde434f86bf107a 0x32405d806d08ee 0x2ee01d80470efe) (w 0x1dcc40381730d7d 0x1e0c023806d0176 0x2e0c2b0406d808e 0x5b41bd846305fa))))) (q (q (q (q (w 0x132c3ff822102ca 0x3d43a1891518b6 0x1dcc03680c9841e 0xec39a877f0176) (w 0xbc201dc0470bc6 0x2232023cb4300fe 0x11c20484690052 0x5ac37d86410cae)) (q (w 0x15ac2b8816502da 0x9c407a8743122a 0x175402b80388053 0x218a01cc6f101c2) (w 0x2fc1b387c704da 0x11e2298ac907e2 0xafc02bccb70825 0xec1e58593008e))) (q (q (w 0x95401c40478b6a 0x164c2cb8609008e 0x164c02b406d8076 0x201202bc03b0796) (w 0x8c6148a31018e 0xf643cd87a500ff 0x28c205dc0470076 0x2ec3b78c29055a)) (q (w 0x11e023803b07b2 0x2b5c1c989ff0635 0x102c15f816f07ee 0x1bc4070825506ca) (w 0xb7403680470be6 0x11e01d83cb0b26 0x2bc415f828307ed 0xe22036c00d0b26)))) (q (q (q (w 0x37c29640bb84ee 0x2b5c57580f90036 0xb041e5859311d2 0xec40a82d902de) (w 0xcac206831c8037 0x1f1c05f83f902b6 0xb042f980850b2e 0x6c28b87330a2e)) (q (w 0xb640b782c10be6 0x11c40a806d0c12 0x1b0a00dc03b0b2e 0x32dc0d840478122) (w 0xa8a048c03b00db 0x46207ec2d306f2 0x150c4f788e1039a 0x3fc07e86c481ff))) (q (q (w 0x2424155828d0bc6 0xfcc21889cb139a 0xec1e5861301c2 0xf2c07783730d8e) (w 0x24411f803b051a 0xfdc1c982df16ee 0xf2c2c9801b01de 0xbc00d40918076)) (q (w 0x2a6a00dc0910076 0xf2c02a8acb1186 0x1e62048c03b0036 0xe7c3d087a50176) (w 0x24401d801b00aa 0x1b2a036c03b00da 0x6bc12a805502a6 0x182401d801b0b26)))))) (q (q (q (q (q (w 0x246048806d0b2e 0x7fa04dc2150135 0x164c30983f70dce 0x1b4048800d0796) (w 0x1e6a00dc03b0036 0x3ac240816f1596 0x2b2436182df0886 0xfdc37880e10826)) (q (w 0x15c00d83cb0b26 0xa340f2406d8076 0x10ec564816f0dce 0x184c07483f30036) (w 0xf2c036859307ee 0x6e02b800d0076 0x6c23b83d9008d 0x2b2200dc03b07f6))) (q (q (w 0x19da023c3cb01c2 0x17b202bc0cb01ae 0x50c343406d8b4a 0x3a619183408123) (w 0x12e2077c5810bbd 0xa2c0af40fd864a 0x5e00b879a81ff 0x2da208cc03717d2)) (q (w 0x32dc1dd412d8bfe 0x2c440a6c7a70287 0x5c3d081190356 0x14a40b74119806e) (w 0x2bec07f897082a7 0x1bdc29489df06be 0xe2c310816f0706 0x180438c858f0926)))) (q (q (q (w 0x10c408c8b450356 0x13e01b804e81ff 0x19e207fc0ff05c1 0x214496882d17ce) (w 0x3ec06b86788233 0x87c1cd81090216 0x3fe07f81ab0232 0x56e01b8be90d8d)) (q (w 0x1b1c3698ae70d99 0x56c0d58b450e3e 0xdc07f86c3025a 0x22433c40ff8862) (w 0x1f42096c38f0552 0x1420adc0ff17a6 0x2e9c0d981b9034a 0x49409380af15b2))) (q (q (w 0x202c218815b04da 0x1e8c09c808d08e2 0x29fc3de405181fe 0x66c0c9805d09b6) (w 0x424051809d11c6 0x2340fa80510102 0x11c423a845f1016 0x8343e884770fb2)) (q (w 0x3fc3d181390dee 0x1762bf8b9080a3 0x14607f80510d59 0x2fa43de8a7500a9) (w 0x3fc02886ad0306 0x1540a187bc813b 0x32dc37940a38fa2 0x3fc02886ad0146))))) (q (q (q (q (w 0xa3c04c809a8147 0x15446880890dc2 0xa6416e83c5021e 0x3124086880b07a2) (w 0xe6c07985930916 0x1f64356808986f2 0x10c4028809d0146 0x3fc36780ff0f46)) (q (w 0x11c423a844080a3 0x26e29e84a28133 0x70204ec07d0419 0x3414040a3801a) (w 0x3ce0068342815f 0x120a058c00d0161 0x3439440ff801a 0x4960068832821f))) (q (q (w 0x34a029c00d00a5 0x37c1b8400d801a 0x414065839a81a7 0x3b430840df8212) (w 0x50c3e840f181e2 0xbcc356415b8f7a 0x1b3c5d38aa3002a 0x5464f8102802b)) (q (w 0xb741bc84770736 0x1e8c10d815b0fb2 0x56e5f487bc802b 0xaa43564015802a) (w 0x207c4a888610336 0xc740658ba7024a 0x5408c80850612 0x1ab208cc6cf0f46)))) (q (q (q (w 0x83437b81391892 0x109c30184510232 0x46636787a3002a 0x86c08c8c9f0019) (w 0x56c36787a3002a 0xf8c1de83c8801b 0x35c10680bf174e 0x4662258b00802b)) (q (w 0x4e63d186cf0f02 0x1654180847506ed 0x37c0cb8c9482b7 0xc1c37b8897041a) (w 0x2e40ad82ef0e7e 0x16543d8849b064a 0x3405486cf08a2 0x37e11586ac8153))) (q (q (w 0x5406f80eb1341 0x1b3c0068051116a 0x1e8c09c80a90eda 0x1bdc0448cd2802b) (w 0x11dc47980550fbe 0x126c19288810fb2 0x1b3c00680510f62 0x543eb8a6f0f46)) (q (w 0x42a00ac7d100a2 0x1545d387f9005a 0x1b9c23a8aa307a6 0xf24136805c805b) (w 0x41405f8ba70f8e 0x1cfc37b8529041a 0x16540c180b9005a 0x1ec424d86cf08a2))))))))) (q (q (q (q (q (q (q (q (w 0x2443d18015001a 0x543b6813900a2 0xb436d87d6805b 0x1d5a00ac7d1002a) (w 0x152418085f906b2 0x1882016c4770b2a 0x21419787a3173a 0x3400a82fb0666)) (q (w 0x1d4c0c1882c80bb 0x1144550873f0dee 0x109c02e8aff0c06 0x343d18b9d0d9e) (w 0x11dc0df405d802a 0x1e8c5ce862100ba 0x5ba006c015001a 0x5623a8099088e))) (q (q (w 0xdc3cd814d0f41 0x29bc38f405d801a 0x17458887a10f32 0x340d5834500a2) (w 0x203c53787b480bb 0x22043ea408984ee 0x298c38f83450112 0x174532858f0356)) (q (w 0x14600681ab00a2 0x5ea02ec2a501e5 0x340288be9006e 0x360068051009e) (w 0x3f2027c58f01d1 0x15742e540518936 0x325a044c5a9101e 0xeac0b7407980f2)))) (q (q (q (w 0x3440381de8123 0x10e0218678801b 0x1efa04cc0850215 0x24c36040a98d6e) (w 0x17a43e640b98da2 0x1f6a06fc5090a0a 0x3ce1fd86490126 0x982036c12b00d9)) (q (w 0x1b4631826f0252 0x934127836f008a 0x6c3c540fd8436 0x11c40b741298f82) (w 0x1f6c00d87948273 0x1e1c00d87a6829b 0x1e3400d87cc82b7 0x201409585ea82bf))) (q (q (w 0x9d40e2829682f7 0x64e2d4817a82ff 0x5e3df80170d8d 0x8ba0cbc1c91135) (w 0x188450e419b8942 0x1ed400d87888343 0x1e4400d87d4834b 0x2461d88090835f)) (q (w 0x3920d8c03b0c91 0x17a409b85ed0ace 0x27c3af40e5880e 0x1e9c0178784813f) (w 0x1e5a09bc01b0ee2 0x1b5c04f809300b2 0x16600681370362 0x1ec33c80730129))))) (q (q (q (q (w 0x1d7c00d877080e7 0x1b4c00d86c080f7 0x6d601d8784812b 0x6e60ce851f13dd) (w 0x19ea039c09100e5 0x165416481d507a6 0x70608981e6837f 0x116426c85331419)) (q (w 0x5fc44d804502c6 0x126c3e181af038b 0x7262ca800d0036 0x73643c83a9065d) (w 0xbfc1c886eb00c9 0xc2418e80cb0cf2 0x226c402816301d6 0x196042800d0b2e))) (q (q (w 0x29c0a481cf1135 0x44c13b8c291122 0x21419981a08293 0x23c0368ba88343) (w 0x1b3457a877f01da 0x1f4c44d8805008a 0x340d781130382 0x5a036c7910f5e)) (q (w 0x23e00681290326 0x21419981cd00c9 0x1e54003875f0d82 0x1e2420a85e304d2) (w 0x16d4100894e80cb 0x1e2405d87950bfa 0x3403287970076 0x196036878b082a)))) (q (q (q (w 0x3f2042cb9d0341 0x127a0c9c06d080e 0x2f920d0c3cb095a 0x2fc5c9834f0406) (w 0x8ac0c3819702de 0x1ac407580ed021a 0x114444d8045100a 0x6843c28417012a)) (q (w 0x44c2cb8149029a 0x21403d859502be 0x694006801b0252 0x34032806d0326) (w 0x1e7407e806c80cb 0x196006806502b6 0x1e4404783250391 0x1e3407e406d80ca))) (q (q (w 0x29c080414980da 0x4f402885310386 0x1f1c05f82cd1122 0x127408985c104ee) (w 0x10040a940a78436 0x29c3ca8b1917da 0x1e2c0a487970076 0x712053c065001a)) (q (w 0xc94006801b080e 0x29c032849b0b2a 0x3b4255408f811e 0xdbc022880508b2) (w 0x16540af81131136 0xc9424d800d0036 0x1b4053808f0252 0x196032849d001a)))))) (q (q (q (q (q (w 0x56c3ce80fd0f41 0x201c032c00d00ca 0x2fc06d881880db 0x1b6260806c811f) (w 0x29e11780c70461 0x1232063c21b01ee 0x1c2fe81d90032 0x1e5c00687950402)) (q (w 0x1ec1ec807f0f0e 0x3403688070252 0x69405d81ae81b7 0x3440380db00c2) (w 0x2ec02c87948177 0x201c06d830f07b2 0x2aa05dc40300b3 0x25bc28f819b0702))) (q (q (w 0x1e245ef87c70fc2 0x86c03f875f00c2 0x9dc2d4878d07b2 0x2ec03680590f16) (w 0x32f41a582a28157 0x743c3810f029e 0x29c137863d01e2 0x5fc40280450172)) (q (w 0x1e543c683d90226 0x16410d81710156 0x3403680bb0f16 0x201413b80c680b3) (w 0xc31d40ab800a 0x2ee006806d00b2 0x14402824b0efd 0x3403680ab0152)))) (q (q (q (w 0x2012054c0bb00b2 0x10d429f8369066e 0x44c13d85cd12de 0x9dc2d48bbb0436) (w 0xc3cb878b0f1a 0x1643b9800d00da 0x4743a440ab8152 0x15a42d789e90c7a)) (q (w 0x29fc50680e50ace 0x44c3c885350fea 0x5c40bf80ab0f1a 0x1e5c022878b0436) (w 0x1dcc006806d0006 0x532001c0590152 0x56c09b8b6d00fe 0x1f1c05f87c107b2))) (q (q (w 0x6c1fd83cb06ba 0x166006806d0006 0xfca036caf50d99 0x29c036808f03c2) (w 0x86c4028143008a 0xfec03283cb07b2 0x1eba02cc0590006 0x1f2c2158615130e)) (q (w 0x2fc06587c70cf2 0x44c2cb831d0612 0x1e84366821b001a 0x101c02c81430efe) (w 0xfec032821b02e2 0x201407680eb008a 0x131c2f4406d8006 0x841f283170ad2))))) (q (q (q (q (w 0x1f2c1168615004e 0x16c432240278226 0x1fe0bd8235052e 0x1fa047c1430efd) (w 0x2014076804502fe 0x1fc013876a80ff 0x3b40ee80451136 0x86c0b88407100a)) (q (w 0x9e00183fb00ca 0x23c013812b14fd 0x194402805900da 0x1852013c00307f6) (w 0x10ac3e581a5130e 0xc7405f80570f8e 0x6c3e681130b2e 0x15e00683fb0436))) (q (q (w 0x8ac31e80bf058d 0xdbc20b86b101e2 0x3ac076805700f6 0x44c2cb824f008a) (w 0x19410d8a4d0f9a 0x1643c28095035e 0xfec013815b0036 0x842022c00d0006)) (q (w 0x23ec53589fb01e2 0x9dc0898159049e 0x30c060821b149a 0x11401387851852) (w 0x6c1fd805900ca 0x412001c00d0006 0xc2cb8183196e 0x44c0ca4027801a)))) (q (q (q (w 0x257c0c781410006 0x60c084806700e2 0x19e420380fb0b2e 0x32c06b800d0006) (w 0x1c43584045804e 0xc2cb81830212 0x35c33c80fb0036 0x3402280270196)) (q (w 0x5045eb8104804f 0x32dc0018113032a 0xc20385970306 0x341fd8095001a) (w 0x117c4ec4027804e 0x2e408786d6808b 0x3401387430f2a 0xc2cb81830436))) (q (q (w 0x9f4001400d801a 0x5040ca400d801a 0x9bc31e811d1086 0x5fc44d816b07be) (w 0x3004089878d0ee6 0x201c0018027001a 0x299c66889668007 0x9e0388678801b)) (q (w 0xfb202bc45f0e99 0xfbc02e405982da 0x3840aa82550816 0xc1e783cb00c2) (w 0xc04193867880bb 0x1e6a032c595095a 0x1a643d387a10352 0x1bc4461806500ba))))))) (q (q (q (q (q (q (w 0x6c1e583cf047e 0x163c01c406d8006 0xe6001868b0452 0xc01c86990f45) (w 0xe6001823f00da 0x1b600182891575 0xc03682890159 0x174440083f90d82)) (q (w 0x8fc07080930402 0x1ef2036c0030072 0x3d43ec893d17da 0x259c3b683bd0806) (w 0x38420a88c7001a 0x1b400181df00c2 0x36001823f0072 0x14d45d080eb0775))) (q (q (w 0x19e42118ab68073 0xf3c1f7820b02de 0x38412a805d0de2 0x1b6001842080bb) (w 0x11c001815500b9 0x41a02ec06d0006 0x19e403a819f00be 0x89414882d303a6)) (q (w 0x914087820b0be2 0x38412a82490fca 0xc0aa800d0b82 0x17602e83fb082a) (w 0x1d343cd828d0d8d 0x17e00187e108be 0x19e405880651999 0xf3c2f983cb095a)))) (q (q (q (w 0x3402f80658006 0x1b0422586b280bf 0x1e1c3db82cd02de 0x178c00685c100be) (w 0x100c00180e100ba 0x93c1fe83a680bf 0x16a408984370442 0x97c2e7407188c2)) (q (w 0x146c59a8bdf07fe 0x2b9c2d487e100e2 0x1c64b7853d06fe 0x6c301889f0d61) (w 0x22bc0b4814680ff 0x15ac2b782210446 0x7bc5fa8021007e 0x860d7820f02be))) (q (q (w 0x1a8405084b30d81 0x4a403287970032 0x56c3db82cd0042 0x3403080e100f6) (w 0xa45e940198006 0x12ca010c11318b6 0x1aac366845f0142 0x44c07a80c90ffe)) (q (w 0x4c400687b7007f 0xc02f805d0032 0x10a4106880c8033 0x77c1e58047079e) (w 0x12cc36740658006 0xc3db86ad1016 0x4c416687d917de 0x1f64032800301c2))))) (q (q (q (q (w 0xe9200cc05f0032 0x2b7a02fc0030c0a 0x87c0238679057e 0x342e0805f0006) (w 0x64030858f01a6 0x2b7c10f8678808f 0x1840238011002a 0x642cb81df01a6)) (q (w 0x8a408786cc8023 0xfec00c84150fea 0xc00685a90022 0x8a408786c6801b) (w 0x6401b800d060a 0x42006c0030022 0xc1200ac05d0a16 0x543e0822914ca))) (q (q (w 0x340088019006e 0xc12a400d8006 0x19e403e81808023 0x66001836c802b) (w 0x5dc05781570145 0x1d40d381a303a2 0x5e405740478006 0x5403e84050346)) (q (w 0xc10580470cf2 0x15e02b87e0808f 0x17633c812515c5 0x2dc17d8a590235) (w 0x204202fc7bd05ea 0x2fc06e80cd0086 0x36401840438006 0x19e2030c0030e76)))) (q (q (q (w 0xc06c8a850e2e 0x340a5824880cb 0x140dd40758006 0x286006877e811f) (w 0x922053c003048d 0xc07340a98006 0x2b600180cc8157 0x89a057c00301b9)) (q (w 0xc11b40b18006 0x2e60018238816f 0x8f205dc00302b9 0xc14440bf8006) (w 0x30e001883c8183 0x17ea063c0030931 0xc32340c98006 0x33600186548197))) (q (q (w 0x2f2069c0030359 0xc36540bd8006 0x36e00186e281af 0x2e2a06ec0030de1) (w 0xc37a40e58006 0x3b6001871481cf 0x1cb207bc0031791 0xc39d40fd8006)) (q (w 0x426001875a8203 0x1eca08ec0031091 0xc10e41258006 0x50e00182b48283) (w 0x8fa0a4c0030cd5 0xc06a414b8006 0x536001839881ab 0x1eda0a7c0030d31)))))) (q (q (q (q (q (w 0xc12c41538006 0xd6001803482af 0x3620acc0030451 0xc07040d98006) (w 0x576001845681c3 0x9fa0afc0030e2d 0xc02541698006 0x5c600183ee8097)) (q (w 0xa120aac00302a9 0xc0fe41778006 0x5ee001820a82f3 0x10120b3c00302cd) (w 0xc037417f8006 0x606001872e80df 0x3420a8c00302a1 0xc07140d18006))) (q (q (w 0xe001817281c7 0x5ec196842b0029 0x1b320b9c1550022 0x52c0aa80110202) (w 0x61e0ac8b448307 0x140c180590f21 0x162c01a41838142 0x6bc3ea87d10327)) (q (w 0x28400281830f42 0x1e8c02c815a8307 0x21f435841958096 0x9a056c0f9015a) (w 0x9e06c81030de6 0x934159802510dd 0x62c0cc80230c2a 0x9c03380a5031a)))) (q (q (q (w 0x22dc21680d90206 0x268c1f3402382da 0x18f44108611033a 0x15c4110804d0866) (w 0x9341298467037a 0x27742a0853f0986 0x10b432485a905da 0x75a012c16d0076)) (q (w 0x84c23385710442 0x5b44ee824d0486 0x1e7c00f404d8b52 0x7e29186fb17be) (w 0x10c26381710999 0x7c21a8355170e 0x117c2a08b3708ce 0x6bc2d487e112de))) (q (q (w 0xd140b987d10ed6 0x1304089849d07f6 0x440aa87c30f42 0x60c050800500da) (w 0xec02687d4803f 0x10e3e1800d093a 0x87c36680650d55 0x1e42026c1590096)) (q (w 0x56460d804d123e 0x60c00f80430fa2 0xa6a00fc0a10226 0x1f844b7827104f2) (w 0x4f405340438c6a 0x81c0b2826d0312 0x1d2026c0430c6a 0x14419280470ba6))))) (q (q (q (q (w 0x152023c1550022 0x3644688a410272 0x3043558051821a 0x1e44033c6cd08a2) (w 0x1eec05087a1000a 0x440a84075803e 0x3ac50440a5801a 0x2bc0528273009a)) (q (w 0x119c22f8055003a 0x1d40a585a90fc2 0x6bc3c88595037e 0xdc3e8803b000a) (w 0x7c3d087c30f76 0x76089800d0142 0x16a45d084671231 0x15ec55280a6803f))) (q (q (w 0x1b0a026c00d0aee 0x1d60aa80110202 0xfec3b081950799 0x25ec095825e8143) (w 0x5940e580d281f3 0x26f2086c18d031e 0x15a43fd85dd01ee 0x39209cc0c10b4e)) (q (w 0x4ac408824f0446 0x17a42f5853b151e 0x434034806b0272 0x2f4c107814b01f2) (w 0x1e6c01b86070f3a 0x742f180a10352 0x1d400687750226 0x442034c6c30296)))) (q (q (q (w 0x1f843b086fb026a 0x14cc29e89f7057a 0x1a4573896f0f36 0x343ba801d0226) (w 0x11a034c4150f3a 0xe400e4047837e 0x178c0238075802e 0x2a2023c0690296)) (q (w 0xaf4363826d01b2 0x440aa801d15ce 0x6fc05240a1808e 0x178c02385c10142) (w 0x50c3b6404780d2 0x2a638f87d68143 0x1af45ec80510d39 0x178c0df8bd304da))) (q (q (w 0x436023801d00d2 0x1a7c35f8cc500a1 0xf8403b81208273 0x71c1d183131116) (w 0x50e29e853b01a6 0x5465d0812b0bd9 0x5ac03581430271 0x34c0e58189031e)) (q (w 0x9b407c81510a7a 0x44c0068bd301be 0x7410780690bc6 0x1d40a5810d008e) (w 0xe8429d8af680eb 0x5944dc82b881bf 0x4e65478810821b 0x1fec12981bd1895)))))))) (q (q (q (q (q (q (w 0x442078c13301e2 0x1bec15d8c4f0a36 0x141429e845f17a6 0x165c4b786030fc2) (w 0x170403485e30226 0x4ce00e8075008e 0x4cc3de804b0ec9 0x7403a85a90fea)) (q (w 0xdc0df876c8097 0x4cc03485e30096 0x32437b884a8097 0xc4043803301a2) (w 0x87c0ab810b150a 0xc3c2e080d902b2 0x1fd43de86c70096 0x7403a85a9008e))) (q (q (w 0x18a018c0690266 0x117c232848d062a 0xce2d4896f0fc2 0x1ab444f87df07d5) (w 0x1b3c2e085e30c06 0x1a40998031006e 0xacc376403180ea 0x194c078800100d6)) (q (w 0x11b423285050cba 0x1a3a000c7e112de 0x11e006875d00de 0xc4023800500d9) (w 0x12e04788a2808f 0x18e0068031068d 0x1fcc19884b5014d 0xed404180d91722)))) (q (q (q (w 0x5440be868f0a66 0x1d62728837001a 0x1d4069816312c9 0x1514136878d01f2) (w 0x2f4c086875f001a 0x11c0d4878b041e 0x1a40318005003a 0xf0430640758062)) (q (w 0x17242898b83096e 0x134462d82710136 0x139403a85a912de 0x4345e9878b0936) (w 0x1e343af820f0352 0x740898063000a 0x1a5a023c0470062 0xa742a28ae7014a))) (q (q (w 0x11c187801d001a 0x34451803100da 0x3f406340638062 0x554031825b0356) (w 0x18e023830f001a 0x1ac18980f70189 0xe8c25d813d031e 0x11440938b0d05ae)) (q (w 0xc3c006868f01b2 0x5ac41b826d041e 0x126c06f8bd302c6 0x1d600681a90d2e) (w 0x1ac11181cb028d 0x634126818913d6 0x63c0358142810f 0x1364026813d0137))))) (q (q (q (q (w 0x1d45d0825f0a66 0x126c136830f0226 0x58c03481a90d2e 0x4345e9808702d6) (w 0x18c023801d041e 0x13600680310a8a 0x48432e811701e1 0xe8c34d87310836)) (q (w 0x16040588b0d0cf2 0x12740b480a70146 0x37c0d4878d0226 0x5240458a4111a2) (w 0x151422881230d42 0x83c06c8bd304da 0x1dcc0238063003a 0x3401880690d1e))) (q (q (w 0x3dc09c85ea80eb 0x63c5c8806b0b4e 0x1a3c03a813d0962 0x5ac13680df0226) (w 0x83c0868bd3010e 0x15140318047003a 0x1dcc3c68069009a 0x26a026c00d0062)) (q (w 0x13409e8ba104be 0x21c0b5811300ea 0x74107810d17a6 0xc43b9878d00c6) (w 0x2026c047001a 0x1dcc0d4804d026a 0xc4089800d093a 0x6023801d00c6)))) (q (q (q (w 0xa743bd80710a89 0xc4006849d000a 0x11e023801d00c6 0x3402380050f01) (w 0x6a40db40018002 0x18c00080370a8a 0xc6006801d0062 0x9b406c8a8501a1)) (q (w 0x1fd40ac8bd30d8e 0x18c00085a9006e 0x1e02000c031003a 0x6fc0b94031836a) (w 0x1b4006803b00f6 0x1360ad87a2808f 0x1db43ec805302e5 0x4026806d008e))) (q (q (w 0x1e4c01d8796808f 0x18e002803080a7 0x11e023800d0002 0x440aa81010129) (w 0x59c00a40698002 0x25406c8181150a 0x440bd8069014a 0x11c187800102aa)) (q (w 0x60404e8104802b 0x11e367801101b2 0xc400280150f26 0x192200ac001001a) (w 0x341a284150b3e 0x400a81ab04b6 0x136098804c802b 0x1b4c06c80ad0a9d)))))) (q (q (q (q (w 0x6fc094816d116e 0x34000803b00f6 0x2d41434069802a 0x10415084bd0b06) (w 0x19e405780bb0596 0xde401e842b1756 0x1a43ec876d00be 0x1fa01ec0150002)) (q (w 0x180a020c3af08a2 0x1041f580510182 0x1b4c35880230f82 0xc4089803b0047) (w 0x5401e800d0002 0x4b40bb809680bf 0xeb403c802711d6 0x364005816f0d5a))) (q (q (w 0x11dc06c8bc10cf2 0xc3c26082dd06f2 0x1f6400a804d0d9e 0x2dc028400b8002) (w 0x122c2c483b900ca 0xb408d83af07a2 0x241bc8593023e 0x126c37b847700aa)) (q (w 0x1ef4367847700aa 0xc3c02f87d90016 0x54000804d007a 0x18c006800100a6) (w 0x1a8a004c00d0002 0x7400486c302ae 0x1b4c0ab86b08017 0xd40048001003a)))) (q (w 0x2e004800b0b1e 0x401b850b0f81 0x2c004859703be 0x2420a8193002a) (w 0x18016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,140204712927389),(2,712789),(3,1139536065151549513),(7,119860929085644),(8,1515560),(9,9335043396577402855492),(11,15436054630),(12,14430052536),(13,17114521721),(15,314474552710784191922589614102),(16,38085775512844284239347753),(17,42208019460890786669310911968828735529),(18,529902414494813343615937953833),(19,86321730306193),(20,20937876514619370079811448692768342057),(21,139649050722388),(22,631424986422679044703336316969),(23,123709488275657),(24,136353669955668),(25,77379554062195316216053818),(27,2040039),(28,118206023737447),(29,17114497145),(31,68010121093075026693513257),(32,74961702846353903815999609),(33,38388006963244342912237614),(34,1040449725517078623),(35,136353871233064),(36,55529901105197),(37,117661972234325),(38,16644833406),(39,136903627710504),(40,69823768108488132276756625),(41,1117010369560166486),(43,968343747262472233),(44,118206023655465),(45,101165137281064),(46,9076766473647195046020),(48,139100570230930),(50,101165607043217),(51,1139537714418999408),(55,13490167848),(57,8043685736430026506385),(59,8523587675),(61,900789202827526216),(62,9195003944),(64,9731907624),(66,1040455223410761768),(68,314474552821464660763698806844),(71,16711860309),(72,119860794826897),(73,139102516093015),(74,85770363674710),(76,110513267834920),(79,9335016381576574042184),(80,123708480880712),(83,103366039732372),(84,16912449656),(85,14295474325),(86,1144032516342177918),(87,1220741),(92,12416606373),(94,14429667475),(95,12685090981),(96,16980091037),(97,1220692),(99,16712122600),(101,6936804489577739493444),(102,68916889244808477935108253),(103,9150584977883774517320),(105,4575269945379467411500),(106,117110606168211),(107,117110337847460),(108,1286293),(109,118211795820677),(110,14765711573),(112,1745045),(113,990895284061184133),(114,11546080100356),(115,136904768659620),(116,136905708085288),(118,14429913235),(119,1139540462862303411),(121,1143983582907146327),(124,8523325499),(127,68010268689594547875405981),(128,139100570288285),(132,139100570230931),(134,69826572050473),(135,123709353820317),(136,15053115179580162408514),(137,67),(138,121508518396059),(140,123709488275613),(142,139647976980564),(143,9408970008107035582668),(146,16712007895),(151,76473782453557428969046052),(152,1835095),(155,968343197238067272),(157,7858979576872180686908),(160,117110606332082),(164,1139534411320164492),(165,2064508),(166,123709353992393),(167,139103322169557),(168,1040494),(169,15101288661),(172,2039993),(173,123153759019094),(174,6788964831207721967689),(175,12349218949),(176,1026915284114505769),(179,128105453789224),(186,9408879932815282159817),(187,779209057332527249),(188,138001327259796),(190,14363033744),(191,103366442131496),(192,12349317256),(194,1148557008503054549),(195,139104932864215),(200,97318322954281),(201,17114800353),(210,1026889992394014806),(212,69826572509225),(213,16711622696),(215,69277353640022),(216,117661972283513),(220,563017030543646797),(239,14362280022),(244,139096342003799),(245,4686036006255144509462),(262,1117010915222388856),(271,136903627702419),(281,118207634620548),(296,3355779079),(309,1013431975708008605),(359,4685981957011764953124),(362,1026937276964864197),(371,1148541615004664012),(377,1013431975707648145),(378,1148544913002586313),(380,882795697455374469),(386,16711942231),(389,69825901404207),(401,136904835670056),(404,4685801187111571103467229456957588),(412,1049465172316979241),(415,1117020816129425449),(425,51132458672198),(433,80273543839784),(437,8560302679977648242821),(442,101165137272872),(444,140202833797267),(458,101165002956840),(471,123709890871453),(513,1040471),(515,1040491),(522,1835222),(554,121510330744989),(596,8301958181607116439685),(601,1013431976244936861),(640,1035913684726030449),(645,6912925737),(702,116556286443604),(748,1153045208188821564),(784,123709689569481),(793,1040453574143418566),(794,38388006963244342912237628),(804,139652339761278),(812,37480611536681379444654146),(825,118210990080135),(828,9798992004),(835,454914145604149284),(839,14363033756),(893,1842040974185308206),(1008,8523849822),(1020,8117549263472565567628),(1021,1007638),(1022,8523595798),(1023,6308945942),(1034,1148536116775346377),(1040,38388006922695451175501868),(1086,110510986133649),(1108,69827377856604),(1109,21104030014093089727837533786511720492),(1115,1237030),(1128,990895282651799685),(1141,936835043887792261),(1156,118211795779732),(1159,7584178217),(1194,463918596079820822),(1197,14362534021),(1207,8523849838),(1237,1148554808405721172),(1248,968383331761438792),(1254,8389361723),(1264,68726255427661),(1267,59380540940324),(1271,59380540940356),(1292,1466455),(1295,8412674679794329354372),(1306,4706088549381926692653258597531780),(1311,564564738657337360201624387716),(1330,140204444491960),(1402,139102651064477),(1407,127008023060627),(1408,120960709206173),(1428,8301958157414907936913),(1455,8744783632612264747156),(1474,1144032512986611838),(1482,68727664771117),(1483,32039965719555534293139522),(1486,1040455223679312073),(1493,1117003218305491064),(1504,122060220301447),(1513,7583793193),(1514,139103523545188),(1527,9408956494009484279928),(1548,55531914371117),(1568,563005484866117705),(1659,6912925769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x352004c1b10095 0x4540d9826502c2 0x2e00080dd017a 0x11543cd83010c65) (w 0x117c28f86c31042 0x1f8445489cd172a 0x1e6406e84310b52 0x2bd4361400d8002)) (q (w 0x44c3c3800d0296 0x88400f400d8eea 0x2784095824f03d6 0x4ba00ac7e11882) (w 0x32c0bc813d0862 0x1b0c06c80c10202 0xb7c207401d8296 0x29c1a9857b0b0e))) (q (q (w 0x117c23681610cb2 0x234409385eb0116 0x36421880770026 0x392009c0010182) (w 0x15c41e1814504a2 0x4c1f083e90d0e 0xac4351879d0d86 0x4e000814b0f32)) (q (w 0x5dc039819111d5 0x21f457f80910cf2 0x6200fc0d90ce6 0xac400e40358022) (w 0x1e6401a876102ba 0x1ff200ec0010022 0x7c07583d1008a 0x22aa00fc0d910fa)))) (q (q (q (w 0x4c024851513c2 0x14ec00f87610562 0x1a8c07c81510d86 0x6a43cd8bd30f32) (w 0x44c203801d0002 0x363c387a1001a 0x19e4009c0af0215 0x5b445b8412803b)) (q (w 0x56400c8338803f 0x1f4201ac037024a 0x287a01ec14b03d2 0x4c400640458b0e) (w 0x15600087ae801b 0xbc07081530651 0x1e42017c0010796 0x1bec044405f829e))) (q (q (w 0x14143f084650222 0x25bc29f81b912de 0xf64031c1130616 0x4408740698b52) (w 0x1b1c01786c080d7 0x34035806900db 0x3402a805f0296 0x1542d4806280d3)) (q (w 0x2ac10c80a680c7 0x624036824d027a 0x10c14a826d02ca 0x25bc28280630c6a) (w 0x3402f814b00d2 0x182021c3d90226 0x186008805f8212 0x1eea031c14b0d9a))))) (q (q (q (q (w 0x18c006805900ce 0xd8a02cc7910296 0x18e0c08bc101da 0x19e00886bf0186) (w 0x18e00880d900c5 0x15403380150d79 0x1bc3f0845f00c6 0x10c08987910d9a)) (q (w 0x4ac0f5401580b2 0x16402b80638fc2 0x18a02bc01500aa 0x5402c8113004a) (w 0x10c02b877300aa 0x59c0c086cc802b 0x960088047024a 0x401280350fa1))) (q (q (w 0x10e06c8104804b 0x5600a802503bd 0x582012c0e10215 0x11e07180a703b6) (w 0x15600080ab024e 0x15200ac4030029 0x1a02ac0cd0b0e 0x38404c40078002)) (q (w 0x2d7c077804680af 0x30400880d90292 0x40a5800d08a2 0x1660d48014808f) (w 0x11e0a5804700bd 0xaac02480f901a5 0x214195810d17a6 0x5c4e08083076a)))) (q (q (q (w 0x1b0436480390d22 0x5400680470d8a 0x1a9201cc001061e 0x2f5436280c100a2) (w 0x11e000800d0f12 0xb3c2b7812b049d 0x3e4069813f1832 0x544086850517a6)) (q (w 0x16400b8047002a 0x1d7a00bc14b0226 0x8cc1ba4047800e 0x18434880ed02be) (w 0x5c0068011008e 0x3200bc0390296 0x9c401940398bb2 0x3408980150072))) (q (q (w 0x5c2f185c10c06 0x77c0ac8018802f 0x5200cc0170b2e 0xce40b381810a02) (w 0x5640a581250032 0x165c0ef8037030e 0x36000800d002e 0x16c10680af0729)) (q (w 0x100c006401581da 0x41358a3e801b 0x66006804c802f 0x440a0817f0089) (w 0x43c04a40338002 0x1f45c24039801a 0x10e04a81810086 0x56c01c803b00a6)))))) (q (q (q (q (q (w 0x1e4a01cc00d0022 0x560088039002a 0x132022c4551601 0x140188011021e) (w 0x15a023c00d002a 0x33dc35e40498022 0x1401880470092 0x1e5a023c00d002a)) (q (w 0x10e00680110086 0xc40158a1901ad 0x10c002800d0022 0x10c024803a8087) (w 0x172c28f8b968093 0x1fec23484630b9a 0x1b2413680f50ffe 0x13403580330d8a))) (q (q (w 0x52c1ec811301c2 0x10c01d80390126 0xce00680010092 0x42a01cc8150089) (w 0x4407086ad0102 0xfec00440118066 0xcc008857d002a 0x39a004c00d008e)) (q (w 0x4600683d90056 0x6ac00ac21f00b5 0x2e12015c009009e 0x4940b3802b0026) (w 0x240d5859703be 0x4740834013801a 0x240d5808f001a 0x42a015c01307f6)))) (q (q (q (w 0x3400481ab023a 0xc8c4ad8a348067 0xcc1ec89550ee2 0xdc3e0802b01d6) (w 0x400983fb0012 0x44324402b801a 0x4c1fd802b02ce 0x4e00680090356)) (q (w 0x165c0ef804f0029 0x299418280090356 0x5600480130356 0x9600481ab0049) (w 0x2400981ab1355 0x3ec00e4025804a 0x162c07481ab043e 0x23c00a80090026))) (q (q (w 0x168a00ac009004a 0x4c2c5801502ce 0x1f52004c0090356 0x2c02e4013801a) (w 0x241e5803901b6 0x188417384b28017 0x1dac00ac153029a 0x1dfc00987a10d9a)) (q (w 0x7600687a68027 0x96004800100a9 0xae06380370671 0x1e440d785930fa2) (w 0x3400480010faa 0x340c980308067 0x64c01f803c8073 0xc3c3ea803302a6))))) (q (q (q (q (w 0x1672019c009001a 0xdc2c585ff0672 0x1dfa01ec0090002 0x4e3d080130066) (w 0xce00685970099 0x1db2005c5930015 0x2c00480010056 0x7401984150b26)) (q (w 0x84079400b8eea 0x4dc00987cd0f2e 0x1b0200ec009001a 0x40c2402b802a) (w 0x3401080088067 0xcc0a5802b121e 0x2c09b80130012 0xa200ec00d003a))) (q (q (w 0x3840a5813b04f2 0x1d8c3b3807b013e 0x44c0098137003a 0x76000800d0012) (w 0x1f640ac810f0da5 0x543674021801a 0x7405080210326 0xe43c240158016)) (q (w 0x340058015003b 0x40d287b08017 0x162c0634015801a 0xdc19c80110043) (w 0x24005830f0032 0x843c240298002 0xa401880370672 0x4004800b061e)))) (q (q (q (w 0x53c0034021801a 0x27bc3e040078296 0x1e5c484802f0556 0x3400a8031023a) (w 0x1b0422580248053 0x6c070813b04da 0x1e4c08c86ce8037 0x5428a80290036)) (q (w 0x840188007061e 0x4e00680130016 0xc40038153007d 0x24009800b0042) (w 0xf40084007801a 0x400480370672 0x84005830f003a 0xf64003c00d000e))) (q (q (w 0x19cc46886788017 0x9b406c80ad0082 0x1f545e986b1012a 0x1f64002805300f6) (w 0x2c0038009001a 0x1402987590046 0x1c004800d0fb2 0x3a002c0190016)) (q (w 0xbec5ce82f50952 0x3fc1b5400f82ea 0x164c00f83d10d9e 0x2c004803b08ee) (w 0x19e400787bd067e 0x11dc1bc80cf1756 0x4004803b0eda 0x3e00280190016))))))) (q (q (q (w 0xeba008c50b0011 0x2c245801705ee 0x2ca405987f88027 0x2fbc239808d089e) (w 0x20c081895b0026 0x443de817d076a 0x2c06c803b00a6 0x1db4005868f001a)) (q (w 0x14007800b0076 0x47c016400d8032 0x279c07187bd075e 0xbe409e80b9017e) (w 0x9c5e082d5041a 0xde406c806505e6 0xc054851508ee 0x2401d87b10fa2))) (q (q (w 0xc3c356800b0002 0x64006800b0076 0x1401d86cf000a 0xec02540038016) (w 0xc00280070016 0x400480350007 0x404780028003 0xe)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h15 h16 h27 h28 h32 h44 h52 h58 h59 h64 h76 h79 h91 h108 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751832 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3302⟩,⟨(R u76 Z184 76),Z1533,Z2463,Z3820⟩,⟨(R (R u76 Z612 76) u80 80),Z1808,Z2700,Z4024⟩,⟨(R Z988 u91 91),(R u37 Z1972 37),(R u121 Z2941 121),Z4121⟩⟩,⟨⟨(R u1 Z38 1),(R u57 (R u27 Z1248 27) 57),(R u37 Z2290 37),Z3412⟩,⟨(R Z404 u80 80),(R u37 (R u1 Z1678 1) 37),Z2548,(R Z3908 u8 8)⟩,⟨(R Z719 u80 80),Z1848,Z2771,Z4042⟩,⟨Z1038,Z2017,(R (R Z3101 u108 108) u122 122),(R (R Z4137 u48 48) u120 120)⟩⟩,⟨⟨Z87,(R Z1336 u122 122),Z2361,Z3524⟩,⟨Z469,Z1749,Z2594,(R Z3951 u14 14)⟩,⟨Z897,(R u101 Z1892 101),Z2824,Z4087⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2070 57),Z3158,Z4153⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1470 u31 31) u157 157),Z2394,Z3668⟩,⟨(R u76 Z501 76),Z1770,Z2646,Z3996⟩,⟨Z932,(R u101 Z1933 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4105 u48 48)⟩,⟨(R u85 Z1112 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3210 u122 122),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1191 32),(R (R Z2196 u59 59) u171 171),(R (R Z3316 u96 96) u120 120)⟩,⟨Z284,Z1545,(R Z2482 u108 108),Z3825⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z1813,(R u37 (R u21 Z2720 21) 37),Z4028⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1985 101),(R (R u121 Z2945 121) u122 122),Z4125⟩⟩,⟨⟨(R u1 Z45 1),(R Z1282 u91 91),(R u101 Z2316 101),Z3489⟩,⟨(R u1 Z414 1),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3913 u8 8)⟩,⟨(R u16 (R u15 Z725 15) 16),(R Z1865 u108 108),Z2796,(R Z4046 u120 120)⟩,⟨(R u21 Z1044 21),Z2042,(R u57 Z3106 57),Z4141⟩⟩,⟨⟨(R u1 Z92 1),(R Z1340 u122 122),Z2367,Z3602⟩,⟨(R (R Z482 u12 12) u14 14),Z1753,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3955 u14 14)⟩,⟨Z903,(R u101 Z1898 101),Z2849,Z4091⟩,⟨(R u21 Z1080 21),Z2086,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4158⟩⟩,⟨⟨Z151,(R u85 Z1490 85),(R u15 Z2400 15),Z3703⟩,⟨Z505,Z1775,Z2681,Z4004⟩,⟨Z943,(R u101 Z1938 101),(R u57 Z2924 57),Z4109⟩,⟨(R u21 Z1141 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1205 u8 8),(R Z2218 u108 108),Z3321⟩,⟨(R Z296 u69 69),(R Z1550 u96 96),(R (R Z2486 u80 80) u108 108),(R (R Z3896 u8 8) u14 14)⟩,⟨(R (R Z665 u69 69) u79 79),Z1819,(R u101 (R u85 Z2746 85) 101),Z4032⟩,⟨Z1019,(R u101 Z1995 101),(R u121 Z3036 121),(R Z4129 u120 120)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2329,Z3500⟩,⟨(R u65 Z440 65),Z1726,Z2580,(R Z3917 u8 8)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1870 u108 108),(R Z2803 u120 120),Z4079⟩,⟨(R u85 Z1061 85),Z2050,(R u57 Z3118 57),Z4145⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2371,Z3644⟩,⟨Z491,Z1757,Z2625,(R Z3959 u14 14)⟩,⟨Z920,(R u37 Z1906 37),(R Z2855 u120 120),(R Z4096 u120 120)⟩,⟨(R u85 Z1103 85),(R u121 Z2102 121),Z3198,(R Z4162 u120 120)⟩⟩,⟨⟨(R u76 Z172 76),(R u32 Z1504 32),Z2409,Z3749⟩,⟨(R u27 (R u15 Z529 15) 27),Z1788,Z2688,Z4012⟩,⟨(R u27 Z954 27),Z1957,(R u57 Z2928 57),Z4113⟩,⟨(R u85 Z1157 85),(R (R Z2164 u108 108) u122 122),Z3259,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1235,Z2222,Z3328⟩,⟨(R (R Z352 u69 69) u79 79),Z1659,Z2511,(R Z3904 u8 8)⟩,⟨Z702,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2766,Z4038⟩,⟨Z1031,(R u101 Z1999 101),Z3087,(R Z4133 u48 48)⟩⟩,⟨⟨(R u65 Z68 65),Z1316,(R (R Z2353 u14 14) u48 48),Z3517⟩,⟨(R u65 Z449 65),Z1730,(R Z2589 u122 122),(R Z3947 u14 14)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),Z2813,Z4083⟩,⟨(R u85 Z1066 85),(R Z2060 u120 120),(R u121 Z3138 121),Z4149⟩⟩,⟨⟨(R u65 Z125 65),(R u76 Z1436 76),Z2375,Z3661⟩,⟨(R u76 Z497 76),Z1761,Z2642,Z3989⟩,⟨Z927,(R u37 Z1911 37),Z2863,Z4101⟩,⟨(R u85 Z1107 85),Z2117,(R Z3205 u122 122),Z4166⟩⟩,⟨⟨(R u76 Z178 76),(R u32 Z1515 32),Z2416,Z3773⟩,⟨(R u76 Z542 76),Z1798,(R Z2695 u120 120),Z4020⟩,⟨Z969,(R u37 Z1961 37),(R u121 Z2937 121),Z4117⟩,⟨(R u85 Z1167 85),(R (R Z2169 u108 108) u122 122),Z3263,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1180,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3312 u96 96) u120 120)⟩,⟨(R u76 Z185 76),Z1536,Z2464,Z3821⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1809,(R u37 (R u21 Z2710 21) 37),(R Z4025 u48 48)⟩,⟨Z989,(R u37 Z1973 37),(R u121 Z2942 121),Z4122⟩⟩,⟨⟨(R u1 Z39 1),(R u57 (R u27 Z1251 27) 57),(R u101 Z2304 101),Z3415⟩,⟨(R Z405 u80 80),(R u101 (R u65 Z1692 65) 101),Z2551,(R (R Z3909 u8 8) u48 48)⟩,⟨(R Z720 u80 80),Z1856,Z2776,Z4043⟩,⟨Z1039,Z2023,(R (R Z3102 u108 108) u122 122),(R Z4138 u48 48)⟩⟩,⟨⟨Z88,(R Z1337 u122 122),Z2362,Z3525⟩,⟨Z479,Z1750,Z2606,(R (R Z3952 u14 14) u48 48)⟩,⟨Z898,(R u101 Z1894 101),Z2829,Z4088⟩,⟨Z1076,(R u57 Z2074 57),Z3166,(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),(R u15 Z2395 15),Z3670⟩,⟨Z502,Z1771,Z2675,Z3998⟩,⟨Z936,(R u101 Z1934 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4106⟩,⟨Z1129,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3211,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1193 32),Z2207,Z3317⟩,⟨Z287,Z1546,(R (R Z2483 u80 80) u108 108),Z3854⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z1814,(R u101 (R u85 Z2736 85) 101),Z4029⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1986 101),(R u121 Z3026 121),Z4126⟩⟩,⟨⟨(R Z61 u130 130),Z1288,(R u101 Z2317 101),Z3491⟩,⟨(R u1 Z415 1),Z1712,(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3914 u8 8) u120 120)⟩,⟨(R u16 (R u15 Z731 15) 16),(R Z1866 u108 108),Z2797,Z4047⟩,⟨(R u21 Z1046 21),Z2044,(R u57 Z3111 57),Z4142⟩⟩,⟨⟨(R u1 Z102 1),(R u27 Z1355 27),Z2368,Z3613⟩,⟨(R u76 Z486 76),Z1754,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3956 u14 14)⟩,⟨Z904,(R u101 Z1901 101),Z2850,Z4092⟩,⟨(R u21 Z1081 21),(R u121 Z2093 121),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4159⟩⟩,⟨⟨Z157,(R u85 Z1493 85),(R u15 Z2401 15),Z3742⟩,⟨Z512,Z1782,Z2682,Z4007⟩,⟨(R u27 Z944 27),(R u101 Z1939 101),(R u57 Z2925 57),(R Z4110 u120 120)⟩,⟨(R u21 Z1142 21),Z2148,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1214,(R Z2219 u108 108),Z3322⟩,⟨(R Z298 u69 69),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z2487 u80 80) u108 108),(R Z3899 u8 8)⟩,⟨(R (R Z666 u69 69) u79 79),Z1831,Z2753,Z4033⟩,⟨Z1020,(R u101 Z1996 101),(R u121 Z3037 121),Z4130⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2335,Z3501⟩,⟨(R u65 Z443 65),Z1727,Z2583,(R Z3942 u14 14)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),Z2806,Z4080⟩,⟨(R u85 Z1062 85),Z2052,(R u57 Z3124 57),Z4146⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2372,Z3645⟩,⟨Z492,Z1758,Z2626,(R Z3960 u14 14)⟩,⟨Z923,(R u37 Z1907 37),(R Z2856 u120 120),Z4098⟩,⟨(R u85 Z1104 85),(R u121 Z2106 121),Z3199,(R Z4163 u120 120)⟩⟩,⟨⟨Z174,Z1507,Z2411,Z3752⟩,⟨(R u15 Z530 15),Z1791,Z2689,Z4014⟩,⟨(R u27 Z956 27),Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4114⟩,⟨(R u85 Z1158 85),(R (R Z2166 u108 108) u122 122),Z3260,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 (R u27 Z1239 27) 57),Z2276,Z3351⟩,⟨(R Z400 u80 80),(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),(R Z3905 u8 8)⟩,⟨Z705,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2767,Z4039⟩,⟨Z1033,(R u101 Z2000 101),Z3096,(R Z4134 u48 48)⟩⟩,⟨⟨(R u65 Z69 65),Z1319,Z2356,Z3519⟩,⟨(R u65 Z450 65),Z1732,(R Z2591 u122 122),(R Z3948 u14 14)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),Z2814,Z4084⟩,⟨(R u85 Z1068 85),(R Z2061 u120 120),(R u121 Z3143 121),(R Z4150 u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u76 Z1440 76),Z2379,Z3663⟩,⟨(R u76 Z498 76),Z1762,Z2643,Z3991⟩,⟨Z928,(R u37 Z1913 37),Z2869,Z4102⟩,⟨(R u85 Z1108 85),Z2122,(R Z3206 u122 122),Z4167⟩⟩,⟨⟨Z180,Z1518,Z2420,Z3810⟩,⟨(R u76 Z547 76),Z1799,(R Z2696 u120 120),Z4021⟩,⟨Z972,(R u37 Z1969 37),(R u121 Z2938 121),Z4118⟩,⟨(R u85 Z1168 85),Z2170,Z3291,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3314 u96 96) u120 120)⟩,⟨(R u76 Z187 76),Z1543,Z2469,Z3823⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z1810,(R u37 (R u21 Z2716 21) 37),Z4026⟩,⟨Z990,(R u37 Z1974 37),(R u121 Z2943 121),Z4123⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1268 121),(R u101 Z2310 101),Z3418⟩,⟨Z406,(R u101 (R u65 Z1698 65) 101),Z2560,(R Z3910 u8 8)⟩,⟨(R Z721 u80 80),Z1857,Z2777,Z4044⟩,⟨Z1040,(R (R Z2033 u8 8) u48 48),(R (R Z3104 u108 108) u122 122),(R Z4139 u48 48)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1338 u122 122),Z2365,Z3545⟩,⟨(R (R Z480 u12 12) u14 14),Z1751,Z2610,(R Z3953 u14 14)⟩,⟨Z899,(R u101 Z1895 101),Z2830,Z4089⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),Z3168,(R Z4155 u120 120)⟩⟩,⟨⟨Z139,(R u85 Z1481 85),(R u15 Z2398 15),Z3689⟩,⟨Z503,Z1773,Z2676,(R Z4000 u48 48)⟩,⟨(R u27 Z941 27),(R u101 Z1936 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4107⟩,⟨(R u21 Z1130 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3225,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1197 32),Z2214,Z3318⟩,⟨Z288,(R Z1547 u96 96),(R (R Z2484 u80 80) u108 108),Z3866⟩,⟨Z651,Z1817,(R u101 (R u85 Z2742 85) 101),(R Z4030 u120 120)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1987 101),(R u121 Z3027 121),Z4127⟩⟩,⟨⟨(R u65 Z62 65),Z1305,(R u101 Z2320 101),Z3495⟩,⟨(R u65 Z434 65),Z1723,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3915 u8 8)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1868 u108 108),Z2798,Z4048⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2046,(R u57 Z3112 57),Z4143⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2369,Z3632⟩,⟨(R u76 Z488 76),Z1755,(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3957 u14 14) u120 120)⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),Z2851,Z4094⟩,⟨(R u21 Z1083 21),(R u121 Z2096 121),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4160⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z1500,(R u15 Z2402 15),Z3746⟩,⟨(R u27 (R u15 Z524 15) 27),Z1785,Z2683,Z4008⟩,⟨(R u27 Z945 27),(R u101 Z1940 101),(R u57 Z2926 57),Z4111⟩,⟨(R (R Z1154 u31 31) u151 151),Z2152,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),(R (R Z1154 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1220,(R Z2220 u108 108),Z3325⟩,⟨Z333,(R u32 (R u16 Z1620 16) 32),Z2488,(R Z3900 u8 8)⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2764,Z4036⟩,⟨Z1026,(R u101 Z1997 101),(R u121 Z3039 121),Z4131⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2346,Z3505⟩,⟨(R u65 Z446 65),Z1728,Z2586,(R Z3943 u14 14)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1876 37),Z2811,Z4081⟩,⟨(R u85 Z1064 85),Z2055,(R u121 Z3132 121),Z4147⟩⟩,⟨⟨(R u65 Z117 65),(R u76 Z1434 76),Z2373,Z3649⟩,⟨Z495,Z1759,Z2630,Z3982⟩,⟨Z924,(R u37 Z1908 37),Z2858,Z4099⟩,⟨(R u85 Z1105 85),(R u121 Z2109 121),Z3200,(R Z4164 u120 120)⟩⟩,⟨⟨(R u76 Z175 76),(R u32 Z1511 32),Z2413,Z3756⟩,⟨(R u27 (R u15 Z531 15) 27),Z1796,Z2693,Z4016⟩,⟨Z959,(R u37 Z1959 37),(R u121 Z2935 121),(R Z4115 u48 48)⟩,⟨(R u85 Z1159 85),(R (R Z2167 u108 108) u122 122),Z3261,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1242 57),(R u37 Z2278 37),Z3352⟩,⟨(R Z401 u80 80),(R u37 (R u1 Z1672 1) 37),Z2541,(R Z3906 u8 8)⟩,⟨Z715,Z1845,Z2768,Z4040⟩,⟨Z1035,Z2009,(R (R Z3099 u108 108) u122 122),(R Z4135 u48 48)⟩⟩,⟨⟨(R u65 Z70 65),Z1325,Z2358,Z3521⟩,⟨Z455,Z1735,(R Z2592 u122 122),(R Z3949 u14 14)⟩,⟨Z883,(R u101 Z1890 101),Z2815,(R Z4085 u48 48)⟩,⟨(R u85 Z1069 85),Z2064,(R u121 Z3144 121),Z4151⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1442 u91 91) u96 96),Z2380,Z3665⟩,⟨(R u76 Z499 76),Z1763,Z2644,Z3992⟩,⟨Z929,(R u37 Z1915 37),Z2875,Z4103⟩,⟨(R u85 Z1109 85),Z2124,(R Z3207 u122 122),(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1525 u14 14),Z2425,Z3816⟩,⟨(R (R Z564 u79 79) u91 91),Z1800,(R Z2698 u120 120),Z4022⟩,⟨Z981,(R u37 Z1970 37),(R u121 Z2939 121),Z4119⟩,⟨(R u85 Z1169 85),Z2183,Z3293,(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1187 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3315 u96 96) u120 120)⟩,⟨Z190,Z1544,Z2475,Z3824⟩,⟨(R (R u76 Z615 76) u108 108),Z1811,(R u37 (R u21 Z2719 21) 37),Z4027⟩,⟨Z992,(R Z1983 u167 167),(R u121 Z2944 121),(R Z4124 u48 48)⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1271 121),(R u101 Z2311 101),Z3488⟩,⟨(R u1 Z408 1),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3911 u8 8)⟩,⟨(R Z723 u80 80),Z1860,Z2778,Z4045⟩,⟨Z1041,(R (R Z2035 u8 8) u48 48),Z3105,(R Z4140 u48 48)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1339 u122 122),Z2366,Z3547⟩,⟨(R (R Z481 u12 12) u14 14),Z1752,Z2613,(R Z3954 u14 14)⟩,⟨Z901,(R u101 Z1896 101),Z2832,Z4090⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),Z3178,Z4157⟩⟩,⟨⟨Z141,(R u85 Z1487 85),Z2399,Z3690⟩,⟨Z504,Z1774,Z2677,Z4002⟩,⟨Z942,(R u101 Z1937 101),(R u57 Z2923 57),Z4108⟩,⟨(R u21 Z1133 21),(R (R Z2142 u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1200 32),(R Z2217 u108 108),Z3319⟩,⟨Z291,(R Z1548 u96 96),(R Z2485 u80 80),Z3868⟩,⟨Z654,Z1818,(R u101 (R u85 Z2745 85) 101),Z4031⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1988 101),(R u121 Z3028 121),Z4128⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2325,Z3496⟩,⟨(R u65 Z437 65),Z1724,Z2579,(R Z3916 u8 8)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1869 u108 108),(R Z2802 u120 120),Z4049⟩,⟨(R u85 Z1060 85),Z2048,(R u57 Z3117 57),(R Z4144 u120 120)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2370,Z3635⟩,⟨(R u76 Z489 76),Z1756,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3958 u14 14)⟩,⟨Z908,Z1905,(R Z2853 u120 120),(R Z4095 u120 120)⟩,⟨(R u21 Z1085 21),(R u121 Z2100 121),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4161⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R u32 Z1501 32),(R Z2403 u48 48),Z3747⟩,⟨(R u27 Z528 27),Z1787,Z2687,(R Z4010 u120 120)⟩,⟨Z946,(R u101 Z1941 101),(R u57 Z2927 57),Z4112⟩,⟨(R u85 Z1156 85),Z2161,Z3258,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1230 u96 96) u120 120),(R Z2221 u108 108),Z3327⟩,⟨Z336,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R u57 Z2490 57),(R Z3901 u8 8)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2765,Z4037⟩,⟨Z1029,(R u101 Z1998 101),Z3052,Z4132⟩⟩,⟨⟨(R u65 Z67 65),Z1315,(R (R Z2351 u14 14) u48 48),Z3506⟩,⟨(R u65 Z447 65),Z1729,(R Z2588 u122 122),(R Z3944 u14 14)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),Z2812,Z4082⟩,⟨(R u85 Z1065 85),(R Z2058 u120 120),(R u121 Z3137 121),Z4148⟩⟩,⟨⟨(R u65 Z118 65),Z1435,Z2374,Z3651⟩,⟨(R u76 Z496 76),Z1760,Z2641,Z3984⟩,⟨Z925,(R u37 Z1910 37),Z2862,Z4100⟩,⟨(R u85 Z1106 85),Z2112,Z3204,Z4165⟩⟩,⟨⟨(R u76 Z176 76),(R u32 Z1513 32),Z2414,Z3769⟩,⟨(R u27 Z532 27),Z1797,(R Z2694 u120 120),Z4017⟩,⟨Z968,(R u37 Z1960 37),(R u121 Z2936 121),Z4116⟩,⟨(R u85 Z1166 85),(R Z2168 u122 122),Z3262,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1245 57),(R u37 Z2287 37),Z3353⟩,⟨(R Z403 u80 80),(R u37 (R u1 Z1677 1) 37),Z2547,(R Z3907 u8 8)⟩,⟨(R Z718 u80 80),Z1847,Z2770,(R Z4041 u48 48)⟩,⟨Z1036,Z2011,(R Z3100 u122 122),(R Z4136 u48 48)⟩⟩,⟨⟨(R u65 Z71 65),Z1328,Z2359,Z3522⟩,⟨Z459,Z1737,(R Z2593 u122 122),(R Z3950 u14 14)⟩,⟨Z896,(R u101 Z1891 101),Z2823,(R Z4086 u48 48)⟩,⟨(R u85 Z1073 85),(R u57 Z2067 57),Z3155,Z4152⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1452 21),Z2382,Z3666⟩,⟨(R u76 Z500 76),Z1765,Z2645,Z3994⟩,⟨Z930,(R u101 Z1932 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4104⟩,⟨(R u85 Z1111 85),Z2135,(R Z3209 u122 122),(R u85 Z1111 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1532,(R Z2434 u79 79),Z3817⟩,⟨(R u76 Z594 76),Z1801,(R Z2699 u120 120),Z4023⟩,⟨(R Z983 u91 91),(R u37 Z1971 37),(R u121 Z2940 121),(R Z4120 u120 120)⟩,⟨(R u85 Z1170 85),Z2188,Z3296,(R u85 Z1170 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
