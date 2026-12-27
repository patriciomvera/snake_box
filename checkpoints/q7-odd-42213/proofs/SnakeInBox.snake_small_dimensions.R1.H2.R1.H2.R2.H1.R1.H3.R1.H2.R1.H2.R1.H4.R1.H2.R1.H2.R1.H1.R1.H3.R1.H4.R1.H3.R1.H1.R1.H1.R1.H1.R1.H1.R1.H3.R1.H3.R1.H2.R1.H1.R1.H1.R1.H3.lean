import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2733670 : Store4 := (node (node (node (node (node (lf 57349) (lf 69823216705591) (lf 139104060407996) (lf 126459138850916)) (node (lf 117110136283283) (lf 8707854109071898083468) (lf 3408169) (lf 117110136283283)) (node (lf 56628540153895) (lf 51133398294557) (lf 3211601) (lf 56628540153895)) (node (lf 1482805) (lf 61029808136231) (lf 3375485) (lf 1482805))) (node (node (lf 2617319431) (lf 6778626117) (lf 141304291852512) (lf 2617319431)) (node (lf 14429905047) (lf 12396644407632502292496) (lf 3227955) (lf 14429905047)) (node (lf 26940786647049) (lf 139103053766813) (lf 3195229) (lf 26940786647049)) (node (lf 34638307581975) (lf 1639378441399271468) (lf 98966515908636) (lf 34638307581975))) (node (node (lf 112709673787525) (lf 6912925767) (lf 3358995) (lf 112709673787525)) (node (lf 6936696433977169445004) (lf 1531274456545656852) (lf 3277117) (lf 6936696433977169445004)) (node (lf 7315267629) (lf 12913288357932669026382) (lf 3309923) (lf 7315267629)) (node (lf 4228341811) (lf 679987) (lf 123157382692916) (lf 4228341811))) (node (node (lf 84672462880915) (lf 745549) (lf 3522841) (lf 84672462880915)) (node (lf 55528088969221) (lf 136904298930389) (lf 3227975) (lf 55528088969221)) (node (lf 7449468967) (lf 6913040483) (lf 3285391) (lf 7449468967)) (node (lf 68723570810909) (lf 3080313) (lf 126458065109076) (lf 68723570810909)))) (node (node (node (lf 9798992004) (lf 17114325179) (lf 69827243532351) (lf 139653278580836)) (node (lf 117110136283269) (lf 6375989319) (lf 3162411) (lf 117110136283269)) (node (lf 10846928735012546469894) (lf 53332555767837) (lf 3391829) (lf 10846928735012546469894)) (node (lf 1387141674136125476) (lf 1612349146650951718) (lf 3539325) (lf 1387141674136125476))) (node (node (lf 4765048839) (lf 6778560517) (lf 3227907) (lf 4765048839)) (node (lf 18790662152) (lf 5839167571) (lf 3424565) (lf 18790662152)) (node (lf 1333091880732491784) (lf 139103322218653) (lf 3211615) (lf 1333091880732491784)) (node (lf 1396149973036613654) (lf 138554371571884) (lf 125354795368476) (lf 1396149973036613654))) (node (node (lf 113809185431687) (lf 56630687883271) (lf 3277077) (lf 113809185431687)) (node (lf 999903581619568790) (lf 990910679573102740) (lf 3375425) (lf 999903581619568790)) (node (lf 7315365933) (lf 14967070935) (lf 3457381) (lf 7315365933)) (node (lf 1548349) (lf 2040023) (lf 116560447045686) (lf 1548349))) (node (node (lf 5704425491) (lf 1679437) (lf 3326235) (lf 5704425491)) (node (lf 10773132750418941878276) (lf 6376104027) (lf 3408201) (lf 10773132750418941878276)) (node (lf 3288719401) (lf 59930162274341) (lf 3359091) (lf 3288719401)) (node (lf 139100906021021) (lf 8389615707) (lf 123159664394326) (lf 139100906021021)))) (node (node (node (lf 2483200005) (lf 4228358193) (lf 1720444884831944766) (lf 139653412798566)) (node (lf 3691175943) (lf 7449731087) (lf 3309867) (lf 3691175943)) (node (lf 96218610196615) (lf 68725718556749) (lf 3539285) (lf 96218610196615)) (node (lf 103916265447573) (lf 136904835899561) (lf 3441023) (lf 103916265447573))) (node (node (lf 2751537157) (lf 125908377247941) (lf 3318163) (lf 2751537157)) (node (lf 1270064576834265106) (lf 5839151123) (lf 3408183) (lf 1270064576834265106)) (node (lf 385069) (lf 53332690034775) (lf 3318163) (lf 385069)) (node (lf 136901614297269) (lf 1648378493358686254) (lf 139648446742556) (lf 136901614297269))) (node (node (lf 6493974569610265067656) (lf 5436399625) (lf 3277079) (lf 6493974569610265067656)) (node (lf 15100813469) (lf 52232641372183) (lf 3522881) (lf 15100813469)) (node (lf 11611185293) (lf 1585320401457348688) (lf 3539303) (lf 11611185293)) (node (lf 68723570860085) (lf 2089143) (lf 126456051843126) (lf 68723570860085))) (node (node (lf 3556941829) (lf 6241755205) (lf 3227941) (lf 3556941829)) (node (lf 99517145063557) (lf 8255168603) (lf 3162443) (lf 99517145063557)) (node (lf 11215841098488869093392) (lf 1603340847750348836) (lf 3408249) (lf 11215841098488869093392)) (node (lf 139100905906333) (lf 2072701) (lf 136353804124246) (lf 139100905906333)))) (node (node (node (lf 13221601413) (lf 21475344432) (lf 141304359002337) (lf 138555109113976)) (node (lf 47832446984199) (lf 53331750412305) (lf 3244337) (lf 47832446984199)) (node (lf 1384489) (lf 105180088500219139439820828) (lf 3473751) (lf 1384489)) (node (lf 103366241058964) (lf 68726792429645) (lf 125353990062096) (lf 103366241058964))) (node (node (lf 335881) (lf 125358017388676) (lf 3449251) (lf 335881)) (node (lf 1286173) (lf 51132995510293) (lf 3522871) (lf 1286173)) (node (lf 1433773) (lf 69825498701903) (lf 3440993) (lf 1433773)) (node (lf 136351858458792) (lf 1007699) (lf 1376296) (lf 136351858458792))) (node (node (lf 5570207763) (lf 180324605132808) (lf 3408153) (lf 5570207763)) (node (lf 24741763391493) (lf 1540282755446259734) (lf 3293509) (lf 24741763391493)) (node (lf 3288719399) (lf 141302345490649) (lf 3342701) (lf 3288719399)) (node (lf 4094009373) (lf 2039929) (lf 139650191573046) (lf 4094009373))) (node (node (lf 46732801187861) (lf 15906513101) (lf 3227943) (lf 46732801187861)) (node (lf 1368103) (lf 53332555817045) (lf 3293515) (lf 1368103)) (node (lf 3557187603) (lf 127558718357668) (lf 3506553) (lf 3557187603)) (node (lf 8523341883) (lf 1711436586065559612) (lf 1835104) (lf 8523341883))))) (node (node (node (node (lf 155653) (lf 69823216672815) (lf 2089087) (lf 1867876)) (node (lf 99516339626117) (lf 5436465223) (lf 3424553) (lf 99516339626117)) (node (lf 56627600613383) (lf 68725718605853) (lf 3342673) (lf 56627600613383)) (node (lf 33538661834789) (lf 1612349146651181126) (lf 3391869) (lf 33538661834789))) (node (node (lf 4764803079) (lf 5167947781) (lf 3162371) (lf 4764803079)) (node (lf 1543675913) (lf 123709085573265) (lf 3309875) (lf 1543675913)) (node (lf 1333091880732508196) (lf 139103322218709) (lf 3244381) (lf 1333091880732508196)) (node (lf 1396149973036711974) (lf 139104127590605) (lf 100066027552796) (lf 1396149973036711974))) (node (node (lf 95118293082253) (lf 5839052807) (lf 3522835) (lf 95118293082253)) (node (lf 8117288054694580748428) (lf 120960776315076) (lf 3211583) (lf 8117288054694580748428)) (node (lf 4094009381) (lf 12913288357382577635406) (lf 3342691) (lf 4094009381)) (node (lf 94905178124558541550665754) (lf 1666398938913718322) (lf 1474612) (lf 94905178124558541550665754))) (node (node (lf 1220629) (lf 745551) (lf 3162395) (lf 1220629)) (node (lf 29140078338053) (lf 136354006221012) (lf 3260743) (lf 29140078338053)) (node (lf 7449600047) (lf 194620404039779) (lf 3309935) (lf 7449600047)) (node (lf 95509714816837451367415836) (lf 3080313) (lf 1736788) (lf 95509714816837451367415836)))) (node (node (node (lf 1409359877) (lf 12819292335) (lf 69826438225983) (lf 1884262)) (node (lf 1237015) (lf 7449731143) (lf 3195179) (lf 1237015)) (node (lf 10847144907794660253702) (lf 68725987057741) (lf 3424597) (lf 10847144907794660253702)) (node (lf 1387141674136125460) (lf 13208364209366475784230) (lf 3359103) (lf 1387141674136125460))) (node (node (lf 2751537159) (lf 55531042086981) (lf 3252619) (lf 2751537159)) (node (lf 18790645768) (lf 6107603027) (lf 3506485) (lf 18790645768)) (node (lf 128105521225897) (lf 139103053717661) (lf 3244383) (lf 128105521225897)) (node (lf 11437260579116744491030) (lf 1957999) (lf 126454307012636) (lf 11437260579116744491030))) (node (node (lf 11745239183) (lf 12027736550504854511622) (lf 3293461) (lf 11745239183)) (node (lf 999903581619568782) (lf 1761367) (lf 3408193) (lf 999903581619568782)) (node (lf 12685025453) (lf 17114587355) (lf 3359079) (lf 12685025453)) (node (lf 4094124085) (lf 2039991) (lf 117659958689846) (lf 4094124085))) (node (node (lf 1946329093) (lf 5436448837) (lf 3522845) (lf 1946329093)) (node (lf 10773348923201055662084) (lf 6241869907) (lf 3424585) (lf 10773348923201055662084)) (node (lf 3288703017) (lf 1603340847750594628) (lf 3391859) (lf 3288703017)) (node (lf 103915996946589) (lf 8389615675) (lf 125358687682646) (lf 103915996946589)))) (node (node (node (lf 4630683653) (lf 175926021685296) (lf 1720444884026638398) (lf 2031736)) (node (lf 5838659591) (lf 100949364644900102929432590) (lf 3326251) (lf 5838659591)) (node (lf 127005338443943) (lf 51132995575837) (lf 3359063) (lf 127005338443943)) (node (lf 103366442524836) (lf 136355080093864) (lf 3506559) (lf 103366442524836))) (node (node (lf 73733) (lf 117111747289221) (lf 3326211) (lf 73733)) (node (lf 10537361555) (lf 12470404365078758055954) (lf 3424567) (lf 10537361555)) (node (lf 483373) (lf 69825498701915) (lf 3342687) (lf 483373)) (node (lf 136901614280873) (lf 1648386740299874350) (lf 98967321215016) (lf 136901614280873))) (node (node (lf 7674638256168252850316) (lf 5436383241) (lf 3293463) (lf 7674638256168252850316)) (node (lf 15100813457) (lf 1540282755446358086) (lf 3547567) (lf 15100813457)) (node (lf 15906349229) (lf 193520556818524) (lf 3178861) (lf 15906349229)) (node (lf 4094074925) (lf 1892567) (lf 1490998) (lf 4094074925))) (node (node (lf 5704425477) (lf 7315497029) (lf 3309861) (lf 5704425477)) (node (lf 125906229469349) (lf 6376087579) (lf 3195211) (lf 125906229469349)) (node (lf 97318524493969) (lf 130307766132933) (lf 3424633) (lf 97318524493969)) (node (lf 1135011022429913260) (lf 68726792364093) (lf 138552827412566) (lf 1135011022429913260)))) (node (node (node (lf 11074183301) (lf 21475328048) (lf 141304358969569) (lf 139654620758136)) (node (lf 10256777044238822162438) (lf 6510223437) (lf 3309873) (lf 10256777044238822162438)) (node (lf 26940786663461) (lf 105181121531399715726917660) (lf 3490135) (lf 26940786663461)) (node (lf 846777897163456660) (lf 68726792429613) (lf 126453501706256) (lf 846777897163456660))) (node (node (lf 92918464454791) (lf 1630279) (lf 3514795) (lf 92918464454791)) (node (lf 51131384569877) (lf 1531274456545771588) (lf 3391803) (lf 51131384569877)) (node (lf 12483674284) (lf 69825364451415) (lf 3490145) (lf 12483674284)) (node (lf 4228358203) (lf 1007667) (lf 138549740404776) (lf 4228358203))) (node (node (lf 1812127763) (lf 180325276237832) (lf 3424537) (lf 1812127763)) (node (lf 55528357437477) (lf 999917878962077846) (lf 3342661) (lf 55528357437477)) (node (lf 4228259887) (lf 8302034753247350751392) (lf 3162479) (lf 4228259887)) (node (lf 8389107757) (lf 3080313) (lf 117661971955796) (lf 8389107757))) (node (node (lf 83418980840616371454885892) (lf 15906480325) (lf 3309863) (lf 83418980840616371454885892)) (node (lf 30239724216359) (lf 68725987057755) (lf 3342667) (lf 30239724216359)) (node (lf 3959873587) (lf 1062977070777794724) (lf 3539321) (lf 3959873587)) (node (lf 4228309039) (lf 1711436585126035516) (lf 136354475212896) (lf 4228309039))))) (node (node (node (node (lf 155655) (lf 11732696719070832541742) (lf 69827243663455) (lf 136354743648356)) (node (lf 117108525670533) (lf 6376005711) (lf 3457321) (lf 117108525670533)) (node (lf 56628540203047) (lf 53332555767885) (lf 3277139) (lf 56628540203047)) (node (lf 29140480991253) (lf 1612349146651181094) (lf 3416479) (lf 29140480991253))) (node (node (lf 2617434119) (lf 6778691653) (lf 3187075) (lf 2617434119)) (node (lf 18790662164) (lf 123709085556881) (lf 3375413) (lf 18790662164)) (node (lf 1333088032240467976) (lf 123709890928797) (lf 3277149) (lf 1333088032240467976)) (node (lf 1396149973036711958) (lf 139104127590573) (lf 117658213859356) (lf 1396149973036711958))) (node (node (lf 112710479126669) (lf 6912794631) (lf 3178773) (lf 112710479126669)) (node (lf 8117414157133615939732) (lf 120960776315028) (lf 3277119) (lf 8117414157133615939732)) (node (lf 3020201997) (lf 15101321431) (lf 3375461) (lf 3020201997)) (node (lf 12685107355) (lf 2089209) (lf 138550545711156) (lf 12685107355))) (node (node (lf 1946329107) (lf 181425459019852) (lf 3277083) (lf 1946329107)) (node (lf 55528894341157) (lf 136354476007638) (lf 3293511) (lf 55528894341157)) (node (lf 11745419407) (lf 1876069) (lf 3342703) (lf 11745419407)) (node (lf 103916399665309) (lf 1153058409375531192) (lf 136353669906516) (lf 103916399665309)))) (node (node (node (lf 2483101701) (lf 17114325175) (lf 1720444884832075870) (lf 136354877866086)) (node (lf 3691175955) (lf 5302181903) (lf 3244331) (lf 3691175955)) (node (lf 10847144912193109417990) (lf 53332555702301) (lf 3473749) (lf 10847144912193109417990)) (node (lf 1387137825643986964) (lf 1071984270166769830) (lf 3383707) (lf 1387137825643986964))) (node (node (lf 73735) (lf 55531042021381) (lf 3260675) (lf 73735)) (node (lf 1270064574820999186) (lf 5704933395) (lf 3522869) (lf 1270064574820999186)) (node (lf 128105521160329) (lf 139103053652125) (lf 3277151) (lf 128105521160329)) (node (lf 855785096552431766) (lf 69826438291535) (lf 1277980) (lf 855785096552431766))) (node (node (lf 13892722831) (lf 5436399685) (lf 3162391) (lf 13892722831)) (node (lf 999903581619536014) (lf 52232641470535) (lf 3440961) (lf 999903581619536014)) (node (lf 15906250925) (lf 1843297) (lf 3424615) (lf 15906250925)) (node (lf 4094124061) (lf 2089191) (lf 123157516910646) (lf 4094124061))) (node (node (lf 3557007381) (lf 6241787981) (lf 3178789) (lf 3557007381)) (node (lf 10773348927599370608644) (lf 8255152219) (lf 3457353) (lf 10773348927599370608644)) (node (lf 3288702993) (lf 1603340847750594596) (lf 3252619) (lf 3288702993)) (node (lf 139100905971885) (lf 8523833435) (lf 126458199326806) (lf 139100905971885)))) (node (node (node (lf 4630814725) (lf 175926021685296) (lf 1153061708313116862) (lf 2064508)) (node (lf 5838921751) (lf 14966989007) (lf 3178801) (lf 5838921751)) (node (lf 100616656707719) (lf 68725718556701) (lf 3408215) (lf 100616656707719)) (node (lf 103366442524820) (lf 136355080077480) (lf 3539327) (lf 103366442524820))) (node (node (lf 2751537157) (lf 125908377182341) (lf 3350935) (lf 2751537157)) (node (lf 12550643867) (lf 1744981) (lf 3473719) (lf 12550643867)) (node (lf 483375) (lf 53332690001999) (lf 3375457) (lf 483375)) (node (lf 101717040857256) (lf 140203773452463) (lf 100066832859176) (lf 101717040857256))) (node (node (lf 7674638256168252850312) (lf 180325276237892) (lf 3326231) (lf 7674638256168252850312)) (node (lf 1351717) (lf 1540282755446358038) (lf 3178821) (lf 1351717)) (node (lf 15906218125) (lf 193520556818512) (lf 3244397) (lf 15906218125)) (node (lf 4094074909) (lf 1892535) (lf 136351656640566) (lf 4094074909))) (node (node (lf 5704687637) (lf 7315628109) (lf 3326245) (lf 5704687637)) (node (lf 125905424130181) (lf 122060556427418) (lf 3244363) (lf 125905424130181)) (node (lf 3691421747) (lf 130307497435301) (lf 3449251) (lf 3691421747)) (node (lf 1564735) (lf 1711436586065690716) (lf 125359358771296) (lf 1564735)))) (node (node (node (lf 13221666949) (lf 1613893) (lf 141304224751841) (lf 13221666949)) (node (lf 12282159251) (lf 53331750395921) (lf 3326257) (lf 12282159251)) (node (lf 22542605918217) (lf 105181121517887267174711324) (lf 3539287) (lf 22542605918217)) (node (lf 1499191) (lf 68726792233005) (lf 1179664) (lf 1499191))) (node (node (lf 92918464454789) (lf 5839118407) (lf 3547567) (lf 92918464454789)) (node (lf 10478020865789331144716) (lf 1531274456545771540) (lf 3440955) (lf 10478020865789331144716)) (node (lf 3288703013) (lf 69825364418639) (lf 3514795) (lf 3288703013)) (node (lf 4094124083) (lf 811091) (lf 139649252048936) (lf 4094124083))) (node (node (lf 5570224147) (lf 180325276221448) (lf 3473689) (lf 5570224147)) (node (lf 29139809902597) (lf 123709622509781) (lf 3162439) (lf 29139809902597)) (node (lf 7449485359) (lf 9445746397716005191840) (lf 3211631) (lf 7449485359)) (node (lf 8389107741) (lf 3080313) (lf 123159530176596) (lf 8389107741))) (node (node (lf 99516339626131) (lf 13758931085) (lf 3326247) (lf 99516339626131)) (node (lf 56628003282983) (lf 53332555816989) (lf 3359055) (lf 56628003282983)) (node (lf 3691405331) (lf 1892455) (lf 3187075) (lf 3691405331)) (node (lf 8523341879) (lf 140754468831452) (lf 138553498501216) (lf 8523341879))))) (node (node (node (node (lf 141838207991812) (lf 12819325111) (lf 69827243663423) (lf 138553766936676)) (node (lf 117110136348821) (lf 7449747535) (lf 3522857) (lf 117110136348821)) (node (lf 56628540137479) (lf 68725987057749) (lf 3375445) (lf 56628540137479)) (node (lf 33538661720085) (lf 1612345298024710182) (lf 3441021) (lf 33538661720085))) (node (node (lf 4764917767) (lf 5704818693) (lf 3195139) (lf 4764917767)) (node (lf 153933104447496) (lf 114912791199888) (lf 3391797) (lf 153933104447496)) (node (lf 1333091880732508168) (lf 123709890863261) (lf 3293533) (lf 1333091880732508168)) (node (lf 1396146124410372118) (lf 130307430383788) (lf 123155772080156) (lf 1396146124410372118))) (node (node (lf 9731956871) (lf 56630687948871) (lf 3227925) (lf 9731956871)) (node (lf 8117414157133615890572) (lf 120960574849172) (lf 3350935) (lf 8117414157133615890572)) (node (lf 7315234853) (lf 17114603743) (lf 3391845) (lf 7315234853)) (node (lf 104466222637210) (lf 2040039) (lf 139650057355316) (lf 104466222637210))) (node (node (lf 3556941843) (lf 14631420108) (lf 3293467) (lf 3556941843)) (node (lf 55528894275589) (lf 136354476007636) (lf 3342663) (lf 55528894275589)) (node (lf 8781505959783715618958) (lf 55531981545509) (lf 3482023) (lf 8781505959783715618958)) (node (lf 139100906021045) (lf 8523849851) (lf 139652204838996) (lf 139100906021045)))) (node (node (node (lf 4630585349) (lf 17114325167) (lf 1720444884832075838) (lf 138553901154406)) (node (lf 5838659603) (lf 7449862223) (lf 3260715) (lf 5838659603)) (node (lf 100617059377319) (lf 68725987057693) (lf 3490133) (lf 100617059377319)) (node (lf 1387141674136010772) (lf 128108608659625) (lf 3408255) (lf 1387141674136010772))) (node (node (lf 1140924421) (lf 11953940565911115702276) (lf 3293443) (lf 1140924421)) (node (lf 1270064576834273307) (lf 6107619411) (lf 3359031) (lf 1270064576834273307)) (node (lf 8560081976655523119240) (lf 1826911) (lf 3293535) (lf 8560081976655523119240)) (node (lf 101717107974313) (lf 69826438291503) (lf 136349911810076) (lf 101717107974313))) (node (node (lf 44533509398537) (lf 4765294601) (lf 3227927) (lf 44533509398537)) (node (lf 10805813393) (lf 47834326425623) (lf 3506497) (lf 10805813393)) (node (lf 12684992677) (lf 53332690051153) (lf 3457383) (lf 12684992677)) (node (lf 8389107771) (lf 2089175) (lf 125356540198966) (lf 8389107771))) (node (node (lf 5704491029) (lf 7315529805) (lf 3195173) (lf 5704491029)) (node (lf 99517413531813) (lf 6376087635) (lf 3490121) (lf 99517413531813)) (node (lf 3288670225) (lf 1603336999258325028) (lf 3375481) (lf 3288670225)) (node (lf 139100905971869) (lf 8523833403) (lf 1753174) (lf 139100905971869)))) (node (node (node (lf 11074117765) (lf 21475344444) (lf 141304359002361) (lf 2080894)) (node (lf 47832446984211) (lf 6510223439) (lf 3211569) (lf 47832446984211)) (node (lf 127005875298439) (lf 68725718491165) (lf 3424599) (lf 127005875298439)) (node (lf 101167217803412) (lf 1941613) (lf 100065222246416) (lf 101167217803412))) (node (node (lf 139273) (lf 116561924366468) (lf 3416479) (lf 139273)) (node (lf 14698127515) (lf 51132995624981) (lf 3506487) (lf 14698127515)) (node (lf 163831125229612) (lf 69825498701911) (lf 3408225) (lf 163831125229612)) (node (lf 136351858475176) (lf 1007715) (lf 123156577386536) (lf 136351858475176))) (node (node (lf 1543675923) (lf 1477224662940811272) (lf 3375385) (lf 1543675923)) (node (lf 29140078370853) (lf 1540278906820018198) (lf 3227973) (lf 29140078370853)) (node (lf 1433647) (lf 193520556802128) (lf 3309933) (lf 1433647)) (node (lf 8389107765) (lf 1761463) (lf 138550679928886) (lf 8389107765))) (node (node (lf 46731190509573) (lf 14027432133) (lf 3211559) (lf 46731190509573)) (node (lf 1026915284316102788) (lf 1810525) (lf 3260747) (lf 1026915284316102788)) (node (lf 3959857203) (lf 129757943210148) (lf 3473785) (lf 3959857203)) (node (lf 4228341815) (lf 1711436586065690684) (lf 126458870415456) (lf 4228341815)))) (node (node (node (lf 1543577607) (lf 5704884293) (lf 141304291885304) (lf 1543577607)) (node (lf 12282159239) (lf 6510223377) (lf 3195187) (lf 12282159239)) (node (lf 26940786663433) (lf 121510733455517) (lf 3178845) (lf 26940786663433)) (node (lf 30239992635415) (lf 1639370194458083372) (lf 92369446043676) (lf 30239992635415))) (node (node (lf 86321394720901) (lf 6912860231) (lf 3383707) (lf 86321394720901)) (node (lf 103914654638229) (lf 1531270608053633044) (lf 3244349) (lf 103914654638229)) (node (lf 4094042157) (lf 12913153249393756520526) (lf 3539297) (lf 4094042157)) (node (lf 8254890043) (lf 811059) (lf 100067638165556) (lf 8254890043))) (node (node (lf 82814444134824463330082835) (lf 647245) (lf 3490073) (lf 82814444134824463330082835)) (node (lf 55528894308389) (lf 136904298930391) (lf 3211591) (lf 55528894308389)) (node (lf 4228243495) (lf 9445746396616225063072) (lf 3244399) (lf 4228243495)) (node (lf 68723570810925) (lf 3080313) (lf 125358553464916) (lf 68723570810925))) (node (node (lf 117108525670547) (lf 15906480269) (lf 3375401) (lf 117108525670547)) (node (lf 30239321546759) (lf 68725718605909) (lf 3178833) (lf 30239321546759)) (node (lf 11289668611578937106450) (lf 61029808365607) (lf 3219847) (lf 11289668611578937106450)) (node (lf 8523341871) (lf 140754468700348) (lf 139653010145376) (lf 8523341871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4a30ec24105a5 0x14e230fc247066a 0x104222dc45b0aea 0xaa416a462187ce) (w 0x18961dc84108c47 0xb62313c5850a8d 0x18a622b843f0a26 0x1d40c5462b8152)) (q (w 0x1634289462d82ea 0x18c62c684ae8c5f 0x2940d2863388ae 0x160a31ac07502ea) (w 0x18e629b86378b0a 0xe64185835307ea 0x80c07d81a28c77 0x11b424680eb026e))) (q (q (w 0x108c21484250856 0x254052463d800e 0x190631784568c7f 0xeec0d2464385aa) (w 0x164425b86458822 0x145c28d84390876 0x19261e082d48c8f 0x692325c07f0011)) (q (w 0xaa415e464d82ea 0x19462c6858a8c9f 0x754329c06d0315 0xd841c146558782) (w 0x162c2c6856e8caf 0x1614265465987be 0x196e2bf84f28997 0x162c32ec58d0a69)))) (q (q (q (w 0xf0a330c3550cbf 0x14622b4c43f0ad2 0x142228cc54f0ace 0x199629b86638b0a) (w 0x14ea32ec65d0a25 0xee420646678a7a 0x10ec2c9466985a6 0x19ae077813a8b27)) (q (w 0x1322336c1fd0821 0x10641ff466f8b1a 0x19ce0ba818c8ce3 0x15e2218c43108a5) (w 0x114e29d83df0876 0x994248853109f1 0x2040ca453b826e 0x19de04080088ceb))) (q (q (w 0xa3614682910cd1 0x124a148c1c907fd 0x15c2249c137086a 0xf7c334c4a70b0a) (w 0xdba33dc6730cf3 0x7bc1ff467d877e 0x113e2b6844e8cff 0x1152340c32b0589)) (q (w 0x16142534455886a 0x143c29e84aa8d07 0x1432342c2bf031a 0xdbc15f85490ace) (w 0x1a1e0f781948a1b 0x162a344c10f0359 0x14f4287466f8cde 0x13342ba85728d17))))) (q (q (q (q (w 0x864347c3dd0d1b 0x1a4e33185708d23 0x152a34ac3df057e 0xfb4208454b8b1a) (w 0x1a661e082be8d2f 0x19fa248c491026d 0x1a4c1ed467f8652 0x1a7631282d48d37)) (q (w 0x1a7e21f84af034d 0x19da350c5750b0d 0x7f40d146778112 0x132e26585828d47) (w 0x15d426646a5842e 0x9ec1d444838906 0x99432d855c899b 0x145a354c3b10d4f))) (q (q (w 0xb4c2c885178aea 0x13ae2ba84ea8d57 0xd5429cc25b0a72 0x16442ba84b28d5b) (w 0x10a2259c4110346 0x1c24686af8ada 0x79c0f6813a8d63 0x1c35784f483cf)) (q (w 0x18e41fc46af84ca 0x1ad60ba81888d67 0x13a235bc33705a5 0xbd235cc5090b0a) (w 0x862190c0b70642 0xefc0d146bb83fa 0x1afe0ba81a28d7b 0x7a60f481f10275)))) (q (q (q (w 0x10ca360c65f0821 0xef41b54433886a 0x10dc28485470576 0x151e03e8008886b) (w 0x146a361c62f0b01 0x1b1e25b86c58a7a 0x1a1a364c07d0329 0x14d41a946cb8106)) (q (w 0x1b361698513087e 0x1afa367c3e707e9 0x18e41ab46d183fa 0x1a9635283f88c73) (w 0xfda359c6b306a5 0x1b1c0d346d38996 0x13be29e84ee8dab 0x96a230c43d08c1))) (q (q (w 0x89415d46d78072 0x168603785a08db3 0xaf236dc1b30b85 0x161c28783f90772) (w 0x12a425584390876 0x10ac21480068877 0x10e428582bc8853 0xfe40c585870782)) (q (w 0xe4055442b8876 0x32605a80c88873 0x962254c1c907f1 0x124c2b2450b8072) (w 0x1b7613983f48a1f 0x12e2243c43d090d 0x1d433944b9887a 0x10f621e84ac8dbf)))))) (q (q (q (q (q (w 0x8da256c6b1026d 0x10ec0c5423784f6 0x123409b443b8776 0x1ac61db836a891b) (w 0x4ea27ac4f504c9 0xfe20f2c1eb03ca 0x14242c182bb0772 0x105c30a41eb886e)) (q (w 0x2dc17a44178c2e 0x161422c42f58696 0x1a640c6434b894e 0x1b8603785ac8a13) (w 0x13b20a7c14f0329 0x1b8e22e84ed8ace 0xafa2d0c0750b41 0xeec33646e58d72))) (q (q (w 0x10fc257858b0d46 0x71e05a81c6887f 0x1a8c257c3bb0821 0x6a431980a88b17) (w 0x1b9e33184588c67 0x108c00346e9857e 0xc2415e4423884a 0x11742b38484884b)) (q (w 0x1bae32082d6890b 0x146e28d85930819 0xb5a2c9c30906a5 0x1b9c05246ed8daa) (w 0x12a40ca46ef857a 0x1bc604880a88953 0x143a20bc3f1082d 0x10440b183b103f2)))) (q (q (q (w 0xd2c0c646f3881a 0x1bde01980aa8deb 0x69a37cc175034d 0xde237dc2d70782) (w 0xe40544235846a 0xf9c0fe86a48dfb 0x1bfe0eb83f68d4b 0x492380c0710155)) (q (w 0x2cc062470381be 0x1c1e02180528e0b 0x160c0c583bb07f1 0x118a21bc437094e) (w 0x19741aa44638afa 0x1b8c05444a785b2 0x1b8e01c87028b07 0x18603f80b300c1))) (q (q (w 0x14a2381c58d08fd 0xd0c32dc2650cb6 0x7160e281f28e13 0xb5a0f9c16f0435) (w 0x6ae0d586c78d8e 0x86a385c3e70cd9 0xe4053470d83ae 0x1c462c685448e1f)) (q (w 0xe0a389c3bf06d9 0x168a38ac2d7077a 0x12c02a471780de 0x1c6e18a82bc8e33) (w 0x31a38ec5750b21 0x1ae412e471f8086 0x1c0e38185128d73 0x1c861d683af0a75))))) (q (q (q (q (w 0x1532391c3bd070d 0x159c2a7471d8e3a 0x15262b385488a9f 0xfe42b3c6a10ae5) (w 0x1a861f3857387b6 0x15ba392c72305ad 0xf6c16c87278c5e 0x8ec1c347298482)) (q (w 0xf6c39382d48e57 0x1964310472d8552 0xf6c34982bc8e5f 0x1cc612085ee8d27) (w 0xb5c1b787110a25 0x144e1b08241044a 0x332219c433000d 0xd841c247118096))) (q (q (w 0x1a6e34d871a8e67 0x53c0cb471b8552 0x1cd63728258829f 0x1cde07c81f50359) (w 0x134239cc16f0b39 0x59406644d189a6 0xe1a066c20b035a 0x1cee120816586c2)) (q (w 0x153239ec3e707f1 0xc8c162454d8aea 0x1cfe1f3840e8aeb 0x1d0630781dd0b55) (w 0x3de00b815101ed 0x1a146c33d0519 0x109c003442f885e 0x1e2168006884f)))) (q (q (q (w 0x17a216c44100bd 0x122409b405f8886 0x110e24581368883 0x5fa09bc48f026d) (w 0x127c0bf44898942 0x5fe251817e8917 0x70a247c4bb0385 0x13c413241c3897a)) (q (w 0x12862798264893f 0x992251c4f704c9 0x13ec13244bb89f2 0xa4e27e829284cb) (w 0xd8a159c5050565 0x15041b144bd8a86 0xf0e2b583c286c7 0xa4a216c58d0859))) (q (q (w 0x161424742938b1a 0xf0e2c283c2891f 0x11aa22fc53d08bd 0x134c02f446b89a6) (w 0x11362be844c80bf 0x156a269c57d09b9 0x15f422044dd8afa 0x127e2be849e8883)) (q (w 0x1482237c57f08dd 0x15fc21344f18afe 0x110e2bf8442884f 0x1282245c57f0915) (w 0x15b422344a18afe 0x11c62b68470888f 0x135a23cc56d08f1 0x15b427044d78ada))))))) (q (q (q (q (q (q (w 0x12262b6848889c3 0x1a271c56109c5 0x158409b40078ac2 0x128e2b084a2826f) (w 0x119a225c5310895 0x14c426c44678a62 0x139629884e489b3 0x14ba279c5310a4d)) (q (w 0x14c421744f78a62 0x12ee29884ba885f 0x11a223ac4c708e9 0x131c23e4469898e) (w 0x1276263849c88fb 0x86a263c3bf0319 0x5dc25644f98d1e 0x62c06e84fb82f2))) (q (q (w 0x12e40d244fd831e 0x54c1ff45058b2a 0x19a40c543a7874e 0x1a3410b452187ba) (w 0x9cc29d452787be 0x14be1b6836f0282 0xac4298c2430851 0x65a29ec2d505b2)) (q (w 0xe9c1fe454181e2 0x150e10e82c6874f 0x64a2adc3ef0cd9 0xaac357401b8036) (w 0x1b9c1604561855a 0x3541b7456b8156 0xaec03183bd0336 0x198c313856d8582)))) (q (q (q (w 0x198c34c818a8afb 0x10ec215457f8d06 0x3f408184ac8857 0x161604684288877) (w 0x2b22c6c3330d2d 0x3dc0cc405b80b6 0x1ac05540ad818e 0x19a6080873281ef)) (q (w 0x1a3600384510135 0x68c070817b0959 0xd24190468f824a 0xd2600384508643) (w 0x1cc03480910865 0x29234bc0ab0152 0x10ca34cc08d00d2 0x1a6434b80310056))) (q (q (w 0x1d0e0be81a48dcf 0xccc1a94745811a 0xf0a3a4c2f90e8f 0xf040d2436786ce) (w 0x1d3606a81988e97 0x4dc260474f80c6 0x21c05644c183c6 0x1c22447518656)) (q (w 0x1d1e17e87468ea7 0xb123aac101070d 0x10ba3abc32b010e 0xeec0d1475980ca) (w 0xe4112825c8eb7 0x1d7e07f81a68ebb 0x2a22c2c0910b09 0x19443224761823e))))) (q (q (q (q (w 0x14fc29a84b90c8b 0x1d9618383568ec7 0xb1c13e80190471 0xfe200cc087018e) (w 0x574207427d87d6 0x94092476782b6 0x121c230802b0152 0x127c2a983a08ed3)) (q (w 0x1db60a0826f0ed7 0x1db43b7c2ab0db1 0x1dc61ab8353050a 0x199c3b882250869) (w 0xf8c2b886630af2 0x1dae0a0876a8ee3 0x56c0ac875b0ecd 0x13fe24f84fe8eb7))) (q (q (w 0xdc41df811b0345 0x189c2bd84b906d6 0x5041d047738ae2 0x2a408f81a68eeb) (w 0x2aa3bbc4610972 0x115413247798026 0x11562bd87690136 0x85c13281f90925)) (q (w 0x4f40cc81c902d2 0x18c02b845501aa 0xe414d80ab0152 0xf8c2bd846109a2) (w 0x1aba22ac333050a 0x2440fe87730452 0x2ac054876d00ae 0x118422a80390536)))) (q (q (q (w 0xccc14283e30af6 0x9c1b4850a88ab 0x154c226809b0ed2 0x15e427781410742) (w 0xe405480ab00ae 0xd22226c57b08c2 0x1da41b8809b0452 0x2ac02b85710c4e)) (q (w 0x15ec23080390152 0x704244848c8693 0x9c1b3850a8913 0x72410b84890d1a) (w 0xd2406a80e10332 0x5ac38482ef05e2 0x18c02b844d02d2 0xe414d80ab0152))) (q (q (w 0x15ec23084d10302 0xf8c2bc84ef0ae2 0x108a1a4c455050a 0x19a4125850b0452) (w 0x134c26e81690766 0x152c0a083a10aa6 0x15e427782850ade 0x2a404880ab00ae)) (q (w 0xd9e2bd84610072 0x112424881cd00f5 0x8a410b8007085e 0x15c09283710342) (w 0xe860fb8490800f 0x46c070868f085e 0xd9c0b4816b000e 0x2ac05480570122)))))) (q (q (q (q (q (w 0x11541a480390536 0x118425c84d10302 0x15c4313857b090e 0x199c1ab83530ee2) (w 0xe1a003c3e30af2 0x12741324349877e 0x56c0ac81a886cf 0x1d9c0e7853a8893)) (q (w 0xfd41cc813f07ce 0x19441f386a10666 0xa142b886370ade 0xf8c2bc866706ae) (w 0x115609f83fa889b 0x8ac21a449d8736 0x1dbc38444dd8732 0x73c13e468f850a))) (q (q (w 0x198c34783568edf 0x15c426e85790cce 0x19a4125468f87c6 0x4114809b0a16) (w 0x9ac35883f48cd3 0x19a403d46b18732 0x15c1f483f903ba 0xe405580a90a76)) (q (w 0x10c427285650766 0x118424884930896 0x13bc2b7854b0af6 0x199c1ab86b1050a) (w 0x18dc3b786270af2 0x6040b483e30ae2 0xf8c2b88637093a 0x12763a9807a8897)))) (q (q (q (w 0x1c226868f0895 0xf8c2bc866706a6 0x112e0138386800f 0x11360ae81590e65) (w 0x139601880730155 0xf841b685490aed 0x8ac2b0454986c2 0xe0a2bbc2bd0582)) (q (w 0x10e2334c289051e 0xc43bc468f893a 0x112e012844a8d63 0x2a43a9c4610af5) (w 0x10a424c477187c2 0x1dce1b0836a8933 0xdc23bcc29709e9 0xc723bdc27104ea))) (q (q (w 0x10a4292806900ca 0x1daa3bec4f50946 0x124c2ac476b84ea 0x14ea3c0c7750eff) (w 0xfbc2084783852e 0x9d41b5478583f2 0x1e263a983e28f0f 0x112a3c5c4610df9)) (q (w 0xf5c2e9478d86c2 0xf8c3c5857a8f1f 0x85c0fb848c8f23 0x18c214819b0392) (w 0x2a4055808d0122 0x5a406a812101c2 0xae4055479382d6 0x68c0e6811f0d1e))))) (q (q (q (q (w 0xefc24881f7042e 0x15643ba837106da 0x5ac0b48433085e 0x92c28547958ef6) (w 0x134c279831d04c6 0x1ac3ba85530aae 0x49405583710202 0x1e5401884e50d62)) (q (w 0x1da43bd8791011a 0x1e3c0ce81b70f26 0x134400381190302 0x15ec24384610972) (w 0x15e427785710c4e 0xa1c20644d387c6 0x85a3c8c33906aa 0xa5c24f479383f2))) (q (q (w 0x1114013825b0f2b 0x2ac02b807b093a 0x60409080e10152 0x15ec23082fb0616) (w 0xc3c1f1857909de 0x15c24e4121860e 0x11ec218809a888b 0x4941b78361021a)) (q (w 0xe00180310d62 0x60400184450871 0x15c4313848708c2 0x15ec3b48307061e) (w 0x15ec23086fd07c6 0x234347400387c6 0x6841f982168863 0xc4358812506e2)))) (q (q (q (w 0x1da4001878b0862 0x1184268818102d2 0x15c4313857b090e 0x484183830f07c6) (w 0x972001c00709a6 0x40404d4007853e 0x1384008824b024a 0x9c02b844508a2)) (q (w 0x2a405584a309ea 0xe412e8259052e 0x121c27782c7043a 0x15ec2bc808708c2) (w 0xc3c1f185df0b52 0x604183830b05f6 0x1d42090c2f70006 0xa7e08c81ef019e))) (q (q (w 0x2ac02b806b0d19 0x1e54236430f8072 0x9c3b480ed04b6 0x1bf418780010056) (w 0xa7c2d482fd061a 0x15ec2bc846109de 0x5bc0b583e30b32 0x33c00c429f8302)) (q (w 0xe8410b430f83de 0x2ac03580bb085e 0x24418785a90072 0x134423086fd011a) (w 0x5ac1f185990af6 0xa7c17b816f02d2 0x1da43a780aa853f 0x10e21b8c4610056)))))))) (q (q (q (q (q (q (q (w 0x1bf4272868d00d2 0xf8c2bd846106e2 0x181c18485a903de 0xd8c15b85688743) (w 0x6fc08f81010156 0x7dc0bd82170346 0x47e0b581690922 0x47a15bc02b0de1)) (q (w 0x139434c82b7085e 0x15bc26884b908c2 0x177c1d083e10af6 0xc0908607053e) (w 0x4860088124823f 0xc430080ab0202 0xadc046842f07a6 0x5f4018842e853f))) (q (q (w 0x124414f87770152 0xa7e23082b7090e 0x181c2d4832b061d 0x7dc10b81cf039a) (w 0x177c1eb85cf053e 0x5bc2cc816b02d2 0xa7e1f1857b09a2 0x176034805d0579)) (q (w 0x10bc23880ed0ed1 0x16a2187c491091a 0xdc405581ef00de 0x1dbc303868d0056) (w 0x13940c0805d061e 0x5ac0b486fd08c2 0xaac1a1405d88c2 0x12f41d88569081e)))) (q (q (q (w 0x85c0d181bf0202 0x14cc2b281f702f6 0x17434c86e7061e 0xd5c142829f09ca) (w 0x18dc328866706a6 0x134425c84610cc6 0x15ec2b8856f0af2 0x6040b4816b07c6)) (q (w 0xa7e0a0845480bb 0xe001811f00b9 0x4a202ec4ef0af1 0xb1a08fc0ab0e9e) (w 0xcbc16d430f810e 0x1184243811e8687 0x9ac1378434823f 0xd0e11d834286c7))) (q (q (w 0x103a1b8c3390821 0xe408f43a187de 0xf8c2bd84f90392 0x155c1cf40038006) (w 0x15941d8411f8976 0xe00185ee87e7 0x1242218c1cf0f25 0x66221ac16902d6)) (q (w 0x7fc10c445183de 0x134e268843088ab 0x138626486510821 0x184a262c4c50409) (w 0x134410b40038006 0x14e629c83568a67 0x14ea270c4e1042d 0xaac15d46018f0a))))) (q (q (q (q (w 0x191631886448d1f 0x96234cc2190992 0x40409246b18452 0x22c11d82da8dcf) (w 0x1d3e14283528de3 0x1aca3a8c21d04b1 0x12e42a8476987ce 0x1b4e36982168aa3)) (q (w 0x1dde19c83330975 0x1e4e19c833309e9 0x2a22c5c6510b15 0x185a242c127090a) (w 0x1e5e2e9879587a2 0xd4a001c3c90005 0xa741ab4799860e 0x2ac22d83548f37))) (q (q (w 0x15f40e481ea88b7 0x132431881a483d7 0x132e265821a8f3b 0x862322c1fd0c89) (w 0x7f434c479f8992 0xd4c33282bc8d33 0x6e00d81948ccb 0x197e1a9865f0819)) (q (w 0x6523d0c3e70819 0x17ba3d1c08703ca 0x11c02840038006 0x139e273824a80a3) (w 0xd52003c037000d 0x1e9614b82550512 0xd4a3d3c1db09f1 0x114c1ab47a988a6)))) (q (q (q (w 0x1eae226821888a7 0x1eb6110839906d5 0x1ebe12a802d0495 0x972334c66906a9) (w 0x1d3c1ab47af8f5e 0x7ec08281a28e9f 0x161408381a68f63 0x1ece248848d085e)) (q (w 0x1ed614382830705 0x15741d946698cd2 0x5b60b6821a8f6f 0xf7a3dcc14701d1) (w 0x1cc16047bb8ae2 0xee42b947bd845a 0x1f0604581ac8f7f 0xb223e1c2a90d25))) (q (q (w 0x7ac3dd47c58646 0x89412c41eb844a 0x1f1e1dc82d48f77 0x19761a9865d05a9) (w 0x18723e4c39706d5 0x18e41fd47cb8c5e 0x1c8e391861c8c73 0x223e6c56f07b5)) (q (w 0x1f4604e87cf813e 0x10ca360c6c106a5 0x14f43e9c08f0126 0xa4a3eac4f504ca) (w 0x14641c3428d851a 0x146616e82c48527 0x1c56317854b0e29 0xdb238ec71d081d)))))) (q (q (q (q (q (w 0x20c2a347d786c2 0xa7e14f821a8107 0x1964207454783b6 0xbbc15e47d987ce) (w 0x25416b47db85d2 0x1c9e39383de8fbb 0x15ba34ac0750d29 0x1f861ef87df8c62)) (q (w 0x5d40c547e3834a 0xb0c00e82c48fcb 0x1f9e03680a4858b 0x1fa603783090581) (w 0x1fae19b81fd0c8d 0x962393c72705ad 0x62a3f6c3df00ba 0x107433f407980f2))) (q (q (w 0x1fc617085748fdf 0x75c3cec79d042d 0x1fd60fe840e8fe7 0x6923fbc0d106b9) (w 0x1fee0ba87f983fa 0x1f8a3fec0370151 0x5541d447e38776 0x7860f086528fff)) (q (w 0xc9e19380d106b5 0xea2329c0950ff5 0x75c1fd480182a6 0x201633084129007) (w 0xff2403c1610765 0x432404c3230832 0x6bc0ca480b88f2 0x6bc0798196901b)))) (q (q (q (w 0x20460eb8216901f 0x69a409c0750c7d 0x8240e348158c92 0x1c9e15487268413) (w 0x205e13a82e904c9 0xe0c1c381610211 0x16b419585e29033 0x62a40dc06d00ea)) (q (w 0x1d7c07544fb89f6 0x123421784710132 0x51c1fd481d8922 0x18dc34181df0312) (w 0x7f419b869c87f7 0x1e263c480a4903f 0x1502289c2a90a25 0x77429348218112))) (q (q (w 0xf7c3a980aa9047 0x209610581ac8ea7 0x209e1f087df034d 0x6da414c09505b1) (w 0x9cc12a482b8232 0x1e7e318879e905b 0x1032417c4a30565 0x622418c3e7066e)) (q (w 0xa541af46798cf2 0x20ce19b8352852b 0xc7241ac3ed0785 0xee435b483784da) (w 0x1afa35bc7910506 0xb742ba47e18fc2 0x9fe13f87fe8aeb 0x13722a0c1af0a81))))) (q (q (q (q (w 0x9b41b144dd8622 0xbe4182826486c7 0x1d6603587588fff 0x20e60f7832b07fd) (w 0x63241dc4bd0ad1 0x18bc40a483d81ce 0x19043ee48158c62 0x25401c8241014e)) (q (w 0xac404782d6907f 0xb8c1ae48418482 0x29432086229087 0x6ec0de81a2908b) (w 0x1af635e8384908f 0xe0a424c15d02b6 0x21361b0884b8482 0xb52427c095014d))) (q (q (w 0x91c3574851811e 0x214e31182d3011e 0x215625085290681 0x69a42bc24105ad) (w 0xaea0bec09702fa 0x18dc33183110dba 0x216e142825a90b3 0xd7242ec13d01d9)) (q (w 0xbbc1594295852a 0x217e0ed83f88567 0x21861f6833b0819 0x14ea3f1c7e3081d) (w 0x99a431c33b067a 0xa9615282a38546 0x21961aa826d06a5 0x42a433c3ad0c15)))) (q (q (q (w 0x1492434c42f08f6 0x21b641b886b8946 0x11ca299c5330b29 0x1762437c0eb085e) (w 0x422438c3cb078a 0x1992439c48d08f2 0x2112332c33105f2 0x7dc21a4845812a)) (q (w 0xe1243ac2170436 0x12e42a581a7077e 0x63243bc57b0ade 0x54c063487981be) (w 0x147c18c415582aa 0x44437487b893e 0xb4a43ec1890316 0x131243fc33d047a))) (q (q (w 0x6bc0c94137826e 0xcd419884f4898b 0x220e0ae83b09103 0x1aba03cc1d500f1) (w 0x6bc4104885843e 0x5d404a81a49043 0x222603a80a6910f 0x49a445c461014d)) (q (w 0x8ec1c6488d8202 0x223e04a8726871b 0x1a6619b80950d31 0x224619b87eb05b1) (w 0x162a449c2850d5d 0x162e2bd856f0972 0x2543a5c74b0fb9 0x15bc317857b0972))))))) (q (q (q (q (q (q (w 0x225e16881a8912b 0x187244cc0950c69 0x226e31786510c4a 0x22760bb81790875) (w 0x12e408083490d45 0x227e2b7854b0af6 0x1c8a450c0dd0251 0x26439247238482)) (q (w 0xbfc1fa47258492 0xd240d148a387d2 0x15ec2b784b90a96 0x1b621a4c10107c2) (w 0xe409448a58552 0x15bc3178856914f 0x7d43e048a987c6 0x22ae44a83de8f83))) (q (q (w 0x227c2c584b9112d 0x225e08081fd0af6 0x1c8e317854b0e45 0x104a456c3e707ed) (w 0x7f43f586490a0a 0x11ea457c337012a 0x22c640c847b885e 0x224432483810965)) (q (w 0x7f445783370fd6 0xef442544b3812a 0x164428b854d0c3a 0x1412448c3371062) (w 0x141638586470c92 0x622459c1fd012a 0x120c09448b581be 0x89415f44838436)))) (q (q (q (w 0x20a619b8828916f 0x7aa45cc08d0149 0x1ee41b541eb860e 0x5dc0c447b986de) (w 0x22f60bd81a29177 0x22fe19c83ad0819 0x230603a82250afd 0xc941a282dd06b5)) (q (w 0x89417f868e9187 0xabc19d82d28d1f 0x5e434648c58482 0x36c0b58128918f) (w 0x13fe27f82a09193 0x1e3416880951031 0x27403048cb86c2 0x23c03480a680c3))) (q (q (w 0x384116836e813b 0x40c1248164919b 0xcec19e84f4919f 0x9c41ab48d18852) (w 0xd5a469c29b04ba 0x235614d82210f0e 0x5c4019802d0931 0x235e0fc83a08933)) (q (w 0x3fe24680ff0851 0x23661f482e907e9 0x236e1f581d107ed 0x149a110c22104a9) (w 0xc141ab48dd83fa 0x8c01086fa91bf 0x11da470c0950df7 0x1242471c10b0886))))) (q (q (q (q (w 0x2162472c1ff03f2 0x35c27e48598552 0x3e40d444fd831e 0x239e09e818881f3) (w 0x1e0a474c3b70709 0xa6c1ab478385f6 0xc2c3cd48eb8616 0x85408d86be8f37)) (q (w 0x1c96083872491db 0xe160af81630709 0x29a477c24f0575 0x49a478c02b0126) (w 0x50c24848f38052 0x4a4217815f0376 0x24c34884f9024e 0x92416b48f58146))) (q (q (w 0x1c9a47bc7d30866 0x40c1248127003e 0x1c9e1f0857b090e 0x5fc0e081bd0429) (w 0xaec40b836a8383 0xa2417884f50456 0xaa447a862305ae 0x189c331857b090e)) (q (w 0xf842b7862f0ae2 0x7042b4806900e6 0xaa447b842f0852 0x15bc317857b09a2) (w 0x1c9c034807307c2 0x1e1c15d41c186c2 0xa2c1d947278456 0x152408d873302ca)))) (q (q (q (w 0x11342ac85650eea 0x99419d8784889b 0x1ccc1d684910f0f 0x11343ba85490236) (w 0x5ac47b842f0ab2 0x152c31788cf02d2 0x1a4039856f0ca2 0x198c31383610e4e)) (q (w 0x113615483e10ae2 0x214c08d828f0e65 0xae417f836f09ea 0x5ac15484910ede) (w 0x10a4217836102d2 0x152c317806900e6 0xd844678727089a 0x18dc31386630552))) (q (q (w 0xf842b7854b0ae2 0x113617685688237 0xb4c145c28b0f41 0x149418d4775867a) (w 0xaa445b45258946 0xf842b88663102f 0x46c0c081c110a7 0xac479411b90a6)) (q (w 0x7063e9843305ae 0x4d40af81e30425 0x28c4648127021a 0x11dc17f82e90c46) (w 0x10a42138265097e 0xd8c2858243047a 0x7043ae82250db2 0x121c26881810552)))))) (q (q (q (q (q (w 0x18bc2b886630af6 0xf842bc84ef0ade 0x4d6034807300de 0x70617f83e90ae5) (w 0x8f421985030541 0x8941b1850b0486 0x15e427785710eba 0x5bc034807307c2)) (q (w 0xba43be4135826a 0x1d7436c824306c6 0x13bc2b886630552 0x78e14480730af2) (w 0x46e429811b0269 0x13d209ac02b0151 0x21941a9828305f2 0xbe6154835505a6))) (q (q (w 0x22043ff836308a5 0x1f4c21482f9066a 0x1bf417cc62f0126 0x15bc2bd84610ae2) (w 0x46c1f085790cce 0x46e429806900e6 0x2b60f783290159 0x8f425fc68f04c9)) (q (w 0x15c433182a905a6 0x12fa281c56f0c5e 0x137428182d110b6 0x1f4c06880ad0b76) (w 0x15c433183650146 0x18c1f0857909de 0x214c039806f0b3e 0x34405645038236)))) (q (q (q (w 0x12fe21984be815b 0x12fa3bec39b07ed 0x2b42dd84dd0486 0x140c31182d70512) (w 0x198c1b282a90b6e 0xf842b7862f0ae2 0x167c034807300c6 0x46e08d885300de)) (q (w 0x1ffc132822b0575 0x8c19a83310866 0xbe4054862305ae 0x214c03980690236) (w 0x198c2bd84610552 0x199c2b7862f0ae2 0x12fa08dc3e10af2 0x198c3ae81e306c6))) (q (q (w 0xa242bc84ef0ae2 0x214c15b806900e6 0xaa43ee857b08c2 0x15bc31780950c46) (w 0x2b42dd41e387c2 0x1ffc13285b709ba 0xd9421986d905d2 0x188c15487dd0512)) (q (w 0x1a40398063012a 0x18bc40b806f0b3e 0xf842b886630ade 0x1f74121811b03c6) (w 0xf842b7862f0236 0x56408640ad8552 0x1ffa08dc1250252 0xaf419a87890fa6))))) (q (q (q (q (w 0xf842b886630552 0x3b4099817e83c7 0x11cc176811b0ad2 0xe411e87d508ee) (w 0x1f4c213842f097a 0xb4c049808f012a 0x90411382710c5e 0xbe61f583f685db)) (q (w 0x60415e82ed057d 0x15c4331857b090e 0x15bc31782a905a6 0x432176c72d07c2) (w 0x217407681270262 0x814109410d8236 0x3b409981310286 0x90408640ed90ba))) (q (q (w 0x109c217847708e6 0x60417680730146 0x2542bd8487015a 0xb4c3968093011e) (w 0xf842b7862f0552 0x1b5c14282648263 0x15a2102c2d10fa6 0x84e0de83a106fe)) (q (w 0xaf413884e50409 0x4c43ed857b08c2 0xaa415f857909de 0x1c3c1f085710cc6) (w 0xbb61f0857b08c2 0x15e427782b904b1 0x12fe16880a307c2 0x7e41f78213042d)))) (q (q (q (w 0x23d442e8435024a 0x12fc09842138682 0x5bc15044bf85da 0xcec36b80ed0252) (w 0xb44102888104c6 0x11cc28084c30852 0x2540498427085e 0x194410940ed8302)) (q (w 0x10bc239810d0a52 0x24c051842708ee 0x9ac2298181012a 0xaec076825f04c2) (w 0x15bc05682a9097e 0x198c2bd848709a2 0xf842bc84ef0ae2 0x28c03480730262))) (q (q (w 0xf842bd878b05da 0x49442e8126815b 0x43612780aa81db 0x18bc2bd846105a6) (w 0x198c15482bf0ade 0x29a093c3e10ae2 0x2aa098c2d7049e 0x15ec23081e3001e)) (q (w 0x15c433182a9057e 0x4c415f41e387c2 0x6a2109c2a9040b 0x16e2131c7e30702) (w 0xf4430840ad815a 0x1d42e142ed87aa 0x49e0568127097f 0xf842bd84610871))))))))) (q (q (q (q (q (q (q (q (w 0x5fe217817e8873 0x992261c0d11085 0xcec19e83e710b2 0x167e42f839e8a07) (w 0x16de21c80ad097d 0x1c3e0e980e5031d 0x9943e9800f0e01 0x16d41e885bd067a)) (q (w 0x15ec2308213012a 0xafc138856f0c5e 0x49c3ed82a9057a 0x198c2db85b300ea) (w 0x2b605683e10ae2 0x1df2093c075116d 0x73c17c45b383b6 0x89c11e86ae85f3))) (q (q (w 0x1df6405848c8ebb 0x1aba3c5c1bf0ad1 0x1de03b83010626 0x19fa090c00b0241) (w 0x1abe2e685a30832 0x63a3eac4770235 0x205e06b880b83a6 0x18f2094c1410251)) (q (w 0x18f606f817501ae 0x210e2e783d10c11 0xc6c28f823d093d 0x74445d485384e2) (w 0x21761e885d290b7 0x1d7610f82430eb9 0x69408084091075 0x25c3a1483b834e)))) (q (q (q (w 0x2ee05d8216812f 0x6b23a1c17b0f15 0xa2442a478b813e 0x22de0fd849090bf) (w 0x1b622dbc1190b6d 0xaa41ed85710cc6 0x15c433188a48db3 0x1a4e03a8692914b)) (q (w 0x26422448bb8b8e 0x7ec04b86910852 0x1dbc2a3849091e7 0x112c40c48f391e6) (w 0x16fc40185d68897 0x206601182d69007 0x1a43e980a90866 0xeec0c448f58552))) (q (q (w 0x23ee0d780ac91f3 0x114c47a826b04c9 0x15bc317857b08c2 0x15c433182bb0026) (w 0xcc43e182a907b6 0x198c47748fd866a 0x23ca477c2a905ae 0x18dc1a0852b09ee)) (q (w 0xaec130825f0026 0x96a12fc2a90cc6 0xa2414282d70146 0x13bc2b7862f10aa) (w 0x23f415483db0af2 0x3cc0cc48f38f86 0x7040e488a50b9e 0xf6c3e1806311e6))))) (q (q (q (q (w 0x23bc05448a5815a 0x118445288ef812a 0x15c42b7862f0af6 0x198c15d821f07b6) (w 0x229615483db0ae2 0x183c47fc38f06f1 0x1b6430380f30482 0x15c433182bb043a)) (q (w 0x175c2db85bb0fba 0xf6c2b7862f114a 0xe3c2e848a58552 0xa24147837b0706) (w 0x3541b488550b9e 0x7041dd83b70312 0x200c0eb839707f2 0x23f42db85b50b7e))) (q (q (w 0x152c31b857b087a 0x198c15d821d0ade 0xaa445283db0ae2 0x18bc2bd846111de) (w 0x7061ed85710ade 0x704139825f1005 0x15ec25c84d111fa 0x198c15d82bd0c6e)) (q (w 0xaa445283db0ae2 0x21f409e82148383 0x74c248425f8312 0x1d42e2437b8396) (w 0x15c433182bd0382 0x70615488a507b6 0x203c479822b0c05 0xaec3e18063015a)))) (q (q (q (w 0xaa41ed85710cc6 0xbc4254422b8382 0x18c0e088fb0456 0xf6c2b886370f86) (w 0x12a603a85c08457 0x8ae11584bf0f85 0x181c40780630f85 0x8ac2dd81c10db2)) (q (w 0x1d415e41c18b6e 0xf6c2e285710cc6 0x706154822b0382 0x169c115c0f308a1) (w 0x23fc2d544518bea 0x19fc2d480f30482 0xaa43ee84510832 0x18bc47e81c10d5e))) (q (q (w 0xaf403780630ade 0x15c433182bb043a 0x16c2228c2a907c2 0x1bc22886090456) (w 0x15c433182bd00c6 0x70415486d907c2 0xf442d8422b815a 0xaf4031806f0d0e)) (q (w 0x23ec1f085710cc6 0x8ae0e082a90456 0x114604c824305ad 0x130a2dac36106dd) (w 0xb2c15a83290832 0x12a42d0832f07b2 0x198c15e88bb11fa 0xaa411583e10ae2)))))) (q (q (q (q (q (w 0x7a41ff41c18382 0x118403988f48457 0xf6c2b7862f0af6 0x78c0e083350ffe) (w 0x18bc3ee85d283c7 0x215414483e10ade 0x70418882e90552 0x217c44744a98c2a)) (q (w 0x1a422884288987 0x198c31782bf00e6 0x15c42b782710a56 0xa241f085250682) (w 0x70417482a9111e 0xc4c26145a187e2 0x70417485d30b42 0x149a0e0c1e30952))) (q (q (w 0xf440e041e3839e 0xc4e04a82128383 0x4ea254c0f30989 0x185a103c20b040e) (w 0x25439641c18382 0x170440785f48417 0x131647d85d28987 0x16860e0820b10b9)) (q (w 0x9042ddc3d50bed 0xe940f884008b7f 0x74c072818883e3 0xf5412086108b83) (w 0xaa4169820b0bb2 0x7041f0856f0c5e 0x57c08541c18b42 0x140a0bec17d012e)))) (q (q (q (w 0x18bc18945a18fa6 0x15c42b784610cc6 0x1e2a189c3e10af6 0x81c34445c5822a) (w 0x58408545cf83ce 0x7f43f181a90702 0x42c23e83f28c13 0xe0433fc1610052)) (q (w 0xaa416b87e30352 0x1b6611388848d5f 0x16fe0e083370b7d 0x20340a787d10b9d) (w 0x232c2dd414f8a82 0x140c2df847d05ae 0x23ec261814f0bfa 0x18bc2b885b70552))) (q (q (w 0x2b41ed856f0a96 0x18220a7c1c1066e 0x1cc014842708ee 0xc4c44787450352) (w 0x53c2e681fd012a 0x19442bd84b90b6e 0x70419b83db0ade 0x1a40398432829f)) (q (w 0x118412182050627 0xb5c28186630af6 0x15c4154856f0c5e 0x165a102c1c107b6) (w 0x2dc12e80370546 0xd6c062826904da 0xca40f782650576 0x1a4189875d01a2))))) (q (q (q (q (w 0x15c433182a90e2e 0xcec197857909de 0xb8c12181c1067a 0x84c15a83d90596) (w 0x198c2bd84610bae 0x15bc31782d70ae2 0x16aa05bc2a907b6 0xf54134c60f0d0e)) (q (w 0x181c34385a88547 0x50c09e84f885c7 0x994236877b01d2 0xb8c18984230576) (w 0x1cc03782430eba 0x198c2db82a900d2 0xcec1ed85710c4e 0x70447d880f067a))) (q (q (w 0x81405b8213015a 0x15ec23082a905ae 0x15bc31785710cc6 0xafa05bc14f07b6) (w 0x1cc2d040e98db2 0x2dc0e083db0ae2 0x66c05a866a840b 0x34406681e5018a)) (q (w 0x1684116880f0b52 0x1f0c15f871b05ee 0x15c433182a9040a 0x53c0e0832f07b6) (w 0x174c47d80b70116 0x6f424540b5815a 0x102c2028569042e 0x232c32b836108ee)))) (q (q (q (w 0xaa403782e304d2 0x152c2bd84d10b6e 0x23ec16883db0ade 0x23c04980e9011e) (w 0x174c40783d5016a 0x15c433182a9016e 0xcf419d80ad07b6 0x16dc35740ad8382)) (q (w 0xcf42b786510c5e 0xf6c2bd84b903fa 0x2b605680950382 0x4c205ac26d04a9) (w 0x15bc317857b08c2 0x15c433182a9057e 0x24c36c40b787b6 0xcf419d80b7011e))) (q (q (w 0x198c1548063057e 0x2b40e083db0ae2 0x99403987d2815b 0xaec1f3885905fe) (w 0x15c433182a9057e 0x2de0e0872d07b6 0xa8c2d186870bad 0x198c26282bf00c6)) (q (w 0x1dc05b82a90ae2 0x9c15f82bb00ae 0x1cb42b886630482 0x18bc154887f05a6) (w 0x1de0e083db0ade 0x1f4c0bf84bd1069 0x23c11382250eba 0x1e142b8824100ee))))))) (q (q (q (q (q (q (w 0xaa416980270ca2 0x1cb41ed856f0c5e 0x2b410581c1015a 0xaa434a40778b86) (w 0x220c10a40ad80ee 0x32409d40b7881e 0x51405e40c5840e 0x5e40bb80eb0162)) (q (w 0x10f42358079031e 0x16dc0ea83db0af6 0x128c23282b900ee 0xcec138826508ea) (w 0x89411381c1067a 0x1d9c10a40b18a4a 0xcec13880b0817b 0x2c60e08337067a))) (q (q (w 0x63c1b48147073d 0x1dc15c81d707ee 0x155c31b857b087a 0xf6c2b888590976) (w 0x70419d833d07ce 0xaa403b8693015a 0x32405880ac8193 0x2c603b82a90d26)) (q (w 0x15ec23082b90219 0xf6c2b7862f05a6 0x2b605680b10552 0x1dc05682a90d25) (w 0x2b60a180ea80ef 0x184a058c33d0db1 0x3361e580c980ee 0x1f72074c2090275)))) (q (q (q (w 0x1fac311410d8526 0x1b141094131866e 0x12c425b866308be 0x3a60f280e8828b) (w 0x185a0a7c4291101 0x222c28e417f878a 0x7061e3860a837b 0x198c15f8063032d)) (q (w 0x1f74289851501aa 0xaa40e08241012a 0x3342e982250192 0x54c26641c18c06) (w 0xddc00e823682a7 0x8160cb801d86f2 0xad40e0839101e6 0x7fc31041c18192))) (q (q (w 0x7060e085c28413 0x1dc0e081b30c25 0xca43fb41b38b86 0x2f60ff80bc8383) (w 0x62a105c0750365 0x10a4295422d8c92 0x10f412f42378682 0x1a2c109426989a2)) (q (w 0x1294255862f08be 0x1d404a862d0427 0xa8e38e87328527 0xae618882ff0a75) (w 0x174a15dc77f073d 0xd1c3fb42e38526 0x6cc0eb82e286b7 0xb5a066c615019a))))) (q (q (q (q (w 0x1e415f82bd10a6 0x12dc34186630d8a 0x5d415481a50962 0x145440c80a685c7) (w 0x2392202c09308b2 0x7dc45b4465885e 0xcec0fe82e288d7 0x122e006818e85c7)) (q (w 0x204a255c0751089 0x1e60ba80790696 0x1a0c24981d30c59 0x11643ff81f703f6) (w 0x29419a86350dde 0x33420e85f8896f 0x25417144bd8192 0x12f419b841685c7))) (q (q (w 0x1fea25ec0cd0192 0xf2c2e944c38972 0x12f4266c4ab098b 0x32225ec0c90366) (w 0x6cc1718503898a 0x1334066820b07e2 0x140a105c0c90366 0x82c19b81b30956)) (q (w 0xb8e04780a48417 0x133610588710191 0x16c419482910525 0xaa425b407980f2) (w 0xa4604a84ab00ea 0xf1414880790bfd 0x3340d9820b099a 0x18f203cc4bd0192)))) (q (q (q (w 0x1b5416a40cd81ba 0x37c11286848417 0xa441df850c8523 0x118408e80a68523) (w 0x84c105851d0dbe 0xaa404a81750c46 0x6f4311420b80ea 0x29c41d84568527)) (q (w 0x1b7c06b811d0926 0x84c1008203034e 0x2540ba8899028a 0xa4208ec0750552) (w 0x82a0a2c0df044a 0x6f442b411d823a 0xcdc01c82928417 0x10f40c7421380ea))) (q (q (w 0x4ee0e3813a8523 0x101404e88d105a5 0x141c33184610c5e 0x2c204ec2a90a22) (w 0xaa416b82d30126 0x18bc0c581790eba 0x2ac22c84570d06 0xa641aa40b18602)) (q (w 0xc06217837a838f 0x10041d282070275 0xe8c19683fc8277 0x24c0158292865b) (w 0x182c3e584568057 0xe8e01c83c70156 0xe9a1d2c03908b5 0xe8a13cc3fd04f2)))))) (q (q (q (q (q (w 0x5fc2fc82a9066e 0xe9e1ea85d28747 0xaa40a2817f023a 0x15fc058864e823b) (w 0xe405584590cc6 0x1f2a058c5ad03aa 0x13f418d84a50676 0x2741bd85230c9e)) (q (w 0x87c113842f0852 0x82c39a8093011e 0x8ac120803902ae 0x2e41f882a90c16) (w 0x474058834d0652 0x27603a817f0746 0x16e2058c2f3015d 0x1b64374409d813a))) (q (q (w 0x19940558297011e 0xe41d282130056 0x12fc2fc82a9066e 0x16e404e8417083a) (w 0x276194822a8057 0x622015c02b0b85 0x344461411d81ae 0x82e0a08780828b)) (q (w 0x5f2109c1051091 0x7bc3644005800a 0x7bc043819482fb 0xdcc162823885e7) (w 0xb84161827b07ca 0xc6e20e832307fa 0x1bba09dc1e90275 0xe442741e9812a)))) (q (q (q (w 0x16f441f85d886e7 0xf2c1e282a90c22 0x1d7415f43a3878e 0x18c431780970fba) (w 0x116422b833b0cc6 0x7f404a83730526 0x16e41548039098a 0x2aa03cc0790746)) (q (w 0x1e40644293806e 0x81c38880c480f3 0x3262a88386818b 0x1b821d1c69f08ad) (w 0x1bb21d2c0630d0e 0x43604a810d077e 0x185a0d8c1b10749 0x6c42e980950262))) (q (q (w 0x184c03c802b0bf2 0x1232098c613078a 0x1fbc37041b182f6 0x184c015813100f2) (w 0x1dc03c80750366 0x4cc0e5887c8057 0x23c32180a480f3 0x18a405241318562)) (q (w 0x63c07384fa8367 0x24c16a43a58e1e 0x1016472821687cb 0x16e220bc07f0d01) (w 0x37408d445b8872 0xfc04280c68237 0x7340ec8490894b 0x20f4114867c8957))))) (q (q (q (q (w 0x9dc11c44b781ce 0x12f6007836e84ef 0x15ea266c1770315 0x130e04a83df0986) (w 0xf7c1d5838d1129 0x3e404a86510fc6 0x1e2207cc0950c62 0x6ec471438d812a)) (q (w 0x1f940af88e10286 0x18bc44381a7109e 0x15bc25c8461087a 0x5d433d83df0af6) (w 0x1fc3824143812a 0x63c09e821a80ff 0x90c31541bb83a6 0x109c3ea44fd805a))) (q (q (w 0x143626a822e8a07 0x962288c08b0e6d 0x24c09a451384d6 0x13f604984fc826b) (w 0x207a261c4c30c25 0x130c2e14523812a 0x35c40e44c3874e 0xf1c261452b81be)) (q (w 0x150601585e28987 0x14aa2a8c3cd0b61 0x130c30b452b82ea 0xabc16a44c3879a) (w 0x1de22cbc33b0aaf 0x168643283550e8e 0x22d22d1c0990ebd 0x18c2a145b78e26)))) (q (q (q (w 0xfce24983f28a87 0xd2e052834b0fc9 0x16ee0ba8101104d 0x115c341862f0459) (w 0x16ea116c0a508b2 0x21dc1f045bf812a 0x160e2c1825a8b9f 0x1bb40d383bd0191)) (q (w 0xdba064c10d0782 0xd2a070c0e10452 0x2384217410d812a 0x69a1a5c06700e2) (w 0xdac1df836110d2 0x19447082c7043a 0x1e24054806300d6 0x15ec23084b9012a))) (q (q (w 0x15bc31785710c4e 0xd2c24845ff87c2 0x1e2405481fb03ee 0x5d404a88870b82) (w 0x15ec21e84610972 0xd2e1f0856f0c5e 0x404064c0950191 0x40412080c88c13)) (q (w 0x180c2ff85ac8193 0x55c40483970646 0x1bd41b945ff83ce 0x18a639c88a68c47) (w 0xffa13cc32304f1 0x1704439462d8646 0x18f63c683c10c6b 0xd5a321c4ab10e9)))))))) (q (q (q (q (q (q (q (w 0x862186c29b061a 0x190c0fd816982d2 0xfb430e86f28c87 0x1ac3e9464f855e) (w 0x99401c84390152 0xd601a88c88ccb 0xff40e483970b6d 0x15222dbc0df07fe)) (q (w 0x13e41d2820b030a 0x6161ef857b087a 0x142a0b4c1ff02d1 0x16dc2e1420b8482) (w 0x20e42d6450b8c06 0xbdc1ff45b78b86 0x1d8410d466b86a6 0x15bc2688461102a))) (q (q (w 0x21741ef80950af6 0x19f60e486170b72 0x170c26185bf0c15 0xeac08085ce8b7f) (w 0x83c1e684150c16 0x174c04a85bf03ce 0x185c33e832f0f2a 0x193c25d43ab8b72)) (q (w 0xd5443288e50d6e 0x18bc3288667042e 0x15bc2bc816b09a2 0xcdc1ef84f90af6) (w 0xeae1d585b90392 0x16fc31f80630329 0x11843ca85d3036e 0x16e41ec83e30af6)))) (q (q (q (w 0x105419b866a882b 0xf8c2bc86670756 0x21ac18e43ab8bf2 0x105601887d2863b) (w 0x1c0207bc03101ed 0x1adc1aa45bf8062 0x1bf22e7c6510c5e 0x15ec23082650fa6)) (q (w 0x118407b829707be 0x15e433388650af6 0xd4c1aa82fd07be 0x18fe1ef85790cce) (w 0xf7c2bd84610cc9 0xc3431f8331066a 0xf7c2bc86670b72 0x193e14b83548c7f))) (q (q (w 0x19960ec816b0435 0xec620681630761 0xb6226ac42309a9 0x187412083bd0896) (w 0xcc417e83528cd7 0xb5404a885c85fb 0x108414b886d055e 0xeac1ec802b07e2)) (q (w 0x18bc432863f069a 0x199c1aa83530ade 0xb221d5c3e30af2 0x2a403182d10ea2) (w 0xb2c17280390872 0x15ec230834d07b2 0xcac1f1857909de 0x18fc1d585b90b5a))))) (q (q (q (q (w 0x18fe14d82648757 0xabc23b84f1106d 0x152c317861d0cd6 0x11e445f84f489e3) (w 0x187433583b9055e 0x19f6328854b0c5e 0x1cec25081610f6d 0x3c1174681909a)) (q (w 0x2202342c25b04aa 0x954138868509ae 0xf6c2bc84ef08a6 0x904110868084ab) (w 0x15e4277856f0a96 0x1a160ea85268443 0x10ca343c0950fcd 0xb62345c07100ce))) (q (q (w 0xc34440835504a2 0x94600580650852 0x1a1a172c2e50ead 0xc361f1857b08c2) (w 0xd4c16a82af106d 0x199c2b7862f06aa 0xecc38a46878af2 0x1a1c19a856f0482)) (q (w 0x109c211855d0a3e 0x19c0fd88e110d2 0x221c05481a700e2 0xac1f88095014a) (w 0x12e420183ab0232 0x15bc317857b08c2 0xc36186817507c6 0x199c2b7862f04a1)))) (q (q (q (w 0x15ec23080a90af2 0xb942d6451f87c6 0xf64165851f0b86 0x18bc25c88e1069a) (w 0x118405280a90ade 0xc3404a83e30af6 0xdec47384f885cb 0x7ec21788690f66)) (q (w 0x221c03381a700f2 0xc3604a81750696 0xc342e384211071 0x238400582510b62) (w 0x25405285230152 0x10f431786510cce 0x15bc2bc84b908c2 0xf6417283e30af6))) (q (q (w 0xb961d58119069a 0xc361de82cd0705 0x18bc30e865509e1 0xeac08c802b07e2) (w 0x15bc2bd843d05ca 0x15e4333835306aa 0xac424e438387c6 0xb64005802304a2)) (q (w 0x94605480a505aa 0x12f21c1c3830b85 0x182a25ec70101ce 0x112a1c1c4c30706) (w 0xb443e9800d098e 0x10f423087890156 0xf842b7854b0af6 0x19c47b42d188fa)))))) (q (q (q (q (q (w 0x15bc31782d100e2 0x201c1c342d187c2 0xb441de82cd061a 0xb3625082650aba) (w 0xcdc120822104a9 0xf8c0158331066a 0x464166829b0706 0xcd419b82e50756)) (q (w 0x15bc2a583830662 0x130c30585c307c6 0x956172885c8443 0x15bc230862f04a1) (w 0x1762128c3e30af6 0x199c43282e50cfa 0x9541f1856f0af2 0x79a166c3ab0232))) (q (q (w 0x72429381f50d12 0x10841ff42d1835e 0xb341a683d905a2 0xd4c12882f70116) (w 0x9541f185790cce 0x8840c083ab0056 0xe5c3a6854884a3 0xb942e942cd8802)) (q (w 0x2410385c48707 0x20340c9808101de 0x20843e882d107ff 0xcdc12a85d9035e) (w 0x88417283ab04a2 0x9461ea860a8443 0x21ba110c3830442 0x6ec0c781790126)))) (q (q (q (w 0x754036818b014a 0x15ec21e846109a2 0x122c055425587be 0x11840ea806d04aa) (w 0x9561ef857b087a 0xa84117816f1141 0x128427a850109ae 0x5be12c825b04d6)) (q (w 0x10ba150c33d0676 0x7e421a875905c6 0x118426885270436 0x5ba168c3e30af6) (w 0x18741de82af0f6a 0x10cc3c3416f8542 0x232411487b50876 0x9ac1b088cf0e76))) (q (q (w 0x8bc04984d48543 0xa842d480f70152 0x210410586d704d6 0x121c23082410072) (w 0x19442a5862f0af6 0xf8c2bc84ef0ade 0xb9611085f885c7 0x189c2bd843d0a15)) (q (w 0xc8c2dc83dd0ae2 0x158c1d9438385ca 0x8a43da80fd085e 0xd84467884d0e76) (w 0x210410586d71086 0xac12082e30192 0x13bc2b7854b0c5e 0x20e42dc83e30af2))))) (q (q (q (q (w 0x5bc30b42e38706 0xac2e185d307a2 0xe436b816f8482 0x88412085b90192) (w 0x18bc2bd848706ca 0x15e4277856f0a96 0x136a1c1c2e307c6 0x2a411783ab8fa6)) (q (w 0x9ac2d6843b81ee 0x16e401c820b0dae 0x15ec2bc846109de 0xd94015824107c6) (w 0xb8e17183831072 0xe410582a10dad 0x121c30186171082 0x13bc328862f0af6))) (q (q (w 0x15bc2a585b90af2 0xb8c20c824107c6 0x27c06242a185ca 0x3541ac80090c52) (w 0x6643e28151002e 0x21c068807f018e 0x5bc21d85ad03de 0x82c36b821d04d6)) (q (w 0x88401585d30072 0x118412083650646 0x152c317857b090e 0x185c44b857909de) (w 0xf8c20c856f0b72 0x5e17282e30542 0x182a03fc7590955 0x102c3944017802e)))) (q (q (q (w 0x5e4213409f909a 0x102408483c308ee 0x112c04f4109870a 0x22520a8c3610482) (w 0x2540fe816f84c6 0x15bc328857b0972 0x9241dd863484c7 0x7e43998657081a)) (q (w 0x18f416942a183fe 0x15ec21e838105b2 0xb8e2b7854b0c5e 0x42443980710e1d) (w 0x1ccc32b830d0492 0x7fc0fc83610816 0x1e3404784ac8213 0x12bc34e83af0b82))) (q (q (w 0x15ec21e84130f0a 0x15bc328854b0c5e 0xc34038883c861b 0x19442bd843d095e) (w 0x1704232430d8ade 0xb5616a86490562 0xdbc2a482730309 0x15a4472837b01ca)) (q (w 0xb5404782cf085e 0x101c17183870492 0x189c2bd843d0542 0x19442a5862f0ae2) (w 0xd841f182630ade 0x39625e81ff03f2 0x27c0a8878d08f5 0xcc358409f9082))))))) (q (q (q (q (q (q (w 0x464120809f02a3 0x74c038818a813f 0xf0423b8443084e 0x1ca430e866b0126) (w 0x21042a5857b087a 0x6161f1856f0c5e 0xb32139c2b110a1 0xa8619581ef010e)) (q (w 0xb3612088411161 0x170c33882a10bfd 0x4641a583230c2e 0xa863cb801705ca) (w 0x208429381c907fd 0xa8430142cf835e 0x118408480e48543 0x15c4313857b087a))) (q (q (w 0xf8c131856f0a96 0x23c02f40e586c2 0x84054405f8562 0x426049824902ca) (w 0x15bc2a583af1099 0x2bc02f42d587c6 0x119c21781870306 0x149c0e5837b0a5e)) (q (w 0x118426884bd0432 0xf8c2b886270af6 0xb54084868506c2 0xcec19e857b08c2) (w 0xfc408c80e5061a 0x17e1f1856f0a96 0x15e4277862f013d 0xf8c2b7854b04c6)))) (q (q (q (w 0x174c16785c2813f 0x98c02f809f015f 0x92438a405f87c6 0x17c301409f8126) (w 0xe2202fc2a1002e 0x3962a587150342 0x18bc38a840b05b1 0x2541f1856f112a)) (q (w 0xabc14782368213 0x1f74394871500e2 0x152c04a838d0e4a 0x15bc31788410482) (w 0x5dc03c418387c6 0x8840c1879680f3 0xcbc062859c8307 0x21cc20681d302da))) (q (q (w 0xe2404583b700f2 0x194438a884b013e 0x18bc42082410a96 0x27e0ab81390ba6) (w 0x1e413481d310e5 0x150c12c4139887a 0xe1c09c802d014e 0x102c1e083bd075e)) (q (w 0x118439488570e2a 0x194c2bc84ef0a96 0x2104120857b0972 0x4e61f1856f0c5e) (w 0x15bc44d81ff0309 0xf8c2bd84b90ca6 0xd9404f813a82af 0x38c405409f8ba6))))) (q (q (q (q (w 0xe1c166887300e2 0xcc12c40e38482 0x1c84217813b8446 0xefc13481d306f6) (w 0x27c1d7840b01c6 0x24c03c81570676 0x21042d680d10272 0x10f426883230482)) (q (w 0x9542bc84ef0c5e 0x15ec25c865306ca 0x60c1f1856f0a96 0x5c02f82e50232) (w 0x14a409d842680f3 0xabc147834110aa 0x1c943ee871505b2 0x2104120854b012a))) (q (q (w 0x38e3cb809f8c5e 0x15e4277856f0442 0x1714004413987c6 0x20840d7880f0102) (w 0x2bc2e985c303ea 0xf8c03c813904c6 0xe9200bc01700be 0x5c305405f8126)) (q (w 0x3e203cc4c3002f 0xf342de40af83fa 0xadc217887481f3 0x1544052806500d6) (w 0x19c430b406b81f2 0x1344191806b0392 0xbcc1f1857b08c2 0x6dc04a80af00d7)))) (q (q (q (w 0x15bc03c8017033a 0xf641ca82e507c6 0x10ba07cc017074e 0x116a09cc7590dee) (w 0x20e42ff413b80c6 0xc8c30b84190ce2 0x3e408c807905ca 0x1f8c19e867e82af)) (q (w 0x7f432288ab0352 0x5c1be809502ae 0x15ec25c80f90232 0xe9c1f1856f0ca2) (w 0x237403540f9802e 0xf640ce81b7012a 0x7241728079002e 0xf640ce81b7032a))) (q (q (w 0x4ec00b83a700f2 0x185c05787cc80d7 0xf341ea85d3071e 0x5e00b80f900d6) (w 0x1ae317854b0599 0x125203cc0170c25 0x184a057c1710882 0x182426240f98796)) (q (w 0x1fac3e3413b8482 0x55e19b80950966 0x6220c1c1810985 0x11dc07384430396) (w 0x2642e0810b10d2 0x10f435f8097034a 0xf7204cc1750972 0x3ec07f40e78ace)))))) (q (q (q (w 0xa141de82d281ff 0x16140d341858f6a 0x5d4033807101fe 0x80c08282a281ff) (w 0xcc0ba88c6830f 0x1e243a98521003e 0x656474840e8313 0x1cc055800f0581)) (q (w 0x14dc331853f08c2 0x80e18f82f4836f 0x2e054800b0149 0x8860b581db0905) (w 0x88e0ed81cf10c5 0x8de2a3876f0919 0x294055801f0aed 0x77c08e42558f7a))) (w 0x98e17d8264823b 0xaf400f800f0ac1 0x9a605280ab0582 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(2,93702598165064096694992915),(3,180326417072145),(5,18790662149),(11,139102516093015),(12,68916889244796382031904925),(13,103366442524805),(14,1044961021859758229),(21,16979255381),(26,1333121018059104261),(40,6493974569610130817159),(45,1270064574820999191),(46,3088713),(47,762601592786743232667771396116),(48,117110270566547),(53,1022569605905532865072076996612),(59,8120885333),(60,139104865656919),(63,274744867983368198),(65,99516339626118),(75,1396163717401862163),(76,8782535928677774469136868375380008),(78,1153060607928680605),(79,124833692506833000094949431),(86,10773348932546904498180),(87,2140043014223769698320),(88,1270067325613342747),(90,1477231810236170308),(91,7748786737422446591969367220011068),(93,1441203012210237461),(94,14094753694022032130095),(98,67102135271650004267352209),(100,56630687752233),(102,6287861431433450082987026082316294),(112,1603336999258103813),(113,15238487854838012706903),(114,124825649622825273462874167),(115,3121273),(116,1148517422460141725),(118,732948758531360015135107252228),(123,153934379589637),(124,1499256),(127,983018085083682111700768989205),(132,4686017986907825815607),(134,391846156621488148),(141,6004321182253595136336352428212229),(142,11363757328498919055401),(143,4021840617514677665836),(144,1333088032240345093),(147,1531279404348096565),(148,10920963408737201324040),(152,51682885140499),(154,153937466695687),(155,4648863265240792809516),(156,1824111782659244038),(157,136896110583849),(161,36573769570976976991485972),(162,1013428127954239645),(167,29319956398883712532529156),(168,180326685523973),(169,138554371514557),(170,8744747577974843482260),(171,572013784035156023),(178,1612345298226036774),(180,175930383654953),(182,175925887344657),(183,63478284034711521827191134588122882070),(190,1139511872942481555),(191,2039934),(193,15502860341),(194,108211478892374324280942662),(195,38387896273771052065546287),(196,544982837938790420),(202,115465624213971494951698470),(213,215426352397781691466688806934),(216,1783455692431409196),(217,423386198426435604),(219,194069977014277),(221,1441321209106374676),(222,188567720722440),(224,9445872500154973225117),(225,126941712344346214680379418),(226,1135011022027194523),(227,1585320401457242129),(240,1387177408264028189),(241,68727597416507),(242,103915996954781),(243,139100905971886),(244,3394592769464886288404),(245,55617265986644105547751509),(248,1139536614571483293),(249,175925887311889),(257,140202431127709),(258,8560320691076481851556),(259,12819292332),(260,1720444885033271343),(261,1477237308465381417),(265,13209264929289064030255),(272,562974695184695304),(273,38388006886672702141603886),(277,1153060607593136285),(278,3468379732013882720276),(282,1044961021926867077),(283,14611532850166615474222),(296,1499238),(298,102769025298838902803120148),(303,53175367061161308051770947012514693126),(305,15053106167432971141196),(306,224306412503116),(308,102769025258302657396310036),(313,188022797295635),(315,125358352932996),(316,9445872501804441968849),(318,1711436584052031547),(319,16913375373),(325,14093884498192559104071),(326,68629144009654251201440942259461283910),(328,1950091627557322772),(329,18790645777),(330,9445746396616225054880),(335,14020966716625669029933),(338,123709689569425),(345,14757823148216879308818),(347,153935319212039),(348,37782363340203724858834988),(349,4021840609816753848364),(354,120960776315013),(360,314473343194533639701951201284),(374,12281954406),(377,1139527816062607517),(380,208915598770235),(382,1585320401255981085),(384,2250741493062791380996),(391,990909029164687517),(393,224855832305670),(397,1139547610023633080),(398,37480131907821365579317276),(400,139102919516317),(403,8302034751047790600349),(406,1153060608197370013),(417,972895727079120967),(420,4464575975086398824489),(429,9445881507354093748381),(433,1878056575655616589),(435,167681563672652),(440,14093884496543492988990),(441,1261055728110870548),(445,222105442885678),(450,1612345298024652847),(464,1720444884026376251),(465,1265541735216627734),(466,93091014622874453569339398),(469,178676478173188),(472,945896811412547758550583722047),(481,1878068121400131634),(498,1540282755446358023),(505,4095636594410358423596),(509,15385147558008279416877),(514,1819630179841441836),(522,1842020079101992969),(523,1139529467276009619),(529,213856219611140),(530,12544222866021097381908),(531,216055242866692),(532,218254266122244),(533,4612100396326377136148),(534,124824616366432827151122451),(535,222652312633348),(536,175930384293947),(537,224851335888900),(538,222105241526313),(539,15385147558008749203476),(540,8120508436),(542,3547445),(543,1860056471401062438),(544,213858904293420),(545,216057927548972),(546,25389360799404313821626372),(547,3252501),(548,1396146124343336982),(549,886453927976544622506294968343),(550,15237452008780970213426),(551,3252503),(552,1540278906819895303),(553,66526963794000),(554,175930383663151),(559,3514649),(560,3547417),(561,3186971),(563,3318043),(564,3350811),(565,222105577119788),(567,3219749),(568,3252517),(570,3350821),(572,3252519),(574,3350823),(578,216195324652470280),(579,3547433),(580,19042574141505591390339090),(582,217707194990636),(583,126035017979635242799349786),(584,222105241501740),(585,224854020571180),(588,14811038588914363713847305),(590,25389360799403214108672004),(591,213861052039244),(592,216060075294796),(593,220458121805900),(594,66498779238544706290983045),(595,3579091736498750930966),(596,1031427681043259561),(597,222105442828317),(598,2140029502323630850052),(599,1720444882952634419),(603,13135468944695324999685),(604,3547447),(605,222657145061452),(607,12080291861),(608,37478951172067865758367772),(610,2039862),(613,25568968752),(614,1387141674538803220),(616,3547457),(617,238052791263291),(619,3252549),(620,3318085),(622,1878069770868924493),(624,572024229194088508),(625,3285319),(626,153937332477957),(627,15053002578593220976646),(629,3449161),(630,3481929),(631,3514697),(633,3318109),(634,217709342736460),(635,3318111),(636,8120664112),(637,762589200042650530362150666244),(638,6308945927),(639,3542180230654153293840),(641,6003845798770920023015486570676228),(642,38388006882169101574660118),(644,102770058244436240212721684),(646,14315123807345938309124),(647,201764276387884),(648,828762940978290711),(649,1477225213166403592),(651,3449175),(652,1013430876867567764),(653,1544804499364626526),(656,544968543817842708),(658,37480242601799905253621788),(659,8120680508),(661,51509349549918677013035279974718914564),(664,1787976885586771972),(665,25703202876),(668,436899746759098376),(669,3320765255823988736044),(670,14648255077280829849604),(672,16980279383),(675,1711543788650594349),(677,3383655),(678,3449191),(679,3481959),(683,1540282755714834454),(685,1720444882952609847),(688,3136320334185749331972),(693,414377899525832712),(694,7221379674953011468425913254453316),(697,563017031751532604),(698,1139534415213011092),(702,1032498819066746063026261762116),(703,15384967400829514850324),(705,43985162911752),(706,218256749289476),(709,13909417040410885677094),(710,1720444883154198590),(713,1585320401457291293),(715,1540300897656692758),(719,940944446718709457690255130700),(720,14611406643272297988125),(721,11437373169107428777991),(729,1711436586065633325),(730,1603338098971279396),(731,1153060607122374684),(733,4464575966839457521686),(735,153935184994309),(743,124834577955048839111696463),(768,945824576877196547209141010476),(772,463918595073040425),(782,1540287703718486098),(783,12618036870511105556559),(784,1720444885033271358),(785,26296165957184563393626132),(786,1720444882952806462),(787,3416421),(789,423386198426435592),(790,1153060607929000124),(791,3383639),(792,3383607),(793,279253416017051656),(795,3416445),(796,4612172460519632535612),(797,4612235513113774637133),(799,1837521980321570894),(800,2810137),(801,1819630175009447965),(802,1860056471401062422),(803,12655038443398636167190),(804,1540282755446104086),(805,959353042293014660),(806,1396149973036736534),(807,193520556818511),(808,3383679),(810,169330361147421),(811,1612349146651205702),(812,3137657),(813,192970331111500),(814,3579091739247999860758),(815,4686022494356415168604),(816,210562987049040),(817,3416405),(818,175924880678941),(819,3514721),(820,13209454080476299665487),(822,1720444884831944759),(823,3137857),(825,1387138925356941332),(826,959370087072440467),(827,117110136283270),(828,544968543817842724),(829,544965795038658580),(832,886403153092134329877170602060),(833,3416373),(837,224853684822022),(838,3173083187703512612868),(839,1531292599561445461),(840,8120680496),(843,1842126184927125512),(844,572010484828921904),(845,4612231000717047078932),(848,572025880273715260),(849,1396185707164614694),(850,572025878327296055),(851,201766424133708),(852,4095636601008770613294),(853,1724930340168548422),(854,436900846270726152),(857,4612235510914550038588),(858,1387141674270367780),(860,187472101801992),(861,175930383720496),(862,108210298332287599078989862),(863,1396149973036736550),(864,4686022487209388245054),(865,3121495),(867,1400667318371532822),(869,1139511872942481541),(870,3579091739247999860806),(871,1711437685778645084),(872,1396185707164639270),(873,563017030878871612),(875,180325276237865),(876,3320796782121629925382),(877,136901614182452),(878,14020088513049064480837),(880,10469679125),(881,1333121018595975206),(882,1481731012152557588),(883,10920936392636995239944),(885,1265559329550417942),(888,999917878961037335),(892,1396146124611698710),(893,103374594950219899986845703),(894,18790817814),(895,1711436586065690677),(896,153935184723973),(897,2810153),(899,62870636653085369849487502),(900,4649007398023202455628),(901,1720444885033271351),(902,175930249486384),(908,7674638264415596716168),(911,66497856833787026402869393),(912,38387490413869084560539692),(913,1860043277261791270),(915,107606942186589563183054925),(917,1612398074918617126),(919,572025880273731646),(920,14362140743),(926,1711437685778513980),(927,1720444885033402430),(928,1135033560404377661),(929,15237452002731642806327),(930,170428463505427),(932,1585336894333083733),(933,103374594950228149008785430),(935,193520556802127),(937,8120336392),(938,13208332681418425950249),(940,222653050953734),(941,14094708658021262041135),(945,13023973324872827199510),(946,1585335794821406800),(947,1720444884831576111),(948,4686035998008270356540),(949,4575283473772683313201),(950,4575283472122811891761),(951,208915598639163),(952,8120352776),(953,1603340847884836932),(954,115465033918169381509677135),(955,1824027674583752780),(958,30829748465705265861550086),(961,309514329703929954547395837996),(962,210015244501051),(964,8120352788),(965,855785096552431751),(966,1612345298225651719),(967,1761334),(968,14094897809210108289103),(969,1783495277937418316),(970,1499262),(972,1585335794821480533),(973,1585335794821341201),(974,279256165937201174),(975,20871364656),(976,1720444885033402462),(977,959367887847800989),(978,1585447395251576900),(979,68727597301805),(980,66526963810396),(981,13209309965288424849455),(982,1603350193599430733),(983,99143944944950097314693188),(984,1396172513025081391),(985,6287802010311564371225781291073540),(988,881501563282706316697627066372),(989,1477236208819552264),(991,563016480049487932),(992,828762947890700311),(996,1603411766250586180),(998,3375225),(999,100615448576132),(1000,12282159236),(1001,224855966539780),(1003,1603340847884836900),(1004,572025880273862718),(1005,1531276106215890964),(1006,1540278906820018231),(1007,3088695),(1008,544969643463712806),(1010,1387141674270367764),(1012,1531277205324726301),(1013,12655038445049581330454),(1014,66525151657992),(1016,1139547610023633044),(1017,4611965271844411818006),(1018,1720444884832075831),(1020,1396185707164614678),(1022,18790662161),(1023,1837521980522930254),(1024,138554371571901),(1026,4685968444013859700798),(1027,1648386740299874343),(1032,175930249560117),(1035,1387137825308483604),(1037,139103052406805),(1041,68727597416477),(1042,828762948495523990),(1044,12618144956902162350135),(1045,136351858475049),(1046,1477240606530576454),(1047,27204004159657838140555282),(1048,14093884498193632993367),(1049,1585336894333091927),(1052,1153060607123431581),(1056,188023401275411),(1059,1396149423549374502),(1062,1612349146651205719),(1067,1540287703248683030),(1068,15385147574503235821645),(1069,1387177408666705956),(1070,2089014),(1072,1720444884026613847),(1073,38386900045993434027507756),(1074,193520556818509),(1075,126452360929359),(1076,30829305680793252013326340),(1084,11363649242107862130708),(1085,29017651170518961356374044),(1088,1783478785128718412),(1089,1648378493358686257),(1091,1396163717401862197),(1092,1261054628464869384),(1094,10920936392637465042952),(1096,4686036005155699957847),(1097,28715308994614063085436932),(1098,1697904892972613687),(1101,15237582618667923464254),(1102,31131795439656287464644612),(1103,13909417045359224873001),(1105,1711436585126027349),(1108,544992185599803414),(1110,1711437685778645052),(1111,572017632325853239),(1113,572025878461734967),(1116,153935319040019),(1118,1396149973305188390),(1119,14093884496543895789647),(1120,1878056575655444533),(1122,1540300898462031959),(1126,13134536697925339521029),(1129,1585447395251560456),(1130,13135667103081949831245),(1131,210015244632123),(1132,1711436585126060123),(1133,1711436585125765173),(1134,69827109027895),(1135,1585320400853270605),(1137,30829748429675369062522886),(1138,222109872152620),(1141,193522435891277),(1142,792375319181330021054232731685),(1144,1261055727171174407),(1147,123625283092460846325055492),(1148,1387176309222187044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733670,get4 s2733670 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733670 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a40108023070d 0x21c28c40238f1a 0xf7c3ef84488543 0x8425642a38d22) (w 0x6a400580a902f6 0x1d1423082a3034a 0x861ef857b0972 0x1722166c6590eb5)) (q (w 0x215a167c5cb0056 0x115c341862f0caa 0xb5603680a508b2 0x48a171c1d70cf1) (w 0x121c06d87d70282 0x36e2b886270af6 0xcfa05ac2710169 0xb961d681238cb6))) (q (q (w 0xe8217ac2890a75 0x1e7c0d2430d8402 0xc543df869a863f 0xa8619282a08683) (w 0x10bc157833b07c9 0x1d403680670632 0x31218cc4f300e2 0xbfc1fc40a18142)) (q (w 0xd2e0ba87f2818b 0xd660348073085d 0x3021b7c0391111 0xc9416140438086) (w 0xb0e20d835a8183 0xd6e29083bb0ae5 0xe41c1c0950ee1 0xb5e1dc82d6870f)))) (q (q (q (w 0xe3621a846b0431 0x1eaa1cac067084d 0x1aa1d0c361070a 0x188a035c033005a) (w 0xa5c25343a782ea 0xe8c05443cd866a 0xe2a1d1c02d020e 0xc7c1de854f02ba)) (q (w 0x1ec40fd81ab096a 0x1b9a0d5c095020a 0x94054431f8072 0x50427c438b805a) (w 0x2443b841498292 0x5d417143e5805a 0x30c0e280c685c7 0x31e135822e8187))) (q (q (w 0x1da20e2c59f07e9 0x153435e422f866e 0x4fc10b43ff8972 0x16541ff8590880f) (w 0xb421443ff881e 0x8fc36c44098066 0x187c29d440b848a 0xec61d884108827)) (q (w 0x20ba050c0cf0141 0x86202cc2ef00b2 0x7f401088dd027e 0x10661f1857b09a2) (w 0x82023c04700a5 0x1c41ca4021827e 0x616141818480a7 0x19ea1cac3370b9d))))) (q (q (q (q (w 0x106e3808071001a 0xb6416983bd0895 0xa02213c54b0c5e 0x186a020c2330082) (w 0x1fb2119c5e700ee 0xac2f842818072 0xba4354443b8bca 0x1044207815d051e)) (q (w 0x19442bd84d1042a 0xf9c37f82750ade 0x15c431b81d70e7a 0x15ec25c86fa8893) (w 0x10a2225c56f0c5e 0x1a9a22dc0f7026a 0x1a841fb80b704ea 0xf9c1fc82e907ce))) (q (q (w 0x15c431b857b09a2 0xa3c1ee856f0ca2 0x114205bc7d90e5e 0x201c32b44518782) (w 0x1e0c1aa416582ca 0x143a232c86506a6 0xfda23bc883059a 0x11ee0ed82150282)) (q (w 0x2d4367826f1059 0x15e427785710c6e 0x1b1c0d440b587b6 0x18b2241c2a9012a) (w 0xb84060448b883a 0xf3611e83cc8183 0xe8a151c1fb0545 0xe403543a38122)))) (q (q (q (w 0x9fc0aa80c280d7 0x5b60ed816c82ab 0x12ce1f482e907f1 0x12d62f5802b0bbd) (w 0xdb225ec29b11bd 0xb84161436d827a 0x7f41ff42c3864a 0x7f429987f487ff)) (q (w 0xac00b85e08987 0x13563ed8122898f 0x1e82144c2890515 0xe22142c287050a) (w 0x9620b1c15f02c6 0x962063c25b018e 0x19041b7428b8db2 0x82a1b7c2a910ae))) (q (q (w 0x23b21c4c2a90dca 0x112a26dc4b909a2 0x144416c444b803e 0xcdc317889b0e46) (w 0x1e2216cc7cd0482 0x190c2178759011a 0x15ec23080f709a2 0xbc0b844f187c6)) (q (w 0x1d6424a875309e7 0xb342558441085e 0x23426884b90d76 0x15ec0e681d90122) (w 0x7661f188dd0832 0x762180c41b0601 0x76620c809109e2 0x42c23e85651105)))))) (q (q (q (q (q (w 0x6fc42388d706e2 0xdc423b410b8982 0x12e41f387d9039e 0xf8c2b786510af6) (w 0x1944085813f03fa 0x244180813f0ade 0x134435d82cd0832 0x11840fe84b90e8a)) (q (w 0x76446e83e30af6 0xc06195830e8217 0xc3e17f831109fd 0x2aa189c31309cd) (w 0x82220ac0a5082a 0x144c12d4419866e 0x15742af84a10812 0xcdc45943b38766))) (q (q (w 0x73c0bd879c88ef 0x18c4317874a892b 0x14ec26985948943 0x132c2d944d38c02) (w 0x5a2265c1db02d6 0x19bc20c44e78cde 0x36411044f182d2 0xa5c11e86ac81b3)) (q (w 0x1a3211ec4d30443 0xabc36644d3848a 0xd3c2c144ff8662 0x1f4c219840909fa) (w 0x9941cf88a2869f 0x52445645018ab2 0xd4413783f48a17 0x1bc40d443518616)))) (q (q (q (w 0x12e40fe8101113e 0x158415f450f8af6 0x9c613886dc8a23 0x1272289c08d0f65) (w 0x804247449d8242 0x168a247c3ef02f6 0x19243ce445188a2 0x1ad228cc7eb066e)) (q (w 0x192a26dc43d09b6 0xee43604085810a 0x4921dcc3370cba 0x10f406686730146) (w 0x23404884b9090e 0x1f842dd857b0402 0x1502066c10107c2 0x2444494125802e))) (q (q (w 0xab4155800f04d6 0x164c05283570156 0xc2403784250fd2 0x15c4331857b08c2) (w 0x8061ef85790cce 0x185212ac74f04a9 0x22040e34425824a 0xae415e41c784ca)) (q (w 0x39e07388ac8573 0x77c4568147031d 0xc76432831c8a3f 0x1bfa263c4c70bd9) (w 0x34406145218776 0x19c298834e8187 0x17c052434f80e2 0x6d60c081b480bf))))) (q (q (q (q (w 0x62a249c1db0925 0xf242f745218a42 0x18ec17d823c8a47 0xcdc1f3822f09e2) (w 0x9941a78414847b 0x219417d829709ea 0x170a1a7c35306aa 0x2040cc40038006)) (q (w 0xcc619885568103 0x117c31b84cf053d 0x125214fc1db08b2 0x56404c441583ee) (w 0xc8c13c835e8133 0x9e62b685c282b3 0x32e025820f0195 0x32c07481e50085))) (q (q (w 0xee2021c07d0166 0x48a03ec09503fa 0x139425640b3851e 0x10c40b48745056e) (w 0x7f426884b908c2 0x2ee05d80a48197 0x2a2091c30904a9 0xe2c43442558812)) (q (w 0xac4058842c8613 0xe9c06e852b0a7a 0x123424880ff08ce 0x18c40d380fb0c5e) (w 0x1432058c175012a 0x47405840dd893e 0x1232058c17503c2 0x5d408e87e501fe)))) (q (q (q (w 0x47620e81c081ff 0x170a0e0c1fd0695 0x1c4053401b8036 0x142c47241e18066) (w 0xc8e12084268563 0x170a150c2a10b85 0xbec27f4087810e 0xe9e19a864e8697)) (q (w 0xf040bb815b0825 0x6ec17d88110436 0x10dc31784cf0316 0x116422b845f0d06) (w 0xc2c21b43b983ae 0x2aa209c4590772 0xbec35943b98772 0x904084442787d2))) (q (q (w 0x10b603681ba8213 0x86c37f813d11f1 0x170a0a4c1d30292 0x64c2e140ef81de) (w 0x65e0cb85c28327 0x170a0ccc1990b85 0x6442e1419b8336 0x22604485c28323)) (q (w 0x170a078c0f10b85 0x3cc2e141af835e 0x6e60c081b881e7 0x170a0f7c1ef0b85) (w 0x1b2c2e141ed83da 0x7960f285c28437 0x170a0f3c1e70b85 0x642e1445f8afa))))))) (q (q (q (q (q (q (w 0x119e3d185c28033 0x170a24ac6770b85 0x20e42e140838106 0x7ae0f585c2893f) (w 0x12fa074c0e90b85 0x12a42e144ad8302 0x81610285c28953 0x170a179c2f30b85)) (q (w 0x19d42e1417d82fa 0x5560c08154897f 0x170a180c3010b85 0x60406140818102) (w 0x10e02185c28187 0x3e007800d0a11 0x6062f283c70bc1 0xf9c20780b30c41))) (q (q (w 0xa14144825a8167 0x60401585ec8513 0x79438f80e88303 0x124e0e7849281d3) (w 0x4c2267c8650c01 0x18dc290413180ca 0x5441cf44f18d06 0x124446c8553085e)) (q (w 0x5ec05a87210882 0x6a40d28381020e 0x15c431b87d9075e 0x12e43a2857909de) (w 0x15bc32886210af6 0xc0c172410787be 0xb9635087d90e5e 0x77417283170d41)))) (q (q (q (w 0x68c1df875485cb 0x5041b644418a96 0xae015861486db 0xe7a06bc0d70251) (w 0xfe437f812984ea 0x1ddc23244ff83ae 0x14263c8853a88cb 0x4a21ffc10107fd)) (q (w 0x4cc42d88db01be 0x15c431b857b087a 0x49e2b081268253 0x85c2b886370561) (w 0x4ce1ef857b09a2 0xbec0a084310a11 0x1bfc05e84f90616 0x13441f381d70e7a))) (q (q (w 0x199c2b786510af6 0xd4a0a0c3df0af2 0x1a158c33305f6 0x1a42003c3e300ba) (w 0x1d4149405d880e 0xaec14788d6880f 0x943264509823e 0x9ac134450b8d7e)) (q (w 0x1f2420042698582 0xa0c3dd43b7876e 0x1bc0f4428384ba 0x7a601583150552) (w 0x238a0d9c0950365 0x1c3430a43158a16 0xeb419e828c8803 0xa16328862f050a))))) (q (q (q (q (w 0x312146c4a90b71 0x24421140c587d2 0x9c346408d811a 0x124c3b3845487d3) (w 0xac425d82650266 0x15ec26883e70f36 0x15e4333856f0ca2 0x3cc2dc413387be)) (q (w 0x12e404c86be81e7 0x115614783f28133 0xeec25784a98fea 0x10b40ad84fa8777) (w 0x7c268843d042e 0x1d4c3c484f90af6 0x10b603681d507be 0xcfa1a0c06f0681))) (q (q (w 0x5c167426184c2 0x13a410542cf8b96 0x109e2598426895f 0xac63c882b10c01) (w 0xaa0c0c4c70301 0xebc0c344b390b2 0x13ee0fe8518830f 0x13c2110c3350441)) (q (w 0xc1c18744f183ae 0x2f61f380bc861f 0xa12074c0cf01d1 0x1cc0074285848e) (w 0x8e1b08022801f 0x16e2077c0ef0b71 0xe3c2dc43918722 0x5ce0b985b8871f)))) (q (q (q (w 0x16e2095c12b0b71 0xec2dc403d807a 0x3c607885b88077 0x16e20d7c1af0b71) (w 0x43c2dc412d825a 0x44608885b8821f 0x16e2089c1130b71 0x4542dc40f581ea)) (q (w 0x143636d85b8822b 0xe4a097c12f0b71 0x4640dc43938232 0x46608c81b48373) (w 0x104a037c06f0245 0x8410b412383ae 0x35c45641b58d22 0x3cc1bc40d783be))) (q (q (w 0xd6e0eb835a83bf 0x18e20b6c16d0809 0xe7614d830b073a 0x8dc0b8830b038d) (w 0x14c2148433092e 0x109c1d2807100ce 0x71e408815b03ae 0xeea057c767015d)) (q (w 0x6940d4817b02c2 0xe842148236874b 0x23dc2b242378046 0x152c3408165055e) (w 0x59631788410482 0x7f43fa85b30749 0x78443443a587ce 0xa42014c0290482)))))) (q (q (q (q (q (w 0x10b43a9857b001a 0x3603681d507be 0xb2c0c180170301 0x62c00880ea8303) (w 0x110c0e8817710b6 0x94281417788de 0x12dc0538179113a 0x10f423080df10f2)) (q (w 0x1b8c01c85710c4e 0x632012c57b090e 0x8d206fc06702f2 0x238a07ac38f01ea) (w 0xcbc2c5416182c2 0x19441d241798a1e 0x15c42b784b90c6e 0xe6c39041838af6))) (q (q (w 0x65a0c5c3170606 0x26412f418d81e6 0x142c10a80970f62 0x13440fd817509b6) (w 0x19ca04bc43d0972 0x133200ac0150026 0x11ac45e409983a2 0x1420eac16b086a)) (q (w 0xebc39f40518076 0x2104204423583fe 0x92437588f084bf 0xe1417a42498126) (w 0x1c8420786570f42 0x592148c3e706c2 0x1eb40a8825b030a 0x18bc2a5806b09de)))) (q (q (q (w 0x15c42b785790c4e 0x64a0a8c3610482 0x3be0d781ed01de 0x178c03b83cf0bdd) (w 0x6ee0dd851282cb 0x13fa0f6c2eb0899 0x3ae07584750ab2 0x154022804904cd)) (q (w 0x13c2022c2a5008e 0x216a023c0990576 0x1c409b83eb01d6 0x125c0b8879b008e) (w 0x13e410b815b02ee 0x10f40a485790cce 0x15ec26885710c6e 0xd02023c1d707be))) (q (q (w 0xe5c1bb404983ba 0x12602485ac80ab 0x1a5c235804f0d21 0x118414c82650976) (w 0x4de14e83df0af6 0x1623c80050851 0x83c025817302cd 0x10e2025c3b50226)) (q (w 0x11b40764113895a 0x486090808d0146 0xfe41fb83110575 0x5de0e8827c82cf) (w 0x74621783591171 0x3fa0b5c16b0f4d 0x7dc21e84b903ae 0x75c26d40ff83f6))))) (q (q (q (q (w 0x1ec40dd80a4841f 0xdc24c41bb82ea 0xec01e8008806f 0x1f940e581ba8077) (w 0x161437c403d8836 0x3fe07f820e8377 0x37a107c3cf0c2d 0x49c2388409015a)) (q (w 0xb400783390f26 0xa5c1298510815b 0x3c01680ad06aa 0x12b425e87530312) (w 0x10f4165820f0bc6 0x199c2b886630af6 0x2ba007c3e30af2 0x3a056c4310266))) (q (q (w 0xeb4402400f8226 0x137a06fc339052e 0x184a029c24b00a6 0xe3c1bb41138792) (w 0x3ae11380ea824f 0x62614b8661117d 0x92e15682ab0815 0xb02050c3450141)) (q (w 0x92c36b42538d72 0x117433184ed057a 0x92e01c825308b2 0x174c125824d0ea9) (w 0x198c2a582bd077a 0x2ac2b5845908ae 0xf5c2e8424b8072 0x94e12a8880849b)))) (q (q (q (w 0xf34132868b0459 0x1a2c1dc422d89fa 0xcd444082650812 0x1c1a12ac2410696) (w 0x48c380414b8296 0x8b43e9868b0066 0x62427e830b04ca 0x75c1f38337045e)) (q (w 0x63c0a380ea8067 0x18dc278857f1182 0x10ba075c1d70d06 0x1aac206402f805e) (w 0x51e1f9865e8247 0x59a116c1150359 0x25416a41678c6e 0x17bc1e3860b0ba6))) (q (q (w 0x16b407c81130c26 0x8ac0b9812e845f 0xc741a9412f8722 0x182c0ab817e8457) (w 0x17bc2fc84c5078e 0x5620abc1130c26 0x4ba0acc62d017e 0x30415383750076)) (q (w 0xff414a835f065a 0x122c04e80bf0222 0x105c20e832902b2 0x2163f8808505c2) (w 0x21418d83cb0231 0x184c11781570c2a 0x44c2f7802b0bc6 0x129c345863e810b)))))))) (q (q (q (q (q (q (q (w 0x2540d983a3079a 0xe74246409d82ea 0x1c4033842904aa 0x4341d181ab082a) (w 0x21740eb8175012a 0x1cc41a580330c2e 0x184c1e3860b010a 0x217205fc1130bde)) (q (w 0xcc30b80bf013a 0x182c04287310696 0x44c2f78613078e 0xa6c29c40338bf2) (w 0x2540e0409d8616 0x2fc1618616817f 0xcc08985ef098a 0xce0428613045e))) (q (q (w 0x2fe1e3813b0c15 0x13d436c840904ad 0x215c3ba830f0126 0x14542c784071082) (w 0x1cc4075845909d2 0xbfc18883e70552 0x75c2f780750856 0xcc2f183c70c16)) (q (w 0x30630980850226 0xcf4433851b0c39 0xdbc1c4808f0db2 0x30412480750552) (w 0x182c1f3842b05fe 0x75c03a82a9078e 0x44c2f780330bc6 0x184c0bf8613010a)))) (q (q (q (w 0x21619c81888067 0xcf41d682470245 0x123447181ba8183 0x4f40ad81f707ca) (w 0x134427c86b5042e 0x118420d843d0972 0x43601983df0af6 0x1b4435d875b0629)) (q (w 0x15ec25c84d103fa 0xcc1ef856f0ca2 0x4340e981cb0c2e 0xdec46e8616821b) (w 0x1c403383a3085e 0x13440ba803d0f62 0x15ec21e84610972 0xf6086803307be))) (q (q (w 0x185409283d70bdd 0x15c431b81410ba6 0xf430b803307b6 0x3c2f1403d8bf2) (w 0x9c029400f8066 0xb1c10e82810f4a 0x10e437e80631036 0x199c277857b08c2)) (q (w 0x17bc00783e10af2 0x1852013c033024a 0x185c01380538282 0xf41f085710c6e) (w 0x1b421c40278066 0x134c140410d8066 0x18c03382c7043a 0x11842df84390dfa))))) (q (q (q (q (w 0xcc06683e10af6 0x4942f7800f0656 0x14c08685ad0066 0x15c431b80270c2e) (w 0x17e4019803d07c2 0x19c0af8308801f 0x25444381a700e2 0x9e01981750286)) (q (w 0x19c049825309f9 0x11c0ad805f038e 0x10040eb88110292 0x1184268840311d6) (w 0x15c431b857b087a 0x17bc1ef85790cce 0xcc30a800f079e 0x15ec25c8461004e))) (q (q (w 0xf3c2f7818107be 0x183a013c033001e 0x19c0a7403d898e 0x10e44758135069e) (w 0x199c2bd84610b7e 0x185401983e10af2 0xf3c01385ef0302 0x1852013c033001e)) (q (w 0x594023c5ef002e 0x14e019800f079e 0x135c12f8701018d 0xe9c1a584f50d02) (w 0x18bc2bd846111d6 0x199c277856f0a96 0x90401983db0af2 0xf3c20180530bde)))) (q (q (q (w 0x9c0078165056a 0xabc06e400f8066 0x9e01981e11152 0x10a2007c00f0bf1) (w 0x962029c4790236 0x24e06e84f50a62 0x28e05183ab018d 0x182a006c00d0065)) (q (w 0x15d42f140cd87a6 0x1e5206ec06300ea 0x49c301805f017a 0x63c2e9839701aa) (w 0x1344305814309e2 0x15c42bd843d08c2 0x75c1ef856f0ca2 0x17e01981250c2a))) (q (q (w 0x1bfc301836904b1 0x55416b802d024e 0x354068802910d2 0x25417186f9012e) (w 0x15ec23084b90c16 0x15bc31785710c6e 0x75c1ef857909de 0x16b419281250c2a)) (q (w 0x1c403185e3001a 0xcc03b805f00ce 0xa600780cd0bde 0xa601482510ba5) (w 0x1a2c0bb85590251 0x12e41b984510162 0x18dc2bd843d08c2 0xf7c2b7862f0ae2)))))) (q (q (q (q (q (w 0x14c2aa405f8066 0x9413a839f011e 0xd6c40b84f1014e 0x121c230857111e2) (w 0xcc1ef857b087a 0xc62029c05f0072 0x35c45688e504ea 0x15ec24384490d42)) (q (w 0x15bc31785710c6e 0x19e0eb803307be 0x52a04bc1170f15 0xfc13380c3009a) (w 0x25c0048041094a 0x185c101820d054a 0x14c031815500ce 0x34403083250b3a))) (q (q (w 0x340eb85ad03e6 0xe402f85d30372 0x178c2bd84d10052 0x49403b83df0c2a) (w 0xf6430580cd0bde 0xa6019800f069a 0x8fc13684d50c49 0x96412e82bf0582)) (q (w 0x51420480150bc6 0x1d14152848d0f66 0x7f419081d30396 0xd340ba87b10fca) (w 0x15c4331843d0972 0x15e4277856f0ca2 0x342d683cf0c2e 0x17bc06e82930b3a)))) (q (q (q (w 0xf6c2bd8461001e 0x1e3c00ac0330052 0x1d4075403f8bde 0x3441ae82dd0bc6) (w 0x75c35082f7068a 0xfc30a841f07ce 0xf3c30b800d0b5a 0x15c400783d90bde)) (q (w 0x1f6201fc03307b6 0x147c390853b02c6 0x18bc14288c5016a 0xcc04c82410a96) (w 0x5dc1fd82908083 0x23dc43d80930782 0x994038806d04be 0x231405a804109ea))) (q (q (w 0x18dc2bd843d050a 0x13bc328854b0ae2 0x18bc42082410af2 0x10601983db0ade) (w 0x49403b861501c6 0x15bc007834d007e 0xa41ed857909de 0x7c4301403f8066)) (q (w 0x167401283290142 0x3414988170b5a 0x542f785d301ba 0x10f4230800f024a) (w 0xfc01983db0af6 0x9ac0518026801b 0x10436b8151030a 0x8d43ca40158416))))) (q (q (q (q (w 0x9421b82750576 0x15c440b809909e2 0x75c2b78651087a 0xf6c2bd80ff0ba6) (w 0x1cc400a40258066 0x1d403883d70bde 0x185407f85d3004a 0x152c277803f001a)) (q (w 0x15bc2bc84610c5e 0xcc01483db0af6 0x17b2006c00f069a 0x962007c611079e) (w 0xec200ac0a907d2 0x1682012c55f0f26 0xb3c2eb40278812 0x136401680c68053))) (q (q (w 0xce23684730846 0x1184052801f0ea5 0x17ba00fc3e30af6 0x5cc38c403f841e) (w 0x3f40ff81948083 0x23c017404d875e 0x7e05280ab003e 0xbe2d883cf0b49)) (q (w 0x17b2029c30b04c5 0xe643b9405f849a 0xbfc059406784e2 0x1944144406d8622) (w 0x1c62bc84ef0ade 0x1d642688c50e41 0x7f4080817907c5 0x7f401084fa8127)))) (q (q (q (w 0xeca010c0950d32 0x39427788410662 0x15bc2bc81fb0c5e 0xf3412083db112a) (w 0x4543e04097812a 0x18c24a82170f12 0x6bc146818d0392 0x2661f1857b09a2)) (q (w 0x90405480130145 0x118401c820b0872 0xf8c2bc84ef0af6 0xd3421085b68143) (w 0x169a051c00d07b2 0x29e0068421093e 0x29c058c2a10b59 0xf3c1ec81d90146))) (q (q (w 0x5c01f80a3801a 0x11e023878f0c2a 0x76441582f30b4d 0x29e006819d07b2) (w 0x2c600681d90162 0x184a05ac0470225 0x6442454047808e 0x2f600687f10636)) (q (w 0x18bc3158535004d 0x9042e98829012a 0x16b430583370262 0x143417983cb0bf2) (w 0x2f405a85ef078e 0x2fc0068615008e 0x5fc02380b50bde 0x54c1bc4027808e))))))) (q (q (q (q (q (q (w 0x9c1f8838f024e 0x1102023c00d01e6 0xec02040b58c62 0x21c192804301d2) (w 0xee00680d3068e 0x11ec09981e3015d 0x15ec26881fd0d22 0x15bc32885710c6e)) (q (w 0x22fc01383e707be 0xf9c1ef856f0ca2 0x17e408585f9004e 0xdc405682188083) (w 0x15ec26881fd08f6 0x15bc32885710c6e 0xfa021c3e707be 0x11dc2fc40418082))) (q (q (w 0x1427a40ad804e 0xe9c3b8800b005a 0x118425c809711d6 0xcc42bc86670af6) (w 0x2541ef856f0c5e 0x10401380ad000b 0x144004402d8bf2 0xa840ec85ac8083)) (q (w 0xb4006803f0bde 0x5ec121816080a3 0x1fe4250847b0352 0xf9c08481fd0fea) (w 0x15ec25c84d1012a 0x15bc32885710c6e 0x53402040ad87be 0x9ec13f83a90102)))) (q (q (q (w 0x49c07a804703be 0x27c069860b071e 0xfc43fe80ad0b3a 0x15bc04a834d01e6) (w 0x15e4277857b08c2 0x144006802707be 0xa9401d402d805a 0xb601686128077)) (q (w 0x1f640f1807107e5 0x40407d81a1001e 0xe421c87710242 0xf742bd848702d6) (w 0x12a4385400f801a 0x1061f381690862 0x1944020837d001d 0x76c2bd856f09a2))) (q (q (w 0xfc0fe852707ba 0xe1c016802706ca 0x9bc08f400f805a 0x106006849c805b) (w 0x1aa2007c00f0c25 0x14c17d847d0646 0xd441a983a70832 0x15c431b83371062)) (q (w 0x15e4333856f0ca2 0x3c2e9404787ce 0x1c6006809880a3 0x113c03d80010135) (w 0x1dc42468057088e 0x10e40b581690862 0xe41f1857b09a2 0x2e415a807b801a))))) (q (q (q (q (w 0x1440388027007e 0x1ec0174081801e 0x91401980ec805f 0x3dc02f868d0716) (w 0x10e40548057005e 0x15ec24384610072 0x341f0857909de 0x9c15a83650102)) (q (w 0x3c028807107aa 0x3c050860a801f 0x1c41ea82b506ca 0xf24007c61300a2) (w 0xddc1188800805f 0x14341c8819306f2 0x3c01383f101e6 0xbc2f74027801a))) (q (q (w 0xbc0648026805f 0x9e00783c70c16 0x124c27080d911c9 0xebc25d82650fa6) (w 0x2141a5809d0c56 0x90401c83371122 0x9c2e9402f87ce 0x9c1e5800e804f)) (q (w 0x9e02a86ce801f 0xc3408087911105 0x85c21a81d5037e 0xce2b181fd0d76) (w 0x1a5a028c00f0bc5 0x1ffc214849b09e6 0x156c3c887930eee 0xc1c18284c1037e)))) (q (q (q (w 0x5c202ac00d027e 0x9a409b83590936 0x1543d483570672 0x804166813f0122) (w 0x1d240da82170e8a 0x12e426881fd0d76 0x15c4331857b08c2 0x15e4333856f0ca2)) (q (w 0x59430b805587be 0x185a02fc00f00a2 0xadc27281d10066 0x1184328866700be) (w 0x15bc2bc84d10972 0x59402883df0af6 0xb2019c5d3001e 0x1e441a983570666))) (q (q (w 0x14fc2c4859507ea 0xf9c35281db0196 0x1dbc2a3838c805b 0x118431b82b703a2) (w 0x14fc29b81b709a2 0xce019861280bf 0x66a038c6370389 0xc1c016407b803a)) (q (w 0x178c0158522805b 0xe441024081801e 0xcc00780f30a1a 0x8440b34085801a) (w 0x121422c829f03f6 0xc1c37e84150c66 0x154c03840998072 0x264090808d0902)))))) (q (q (q (q (q (w 0x12f414b870905e2 0x17c03987650f32 0xb408080c90496 0xf1c3058365010a) (w 0xcc2e98081060e 0xb6006800f0bc6 0xce006800f00f5 0x65a02fc00d0325)) (q (w 0x340cc4071801a 0x206006808680f7 0x7ba042c00d0111 0x3410d4087801a) (w 0x23600681e48113 0x9e204cc00d03cd 0x3422f409b801a 0x660068018813b))) (q (q (w 0x1302056c00d0911 0x3422240c3801a 0xe0068002818f 0x6a064c00d08cd) (w 0x340f5401b801a 0x34e00680ec8197 0xa8206bc00d02f9 0x3425f40d9801a)) (q (w 0x38e00687b881bb 0xbca072c00d0601 0x3404140eb801a 0x3a600680e88107) (w 0x3c2076c00d01e5 0x340d740f1801a 0x3d6006828c81e7 0x3ba07dc00d0319)))) (q (q (q (w 0x3409040ef801a 0x24e04985fa801b 0x142205ac1010169 0x140424980e7018a) (w 0x15bc32885710c6e 0x76c22a40c587ba 0x2dc39787d9039e 0x5ec00682b881cf)) (q (w 0x360d181a90782 0x134425c81d50429 0x99424980b30b2a 0x4041d783ad0976) (w 0x3f618882ff03fa 0x11fc283847b0019 0x2d207fc4c90b02 0x22c07f843f0686))) (q (q (w 0xebc0fe81010352 0x3fe1f383ff075a 0x1042084c02d0bf1 0x9a086c3ed05d2) (w 0x15bc31b865100da 0x3c2f183df0ae2 0x154a013c1fd005a 0x1b61cf805b08c6)) (q (w 0x124415d84f704c1 0x70a088c47b07ea 0x73c17c81a500da 0x444385406d82f6) (w 0x18dc26485950ede 0x45e25886310972 0x12cc23d806d10c5 0x41426485810972))))) (q (q (q (q (w 0x128428e85150a2e 0x7f412088570906 0x7a4154809507ce 0x32036c8b30676) (w 0x15c43318349047e 0x152c25c82130202 0xe4446813d0ade 0xf7c2bd8487063e)) (q (w 0x3c00e807a801b 0xb2c0138615010e 0xa4c2ce401d81da 0x4ac0318083008a) (w 0xc8402f807b025a 0x11840768615010e 0x4241ef857b01a2 0x760ec85ad003a))) (q (q (w 0x314188876f0221 0x1cbc11a847b10ce 0x194400e83e70fb2 0x15c42b784d10c6e) (w 0xb41b283df0af6 0x178c1be81fd0596 0xca00ec113001e 0x121c043831f01aa)) (q (w 0xe4c2bd86150b5a 0xf7c00681d91056 0x178c0fe836507b2 0x2d2006c37d001e) (w 0x22c22b82db0476 0x40437086330156 0xebc07e8116804f 0xf9c1ff80ff10ce)))) (q (q (q (w 0xb7c013811d0c2a 0xe41a2800d0c26 0xb41b2837d003a 0xb2c00785e30212) (w 0xb2c01f80cd03fa 0x182c1b2806c801b 0xac03b8613078e 0x184c0bf800f0bc6)) (q (w 0x178c00685ef00ee 0x40c069400d801e 0x71200ec4750866 0x9e2ac826505fe) (w 0x7603980690039 0x10cc3e981bd1081 0x9c36188c4805b 0x89c10f802d04ca))) (q (q (w 0xf9c06082490712 0x12ba016c0390552 0x23da019c4b304e2 0x1cc154801d0e06) (w 0xcc013401d80d2 0x3600685d2804f 0x123c234805b0ff1 0x14ec132817b039e)) (q (w 0x17bc1eb800c8067 0x16e028802b008b 0x6b4087808d0091 0x15ec268821703ea) (w 0x7243c483df0116 0x3cc07d806301ea 0x3e402d8051001a 0x3c1194049801a))))))))) (q (q (q (q (q (q (q (w 0xe5417e84ce80a3 0x179202dc651066e 0x3c1b285e10142 0x124022800d07aa) (w 0x4d4462828a80bf 0x161c230862f09d6 0x7401385890b02 0xe4120802d00d2)) (q (w 0xaa4060804906ca 0xf54306802b07ce 0x17c0228077001a 0x1440b28612803b) (w 0xf2c022800f003a 0x1643a1400d801a 0x234c1b086690ab6 0xdc08580c30ea6))) (q (q (w 0x4fc021860703b2 0x199c10b87450eb6 0x12e42a5865109de 0x15ec2b7857909a2) (w 0x7f4001869107be 0x1c2cc400f801a 0x1db42294007801a 0xdfc003836b0ed6)) (q (w 0x211c18683710216 0x163409f80c307de 0x194435d82170eb6 0x15bc26884b90c4e) (w 0x7f4001857b0ae2 0x33c1ef800d043a 0xcac04380e50032 0x1e00683f10172)))) (q (q (q (w 0x156c3a184a30565 0x30c1b088d501be 0x163408581d90b52 0x1aec02e87450eb6) (w 0x12e431386510cce 0x15c42b7857909a2 0xc46e83e30af6 0xfc4003800d03fa)) (q (w 0x11944724007801e 0x4cc057869103fe 0x23ac21885b30f22 0x18dc2bd84d107ce) (w 0x199c2b786510ae2 0x174a007c3df0af2 0x42c24007800e 0xdc24681390152))) (q (q (w 0x11843a2875b0956 0x73435d813f0972 0x184a000c1fd042e 0x332003c5e3000e) (w 0x31c00880130b6a 0x29c00080370ea6 0x19442b886270bfa 0x12e416687450ade)) (q (w 0x2443488217027e 0x15ec26881fd036a 0x342ee85f507be 0x1d4c00885b48003) (w 0xd8407080370452 0x1244147842f07e6 0x4218870b0fb2 0x6d4166813f0122))))) (q (q (q (q (w 0x189c2688691042e 0x1d142b786510ae2 0xf7c2bd84b903fa 0x17ec2f4800d0bea) (w 0x22000c0070b9a 0x1c2003c0dd0036 0x2008c08501e2 0x264003401387ae)) (q (w 0x81c0d6810f022a 0x17ca003c0f301de 0x443e88007001e 0x17c42f5800301e6) (w 0x3400080130bb6 0x3c1eb85e8801f 0x137405940018002 0x1eba007c6630d1e))) (q (q (w 0x1494296836309c6 0x19b43fa828f067e 0x7f417b810d076e 0x174a009c2250c4e) (w 0x66006800300aa 0x211c18683810625 0x30c3dd87530506 0x1741f282cd006e)) (q (w 0x13bc26886bb042e 0x15ec25c87450af2 0x15bc32881d903fa 0x26a00dc22507be) (w 0x6c41580930026 0x3c2d385fd010e 0x7f417381d9044a 0xad400c85f50b9a)))) (q (q (q (w 0x13bc2b886270cc6 0xf7c2b786510af2 0x2a2007c00d0002 0x115c1aa8219009e) (w 0x7f432287630992 0x3e00786128033 0x2606b80890011 0x1852007c3d7001d)) (q (w 0xc02a401d8196 0x3c2f880010bd2 0x1f441164027801a 0x3bc0448009040e) (w 0x3cc2d2801d01e6 0x9c2e5800300de 0x15e423086630cce 0x17a41ef857b0ae2))) (q (q (w 0x400785f10bd6 0x343014001801a 0x629180008007 0x21942cb828706cd) (w 0x1d8c323835502e2 0x13ec00c813f02ba 0xcdc34c88af03fa 0x2092004c001012a)) (q (w 0xb62007c0f3021e 0xf5401e401981e6 0x6616580290032 0x416580070875) (w 0x10ec07980110fa2 0x18642ea80010596 0x1e00080090032 0x24000804707bd)))))) (q (q (q (q (q (w 0x242628613000e 0x115c05d85ae800f 0x3ac03e81fd0992 0x25441586190c8a) (w 0x2619b819d0042 0xb4c1c080db0159 0xabc2c6886103da 0x15bc328862f066e)) (q (w 0x116c27a401986c2 0x76432802b0456 0x941f980350851 0x661f688610032) (w 0xe544198865003a 0x5a409a82730f0a 0x121c31786510cce 0x15bc2bc84d108c2))) (q (q (w 0x186430383df0af6 0x2403c800d066e 0x16a004c0070002 0x8aa00ec66502d2) (w 0x5a41ca88650032 0x8409a82731066 0x19443338785003a 0x134423084870c5e)) (q (w 0xf742bd856f0af2 0x2430a84b50bca 0x1c19b82cb0056 0xac2004c00d0002) (w 0x15bc328841902d6 0xf9c2bc866706a2 0xcdc1ef85710c6e 0x139c10440198002)))) (q (q (q (w 0x124c0298146803b 0xbc11e8221039e 0x1814265801d0072 0x41f383370032) (w 0x260048007001a 0x2400380bf0001 0x1e01485d48003 0x1bf2004c4250c25)) (q (w 0x42fc4019811e 0x12e416686908003 0x761ef81fd0af6 0x32403087cf001d) (w 0x16140d8400f8022 0x233435181a901b6 0x7f41b08101009a 0x15c4313857b0972))) (q (q (w 0xf742b786510a96 0x43403982368023 0x137401980e709aa 0x41a68823003a) (w 0x198c230872f051e 0x1f642b786510a96 0x15c431b84d108f6 0x15ec25c874507ce)) (q (w 0x760fe800307ba 0xf0c16d819f0e55 0xcc08382ef0116 0xd84172823500ce) (w 0x1cbc147832f069a 0x19442a586270972 0x134423d87d90ade 0xf742b886370af6))))) (q (q (q (q (w 0xb7400181fd07ce 0x86000801d0bc6 0x8405b83d30e81 0x400e85e301b2) (w 0x178a00ec3f103fa 0x17bc2e980a30036 0x17bc1eb86150006 0x21c009809c8037)) (q (w 0x178c2d682250022 0x174c41580b103b2 0x17bc1ec8001069a 0x13bc2b786510ae2) (w 0x185400183dd0af2 0x139400a40118036 0x15c2ba85e3044a 0x67421c877100c6))) (q (q (w 0x185400d80390022 0x15ec23085ef0002 0xc1ee857909de 0x4400e878e8023) (w 0x462f781130bde 0x2540fe816f0305 0x15bc328857b0972 0x4e001801107be)) (q (w 0x125c3ac801f02e1 0x7e41b684430922 0x15ec230852709f2 0x441ef85710c4e) (w 0x1ac3a940158006 0xd840ce801500fe 0x13441d084610046 0xf7c2b7854b0af6)))) (q (q (q (w 0x1cfa00ac0030022 0x194425081a90702 0x5b40b8401b8c62 0x88c25d82150936) (w 0x141c2a285b30e4e 0x61c00d84c90b02 0x7f404a800306c2 0xcec19e82a907ce)) (q (w 0x1d200dc0111166 0x19c2b7854b0c5e 0x15c4313863707ce 0x76001801107ba) (w 0x4d40ee80f705a1 0x7e1ee857b08c2 0x10a402080310ea5 0x121c246877d0032))) (q (q (w 0xf742bd8461026a 0x5a4218801f003a 0x16cc2bd84d100ee 0xf742b8863707ce) (w 0x6600980110006 0x3c2d6801504a1 0x6400985d301e6 0x184c03b85e30012)) (q (w 0x405e80098022 0x1a940c584c2801f 0x182c0ee84150da6 0xc1f38009078e) (w 0x4e0fe8011012a 0x9dc193832f0a09 0x20416482c50472 0x7f400985ad064a))))))) (q (q (q (q (w 0x18541708011012a 0x340048001001e 0x1822000c009098a 0x182c165801b0e62) (w 0x178c0158009078e 0x2426280110002 0x27a004c03f0003 0xb2c003800f812e)) (q (w 0x15e4277856f0012 0x1e309800107ba 0x15e4277800f0add 0xf72007c00107ba) (w 0xc003800f02a2 0xe30980010012 0xf44003c0010c2d 0x400240038006))) (q (q (w 0x3e02580e8800b 0x1ff42fb803b0b35 0xf42d58203000a 0x4604a8165079e) (w 0x1672002c0050c29 0x20419287fd001e 0x15ec2308011012a 0x17e42d6816507be)) (q (w 0x59400b8003000a 0x180a002c009000e 0xf043ee824f01c6 0x21a423981a7077e) (w 0x2c032844b0eb2 0x1405280a90546 0x118425c8003012a 0x18bc2b886270af6)))) (q (q (w 0x3400483df0ade 0xbb2002c6130ba6 0xe00080050006 0xe00183c5000d) (w 0x174c01c8383007d 0x184c1e880010006 0x8617078a 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h16 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h120 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2733670 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1566,(R (R Z3209 u122 122) u125 125),Z4141⟩,⟨Z495,Z1957,Z3509,Z495⟩,⟨Z945,Z2336,Z3690,Z945⟩,⟨Z1288,Z2613,Z3873,Z1288⟩⟩,⟨⟨(R u1 Z91 1),(R u36 Z1724 36),(R (R Z3315 u96 96) u120 120),(R u1 Z91 1)⟩,⟨(R u79 Z557 79),(R Z2035 u56 56),Z3557,(R u79 Z557 79)⟩,⟨Z1001,Z2365,Z3743,Z1001⟩,⟨Z1358,(R (R Z2777 u53 53) u56 56),Z3944,Z1358⟩⟩,⟨⟨Z286,(R u36 Z1773 36),Z3401,Z286⟩,⟨Z718,(R (R Z2143 u44 44) u58 58),Z3602,Z718⟩,⟨(R u21 Z1080 21),(R Z2406 u15 15),Z3773,(R u21 Z1080 21)⟩,⟨(R u21 Z1458 21),(R u57 Z2928 57),Z4041,(R u21 Z1458 21)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u37 Z1875 37),Z3439,(R (R Z455 u89 89) u105 105)⟩,⟨Z899,Z2261,Z3645,Z899⟩,⟨(R u21 Z1142 21),(R u57 Z2490 57),Z3823,(R u21 Z1142 21)⟩,⟨Z1519,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4117,Z1519⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u79 Z1595 79),Z3227,Z4147⟩,⟨Z505,(R u37 Z1969 37),Z3517,Z505⟩,⟨(R Z957 u17 17),Z2342,Z3708,(R Z957 u17 17)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2619 u52 52) u59 59),Z3879,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z104 1),(R u36 Z1728 36),Z3321,(R u1 Z104 1)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u57 Z2067 57),Z3566,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2371,Z3752,(R (R Z1015 u28 28) u52 52)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z2803 u117 117) u120 120),Z3953,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z333,Z1785,Z3417,Z333⟩,⟨(R u79 Z773 79),(R Z2169 u122 122),Z3614,(R u79 Z773 79)⟩,⟨(R u21 Z1085 21),(R u79 Z2421 79),Z3780,(R u21 Z1085 21)⟩,⟨Z1500,(R u123 (R u121 Z3028 121) 123),Z4054,Z1500⟩⟩,⟨⟨(R u12 Z463 12),Z1905,Z3449,(R u12 Z463 12)⟩,⟨(R Z904 u17 17),(R u37 Z2278 37),Z3653,(R Z904 u17 17)⟩,⟨(R u32 Z1187 32),Z2560,Z3833,(R u32 Z1187 32)⟩,⟨Z1536,(R u57 Z3111 57),Z4124,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1608 32),(R (R Z3234 u59 59) u64 64),Z4153⟩,⟨(R u12 Z520 12),(R u37 Z1974 37),Z3524,(R u12 Z520 12)⟩,⟨Z968,Z2346,Z3715,Z968⟩,⟨Z1326,Z2688,Z3883,Z1326⟩⟩,⟨⟨(R u12 Z155 12),Z1755,Z3326,(R u12 Z155 12)⟩,⟨(R (R Z644 u5 5) u15 15),(R u57 Z2080 57),Z3574,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1044 21),Z2383,Z3756,(R u21 Z1044 21)⟩,⟨Z1424,(R (R Z2829 u53 53) u56 56),Z3960,Z1424⟩⟩,⟨⟨Z400,(R u36 Z1825 36),Z3427,Z400⟩,⟨(R u79 Z807 79),Z2188,Z3619,(R u79 Z807 79)⟩,⟨(R u85 Z1108 85),(R (R Z2456 u44 44) u64 64),Z3792,(R u85 Z1108 85)⟩,⟨Z1507,(R u123 (R u121 Z3038 121) 123),Z4058,Z1507⟩⟩,⟨⟨(R u12 Z473 12),(R u37 Z1910 37),Z3491,(R u12 Z473 12)⟩,⟨Z923,(R u37 Z2290 37),Z3661,Z923⟩,⟨(R Z1205 u56 56),(R (R Z2567 u52 52) u58 58),Z3859,(R Z1205 u56 56)⟩,⟨Z1546,Z3158,Z4130,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3293,Z4165⟩,⟨Z532,Z2020,Z3547,Z532⟩,⟨Z989,Z2351,Z3721,Z989⟩,⟨(R (R Z1339 u89 89) u122 122),Z2770,Z3910,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z1761 u97 97) u100 100),Z3333,(R u36 (R u12 Z161 12) 36)⟩,⟨Z671,Z2135,Z3579,Z671⟩,⟨(R u85 Z1060 85),Z2390,Z3760,(R u85 Z1060 85)⟩,⟨(R (R Z1446 u76 76) u96 96),(R u57 Z2924 57),(R (R Z4030 u56 56) u120 120),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3433,(R u1 Z415 1)⟩,⟨Z895,(R (R Z2195 u44 44) u59 59),Z3639,Z895⟩,⟨(R u21 Z1130 21),Z2467,Z3817,(R u21 Z1130 21)⟩,⟨(R u32 Z1514 32),Z3052,Z4064,(R u32 Z1514 32)⟩⟩,⟨⟨Z478,(R u101 Z1934 101),Z3501,Z478⟩,⟨Z936,Z2330,Z3668,Z936⟩,⟨(R u57 Z1245 57),(R (R Z2591 u113 113) u122 122),Z3863,(R u57 Z1245 57)⟩,⟨(R u32 Z1557 32),(R (R Z3181 u58 58) u64 64),(R (R Z4137 u56 56) u120 120),(R u32 Z1557 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1571,Z3211,(R (R Z4144 u56 56) u120 120)⟩,⟨Z502,(R u37 Z1959 37),Z3510,Z502⟩,⟨Z946,Z2339,Z3696,Z946⟩,⟨Z1293,(R (R Z2615 u52 52) u59 59),Z3874,Z1293⟩⟩,⟨⟨(R u1 Z92 1),(R u36 Z1725 36),Z3317,(R u1 Z92 1)⟩,⟨(R u12 Z567 12),Z2046,Z3560,(R u12 Z567 12)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2367,Z3745,(R (R Z1011 u28 28) u52 52)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2796,Z3945,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z287,(R u36 Z1774 36),Z3410,Z287⟩,⟨Z719,(R (R Z2164 u105 105) u122 122),Z3608,Z719⟩,⟨(R u21 Z1081 21),(R Z2408 u15 15),Z3774,(R u21 Z1081 21)⟩,⟨Z1470,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4046 u56 56) u120 120),Z1470⟩⟩,⟨⟨Z459,(R u37 Z1879 37),Z3441,Z459⟩,⟨Z900,(R (R Z2273 u76 76) u100 100),Z3647,Z900⟩,⟨(R u21 Z1144 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3824,(R u21 Z1144 21)⟩,⟨Z1525,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4120 u56 56) u120 120),Z1525⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u79 Z1596 79),Z3231,(R (R Z4150 u56 56) u120 120)⟩,⟨Z512,(R u37 Z1970 37),Z3519,Z512⟩,⟨(R Z959 u17 17),Z2343,Z3710,(R Z959 u17 17)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2620 u59 59),Z3880,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u12 Z149 12),Z1729,Z3322,(R u12 Z149 12)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u57 Z2070 57),Z3569,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1033,Z2374,Z3753,Z1033⟩,⟨(R Z1367 u59 59),Z2806,Z3954,(R Z1367 u59 59)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1791 u33 33),Z3418,(R u79 Z334 79)⟩,⟨(R u79 Z774 79),Z2170,Z3615,(R u79 Z774 79)⟩,⟨(R u85 Z1104 85),(R u79 Z2424 79),Z3784,(R u85 Z1104 85)⟩,⟨(R u32 Z1501 32),(R u123 (R u121 Z3029 121) 123),Z4055,(R u32 Z1501 32)⟩⟩,⟨⟨(R u12 Z470 12),(R u37 Z1906 37),Z3458,(R u12 Z470 12)⟩,⟨(R Z906 u17 17),(R u37 Z2281 37),Z3654,(R Z906 u17 17)⟩,⟨(R u32 Z1193 32),(R (R Z2562 u52 52) u58 58),Z3835,(R u32 Z1193 32)⟩,⟨Z1543,(R u57 Z3112 57),Z4125,Z1543⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R Z3236 u59 59) u64 64),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u12 Z521 12),Z1983,Z3525,(R u12 Z521 12)⟩,⟨Z969,Z2347,Z3716,Z969⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z2698 u100 100) u120 120),Z3885,(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1756,Z3327,(R u36 (R u12 Z156 12) 36)⟩,⟨(R u79 Z645 79),(R Z2086 u33 33),Z3575,(R u79 Z645 79)⟩,⟨(R u21 Z1046 21),Z2385,Z3757,(R u21 Z1046 21)⟩,⟨Z1435,(R (R Z2830 u53 53) u56 56),Z4017,Z1435⟩⟩,⟨⟨Z403,(R u36 Z1831 36),Z3428,Z403⟩,⟨(R u79 Z812 79),(R (R Z2191 u44 44) u59 59),Z3620,(R u79 Z812 79)⟩,⟨(R u85 Z1111 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3810,(R u85 Z1111 85)⟩,⟨(R u32 Z1511 32),(R u123 (R u121 Z3039 121) 123),(R (R Z4061 u56 56) u120 120),(R u32 Z1511 32)⟩⟩,⟨⟨(R u12 Z474 12),(R u37 Z1911 37),Z3495,(R u12 Z474 12)⟩,⟨Z924,(R u37 Z2291 37),Z3663,Z924⟩,⟨Z1214,Z2579,Z3860,Z1214⟩,⟨(R Z1548 u96 96),Z3178,Z4131,(R Z1548 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3296,Z4166⟩,⟨(R Z538 u15 15),(R u36 Z2022 36),Z3550,(R Z538 u15 15)⟩,⟨Z990,Z2353,Z3722,Z990⟩,⟨(R Z1340 u122 122),Z2771,Z3911,(R Z1340 u122 122)⟩⟩,⟨⟨Z173,Z1765,Z3337,Z173⟩,⟨Z690,(R (R Z2138 u44 44) u58 58),Z3591,Z690⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2394,Z3762,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1449 21),(R u57 Z2925 57),Z4032,(R u21 Z1449 21)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3434,(R u1 Z417 1)⟩,⟨Z896,(R Z2218 u105 105),Z3641,Z896⟩,⟨(R u21 Z1131 21),Z2483,Z3818,(R u21 Z1131 21)⟩,⟨(R u32 Z1515 32),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4114,(R u32 Z1515 32)⟩⟩,⟨⟨Z484,(R u101 Z1937 101),Z3505,Z484⟩,⟨Z941,Z2332,Z3670,Z941⟩,⟨(R u57 Z1248 57),(R Z2593 u122 122),Z3864,(R u57 Z1248 57)⟩,⟨(R u32 Z1558 32),(R (R Z3184 u58 58) u64 64),Z4138,(R u32 Z1558 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1579 u15 15),Z3225,Z4145⟩,⟨Z503,(R u37 Z1960 37),Z3512,Z503⟩,⟨Z954,Z2340,Z3703,Z954⟩,⟨Z1296,(R (R Z2616 u52 52) u59 59),Z3875,Z1296⟩⟩,⟨⟨(R u1 Z102 1),(R u36 Z1726 36),Z3318,(R u1 Z102 1)⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z2052,Z3563,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2368,Z3746,(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2797,Z3951,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z288,(R u36 Z1775 36),Z3412,Z288⟩,⟨Z720,(R (R Z2166 u105 105) u122 122),Z3610,Z720⟩,⟨(R u21 Z1082 21),(R u79 Z2415 79),Z3775,(R u21 Z1082 21)⟩,⟨(R u85 Z1481 85),(R u123 (R u121 Z3026 121) 123),Z4048,(R u85 Z1481 85)⟩⟩,⟨⟨(R u12 Z460 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3446,(R u12 Z460 12)⟩,⟨Z901,(R (R Z2274 u76 76) u100 100),Z3649,Z901⟩,⟨(R u85 Z1167 85),Z2541,Z3825,(R u85 Z1167 85)⟩,⟨Z1532,(R Z3104 u122 122),Z4121,Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u79 Z1598 79),(R (R Z3232 u59 59) u64 64),Z4151⟩,⟨(R u12 Z515 12),(R u37 Z1971 37),Z3521,(R u12 Z515 12)⟩,⟨(R Z962 u17 17),Z2344,Z3712,(R Z962 u17 17)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2643 u113 113),Z3881,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1732,Z3323,(R u36 (R u12 Z150 12) 36)⟩,⟨(R (R Z640 u5 5) u15 15),(R u57 Z2074 57),Z3570,(R (R Z640 u5 5) u15 15)⟩,⟨Z1035,Z2375,Z3754,Z1035⟩,⟨(R Z1388 u89 89),Z2823,(R (R Z3957 u56 56) u120 120),(R Z1388 u89 89)⟩⟩,⟨⟨(R u79 Z335 79),(R u36 Z1819 36),Z3422,(R u79 Z335 79)⟩,⟨(R u79 Z775 79),Z2181,Z3616,(R u79 Z775 79)⟩,⟨(R u85 Z1106 85),Z2435,Z3787,(R u85 Z1106 85)⟩,⟨(R u32 Z1503 32),(R u123 (R u121 Z3036 121) 123),Z4056,(R u32 Z1503 32)⟩⟩,⟨⟨(R u12 Z471 12),(R u37 Z1907 37),Z3488,(R u12 Z471 12)⟩,⟨(R Z908 u17 17),(R u37 Z2284 37),Z3656,(R Z908 u17 17)⟩,⟨(R u32 Z1196 32),(R (R Z2563 u52 52) u58 58),Z3854,(R u32 Z1196 32)⟩,⟨Z1544,(R u57 Z3117 57),Z4126,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z3261 u125 125),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u12 Z522 12),(R u101 Z1986 101),Z3545,(R u12 Z522 12)⟩,⟨Z970,Z2348,Z3718,Z970⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z2699 u100 100) u120 120),Z3886,(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u36 Z157 36),Z1758,Z3328,(R u36 Z157 36)⟩,⟨(R u79 Z647 79),Z2117,Z3577,(R u79 Z647 79)⟩,⟨(R u21 Z1050 21),Z2387,Z3758,(R u21 Z1050 21)⟩,⟨(R (R Z1441 u76 76) u96 96),Z2850,Z4018,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨Z404,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3430,Z404⟩,⟨Z883,(R (R Z2193 u44 44) u59 59),Z3632,Z883⟩,⟨(R u85 Z1112 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3813,(R u85 Z1112 85)⟩,⟨(R u32 Z1512 32),(R u123 (R u121 Z3040 121) 123),Z4062,(R u32 Z1512 32)⟩⟩,⟨⟨(R u12 Z475 12),(R u37 Z1913 37),Z3496,(R u12 Z475 12)⟩,⟨Z925,(R (R Z2325 u105 105) u125 125),Z3665,Z925⟩,⟨(R u57 Z1239 57),Z2586,Z3861,(R u57 Z1239 57)⟩,⟨Z1553,(R (R Z3179 u58 58) u64 64),Z4133,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1712,Z3302,(R u65 Z70 65)⟩,⟨(R u79 Z550 79),Z2026,Z3551,(R u79 Z550 79)⟩,⟨Z992,Z2354,Z3724,Z992⟩,⟨Z1341,Z2773,(R (R Z3914 u56 56) u120 120),Z1341⟩⟩,⟨⟨Z179,(R u36 Z1770 36),Z3339,Z179⟩,⟨(R Z692 u16 16),(R (R Z2140 u44 44) u58 58),Z3593,(R Z692 u16 16)⟩,⟨(R u21 Z1077 21),Z2399,Z3763,(R u21 Z1077 21)⟩,⟨(R u21 Z1452 21),(R u57 Z2926 57),Z4033,(R u21 Z1452 21)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3436,(R u1 Z421 1)⟩,⟨Z897,Z2250,Z3642,Z897⟩,⟨(R u21 Z1133 21),Z2484,Z3820,(R u21 Z1133 21)⟩,⟨(R u32 Z1516 32),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4115,(R u32 Z1516 32)⟩⟩,⟨⟨Z491,(R u101 Z1938 101),Z3506,Z491⟩,⟨Z943,Z2333,Z3680,Z943⟩,⟨(R u57 Z1251 57),Z2594,Z3866,(R u57 Z1251 57)⟩,⟨(R u32 Z1560 32),(R (R Z3205 u122 122) u125 125),Z4139,(R u32 Z1560 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u79 Z1591 79),Z3226,Z4146⟩,⟨Z504,(R u37 Z1961 37),Z3515,Z504⟩,⟨Z956,Z2341,Z3707,Z956⟩,⟨Z1305,(R (R Z2618 u52 52) u59 59),Z3876,Z1305⟩⟩,⟨⟨(R u1 Z103 1),(R u36 Z1727 36),Z3319,(R u1 Z103 1)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R Z2060 u100 100) u120 120),Z3564,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2370,Z3747,(R (R Z1014 u28 28) u52 52)⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R Z2802 u117 117) u120 120),Z3952,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u79 Z331 79),Z1782,Z3415,(R u79 Z331 79)⟩,⟨Z723,(R (R Z2168 u105 105) u122 122),Z3613,Z723⟩,⟨(R u21 Z1083 21),(R u79 Z2418 79),Z3776,(R u21 Z1083 21)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u123 (R u121 Z3027 121) 123),Z4049,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u12 Z462 12),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3447,(R u12 Z462 12)⟩,⟨Z903,(R (R Z2275 u76 76) u100 100),Z3651,Z903⟩,⟨Z1180,Z2551,Z3830,Z1180⟩,⟨Z1533,(R u57 Z3106 57),Z4123,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u79 Z1599 79),(R (R Z3233 u59 59) u64 64),Z4152⟩,⟨(R u12 Z516 12),(R u37 Z1972 37),Z3522,(R u12 Z516 12)⟩,⟨Z967,Z2345,Z3713,Z967⟩,⟨(R (R Z1314 u28 28) u58 58),Z2677,Z3882,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u12 Z152 12),(R Z1737 u33 33),Z3325,(R u12 Z152 12)⟩,⟨(R (R Z642 u5 5) u15 15),(R u57 Z2076 57),Z3572,(R (R Z642 u5 5) u15 15)⟩,⟨Z1038,Z2382,Z3755,Z1038⟩,⟨Z1422,Z2824,Z3958,Z1422⟩⟩,⟨⟨Z372,(R u36 Z1822 36),Z3425,Z372⟩,⟨(R u79 Z805 79),Z2185,Z3618,(R u79 Z805 79)⟩,⟨(R u85 Z1107 85),Z2437,Z3789,(R u85 Z1107 85)⟩,⟨(R u32 Z1504 32),(R u123 (R u121 Z3037 121) 123),Z4057,(R u32 Z1504 32)⟩⟩,⟨⟨(R u12 Z472 12),(R u37 Z1908 37),Z3489,(R u12 Z472 12)⟩,⟨Z920,(R u37 Z2287 37),Z3658,Z920⟩,⟨(R u32 Z1199 32),(R (R Z2565 u52 52) u58 58),Z3858,(R u32 Z1199 32)⟩,⟨Z1545,(R u57 Z3118 57),(R (R Z4129 u56 56) u120 120),Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3291,(R (R Z4164 u56 56) u120 120)⟩,⟨Z528,(R u36 Z2016 36),Z3546,Z528⟩,⟨Z982,Z2349,Z3719,Z982⟩,⟨(R (R Z1338 u89 89) u122 122),Z2753,Z3902,(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1760 u97 97) u100 100),Z3331,(R u36 (R u12 Z159 12) 36)⟩,⟨(R u79 Z648 79),Z2124,Z3578,(R u79 Z648 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2388,Z3759,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1445 u76 76) u96 96),(R u57 Z2923 57),Z4025,(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z408 1),(R (R u36 Z1840 36) u44 44),Z3432,(R u1 Z408 1)⟩,⟨Z894,(R (R Z2194 u44 44) u59 59),Z3635,Z894⟩,⟨Z1129,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3816,Z1129⟩,⟨(R u32 Z1513 32),(R u123 (R u121 Z3041 121) 123),Z4063,(R u32 Z1513 32)⟩⟩,⟨⟨Z477,(R u101 Z1932 101),Z3500,Z477⟩,⟨(R Z932 u81 81),Z2329,Z3666,(R Z932 u81 81)⟩,⟨(R u57 Z1242 57),(R (R Z2589 u113 113) u122 122),Z3862,(R u57 Z1242 57)⟩,⟨(R u32 Z1554 32),(R (R Z3180 u58 58) u64 64),Z4134,(R u32 Z1554 32)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u36 Z1723 36),(R (R Z3312 u96 96) u120 120),(R u1 Z90 1)⟩,⟨(R u79 Z555 79),(R u36 Z2029 36),Z3555,(R u79 Z555 79)⟩,⟨Z995,Z2362,Z3742,Z995⟩,⟨Z1355,(R (R Z2776 u53 53) u56 56),Z3943,Z1355⟩⟩,⟨⟨Z284,(R u36 Z1771 36),Z3341,Z284⟩,⟨Z709,(R (R Z2141 u44 44) u58 58),Z3601,Z709⟩,⟨(R u21 Z1078 21),(R Z2404 u15 15),Z3764,(R u21 Z1078 21)⟩,⟨(R u21 Z1456 21),(R u57 Z2927 57),Z4034,(R u21 Z1456 21)⟩⟩,⟨⟨Z429,(R u37 Z1873 37),Z3437,Z429⟩,⟨Z898,Z2255,Z3644,Z898⟩,⟨(R u21 Z1140 21),Z2487,Z3821,(R u21 Z1140 21)⟩,⟨Z1518,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4116,Z1518⟩⟩,⟨⟨Z492,(R u101 Z1941 101),Z3508,Z492⟩,⟨Z944,Z2335,Z3689,Z944⟩,⟨(R Z1256 u17 17),Z2607,Z3868,(R Z1256 u17 17)⟩,⟨(R u32 Z1562 32),(R (R Z3207 u122 122) u125 125),Z4140,(R u32 Z1562 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
