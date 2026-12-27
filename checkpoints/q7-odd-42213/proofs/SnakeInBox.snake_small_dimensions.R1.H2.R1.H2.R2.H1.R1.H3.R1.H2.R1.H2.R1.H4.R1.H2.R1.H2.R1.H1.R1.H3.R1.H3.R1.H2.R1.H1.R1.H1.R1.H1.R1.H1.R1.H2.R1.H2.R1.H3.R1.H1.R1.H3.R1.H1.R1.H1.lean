import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2613238 : Store4 := (node (node (node (node (node (lf 57349) (lf 1098977826827436180) (lf 12913288357382577635406) (lf 3211583)) (node (lf 2951695242168969052172) (lf 13758931077) (lf 66527500754985) (lf 109963377180726)) (node (lf 1843361) (lf 15906480325) (lf 2056419) (lf 1843361)) (node (lf 4094042157) (lf 1098999269653364932) (lf 69826438225983) (lf 4094042157))) (node (node (lf 13221568645) (lf 1107989974220161190) (lf 17114587343) (lf 3244363)) (node (lf 3556941843) (lf 127007486189767) (lf 8389500973) (lf 139651399532616)) (node (lf 810742502202318980) (lf 16040730831) (lf 16443416757) (lf 810742502202318980)) (node (lf 4228259887) (lf 135254360342726) (lf 141304358969569) (lf 4228259887))) (node (node (lf 11208351879) (lf 68723570810925) (lf 23757373539) (lf 3211631)) (node (lf 1252030384766599174) (lf 44535120453641) (lf 140203773452495) (lf 1252030384766599174)) (node (lf 127005875314855) (lf 5436416017) (lf 140754200461544) (lf 127005875314855)) (node (lf 16040452239) (lf 68725987057755) (lf 3178761) (lf 16040452239))) (node (node (lf 13490004101) (lf 140200551833775) (lf 495453140528414758) (lf 138548129792016)) (node (lf 4093911061) (lf 1695949) (lf 1007715) (lf 4093911061)) (node (lf 128104447402121) (lf 5704933395) (lf 68727664902204) (lf 128104447402121)) (node (lf 12282405043) (lf 139103322218715) (lf 3309861) (lf 12282405043)))) (node (node (node (lf 1106053) (lf 34638307680279) (lf 123710025162959) (lf 3350935)) (node (lf 7674638256168252850316) (lf 47834058006599) (lf 7047028777) (lf 1638472)) (node (lf 29140078370853) (lf 1695823) (lf 1859763) (lf 29140078370853)) (node (lf 3020201997) (lf 9003002017000365523092) (lf 69826371108926) (lf 3020201997))) (node (node (lf 11074183301) (lf 4228341811) (lf 53332689952801) (lf 3211601)) (node (lf 5704425477) (lf 127007083520135) (lf 16980484269) (lf 126458199326806)) (node (lf 30239321546759) (lf 16040845519) (lf 16712130743) (lf 30239321546759)) (node (lf 7449468967) (lf 8255152219) (lf 141304291852512) (lf 7449468967))) (node (node (lf 1122313) (lf 139100905971885) (lf 15906414757) (lf 3252619)) (node (lf 10738630792) (lf 468418346611163144) (lf 139654017630414) (lf 10738630792)) (node (lf 127005875298439) (lf 114912858284177) (lf 8389615675) (lf 127005875298439)) (node (lf 26941055115281) (lf 8389369947) (lf 3178773) (lf 26941055115281))) (node (node (lf 9887797121270329483268) (lf 46734412161093) (lf 131407143297191) (lf 123156577386536)) (node (lf 270233571573268492) (lf 1679437) (lf 811059) (lf 270233571573268492)) (node (lf 1044928033423917192) (lf 14698586323) (lf 141304224653533) (lf 1044928033423917192)) (node (lf 12282388627) (lf 139103322218701) (lf 3260711) (lf 12282388627)))) (node (node (node (lf 1409359877) (lf 34088551858198) (lf 15101321423) (lf 3342661)) (node (lf 1543675923) (lf 47833655336967) (lf 15638257833) (lf 1884262)) (node (lf 1315079681447600132) (lf 6375989319) (lf 2040053) (lf 1315079681447600132)) (node (lf 11879686285) (lf 52232641470487) (lf 9445881521099734106334) (lf 11879686285))) (node (node (lf 1543577607) (lf 12819341499) (lf 53332622934048) (lf 3342687)) (node (lf 12147925139) (lf 1035945575865450695) (lf 8523735143) (lf 138553498501216)) (node (lf 56628540137479) (lf 53331750412361) (lf 16577781975) (lf 56628540137479)) (node (lf 11879702695) (lf 8255135771) (lf 3195139) (lf 11879702695))) (node (node (lf 9740061023700435124228) (lf 69823216705591) (lf 1099005867595432100) (lf 3277179)) (node (lf 10738630792) (lf 1044949476249747652) (lf 7449976881) (lf 10738630792)) (node (lf 1384489) (lf 123709085556881) (lf 13946306041455445753914) (lf 1384489)) (node (lf 97318457409704) (lf 68725987057741) (lf 3326231) (lf 97318457409704))) (node (node (lf 96216999387271) (lf 1459212463857246212) (lf 9076843046387410583718) (lf 139649252048936)) (node (lf 104464343318670) (lf 6241755205) (lf 2056437) (lf 104464343318670)) (node (lf 483373) (lf 14698569875) (lf 9445872513900345131196) (lf 483373)) (node (lf 32988906012708) (lf 53332690034775) (lf 3195179) (lf 32988906012708)))) (node (node (node (lf 4630683653) (lf 1107989974220161190) (lf 17114587355) (lf 3293511)) (node (lf 3025491222364862709779) (lf 12027664488512367419398) (lf 15638012073) (lf 116561655005256)) (node (lf 12148088997) (lf 7449731087) (lf 16980549845) (lf 12148088997)) (node (lf 15906218149) (lf 47834259308566) (lf 9445881518900173848766) (lf 15906218149))) (node (node (lf 4764917767) (lf 4094124085) (lf 1013431976714698912) (lf 3309923)) (node (lf 14295670933) (lf 1035945575865442438) (lf 8523735087) (lf 139653412798566)) (node (lf 100617059377319) (lf 5436448841) (lf 1153058410315284712) (lf 100617059377319)) (node (lf 11745419407) (lf 14698569883) (lf 3260675) (lf 11745419407))) (node (node (lf 13490004103) (lf 12819325111) (lf 61029808365607) (lf 1179664)) (node (lf 119859250946194) (lf 1044949476249731208) (lf 60480388137008) (lf 119859250946194)) (node (lf 468400752277372964) (lf 1008921229322190992) (lf 17114816731) (lf 468400752277372964)) (node (lf 3557187603) (lf 6241820749) (lf 3178789) (lf 3557187603))) (node (node (lf 13892706439) (lf 14295834821) (lf 8121032807) (lf 136351522422836)) (node (lf 1318945) (lf 14832771277) (lf 2056439) (lf 1318945)) (node (lf 1532077) (lf 50583239802900) (lf 9445872510601273245884) (lf 1532077)) (node (lf 32988905898004) (lf 69825498701903) (lf 3326251) (lf 32988905898004))))) (node (node (node (node (lf 155653) (lf 9002857884217955877012) (lf 123710025195735) (lf 3277119)) (node (lf 114910844690577) (lf 14295801989) (lf 57731273269289) (lf 126456051843126)) (node (lf 15100813457) (lf 13758931085) (lf 2056403) (lf 15100813457)) (node (lf 3288702989) (lf 990909030104334484) (lf 69827176546398) (lf 3288702989))) (node (node (lf 10000375941) (lf 1531963) (lf 1843297) (lf 3260747)) (node (lf 5704425491) (lf 113812943986823) (lf 7315497005) (lf 126458065109076)) (node (lf 1368103) (lf 14966972615) (lf 17114800375) (lf 1368103)) (node (lf 7449485359) (lf 135254830145734) (lf 141304224751841) (lf 7449485359))) (node (node (lf 13355835527) (lf 8389107765) (lf 1892579) (lf 3285391)) (node (lf 1252047976952643590) (lf 44535120437257) (lf 140203773452463) (lf 1252047976952643590)) (node (lf 127004935774343) (lf 6510223377) (lf 2056315) (lf 127004935774343)) (node (lf 1450033) (lf 6510321755) (lf 3211529) (lf 1450033))) (node (node (lf 11342585993) (lf 17114325175) (lf 468430992672604198) (lf 1376296)) (node (lf 6241394709) (lf 1794253) (lf 1007699) (lf 6241394709)) (node (lf 128104447385737) (lf 6107619411) (lf 68727664771132) (lf 128104447385737)) (node (lf 12550840499) (lf 139103053766869) (lf 3326245) (lf 12550840499)))) (node (node (node (lf 1204357) (lf 30239992635415) (lf 140202833862871) (lf 3178821)) (node (lf 7674638256168252850312) (lf 56630151028807) (lf 66527500509225) (lf 1736788)) (node (lf 29139809902597) (lf 5436465223) (lf 1728691) (lf 29139809902597)) (node (lf 7315234853) (lf 1098999269653250196) (lf 141304358985919) (lf 7315234853))) (node (node (lf 13221666949) (lf 4228341787) (lf 53332555735073) (lf 3211615)) (node (lf 5704687637) (lf 127008023109831) (lf 15906480301) (lf 136353804124246)) (node (lf 56628540153895) (lf 16040714383) (lf 17114783975) (lf 56628540153895)) (node (lf 4228243471) (lf 6376087635) (lf 141304157634784) (lf 4228243471))) (node (node (lf 40134925950983) (lf 103916332548268) (lf 1099008067021586628) (lf 3162491)) (node (lf 1310868) (lf 468418346611146760) (lf 131407076245678) (lf 1310868)) (node (lf 819750800968704134) (lf 123709085573265) (lf 8523833435) (lf 819750800968704134)) (node (lf 3288703017) (lf 53332555767885) (lf 3211543) (lf 3288703017))) (node (node (lf 112161729912964) (lf 42336097181701) (lf 9076870068535266394310) (lf 126455112319016)) (node (lf 414364153214615564) (lf 5436448837) (lf 679987) (lf 414364153214615564)) (node (lf 1044931881915957384) (lf 14295916691) (lf 141304224653501) (lf 1044931881915957384)) (node (lf 12550824083) (lf 139103053717709) (lf 3309863) (lf 12550824083)))) (node (node (node (lf 2483101701) (lf 30239925518358) (lf 17114603743) (lf 3162439)) (node (lf 3422724115) (lf 56629748359175) (lf 128108608430249) (lf 2031736)) (node (lf 99517413531813) (lf 7449731143) (lf 16712114389) (lf 99517413531813)) (node (lf 15906250925) (lf 52232641372183) (lf 9445881521099734106302) (lf 15906250925))) (node (node (lf 2617319431) (lf 12685107355) (lf 53332622835744) (lf 3162467)) (node (lf 14295408787) (lf 963883583378350214) (lf 7449927759) (lf 139653010145376)) (node (lf 10846928735012546469894) (lf 5436465225) (lf 16577781943) (lf 10846928735012546469894)) (node (lf 12819243183) (lf 4501428942933745877018) (lf 3219847) (lf 12819243183))) (node (node (lf 9740205138888510980100) (lf 69823216672815) (lf 1099008066618687652) (lf 3309947)) (node (lf 1270064576834265106) (lf 936859236700815496) (lf 7449747505) (lf 1270064576834265106)) (node (lf 22542605918217) (lf 123709085524113) (lf 17114833147) (lf 22542605918217)) (node (lf 1466419) (lf 6510321741) (lf 3244315) (lf 1466419))) (node (node (lf 11745239183) (lf 117111747322053) (lf 9076870068535266164902) (lf 1474612)) (node (lf 122056529363086) (lf 7315497029) (lf 2007267) (lf 122056529363086)) (node (lf 483375) (lf 1744981) (lf 9445872513900345000124) (lf 483375)) (node (lf 32988906012692) (lf 69825498701915) (lf 3244331) (lf 32988906012692)))) (node (node (node (lf 4630814725) (lf 135252682399922) (lf 140202699579599) (lf 3342663)) (node (lf 10403094675) (lf 12027736546106405347334) (lf 1117020816129196200) (lf 126457259802696)) (node (lf 11342749829) (lf 4058707078566841466894) (lf 16980549813) (lf 11342749829)) (node (lf 12684992653) (lf 1108007568553951430) (lf 9408965512754617893054) (lf 12684992653))) (node (node (lf 4765048839) (lf 68723570860085) (lf 1153045214564941984) (lf 3342691)) (node (lf 954862087049461892) (lf 1646665) (lf 69826438291535) (lf 138555109113976)) (node (lf 96218610196615) (lf 6510223437) (lf 140754200477940) (lf 96218610196615)) (node (lf 16040452263) (lf 9224371956933029675162) (lf 3293443) (lf 16040452263))) (node (node (lf 9731907717) (lf 140200551866551) (lf 56631493189671) (lf 117657408552976)) (node (lf 2214813717) (lf 647245) (lf 495455339618631728) (lf 2214813717)) (node (lf 468396903785332744) (lf 1728595) (lf 17114816699) (lf 468396903785332744)) (node (lf 3959873587) (lf 8389369941) (lf 3195173) (lf 3959873587))) (node (node (lf 927837190414786694) (lf 117111478853765) (lf 7047274569) (lf 138550545711156)) (node (lf 6509830161) (lf 15906513101) (lf 2023651) (lf 6509830161)) (node (lf 1532079) (lf 46734747664404) (lf 2089087) (lf 1532079)) (node (lf 846776247694688404) (lf 69825364451415) (lf 3178801) (lf 846776247694688404))))) (node (node (node (node (lf 155655) (lf 1098981675319459988) (lf 140202833862875) (lf 3309887)) (node (lf 6493974569610265067656) (lf 954875284611965060) (lf 8121032777) (lf 138550679928886)) (node (lf 15100813457) (lf 14832738445) (lf 2056371) (lf 15100813457)) (node (lf 7315267629) (lf 1098999269653364884) (lf 69827176546366) (lf 7315267629))) (node (node (lf 11074117765) (lf 4228358203) (lf 53332690051153) (lf 3293515)) (node (lf 46732801122323) (lf 127008023060679) (lf 1639378441399271468) (lf 136353669906516)) (node (lf 30239724216359) (lf 16040714439) (lf 16712130791) (lf 30239724216359)) (node (lf 4228243495) (lf 1108007568553951430) (lf 141304291885304) (lf 4228243495))) (node (node (lf 13356032135) (lf 8389107757) (lf 15906709701) (lf 3309935)) (node (lf 10805747849) (lf 468418346611163204) (lf 131407143362735) (lf 10805747849)) (node (lf 127005875364007) (lf 101553310987325458780586000) (lf 8523849851) (lf 127005875364007)) (node (lf 26941189333009) (lf 68725718605909) (lf 3178765) (lf 26941189333009))) (node (node (lf 13490069641) (lf 17114325167) (lf 495453140528185382) (lf 109962437656616)) (node (lf 6241624097) (lf 1794255) (lf 1007667) (lf 6241624097)) (node (lf 792726454291169416) (lf 5839151123) (lf 563017030879117372) (lf 792726454291169416)) (node (lf 12148170899) (lf 123709890928845) (lf 3211559) (lf 12148170899)))) (node (node (node (lf 1204359) (lf 34638307581975) (lf 15101321431) (lf 3227973)) (node (lf 7674638256168252833928) (lf 43435608825863) (lf 16712016103) (lf 1753174)) (node (lf 29140078338053) (lf 6376005711) (lf 9224480056518695862450) (lf 29140078338053)) (node (lf 11879686309) (lf 1761367) (lf 141304358887615) (lf 11879686309))) (node (node (lf 13221798021) (lf 8254906427) (lf 53332622934096) (lf 3277151)) (node (lf 46732801122309) (lf 127007486173319) (lf 138554371571884) (lf 126458870415456)) (node (lf 56627600613383) (lf 8781650092566125265038) (lf 17114783959) (lf 56627600613383)) (node (lf 7449600047) (lf 8255168603) (lf 3162371) (lf 7449600047))) (node (node (lf 40134925950981) (lf 138551150198956) (lf 1099008067021586596) (lf 3187075)) (node (lf 1212552) (lf 114912455614661) (lf 139654017433774) (lf 1212552)) (node (lf 1035923583082487942) (lf 123709085556937) (lf 8523833403) (lf 1035923583082487942)) (node (lf 3288670225) (lf 68725987057749) (lf 3227927) (lf 3288670225))) (node (node (lf 1216014783430647814) (lf 46734143692805) (lf 9076870068535266394278) (lf 136350717116456)) (node (lf 414364152811913228) (lf 6241787981) (lf 67076786634802) (lf 414364152811913228)) (node (lf 1044931881915941000) (lf 14698602707) (lf 141304224522429) (lf 1044931881915941000)) (node (lf 1482805) (lf 1135030266232520908) (lf 3326247) (lf 1482805)))) (node (node (node (lf 4630585349) (lf 34088551759894) (lf 140202699612375) (lf 3211591)) (node (lf 1812127763) (lf 56630687948871) (lf 16712016073) (lf 2064508)) (node (lf 11611218085) (lf 5302181903) (lf 16712114357) (lf 11611218085)) (node (lf 12684992677) (lf 51682885648454) (lf 9445881521099733975230) (lf 12684992677))) (node (node (lf 4764803079) (lf 12819325083) (lf 53332488618016) (lf 3195235)) (node (lf 12147925125) (lf 1035941177416278150) (lf 7449927727) (lf 136354877866086)) (node (lf 10847144907794660253702) (lf 6510223439) (lf 16577650871) (lf 10847144907794660253702)) (node (lf 16040468655) (lf 14967087323) (lf 3227907) (lf 16040468655))) (node (node (lf 9731907719) (lf 1432179320012849198) (lf 1099008067021340836) (lf 3342715)) (node (lf 14698111123) (lf 1044945627757707400) (lf 7315529777) (lf 14698111123)) (node (lf 26940786663433) (lf 1008921229322191048) (lf 16980599003) (lf 26940786663433)) (node (lf 3691421747) (lf 8389402717) (lf 3211553) (lf 3691421747))) (node (node (lf 13892722831) (lf 13758963909) (lf 9076870067985174806694) (lf 109963242962996)) (node (lf 122058542678170) (lf 5167947789) (lf 2007251) (lf 122058542678170)) (node (lf 163831125229612) (lf 51132995510293) (lf 9445872513899808129212) (lf 163831125229612)) (node (lf 29140413874196) (lf 53332690001999) (lf 3260715) (lf 29140413874196)))) (node (node (node (lf 10000343173) (lf 135252212596902) (lf 14967038159) (lf 3162443)) (node (lf 14161240211) (lf 12027736550504854511622) (lf 1941613) (lf 136352864600136)) (node (lf 12148121765) (lf 14027448519) (lf 2007253) (lf 12148121765)) (node (lf 15906349229) (lf 122060220809414) (lf 141304359002361) (lf 15906349229))) (node (node (lf 11208302727) (lf 8389107771) (lf 1153045214564843680) (lf 3309933)) (node (lf 47832446984211) (lf 44535120453701) (lf 69826438291503) (lf 139654620758136)) (node (lf 127005338443943) (lf 6510223433) (lf 136905708437736) (lf 127005338443943)) (node (lf 12819226767) (lf 1810525) (lf 3326211) (lf 12819226767))) (node (node (lf 110510650499205) (lf 17114325179) (lf 61029808136231) (lf 123154966773776)) (node (lf 4093861909) (lf 745549) (lf 60480119504944) (lf 4093861909)) (node (lf 468400752277372936) (lf 5839167571) (lf 2072701) (lf 468400752277372936)) (node (lf 3691405331) (lf 8389369933) (lf 3227941) (lf 3691405331))) (node (node (lf 26940249612297) (lf 13490495621) (lf 7047274537) (lf 139650057355316)) (node (lf 158336117121040) (lf 14027432077) (lf 2023635) (lf 158336117121040)) (node (lf 12483674284) (lf 50583239688212) (lf 69827243663455) (lf 12483674284)) (node (lf 1098981675319574692) (lf 69825364418639) (lf 3277107) (lf 1098981675319574692))))) (node (node (node (node (lf 141838207991812) (lf 1499191) (lf 15101321435) (lf 3326271)) (node (lf 7674566190327676371080) (lf 1630279) (lf 8121032745) (lf 139650191573046)) (node (lf 1351717) (lf 8707854109071898083468) (lf 1859795) (lf 1351717)) (node (lf 4094009381) (lf 1098995421161226388) (lf 69827176415294) (lf 4094009381))) (node (node (lf 13221601413) (lf 4094124083) (lf 53332690051105) (lf 3342667)) (node (lf 3556941829) (lf 118210990497927) (lf 16980484301) (lf 139652204838996)) (node (lf 56628003282983) (lf 13893165199) (lf 16712130775) (lf 56628003282983)) (node (lf 3154436111) (lf 6376104027) (lf 141304291885280) (lf 3154436111))) (node (node (lf 891803995215036551) (lf 139100906021045) (lf 15637979301) (lf 3342703)) (node (lf 10738630792) (lf 468414498119122952) (lf 140203773255855) (lf 10738630792)) (node (lf 127005338427527) (lf 123709085573321) (lf 8389615707) (lf 127005338427527)) (node (lf 3288719401) (lf 6241869909) (lf 3244303) (lf 3288719401))) (node (node (lf 13490266249) (lf 1613893) (lf 131407277777095) (lf 117659019165736)) (node (lf 6241296397) (lf 14631420108) (lf 811091) (lf 6241296397)) (node (lf 1044931881915957412) (lf 14430150867) (lf 68726725247036) (lf 1044931881915957412)) (node (lf 12550856883) (lf 139103322218709) (lf 3227943) (lf 12550856883)))) (node (node (node (lf 9798992004) (lf 34088551858214) (lf 140202833862863) (lf 3293509)) (node (lf 1204243) (lf 56630687899719) (lf 15638257865) (lf 1835104)) (node (lf 1315075283132653572) (lf 7449747535) (lf 16980582645) (lf 1315075283132653572)) (node (lf 12685025453) (lf 52232641470535) (lf 141304358756543) (lf 12685025453))) (node (node (lf 1105927) (lf 8254873627) (lf 436900847076114464) (lf 3318163)) (node (lf 10182981059645083369476) (lf 127008023044231) (lf 1957999) (lf 136354475212896)) (node (lf 56628540203047) (lf 1712209) (lf 17114783927) (lf 56628540203047)) (node (lf 4058562945784431820814) (lf 6376087579) (lf 3187075) (lf 4058562945784431820814))) (node (node (lf 40134926016521) (lf 1564735) (lf 1062977070576468132) (lf 3219847)) (node (lf 1310856) (lf 128107132035271) (lf 7449976913) (lf 1310856)) (node (lf 1035927981531652230) (lf 114912724066449) (lf 8255135803) (lf 1035927981531652230)) (node (lf 11215841098488869093392) (lf 6510321749) (lf 3277079) (lf 11215841098488869093392))) (node (node (lf 9731956871) (lf 1459208065542299652) (lf 8781695141208057757862) (lf 138549740404776)) (node (lf 14966841505) (lf 7315529805) (lf 2023669) (lf 14966841505)) (node (lf 385069) (lf 14430134419) (lf 9445872513900345131228) (lf 385069)) (node (lf 33538661720085) (lf 1826911) (lf 3162411) (lf 33538661720085)))) (node (node (node (lf 2483200005) (lf 104465887019174) (lf 14967070935) (lf 3260743)) (node (lf 3422740499) (lf 56630687883271) (lf 16712016041) (lf 2080894)) (node (lf 99517145063557) (lf 7449862223) (lf 2072821) (lf 99517145063557)) (node (lf 11611185293) (lf 51682885648406) (lf 9445881521099197104318) (lf 11611185293))) (node (node (lf 2617434119) (lf 1548349) (lf 1153045214564942032) (lf 3228003)) (node (lf 14295408773) (lf 1035945575462789254) (lf 8523735119) (lf 138553901154406)) (node (lf 10847144912193109417990) (lf 53331750395977) (lf 2039929) (lf 10847144912193109417990)) (node (lf 12819226791) (lf 14832853147) (lf 3252619) (lf 12819226791))) (node (node (lf 11342520455) (lf 1432213954964701230) (lf 1892455) (lf 98965710602256)) (node (lf 14698373275) (lf 1044949476249747592) (lf 60480388137040) (lf 14698373275)) (node (lf 26940786647049) (lf 941365585509941392) (lf 16980598971) (lf 26940786647049)) (node (lf 3959857203) (lf 68725718556749) (lf 3244321) (lf 3959857203))) (node (node (lf 11745222791) (lf 112713432342661) (lf 1908841) (lf 123157382692916)) (node (lf 122058542678158) (lf 14027432133) (lf 2007219) (lf 122058542678158)) (node (lf 1433773) (lf 50583239802948) (lf 9335178535360133824700) (lf 1433773)) (node (lf 270245118056103956) (lf 69825498701911) (lf 3309867) (lf 270245118056103956)))) (node (node (node (lf 11074084997) (lf 135252682399910) (lf 17114587351) (lf 3195211)) (node (lf 1220629) (lf 118211393167559) (lf 8389501005) (lf 138551887888456)) (node (lf 12148056197) (lf 14966989007) (lf 2007221) (lf 12148056197)) (node (lf 3288719399) (lf 135254830145746) (lf 141304359002337) (lf 3288719399))) (node (node (lf 13355786375) (lf 4094074925) (lf 1859683) (lf 3342701)) (node (lf 47832446984199) (lf 40136939708425) (lf 13503584176538181550126) (lf 139654889193596)) (node (lf 100616656707719) (lf 53331750363153) (lf 140754200477928) (lf 100616656707719)) (node (lf 16040583343) (lf 53332555817045) (lf 3350935) (lf 16040583343))) (node (node (lf 11342520453) (lf 12819292335) (lf 495453140528414790) (lf 136349106503696)) (node (lf 6241624091) (lf 181425459019852) (lf 59380607877168) (lf 6241624091)) (node (lf 468400752277356552) (lf 6107603027) (lf 68727664902236) (lf 468400752277356552)) (node (lf 11289668611578937106450) (lf 123709890978005) (lf 3260709) (lf 11289668611578937106450))) (node (node (lf 2951695233922430500872) (lf 14295867589) (lf 66527500755017) (lf 1490998)) (node (lf 1319057) (lf 14832738501) (lf 2023603) (lf 1319057)) (node (lf 3288703013) (lf 121510330785941) (lf 69827243532351) (lf 3288703013)) (node (lf 1098981675319574676) (lf 12913288357932669026382) (lf 3309875) (lf 1098981675319574676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87a360c28f0729 0x81210bc21709fe 0x86a0fdc1fb09ee 0x15142c3420583c2) (w 0x1b0e1ae8396843f 0x1b162af84e306ed 0x15d2363c4e30b0d 0xe6a2bac57909e2)) (q (w 0x11522bcc52d0836 0x83a227c44f09e6 0x43c0ba8253024a 0x16bc2db85d90be6) (w 0x115600385ad0b6a 0x1b2627f850908d9 0x1642365c4b10b09 0xe5a366c4fd0a06))) (q (q (w 0x13d41c146cf89d6 0x140c1c243838716 0x8421c5c5190ade 0x154c2b746d183aa) (w 0xd741bc46d38a32 0x1b5e296839e8dab 0xe761ce84fd0745 0x3621d1c409053e)) (q (w 0x17a236cc1e903ce 0x168c34745e98c86 0x1b7608080ce8db7 0xe5236fc0b90709) (w 0x167434a46e186ba 0x13bc29f46e38d2e 0x193c30f453f8a82 0x1b962a985728a83)))) (q (q (q (w 0xd9c373c41f0dad 0x33c080868e8dd3 0x1bb615380468dd7 0x1bbe29782630435) (w 0x1bc633184990d11 0x11c2379c4990895 0x8bc06946f5854a 0x1bbc33f40d38762)) (q (w 0xa941d0422f8d2e 0x1bde287853a8763 0x160a37cc40d073d 0xe0237dc39509c6) (w 0x154c2b8427384e6 0x1b7e29086de8dfb 0x1b9237fc2a70739 0x172c06046e58b3e))) (q (q (w 0x1c0e2e580c28e03 0x69e0d581a7041d 0xe720d5c1d503e9 0x14a429e4705883e) (w 0x17dc31786248e0f 0x14ea384c17505be 0x14a429d470b8a4e 0xc5418c86fa8e1b)) (q (w 0x1bee153800e8633 0x17e60ba85bf0bf1 0x86a387c3670709 0x4fc10b47118a5e) (w 0x173632485cc8e27 0xbde16a82f705ad 0x5f22e8c5bf0ba1 0x96c0be4715831a))))) (q (q (q (q (w 0x1c5e206839c84b7 0x87238cc54b0b0d 0xeea38dc4fd0a16 0x17dc0ba471d8aaa) (w 0x1c7e291853a8bef 0x1142390c5350439 0x90c2b147238052 0x9e41c3472587aa)) (q (w 0x1ca603280c88e4f 0x14f2395c5450ac5 0x7540f8472d8a22 0x1cc613c84508e5f) (w 0x7ca399c4e50ac5 0xfdc1ca473589d6 0x1ce619e84328e6f 0x164239dc1d5041d))) (q (q (w 0x19242da473d8aa6 0x12b239fc0070be6 0x1d0622584510332 0xe223a1c24902f9) (w 0x8040fd850b0ada 0x1d0e12387428e8b 0x1c023a3c2870589 0x16ce00385b10b66)) (q (w 0x10d2380c24f041d 0x48c109474987aa 0x1cde1ae87368e97 0x112a3a6c26706ed) (w 0x129c226474f894e 0x16f62df85bc8ea3 0x7fc12c819502f9 0x16fe0f082050402)))) (q (q (q (w 0x1d4e2d7860b04dd 0x5f23aac2df0c3a 0x15142af475783ce 0x1d6e19e842c8eb3) (w 0x41c228475d87de 0x1d8605583788ebf 0x13941074763879e 0x1d9e19e84348ecb)) (q (w 0xb223b4c55b02f9 0x10ca3b5c489067a 0x16d4003476d8686 0x13ac1bc45b58b6e) (w 0x99c1be45b783ea 0x127413386c48edf 0x157a3b8c44d08a2 0x1d5c10d477385e6))) (q (q (w 0x7f23bbc1450eeb 0x4f40be477983c2 0x1cfe39f81748ef7 0x5d23bec1d503e5) (w 0x13a410745f38be6 0xde4271855e8eff 0x188631082de8f03 0xddc3c1c4e30ac5)) (q (w 0x12ae255844c8f0b 0xdda3c3c4a90899 0x16b400347898796 0xf3c1bc45af8b5e) (w 0x1c3a985ac8f17 0x1d4e1e786d48b5b 0x9523c6c3cf0861 0x154c2c9478f8c02)))))) (q (q (q (q (q (w 0x1e461ae87628b27 0x1e4e04f83bd0709 0x166a3cac28308a1 0x1514392479784c6) (w 0x1cce39981f28e4b 0xe023ccc24303e5 0x9742cd479b84f2 0x1e7e02d80868f3b)) (q (w 0x22c044805b00d5 0x33a3d1c0ff0f43 0x2ac0f947a581fe 0xd9c1cf47a78486) (w 0x128412085608f53 0x1eb602480c68f57 0x100416f85410c55 0x15062ad879c8803))) (q (q (w 0x3423cec1b900f5 0x145429e47af80ce 0x1ece1a184348f63 0x8023dac1950499) (w 0x5ec12647b7823e 0x103421c424d82ee 0x1eee1b383868f73 0x2ac3dec3db0da9)) (q (w 0x1f0624a853e8f7f 0x1f0e1cc84e708bd 0x15c4282818d03f9 0xf6c1bc47c58326) (w 0x1f2625885828f8f 0x5f23e5c5130a75 0xdbc1d047cd8986 0x195e1a086568f9f)))) (q (q (q (w 0x13323e8c0450439 0x12f438447d3864a 0x139c23147d58976 0x1f66221846c8faf) (w 0x33a3edc12b08c9 0x15142c147dd807a 0x1f86206843c8fbf 0x11d2223c447070d)) (q (w 0x7406547e3850e 0xef41c1401d819e 0x1494246872c8fcb 0x7fc11887b4891b) (w 0xd0416547b58402 0x51410c47e7809e 0x1fae3eb83988fd3 0x118a3f6c3db0e55))) (q (q (w 0x99c16947ef850e 0x122c240869a8fe3 0x1fd624e84528fe7 0x1f1a38ac1b30e29) (w 0xfc23847f7813e 0x1fee05c83868ff3 0x1ff6279850903f9 0x8023ffc52b08e1)) (q (w 0x1fea400c4f30a12 0x1a401c52106ce 0x102c1ce45bd8b7a 0x201e0c98452900b) (w 0x872404c04f0595 0x147c3db480b8292 0x203614783988f6f 0x96a407c28f08c9))))) (q (q (q (q (w 0x6dc10e425b84c2 0x13720dbc1e1040a 0xa1c1ca48118962 0x205615482d69027) (w 0x85a36bc40b0dad 0x20660918817849e 0x1eda40dc4b109b1 0xa3c34847b7816a)) (q (w 0x85c0dc80f6903b 0x6dc2df481f84be 0x2086258880e8b7f 0x1f1a411c3e70709) (w 0x73432c47c78156 0x209e2a28584904b 0x1d52414c5110e15 0x784377482b893e))) (q (q (w 0x20be2808452905b 0x1da40be825d0b29 0x165c27c85988ed3 0x1666020879c8b2f) (w 0x8123cec5150ef1 0x145c3a842058a52 0x1cc628e87308ea3 0x86a3c3c5170f0d)) (q (w 0x14743ca48318a52 0x1fee29087fa8f2b 0x1d123e2c2490f89 0x14cc3bb47458a36) (w 0xc661fe83188eef 0x1a410c47b1041 0x16c400345bb8b76 0x1e2dc80068b63)))) (q (q (q (w 0x5d22dcc5ef02e9 0x17d40ba45ef8be2 0x17c62fe81de82eb 0xb7a0efc5ff03bd) (w 0x187c16f45f58c3a 0x17fe31182de8bfb 0xb7a30ec62505bd 0x18dc22042df8c4e)) (q (w 0x188e31d84408c3f 0x1102312c6350881 0x18cc22046278c72 0x18ce32885508883) (w 0x154231ac6550aa1 0x192c2a846378ca6 0x184e32686128aa3 0x17d22dcc64d0b71))) (q (q (w 0x193422045f58c9a 0x154632685508883 0x16c22edc64f0bb5 0x193c2f745b18c9e) (w 0x17f632785fc8bdf 0x1772312c64f0c49 0x19242f345dd8c92 0x1836324860c8bcf)) (q (w 0x177a30fc6490c3d 0x190c30b45df8c86 0x1e32180068c2f 0x17fa0bac64302e9) (w 0x18bc30745ff8c86 0x186631786188c1f 0x18722ddc62f0b75 0x1824303461d8c5e))))))) (q (q (q (q (q (q (w 0x178e30485e28c0f 0x1f122f6c6090bd9 0x1ddc10b46098a36 0x18e624487e68c5f) (w 0x42c0ec81d70e7d 0x11c231dc1f903e6 0x15ca321c1410a66 0x7941004649833a)) (q (w 0x96c388464b8232 0x193e13383868c9b 0xe22328c0ab06f5 0x12bc2c2465384ce) (w 0x1956280854308ea 0xb2a3bbc02903f9 0x4b439f47c5867a 0x154c2ca47e7824e))) (q (q (w 0x20d61f987189067 0x20de19a833b05bd 0x129241cc5030741 0x84231ec61d0c7a) (w 0xefc1bb483b83ba 0x20fe1f98430907b 0x14b44194841877e 0x211627582109087)) (q (w 0x1aa41fc3c3107d 0x4ac23143038606 0x212615182d2908f 0x84a139c3eb04e5) (w 0xef41bc484b8252 0x213e24e84d6909b 0x180a428c33b0869 0x180e12b817582ea)))) (q (q (q (w 0x76c2764853844a 0x215e20e839c90ab 0x8f442cc5490ac5 0x216e296859a847b) (w 0x21760d081a30b09 0x217e0d081a30b11 0x6840cf876510b9 0x218613188328ecb)) (q (w 0x852431c4e908c5 0x1a5a432c1a1033e 0xe42314867883e 0x21ae18b845e90d3) (w 0x1afa434c03710d1 0x8b412b486d883e 0x146c3a1820290df 0x21ce2a6858690e3))) (q (q (w 0x15ba43ac2a508d5 0xb40074877893a 0x21e600b815a805b 0xe7243dc24f0b0d) (w 0x161243ec28707de 0x151c2b1487f8a9a 0x220e29a839e9103 0xdda06ec0dd0765)) (q (w 0x9640be488586be 0x2226143839c910f 0xe92445c2e507d9 0x99c163488d86de) (w 0x1fbe3f783a4911f 0x22461fc83f30c39 0x224e1fc83f30c41 0x162241ec35f1079))))) (q (q (q (q (w 0x10741734895895e 0xa7c1734897882e 0x226e152839c9133 0xb4616b802105a1) (w 0x132a3bbc77703fd 0x210c39e889d837e 0x9dc1a782d29087 0xdbc007405d80ba)) (q (w 0x1fa612f87e884ef 0x84a435c28b10d5 0xc2c22f489f8262 0x10541cd48a1861e) (w 0x119c19282b49147 0x3cc0de807a914b 0x168c37b41bd81ea 0x16862d0871e8def))) (q (q (w 0x644011830500d5 0xe1a035c0870116 0x2d406840878a26 0x14bc2c9419180c2) (w 0x1c7e29486f6860b 0x202a453c3e70705 0xfc15a480b8a66 0xe7c1d084091153)) (q (w 0x1fe601e87f89157 0x332456c5110b41 0x342457c21d007a 0xfbc21648b180b6) (w 0x22d602c800e9167 0x1fd245bc4950e59 0xc8c15a48b984ce 0xdbc1d088bb873e)))) (q (q (q (w 0x1543d248bd8a4e 0x12cc145845e8f4b 0x22fe25885888967 0x230627784fb08a1) (w 0x7fa03dc07b01ed 0x1f5c36048c38a42 0x93c10b81230faf 0xa3c23f821f118b)) (q (w 0x23262578540918f 0xe82465c25f1061 0x9e41c148cd86ce 0x234625b8582919f) (w 0xa2418cc3190635 0xd9c1c0431b896e 0xe9c1d5837891a7 0x235612788268757))) (q (q (w 0x84a46bc4430a19 0x79401648d98256 0x14e2016c1fb03fe 0x40421d48db892a) (w 0x165c0e080f691bb 0x2386150846a91bf 0x7ea471c52b0982 0x9f416948e58232)) (q (w 0x32402482c691cf 0x23ae29883a091d3 0xec2476c1990241 0x177408743b18a62) (w 0x23c628c882291df 0xe82479c4d30b11 0x1ca2191c39f0646 0x18c063472981fe)))))) (q (q (q (q (q (w 0x143c41148f581fe 0xe1417f83869047 0x23de1f2838285ff 0x80247cc5270f51) (w 0x14e247dc4ff0232 0xe2c45384fd088a 0x22742ca438b9046 0x147439345918b22)) (q (w 0x9ce28c82728e4f 0xedc1c2482386ce 0xaa416a489d8772 0x110c0a187fe91fb) (w 0x140c1cf47ff8552 0x103437f48ff89f2 0x1e660ea87989203 0x209a481c059019d))) (q (q (w 0x2e446749058962 0x242604f80c8920f 0x1142485c36b0e4d 0x100c38e490d8886) (w 0x10142ac83ba8e3b 0xc7c1908596921f 0x1e9e0ea87a69223 0xe7a489c19d0959)) (q (w 0x93c07a491586da 0x2466293872c922f 0x16221d8c36f0761 0xc7c169491b87de) (w 0xdda48ec39d00b2 0x2e4387491f879a 0x248613c88d28e1f 0x248e1b68417073d)))) (q (q (q (w 0x192e28f80b10c95 0x112a492c1e90439 0x13d4283845111da 0x242e059890a91db) (w 0x1e5a493c5350441 0x167429d47978a5e 0x14641c0459d8a1e 0x167c369492987ce)) (q (w 0x50410e492b87ce 0x2e42908200925b 0x24c608080ca925f 0x86010802b0199) (w 0x22da3d4c5350f51 0x147c10049338a52 0x19c067493583c2 0x65e0cb8120926f))) (q (q (w 0x9da49cc1191269 0x14c41ce839f055e 0x24ee0da84cc84ef 0x24f608c81e303f9) (w 0x11aa49fc5330431 0x94c38449418a56 0x6a4099494384a2 0x190a4a2c45f08c6)) (q (w 0x11ec25946438886 0xf841b6871c8967 0x8d611a80d88e3b 0xd361a3834d05cd) (w 0x5f2182c25b0609 0x15cc2b7819d0462 0x248628e8920928f 0x228e296836d1145))))) (q (q (q (q (w 0x16ca4a4c23501e5 0x7e40ea81d90036 0x190a4a5c37503e6 0x212c087494d8922) (w 0x17cc2dd85dd017e 0x62c2b3494f8bee 0x70419584ca92a3 0x9044a881f08383)) (q (w 0x84c01d83988997 0xc2c14d4951817e 0x255607f80c692a7 0x1f624abc3f70f91) (w 0x41404547d9828a 0x146c1f3870e92b3 0x2576285820092b7 0xb1243ac44310e9))) (q (q (w 0x1454385495f85e6 0xa1618082848e17 0x14f628a84770a79 0x25862cd85030749) (w 0x1b524abc54512ad 0x7413b4963879a 0xf343ad49658202 0x25a615e842c92cf)) (q (w 0x1d824b5c4af09ad 0xf2c428496d877a 0x404209843a90a3 0x1f6629987d892df) (w 0x1c3a2cec5230b39 0x14cc3f4470f8a42 0x25c628e879a8fd3 0x24f24b9c5351199)))) (q (q (q (w 0x3445e493d8a3e 0x210e2968842917b 0x222a32ac4f90ca9 0xff418d42e185c2) (w 0x11bc27d84728637 0xc6e199831a88df 0x11ce1df83cb05bd 0x16f4445c62309d9)) (q (w 0xa4414780bd0412 0x9b41ca8397043e 0x8261ae837706ba 0x21824bac59f0e79) (w 0x89c10748618a5e 0x1dfc2304977844a 0x6860d181a10eff 0x194a4bcc28f08bd))) (q (q (w 0x194e1ca82c506b6 0x1afa4bdc4e706f1 0x25f633d8685105a 0x2ee00680090175) (w 0x25fe2fe862b07fd 0x16b416f83c506ed 0x77410949818b7a 0x1dcc1bb4983817a)) (q (w 0x6a425f477387ae 0x1b8418682c8930b 0x5fc08849878512 0x262605880ca82ff) (w 0x13724c5c4c30b35 0x18f24c6c19f0352 0x263e26b84dd030a 0x84410780370185)))))))) (q (q (q (q (q (q (q (w 0x2646022839c8187 0x9da4c9c03f0739 0x160a005c00b081a 0xa6a4cac54b07f6) (w 0x213421c49978c36 0xfec1fe8708909b 0xd441a582e69333 0x266e2cf886086a3)) (q (w 0x10c24cec4a90add 0x21d24cfc43305da 0x12442364875891e 0x17024d0c4430282) (w 0x16ec2f045c18b5e 0xcf426e410f821e 0x26962de82de9347 0x269e10984e908c1))) (q (q (w 0xdbc44149a98256 0x142427b87f49357 0x13fc249846c8feb 0xee406c49ad8a12) (w 0x264c064409d813a 0x26444c986ec8773 0x9dc15a839c8ddb 0x7cc00b810e9327)) (q (w 0xc3426b49af83e2 0x92a4d8c4b70b06 0x18820bbc17702f6 0x1d5a0bdc3f507e2) (w 0x1d5e10b864d0272 0x26ce1ed80ab0e65 0x28c4dac2691349 0xd743de83770152)))) (q (q (q (w 0x24b24dbc2910512 0x2dc1c1492d8a66 0x52c23a49b984f6 0x26ee29989a08297) (w 0x1e624dec3cd06f1 0xd743fb4799813e 0x26fe30f86208fef 0x83a22cc459041d)) (q (w 0xfdc10449c18256 0x4ac0ae42098a8a 0x27060ea89c09387 0x22da4e2c0fb0869) (w 0x222423249c78a4e 0x272625087089113 0xb124e5c35d0ec1 0x16f44cb49cd851e))) (q (q (w 0x273e1b284ec932f 0x13b24e8c61f09d9 0x2f41cb49d38afe 0x275e05980cc93ab) (w 0x2766015809b001d 0xe7a4edc3671251 0x19c36e49dd8e36 0x278636386c093bf)) (q (w 0x278e1b385350df1 0x1c0a4f2c5bd0c35 0xa3c3eb47038b62 0x14e2e080528faf) (w 0x170614b80bf0fd5 0x7423ebc12b0fad 0xf142af47eb82a2 0x14bc10c49e78a8e))))) (q (q (q (q (w 0x4ac431820e93d3 0xd74484837890c7 0xe8445480c89213 0x27ae05285b29153) (w 0xad24f6c5f90c8d 0x3e406849ef808a 0x27ce2a2856093e3 0x20824fac35d06ed)) (q (w 0xfdc21648218256 0x99c3f249f7867a 0x27ee02182b493f3 0x7c2463c3f7118d) (w 0x12ec2c149fd83ae 0xf1444249ff87f2 0x280e0ee84ec9403 0x5721a9c3530871))) (q (q (w 0x4a42da4a05834a 0x14c443a4a078be6 0x151c1d3855e90eb 0x282e25c85f29413) (w 0x135a506c1810e11 0x10d2507c4dd030a 0x284e19d8a1187a6 0x127c2af82ed09ad)) (q (w 0xc3418882c4942b 0x286600985b4942f 0x11923b9c35d0ee5 0x287610b8a1b8246) (w 0x1f2450fc4e108c1 0x1df2511c4b11443 0x27c3d74a2581c6 0x28a60d684dc944f)))) (q (q (q (w 0x17ca515c0bf0b69 0x4c42e048ef91de 0x6940d684608263 0x28be05b80cc945b) (w 0x28c606180070b9d 0x32a447c049111d 0xf3c2164a3381f2 0x28de28583a4946b)) (q (w 0x57251cc5170899 0x28ee14d80350076 0x28f618b830d09b9 0x57a4cdc4131335) (w 0xc441cc4a3f8036 0x9bc1d388849483 0x13b2442c61105be 0x254c1ca4a438752))) (q (q (w 0x29161e2888092a7 0x1a5a523c62d07fd 0x266e347867f1336 0x4da114c22903bd) (w 0x29260ad815f033e 0x56a525c3fd1335 0x5c40ef403b8076 0x5bc09b4a4d8222)) (q (w 0x29240bf811102ba 0x153422e8584826f 0x18de31b84ec949f 0x16ec2f285e1026d) (w 0x9a44cb4a518b62 0x270c0bf815a94a7 0x16ec4cb85e10256 0x56c0bf815c94ab)))))) (q (q (q (q (q (w 0x5415f85ac94af 0x296e22e858894b3 0x1c2252ec45d1491 0xb7a52fc7df0626) (w 0xfec1fe85450ee6 0x263c2f68a5c94c3 0x16b252ec15b05be 0x6b452f4a6385d6)) (q (w 0x3a52fc7df043e 0x23c08081911206 0x130c1328592811f 0x167c4b745938a56) (w 0x76c2fb496f8d2e 0x16f405e813694cb 0x299e16f85e30bda 0x23e2d6808f0d11))) (q (q (w 0xafc14783c714cd 0xbc4339808f0512 0x17b409b408f8072 0x299e22086230bb2) (w 0xe54361808f0d1d 0x296c348408f86ba 0x85c10e824f0a66 0x11ba52dc12303c2)) (q (w 0x4ac348848f112a 0x1a2452d867f041a 0xd741ca82870ce6 0x6c0ad846f8246) (w 0x1b0c047826d002a 0x1a3c4b78694811f 0x23e0478895877a 0x269252dc11102b1)))) (q (q (q (w 0x23a534c26d0512 0xd741bc837b0f7a 0x29740e68344811f 0x129426b434582be) (w 0x49c3844a5d8396 0xc0604a6b852a 0xbc423987550ba2 0x5451f4a6d877e)) (q (w 0xde41e7808e947f 0x206445f408f86ba 0x52423848199446 0xf1c1ec89a494df) (w 0x23cc1654a718152 0x56c0af846f041a 0x1b0c1ba8011002e 0xc4c52e84dc91e7))) (q (q (w 0xf64538863f0616 0xe404888f30b7a 0x1574361835d072a 0x4443c48f3811e) (w 0x297605485b290f3 0x29ce008801702bd 0x29c429982950d21 0x146c04f867f0b7e)) (q (w 0xe4047809111e6 0x23ce361835d072a 0x23cc53ac3db0d29 0x1a3c1de896e91e7) (w 0x24452e496f94ea 0x1b0c1ae83950072 0x7b4479896e94bb 0xe5401c85b291e7))))) (q (q (q (q (w 0x2426024890894ef 0x9a4276854b14d1 0x4ac237820b0c46 0x16f41bb817f02b6) (w 0xe5401c85bb0bc2 0x40448486c306ba 0x29a4137446f8d1e 0x6404885bd0c22)) (q (w 0xe5401c88f306ee 0x7b404786c306ba 0x184416d8a528c23 0x5744e1820d0e32) (w 0x1a3c080890908de 0x641ca803914ee 0x1b0c04888f306ee 0x11be1ae81ed011e))) (q (q (w 0x1846361835d14ed 0x1c620e2c1c50be5 0x9a452b8a69041a 0xe5401c85bb0bc2) (w 0x27aa479c6c306ba 0x11bc3394909815a 0x4240c081f888df 0xc4c2a582de93d7)) (q (w 0x57a189c5890b0e 0x26543aa454b830a 0x294e14782950962 0x18bc443c25f110d) (w 0x1a4422184530952 0x99c33f851714a6 0x18440ec81f5020e 0xde41bd82f1072a)))) (q (q (q (w 0x94438c462f86ba 0x4242d6845514d2 0xe40ea80bd0356 0xdec17886c3072a) (w 0x18bc38cc35d06f2 0x179c3e48a488c5f 0x75c0c0819f0be6 0x7e40af815b09ca)) (q (w 0x42c00a81ab03ea 0xe5401c837b0c5e 0x11ba317c6c306ba 0x18be237862f0156) (w 0x23ca528c01914a1 0x23ce1ae8395057e 0x1c660d5810b0e31 0x294e15f828f1491))) (q (q (w 0x29de01c80ad0b65 0x57c040c08100a5 0x754084845494f3 0x29ee254845288ab) (w 0x1a541e2823b14bd 0x42430881d903e6 0xdec17883950216 0x297a308c35d06f2)) (q (w 0x75c34a83c50482 0xe5430881f503f2 0xd741bc837b05e2 0x29241e38a6a8c23) (w 0x67c4f585f30bce 0xe4484861093d7 0x1846361835d072a 0x11bc30880ab0e31))))))) (q (q (q (q (q (q (w 0x23cc531446f8c5e 0xe41e78377085a 0x1b0c048835d072a 0x72c2fc461194ba) (w 0xf2c2c383130a9a 0x56c1bb885f041a 0x4400c801714e6 0x1b0c0478a5d0c22)) (q (w 0x5e237835d072a 0x161e2a682250b0d 0x11bc1ae8763002d 0x5740d484da802f) (w 0x294c2d6446f838e 0x75c23785f28c23 0xea41e284ed094a 0xa3c53482bd0c4e))) (q (q (w 0x16ec52c85ad0c7e 0x42c08485bd0b6a 0x18421d4c2f106ba 0xdec17885b10bca) (w 0xd741ca803906f2 0x27ac0af446f8d86 0x75c237801502b6 0xdec17883a903ea)) (q (w 0xd741ca803906f2 0xa3c4df43a98d86 0x187431b446f8512 0x13b2308c28908de) (w 0xa542a8862f8c4e 0x9bc3aa860b0c1e 0x1f1c1e382390c22 0xea400181d903e6)))) (q (q (q (w 0xe541bc837b05e2 0xea600b808f06ba 0x15460e581c70be5 0xf161eb83c50c41) (w 0x27f20e2c1c90389 0xafc52841c98476 0x24453b4637851e 0x206040815c8e33)) (q (w 0x16ca38cc7190729 0x29741d4485f8122 0x29a43138a428753 0x7541bc837b05e2) (w 0x16b2479c28f06ba 0x24261bc837b05e2 0x27ae056810b0355 0x16ec1ae88f31211))) (q (q (w 0x159a4fec0ab13d6 0x26041bb8a4385e6 0x27f21e2c5b5078a 0xdda4fec0bf017a) (w 0x29460af82bf14e2 0x16b417589f10101 0x29c4095804906ee 0xe544cb8a5500da)) (q (w 0x16d42e3809f06ba 0x27c636180bf017a 0x3aa529c22d09d9 0x82c27680fd01a6) (w 0xafc15e8a5700fe 0x5bc0368a7106ee 0x294408881870312 0x16d42eb85d30b8e))))) (q (q (q (q (w 0x3aa036c5bb0bc2 0x7140c0818301fa 0x13b4069854f0be6 0x29a452b81250416) (w 0x29c41bb82bf04d2 0xa24147862700da 0xd741ca89fd011e 0x17842da85d70ba6)) (q (w 0x1b0c05f80bd0b76 0x5bc52d406d8752 0xbd44cb89f10256 0xd741ca85ad05b6) (w 0x2fc05e85bb0bc2 0x5c431a407f8d86 0x189c105811109da 0xc5414a808114f2))) (q (q (w 0xf1c0718a710616 0xe5403f837701ce 0x16ec2f085bd06ba 0x1fe36180bf017a) (w 0x25dc107822b01d5 0x14c03e81c503b6 0xbd44cb8a550256 0x16d41ba85ad05b6)) (q (w 0x2044b783768103 0x2fc05e806d00fe 0xd741ca89fd011e 0x5e1d480170d86) (w 0xd74522854701b9 0x91452d406d87b6 0xb6c51d83c50256 0x1b44db85ad0102)))) (q (q (q (w 0x23c00b83db06ee 0x186c1ae839513fa 0x2f42dd85e10b7a 0x5e1d486c3017e) (w 0x5a036c4e50abd 0xe544fe808f0152 0x5e1ae83a90d86 0xf3c00b407f8f22)) (q (w 0xe400c885e8103 0x10bc07d80528153 0x16b416d82eb14aa 0x6401c80a912d2) (w 0x1b0c0488377072a 0x1fc047801706ba 0x21c434a40178102 0xa44534407f8ce6))) (q (q (w 0xd401d408184d2 0xdc018815a8077 0x65a01dc03b0732 0x1a52012c453004a) (w 0x167c347408f9336 0x19fa069c6970153 0x19fa06ec5530f2e 0x1d8c04740e790c2)) (q (w 0x12c164408f86ba 0x263c197884c8303 0xbc41fe83fb07de 0x4041ae837906f6) (w 0x7e20c1c3f70d1e 0x13b20cbc109047e 0x12c44cc861f03ae 0x18840c184b90afa)))))) (q (q (q (q (q (w 0xde41bd82f1032e 0x5c1fd83fd06ba 0x262047c0ab011e 0x11943134099817a) (w 0xb7c09284ed062e 0x11544a7863311e6 0x1c2dd89090b7a 0x27ac11c80df0132)) (q (w 0x7540f983ab12a2 0xd741bc837b05e2 0xe620c1c1ab0212 0x145c22841c5817a) (w 0xc562bf888a8617 0xea610982110256 0x23c00b80ab0305 0x60e025876a811f))) (q (q (w 0xf16148804b058d 0x23e1ae87c7011d 0xe6440682bf026d 0x9bc2de8097078f) (w 0xffc5278398885f 0x17f431585cb0182 0x56c30e85eb1492 0xe6422e898e8b8f)) (q (w 0x29242e38a6d084a 0x540ef822902b6 0x10bc001801b04da 0xb7c2f085eb0c16) (w 0xbc41d5861d0bea 0x77e1ae837906f6 0x6c00a85e91491 0x25c06085b30b9e)))) (q (q (q (w 0xc4418b839908be 0xd741bd84e903be 0x8a62f08a4c83bf 0x9bc188830d0301) (w 0xec114860f0c3a 0xbc40ef80050002 0xd741bc837b0756 0x18ba0c0c08f002e)) (q (w 0x57a0efc57d0962 0x183c2f042298316 0xdc1648a5704de 0xc4418683990062) (w 0xdc1cc442f8002 0x1784148804b14ae 0x4217861d0eaa 0x89403480e888bb))) (q (q (w 0x13842c2825502e2 0x117c07e8127012a 0xd0409b8a570732 0x77c4c782c3057a) (w 0x17ac2f085bd0eaa 0x17142ea861d0c0a 0x17f431583ff0bea 0xde4178845d05be)) (q (w 0x1a61ae837b0756 0x5406083450731 0x1a4001801b04da 0x11742fe86290b96) (w 0xdec1d5837905e2 0x5c047818106ba 0xff4525897c8007 0x1d4c04780170006))))) (q (q (q (q (w 0x17842f583c68007 0x18dc1cc40698122 0x25600c835d0b66 0x9a422e861d00d2) (w 0x643aa835d0032 0x3a60518a7080d3 0x4de04f89310d1d 0xa0b8c9310d61)) (q (w 0xf3c1bb4003826e 0x19fc4168696826f 0xc1fb81818ce6 0x25d2001c08f002e) (w 0xd163a1852b0986 0x1a421e3c0bd1075 0xd1628d86e5068a 0xc5c3ed868f0d2e))) (q (q (w 0x16ce1f7897f0622 0x17160ee89d3078d 0x56c14d820b0731 0x16f400d826d002a) (w 0xd7431385c509da 0x540ad45c787fa 0x174e4c185bd0036 0x6c00a81cb02bd)) (q (w 0x17142a685bd1332 0x49409586270b8e 0x17f416f86150ba6 0xff41ae845d0c3a) (w 0xef41d586730b66 0xd741bc837b05e2 0x2044cb45b38d2a 0xd452b45c58032)))) (q (q (q (w 0xe622ebc1290b8f 0x16c405f81290b8e 0x12a409045c78bb6 0x184c095829a8bc3) (w 0x178c30585d70ba6 0x178e16e888504de 0x12bc27487010b2d 0x17a609587db08c6)) (q (w 0x114c22784430935 0x126e4aa865c889f 0x17cc2a8822909b5 0x295c0ed8125130a) (w 0x16bc31185d909da 0xaf415f85bd0b6a 0xffc1d685e30522 0xd742e3862b0c82))) (q (q (w 0x291a114c0190146 0x20344c180070bc6 0xe4c114812b052e 0x3aa003c01906ba) (w 0x5640888189030e 0x295c02780fd0aa2 0x16b427681db0416 0xffc16e83ad075e)) (q (w 0x175431586230bb2 0x171c2de85b50b5e 0xe642f48091017e 0xdd41f7835d000e) (w 0x1e34b80d30032 0x3ae1f083e905cd 0x13c24d8673068a 0x2442d689870092))))))))) (q (q (q (q (q (q (q (q (w 0xc4421783990bd2 0x1a5c003830905b6 0x27c1f7835d01a6 0x17742a840078032) (w 0x25442eb8a3b03b6 0x171404080fd8c2a 0x20600c835d0b8e 0x1c1fe83fb0146)) (q (w 0x22541bb41898b66 0x5c04785b3000e 0x1e1ae855d0006 0xe6404880bf14e1) (w 0x1c1fe808f0b66 0x15740018377002e 0x153442a422986ba 0x185430c85f70c4a))) (q (q (w 0x29cc14d88650396 0x3f44cb42978002 0x3a207ec2970b8e 0x1c1fe80fd078a) (w 0x8a41c9835d06ee 0x23c2ae80030b66 0x23c2d980a3002e 0x3f600b855d0006)) (q (w 0x137c0ef81db0aa1 0xb7c17582f309ae 0x16ec2da85bd0453 0x6241cc8091017e) (w 0x16cc1ae80fd0032 0xfec2ae808f0006 0x3f600b800707fa 0xff41fd835d0451)))) (q (q (q (w 0x16ec2da85d3000e 0x3f409589830b82 0x5c04785b30032 0xdda0c4c55d0006) (w 0x4ac2e0818901d2 0x16cc00383fd01fa 0xc047801706ba 0x68c25f40078aba)) (q (w 0xbac17984d709be 0xfdc1fa85bd05be 0x190400b800707e2 0x157400180190b8e) (w 0xe6207ec35d011e 0xd7407e80bf0102 0xfd42ae8003011e 0x20600b800707e2))) (q (q (w 0x181c07ec86f09d9 0x62630a861b0c4a 0x9a42378a530c21 0xe6409281890536) (w 0x2f40498983078e 0xc1ae8081000a 0xfc41fb83f50aba 0x14a040c017000e)) (q (w 0xb7c1758269138a 0x5c00383f107ea 0x176452b85d306ea 0x23c4c185c10b5e) (w 0x157400180190256 0x15744c740538102 0x4da040c12b130a 0x14e003835d00a6))))) (q (q (q (q (w 0x11cc32280810ba5 0x10941e5861d08ba 0xd74029837906f6 0xfd42ae8003011e) (w 0x5c00383f107ee 0x1a7c2478740800f 0x147c13382e904d2 0x3f41e340538886)) (q (w 0x174c2de81250126 0x1174040c6070032 0xfd416f817b0c3e 0x1ada07ec3f107ee) (w 0x10d2029c67b00a6 0x14c070c56701c2 0x1c04782eb05e6 0x5c1ae80fd06ea))) (q (q (w 0xbcc0704053811e 0xc03480e185d6 0xfc41fa808f00a6 0x442029c375002e) (w 0x14c09b40fd8316 0x89c2f8405386ba 0x17642ef844109da 0xeb45048a4501fa)) (q (w 0x1400c800300d2 0x5c047842f0076 0xafc533400586ba 0x244049839909da) (w 0x64047835d012a 0x182c22084ec812b 0x2544c0826f0126 0x5c1ae8069075a)))) (q (q (q (w 0x1400c8003011e 0x24c42f8a408127 0xd7400c8017000a 0xdc0188a56800b) (w 0xec0bf8a3b0732 0x217c14d83988063 0x18b42ed86170062 0xbcc3ac83ff0c56)) (q (w 0x1416d82dd04d2 0xc047801706ba 0x16029801906ea 0x135c25f81c709bd) (w 0x24e1ed83768077 0x161ae8003000a 0x11741cc82910bc5 0x23c00b835d017e))) (q (q (w 0xec07e8158812b 0x82c52b82c30aa2 0x152a07ec1db011e 0x17dc12285650316) (w 0xe6452c8a57024a 0xeb427681db01fa 0x298431182df0bb2 0x16d42d785bb0b5a)) (q (w 0x190400b80950b7a 0x2561ae808f0b8e 0x16d451e823d0aa1 0xd740518095085e) (w 0xdd40028017011e 0x25600386950032 0x189430b80310101 0x18ac31686310bb6)))))) (q (q (q (q (q (w 0x5c2018c01907fe 0x9a417980310eb2 0xd7404a82db05ba 0x27c003808f002e) (w 0x24c1ba800500a6 0x16003869506ba 0x60a018c54910a9 0xb7c3aa85bd051e)) (q (w 0xfc41fa80a301c2 0x247c00c83cd002e 0x1c34a800506ba 0x2060e080f680a7) (w 0x23c0c040938b2e 0x15143b98068812b 0xddc04a83fb07fa 0x23c00b835d07b6))) (q (q (w 0x83c25a825680d3 0x1f6c23184e9047a 0x178c1ff40958256 0x14c04a8311051e) (w 0x29842e3862b0c02 0xf6c1bb80170b7a 0x260c2e0808f10f2 0xd7403480050256)) (q (w 0x1ef4002c0070d2a 0x4ac4c2898e800f 0x117430e85d30c8a 0xdec21283cb08e6) (w 0x16cc1fa83f106f2 0x5c1ae80070006 0xa029c005011e 0x14c1fb80070b66)))) (q (q (q (w 0xe0478017000a 0x159a002c1d512a1 0x147c11b82010fea 0x1a1a003c8e50232) (w 0x2ac33e40179272 0x1a6131875680a7 0x1c047c0ab0ce5 0x1bbc2828594800f)) (q (w 0x1a04ac52f04c6 0x27c1ae837704ce 0x1b5400186630d2a 0x38637882d4800f) (w 0x3e407f87b30cb1 0x3f636a809f0196 0x20ca088c26502f9 0x1d0c28d826511f6))) (q (q (w 0xc33183ef11ca 0x96c2ca4137813e 0x4dc04741718a5e 0x1e44a480f6811f) (w 0x1a5c04786d480f3 0x1e07e800701a6 0x7c2047c8691289 0x261c34f40fd89ca)) (q (w 0x40406387af0092 0x243209bc0030cde 0x116c09a417f8922 0x3f607e8562826b) (w 0x1d0c27f82651065 0x97404941898402 0x24e3b4817d0a56 0x165a105c26511bd))))) (q (q (q (q (w 0x9944c5422784ca 0x150408842298a56 0x82c04942578b36 0x9be08c87788127) (w 0x1b7214bc3cf000d 0x82c3a142bd80ae 0x154c28d859f0ae6 0x4da15fc66f0417)) (q (w 0x3a09bc3ef0416 0xc1f782bf057a 0x40409b80b50162 0xf6c1ec897f0d1e) (w 0xa5c00383a7077a 0x82e08c817e826f 0xafe13382bd8a3e 0x19da16ec3db000d))) (q (q (w 0xc2609b8007079e 0xb7433d859f11b9 0xc2400383bd07de 0x195c1654137826e) (w 0x98428b894685bb 0xa5e14b868e8613 0x1a22188c94d0d21 0xc2441943a7926e)) (q (w 0x14bc34a85530b3e 0xa5c1de83ef0cfe 0x13b214bc00707b6 0x2640874135826a) (w 0xdec00d80df047e 0x75405581ab03e6 0xd7409b8297000a 0x9ba003c0070006)))) (q (q (q (w 0x253435c41378a3e 0x97e12f874284df 0xa5e35989df0d41 0x10c2003c0070d2d) (w 0xc2636a809f1466 0xebe00383ad879e 0xb9a1e5c01b1211 0x11a1ffc4190842)) (q (w 0x198a023c13b00ee 0xafc40e40778006 0xd741bb8419872a 0x10963478101074e) (w 0xe54147834514e9 0xe9c20983bd06ba 0x1dc212868f0202 0xd163398007075e))) (q (q (w 0x7d2023c057008d 0xd121e5c37b0796 0x10be3de84258156 0xde41de85171339) (w 0x1a542a980a900d2 0xc331835d0cfe 0x6c0c3810e80d3 0x2f40d581f306f6)) (q (w 0x1a40ea80050d86 0xc1ae8425085e 0x1a61a283af000e 0x3a087c3cd0611) (w 0xc2602f80570c96 0xd16143828f04dd 0x31a1d7c4b509b9 0x109608083098612))))))) (q (q (q (q (q (q (w 0x19c4003810f0d66 0x43e04f800300d2 0xc33883ad052d 0x82a14bc069000e) (w 0x1afc28d837704ce 0xa5c14786b9021e 0xd741ca80030ce2 0xa240748069000e)) (q (w 0x1b0c05f8395052e 0x27c00b800706ba 0x5e00180690ce2 0xa5c14782bd0d71) (w 0xd741bd839504ce 0xc0348671000e 0x1a40298017802e 0x3a6249864280a7))) (q (q (w 0x1efc083830b0d7d 0x1a1c24884430356 0xa5c14783450d72 0xe54029837b04ce) (w 0x1a433880170cfa 0x1e001835d000e 0x1c4c007809b01e9 0x1de43bb8113110e)) (q (w 0x94c09a401783c2 0x14e10882130afe 0x1c47282370fd9 0x109434740698fee) (w 0x1c4a087c00707ee 0x3c28d801704be 0x203200bc0b1016a 0xafc2de8691017a)))) (q (q (q (w 0xf6416f837b04da 0xff41fd835d0daa 0xe9c00b867f000e 0x2c405a800f005e) (w 0x1a434a810f013e 0xfbc03b868f0202 0x5e339800707ee 0x5c08083ad0d1d)) (q (w 0x43e03b830900d3 0xd741d3841906f5 0x1dc034810f013e 0xb1a00bc673002e) (w 0x1a6136837b0022 0x161203bc26d1369 0x12440b4410f8972 0x1f4c4d041358286))) (q (q (w 0x1942105c533129a 0x7c212fc01706ba 0xa3c18842978316 0x6942c242bf850e) (w 0x119427080370266 0x82c34884b112f2 0xd742bd82bf0732 0xbc42fe85e50006)) (q (w 0x97c00383fd07f6 0xe9c1f78101103e 0x272c00b41338202 0xfdc34741338266) (w 0x198c33f8133000e 0x1c641bd41338006 0x4cc00b835d0d86 0x1a2403380e084bf))))) (q (q (q (q (w 0xd741ca8287057e 0x97c13381330006 0x4ce2f7878e81c3 0xc33180e10cfd) (w 0x8442f6831481c3 0xd741c9828f00a6 0xbb4162425f83aa 0x16f403b82df057f)) (q (w 0x97c1cc8069017a 0x3841ae80050006 0x1c1fe83fb002e 0x13b422d829a80d3) (w 0x8442f5857f0c32 0xff41c980530426 0xbc400d89a480a7 0x2f4055837b03ea))) (q (q (w 0xff403480530732 0x140ea800307f6 0x38400b800706ba 0x17cc12983128007) (w 0x6c0c385bd0b6a 0xbc44a581f50b0e 0x1b0c05e865106ea 0x140ea80030dc2)) (q (w 0x38400b800706ba 0xe00b835d0ec2 0x26b410b81bf0fa5 0x1e0a080e9125a) (w 0x1e1a00bc09f1261 0xbbc1624053822a 0x1ff43c3817c80d3 0x5b40d88743127a)))) (q (q (q (w 0x464033849902d2 0x3a60c481fa81c3 0x3a0c4c3cd0411 0xac142420980ae) (w 0x804015c451089a 0x5f212fc4fb09fe 0x7fc0fd81e30226 0x12d40978460850b)) (q (w 0xbb624f89c88537 0x166a184c1a90b09 0xcbc3a34311898e 0x130429589748627) (w 0xd1615182e6862b 0xb5416c831d0571 0x5ac150893a86eb 0xace26082b28543))) (q (q (w 0xdee07b81c10b35 0x5044dd858d042d 0xf663e8800e875b 0x203a0a7c1b1029d) (w 0x254c21641b1895e 0x109613188308833 0x23e04785e702f5 0x138409188170d95)) (q (w 0x85a217c97908ca 0x5044dd820b037e 0x79c3e686c88417 0x12643ff4441927e) (w 0x117601c839488b7 0x1bda22ac10b08a9 0xcfc404446f8a4a 0x11ce0cb863a867f)))))) (q (q (q (q (q (w 0x14f424dc7910ce5 0x1b6c29c44db8006 0xc23b850f09b6 0x4860ca812089b7) (w 0x1b6a0cac47b0d11 0x6543e080e10936 0x1a44001847d0cc6 0x11420cac4db0a4a)) (q (w 0x126e28b844b0bc2 0x136e13e811f08a1 0x19aa292c4870cc9 0x130c2364539890e) (w 0x9f408d817e8a7b 0x7cc06f809882ff 0xd7405583790796 0xd740ea895103aa))) (q (q (w 0x37e0958a228133 0x1df21e5c4790005 0x6d43ec45498156 0x3c420386d8836b) (w 0x13843e440f181ee 0x26604c8672880f 0x5044a682a11375 0x26433f84790d22)) (q (w 0x121c331847700ce 0x15ec0ca86930006 0x1a4c00184850d12 0x1dec29e4099832a) (w 0x1d3a150c52b02fa 0xdc4173853d84ea 0x238c15081eb0a1a 0x110c0bf800f00a6)))) (q (q (q (w 0x1a4428b845b0a56 0x26434b855308f2 0x121c33184850d12 0x654349800308ee) (w 0x1a24070866280a7 0xc0298487090a 0x442029c1950d26 0x11540f8409984ba)) (q (w 0x44612789c081c3 0x23720bfc2310495 0x12244d1419587de 0x98c040879683d7) (w 0x9f439180c88103 0x12c0ae42a180c2 0x9e013830286e3 0x1eda181c5270ded))) (q (q (w 0x4141a9445b83c2 0x152e28888da86a7 0x206a26dc51f09b5 0x12044e1456588f2) (w 0x163629a89dc8aff 0x1e22d9c40d12c9 0x13bc12f400d801a 0x68609781a080f3)) (q (w 0x13f41c084450a7d 0x1f2c27c83e70ade 0x26ca12fc5a30a1e 0xb94006450f8486) (w 0x17061e78766801b 0x171619c804d1349 0x8822e3c7a506b1 0xb1a2eac4f90a0a))))) (q (q (q (q (w 0x171624482c50b8a 0x32a2ebc9ed097d 0x99418845d981fe 0x1d0c14243118842) (w 0x14962428524850b 0x176e27d85090435 0xa12154c2a9001d 0x13cc2b942858a36)) (q (w 0x11e434d44f38a02 0x126c01488a68a03 0x110c24782790e62 0x154c32486d28053) (w 0xd8c41b45dd8a32 0x1a2220cc42d0832 0x93c08745df8052 0x178e03a80f68bc3))) (q (q (w 0x1e522f2c1b302f9 0x17da2f3c4430236 0x7ca2f5c239047e 0x1f8c1ca45ed83ae) (w 0x16262c486c7095e 0x150c43d8505127d 0x17c613f82e68bdf 0xb9a0a2c1450bdd)) (q (w 0x141c29e45ef87d6 0x17be1f185ee8c03 0xb1a119c2330495 0x128c505460584e2) (w 0x154419c84df09ba 0xd944ea44a38c42 0x94c092873a8c0f 0x3c603780f08c23)))) (q (q (q (w 0x17c2309c2671251 0x235c2aa8655055a 0x14cc28c8221049e 0x6d404246178292) (w 0x5f43fc865900e2 0x11143318639004e 0x14240f385770952 0x14cc28c86170a0a)) (q (w 0x882013c26707ce 0x74c27284730bc2 0x9c11b81f30cc6 0x24a40a4802f0a66) (w 0x82c04f86970e36 0x2cc05b800f0292 0x1c6c3098638804f 0x9c08286590cc6))) (q (q (w 0x2dc00781490416 0x82c2ef40278166 0x14cc4574027804e 0x1c4010800e80e3) (w 0x229c478836b0a16 0x2dc0074021804e 0x8434740278166 0x12402a82dc8043)) (q (w 0x1c6c49482670dba 0x3c0a48679090a 0xa2038c0b3016e 0x1e0388675000e) (w 0x23c41b58283001d 0x23c428588af114e 0x8433b8533000e 0xf1c2c08606800f)))))))) (q (q (q (q (q (q (q (w 0x7341a0845509ba 0x196433186890472 0x1a5c29281ab0efa 0x15402b80590cfe) (w 0x3c080802f019e 0x2dc059809f000e 0x1e33989310d26 0x181c1d481a50bf1)) (q (w 0xd9405e8983078e 0x1df40c381d508aa 0x2fc42540218356 0x860ea80210053) (w 0x4a41c885bb03bd 0x21fc2c38211078e 0x42c010825112ee 0x1a3a010c1d50356))) (q (q (w 0x29c2dd4007800e 0x11bc34740718142 0x1c42f54007800e 0xda41c040718052) (w 0x214a05fc51907c6 0x9944a34187847e 0x1d2c23841b58aa6 0x184403881aa83a7)) (q (w 0x1b7c119407183aa 0xf9c3728369121e 0x1b7c0bf41df8a32 0x10dc19089110d9a) (w 0xab423a417f881e 0x14020a3c4c5028e 0x14641c5420b890a 0x11f434d423387ce)))) (q (q (q (w 0x103c18a42ad8912 0xc5619b8a1085bb 0xa4303825101c1 0x21cc22a40e183aa) (w 0x181c07081f10052 0x66c3d040e183aa 0x1c9c34440898112 0xea61f782268717)) (q (w 0x89e26383ff044d 0x1941ad881305a5 0x29c2de444584e6 0x181c0ea877d0052) (w 0xc1441b867f08ab 0x10cc11b84d9095e 0xf0c369849d0bba 0x20da182c4870862))) (q (q (w 0x88c384445588aa 0x72c2ee82238496 0xcd44cf8305038e 0x19cc21883c30866) (w 0x19fc1ff8170860b 0xc14483868888df 0x88a182c6970e72 0x137c1e981a30396)) (q (w 0x88e243843509ae 0x29c05085bd106d 0x11ce0ea877d0052 0xfd411b82230cfe) (w 0xfbc2a9817107e2 0x1f6c1c989a682e3 0x5c60b886728447 0x1a44257812b0445))))) (q (q (q (q (w 0x39c0be85930752 0x1b4c24e8171048e 0x1a5c1f784870bba 0x11ca0b8c663060a) (w 0x10c41f88435046e 0xb9c11387428447 0x39c11182478ce6 0xfac34b843107de)) (q (w 0x198c0b883bd07c6 0x270451685f682e3 0xecc20c84e10a9e 0x10b419e845506c6) (w 0x4243be80db01c6 0x16c430a85bd0b76 0xa40f8810b0c0e 0x165a06dc48703aa))) (q (q (w 0x12bc0d184bf0222 0x10a432284d709be 0x36c2dd83ef07ea 0x42c014877d0142) (w 0x8dc24381d503e2 0x18ea014c6d3093a 0x68c27586cf08ba 0x135c26f81f3032e)) (q (w 0x11ba06dc42b01c6 0x129c2ee85530052 0xcf44b540298da6 0xffc0da86890b2e) (w 0x129c0148673120e 0x121c28c86d3093a 0x63c0e840298d2e 0x270429586908223)))) (q (q (q (w 0x2444190824f0e7a 0x1d407381110112 0xb9c07d865907fe 0xf8c07c81ed02ee) (w 0xfac1f1824707d6 0x198c0b880290d2e 0x1d40e887a28053 0xd0c1738659044e)) (q (w 0x2442044c435065e 0x5f403a87a104ba 0x3ec113865903a2 0x12a404480f905ce) (w 0xf8c1de86fd094e 0xa428c85530ae6 0x8b412a40298d2e 0x2342044c8bf0f92))) (q (q (w 0x65c0f9863d09ca 0xf4c07180db0786 0x150c43b40db87ee 0xb4c1a2800e81cf) (w 0x242c22289b9017e 0x1964344827900ca 0x1db41de832f02e3 0x6d639c84310866)) (q (w 0xc9c17341d187ee 0x2fc22282d30116 0x1a24197827900ca 0x36c32c89f7085a) (w 0x7b40bb811101f6 0x3e411b83f70aba 0xa4331848703a2 0x48c27e847481b7)))))) (q (q (q (q (q (w 0xb2c13385d30712 0x1a442da8443009a 0xa1c1478291095e 0x194c4c7862105be) (w 0xf0c48386890636 0x2e421683bd07a6 0x1a22088c3f70c0e 0x1fa434841778e52)) (q (w 0x19fc32981e1051e 0xcf44fb8111077a 0x1d0c32c80b902ee 0x157406d867301f6) (w 0x74424383f70a32 0x1b0206dc0290cc6 0x1c20e8c7c909c6 0xfdc070802103de))) (q (q (w 0x1c60e684de8043 0x2382070c149127d 0xb9c34884af091e 0x150c2aa87c90b06) (w 0x15cc27984a709f2 0x10c434483bd0aea 0xcf408841498e72 0x8433980b90716)) (q (w 0x5f434881450cfe 0x140c2a185570f92 0x15742ba85730952 0x8624383f70a32) (w 0x19403a806b02ed 0xcbc1a186890cb2 0xfac21689f705ce 0x3e401083bd07c6)))) (q (q (q (w 0x198c28c83f70292 0x1592010c02901b6 0x16f2014c7c901ce 0x56405080a7025a) (w 0xb7c31e8109032e 0x15944ca84dd05de 0x12c44d440db8962 0x86010868e81cf)) (q (w 0x44619d83d30859 0x288c45f81a50111 0x241c4dc849a8113 0x110c225856904f2) (w 0x5261a282d2828b 0x1dac162804d04e1 0x5bc31e41ef867a 0xa3c0b7c03b097e))) (q (q (w 0x17f4305864103de 0x88e19e898f0bea 0x19cc04f85eb0ef9 0x37413c89070706) (w 0x12bc25a85a90d12 0x14dc21a898f077a 0xfdc11183ef0846 0xfc430e855d00a6)) (q (w 0x562113c1b507ea 0x134c4c1857f1432 0x19fc3ed81310256 0x3fc1698081050e) (w 0x19642a9827900ca 0xcbc1a185a90d12 0x108c29b8457044e 0x14c1fb822307de))))) (q (q (q (q (w 0xfd41f886210aba 0x5bc4c74159836a 0x19424782d882df 0x1a2432c869104f2) (w 0x5640b7832f0686 0xfc411185fd0c82 0x14c0da83f707ea 0x198c21180210aba)) (q (w 0x9e40a241599426 0x11dc28c85250a72 0x198c0ac8481028b 0x113a0acc4230042) (w 0x57c133849d020e 0x734027880909be 0x118c01d404f8576 0x16c426f864102aa))) (q (q (w 0xb14026804b05e6 0x139c1b2838f0ed6 0x7c20afc3f507ee 0x84c0928153030e) (w 0x3b20a9c1d50422 0x83c11581f1015e 0x17242a881db12ee 0x137c05e85af0b6a)) (q (w 0x12c2d7860a815f 0x1dac0f78365009a 0xf0c1118289072a 0x15ec19e842d0222) (w 0x14dc029855d0b52 0x3b633184230042 0x4ac26f8157015d 0x13402582f505e6)))) (q (q (q (w 0x2043b582c50cfe 0x1a5c22b828f101a 0x37409185d282af 0xec257864708ea) (w 0xee29582f309ae 0x12a426b88c902f9 0x154c114852b093a 0x34260814a82df)) (q (w 0x1d0c2bb83e305ce 0x146410381530ce6 0x1a5c2a982290a56 0x15dc0cd817c8297) (w 0x70c1f180d7011a 0x3d426e82e706aa 0x37413184af0982 0x1f14024814b0cfe))) (q (q (w 0xa1c1c982910076 0x13c32c82e90576 0x8a422185190a6e 0x57c0ab869102de) (w 0x109c1f882230aa6 0x14c07c866307ea 0x108c2ae83f70d2e 0x3b41f781590852)) (q (w 0x55405780dc811b 0x114c26f8467020e 0xbd4179803b0896 0xe64026804b04ce) (w 0x5bc046876b058a 0x14640ab86910886 0x154c21383ef01f2 0xfc4111815f0d2e))))))) (q (q (q (q (q (q (w 0x15741fb805307ea 0x198c07681590852 0xd3c1a482e68077 0x2dc3d2800e811b) (w 0x1964344890b02ee 0xee01d815901f6 0x108c01084790289 0x2be24386628043)) (q (w 0x2892010c0210075 0xcf4216803b81ca 0xe406040dd8e72 0x76436785cf072a) (w 0xf0c0f985ff09d6 0x30608880e501c6 0x19cc32c80b911e9 0x44607c83a681db))) (q (q (w 0x1ce407d80dd01d9 0xa2406040dd8042 0x38c0f984eb072a 0x30619e842d01ca) (w 0x19fc33980b91271 0x37401087390182 0x37613786868183 0x5c2071c49905b1)) (q (w 0x10cc1978431077a 0x19c07140e58182 0xd0c07240e384f2 0x30401081110866) (w 0x39605e8a2a8183 0xb24162801504e1 0xa3c4c2821281db 0x19044c780ed0726)))) (q (q (q (w 0xfdc0bd85fd0c1a 0x44619e83f107ea 0x157419e843507a6 0x51606081d500a6) (w 0xa0c00782b1008d 0x13fc3a282290622 0x154c10080e9050a 0x1a5c08c80b90c96)) (q (w 0x514023c5190ce6 0xfdc1f78021071a 0x5ea074c2bb0182 0xbc4076c0ed0c1a) (w 0xc544c74145858a 0x14ac235814b895e 0x157434184430922 0x52c3cb4153867a))) (q (q (w 0x514143828f02a6 0xfd4029855d086a 0xfbc19e855307e2 0x52e01080e90182) (w 0x3720a2c1450869 0x51206ec287051e 0xfdc06e8053067a 0x30401080e90296)) (q (w 0x16c41b281c481bb 0x137c03e80510b86 0xb2400a811105e6 0x15741478131058a) (w 0x10a4010815100a6 0x560ea80c101ba 0x146143839303a5 0xb14133816f0895))))) (q (q (q (q (w 0x110c248852b00a2 0x8428c80150d22 0x30406e842907de 0x841c6804703aa) (w 0x30415d83f707de 0x5606083f70d2e 0x19fc04083ad10c1 0x3e406083ef0042)) (q (w 0x1a5c2a9801501ba 0x1e6a00ac0c107ee 0xc741de82e70c02 0xcbc05f82d5086a) (w 0x1bc403380e304f2 0x540a885190d12 0x2fc04640478042 0x3ec07182790cb2))) (q (q (w 0x5401080470d12 0xb52023c479002b 0x19c48582790552 0x11dc24286890bce) (w 0x5401080470d22 0x862428680802b 0x9ca023c4850ce9 0xb5418e82e70c02)) (q (w 0x146403380e3017e 0x11dc105805184f2 0x23623c869080fb 0x5d2060c0150d1d) (w 0x224093854d0396 0xa651187c90052 0x129c0bf81df05cd 0x146449586e50bba)))) (q (q (q (w 0x6540e8408987ce 0x1a241f380890d2e 0x19fa06ec0c10d22 0x12c414787db085e) (w 0x34c33186910d12 0x376292801501ba 0x2282074c0b711d9 0x36c26e83fd080e)) (q (w 0x37c01440db8962 0x135c197843707de 0x127404486970962 0x140c23c85190ade) (w 0x1962014c3e712e2 0x70c0e6804312b2 0x1641a680db05a6 0x26e4483800f0ce6))) (q (q (w 0x542ae802901a6 0xdac13c80bf08f2 0x198c06083e712e2 0x2032014c69101ba) (w 0x2cc10440bf908a 0x304044869681b7 0x181206ec01501a6 0x126402841118672)) (q (w 0x1f0c1068464828b 0x514344828f0962 0x28720a5c0dd0052 0x1a24147867f0962) (w 0x93c0a58029028a 0x25e4344414b81ba 0x514258858509c2 0x1f406e814b0052)))))) (q (q (q (q (q (w 0x7406d407d8052 0x1ab40808931019e 0xa603e8029002a 0x5400380a90111) (w 0x11242bb40078052 0xb9c0a3874300fe 0xda413f8283001e 0x13f4281850b06d6)) (q (w 0x157405c86df114e 0x7b41f384430a32 0x1e01480c1000e 0x85a00ac5b90bf5) (w 0x184517402993de 0x226240845e80fb 0x85c2c6824f1235 0x3061b788aa8153))) (q (q (w 0xde206dc5f10701 0x49450340dd8e6a 0x16d41e48620828b 0x52e20688f8828f) (w 0x3a61c180e90701 0x3a0a9c59f1085 0x55648082cf09b6 0x55e17182e506ad)) (q (w 0x92a0acc3e112e2 0x13ec2b9899d02aa 0x35c48a839d09de 0x10dc2aa871d01aa) (w 0xda40ac415587c2 0x5541ab415f8d4a 0xb940af80530d56 0x10ec081843705c6)))) (q (q (q (w 0x149c346415587c2 0x1a2a0afc1570a96 0x55c2a584fd02b2 0x10dc0aa815f00a6) (w 0x5561f0843b0206 0x55e02980070d15 0x2454460811f001d 0x24041ce82cd059e)) (q (w 0x10dc0aa81570d1a 0x67406b824b01aa 0x15541f085730ade 0x40c17182e506ae) (w 0x3561f084370876 0x55c06a871d0d19 0x1a3206ac51702aa 0x40e34580d7800e))) (q (q (w 0x8820aac4850d31 0x14b44ba4159808a 0x5be18e82e682bf 0x5c620482ab0739) (w 0x27320bac4f91071 0xaac4a0417788f6 0x154c2d4417f8982 0xbfa0cac5750aee)) (q (w 0x28da0cdc4f70a16 0xc346419d89fe 0x13a0e1c103036b 0x18fc252404f8682) (w 0xfdc0e841c58bf2 0x158c2a382ec83a7 0x1b020efc3d5047a 0x12b20f7c36307f6))))) (q (q (w 0xbc415f41f184ea 0x57e205815e8413 0x28c2106c4a708a5 0x88e0ea80a5015a) (w 0x14b4193832b12c1 0xd841bc422781ee 0x3ca052c0a50457 0x6f61ce81bd064e)) (w 0xde2116c8171209 0x540e742478f06 0x73e128887e802b 0x92e134849f0d89)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6980034645),(2,391858251249393671),(3,139102516093015),(5,127008694263955),(6,122059683528839),(10,2140043014223769698320),(11,1843221),(14,1310853),(16,900819989153259574),(18,73753182877616450571665549),(19,14295408774),(20,8486430125394151063735),(21,73753035303672658330419349),(22,9002898420463094104198),(24,563003834994483255),(29,51130982113313),(35,900818889641631796),(39,74962403583876895995142161),(40,1139538263369392297),(41,16979255381),(46,923348437818286213),(52,4021858624766025973828),(53,66800826099900788803485832),(54,68726725247027),(56,486445939729702929),(59,27203967239142594794635270),(60,9113736524087724253348),(61,67102983902949884982067334),(62,14295834757),(63,6567824606745649446964),(64,9408965503957450809504),(67,1121513419298078868),(68,4464607518428148318249),(70,15436030057),(71,141574580437472461833310830156004314120215),(73,1153061707238965408),(74,140754602934455),(76,17114325164),(78,14161494171),(82,50583239565331),(84,968374536339710062),(87,11275280489),(93,116560313360519),(95,3800421132488084480022),(96,74357424422001727719497865),(97,10256777048639016419346),(105,141304223744096),(106,1153060607929073883),(107,139102583955577),(109,9003002019749346033870),(110,414377898989232148),(111,4685941425714630156329),(112,1040435979809603719),(113,117111948648617),(114,1787976884513071108),(115,4685941425712012795926),(116,73753035276651610053705896),(117,139103322218702),(118,2109610787862593415526467190202438),(120,68009087940328049544929415),(126,563000534983155748),(129,139102583201876),(135,69827176153135),(136,802216580627654234583068639236),(144,851279296895164548),(152,468430991934283783),(153,283758665985802284),(154,1040424433662099591),(155,103366375415977),(162,17531453724441157293981700),(163,37782363308677425270931460),(164,65894131933376791251583111),(165,136904298914005),(167,1035927981732978822),(169,77078356088885531173904590),(170,954873080286355540),(171,16979533911),(172,9076694405056833142919),(175,1148557009174143191),(183,119860794851527),(184,127008694264015),(186,16846086342),(187,463918595744276548),(189,1783478785128718412),(191,9408884439714182652111),(192,8456159284),(193,436889300727308295),(195,567488191759032366),(196,38388006895679902000422967),(200,110513066606725),(202,76473708774693921722433724),(203,29140078370836),(205,117111747141780),(206,122060220711091),(208,468430989786751023),(211,30239925592079),(213,30240126828564),(216,8818012098225100103718),(218,14362148949),(219,135252212621487),(222,8191322730618191741062),(224,16040902799),(225,139102583201896),(226,4575283464424686731308),(228,68723436593188),(231,69826370822199),(232,572013783833829449),(233,572013784035156041),(239,4612176964118320218158),(245,495449290224042025),(247,572013783632502857),(248,1135037411715752108),(253,103366241058964),(258,136901949841589),(260,468425493705203782),(261,126457259958377),(262,9335151503864684380324),(267,12752183462),(271,69827377741886),(273,25995041347460474903633926),(275,9408839394920540651680),(276,1148555359436914863),(277,50583239294995),(278,824249999797756007),(279,11946410038),(281,9445872513349314060436),(282,119859586490514),(286,8389361723),(291,563000536660934676),(293,563000536661073993),(294,16912982191),(299,9408965512754617893036),(301,140200551833772),(303,139104932864213),(313,1139527817807634633),(315,127008492937348),(331,490925348289396781),(333,468430992672481327),(336,9003056067342115274885),(342,126457259827241),(345,77077839584549018143350918),(350,127006747828393),(360,1044949476249747589),(366,1148557008704381135),(367,224306412503116),(368,138553499295951),(374,4612176960270029504558),(379,1044947826982305928),(383,1098995421161300116),(385,139104932864215),(388,572024227046481959),(389,1139538264241766564),(393,941361730507317316),(394,53331481927712),(396,38387453479846891496267846),(397,69824827482185),(401,135254360342735),(415,3837359656632179826705),(422,123709689569481),(424,123709689569425),(425,1013431976714641553),(440,3837251556495415623687),(442,70126184003803232857030790),(445,77078245480481431733387424),(449,120960574849172),(462,14899929286),(465,123709488226505),(469,52232909922324),(471,468430991464464431),(472,127008023060627),(476,999917325514866823),(482,3837314620635906121735),(483,47832917008403),(485,66527366406229),(492,9076694401208206639236),(512,4649007398023202455628),(530,140204444147890),(544,77077581330118790929023142),(547,9003060563795521085588),(556,4095641109555126394930),(557,12282404997),(582,2040039),(593,980486898346122076380306292777),(597,9003056067342383816868),(601,56631426146377),(613,563000534513369133),(621,1044959371854258309),(647,8389304373),(658,109962438058089),(668,1035920281392980070),(670,9335151507164628623561),(671,17181909224),(672,1148553160883421371),(676,46733271162933),(700,1148536116574019782),(703,4464575966839121977352),(708,609136323133165828765366542398),(712,77380661420849021262217422),(715,1153061708313116862),(716,113260906021007),(718,17114833145),(720,140204444647649),(726,2804229396311381688324),(728,216055242866692),(729,15503990999),(730,218254266122244),(731,414377898519330836),(733,222652312633348),(734,224851335888900),(735,1108019661034135700),(736,53332018798624),(738,222852783818390858872406556678),(739,1008921229322190983),(742,3252503),(744,3350807),(746,138001461469350),(747,38085258954455229361668140),(748,1212561),(749,15235268791),(753,999912929481719953),(754,105015844151468),(756,633902377325937933076073472041),(757,222105442885678),(758,32989308690452),(759,139103053717710),(760,119861063303365),(761,217707194990636),(763,222105241501740),(764,224854020571180),(769,567488191557648428),(771,51682885427219),(772,1153060604975915181),(774,3252549),(775,3318085),(776,571987392802971689),(782,222657145061452),(783,26643054691),(784,217709342736460),(787,27112816739),(797,18135842856281025699545094),(798,4575283472122610548780),(805,12148088979),(806,140200014921900),(807,1098995421160833093),(864,463922444504809545),(867,69825297276990),(870,1153061708313116883),(872,34088551882774),(875,140202833797330),(878,1843336),(879,120960574963893),(881,141303955308668),(883,17114521810),(884,17114521813),(885,1114208),(886,999917328266281095),(887,17114259634),(889,9003074081740625051817),(890,74357498236005668642955430),(892,135255031472338),(893,968384434159108228),(894,9445881522748867313852),(895,122060220735623),(896,105007051849766),(897,387322213545590788),(898,17114521798),(899,136905574121655),(900,3320765255823988736044),(901,140754200223925),(902,140754200461495),(903,120960709206197),(904,140200484724914),(906,105015844151461),(907,15101255878),(911,139104932864183),(912,118209782366374),(914,69827377766453),(915,117112082866324),(916,13490094225),(917,69827377725500),(918,16712122600),(919,32989040255012),(921,563000534983155732),(923,572010484829167686),(925,34088551882790),(926,9445881522749001547998),(927,2140029502323630850052),(929,139100905971886),(932,68725986951200),(934,108308070047826),(936,1139538264241840292),(937,53332153114644),(938,3320765255824928448516),(940,69827377856604),(941,53332622934089),(942,122602056810569),(943,1099005867595431973),(944,50583239802933),(945,53332018872373),(946,69822679752751),(949,436889300727308296),(951,108308070047764),(952,73753035303646265017598037),(954,1107989974220128428),(956,1098981675453816996),(958,32989040254996),(959,4058752127206357917734),(960,563009333223923732),(961,68725651431484),(962,563000536661000252),(964,436895898602676292),(965,53332018872340),(966,53332622876704),(968,53332153114677),(969,1098995421160382485),(971,1148555359906676919),(972,81922005327925),(974,1121499673590669476),(975,7674566190327676371077),(978,1187975),(979,68725181440053),(980,122060220833975),(981,68727664451629),(982,10738630665),(984,136905708339381),(985,53332488224785),(986,9298257996474201030804),(988,1013430876867526816),(989,1098996520874180756),(990,68725315903508),(991,68725315903541),(992,17181909193),(993,4058752127208035762198),(994,468427692459982856),(997,140754200477909),(999,135254360244371),(1000,1107994922022486151),(1002,38387490413869084560539692),(1003,31435871762645741338026025),(1005,4058752127206894788649),(1006,11208491143),(1007,69827377872990),(1008,1153045214095081632),(1010,117111142907997),(1011,31131979875570177766735876),(1012,127005875388591),(1013,97318457409577),(1015,609133602644441471967937970214),(1016,936859236700323909),(1017,1035937873579024425),(1020,9076843046387410083975),(1021,117112082825397),(1022,124807187701924),(1024,124806717800596),(1025,118211795779765),(1026,140202833797318),(1027,9003029029250066129060),(1029,127005875388551),(1030,463918595878494230),(1032,572014334193565744),(1034,8560329696077853819015),(1036,824228557777330270),(1040,4685936913317500477481),(1041,1139528917520589001),(1042,9664077865),(1043,69827377872958),(1044,17181909207),(1045,37782953658532082641051652),(1047,1130537662727880868),(1050,69825498669118),(1054,53332421550148),(1055,69825498669088),(1056,572010485097603104),(1059,3837386691973973729321),(1060,7674777890300112208007),(1063,130299510718544),(1064,53332018831392),(1067,14430101702),(1068,68725651243067),(1069,9408965508355497582782),(1070,69827176046639),(1073,3837386676580274069545),(1074,30239858483222),(1075,14967038078),(1076,468430992672219143),(1077,3837386691975651647561),(1078,1135029716073300092),(1082,130857387614409),(1084,468396903785209861),(1086,14429184071),(1088,68725651497020),(1089,122060220809399),(1091,12819292332),(1092,8191322703127045267494),(1094,1108007568553853075),(1095,887284450118410310),(1096,1824027674583752780),(1097,1783495277937418316),(1099,14967038156),(1100,981902929958609095),(1101,127008492937417),(1102,1098998719897100436),(1103,463901001544548359),(1105,140202431144134),(1106,1076488417469587590),(1108,609136020496080757307890466964),(1110,17114800353),(1111,1107986125593673863),(1112,87970863521925),(1113,122602056810576),(1114,110510717608068),(1115,16712122569),(1116,1099002564899086405),(1117,74357424376962982667149446),(1118,1121522765482492051),(1121,959370086871089300),(1122,453117490250211826354417614911),(1123,453124442385452955703035224137),(1125,136901480038575),(1126,135254360367302),(1127,120960574890132),(1129,1098999269787607236),(1130,105011884302446),(1131,9224480056519031406770),(1132,463901001544704022),(1139,936859236700323973),(1140,5903624693511411515460),(1141,127008023134406),(1142,8560239617486827618436),(1143,2140029502325107499012),(1147,1013427027905642644),(1148,136904097587413),(1150,8560329692229227577479),(1151,16846143703),(1152,123709488177287),(1153,13490192519),(1154,69827377815614),(1155,120960574890165),(1157,14295834771),(1161,138554371571901),(1162,135254830178519),(1163,122056529363007),(1164,16712007895),(1166,7933032307332180639879),(1168,120960709206217),(1169,16510574807),(1170,135252212498579),(1171,968378385771675814),(1175,117110136520868),(1176,1843348),(1177,16711753911),(1178,100617461989524),(1185,38386715538020300621275180),(1187,77380587633871626241040558),(1188,8191336258459906752654),(1192,391858251249369095),(1195,572025879065796695),(1197,1139534415213011125),(1198,1098994319703179412),(1199,4021858626415561875526),(1201,563003285574426644),(1203,563003286044188745),(1206,121501739794485),(1208,120960574963913),(1209,118211795796151),(1210,9408979023553500029150),(1212,4058752127208774099017),(1213,54432000286740),(1220,12148015251),(1222,57179973738535),(1223,37480759160173565156376652),(1224,122060220457095),(1225,8191322755910046105732),(1226,69826371084375),(1227,30830486416546749686530052),(1228,38386900045993434027507756),(1236,4058752127205888040982),(1237,122060220588179),(1239,18135842874295424141901830),(1240,572024230133956687),(1244,120960574890117),(1246,563003285440184340),(1247,459421593857802316),(1248,463904850171043881),(1249,3837386668332997222408),(1251,16711868617),(1255,549493036447842323),(1256,1787996129121157170),(1259,14295392392),(1260,108312298430598),(1261,1139534415213011140),(1264,4685936917166730846270),(1265,123709488275639),(1266,179771359150084),(1267,68726725238869),(1268,1148522370866495654),(1271,1035941177416278183),(1273,69827377856572),(1274,50583374045252),(1276,117107921231941),(1277,1035941177416278159),(1279,572024229798355023),(1280,68725584339012),(1281,549493036112338963),(1282,3837206520499544596488),(1284,68726725271643),(1286,27203708975711765798461486),(1287,60480119504941),(1290,563017031013433421),(1291,468426593351049284),(1293,752161617890566214),(1295,554003234286264358),(1296,4685968447862754492454),(1299,110512261300245),(1300,468418345939894319),(1303,14295302277),(1306,53332622876752),(1308,1139540463667921060),(1311,468412297619251205),(1313,563000536124137532),(1330,1819484489450373164),(1335,74357498236005667501957255),(1341,9335151503864080212132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613238,get4 s2613238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe92123c3db048d 0x127c2af4255883e 0x92e1eb824a84bb 0x1f9206fc47d01bd) (w 0x634403426f813e 0xcf41f8842c84eb 0x1044080800c850b 0xa4627183988513)) (q (w 0x158206ac59f01a9 0xaa62fc82ed048a 0x230a158c0b7070d 0x13f422342bf8172) (w 0x1c9c13c88ec859b 0xc94194839c85c7 0x914250856685eb 0x18840a38880848b))) (q (q (w 0xc462018914860b 0xac219dc4170be1 0x10344c9427b84f6 0xd1618f83588563) (w 0x8b213fc27f11ed 0x1c5a116c4650246 0x25ca1a7c7db050e 0x107419d4357855e)) (q (w 0x12240e584de8677 0xe1e29a83a48397 0xfb21c4c2f907d9 0xd1e17c82e7068e) (w 0x15e21c5c06f01e5 0xe3e190831d0d9a 0x1ca21d2c869113d 0xa1c22f43a7813e)))) (q (q (q (w 0xe6e1ad84e70736 0x110c24781bb08e1 0x13242668531054a 0x54e20581528377) (w 0x1e221d4c0611169 0xd414e43ad84d2 0x10b214ec2c50596 0x23aa1d9c3f90662)) (q (w 0x14d449243c3855e 0x1f7c267842c87a7 0xfb6298839e87af 0xeea1f8c3e505cd) (w 0x9c21ddc38113b2 0x44416442718c1a 0xffe2ac85908223 0x16544a381bf0e79))) (q (q (w 0x63c2f241bf8aa6 0xd942e242318462 0x94183436586c6 0xa1c50d8220804b) (w 0x8861cf839d0a16 0xc1e29982af14dd 0x47c17382810419 0x924101420d8a3e)) (q (w 0x15da101c51f023a 0x784405440787d6 0x105c22d800e882f 0x147c29985be882f) (w 0x106405884168833 0x147c08e8a7a882f 0x107628786948833 0x149433684890d39))))) (q (q (q (q (w 0x10be0f387148857 0xe8221dc51d11ad 0xc441a84445856a 0x1d6413580688893) (w 0x1f542fb82090b76 0x11640184069897a 0xfec034839103b6 0xa3c10f83c7017e)) (q (w 0xd8c03440318262 0x9442c086070d82 0xc614781310062 0x8243ac82ef12bd) (w 0x87c0d687de80d3 0x9ae23c8538817f 0x352177c5270f61 0x145c29e40d5880a))) (q (q (w 0x8ce2d182328723 0x101a1c7c41b071d 0x108411344078a32 0x3a628e80e8844f) (w 0x39a227c3231151 0x122425140e788fa 0x13e0a8804e88ab 0x116634f847f0d6d)) (q (w 0xa22ec4790d6d 0x289c3de40af815e 0x14c001845d08bf 0x117c057445d815e) (w 0x136c09a800e88bf 0x117c33d81190c96 0x19c001847700a6 0x107422e8443015e)))) (q (q (q (w 0x1a7a057c10100a6 0x1d3415e4135890a 0x14dc215850f008e 0xd7409a83db0416) (w 0x11e00180af00a6 0xaa2057c9bf09d9 0x1a32154c2df0a8a 0x1a4c15ec68b008e)) (q (w 0x110c24786f48857 0xfc158445d8a62 0x1c5c080801d019e 0x14c00386a28563) (w 0x976178825c88bf 0xbc6187830d0fbd 0x6960d281ad08c9 0x25c2186c989001d))) (q (q (w 0x1d52232c36907be 0x42c2de446785d6 0x11be29185a688d7 0x16e02d8055001d) (w 0x11ce1b483df0dbd 0xa3c1fb88c513c1 0x2d405883d888eb 0x13d44ae43d983c2)) (q (w 0xd7c1b080768937 0x1c82251c37d06f2 0x240c18644a583c2 0xdbc36b41918322) (w 0x71613481c4861b 0xb7c4a185d10185 0x12b6275835f06c2 0x12d625a812708c1)))))) (q (q (q (q (q (w 0x10ca25fc4f5073d 0xcf451a43318662 0x3c608280f0898b 0x1fba263c5530b55) (w 0x72a264c35b09ce 0x21a403b41cb8942 0xcd41fa842c8943 0xb9617283fe87eb)) (q (w 0x135c26e81850029 0x61619389fa802b 0x160c11f830f1285 0xd7c175877d0d8e) (w 0x2ac3b1837d09c6 0x32175c3cf085a 0x21417e8355063e 0x3603780550116))) (q (q (w 0x156202840f05cd 0x21629585590b29 0x22e27a84fd0b7d 0x24ba17ec4170ce5) (w 0x1054172430f83c2 0x4bc3b281ae85cb 0xd5612981a7097a 0x24521ffc23b10b1)) (q (w 0x1eea202c52d082a 0x273a016c521005a 0xf416941d983b2 0x90c4f94417808a) (w 0xf601e8216899b 0x133e35480470d45 0x9044f9818b03f1 0xf541eb87588317)))) (q (q (q (w 0xf5e22f86a883f3 0x1a2a10fc133043d 0xa04173445f8a1e 0x103422484388503) (w 0x90c1ea856689a7 0x13b628988d289b7 0x84410780370445 0x145429d420f83aa)) (q (w 0xb601686728447 0x1c22279c7f91029 0x14c34644f9906a 0xa5c2b045018d16) (w 0xbd40af42978482 0x102c25f42f582a6 0xdd400482e28a4b 0x21c27e83a90f62))) (q (q (w 0x242c13c8495091a 0x14641dd8384810f 0x1372171c55507c6 0xcec47c437590ba) (w 0xeee25984a28677 0x106c2bc83250e79 0x25444d743258a5a 0x158c3be84e30142)) (q (w 0xf540ea82430996 0x12ce4328a2887c7 0x215a210c4210bc5 0x94c1544539853e) (w 0x209c0e78a1507fa 0x14f62a289950fbe 0x226a14fc29f1239 0xca643a81bb0652))))) (q (q (q (q (w 0x19ca074c27901d1 0x81433945438e16 0x151e07f88b0840b 0x20ba0f2c1e50ce5) (w 0x12e41ba454b89e2 0x97419c82ca86eb 0x2bc04b839884bb 0xb0c2da81a506ca)) (q (w 0xdd422a8a150582 0x151424584b9021e 0x2be026804b0636 0xbb43ac83dd0551) (w 0x2742057c31b015e 0x17dc2f985bb012e 0x2fc1cb82c10396 0xd8c1fd839503a2))) (q (q (w 0x1340258545015e 0x25e0898672809b 0x19ca057c1fd0ce5 0x7fc33940bf8402) (w 0x2e605c86728227 0x19ca0e8c1fb0ce5 0x2c433941fb8a3e 0x2d605a86728163)) (q (w 0x19ca0fec5150ce5 0x148433941ff8a36 0x45e08b86728403 0x19ca0f0c1e10ce5) (w 0x46433941e383c6 0x47608e86728233 0x19ca08fc11f0ce5 0x1b7c33942498492)))) (q (q (q (w 0xb063bc86728553 0x19ca161c79d0ce5 0x1ec433943398b7e 0xd963fd867286c7) (w 0x19ca1cac8030ce5 0x1ed433943978c12 0xf763a186728733 0x19ca0dbc1b70ce5)) (q (w 0x200433943fb8ffa 0x1456483867288ab 0x19ca28dc95b0ce5 0x1c3c339451f926a) (w 0x2ee0f680ba8a43 0x19ca22dc45b0ce5 0x1e43394137826e 0xafe15f867280f3))) (q (q (w 0x482177c2ef0ce5 0x834339412183da 0x960f68024841b 0x19ca101c2030ce5) (w 0x11cc33944198832 0x1296252867288e7 0x19ca24dc49b0ce5 0xc3c33943d987b2)) (q (w 0x6460c88672861f 0x19ca045c08b0ce5 0x7b407442238446 0x7b651f882a81d3) (w 0x2824112885d1419 0x209c4f989b109b2 0x8962a28a150fbe 0x8743ee81610299))))))) (q (q (q (q (q (q (w 0x131c2cb4161819e 0x1432263c52b0b36 0x36a26cc55b03c6 0x114a06dc3670a3a) (w 0xe0c28380b70242 0x90c39940b78702 0xf7c1d182e68243 0x22621c1c92107ca)) (q (w 0x209a1d1c3e107d2 0x14c34a43df9286 0xfa6045888287c3 0x13fe27784ff017d) (w 0x12b2286c31d0fc1 0xbce1bc837d05e6 0x14fc16684ff0445 0x1eca111c0b90f96))) (q (q (w 0x6b439d42cd81f6 0x71c26e81a98352 0x9c06641ad890e 0x242c1d482d30546) (w 0x2e406644ad84f2 0x33229fc90b0752 0x242c1d4837f86fe 0x1a1427285608a9b)) (q (w 0x1a52272c77d03e6 0x27c10e84e50486 0x1274253850b09fa 0x14fc2a688cf004a) (w 0x12b417382b9082e 0x38c16c82d3091e 0xda428382790a3a 0x9648583a906ce)))) (q (q (q (w 0x92090c3d50241 0x12d215cc369068e 0x65c0f9863b09d2 0xd1e33486ad0486) (w 0xd1a1d7c1c7075d 0x123c01786950242 0x3a4007809f08ee 0xd3415c89b9119e)) (q (w 0x3a64858369004a 0x1bcc16a82fb02dd 0x141c13c851d0932 0x9448583a906d2) (w 0xb541c8816e8573 0x2dc203416f8a0e 0x147417385ef05f6 0x15da17dc3690a06))) (q (q (w 0x140c1bf851d016e 0x197c0e68810816f 0x196a1bfc66d0d6a 0xe46003866700e2) (w 0xe4433680710cbd 0xbec1a480b7093a 0x3a40b78477092a 0xcbc1d4836704f2)) (q (w 0xae44858369004a 0xdfc12b86bc80e3 0x2de19783890832 0x2dc34680070711) (w 0xc7c16a8477091e 0xb9c1908349063a 0x145405c82f9010e 0x941a682b900e2))))) (q (q (q (q (w 0x141c1b483670752 0x242c13c84fd0a06 0xd6406b82e0804b 0xb34330407185f2) (w 0xd1c35840878242 0xb4c15185ef010e 0xbe01783bd00e2 0x11941f2834d0291)) (q (w 0x3c02c897104f2 0x1474012827b1216 0x21e1a4884880e3 0x10e169804300d5) (w 0xe241da83b70715 0x21c2f780ff0086 0xbe02c809f005e 0xe22021c48f11f9))) (q (q (w 0xe7416985ef076a 0x1ae02c82a7053e 0xbe035826b005d 0xd64067808302d5) (w 0xb5417082f9008a 0xbc24c805101c6 0x164021872706ca 0x9ec485800f00e2)) (q (w 0x9e401289710a3a 0x1c418e85c6805f 0x147413d890b001e 0x10e012897105f2) (w 0x10c16a84950d25 0x242c007802f00b2 0x9e4012851d04f6 0x1aec04f81208087)))) (q (q (q (w 0x125415186af0bde 0xbc02182d905a6 0x242c007805900e2 0x147413d827906ca) (w 0x9601289710e4e 0x12fa017c3f703f1 0xd42de404389de 0x1ae28e82fe80a3)) (q (w 0xd8a038c34d086d 0x47416140878a52 0x2de0db83dd02fa 0x287a071c3611405) (w 0x3a62588375131a 0x52613483370589 0x8820b7c0ab01b9 0x67c50f41f98a6a))) (q (q (w 0x1efc1f0419f90ba 0x47e08f800e8443 0x1b4212bc5351119 0x279201bc73b006e) (w 0xa741b08035015a 0xeb40a4837d0f8a 0xbba0a4c33d04d2 0x354038426b892a)) (q (w 0xdc2038c40b0b3e 0x22c15440d58916 0x3fc006408b8172 0x94c184873a801b) (w 0x6260c483e084f3 0xbc425d83fd0631 0x224419882de84f7 0x17dc2fc883f062a)))))) (q (q (q (q (q (w 0xa8e3c98562853f 0x14209bc1370cc5 0x14616582c50022 0x11c2154c3cd0f01) (w 0x198a159c46d0566 0x167c2b741198232 0x5b433142b98aa6 0x8f412285f682db)) (q (w 0x44a122c0a30b76 0x2fa089c4f50a16 0x1a6205fc0b103ca 0x142c05742c3879e) (w 0x126c22242cb89ea 0x24066801f00c2 0x44c1d0401f816a 0x77a089c0cd007e))) (q (q (w 0xb361ea856707ea 0x8b2169c4870005 0x198a116c4b1051e 0x123445e405780ae) (w 0xb86012869e85b3 0x1df2177c4830fad 0x125c33142a38546 0x5a60b4866285e3)) (q (w 0x226217cc3b1001d 0xa9c1b3882305c6 0xb8e1438862854f 0xb9212ac52d04a9) (w 0x106c44d42e58a5a 0xc2629488ae85f7 0x149218cc47d075d 0x68c0cf431d8a5a)))) (q (q (q (w 0x68e24684c6833f 0x134a159c52b0565 0xa5413d431f8a6a 0xc623f803084f7) (w 0x198a04bc0970cc5 0x126433142958922 0xd262498662868f 0x198a031c0630cc5)) (q (w 0x17c331406780ce 0x45e08b866280bf 0x198a09cc1390cc5 0x4f4331413b8276) (w 0x50e0a18662827b 0x198a0a0c1410cc5 0x46c3314115822a 0x58e0b186628237))) (q (q (w 0x198a09fc13f0cc5 0x594331416782ce 0x5ae0b5866282cb 0x11420a6c1510299) (w 0xb520a8c1fb0232 0x9434542d580ce 0x3a1b0c68906b3 0xafa1b1c67f027e)) (q (w 0xf4c00742bf83c2 0x19c0b4436980be 0x27a4285888286e3 0x11a41ce437f84c6) (w 0x86a1c4c5330b36 0x98c1bf83890a0a 0x130c0d1421b8a66 0xdd4384426584ca))))) (q (q (q (q (w 0xe26246869086ff 0x6ce09c81b3042d 0x1622037c06f0299 0x85c10e824f0a12) (w 0x85a1c5c5330282 0xc8c0144391827e 0xa629a8367119a 0x3a1d6c063019d)) (q (w 0x6ec19084f305a2 0x14c443a848f0886 0x9840a641bb854a 0xec40f483d30e22) (w 0x1840338059001e 0x163c29d41e9819a 0x27bc3e8821709ee 0x123444183a1056a))) (q (q (w 0x53215ac3230a46 0xbc4130858f1322 0x1c34383821d0e22 0x2462130c523091a) (w 0xc2400742d185e2 0x862184c50b06d6 0x22bc1cc824d029a 0x2e429781e1057e)) (q (w 0x107c04042198402 0x13a4380885a849b 0x4ac3ed8847095e 0xe6602f8a2e8643) (w 0x23321d7c2830729 0x48c44443b59176 0x12c440c80a907de 0xe740c280f68153)))) (q (q (q (w 0x2d408b81d0876f 0xc3c1848446822f 0x21e04381fd0172 0xed20fec36f0df5) (w 0x5041b4430986ce 0xda61008338861f 0x5a2043c45b010d 0x5aa0a7c16d029e)) (q (w 0xed610b821d085e 0x79c10b813902f9 0x5da0f3c64d04b6 0x147a0bbc2670682) (w 0x640d542178232 0x8ec2f640198036 0x72423582de8037 0x135a0e4c2ed093e))) (q (q (w 0xf1211dc1cb0bae 0x724310800104e2 0x2fc0074001893e 0x58e02b805f02c6) (w 0xa620e4c3b502d1 0x16b430a846305b6 0x8ac2d884e70fce 0x16dc085876306fa)) (q (w 0x2ac06e823f0472 0xfbc17742718902 0x116214cc28f0bd2 0x4ac3bf42db804a) (w 0xea4473800e85bf 0xfa2177c36f0dda 0xe3c177434187b2 0x57c075832b064a)))))))) (q (q (q (q (q (q (q (w 0x1c603883a30816 0x130c0be81150955 0x165c278855b05ce 0x2162218595010a) (w 0x1282037c07300dd 0xdf411583ab10d6 0xcf41e7842d12f6 0x1ce069868b0d12)) (q (w 0x1c842c781230fdd 0x1424283843f0bb6 0x45422640d38a5a 0x3a091c5170952) (w 0x5b20afc05700be 0x9320c9c1930332 0x19fc29b85ab0aa6 0xe44452819c8333))) (q (q (w 0x107c13186ef0f2e 0x48c29b85ab0aa6 0x14dc2d5820b01a6 0x170435140d383ce) (w 0x3e406986ad0d36 0x82c0e1867f0332 0x1292069c5370b56 0x107c04a4199827e)) (q (w 0x34e069867f012b 0x82c0cec1b50d15 0x1a22069c0d30387 0x1cc37e42ef8b82) (w 0x1df411b85170952 0x93c04c86d1041e 0x219c17780f906f6 0x15ec2a9868b0d22)))) (q (q (q (w 0x82c069852d071a 0x1a543d3868a80e7 0x70c34780d300e6 0x27c3b7841880e7) (w 0x92404b81d107f6 0xf3c07c837b0132 0x219c296855305de 0x1b3412a40978af6)) (q (w 0x36407981c1030a 0x46404980bf02f2 0xf3421a80f903f6 0x25c2d5869505ca) (w 0x1a240ce833d10ce 0x82c2bd85370d16 0x1d82039c68f00e6 0x6fc19283bd06b6))) (q (q (w 0x14b42cf81530086 0x14dc21586950816 0x1a5204bc50f00e6 0x115422940d385ea) (w 0x159c04f8267093a 0x7ec1ed82470f0a 0xb2a069c0d30232 0x34c11b86d70232)) (q (w 0x25c03985370856 0x440d540738d16 0x4600c87c50026 0x1e341ad83ef1105) (w 0x3e434780138ec6 0x19fc0398067019e 0x34e3e7800e812f 0x6414d83a50e7d))))) (q (q (q (q (w 0xdf4273823f0472 0xf3c3b185490456 0x3660ea86910156 0x25e046868f012e) (w 0x1ee2038c59f00e1 0x1c420e4153869a 0x252038c073012e 0x1c434540958b56)) (q (w 0x1c4280841c80e3 0x7c0fe40718d16 0x14b429c87050dce 0xc5c4278194803f) (w 0x25e1de83bf0802 0x102c29683411009 0x1cc038801e82f3 0x7e345808d036a))) (q (q (w 0x1160b48045029d 0x6ac00d824111dd 0x25c21a40718efa 0x1ce29b88510866) (w 0x285c41e81490c79 0xf3c225842d04ce 0x12bc50784d7093a 0x145c09180990346)) (q (w 0xcf422184570aba 0x1cec4c68070812f 0x1a54042824f041e 0xcf400880970b56) (w 0x107c29585370d12 0x110c0bf867f071a 0x1a22038c01f052a 0x1c63478071090a)))) (q (q (q (w 0x21634484850339 0xc3c0e4407180e2 0xa5422183070282 0x7c038852b012f) (w 0xacc3fc81c88133 0x5042958443052a 0x7c0388099032b 0x13d4140845080e3)) (q (w 0x9dc08d86d7080a 0xa540bf80710816 0x1c204cc01f0886 0xbe2038c099057a) (w 0xa941a482d504fa 0xb9a04cc45d0286 0x19c45182fb05ee 0x7c03882a50692))) (q (q (w 0x63412d84408237 0xd24033837102d6 0xf8c33f41418282 0x140434686950282) (w 0x7c038811b0d1e 0x10ac15288048237 0x7c29b80710236 0xc0448981d080e3)) (q (w 0x7ec22684510056 0x46e22182950232 0x110c08c81fb0ee1 0x2be0f180ae8283) (w 0xdb426c826502f9 0x5fc3a882e7082a 0x14ac22181190246 0x7c038829503fe)))))) (q (q (q (q (q (w 0xa540a041238d2a 0x5020a1c3cd0283 0x506038801f07b6 0xf8434641238246) (w 0x1c400f81430246 0x129c02a41238d1e 0xb7407582b9037e 0x7c295859f03fe)) (q (w 0x1a5202ac12300e2 0x15634580550282 0x60a038c4af03f1 0x98c03841238526) (w 0x154c20f867f0f2e 0x1c63488055090e 0x1a34038848701b1 0x1662038c05500a6))) (q (q (w 0x89c07b85d500de 0x1c420e406f849a 0x140c143832080e3 0x366296839f073a) (w 0x25b2038c0710d1d 0xc7425781bf0736 0x102c296859f12ea 0x404131806e8283)) (q (w 0x12040a0840b0d0a 0x364287807100aa 0x15424080710816 0x6e40a6406f8d22) (w 0x11c037868c8283 0xf3c0b7406f80e2 0x8e40e2837c80e3 0x71c03880ab079e)))) (q (q (q (w 0x12bc26e84d7141e 0x1a3c344833d0f2e 0x19fc2a98055090e 0x1c620f806f1136) (w 0x15ec038886d0435 0x252038c67f00de 0xb2204ac55d0a6e 0x50e199804b051a)) (q (w 0x1c633f809500e1 0x5140d681870e75 0x1a2204ac239067a 0x29408580951136) (w 0xf3c0cb85490356 0x154037857b0156 0x1c620f868f00e2 0x1a3403885b300dd))) (q (q (w 0x362037c05505a6 0x15ec348818110ce 0x1c60378055090e 0xbec451805d05cd) (w 0x95202ec2a504ee 0x1e2c007835b055e 0x25604f80b50162 0x2c614387ad0ed5)) (q (w 0x80c3f5800d023d 0x954285836f00fe 0x1a2434786950162 0x3e407d8659012a) (w 0xf74344833d00e6 0xe342bd82651136 0x1c43478055090e 0x219c037869503fe))))) (q (q (q (q (w 0x2d4007400d8af6 0x1c60f489ab0dfe 0x132414387f106ed 0x1c433f812b0bd2) (w 0xd0c344865900ca 0xf34296832f067a 0x602032c055090e 0x134403640718af6)) (q (w 0xd44d482130afe 0x26f443c82450072 0x1c409585e90992 0x1a442d580650632) (w 0x121c296806f0a6e 0x341e6855d00aa 0x17432c4035883e 0x10d419e83430d12))) (q (q (w 0x17601a800d079a 0xaa41be84d503d9 0xd7c243833d079a 0x279a032c335137a) (w 0x135a036ca011172 0x100418b8a171172 0x110c0fd811d00da 0x24c44d86890496)) (q (w 0x3e41c6857b085a 0x1962036c3cd090e 0xd0c0328689074e 0x14dc2d5806d067a) (w 0x342ae805500de 0x1a3c20f805d006a 0x340bc867e801b 0x364348403580de)))) (q (q (q (w 0x196243840b00bb 0xdb411a822900f5 0x151c0de82ab0a06 0x2405a87170df2) (w 0x14b402a806504ee 0x3401a830d0816 0x26006810100de 0x1a32006c3fb0055)) (q (w 0x1a2c02a800905a6 0xae02081408013 0xd607b80810baa 0x1060ee80910425) (w 0xb2025c04b00ed 0x148405c856d0226 0x1df411b8406805b 0xbfc1c0809f0602))) (q (q (w 0x2202ac51907d6 0x275c37d40658dd2 0xd9c033807d0742 0x17dc0a185ba80db) (w 0x136c11e81df0142 0x1be12183d50242 0x8041b380b905fd 0x1ae03582e680e3)) (q (w 0x95a039c3cf0d4d 0x1240af82c9050e 0x1a242e0868a80ef 0x1fe04b869080fb) (w 0x16c203bc077018d 0x83c2e5837d0032 0x2940ea80370186 0x24e0328696806f))))))) (q (q (q (q (q (q (w 0x7dc22182950ebd 0xdd425885eb0d06 0x9a44488517131e 0x1a1427584e304ce) (w 0x2ac287876306fa 0x2561f983f90d02 0xcc231853500fd 0xd6c1c382870592)) (q (w 0x27c4bd83790946 0xfe41f780f900ee 0x24c2138429012a 0x1a24262868900fa) (w 0xee03e803b0067 0x9442c080fb0029 0xec214803704a6 0xe3403e80330126))) (q (q (w 0x1a2c019809305d6 0x14d404b820a8067 0xc2a010c0330042 0x6ac09a8267020e) (w 0xf3c055850f06fa 0x8423b820b0886 0x8601981550066 0x1ae44bd81230775)) (q (w 0xce35080730156 0xd7c11c826906fd 0x3741be83b309c6 0x2ac1e781970ec6) (w 0x118201dc033067a 0x9c425884e7025a 0xec161869b0ec6 0x194010838d0066)))) (q (q (q (w 0x52411c837e8067 0xecc06e84e306be 0xf3c05581970ec6 0xcc34b8457067a) (w 0x1a240328021071a 0xb1402582c88067 0xa2c27080888077 0x7aa025c9ff0976)) (q (w 0x1132039c4b9038e 0xcec2764077852a 0x1fe443877480fb 0x24cc130850b0569) (w 0x1a52044c5110a4e 0x4141d640958606 0x1a3c1e68694812f 0x2d61e7868a8163))) (q (q (w 0x36a058c0b10d15 0x1a2a063c4030812 0x1a3c1de83cf00fa 0x52c345407d8d26) (w 0x1a4c03e809507b6 0x25649182e680fb 0xe1c285802b124d 0x8e4477402b830a)) (q (w 0x15240fa8279047e 0x7aa06cc1d50156 0xac07b40db8962 0x44e059815e8057) (w 0xc4408089490055 0xe740c289ab0a6a 0x36e0e680da8057 0x47e093819f02b9))))) (q (q (q (q (w 0x31e20483f1018d 0x1a4a096c24f076d 0x22cc1db413585a2 0x36c127865901fe) (w 0x36e348833d1382 0x36c0a0c0a90cfd 0x123415686970d22 0x4041db40db8d1e)) (q (w 0x1a444e0824f081a 0x1a5c24686910282 0x1ea20a0c48d055a 0x50406d4143818e) (w 0x1f603e8693026a 0x15ec156886700b9 0x22433f405d891a 0x4d4349807d00ba))) (q (q (w 0x17634989c70d12 0x1f7a03ec7250d29 0x1da044c4b707fa 0x41c24e84430a3a) (w 0x36e1c980ec80ef 0x342040c75d0101 0x33a068c7a5004e 0x40449881138226)) (q (w 0x51624189c28283 0x1a22070c0f101c1 0x1234347869103a6 0x1a5c02e868d0d26) (w 0x526349859d01e3 0x1a520a5c05d0d19 0x3420a6c33d0e92 0x127c26d406380c6)))) (q (q (q (w 0x1a2c03188d901b6 0x19641ea875b0442 0x3ec1c4847b0d2a 0x52c19e814d01f2) (w 0x19fc0ea86930292 0x3460a4814c80c7 0x10941ea85050101 0x123406880f90d2a)) (q (w 0x524349806301e2 0xd62031c68f0d12 0x1a3c0a580630f22 0x14c12f868a80c7) (w 0x1a4c02e86950d1a 0x90c00b877c80a7 0x14c33f8063002f 0x235401e405380c6))) (q (q (w 0x40449880cf004e 0x1a5c258871f0d2a 0x1a4c1c485130b42 0x2043df868a8103) (w 0x1a34029871f0d2a 0x14e031869300ba 0x17625b83f90b05 0x18e0e38a05021d)) (q (w 0x14614e80510c35 0xffa040c3d70d6d 0x1ba068c01b04de 0xcf40e58011035a) (w 0xf04142401180a6 0x1c240d2882680df 0x7bc034818b0faa 0x6c147847f04f6)))))) (q (q (q (q (q (w 0x266410f401b80a6 0x1eac026825d00c6 0x2026c0530a8a 0x8943e181a50122) (w 0x7bc00d84b1120a 0xa3c02983cb0636 0x1a5c032868c8037 0x36e081869480c7)) (q (w 0x20fc44883310c39 0xc41ef40f1862a 0x7bc147806904f6 0x1b02018c05308fe) (w 0x138c0a38979062e 0xa5c086820909c2 0x4c439780bd0996 0x14c23f828f03aa))) (q (q (w 0x290c16240698482 0xa5a05ec33707a2 0xa3c0ea80690522 0x75c11c81f280d3) (w 0xa542218a388207 0x12f40938a20821b 0x2e00581ba821f 0x37e06f887d0fb5)) (q (w 0x1a3c34885b30d19 0x51e12182a2824f 0x1a3a089c1130195 0x11c34581418282) (w 0x11e02981270d1e 0x14a0a4c36707d9 0x1dc07e414b80c6 0x11c1ea824309b6)))) (q (q (q (w 0x1c34a407788ae 0x52c1f180530296 0x19fa07ec457008e 0xe3407e8697032a) (w 0x3f60298063004a 0x52e00383e30d29 0x53622b8053008e 0x53403b838b0d09)) (q (w 0x115c023800707ee 0x17ba07ec05301fa 0xf0c01383850646 0x1a3428c83670a62) (w 0x1de03b80fd0d2a 0x3f634581890d11 0x21602980770109 0x53602980090d2d))) (q (q (w 0x29400280ad132d 0x1a341ae87370ea6 0x151402e868b0162 0x16211855d029a) (w 0x1402ec5010d29 0x115c02380850576 0x264010400580ee 0x115c0238005010b)) (q (w 0x19fa002c05300ee 0x11c1fb80050716 0x1a3403b814d08ae 0x25629c8094800b) (w 0x11c03b80850009 0x14a002c05308ae 0x6940d740778296 0x4bc0d381a10352))))) (q (q (q (q (w 0x64474408583aa 0x180c2fb83c70b76 0x32444780d0814b 0xa3c0428101014a) (w 0x1e64344813100d2 0x11c00280530416 0x1a3c02980070d2a 0x1de012868d00ee)) (q (w 0x1b0440684e1011d 0xf5405e87830ac6 0x14348828f0486 0xb1c1b5864e810b) (w 0x23e024815f018a 0x594284817704e9 0x4540598363043a 0x14bc0f380cd0732))) (q (q (w 0x1474047851d0cfe 0x1a3c04b86590226 0x1a5c344828f010a 0x14c00286910416) (w 0x14c003869500ee 0x1c9403bc68d004a 0x1a240348030810b 0x1dc04280470cfe)) (q (w 0x9402980070d2a 0x11e00286908063 0x50402988c70d11 0x940188077008e) (w 0x1dc23a8140808f 0x11c16d80810062 0xb840298005000e 0x1a340298007008e)))) (q (q (q (w 0x5407d80f08063 0x560e78a0f0bee 0x7541aa84b1067a 0x1ae2023c05308fe) (w 0xc400f86a70796 0x7e3928053000a 0x14dc00f842b0d1d 0xc402e80530062)) (q (w 0x14c049801f8d1a 0x1a4202ec7250063 0xe72023c005008e 0x1a61398897054e) (w 0x7c1b380470d12 0xc433f805d0d2a 0x15142778146808f 0x1ee202ec3670df2))) (q (q (w 0x99c38b81010626 0x17434a83e713b6 0x19fc34783830d12 0xc6018801f008e) (w 0x362023c36700d1 0x1d8c1be84e30032 0x19434b80ab079e 0xc4345867f003e)) (q (w 0x13ec150405d80a6 0xc4400782cf09de 0x6f40a987b90136 0x24041d180cb06a6) (w 0x1a638b840d0202 0x23fc2bb84b1109d 0x8dc21c8043065e 0x83c01b877d077a))))))))) (q (q (q (q (q (q (q (w 0x103403483b7049e 0x19fc34786950202 0x49c01880050d16 0x18c00f838d00ba) (w 0xde00f838d00a6 0xc601b803108bd 0xde02980050119 0x2a435140318062)) (q (w 0xc429a806d000a 0xd6c3c54043803e 0x10c3c683ef1106 0x33404f80cf01f2) (w 0x1bac00f803100ce 0x3bc3d4404380ce 0x1401081130052 0x8600f803100a6))) (q (q (w 0x14d400280c102bd 0x1a3a002c01f0062 0x1baa014c0430042 0x10c0108029000a) (w 0x7c029838d00c6 0x642334005806e 0x10d41be83f90cfe 0x1a2c1e7878d1082)) (q (w 0x33c07c82bb004a 0xe3403180cd013e 0x11c34a401980a6 0xe94138401f8e4a) (w 0x1a4433f84eb09ce 0x1a2c055878b079e 0x14c002838d003e 0x16400783b10576)))) (q (q (q (w 0xe34031801900c2 0xa7a00cc68f00a6 0x40c33f86890c22 0x33407c809f032e) (w 0x1a2a00fc005019e 0xa602980218066 0x5d434a8055112d 0x4441438725073a)) (q (w 0x42408585f70c1e 0x4ac4e0815b04a2 0x1a4433f8689023e 0xdcc1b3801f0092) (w 0xb1a00fc0050052 0x12407c843113f2 0x33406583ef050e 0x9c2988149119a))) (q (q (w 0x7c34483670786 0x6402980210032 0x1a3c029838d00c6 0x66c07781588033) (w 0xc2446687a9089e 0xd9c191892305ce 0x4cc27c401f8a6a 0xba404f81970206)) (q (w 0x43c0258897003e 0x14c00282070d22 0x1a2400c87a907de 0x146403e401f804a) (w 0xd5c013889705fe 0x641b387a9003e 0x196407d8012803f 0x16a42b840138e52))))) (q (q (q (q (w 0x8dc28b84a70a96 0xdf406e810704ce 0x1c941e786950b6e 0x1a2c04a8013013e) (w 0x6429a80650a6e 0x7c010801f00a6 0x1aa009c68f00a6 0x4c03140198646)) (q (w 0x1ea009c053071a 0xac11a81710fd2 0xee402d83a9037a 0x26ac08080050192) (w 0x220c28585350622 0xc9c2cc401f881a 0x6f411a80f7124e 0x50c34540219356))) (q (q (w 0x4c29a83110a1e 0x270404d89168053 0x74348803f001e 0x19fc2d986dd0196) (w 0x10340808717000a 0x1d4075401d8026 0x8c18f83510f3e 0x1a54007850b0042)) (q (w 0x26ac44183110176 0x14d44f1801f0052 0x1c5c080840d003a 0x1402984870026) (w 0x9c49180188027 0x6629883670786 0x14a00ec2ab10ad 0x7e1b9801301b6)))) (q (q (q (w 0x141b9801106c1 0x7a008c67f003e 0x19fc008868f002e 0x5e12182cc8023) (w 0x1a32010c5b50609 0xb4c34540238026 0x14c00280110046 0x8c00183608023)) (q (w 0x71c06a80208053 0x5c1fa849f131a 0x136c05380a1067a 0x1a5412183d50242) (w 0x8c3478007000a 0xb9a003c02900a6 0x9c28e827f113a 0x5e01a80f501c2))) (q (q (w 0x187c0b981d90001 0x127c1e48621009a 0x133439580890036 0xc00882070a8a) (w 0x1400f82430052 0x108400b40018046 0x196408282630826 0x14dc28e804f0d2e)) (q (w 0xa400380050022 0x4c0ce800100a6 0x60028053090e 0x2e408c84ff0645) (w 0x34a001c00106ce 0x1629883c30556 0xb7c1f780f90259 0xcf4258842d086a)))))) (q (q (q (q (q (w 0x19fc34486970d22 0x1fcc0328521077a 0x146c012868f0002 0x14842f780050006) (w 0x41b383af0d2a 0xc29a83688007 0xb2001c0010172 0x1a4c00085430a4e)) (q (w 0x1a52001c6950006 0x21a002c00301ae 0x74c37140078002 0x8cc11183890d1e) (w 0x1434686930d12 0x2e434a80250006 0x52001c00103f6 0x1619e84b101d2))) (q (q (w 0xa0c00780570199 0x2e424d80bf06ca 0x46000811903f6 0xb8a009c3fb0899) (w 0xe743488015849e 0x225c07f8277076e 0xebc133833f0cb2 0x1a34245839500e2)) (q (w 0x441b9869306c2 0xeda00bc001004a 0x1a441ce8101002a 0x122c00c8473018e) (w 0x1a4c1b0868d0d1e 0x940088373002e 0xbc00140158002 0x13c1a58658802f)))) (q (q (q (w 0x40420885a5087a 0xb9c34983610916 0x5c347847304fe 0xdcc0fd80b9002a) (w 0x442bd80030aba 0x12c429e40158002 0x660128688802f 0x6e26f81c70475)) (q (w 0x4941c984b30429 0x6c24f82ed01da 0xf5411e83f50eb6 0x1a5c14c833d00de) (w 0x108c00c848b0b56 0x18c001855d06e6 0xcb200dc0150022 0x1a4415b812b0362))) (q (q (w 0x79421d401f871a 0x3cc007858b013a 0x1d405c85470842 0x4260852b0a82) (w 0x10f403a8289003e 0x13c32c810506a2 0x642458697081e 0x1a3c239827f05ce)) (q (w 0x540fd80630036 0x400880250172 0x49453240158d26 0x5a00dc2150422) (w 0x5433f401788f2 0xef43958696802b 0xafc11b808b0432 0x5417e80010aba))))) (q (q (q (q (w 0xe00080110006 0x59c0b482310079 0x1240a24015827e 0x2e42ec80cd104a) (w 0x4400c80010712 0xc003867f0006 0x3c02f814e8007 0x460418344800f)) (q (w 0x4ec1ee80af02f9 0x15c0b68169072e 0x4f41ee40198002 0x1c02f811702d2) (w 0x405f8019001e 0xb5c17b80108033 0x5b40b480451322 0xd1c0338191000e))) (q (q (w 0x4640fd80bf0132 0xc05a40118002 0x160028690803f 0x1a2400184850236) (w 0xa5400240218002 0x1a2424280210032 0x108c0fd81190022 0x37a002c0010cfe)) (q (w 0x2419486910962 0x30a008c4870006 0x6c2e6809103b6 0xfcc17987091286) (w 0x72c1d988911126 0x2c412589670eb2 0x1cc19e84230d2a 0x1c0a00dc0630d16)))) (q (q (q (w 0x39c25188790082 0xecc24381230256 0xdf405180508043 0x4a401c82148047) (w 0x160407185b50076 0x263c44986270afa 0x8c13682690c3a 0xecc3ad83f30042)) (q (w 0xcf400d855d003e 0x1424380110d12 0x19fc211868b0b52 0x1a34001800900c6) (w 0x4609d8168800b 0x4a002c0050d25 0x5b40fd818f0326 0x11340f880010232))) (q (q (w 0x110c08c806702a2 0x11dc07e808d05a6 0x1a2c280819d0d2e 0xc004838d03f6) (w 0x1a4c33f80050002 0x3600681d0800b 0x32009c0030d15 0x36000800303f6)) (q (w 0x14043e0846f116d 0x6e000800304d6 0x14009842305de 0x196402d80ce803f) (w 0x8616c80f901f6 0x9a40bd80e51019 0x2c436089f504da 0x84346850106ba))))))) (q (q (q (q (q (w 0xc00d8689003e 0x141c480130846 0x40fd40058cfe 0x7e00081e08037) (w 0xb02010c0010239 0x410240238002 0x9e0008338804b 0x6da014c00107b9)) (q (w 0x422d402b8002 0xbe0008078805b 0x832018c0010321 0x417e40338002) (w 0xde00080b6806b 0x2fa01cc0010231 0x40b1403b8002 0xfe0008136807b))) (q (q (w 0x662020c001042d 0x408d40438002 0xd1c48080068003 0x11601c801b0076) (w 0x1c01480570021 0xe400d803b001a 0x642b5800c800f 0x6c01c810d052a)) (q (w 0xc440198276801b 0x742988443081a 0x600180008023 0x66348848d0855) (w 0x3200ec0050d1d 0x11400e400d8016 0x1c01e86ea8067 0x1434a80330036)))) (q (q (q (w 0x7434a857b001a 0x361818692800f 0x1c5c080850d0561 0x157400e857b0b4a) (w 0x4d401980070a6e 0xcc00580008067 0x742bd80070aba 0x1a44258834e800f)) (q (w 0x7400384870067 0x740068694807b 0x1a5400e8011007a 0xf40058688801b) (w 0x1f82005c01d0af6 0x4042d286590892 0x15ec2ae85370a62 0x121c01e800b009e))) (q (q (w 0x74003801b0a6e 0x271c349400b801a 0x72006c00b0d12 0x1c00684890066) (w 0x1c2468692800f 0x40401840078016 0x133a005c689003a 0x55c34a80170002)) (q (w 0x2c15d801d0006 0x634980070d1a 0x4178802f0e59 0x2c15d80030072) (w 0x36003868c8003 0x55c34a80170031 0x1a4c003801d0006 0x20841c4400d801a))))) (q (q (q (q (w 0x2c000800d0d1a 0xe342154001800e 0x40318692800f 0xc002868f000e) (w 0x22b40008696800f 0x19fc00380050d1e 0xb401d800e8003 0x1600080390036)) (q (w 0x12003c0010086 0x592005c2f1002a 0xe400280570366 0xfc01480010272) (w 0x255c35e40058002 0x1ab2006c3cb0d5e 0x36346800d12c6 0x2600180090d25))) (q (q (w 0x10404f80350019 0x1c00286950002 0xc21580090026 0xe401f800b000e) (w 0x4040b040058002 0xd400f872d1196 0x672003c0010a52 0xe3434886930902)) (q (w 0x1400080350006 0xa412386948013 0x8404f8023046e 0x14d4015807f004e) (w 0x6c00980090d1a 0xdc2d340098002 0x94414800704b2 0x400485290af6)))) (q (w 0x1bbc34b40078d1a 0x1e000801f000e 0x11f445b822d0d11 0xf840048529000a) (w 0x1a4400380030d16 0x81c1178001006a 0x1003e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h44 h56 h58 h59 h64 h75 h76 h78 h79 h92 h96 h108 h114 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613238 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1338 u92 92),(R Z2408 u15 15),Z3608⟩,⟨(R Z377 u136 136),(R u114 Z1757 114),Z2656,Z4053⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1937 101),(R u121 Z2939 121),(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1078 21),(R Z2164 u108 108),Z3231,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1393 u75 75),(R u79 Z2428 79),Z3665⟩,⟨(R u14 Z465 14),Z1797,(R u56 Z2768 56),Z4113⟩,⟨(R Z930 u81 81),(R u101 Z1987 101),(R u121 Z2982 121),(R Z930 u81 81)⟩,⟨(R u21 Z1131 21),(R (R Z2220 u75 75) u108 108),Z3296,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1518,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3820⟩,⟨(R (R Z533 u12 12) u15 15),Z1825,Z2849,(R (R Z533 u12 12) u15 15)⟩,⟨Z971,(R u56 Z2030 56),(R (R Z3104 u92 92) u108 108),Z971⟩,⟨(R u85 Z1171 85),Z2332,Z3351,(R u85 Z1171 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1597,(R (R Z2616 u59 59) u179 179),Z3916⟩,⟨(R u14 Z683 14),(R u101 Z1889 101),(R u57 Z2923 57),(R u14 Z683 14)⟩,⟨Z1025,(R u57 Z2074 57),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1025⟩,⟨(R u121 Z1265 121),Z2358,Z3495,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1353,Z2413,Z3613⟩,⟨Z403,Z1770,(R u56 Z2666 56),(R (R Z4067 u32 32) u96 96)⟩,⟨Z894,Z1958,(R u121 Z2943 121),Z894⟩,⟨(R u21 Z1082 21),Z2168,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1458 21),Z2444,Z3690⟩,⟨(R u14 Z477 14),Z1801,(R u114 Z2797 114),Z4126⟩,⟨Z944,(R u101 Z1998 101),(R u121 Z3029 121),Z944⟩,⟨(R u21 Z1142 21),(R u37 Z2284 37),(R (R Z3315 u96 96) u120 120),(R u21 Z1142 21)⟩⟩,⟨⟨Z141,Z1544,(R u114 Z2586 114),Z3854⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R Z1843 u44 44) u164 164),(R (R Z2853 u117 117) u120 120),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨Z982,Z2044,(R u57 Z3112 57),Z982⟩,⟨Z1194,(R u14 Z2339 14),Z3412,Z1194⟩⟩,⟨⟨(R Z270 u5 5),Z1723,Z2639,Z4025⟩,⟨(R (R u14 Z692 14) u142 142),Z1905,(R u57 Z2927 57),(R (R u14 Z692 14) u142 142)⟩,⟨(R Z1039 u92 92),(R u121 Z2096 121),Z3198,(R Z1039 u92 92)⟩,⟨(R u121 Z1277 121),Z2369,Z3503,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2417 79),Z3641⟩,⟨(R u1 Z408 1),Z1774,(R u114 Z2677 114),(R (R Z4072 u32 32) u96 96)⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1969 37),(R u121 (R u114 Z2974 114) 121),(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1105 85),Z2183,Z3258,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1475 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u76 Z488 76),(R Z1812 u97 97),(R u56 Z2811 56),Z4139⟩,⟨Z956,Z2016,(R u121 Z3039 121),Z956⟩,⟨(R u85 Z1156 85),(R u37 Z2296 37),Z3319,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z162 u12 12),Z1566,(R u114 Z2591 114),Z3870⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z1865 u108 108),(R u56 Z2863 56),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z989,Z2052,(R Z3129 u53 53),Z989⟩,⟨(R (R Z1230 u96 96) u120 120),Z2343,Z3430,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z332,(R (R Z1737 u33 33) u50 50),Z2644,Z4033⟩,⟨(R u79 (R Z771 u75 75) 79),(R u37 Z1910 37),(R u121 Z2931 121),(R u79 (R Z771 u75 75) 79)⟩,⟨(R u21 Z1046 21),(R u121 Z2109 121),Z3206,(R u21 Z1046 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2383,Z3519,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1389 u92 92),(R u79 Z2424 79),Z3649⟩,⟨(R Z429 u137 137),(R Z1787 u33 33),(R u114 Z2689 114),Z4103⟩,⟨(R u114 Z924 114),(R u37 Z1974 37),(R u121 Z2978 121),(R u114 Z924 114)⟩,⟨(R u85 Z1109 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3262,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u14 Z1506 14),(R Z2483 u108 108),Z3773⟩,⟨(R u76 Z501 76),(R Z1817 u97 97),(R u56 Z2815 56),Z4153⟩,⟨Z967,(R u56 Z2023 56),(R Z3099 u108 108),Z967⟩,⟨(R u85 Z1167 85),(R u101 Z2320 101),Z3323,(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 Z176 76),(R u79 Z1591 79),Z2607,(R (R Z3903 u32 32) u96 96)⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1870 u108 108),(R (R (R u56 Z2881 56) u64 64) u184 184),(R (R Z669 u69 69) u78 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2061 u120 120),(R u121 Z3143 121),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),(R u14 Z2347 14),Z3488,(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z344 79),(R u114 Z1752 114),(R u56 Z2652 56),Z4047⟩,⟨Z777,(R u101 Z1933 101),(R u121 Z2935 121),Z777⟩,⟨(R u85 Z1062 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3210,(R u85 Z1062 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2390,Z3525,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1339,Z2409,Z3610⟩,⟨Z399,(R u114 Z1758 114),Z2657,Z4058⟩,⟨(R u79 Z812 79),(R u101 Z1938 101),(R u121 Z2940 121),(R u79 Z812 79)⟩,⟨(R u21 Z1079 21),(R Z2165 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1447,Z2435,Z3666⟩,⟨(R u14 Z466 14),Z1798,(R u56 Z2769 56),Z4117⟩,⟨Z936,(R u101 Z1995 101),(R u121 Z3026 121),Z936⟩,⟨(R u21 Z1133 21),(R (R Z2221 u75 75) u108 108),Z3302,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u14 Z1519 14),(R u121 (R u114 Z2516 114) 121),Z3823⟩,⟨(R (R Z534 u12 12) u15 15),Z1831,Z2850,(R (R Z534 u12 12) u15 15)⟩,⟨Z972,(R u56 Z2031 56),Z3105,Z972⟩,⟨Z1182,(R u14 Z2333 14),Z3352,Z1182⟩⟩,⟨⟨(R u76 Z184 76),(R u79 Z1598 79),(R (R Z2618 u59 59) u179 179),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u14 Z684 14),(R u101 Z1891 101),(R u57 Z2924 57),(R u14 Z684 14)⟩,⟨Z1031,(R u57 Z2076 57),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1031⟩,⟨(R u121 Z1268 121),Z2361,Z3496,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1355,Z2414,Z3632⟩,⟨Z404,Z1771,Z2667,(R (R Z4068 u32 32) u96 96)⟩,⟨Z897,(R u37 Z1959 37),(R u121 Z2944 121),Z897⟩,⟨(R u21 Z1083 21),(R Z2169 u108 108),Z3241,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1461 21),Z2450,Z3752⟩,⟨(R u14 Z478 14),Z1808,(R u114 Z2798 114),Z4130⟩,⟨Z945,(R u101 Z2000 101),(R u121 Z3036 121),Z945⟩,⟨(R u21 Z1143 21),(R u37 Z2287 37),(R (R Z3316 u96 96) u120 120),(R u21 Z1143 21)⟩⟩,⟨⟨Z151,(R (R Z1547 u78 78) u96 96),(R u114 Z2588 114),Z3865⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R Z1844 u44 44) u164 164),(R (R Z2855 u117 117) u120 120),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨(R Z983 u81 81),Z2046,(R u57 Z3117 57),(R Z983 u81 81)⟩,⟨(R u56 Z1195 56),Z2340,Z3424,(R u56 Z1195 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1725,Z2641,Z4027⟩,⟨(R (R u14 Z695 14) u142 142),(R u37 Z1906 37),(R u57 Z2928 57),(R (R u14 Z695 14) u142 142)⟩,⟨(R Z1040 u92 92),(R u121 Z2100 121),Z3199,(R Z1040 u92 92)⟩,⟨(R u121 Z1280 121),Z2372,Z3505,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2418 79),Z3642⟩,⟨(R u1 Z414 1),Z1775,Z2683,(R (R Z4076 u32 32) u96 96)⟩,⟨Z920,(R u37 Z1970 37),(R u121 Z2975 121),Z920⟩,⟨(R u85 Z1106 85),Z2188,Z3259,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1481 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3765⟩,⟨(R u76 Z489 76),(R Z1813 u97 97),(R u56 Z2812 56),Z4140⟩,⟨(R Z957 u17 17),(R u56 Z2017 56),(R u121 Z3040 121),(R Z957 u17 17)⟩,⟨(R u85 Z1157 85),(R Z2299 u173 173),Z3320,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z163 u12 12),Z1571,(R u114 Z2592 114),Z3871⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1866 u108 108),(R u56 Z2869 56),(R (R Z644 u5 5) u15 15)⟩,⟨Z992,Z2055,(R u121 Z3132 121),Z992⟩,⟨Z1235,(R u14 Z2344 14),Z3445,Z1235⟩⟩,⟨⟨(R u79 Z334 79),Z1749,Z2645,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u79 (R Z772 u75 75) 79),(R u37 Z1911 37),(R u121 Z2932 121),(R u79 (R Z772 u75 75) 79)⟩,⟨(R u21 Z1050 21),Z2117,Z3207,(R u21 Z1050 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2385,Z3521,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1390 u75 75) u92 92),Z2425,Z3651⟩,⟨(R u65 Z437 65),(R Z1788 u33 33),(R Z2698 u120 120),Z4107⟩,⟨(R u114 Z925 114),(R Z1983 u167 167),(R u121 Z2979 121),(R u114 Z925 114)⟩,⟨(R u85 Z1110 85),(R Z2217 u108 108),Z3263,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1507,(R Z2484 u108 108),Z3774⟩,⟨(R Z510 u78 78),Z1818,Z2823,Z4165⟩,⟨Z968,(R u56 Z2025 56),(R (R Z3101 u92 92) u108 108),Z968⟩,⟨(R u85 Z1168 85),Z2325,Z3325,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1592,Z2610,Z3908⟩,⟨(R u14 Z672 14),(R u37 Z1873 37),(R (R u56 Z2882 56) u184 184),(R u14 Z672 14)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2064,(R u121 Z3144 121),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 Z1248 57),(R u14 Z2348 14),Z3489,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z349 u69 69),Z1753,(R u56 Z2653 56),Z4048⟩,⟨(R u14 Z792 14),(R u101 Z1934 101),(R u121 Z2936 121),(R u14 Z792 14)⟩,⟨(R u85 Z1066 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3211,(R u85 Z1066 85)⟩,⟨(R Z1335 u92 92),Z2394,Z3545,(R Z1335 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1340 u92 92),Z2411,Z3611⟩,⟨Z400,(R Z1760 u97 97),(R u56 Z2664 56),Z4063⟩,⟨(R u76 Z821 76),(R u101 Z1940 101),(R u121 Z2941 121),(R u76 Z821 76)⟩,⟨(R u21 Z1080 21),(R Z2166 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1449 21),Z2437,Z3668⟩,⟨Z469,Z1799,(R (R Z2778 u50 50) u53 53),Z4121⟩,⟨Z941,(R u101 Z1996 101),(R u121 Z3027 121),Z941⟩,⟨(R u21 Z1140 21),(R Z2222 u75 75),(R (R Z3312 u96 96) u120 120),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u14 Z1520 14),(R u114 Z2579 114),Z3824⟩,⟨(R u76 Z602 76),(R (R Z1839 u44 44) u164 164),Z2851,(R u76 Z602 76)⟩,⟨Z980,Z2033,(R u57 Z3106 57),Z980⟩,⟨Z1188,Z2335,Z3372,Z1188⟩⟩,⟨⟨(R u76 Z185 76),(R u79 Z1599 79),(R (R Z2619 u59 59) u179 179),Z4022⟩,⟨(R u14 Z687 14),(R u101 Z1895 101),(R u57 Z2925 57),(R u14 Z687 14)⟩,⟨(R Z1036 u92 92),(R u57 Z2080 57),(R (R Z3183 u58 58) u190 190),(R Z1036 u92 92)⟩,⟨(R u121 Z1271 121),Z2366,Z3500,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1358,(R u79 Z2415 79),Z3635⟩,⟨Z405,Z1772,(R u114 Z2675 114),(R (R Z4069 u32 32) u96 96)⟩,⟨Z900,(R u37 Z1960 37),(R u121 Z2945 121),Z900⟩,⟨(R u85 Z1103 85),Z2170,Z3246,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1462 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3754⟩,⟨Z479,Z1810,(R (R Z2803 u117 117) u120 120),Z4134⟩,⟨Z946,Z2009,(R u121 Z3037 121),Z946⟩,⟨(R u21 Z1144 21),(R u37 Z2290 37),Z3317,(R u21 Z1144 21)⟩⟩,⟨⟨Z157,(R (R Z1550 u78 78) u96 96),(R u114 Z2589 114),Z3866⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z1845,(R (R Z2856 u117 117) u120 120),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨(R Z985 u81 81),Z2048,(R u57 Z3118 57),(R Z985 u81 81)⟩,⟨(R u56 Z1201 56),Z2341,Z3425,(R u56 Z1201 56)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1727,Z2642,Z4031⟩,⟨(R (R u14 Z696 14) u142 142),(R u37 Z1907 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R u14 Z696 14) u142 142)⟩,⟨(R Z1041 u92 92),(R u121 Z2102 121),Z3200,(R Z1041 u92 92)⟩,⟨Z1288,(R Z2379 u78 78),Z3506,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2420,Z3644⟩,⟨(R u1 Z417 1),Z1782,(R u114 Z2687 114),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u114 Z922 114),(R u37 Z1971 37),(R u121 Z2976 121),(R u114 Z922 114)⟩,⟨(R u85 Z1107 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3260,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1487 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3767⟩,⟨(R u76 Z499 76),(R Z1814 u97 97),(R u56 Z2813 56),Z4151⟩,⟨(R Z959 u17 17),(R u56 Z2019 56),(R u121 Z3041 121),(R Z959 u17 17)⟩,⟨(R u85 Z1159 85),(R u101 Z2304 101),Z3321,(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1574 u15 15) u32 32),(R u114 Z2593 114),Z3872⟩,⟨(R u79 Z657 79),(R Z1868 u108 108),(R u56 Z2875 56),(R u79 Z657 79)⟩,⟨Z995,(R Z2058 u120 120),(R u121 Z3137 121),Z995⟩,⟨(R u57 Z1239 57),(R u14 Z2345 14),Z3470,(R u57 Z1239 57)⟩⟩,⟨⟨(R u79 Z335 79),(R u114 Z1750 114),Z2646,Z4038⟩,⟨(R u79 (R Z773 u75 75) 79),(R u37 Z1912 37),(R u121 Z2933 121),(R u79 (R Z773 u75 75) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2135,Z3208,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2387,Z3522,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1391 u75 75) u92 92),(R u79 Z2426 79),Z3661⟩,⟨(R u65 Z450 65),(R Z1791 u33 33),Z2753,Z4111⟩,⟨(R u114 Z927 114),(R u101 Z1985 101),(R u121 (R u114 Z2980 114) 121),(R u114 Z927 114)⟩,⟨(R u85 Z1111 85),(R (R Z2218 u75 75) u108 108),Z3291,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u14 Z1510 14),(R Z2486 u108 108),Z3816⟩,⟨Z528,Z1819,Z2824,Z4166⟩,⟨Z969,(R u56 Z2028 56),(R (R Z3102 u92 92) u108 108),Z969⟩,⟨(R u85 Z1169 85),Z2329,Z3327,(R u85 Z1169 85)⟩⟩,⟨⟨Z180,(R u79 Z1595 79),Z2613,Z3909⟩,⟨(R u14 Z677 14),(R u37 Z1875 37),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u14 Z677 14)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u57 Z2067 57),Z3158,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u57 Z1251 57),(R u14 Z2349 14),Z3491,(R u57 Z1251 57)⟩⟩,⟨⟨Z370,(R u114 Z1754 114),(R u56 Z2654 56),Z4049⟩,⟨(R (R (R Z802 u12 12) u15 15) u32 32),(R u101 Z1935 101),(R u121 Z2937 121),(R (R (R Z802 u12 12) u15 15) u32 32)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3225,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1336 u92 92),Z2399,Z3559,(R Z1336 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1341,(R u79 Z2412 79),Z3612⟩,⟨Z401,Z1765,(R u56 Z2665 56),Z4064⟩,⟨Z883,Z1957,(R u121 Z2942 121),Z883⟩,⟨(R u21 Z1081 21),(R Z2167 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1452 21),Z2439,Z3670⟩,⟨(R u14 Z476 14),Z1800,(R u114 Z2796 114),Z4123⟩,⟨Z943,(R u101 Z1997 101),(R u121 Z3028 121),Z943⟩,⟨(R u21 Z1141 21),(R u37 Z2278 37),(R (R Z3314 u96 96) u120 120),(R u21 Z1141 21)⟩⟩,⟨⟨(R Z139 u75 75),Z1533,(R u114 Z2583 114),Z3825⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R Z1842 u44 44) u164 164),Z2852,(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,⟨Z981,Z2042,(R u57 Z3111 57),Z981⟩,⟨(R u56 Z1189 56),(R u14 Z2336 14),Z3385,(R u56 Z1189 56)⟩⟩,⟨⟨(R u76 Z187 76),Z1712,Z2626,Z4024⟩,⟨(R u14 Z689 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2926 57),(R u14 Z689 14)⟩,⟨(R Z1037 u92 92),(R u121 Z2093 121),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z1037 u92 92)⟩,⟨(R u121 Z1274 121),Z2367,Z3501,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2416,Z3639⟩,⟨Z406,Z1773,(R u114 Z2676 114),(R (R Z4070 u32 32) u96 96)⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1961 37),(R u121 Z2973 121),(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1104 85),Z2181,Z3247,(R u85 Z1104 85)⟩⟩,⟨⟨Z88,(R u21 Z1467 21),(R (R Z2457 u44 44) u176 176),Z3756⟩,⟨(R Z483 u12 12),Z1811,Z2806,Z4138⟩,⟨Z954,Z2011,(R u121 Z3038 121),Z954⟩,⟨(R Z1154 u151 151),(R u37 Z2291 37),Z3318,(R Z1154 u151 151)⟩⟩,⟨⟨Z160,Z1553,(R u114 Z2590 114),Z3868⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z1850,(R u56 Z2862 56),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨(R Z988 u81 81),Z2050,(R u57 Z3124 57),(R Z988 u81 81)⟩,⟨(R Z1203 u32 32),(R u14 Z2342 14),Z3427,(R Z1203 u32 32)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1735 u33 33) u50 50),Z2643,Z4032⟩,⟨(R u79 Z760 79),(R u37 Z1908 37),(R u121 Z2930 121),(R u79 Z760 79)⟩,⟨(R u21 Z1044 21),(R u121 Z2106 121),Z3205,(R u21 Z1044 21)⟩,⟨Z1305,Z2382,Z3517,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1388 u75 75) u92 92),(R u79 Z2421 79),Z3647⟩,⟨(R u1 Z420 1),Z1785,(R u114 Z2688 114),(R (R Z4078 u32 32) u96 96)⟩,⟨Z923,(R u37 Z1972 37),(R u121 (R u114 Z2977 114) 121),Z923⟩,⟨(R u85 Z1108 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3261,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1500,(R Z2482 u108 108),Z3769⟩,⟨(R u76 Z500 76),(R Z1815 u97 97),(R u56 Z2814 56),Z4152⟩,⟨(R Z962 u17 17),Z2022,Z3052,(R Z962 u17 17)⟩,⟨(R u85 Z1166 85),(R u101 Z2311 101),Z3322,(R u85 Z1166 85)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1577 u15 15) u32 32),Z2594,Z3901⟩,⟨(R u79 Z660 79),(R Z1869 u108 108),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u79 Z660 79)⟩,⟨Z1001,(R Z2060 u120 120),(R u121 Z3138 121),Z1001⟩,⟨(R u57 Z1242 57),Z2346,Z3471,(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z343 79),Z1751,Z2647,Z4041⟩,⟨(R u79 (R Z775 u75 75) 79),(R u101 Z1932 101),(R u121 Z2934 121),(R u79 (R Z775 u75 75) 79)⟩,⟨(R u85 Z1060 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3209,(R u85 Z1060 85)⟩,⟨(R (R Z1313 u58 58) u154 154),Z2388,Z3524,(R (R Z1313 u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1392 u75 75) u92 92),(R u79 Z2427 79),Z3663⟩,⟨Z459,Z1796,(R u56 Z2767 56),Z4112⟩,⟨(R u114 Z929 114),(R u101 Z1986 101),(R u121 (R u114 Z2981 114) 121),(R u114 Z929 114)⟩,⟨(R u21 Z1130 21),(R (R Z2219 u75 75) u108 108),Z3293,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u14 Z1517 14),Z2488,Z3817⟩,⟨Z532,Z1822,(R Z2832 u53 53),Z4167⟩,⟨Z970,Z2029,(R (R Z3103 u92 92) u108 108),Z970⟩,⟨(R u85 Z1170 85),Z2330,Z3328,(R u85 Z1170 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u79 Z1596 79),(R (R Z2615 u59 59) u179 179),Z3915⟩,⟨(R u14 Z681 14),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u14 Z681 14)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2070 57),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z1015 u28 28) u148 148)⟩,⟨(R Z1256 u17 17),Z2356,Z3493,(R Z1256 u17 17)⟩⟩,⟨⟨(R Z376 u136 136),(R u114 Z1755 114),Z2655,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 Z1936 101),(R u121 Z2938 121),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1077 21),Z2150,Z3227,(R u21 Z1077 21)⟩,⟨(R Z1337 u92 92),(R Z2406 u15 15),Z3560,(R Z1337 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
