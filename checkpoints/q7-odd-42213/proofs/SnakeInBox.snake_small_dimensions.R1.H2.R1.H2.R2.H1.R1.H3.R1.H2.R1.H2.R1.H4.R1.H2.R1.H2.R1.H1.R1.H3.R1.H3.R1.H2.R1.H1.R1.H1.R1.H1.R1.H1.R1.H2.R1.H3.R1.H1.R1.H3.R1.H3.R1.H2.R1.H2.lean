import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2610774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159664394326) (lf 57349) (lf 57349)) (lf 15906250925) (lf 188022327492630) (lf 3416479)) (node (lf 11611021453) (lf 1466535) (lf 17248821457) (lf 3293509)) (node (lf 1253527) (lf 1728707) (lf 139104396091565) (lf 3506545)) (node (lf 811043) (lf 7449731143) (lf 8523849851) (lf 15435874339))) (node (node (node (lf 2483200005) (lf 15772467302) (lf 2483200005) (lf 2483200005)) (lf 11879702671) (lf 123709622493337) (lf 3375385)) (node (lf 82208726765350394861289480) (lf 12819341499) (lf 61029808136231) (lf 3457359)) (node (lf 1261021641035644936) (lf 6912794631) (lf 110620845065368920025317422) (lf 3408255)) (node (lf 6641602578041397330052) (lf 6510223437) (lf 1711436586065559612) (lf 116559507521576))) (node (node (node (lf 4764917767) (lf 16913465468) (lf 4764917767) (lf 4764917767)) (lf 62125695639569) (lf 68725987057755) (lf 3424553)) (node (lf 14161240211) (lf 139100906021045) (lf 7584161895) (lf 3391835)) (node (lf 87971266199692) (lf 1477224662940811272) (lf 111225344864161882050265136) (lf 138548129792016)) (node (lf 10920688686960707141640) (lf 1080987069898670224) (lf 141304358985967) (lf 12080472116))) (node (node (lf 2751537159) (lf 3557187603) (lf 2089185) (lf 3473717)) (node (lf 10268876933) (lf 17114325167) (lf 876643) (lf 3424615)) (node (lf 53328528744465) (lf 5436448837) (lf 811091) (lf 138548666662936)) (node (lf 1417379) (lf 51132995510293) (lf 141303956250849) (lf 16107724912)))) (node (node (node (node (lf 1335429) (lf 131955757547606) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 119311441748167) (lf 3547567)) (node (lf 13758734477) (lf 104465551376534) (lf 13060772241828601151522) (lf 3408201)) (node (lf 1237139) (lf 5704818693) (lf 15906480301) (lf 3449251)) (node (lf 1859747) (lf 14027448519) (lf 8523833403) (lf 1925283))) (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 16040583343) (lf 1008925627905638552) (lf 3490073)) (node (lf 7674638247921714299016) (lf 12550824091) (lf 13208364209916567142438) (lf 3391829)) (node (lf 14563942553) (lf 127008023109831) (lf 140203907735727) (lf 3539327)) (node (lf 56627600613383) (lf 6510223377) (lf 141304224653501) (lf 11275165736))) (node (node (lf 11208302727) (lf 132503030849705) (lf 68725987057741) (lf 3162411)) (node (lf 46730922074131) (lf 16980091061) (lf 16175145191) (lf 3342685)) (node (lf 103364831641740) (lf 1477237857751433224) (lf 141303419363565) (lf 92369177608216)) (node (lf 10920940892388331913224) (lf 6107603027) (lf 140204578824383) (lf 138550545711156))) (node (node (lf 22541666230281) (lf 12148170899) (lf 17114521807) (lf 3277119)) (node (lf 14295408773) (lf 175926021685296) (lf 1925347) (lf 3178861)) (node (lf 1319057) (lf 7315497029) (lf 2056419) (lf 12080021539)) (node (lf 1532079) (lf 12544200348022960848916) (lf 1157564758855909600) (lf 16913031292)))) (node (node (node (node (lf 1597575) (lf 126458870415456) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 14430036119) (lf 3293455)) (node (lf 9731956871) (lf 1384601) (lf 15906709669) (lf 3539273)) (node (lf 14429642887) (lf 13758931077) (lf 69826572574823) (lf 3391869)) (node (lf 29139809902597) (lf 16040714439) (lf 17114816731) (lf 2031779))) (node (node (node (lf 11074183301) (lf 2031851) (lf 11074183301) (lf 11074183301)) (lf 3288719401) (lf 6241869907) (lf 3227941)) (node (lf 1204243) (lf 4094124085) (lf 127008828350631) (lf 3539285)) (node (lf 1269907) (lf 963883583311200390) (lf 131407143362735) (lf 98965710602256)) (node (lf 127005338443943) (lf 123709085573265) (lf 139105000063164) (lf 138549740404776))) (node (node (lf 13355835527) (lf 132503030833297) (lf 12839492372788973043788) (lf 3309867)) (node (lf 46732801155093) (lf 8523341883) (lf 132506789404841) (lf 3440993)) (node (lf 1319055) (lf 1695949) (lf 9445818464107210014928) (lf 116558433779736)) (node (lf 11879653541) (lf 14430150867) (lf 141304359002353) (lf 14362001475))) (node (node (lf 84122371432583) (lf 33538661720085) (lf 1144037465285902542) (lf 3440961)) (node (lf 1237015) (lf 175925887369248) (lf 68727060930605) (lf 3211631)) (node (lf 15100813457) (lf 15906480325) (lf 1859763) (lf 1335363)) (node (lf 3288703013) (lf 119311307415701) (lf 3195139) (lf 123159530176596)))) (node (node (node (node (lf 1089541) (lf 16644833376) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 119311441764505) (lf 3178773)) (node (lf 11745222791) (lf 16711491737) (lf 127558517031076) (lf 3260747)) (node (lf 18143619768341) (lf 5839118407) (lf 69826572574767) (lf 3506557)) (node (lf 12148088997) (lf 1712209) (lf 2072701) (lf 17046986878))) (node (node (node (lf 1543577607) (lf 17047576702) (lf 1543577607) (lf 1543577607)) (lf 3288702993) (lf 1794203) (lf 3309863)) (node (lf 5570224147) (lf 8389107765) (lf 1044962122311188646) (lf 3473751)) (node (lf 12684845205) (lf 5436399625) (lf 62129856946257) (lf 123154966773776)) (node (lf 15503581351) (lf 132505178579089) (lf 1720444884832075838) (lf 116560312827956))) (node (node (lf 7305658333200028598407) (lf 1080961229026295952) (lf 17114603735) (lf 3309875)) (node (lf 10268876947) (lf 17114325179) (lf 16712016041) (lf 3539297)) (node (lf 1564827) (lf 1794255) (lf 9445818463007429755056) (lf 10201423896)) (node (lf 483373) (lf 14430134419) (lf 141304358904033) (lf 15435874371))) (node (node (lf 92919001391241) (lf 1387141674136010772) (lf 193520556703776) (lf 3547567)) (node (lf 1252047976952643590) (lf 680003) (lf 16980517101) (lf 3408241)) (node (lf 1335331) (lf 1695823) (lf 17249018073) (lf 14362001443)) (node (lf 7315234853) (lf 117112082825364) (lf 3260675) (lf 131955623329876))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126458199326806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 1540278906820018198) (lf 3449251)) (node (lf 13758505101) (lf 1466519) (lf 17248821409) (lf 3342661)) (node (lf 14429659287) (lf 1859779) (lf 132507057627309) (lf 3539313)) (node (lf 1351843) (lf 5302181903) (lf 8389615707) (lf 15436374118))) (node (node (node (lf 4630683653) (lf 131956831289446) (lf 4630683653) (lf 4630683653)) (lf 16040468655) (lf 136903762026649) (lf 3408153)) (node (lf 82209907429036952849055752) (lf 12685107355) (lf 13208364209916567371846) (lf 3178833)) (node (lf 1261025489527685128) (lf 56630687948871) (lf 140203907735783) (lf 3441023)) (node (lf 1368103) (lf 7583965261) (lf 1711436585126035516) (lf 117659019165736))) (node (node (node (lf 4765048839) (lf 17047683198) (lf 4765048839) (lf 4765048839)) (lf 7583703057) (lf 68725718605909) (lf 3457321)) (node (lf 7748434236364146507923) (lf 16980091067) (lf 62129454243881) (lf 3178845)) (node (lf 103364831690900) (lf 12101532530699875680264) (lf 13577312605488510795824) (lf 139647641436176)) (node (lf 10920940892388331929636) (lf 1080987069898653840) (lf 17249067259) (lf 15772057652))) (node (node (lf 22541666164741) (lf 11289668610479358230546) (lf 17114554583) (lf 3506485)) (node (lf 12147957909) (lf 4228358193) (lf 1007723) (lf 3457383)) (node (lf 6509830169) (lf 6241787981) (lf 811059) (lf 139648178307096)) (node (lf 1532077) (lf 1531274456545771588) (lf 1157564759124410608) (lf 2031683)))) (node (node (node (node (lf 1597573) (lf 16644751446) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 14564384967) (lf 3383707)) (node (lf 918828891648401540) (lf 1482921) (lf 1892579) (lf 3424585)) (node (lf 14429642899) (lf 11953868503918561476612) (lf 139104127393965) (lf 3187075)) (node (lf 1351717) (lf 1712335) (lf 17114833147) (lf 16107044899))) (node (node (node (lf 13221568645) (lf 16107044971) (lf 13221568645) (lf 13221568645)) (lf 16040452239) (lf 1117012018962530456) (lf 3522841)) (node (lf 7674638256168252850316) (lf 16845856923) (lf 131407277777095) (lf 3424597)) (node (lf 14563877001) (lf 127007486173319) (lf 132507191861423) (lf 83572547584016)) (node (lf 10846892702916925472774) (lf 7583965201) (lf 140754468946156) (lf 15771959336))) (node (node (lf 13355786375) (lf 132503030849681) (lf 68725718556749) (lf 3195179)) (node (lf 46732801122323) (lf 16980091053) (lf 16712016103) (lf 3318163)) (node (lf 10805797015) (lf 647245) (lf 132507192107217) (lf 98966247473176)) (node (lf 11342766245) (lf 5704933395) (lf 17114718399) (lf 139650057355316))) (node (node (lf 1677860873) (lf 1532083) (lf 1761487) (lf 3350935)) (node (lf 14295670933) (lf 175926021685280) (lf 2056427) (lf 3244397)) (node (lf 1843361) (lf 7315628109) (lf 2056403) (lf 12080930868)) (node (lf 1532067) (lf 1531274456545656852) (lf 1157563659344281824) (lf 17046683715)))) (node (node (node (node (lf 1335443) (lf 15033262176) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 972895731106496662) (lf 3440913)) (node (lf 96216999387271) (lf 2039977) (lf 15637979301) (lf 3162443)) (node (lf 1761431) (lf 14295801989) (lf 62129856897103) (lf 3416479)) (node (lf 10773096719422698307588) (lf 13893165199) (lf 17114816699) (lf 16912449571))) (node (node (node (lf 13221666949) (lf 16912449643) (lf 13221666949) (lf 13221666949)) (lf 7583703087) (lf 12765696388745191374874) (lf 3309861)) (node (lf 1543675923) (lf 8389107771) (lf 131407143297191) (lf 3359063)) (node (lf 1532059) (lf 1035941177349128326) (lf 9372026984762365821102) (lf 13087408144)) (node (lf 15503532199) (lf 132505178595473) (lf 140754468831420) (lf 139649252048936))) (node (node (lf 11208417415) (lf 132503030800529) (lf 15101288663) (lf 3326251)) (node (lf 46732801122309) (lf 8523341871) (lf 136904835915945) (lf 3473761)) (node (lf 1269911) (lf 1679555) (lf 9445818464107210014896) (lf 117657945423896)) (node (lf 11342749833) (lf 14698586323) (lf 141304359002337) (lf 14362894422))) (node (node (lf 92918464454791) (lf 1387141674136125476) (lf 1843297) (lf 3473729)) (node (lf 47830433718291) (lf 1597507) (lf 68726792233005) (lf 3285391)) (node (lf 10805780625) (lf 13758931085) (lf 1728691) (lf 1597603)) (node (lf 4094042157) (lf 118761551708356) (lf 3219847) (lf 126458065109076)))) (node (node (node (node (lf 1409359877) (lf 138553498501216) (lf 1409359877) (lf 1409359877)) (lf 4228243471) (lf 136904298930391) (lf 3277077)) (node (lf 13892968591) (lf 136351522816152) (lf 129757540286628) (lf 3293515)) (node (lf 13745439023113) (lf 6912860231) (lf 69826438291535) (lf 3539325)) (node (lf 11342749829) (lf 6510223439) (lf 68726792364093) (lf 98967321215016))) (node (node (node (lf 4764803079) (lf 16644964464) (lf 4764803079) (lf 4764803079)) (lf 7583703085) (lf 14698569883) (lf 3326247)) (node (lf 10134659219) (lf 8389107757) (lf 1071984270166769830) (lf 3490135)) (node (lf 12684845197) (lf 7047094341) (lf 62129856946225) (lf 126453501706256)) (node (lf 15503515783) (lf 132506252353681) (lf 210015244730430) (lf 117659824472116))) (node (node (lf 1122313) (lf 1080961228892078224) (lf 1843415) (lf 3375413)) (node (lf 12147925139) (lf 1564847) (lf 1117024664621465768) (lf 3342691)) (node (lf 855771900466610318) (lf 1794243) (lf 1007715) (lf 15771828248)) (node (lf 876603) (lf 14698569875) (lf 141304224751857) (lf 15436636262))) (node (node (lf 756688309476966532) (lf 12685058213) (lf 1585320401323032608) (lf 3178821)) (node (lf 10268893331) (lf 811075) (lf 16175177933) (lf 3441009)) (node (lf 303139) (lf 5436465223) (lf 16712016089) (lf 14362632278)) (node (lf 7315365933) (lf 118761551593620) (lf 3293443) (lf 16644735060))))) (node (node (node (node (node (lf 1106053) (lf 14362173526) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 188022327394326) (lf 3482023)) (node (lf 11610988677) (lf 1564839) (lf 1153045214162190496) (lf 3293511)) (node (lf 10268893319) (lf 1613893) (lf 16980484301) (lf 3359091)) (node (lf 1368227) (lf 7449731087) (lf 8389615675) (lf 876579))) (node (node (node (lf 4630814725) (lf 16644882534) (lf 4630814725) (lf 4630814725)) (lf 11745419407) (lf 136904298930329) (lf 3424537)) (node (lf 6493974569610265067656) (lf 16845873339) (lf 13208364209916567371814) (lf 3342673)) (node (lf 1261025489527668744) (lf 56630687883271) (lf 132507192058063) (lf 3473791)) (node (lf 25841275035655) (lf 62128917192781) (lf 141304224768237) (lf 123156577386536))) (node (node (node (lf 9597689991) (lf 139654889193596) (lf 9597689991) (lf 9597689991)) (lf 91882494582086001678942224) (lf 53332555767885) (lf 3506473)) (node (lf 1220629) (lf 12685058221) (lf 7047274537) (lf 3277149)) (node (lf 103364831690892) (lf 1477237857080344584) (lf 13577312605488242360368) (lf 10200834072)) (node (lf 10920940888539839889416) (lf 1728595) (lf 17249067247) (lf 131953475846196))) (node (node (lf 1677795333) (lf 1482931) (lf 1794263) (lf 3522869)) (node (lf 14295441557) (lf 4228358177) (lf 1941739) (lf 3506535)) (node (lf 6509830161) (lf 7315529805) (lf 679987) (lf 11274616867)) (node (lf 1925293) (lf 1531274456545771540) (lf 1157564759124410592) (lf 2031811)))) (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 14430134471) (lf 3211535)) (node (lf 1215997189231337478) (lf 1482905) (lf 15235326117) (lf 3457353)) (node (lf 14429642899) (lf 14295867589) (lf 9298240007368015970476) (lf 3219847)) (node (lf 29140078370853) (lf 16040730831) (lf 16980599003) (lf 16107462768))) (node (node (node (lf 11074117765) (lf 16108052592) (lf 11074117765) (lf 11074117765)) (lf 8781505959783715618958) (lf 1117015867454570648) (lf 3195163)) (node (lf 7674638256168252850312) (lf 9224227824150620029082) (lf 131407277777063) (lf 3473749)) (node (lf 7969714099905612644488) (lf 127008023044231) (lf 140203773452495) (lf 10939924496)) (node (lf 10847144907794593103878) (lf 62128917192721) (lf 1153060609606910140) (lf 131952670539816))) (node (node (lf 10134610055) (lf 97318390276241) (lf 12839366271999406669900) (lf 3244331)) (node (lf 29138736029701) (lf 1135011022429913260) (lf 15638257833) (lf 3375457)) (node (lf 12819112091) (lf 745551) (lf 132507192107185) (lf 10201096216)) (node (lf 97318121824393) (lf 6107619411) (lf 1153061709118554302) (lf 14227767363))) (node (node (lf 2751602697) (lf 1466515) (lf 2089175) (lf 3375425)) (node (lf 117110136283269) (lf 1441185969645944864) (lf 1941613) (lf 3309933)) (node (lf 10805780625) (lf 14027432133) (lf 2056371) (lf 548899)) (node (lf 1053944579064430754) (lf 119311307530437) (lf 3162371) (lf 17047249022)))) (node (node (node (node (lf 1597587) (lf 15772418144) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 123709622509781) (lf 3457297)) (node (lf 11745239183) (lf 2039961) (lf 129757943185604) (lf 3195211)) (node (lf 14429642887) (lf 954875284410613892) (lf 62129856897071) (lf 3441021)) (node (lf 10773132750418740527108) (lf 1958095) (lf 16846119099) (lf 16912769148))) (node (node (node (lf 13221798021) (lf 16913358972) (lf 13221798021) (lf 13221798021)) (lf 3288703017) (lf 1794259) (lf 3326245)) (node (lf 1812111379) (lf 68723570860085) (lf 1071984270166999238) (lf 3408215)) (node (lf 1794203) (lf 5436399685) (lf 9372022478413690945710) (lf 116557896908816)) (node (lf 127004935774343) (lf 132506252353741) (lf 2089087) (lf 12080144436))) (node (node (lf 13355901063) (lf 797232803100295312) (lf 17114603739) (lf 3178801)) (node (lf 10182981044251920580612) (lf 1432213954964701230) (lf 16712081641) (lf 3490145)) (node (lf 12819062927) (lf 1794253) (lf 8892402629997261095088) (lf 123155503644696)) (node (lf 385069) (lf 14295916691) (lf 141304358969585) (lf 15033172035))) (node (node (lf 84122371432581) (lf 1387141674136125460) (lf 193520556802128) (lf 3506497)) (node (lf 47830433718279) (lf 565315) (lf 13429734148749316948012) (lf 3342703)) (node (lf 15100813465) (lf 15906480269) (lf 137454121795762) (lf 14227767331)) (node (lf 7315267629) (lf 118761551708308) (lf 3227907) (lf 14227955796)))) (node (node (node (node (lf 2483101701) (lf 139653010145376) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 136903762043033) (lf 3211543)) (node (lf 927837190414786694) (lf 1531963) (lf 129757942939812) (lf 3342667)) (node (lf 18143619751945) (lf 6912925767) (lf 69826438291503) (lf 3359103)) (node (lf 12148121765) (lf 7583965263) (lf 1711436586065690716) (lf 11274838056))) (node (node (node (lf 1543626759) (lf 138554572243056) (lf 1543626759) (lf 1543626759)) (lf 3288670225) (lf 16846119067) (lf 3375401)) (node (lf 10403094675) (lf 68723570810925) (lf 1071983720075411622) (lf 3539287)) (node (lf 12684894357) (lf 5436383241) (lf 13577312605488510992464) (lf 131951059927056)) (node (lf 8486285992611741450374) (lf 1080987069898670284) (lf 210015244632126) (lf 123157382692916))) (node (node (lf 22541666164743) (lf 1466419) (lf 17114603727) (lf 3391797)) (node (lf 14295408787) (lf 17114325167) (lf 893035) (lf 3359079)) (node (lf 1318945) (lf 1053962173398220994) (lf 1007699) (lf 131951596797976)) (node (lf 10994736881380318609442) (lf 8043744303020015894674) (lf 141304224751841) (lf 1597547))) (node (node (lf 1155085) (lf 12148056213) (lf 15101272273) (lf 3227973)) (node (lf 118207768879251) (lf 1614019) (lf 16175177901) (lf 3457393)) (node (lf 319523) (lf 7449747535) (lf 140754200363224) (lf 15033172003)) (node (lf 11879686309) (lf 1761367) (lf 3326211) (lf 138552693194836))))) (node (node (node (node (node (lf 1204357) (lf 15772336214) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 14564384979) (lf 3514795)) (node (lf 13758472325) (lf 1368215) (lf 1859683) (lf 3375433)) (node (lf 14429659287) (lf 5704884293) (lf 16980484269) (lf 3252619)) (node (lf 1466531) (lf 12322920481182758518798) (lf 8523833435) (lf 1335403))) (node (node (node (lf 9463472261) (lf 138553901154406) (lf 9463472261) (lf 9463472261)) (lf 16040452263) (lf 1117015867454570708) (lf 3473689)) (node (lf 7674566190327676371080) (lf 16845889723) (lf 13208337187768711561254) (lf 3375445)) (node (lf 14563877013) (lf 98531217821735768159698950) (lf 132507192058031) (lf 3506559)) (node (lf 56628003282983) (lf 7584096337) (lf 139105067180221) (lf 126455112319016))) (node (node (lf 10134560903) (lf 97318524493969) (lf 68725987057749) (lf 3522857)) (node (lf 29138736029715) (lf 139100905971885) (lf 7584161833) (lf 3293533)) (node (lf 103364428988556) (lf 1477237857751449608) (lf 13577312604388730732592) (lf 10939990040)) (node (lf 10920940892388331929608) (lf 5839167571) (lf 17114816751) (lf 16644472884))) (node (node (lf 2751537157) (lf 12550840499) (lf 2089179) (lf 3162431)) (node (lf 12147925125) (lf 4228259873) (lf 1958123) (lf 3539303)) (node (lf 1319065) (lf 6241755205) (lf 1666398938913718322) (lf 11275624488)) (node (lf 1433763) (lf 1531270608053633044) (lf 1157564759124345056) (lf 16912449603)))) (node (node (node (node (lf 1335431) (lf 139652339056726) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 118211661586583) (lf 3244303)) (node (lf 1216014783430647814) (lf 2039989) (lf 15906709701) (lf 3490121)) (node (lf 1237127) (lf 117111747289221) (lf 1957999) (lf 3375485)) (node (lf 24741763391493) (lf 1695943) (lf 16980598971) (lf 2031651))) (node (node (node (lf 13221601413) (lf 2031723) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 1794139) (lf 3293467)) (node (lf 7674638256168252833928) (lf 1548349) (lf 128108608413863) (lf 3490133)) (node (lf 155035032051730) (lf 1035945575865442498) (lf 140203773452463) (lf 92368640737296)) (node (lf 11745435815) (lf 101553901350691461298487312) (lf 140754468946108) (lf 16644374568))) (node (node (lf 11208351879) (lf 132503030833321) (lf 12839492374438441861196) (lf 3260715)) (node (lf 46730922074117) (lf 1564735) (lf 136905372803303) (lf 3408225)) (node (lf 1319063) (lf 12175328519692063703106) (lf 141303419347121) (lf 13087473688)) (node (lf 11342766217) (lf 5839151123) (lf 141304359002361) (lf 14228676692))) (node (node (lf 2751668233) (lf 1482805) (lf 2089167) (lf 3408193)) (node (lf 7822230218758660702340) (lf 175926021586976) (lf 68727060930637) (lf 3342701)) (node (lf 15100813465) (lf 15906513101) (lf 1859795) (lf 1597475)) (node (lf 1417261) (lf 117112149942421) (lf 3187075) (lf 117661971955796)))) (node (node (node (node (lf 873787397950718084) (lf 131956428636256) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 136903762043093) (lf 3522833)) (node (lf 13892722831) (lf 16711590057) (lf 129757943185572) (lf 3244363)) (node (lf 1253401) (lf 1630279) (lf 69826572574799) (lf 3473789)) (node (lf 11611218085) (lf 1695887) (lf 9372081034554964132026) (lf 17046683683))) (node (node (node (lf 1105927) (lf 17046683755) (lf 1105927) (lf 1105927)) (lf 62125695672361) (lf 2056411) (lf 3227943)) (node (lf 3422724115) (lf 4094074925) (lf 1071984270166999206) (lf 3424599)) (node (lf 12550627475) (lf 4765294601) (lf 1974385) (lf 117657408552976)) (node (lf 11745419399) (lf 123709085556881) (lf 210015244730478) (lf 13087703092))) (node (node (lf 13356032135) (lf 1080961229026328744) (lf 1843419) (lf 3211569)) (node (lf 10182981059645083369476) (lf 1564859) (lf 16175145129) (lf 3514795)) (node (lf 1269903) (lf 1695939) (lf 9445818464106941382832) (lf 126454038577176)) (node (lf 368675) (lf 14698602707) (lf 141304358969569) (lf 15033983072))) (node (node (lf 92918464454789) (lf 1387137825643986964) (lf 193520556802080) (lf 3522881)) (node (lf 1252013892092182534) (lf 581699) (lf 13429788191944845393964) (lf 3375473)) (node (lf 15100813457) (lf 1062963875027648652) (lf 17249018089) (lf 14228414548)) (node (lf 4094009381) (lf 972894631594852500) (lf 3252619) (lf 15772319828)))) (node (node (node (node (lf 4630585349) (lf 15435915366) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 136904298930389) (lf 3277079)) (node (lf 44533509398537) (lf 4228358203) (lf 1892455) (lf 3359055)) (node (lf 1261025489527685140) (lf 5839052807) (lf 69826438094895) (lf 3383707)) (node (lf 12148056197) (lf 62128917192783) (lf 1711436586065690684) (lf 13087604776))) (node (node (node (lf 2617434119) (lf 139654083887216) (lf 2617434119) (lf 2617434119)) (lf 7583703081) (lf 53332555817045) (lf 3408169)) (node (lf 14161191059) (lf 12685107381) (lf 1908841) (lf 3359067)) (node (lf 846764701211852940) (lf 1477237857751449668) (lf 13577312605488510992432) (lf 16644177936)) (node (lf 1384489) (lf 1008921229322190992) (lf 1720444884832075838) (lf 126455917625396))) (node (node (lf 1677795335) (lf 3959857203) (lf 1843407) (lf 3424565)) (node (lf 117110136283283) (lf 2089151) (lf 909419) (lf 3408231)) (node (lf 2214797329) (lf 1679437) (lf 1007667) (lf 16644243480)) (node (lf 1433773) (lf 1744981) (lf 141304224686305) (lf 16107044931))) (node (node (lf 9731940485) (lf 846776247694688404) (lf 17248821465) (lf 3260741)) (node (lf 10268893319) (lf 1630403) (lf 139104396091597) (lf 3482023)) (node (lf 417827) (lf 5436465167) (lf 2056315) (lf 15033720928)) (node (lf 12685025453) (lf 188022327492678) (lf 3350935) (lf 139652204838996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xffa423c31d07fd 0x1c2436848498646 0x11dc426c6251097 0x21462c085ba909f) (w 0xf8a429c3c70801 0x16ea42ac59d0aba 0x1acc20248578aba 0x48c42cc6210c16)) (q (w 0x2176068827490b7 0x1a1c42fc71f0d65 0x13141a2840510c3 0x1c4c3884863863a) (w 0x1674433c6cf10cb 0xa435c47710d3 0x12da436c05d00c6 0x14442dc486f8ae2))) (q (q (w 0x21ce27c85aa90e3 0x217c31048758b1a 0xd7243cc40110ef 0x100243dc45f08ae) (w 0x37400b487d8aca 0x21fe1f983f50066 0x16ac440c56b07e9 0x22162c585aa9107)) (q (w 0x1c72443c3c707c9 0x222e38788898e3e 0x4fe09880db027d 0x3ee07d80ff002d) (w 0x221207fc8650df1 0x1f243e5888d8b9e 0x13e43fe488f8f8e 0x1c7c35348918ff2)))) (q (q (q (w 0x1c4c33748938d66 0x225e3868694912b 0x1b3244cc58b0b5d 0x227638e889b8e3e) (w 0x1c142b3489f88f2 0x5bc09645678c16 0x22862e7857c8e0b 0x1ae2451c7090cbd)) (q (w 0x1aa2452c6e30dfe 0x22a636788a78e26 0xffc44dc89b0d65 0x1b5636b86d49157) (w 0x22be23c88ad8cea 0x1aaa458c8950cb9 0x15742db48b38e12 0x1c9a45bc3ff116b))) (q (q (w 0x162c2d648b98c0e 0x22f638f866c9177 0x3da45fc5d31131 0x59c0ad48c18c3a) (w 0x97c2db82d49187 0x1c7c37b48c58abe 0x16ca464c6dd118f 0x1b2c34d48cb89f2)) (q (w 0x23360ee834f0ca2 0xe0e1c18385116d 0xe160ee85ff0ca5 0x7b2329c2c90b5d) (w 0xb3c17748b78b1e 0x11e445682ee919f 0x234e389865c91a3 0x1f963c887e5002d))))) (q (q (q (q (w 0x198a46ac4ff0b65 0x11ea46bc6af0dae 0xb640f648d99152 0x22f645e871c85b3) (w 0xfe246cc8d907d5 0x1b5c35748db8ae6 0x237e2b9841291bb 0x16ea470c71f0db9)) (q (w 0x13e42a848e38b0e 0x239e2b283e691cb 0x1c72328c65103b9 0x1f4c07d48c7918e) (w 0x1c5207dc1030ef6 0x23a613a88a39146 0x9e4475c8a30b41 0xdb41b7849491db))) (q (q (w 0x1d2a478c3bd11df 0x1d42479c295051e 0xc341f948f5852a 0x225438848f786ba) (w 0x1974389863e912b 0x1904384867091f3 0x23f621c847091f7 0x15d247fc15b071e)) (q (w 0x23ac13949018b2a 0xd3c44b86f091d7 0x240e16988978a42 0xbfc19883d110fd) (w 0x21fe1c78057030a 0x1ada482c18b092d 0xffc39189078e12 0x242e384868a9213)))) (q (q (q (w 0x243e1a3890d8da2 0x594036891188f2 0x2456036872a9227 0x193448bc7070be9) (w 0xc1424a49198006 0x81c286491b89da 0x7b248ec4950932 0x1c24320491f858e)) (q (w 0x247e160891e9243 0xd3c00189170d2d 0x16dc1698520922f 0x11d2491c58110a2) (w 0x1682434c44910d2 0x1682492c6010e22 0x24a623d892790ce 0x1a5a495c3131239))) (q (q (w 0xe3c198492d8e0e 0xbfc43f8417125f 0x1c4c344487f80ae 0x246c2a349318d52) (w 0x246e263823f067e 0x29a499c505092d 0xb2c0f649358106 0xcc1bb49378586)) (q (w 0xd740f680170a16 0x51409a8133017a 0x16ea49cc9370292 0x17fc2fe493b913a) (w 0x17fe13480c28bfb 0x15d249ec2b911e5 0x1b5423a493f84d6 0x250e42f870e9283)))))) (q (q (q (q (q (w 0xffa4a2c6d70d75 0x21424a3c60b0d66 0x1c8c23b85a105ca 0x182c30186cd0e1e) (w 0xf1c1ff86b30d6e 0x16824a4c4470b02 0x2536387894b927a 0xf9405ac0b5025d)) (q (w 0x1aac1a783c90866 0x17cc301862d0d2a 0x248c2d086f10e2a 0x11d423b839b05ca) (w 0x214416884470b02 0x1804388894a825f 0xd741af812f0d9e 0x1d343ac875b08ca))) (q (q (w 0x1afc38e84470b02 0x25243a9894d0c16 0x1d8c3b08581088e 0xbfc29b85d50bb6) (w 0x21fc3a8849f062e 0x246c3a4412f871e 0x12c425783170366 0x1bf436886030d16)) (q (w 0xe9c23a86d30c0a 0x24e22f9c12f0eba 0x1cac041816911e2 0x131c2c6891306ba) (w 0x6e414087490aea 0xbfc20683a70366 0x1d6c02b8185062e 0x1d84097875d071e)))) (q (q (q (w 0x12bc25885f3088e 0xcc443f875108e6 0x4be02b82ff071e 0x7b22f9c58d0ae9) (w 0x16342c7835d0a16 0x181649b85b30b5e 0x11cc316c4290af9 0x21fc1fe812f095e)) (q (w 0x244e18284988d7f 0x168248dc50506b9 0x62c13b49238b02 0x252e1d384789273) (w 0x15f24a6c86708f5 0x4bc257894f8816 0xbaa097c6bf0ea6 0x11da35fc477115a))) (q (q (w 0xbfc19849519156 0x255645882ea92a7 0xe9c23d495784ea 0xe24281835c92b3) (w 0x256e17f85570aa6 0x15f24aec92708ed 0x253c497495f882e 0x253e257805705fe)) (q (w 0x167a2c9c59303d9 0xae41788961912a 0x2596278859e92c7 0xbc24b3c2ff125d) (w 0x259a4b4c557045e 0x1b5c347496b80ae 0xd1c4b7c64512db 0x8fc26383a7038e))))) (q (q (q (q (w 0x1974482827292e3 0xbc4276866f0c02 0x18aa4b9c2b912c6 0x25d6092862b8c12) (w 0x16741f588b30e29 0x125c24c84ed060a 0x16842ae83e492ef 0x180c30387150d5e)) (q (w 0xa303c65f0cc6 0x25da32fc5f70bea 0x9d413c855f0316 0x1abe22382b90c0e) (w 0x159430186ab07c9 0x181c2d082750e2a 0x12c425786ae8d57 0x12724bbc12f01a2))) (q (q (w 0xffa4bcc4ed0316 0xf1c1f2897b9126 0x25fe15c86aa92fb 0x1aa413b856507c9) (w 0x131c0e249818cba 0x261642781249307 0x1f2a4c3c43d0185 0xa3c3cd4989851e)) (q (w 0xd41b683149317 0x24024c6c4970aaa 0x7b41ae898f87ae 0x264627284fd09f6) (w 0x26444c6c98d0929 0xf7c0c281b90502 0x7f401a81a09327 0x153c24b8495051e)))) (q (q (q (w 0x16642f381851326 0x25fa2a7c4730b6a 0xe1437a497f81a2 0xe6427685549327) (w 0x12bc17f854e932b 0x253c19484b10966 0xda42ce454f8366 0x17bc37484f4932f)) (q (w 0x19024ccc34f0d26 0x1824323484b9096 0x266e0d881ec8c8f 0x26761d384c7068d) (w 0x1824332499f80de 0x246648c81dc8ccb 0x1abe3e580d10d5d 0x1f124c0c0d11301))) (q (q (w 0x244a4d0c06f12e2 0x1aa44c083eb0316 0x58c092491381a2 0x34448986010c46) (w 0x244e223806f1342 0x181e2af860704e9 0x25fe4bf82b901a2 0x175448989818f36)) (q (w 0xa3c0d984470d5e 0x12bc0d183170a9e 0x153e4a7812f0962 0xd12357c64d03b9) (w 0x1a5c1a7491380de 0xb1415f81ec8d2f 0xf8c2ae85a09347 0x269630086a90e22))))))) (q (q (q (q (q (q (w 0x269e1d3806f0f59 0x1b4c37ec6ff0df9 0x26ae486833e9353 0x26b62e785d51079) (w 0x26b442285db107d 0x26be0378970935b 0x26c632e87130c45 0x16cc13d82030341)) (q (w 0x72c0c28495006a 0x26d614085749367 0x1394282835d0b1a 0x15f420482ff1366) (w 0x26ce19484b1095e 0x197435488e704ed 0x188c4dbc6010d53 0x1bc4d080d1024a))) (q (q (w 0x11e44db86ce9343 0x1eb43cd83a701a2 0xa3c24a83051342 0x72c0b184b1095e) (w 0x4bc18b81a30316 0x1c0a0e5c9b30bb6 0x182633b85470c12 0x16942ba83d71235)) (q (w 0xbfc14081cb09ca 0x72e4d983290962 0x9da48dc02900f5 0x1bfc34649a181a2) (w 0x125a4d9c6270d1b 0x8324dcc5750b4a 0x26cc09249bb8102 0x26fe499835c937b)))) (q (q (q (w 0x11e24e0c93107cd 0x55c05249c3921a 0xbfc1eb89be938b 0x181414089b90f56) (w 0xca40c282ff0372 0x26bc3d584af0962 0x72c09783170346 0x26f44ce46058366)) (q (w 0x213423d49b980de 0x16344df49bd824a 0x27262838496938f 0x12644e5c30507cd) (w 0x256c0ff85b2939b 0x13ac4e3450b8a16 0x12bc17f82810aea 0x26fa4adc3290962))) (q (q (w 0x10242be85db105a 0x12bc4ad82ff07ae 0x16ea4adc3290962 0x18144ad49bf8abe) (w 0x229c31141cb8396 0xa4adc3e70c0b 0x125a2f6c5ef0bda 0xbfc354818b1322)) (q (w 0x264424a45ef81a2 0x188c30085ef060a 0xa043e480d1024a 0x1bc0c282ff051e) (w 0x58c0d981b90f62 0x20f419484b1095e 0x6cc4d787b08bdf 0xc5c2a781cb0bde))))) (q (q (q (q (w 0x196a0e5c12f0346 0x1bfc321454f90be 0xffa321c6270bdf 0x1bc09246a9862e) (w 0x1acc3058621138f 0x6cc3d881630d52 0x100a4e7c0d1078e 0x273c3e449d190ee)) (q (w 0x4bc0e5880d051e 0x1aec45c85b6939f 0x22e607884048d77 0x1e6a2c9c4eb0b25) (w 0xa3c3e289d3935e 0xc5c0d185d50366 0x275618b89491312 0x275e0bd817f1341))) (q (q (w 0xc5c4ea80d112f9 0x111c4bf49d5888e 0x25dc14787ba93b3 0x72c4e7894f13aa) (w 0x26bc3d14977825e 0x275618b81b3139f 0x4941f3833d08f1 0x182c31086a70d9a)) (q (w 0xc5c1e383ff0d66 0x18924edc0d102c6 0x277e33889dd8e12 0x68c4ed89d51011) (w 0x6cc4e949d58bb6 0xa3c0d183170f8a 0x72c4bb85db13aa 0x162c2e64977825e)))) (q (q (q (w 0x27561e383fe93a7 0x18b24edc55f0b6d 0x11cc1ef81cb12ee 0xb444c941cb895e) (w 0x16dc2dd821d0a42 0x25de1fe89668c5b 0x1b344a5499380ae 0x334032812493c3)) (q (w 0xe9c4e1899c93c7 0xd7428581ec9387 0x15d43fc858d0b1e 0x10a41948409135e) (w 0xc5c17f87f70f42 0x12cc25781a308e6 0x142e0c282810962 0xe244d788e51011))) (q (q (w 0x142c20b87a312a6 0xc5c0dc89930366 0x4bc25980570346 0x142e257857d0396) (w 0xc5c0d989af0f41 0x142c2ed87f90346 0x20223fbc12f0396 0x15e428548e5939e)) (q (w 0x13ac2c688f69327 0x23941c7840d0aea 0x68c18b82ff12ee 0x1fdc2ed84b100ae) (w 0xa040d9812f0a16 0xc4c24c450b9326 0x23964ef81228fef 0x26ba47bc8fb0381)))))) (q (q (q (q (q (w 0x4bc0d18977862e 0x264e0e581b30f42 0x258a4d7c06910b5 0x33409249cf847e) (w 0xc436862513cb 0x17dc36885f50c06 0x7741be864d08f2 0xb4c4b982350c5a)) (q (w 0x127c42885b705a2 0x58c3fa87cd0eea 0x1fe42ea87ff0b02 0x167c11789948beb) (w 0x1b3438782f108f2 0x3d42fa45f78cda 0xffc2028565079e 0x17dc30586b30e3a))) (q (q (w 0x1ffc0b182b90b02 0x1e844c987f90baa 0x12cc25783170366 0xa3c3dc812f0962) (w 0x142c0e587fd129e 0x17de17f898c8beb 0x6e40c282811321 0x190448281c08c17)) (q (w 0x8bc17886710c06 0x58c15c860b0bee 0xbfc03789770ff2 0x12c425984af0346) (w 0x1ff414787b9025e 0x17d43f783290a16 0x6cc3d0412f8396 0x254a097c1cb025e)))) (q (q (q (w 0x4c40a141cb80ae 0x17d604080aa8a17 0x1c4413a855f0b41 0x11e22fbc6010cba) (w 0x180e20286019136 0x2aa305c9b30245 0xc4c1fd462584a2 0x190606283f88c5b)) (q (w 0x19361ea826d0ae9 0x37432ec1310185 0x1c761ea826d0e23 0x21b617f895f0661) (w 0x4ba482c9750db1 0x157c13a412f90fe 0x2b404183bc90ff 0x11ea1dec173014a))) (q (q (w 0xa540974973915a 0x25d638f863c825f 0x50a4bbc3d507e9 0x2554139498d826a) (w 0xaac154857492ab 0xbfc208892e8553 0x13c415e859e8557 0x24be44d84748823)) (q (w 0x2724c8c2a30599 0x8f4178409d844a 0x16dc463853e9327 0x26ce211857c932b) (w 0xcc24f3c2ff10f5 0xbfc4f3835108b6 0x4bc40e883900ae 0x12641b884968663))))) (q (q (q (q (w 0x27ae14a876293d3 0xfea4f6c96f0689 0x12bc48e49ef860a 0xd442e788150962) (w 0x1b5c3478345060a 0x8fc03781c70c8a 0x1d542ea8817098e 0x4bc0d18317052a)) (q (w 0x72c4a783310bae 0x72c20689b48397 0x253c19884b10b86 0x72c0d987a48397) (w 0x4bc4a783310bae 0x71c32181248397 0x71a198c06f098e 0x12c6263840d80de))) (q (q (w 0x16fe251855b0b7d 0xd1a2e1c5610945 0x254056468f8756 0x27c628885b6929f) (w 0x16dc4f9c8c70a89 0x27de384872293eb 0x132c4fcc48b0971 0x27f629781ec93f7)) (q (w 0x21424ffc19f0fc9 0x1ade35b87090e46 0xf92359c9750d65 0x126a449c8531126) (w 0xe442994a01860a 0x281610281489407 0x281e28d851d1199 0x12da504c561094d)))) (q (q (q (w 0x1c2437d4a0b8916 0x283e37b8544941b 0x1b82508c55b0945 0x16044fa49f793ee) (w 0x1edc3e1887a93eb 0x1b8e37f86e290f7 0x12f236ec9750db9 0x284e2878975862e)) (q (w 0x8b2345ca0d0d15 0xc5c25c4a0d812a 0x285e09982ac942b 0x16b250cc1330285) (w 0x16b441a4a1b89f2 0x287e18e8808943b 0xd22510c04b0971 0xeac1a44a23860a))) (q (q (w 0x17f62fe8002944b 0xd22513c2010935 0xb7416c4a2980da 0x28ae45e85bc85b3) (w 0x1514516c68b068d 0xd12517c3ab0a22 0x144429f4a319382 0x8fc11e873c9467)) (q (w 0x28de1528574946b 0xbb433bc6790ced 0x7f412b42ed8e52 0x1cac120875c9473) (w 0x28f64fb85bc9477 0x1caa370c7090dc1 0x122c25a47098756 0x224e1e38892947f)))))))) (q (q (q (q (q (q (q (w 0x16aa520c50f0979 0x16042dc4a43891e 0xd3c496867c948b 0x291e2b4849a925b) (w 0x13c04e4a498b56 0x2762758596809f 0xcba29ac4e70a69 0xbfc199432f85fe)) (q (w 0xf7618083dc8667 0x6f218ac2fd0629 0x139c29941bd830a 0x1436272850c8a67) (w 0x280a0d0c1830341 0x137427b459789ce 0x13d626e84f489ef 0x6b20d5c17d0355))) (q (q (w 0x5fc13141ad82fa 0xc2e17a830a84c7 0x1482193c2f7064d 0x1384244452189be) (w 0x64e0bd81928913 0x281a0cac17b0329 0x13045174a0389be 0x17ee2fd8002940f)) (q (w 0xa2f8c5f10005 0x19240ee40038bf2 0x192632581dc8bf3 0x98a0eec64f03b9) (w 0x1a4c1a742638cb2 0x193e34a834e8c97 0xd3a32cc699069d 0x1a741a746938d36)))) (q (q (q (w 0x1a5634f8386869f 0x10ca1c3c6a1070d 0x1b6c24444338d82 0x1a5638f86948913) (w 0x1852219c7130865 0x1bfc1c346158dfe 0x18a636b8628870f 0x199a30bc6790c2d)) (q (w 0x1c2c2fc46678e16 0x192e385864a8bf3 0x19222f8c70d0be1 0x1c3432746498e1a) (w 0x18c638386308c9f 0x19f231bc7070c6d 0x1bcc33f46798e0e 0xe37980028cfb))) (q (q (w 0x19620eec6f303b9 0x1b2c30846598de6 0x18be365862e8c23 0x1a1233fc6cb0d01) (w 0x1b2c36346818d96 0x17ee36585fa8d0b 0x18d2349c6cb0d25 0x19ac31d46358cd6)) (q (w 0xd5e1ab80168c77 0x5a180c301002d 0x1dbc00b42fd85fa 0x1a663ee80168cd7) (w 0x5a179c2f3002d 0xc0c00b42ff85fe 0xd4e1a980168607 0x5a1adc35b002d))))) (q (q (q (q (w 0x1f3c00b469b8f3e 0x1a7e3f480168d3b 0x5a350c7ed002d 0x1f4c00b46c18fc2) (w 0x1b2e3ed80168d8f 0x5a36bc74f002d 0x1edc00b46db8fae 0x5e39980168de7)) (q (w 0xd7200ac01506b9 0x2c1ae46ff8ee6 0x46008835c8017 0x19aa1aec7890dfd) (w 0x1e1c34c417982f2 0xbce3b882f28cd7 0x1222181c1890605 0x1d9c34d44898302))) (q (q (w 0x1a6e3bb869c8d33 0x1a8234ec7950d3d 0x1e34360469f8f32 0x1b063bd86c68d43) (w 0x1b5a363c7830d95 0x1dfc36d46cb8e8e 0x1b6e3b586f28daf 0x246200bc72d002d)) (q (w 0x644379c26104be 0x1f9237fc27904ea 0x20c40058011002a 0x1c2e0d984b88e0f) (w 0x1c3627d83b50aa1 0x197a389c31d0f7d 0x100420283cf063e 0x1f1428887be8e3f)))) (q (q (q (w 0x148c0d984b68e5b 0x1d3e0b189588e67 0x1dbe1e583c9122d 0xfaa3b9c3a70691) (w 0x722302c1250c0a 0x239c13a47898c8e 0x22da3cfc8d3114e 0x1ede2d985af0402)) (q (w 0x2462303c6070d55 0xd3a355c1a70352 0x104a3e7c39f074a 0x8fc17847d38ad6) (w 0x137426f853e8faf 0x5f40bd81c28fb7 0x1f8608580c28fbb 0x36c098826907b2))) (q (q (w 0x1fb621f834e8fd3 0x187a45bc6d908f1 0x13da07cc0f90006 0x11da30fc6930dda) (w 0x118c38348e7887e 0x24661118a38922f 0x1c1a001c0030c35 0x1a7a30dc46b08ca)) (q (w 0x28be41c800b0022 0x292525c5110945 0x11ea526c0910102 0x137c29e43a5874a) (w 0x1bc0914a4f89ba 0x294e223847a94a3 0x1374271859f1065 0x295e06283f494ab)))))) (q (q (q (q (q (w 0x1f9252cc5850b41 0x16e2085c10b0222 0x49252dc213042a 0x99413f4a5d818a) (w 0x1a8e32586a294bf 0x168a506c2db1419 0xacc52c4a6183e6 0xe00180d694c7)) (q (w 0x49206bc041094d 0x35a532c063019e 0x1bc0e240d7807e 0x1b14064845094cf) (w 0x29a634b86590cbe 0x29ae27184df0b6d 0x29b616885890b75 0xbaa537c3d107f1))) (q (q (w 0x1bc1a34a71855e 0x29d61be85b694e7 0xb441754a7788f2 0xe059800294f3) (w 0xa2253dc03505f9 0x2e41f24a7d8372 0x7d453040b98192 0x29fe1828a6e94c3)) (q (w 0x494540c6430391 0x2a162ad8a769507 0x2a1e1e880eb07f1 0xa2253dc18314f5) (w 0x16242dc4a898226 0x25c1d980aa9517 0x2a3e2c78a16951b 0x29e2548c5830b41)))) (q (q (q (w 0x8d43284a798566 0x6e425b4a938462 0x443604a958a4e 0x2a5e40380150016) (w 0x243623c890d0691 0x71a16ac66905a9 0x11ea334c2ef11f6 0x6a4253490f921e)) (q (w 0xa240d181c49533 0x29745374a9b8c8e 0x243436c83050c56 0x29b44664a5d88f2) (w 0x2a764ef812494db 0x16c2515ca2b05dd 0x1b740e24a9f8b1e 0x2a8e44485ba9543))) (q (q (w 0x16da552c58d0e0d 0x89c0f64aa78a1e 0x15a42c784b9096a 0x2aa62d985af0a02) (w 0x1c1a555c07f0155 0x5a40534aad91aa 0x12ea557c0970766 0xc141a24ab18a4e)) (q (w 0x2ad62c0895c9567 0xbaa55bc01114f5 0x54517496192c2 0x11b43ff4a2f9072) (w 0xf4420b83f49573 0x2af645684769577 0x48a45dc5cf1175 0x11da321c1c70c86))))) (q (q (q (q (w 0x213423c4abf888e 0x2aa561c1251583 0x443504ac58496 0xbfa563c82d002a) (w 0x22541784ac981be 0x99e133827e912b 0x2b2e23b88a907c9 0x16da566c8890b71)) (q (w 0x16da567c477113a 0x20c0a44ad18b02 0x2b5627f888495a7 0x92c56bc0950155) (w 0x2b6e04880a495b3 0x14ca56ec5d50af9 0x3ac13f4adf871a 0xdf41bd84a295c3))) (q (q (w 0xbd419f4ae388f2 0xdb43834ae585ee 0x2ba611c82f095cf 0x12da399c4d10e65) (w 0x2bae2da84b50396 0xaaa576c2b90b3d 0x16044ca42ab80aa 0x177c2d549958a22)) (q (w 0xe261c4895295df 0xcca503c31d140d 0x13b424e4af18096 0x28860248a2095e7) (w 0x226e23b889b0801 0x2bd62c089250e41 0x211a57bc55d12b9 0xe3c1994af990be)))) (q (q (q (w 0x2bee1ec83338826 0x2bf6289831b0945 0x11ea57fc5110b79 0x168a580c5451352) (w 0x2824423494d929a 0x13f40ce84969413 0x12d409784b69607 0x2c162458496825f)) (q (w 0x129a583c31d1291 0x168423a855b0676 0x21944d286e30d9a 0x211c35a86b910be) (w 0xcee18e8447078e 0x2c26265848b0929 0x27ea585c3d10825 0x24ec23b4b0d8376))) (q (q (w 0x132c245812e9277 0x2c4628b85b6961f 0x1c7c07980f50bf9 0x1a5238fc697069e) (w 0x217c28b83190706 0x229425143839112 0x129a589c4050d2b 0xc141f94b15914a)) (q (w 0x2b36566870e962f 0x50258cc1151615 0x226a0a7c14f02a6 0x168a0a9c441079a) (w 0x1124277895910ce 0xaec53082f090cf 0x2c6e245857494c3 0x2c761f9803307e9))))))) (q (q (q (q (q (q (w 0x9d258fc50f161d 0x81c0d04b2191ae 0x2c9633282749647 0x4b2593c5071175) (w 0x9e0708149004e 0x104a594c67705e1 0x5740a44b2b871e 0x2cbe2ee85ae965b)) (q (w 0x2cc62b3865b04e9 0x128a599c5d70af9 0x15f24fbc9f113ee 0x235418a4b358996) (w 0x106c2f0857c966f 0x2cee27c84969673 0x104a59ec3150931 0x14240d0405380a6))) (q (q (w 0xbe406883e6967f 0x9ec24b4b4185ea 0xfec247857c9687 0x1ac09148839106) (w 0x2d1e07283f4968b 0x14325a4c3d10832 0x122c24c4b4b8416 0x2c8659083e6969b)) (q (w 0xdbc1f9856b0b55 0xaec4b24b4f86da 0x90c1d5854492cb 0x2d4e104850c96a3) (w 0x128c372896d15c9 0x144417d82f70982 0x2d56485867095cb 0x150a5abc23f0a89)))) (q (q (q (w 0xae41394b598dfa 0x2d7644f85bc96b7 0x2d7e1dc8083015d 0x286a5b0c2c91195) (w 0x2c3a50dc58b0592 0x2c8c24a4b638a46 0x2d9e2b78b658932 0xa225b4c2950fc5)) (q (w 0x233c1444b6b85be 0x2db62ef88ca919f 0x162c27c85d10b55 0x22162e9888496df) (w 0x292e17d82f71495 0x9fa5b8c2050341 0xae41754b738592 0x2dde041814096eb))) (q (q (w 0x154a5bcc2230a65 0x16cc49b85270492 0x2df629184ba96f7 0x21aa5bfc41f0af9) (w 0x682435c4470b02 0x12541018b81806a 0x16ac2b484971707 0x2e162ed84f91196)) (q (w 0x128c25382190355 0x2e26245870a970f 0x2e2e2238581159d 0x2a7a57ec4c115f9) (w 0x17f254fc1ed126e 0x26925c6c0cb01a6 0x543654b8f888e 0x2e463ad800b0022))))) (q (q (q (q (w 0x2e4e1ea80df0bfd 0x7b25cac2d913a5 0x16bc2d582090542 0x20b40058ac68543) (w 0x1bce3798274958f 0x2e225cbc5090935 0x7e42d14b89899a 0x219446982bd04e6)) (q (w 0x5ec0bf8b5a9733 0x2e6e265878096b7 0x129a5cec3a7121d 0x2e6c0c0817d063a) (w 0x5f45334b9b91c2 0xa3c3c74a6782f6 0x282e0dc8a0a973f 0x49245ac8b50801))) (q (q (w 0x8fc3ee4ba180d2 0x2e960ce89c89747 0x12925d3c52313a5 0xdc418a4a3d947a) (w 0x2e6e5cd863c9753 0x16dc4f88b1f0f01 0x2eb61d4847a9757 0x254a558c1b11561)) (q (w 0x2ec625b8baf8722 0x1da25d9cb890f01 0x1c2a5dacb9f16b6 0x234c5da4bb79762) (w 0x2ee62f78a66976b 0x1df42628b630f01 0x131c3c585d516fe 0x299a5b1ca67097e)))) (q (q (q (w 0x29d41a04bbb8c7e 0x2c2432583050632 0x131c27a87810dd2 0x1db40eb806f098a) (w 0xdac5dd84ed0f0a 0x248c2b3859f0862 0x5fc5b187970b02 0x1c84344863f0302)) (q (w 0x199438d865b0572 0x1da45da878f16b6 0xa4c3b28775173e 0xa543c741d78f1e) (w 0x75e0eb87450863 0x2baa3b6c4c71745 0x1e0424587858a46 0x12fc26384c50f16))) (q (q (w 0x17bc149876514ce 0x2e7c3b489d70cc2 0x196c4eb4a758e8a 0x1e5a5adcb9f0ed2) (w 0x2d6c2b3858114ea 0x1d141e3818102fe 0x75e3c781d70862 0xe92218c5df10e5)) (q (w 0x13e43c543a5888a 0x15fc2d58a67098e 0x196c33085670bde 0x5fc14a874513ae) (w 0xa4c3b283c70302 0x1da43c781d70f26 0xa543a24181973e 0x2e7c3b489d714eb)))))) (q (q (q (q (q (w 0x17bc26387dc96b7 0x1e2c11f8b5b0cc2 0xc5c4238bb28fbb 0x2d6c32d885f13aa) (w 0x176c3ee8765078e 0x75c3c9878f0302 0x1f762ee8b7e8303 0x75c3c981810eea)) (q (w 0x2e8e5c2878a96c7 0x1d945cf8a67098e 0x11e41d38ba29767 0xa4c5d986450daa) (w 0x2e7c4d9874502c6 0x75c3c981810eea 0x260a0c0cb630efa 0x9dc20087650236))) (q (q (w 0x22245d5855d0526 0x1b34323866510be 0x5ec0bf817d0db2 0x176c3c58b9f0ed2) (w 0x1e4c0c085cf0f2e 0x252c5b1877d03ae 0x1e4c0c085db0f16 0x2d8c3be816303ae)) (q (w 0x60626c817d94ea 0x6043b28b9b14cd 0xa543a2817d097e 0x606123894e82fb) (w 0x11420ebc38b0909 0x15741ff494f86c6 0x285a4c1ca7706f6 0x5f43c749b384d6)))) (q (q (q (w 0x101450988b482fb 0x1e1626787849427 0x1d140688163138d 0x1de420d841d0efa) (w 0x29d65cf876902fa 0x29d45b1c4d50af9 0xa4c3b286630c52 0x1d1420e8b6294eb)) (q (w 0x5f43bc8a7513ae 0x16824ebcb9f0ed2 0xae422385810e36 0x1e4c3be87970cca) (w 0x176c2f085d516b6 0x1df65cf876913ae 0xcb43c084c514cd 0x3743a281791632))) (q (q (w 0x18fc55d8b1d01ca 0xf442ed8793176a 0x1de43be8775082e 0x13544af417982fa) (w 0x1de43be877502f2 0xa4c3b2417982fa 0x295a0bcc1790ecb 0x1de43bec41707a2)) (q (w 0x5ec0bf827702fa 0x19820bdcb9f0ed2 0x1e2c263817b1772 0x2d1a0bdc76502f2) (w 0x1d140be877907a2 0x5f43bc841702f6 0x5e43b6878a82f7 0x5e63b286610bde))))) (q (q (q (q (w 0x5e40bd8b5b0ee9 0x15641c6853482f3 0x5e43c7417b8aa6 0x5f65b4874c82f3) (w 0x2d2a0bfc2fb0911 0x2d040be42fb86ea 0x12262e88ba6871b 0x2dda3a2c5d11435)) (q (w 0x1344558474d82ee 0x1da60068afa8ecb 0x2dea30fc4dd0c3d 0x77c12d476d89a2) (w 0xd441e0425984b2 0x173c44c425b8786 0xf0e26a8b848783 0xf8a1c1c39d0705))) (q (q (w 0x1843b78b8d0fda 0xcfc1a283a10736 0xd3a3bac17901a6 0x2ada3bcc43f088a) (w 0x1bc48a4781802a 0x6a402e81c48f17 0x1e4e46b82788f1f 0xb243cbc5db1195)) (q (w 0x235e1b885b28fdb 0xc741e780f30805 0x47c43b8852922b 0x286e18e84a293af) (w 0x1002533c58b0ae9 0xc742014a7581e6 0x2ade0768ac89563 0x229c225899707c5)))) (q (q (q (w 0x7c40ca4ac990ca 0x14ac197805895f7 0x139c4fe432f8456 0xc243b7452b897a) (w 0x166c27783e507d6 0x8642a249fd82f2 0x157458842198422 0x105620a83f29623)) (q (w 0x14f42a281f50c3d 0x2c7644f89f09633 0x2ba25a0c2bb0b41 0x27cc2de4ae982be) (w 0x2d2e2c385b693e7 0x2a5adc25f10b9 0x16aa5b4c3b70762 0x15bc1fc4b778a0e))) (q (q (w 0x11e41b1847696f7 0x2e6e2ed857c970b 0x1bfa501c1791405 0x5e435546ff82f2) (w 0x17b60bc85ec8d57 0x1dba2f8c1790be1 0x5e42fe476f82f2 0x197e0bc865e8bfb)) (q (w 0x19422fdc1790bf5 0x5e41c2465182f2 0x1abe0bc86ae870b 0x19222fcc1790bf1) (w 0x5e40ee464982f2 0x3e60bc80f883bb 0x2332536c17914d9 0x5e454948cd82f2))))))))) (q (q (q (q (q (q (q (q (w 0x29a60bc8a689527 0x1c7a001c1790005 0x5e4379471f82f2 0x5e60bc8b8c8de7) (w 0x248a5c6c39b1199 0x10644054b9f8572 0x108c3a94ba38ebe 0x208a5d1cba3082e)) (q (w 0x1fe25d3c5170a36 0x1f925d5c75d0846 0x1b125d9c0d901c2 0x253e4a78bb58cb2) (w 0x129a458c8b104e5 0x133425b4bb98642 0xd3a5ddc48b0366 0x14d42aa4bbd82f2))) (q (q (w 0x2f061d3883a977f 0x2f0e0c985fb0c65 0x6ae35786370355 0x151231bc3a713e5) (w 0x10fc5654bc5874e 0x2c00886d6978f 0xd3a5e4c815002a 0xc6419f4bcb8bfa)) (q (w 0x15b42d54bcd8736 0x1c26384875c979f 0x2f4610582090291 0x11324cdc1851335) (w 0x2f0a5e9c64b0d86 0x2f5613982750042 0xb52460c5f11181 0xc1c5e541dd83ba)))) (q (q (q (w 0x2f5e18a849a85ab 0x12f24bac1a312e9 0x12c4a94bd98346 0x2f7626484b697b7) (w 0x21c25efc9530979 0x62c5004be18b02 0x2f96068812097c7 0x23325f3c62b0241)) (q (w 0x22944234be989e2 0x276e4ed8274914b 0x288a5f5c8f904e5 0xc5c45c4a2380de) (w 0xcc18a48b98512 0x125c5c0849497db 0x13a427281e517df 0xcc05e82fe83cb))) (q (q (w 0x13a607382fe817b 0x10525f8c41b12a5 0xadc1c2441587a2 0x215c4234bf38562) (w 0x1aaa5fac85f1112 0x56a5fbc25f04c2 0xc745044bf98276 0x23460b188d09413)) (q (w 0x16725fdc16305dd 0x9ca5fec5830886 0x1bc0e44bff84ba 0xabc15c8a1c9803) (w 0x4b250ec4e509d6 0x2302578c41315e2 0x7340de4c038196 0x15c02941cd8092))))) (q (q (q (q (w 0x217c4708a0880a7 0x301628a88cc9413 0x792138c27105e1 0x18e20f2c28f0526) (w 0x280a603cb870bf6 0x132c0f24c098882 0x30360c582789817 0x303e42385611435)) (q (w 0x2b4439189070dc2 0x79426a882c9823 0x304e1d38474905b 0x286a60ac0d10f3d) (w 0x3941fb48c99192 0x2af655e82f0982f 0x27c254eca9d05e1 0x1a2c5394c199212))) (q (q (w 0x30763708a1a9837 0x27c460c87230ac2 0x234260fc31d0a22 0xa4c3d5823f074e) (w 0x15dc41c85cd059e 0x20b427384eb03ca 0x139c230881489cf 0xa543ad44e79072)) (q (w 0x23ec0e444e789ce 0x16aa468c2f11073 0x7942bb84e509d6 0x13ae45782f089cb) (w 0xba2610c163074e 0x307a5f0cbe1117a 0x20d460588210b02 0x12fc273882d09ca)))) (q (q (q (w 0x116c40344e583ca 0x2874610881509ca 0x1eac11f828f0f86 0x15dc3ad882d0526) (w 0x16da0f2c29503ca 0x8c00144e58a36 0x1d6e2fc86e889cf 0xeba253c6ab094d)) (q (w 0x42438846a38d46 0x482388c3d504da 0x2a2a3d5c0f30192 0x1bc1a447c385a2) (w 0x20561e7865e900f 0x208607980f50bf9 0x20b62c282b50b3d 0x27c241ac05512a5))) (q (q (w 0x1f3c23c4a1d8b02 0x2dd60b18b749517 0x196632c86c5089d 0x111423d4c0b86ce) (w 0x308e21683f49843 0x309616982d10ca1 0x18b2564c3c71591 0x7c4139462d81d2)) (q (w 0x30a62ad84a4984f 0x197a615c51113e2 0x7944184c2d81a6 0x17407a812083cb) (w 0x17f419284029063 0x30942de4c2f9042 0x30ce2ef86529863 0xe061ff838115a1)))))) (q (q (q (q (q (w 0x72261ac34d089d 0x10c0e24c3780d2 0x16c42bf85b69873 0x2d862ef8b609877) (w 0x27c261ec5850b3d 0x8fc0e34c3f8afe 0x71457d81c69883 0x100c19b812095f7)) (q (w 0x151a621c3c707ce 0x138c5764c458486 0x17ec1314c4789ba 0x14bc17089d284c7) (w 0x312e1598c3c9893 0x313618483191795 0x1de2627c5710511 0x6ec25c4c518bfa))) (q (q (w 0x6c01081c898a7 0x244038805898ab 0x138c270856698af 0x63415b827898b3) (w 0x5f40698c0298b7 0x31762c3834e9807 0x230262fc1f50391 0x34c4604c6182fa)) (q (w 0x17f40bf48c18082 0x166048805882ff 0x1a5a27bc36b09ed 0x30d2631c44b0886) (w 0x2cc460434b8696 0x3182460c3ff02fa 0x86c04740b38166 0xabc6068a48986b)))) (q (q (q (w 0x13e45b685df18cb 0x13e463288ca98cf 0xc1c18f8c4c98cb 0x30e601d8c38989b) (w 0x100c01f80390389 0xb45b84c399872 0x122c2918bdc98d3 0xc7c030834497bb)) (q (w 0x31b62b4849498d7 0x682637c4c90929 0x8fc2a34c718a0e 0x31be2458c6e98e7) (w 0x24aa0f6c1e503d9 0x79449b492b83ca 0x268e0f289a2926f 0x279a48ec1e51239))) (q (q (w 0x79416c49e783ca 0x247e0f2891e85b3 0x1eda005c1e50015 0x79400847b783ca) (w 0x560f280148023 0xa82554c1e51551 0x7945ca42a183ca 0x1db60f2876c972b)) (q (w 0x2da254fc1e5153d 0x7943c04b6983ca 0x7960f2899a8f03 0x1b6a4cdc1fb09e9) (w 0x149c5064c758016 0x1a72506c1b90496 0x443634c77802a 0x31d263cc00b002a))))) (q (q (q (q (w 0x127263ac0150022 0x31ee26b819709fa 0x31f600580150d31 0x168a06bc0d7170d) (w 0x157c1394b878572 0x2d362668b4c98ff 0x31de005801118ed 0x320615882b70ca1)) (q (w 0x320e3aa80d10f79 0x127263fcc7f0b41 0x3443e24c8589f2 0x24dc44c4c878eba) (w 0x92412781ec9913 0x20409981ec9917 0x323649b81490286 0x323e16d82d703d9))) (q (q (w 0x16ca648cbd10b61 0x160c2194c938406 0x32562878b508867 0x154a64bc0d11805) (w 0x32662688523049e 0x2f0a63ec01118f9 0x15125e1c025056e 0x28640f64c9b8a2a)) (q (w 0x13e43b64a19926e 0x20841bd834e8edb 0x33c23c88e7170a 0x7b264ec2f70232) (w 0xc2416a4c9f855a 0x42408786d685ab 0x32406785fc9943 0x2e242cb8bba9947)))) (q (q (q (w 0x16e429d82e8994b 0xae42cf8411184a 0x296c174453b8b02 0x329e28c853e94b7) (w 0xb6c64789371921 0x32462b485710512 0x21cc26b84f918d9 0x32a6147879098db)) (q (w 0x32ae08781090fc9 0x134c5d8cbb10971 0x26a64d48544995b 0xffa657c0f50bf5) (w 0x251436a8853193a 0xb541f34c9d878e 0x16dc58f87be9963 0x65c4e44cb393e2))) (q (q (w 0xa4c14587c6996b 0x32e629384b6996f 0x32ee1d883b70e0d 0x2ab25d6c1651759) (w 0x1c1a556c58d08be 0x177c5564cbd88be 0x2932556c2c91866 0x14445084a4d80e6)) (q (w 0x32fe28381ec9867 0x125a660c5d313a5 0x1c0a661c4991752 0x22a46094cc58cee) (w 0x22ae4558c129153 0x1af2663c9330629 0xcc5d44be797ce 0x29325d4c499092e))))))) (q (q (q (q (q (q (w 0x13bc5f4424d849a 0x2fa666282ee949b 0x9fa664c2bf04fd 0x11bc3834ccb858a) (w 0xc5448e4ccd88ce 0x33461838658999f 0x1c1a669c68d068d 0x296a66ac45508ba)) (q (w 0x8cc6534a5b85a6 0x335e410834e994f 0x3054576830515e5 0x199460682b910ca) (w 0x34415c86bd0d6a 0x30360af873e95e7 0x2e2266cc3c7108d 0x2bcc66c88250d52))) (q (q (w 0x210c2f1858109ae 0x210465b875f078e 0x9d2579c4610522 0x23746214cdb90fa) (w 0x196c331885f0c52 0x307660e87229887 0x6aa579c29315e5 0x4043af4cdd85a6)) (q (w 0xc744874cdf93b2 0x1cfc41281650752 0x16c0e7807917ba 0xf7c2138167025a) (w 0x181c062881907fa 0xae4223875f19be 0x17ac40c85e513b2 0x73e5798cb71082)))) (q (q (q (w 0x2bce491894310a5 0x73a5eec861067d 0x310c13a41cf8526 0x424087869c99bf) (w 0x112c22188cc99c3 0x1d6e3ad84f499c7 0x24be1d3892f108d 0xc74423855b0d29)) (q (w 0xc5234ac511183e 0xa443af4ce5876a 0x1ac1218a9c99cf 0x20ec39f8a9d82be) (w 0x115c38383b5076e 0x45c215848503ae 0x33ae16d828899d3 0x33a2652c1b3194a))) (q (q (w 0xff41ef8ce982d6 0x206465b80d10572 0x27646738841039e 0x73e4208cb719ce) (w 0x1c1c676c3b50909 0x73a677c45708be 0x4d40a041cf8526 0xc941918bca99e3)) (q (w 0x16c428287069797 0x182630482e899e7 0x33461f38cd107c9 0x9d413b82b70325) (w 0x33de37e854699eb 0xb941c28bc71515 0x3342545c3c7056e 0x2f0c4d04cf9914e))))) (q (q (q (q (w 0x30c25e1c0d104ea 0x302c22785170d0a 0x145c15b89da889f 0xf9c1b38c0b089e) (w 0x1ad44a288a70e4e 0xf1c42988931886 0x3374615444f81a2 0xc5c5c4882515fe)) (q (w 0x217c470888907fe 0xf9c15b82b10d4e 0x6fc1e38bc304ea 0x177c41d8cb701a2) (w 0x73c40c85d31086 0x339c07a80f30fc6 0x302c19188249127 0xf9c1f283171712))) (q (q (w 0x198c42f88dd07fe 0x3443f183c70cb6 0xc8c67c872093b7 0x32944128c1913e2) (w 0x276c449825d0abe 0x16641e3844f01e2 0x177c41d8cb701a2 0x73c40c85d31086)) (q (w 0x2092227c7e319ce 0x2d2c4f8850f1776 0x307c41248938b0e 0x241c1ff83171712) (w 0x113c2c388930e46 0x174c2ef88431076 0x113e0e783c71032 0x344449c16313ad)))) (q (q (q (w 0x275419c847893b7 0x18ac42f86cf024a 0x302e35886a7114e 0x2a7c2b881af0511) (w 0xc1463d8495191e 0x135c27c8c0b07ce 0x252a60cc791078e 0x1802618c8a70d9e)) (q (w 0xcdc41083ff0f9e 0x31341ff4601803e 0x1804092862110be 0xf9c07987e3078e) (w 0x3064300c83b1862 0xf1c0688163178e 0x113c60cc9db01e2 0x113e0e78cb719ce))) (q (q (w 0x117c21883b51549 0x2a962c58b768863 0x33325bbc2af0291 0x162c2d58c318a0a) (w 0x5ac2158cee9887 0x9ac65c81ec98f7 0x329664782890ae2 0x14142d982af19d1)) (q (w 0xf7c22f84570e0e 0x339c068844f07fa 0x337640c81cf196e 0xf1c6368c0b1395) (w 0x3441e38bc70c02 0x73c66e89db02c6 0x73e65b8ce7089e 0x32c2227c18b1341)))))) (q (q (q (q (q (w 0x1b344538383071a 0x2f1c1d384790d9e 0x24dc5544601878e 0xe8c32c47658eca) (w 0x272e1218a068cb3 0x2c84598830902fd 0x3cc07a860082ff 0x16ba300c16313ae)) (q (w 0x1d1c64449db926e 0x2aa6553812e940f 0x254a425c84b0391 0x23fc4fd4b3180a2) (w 0x1b45124c0b8456 0x31b61d48a28944b 0x22a61e388a907c9 0x1732658c4ed19ed))) (q (q (w 0x1f1266ec58b072a 0x27ea673c7bf0d2a 0x33a62998953044e 0x214a677c6fd1789) (w 0x68c4fd4cf797ce 0x2f9c5584cf9862e 0x2a06540812099f7 0x4ba67ec2f505a9)) (q (w 0x1bc67b4cff8a1e 0x14142d54d0181a2 0x1741cf8a689a07 0x226c23c83a511ce) (w 0x18ac06783c70246 0x214c42f86cd0d7a 0xe9650b81ec873f 0x14ca50bc1b91815)))) (q (q (q (w 0x323c50b8a69872a 0x1fb63f683c2942f 0x155a605c2030341 0x8ac47f4d058a4a) (w 0x342628c88cc9a0f 0x31c624a8c710931 0x30aa685c52f096d 0x282a615c8e11112)) (q (w 0x6e41d24d0d8446 0x341c25c43a58512 0x9ac140886f03da 0x2fbc2d283a51a0f) (w 0x26c413c4d0f8916 0x344626088249363 0x342a64cc5011931 0x20e2685c1ed03ca))) (q (q (w 0x14945174839847a 0x323c1d24d138a46 0x345628081ec874b 0x15a42c78a950b66) (w 0x20d46524d178b5e 0x24dc0dc845f0976 0x4d404487069a33 0x154a68dc1430292)) (q (w 0x26fc13b4d1d843e 0x34864d981ec9a3f 0x2e52691cb2f1021 0x14a649b82cb0a52) (w 0x26fa68ec2271a39 0x7f42ac4d25917a 0x125a693cbef092e 0x10a2694cbef03fa))))) (q (q (q (q (w 0x34b62be8d2b852a 0x158c130825f094d 0xb4450144a784ea 0x4ba697c5bb0b6e) (w 0xa543ab4d319a26 0x163c54a81ec9a67 0x149c68c4d358ad2 0x275268cc9370596)) (q (w 0xd459b4c4d989a 0x2fbc24a84970406 0x2cde27c84c90916 0x1d7c69bc1010259) (w 0x68406280d10052 0x13e43e38a4918ca 0x229c3ba879e9a73 0x34ee35c868d0d6a))) (q (q (w 0x34e406881670ebd 0xb2c69d830518ca 0xf1c42386bd0cca 0x109c40c87e3105e) (w 0x209418e84c507fa 0xf7c59b88cb055e 0x2cde1e187c70f5e 0x32c18f831918a1)) (q (w 0xf9c1f183ff01a6 0x1c8439188a7120e 0xdb42aa850f1876 0xb2c1828035062a) (w 0x2fbc24a84971a52 0xf1c1ef84c90916 0x10fc536455589f2 0x25f64be8c5b088a)))) (q (q (q (w 0x59c0a4802716e1 0x1d7c18281010936 0x25f406280d10eea 0x30ec2b4851b0a3a) (w 0xf7c21384f90b62 0x199418e84c507fa 0x1a3435a88a70d7a 0x211c4a287270d72)) (q (w 0x1f1c3d78555104a 0x1744421882f0fc6 0xf1c1e18819166e 0x9d42af84e48eeb) (w 0x2fe456c497d92fa 0x5941cc873f012a 0x254423a810102ce 0x25f406883e10ebe))) (q (q (w 0x24dc69d820f191e 0x1c9c3ba82af0596 0x217c4a286650d9a 0x131418e88470d7a) (w 0x17444218555104a 0x20bc1e38819166e 0x1f1c3d787910fc6 0x251c32d45558786)) (q (w 0x1dd61e3830518ce 0x19944a3cc5b0dfd 0xf9c51886b100c2 0x1c1a3bac3c70eea) (w 0xb4218845f06ee 0x163427c8a490342 0xeba218c5df10e6 0xd8c35286c90696)))))))) (q (q (q (q (q (q (q (w 0xd1419f817900da 0x229c34683e318d6 0xc1442386b50d72 0x209418e87750862) (w 0x15a45f784bf0992 0xb2c49b8873041e 0x20bc29b8599078e 0x11cc27c87910fc6)) (q (w 0x15545b682af0bbe 0x10c61e187c70f5e 0x29f22aac4c91609 0x15fc5544775991e) (w 0x217c61c497d8ad2 0x95a0bcc1790c8e 0x88605780a70442 0x292664785711a0d))) (q (q (w 0x1a6034815f1505 0x32fa536cc2513e5 0x323c6904aa98b1e 0x31f2582c5b10a0e) (w 0x1a4c6124b3788ce 0xbdc4bd838c96db 0x2c3c3ab438d878e 0x2fba4bdc50f0a22)) (q (w 0x33da5b8c5ab0ad2 0x337a5fcc0f500ba 0x2d6261cc26101e6 0x1ba43e786d309ee) (w 0xe145458bc71596 0xf1c16982e50bf2 0xac415b838d0b32 0x145c3bc8aca8f9f)))) (q (q (q (w 0xadc3e782e5070a 0xb4c168838d078e 0x2a2e02e81228f9f 0x7040e484c30359) (w 0xb4c31c8c2503ee 0x46c17782f10bf6 0xe7c33a864501ea 0x58c64e80c9019e)) (q (w 0x18820fbc23f0b32 0x494411839f95f2 0x10a40b1806f166a 0x2d6623983fd0eba) (w 0x14b46818467158d 0x129a563c58b161e 0xf9c18485af055e 0x199445386e318b6))) (q (q (w 0x211c35e86b50d72 0x2b1c41184c5063a 0x20ac3ef883f0b16 0x1bc56144a7878e) (w 0x32c42d54ac782c6 0x162c3ab88470d72 0xff42148763166a 0x34b2628c3a708e6)) (q (w 0x31961fe83df0996 0x199462d4c6788e6 0x111421f86bd0c3e 0x166449788470a26) (w 0xe9c563817d078e 0x2b1c14a8c50993b 0x129c26383a7047e 0x321a253c3c707be))))) (q (q (q (q (w 0x312449b4c51852a 0x211c1f08bdc9963 0xe9c1e3892f063a 0x33742338c7897bb) (w 0x340c44c893705c2 0x2f7441487830b16 0x129c62884c718ce 0x129e1658b2685c3)) (q (w 0x27aa44cc1631371 0x32c42d749b981a2 0x2c3c29789da964f 0x2332633c58b0ece) (w 0x83c11d851304be 0x24dc2a3853d04ea 0x199437e84ed055e 0x1af435c85ab0b5e))) (q (q (w 0x13045ee8445087e 0x319c3d3892f108e 0x1e743b387a9078e 0x1eb43d983a70b16) (w 0x109459a42e185c2 0x32c6230881698cf 0x282a65fc2e1107e 0x141c51781ed0a62)) (q (w 0x16cc2c6858f0a0a 0x1e6449b87990b5e 0xc5c5168540945f 0x2fbc4fd850f09da) (w 0x132c0ef81b91416 0x5dc05645418916 0xeac5ed8743145b 0x27ec298822b0732)))) (q (q (q (w 0x6e45058d0d0a82 0x10943b1806f145e 0x131c1fe8b350996 0x32fc170881d047e) (w 0x2c6c18a8b668a83 0x28be26581870012 0x14bc2c58d0313b6 0xf7c265848b15d6)) (q (w 0x2aa42d945418a82 0x1aaa4edc9370b5e 0x12c43d586ff0562 0x18ac11f806f17f2) (w 0x1af43328c5b0c8e 0x1ad445383e70612 0x27ac1e3831d07fe 0x276c10788370fd6))) (q (q (w 0x20fc2a088290f32 0x6a40e347ab9372 0x83c15786ff00c2 0x199462d89db0b5e) (w 0xc741ff86bd0c8e 0x1f543bf88131022 0x8fc23083c70b16 0x320a554ccb1098e)) (q (w 0x2aa42308cb1852a 0x150617085410f56 0xb843d5c4610f49 0x2b1a170c5410f66) (w 0x10a459a4541874e 0x32fe2768c729553 0xe9c34a8ac70ead 0x23325accb59098e)))))) (q (q (q (q (q (w 0x337e332838318b6 0x182438186f705a2 0x16bc27682af18e6 0x341e11f84c70b56) (w 0xf7c1e3829516b1 0x3486263869496b3 0x20425accc6516b1 0x131c6328d2d8d2a)) (q (w 0xf1c1708b59102e 0x34e64f389fa96b3 0x34e269dc1b919d5 0x16bc51789370372) (w 0x43c6744a2f9a06 0xb6c50582890a62 0x31c2674c4cb0372 0x331e0048183198e))) (q (q (w 0x1469cc31518e1 0x27ec298850512a6 0x77c0dc8a0b16e2 0x122c6638b7193b6) (w 0x34f61fe83df0996 0x191c4fd81a30961 0xf9c51886b1062e 0x254a69fc06f098e)) (q (w 0x350625b84b50376 0x324c4e44d438a66 0x2be432d4c938a0e 0xc242fd8c81128e) (w 0x33ec51880f501e6 0x131418e806f041e 0x1f7c411875d13b6 0x28c61e3878d1056)))) (q (q (q (w 0x33ee1e386950f05 0xffc639833507cd 0x198c42f86fd11ba 0x13b44a3865b0cc2) (w 0xf1c69185ab055e 0x198640f87d9098e 0x1cec3638b691555 0xcc40ad815f0262)) (q (w 0x68c112821f036e 0x19842b6858d0512 0x33dc078816b191e 0x11cc1e3869517f2) (w 0x131c0378cfb047e 0x207a330c20f03be 0x137c27087db1192 0x33ec33089da9193))) (q (q (w 0x1a543ab4661898e 0xf1c51884c70cc2 0xb845ac8d3d052a 0xff41ef8aa88cc3) (w 0x217c6018852928f 0x304c45586cd063e 0x1d5a455c0d1078e 0x28c61e38c871a42)) (q (w 0x3441708c65052a 0x122c5b84aa98cc2 0xff41ef87470996 0x2aa4633866101a2) (w 0xa540688a309553 0x198617086611552 0x276c674856d145d 0x28c61fe83df145f))))) (q (q (q (q (w 0x19844a387670b6a 0x319c632494785c2 0x130434a4947928e 0xf1c4a387a71553) (w 0xb8617086610f5a 0xc740d189fb1051 0x58c44c8331062e 0x32742a34661847e)) (q (w 0x211c35c86fd178a 0xe9c11f84c7078e 0x26b433089ea928f 0x173c2ee881d0b32) (w 0x31ac5e68bbc8cc3 0x2d661f08445087e 0x1c0448586d508ea 0x2da61d384c70df6))) (q (q (w 0x19862e789b90cc1 0xe6c07982d512b5 0x34045fc8bc7024a 0xf1c0378163158e) (w 0x256e14a875c85ab 0x20ac3ef881705aa 0x26e617085dd18a2 0x1bdc16882d319bd)) (q (w 0x25ec5e289f30e06 0x2b1c11f84c70eb2 0x111421f8295074e 0x2a0a1c6c38d1152) (w 0x62c0168031165a 0x2c2424c8c710b52 0x131c0378d3f060a 0x2cb624584cb047e)))) (q (q (q (w 0x22241c18b4b19a1 0xf1c37c86f7114e 0x16c3c486b096e3 0xc140c580af07ce) (w 0x2fbc69481730102 0x13b439c8b09092e 0x2d5c29f8b510732 0x131c2cc83c716e2)) (q (w 0x132c40987d5047e 0x2d2c46647898916 0x22241c18c5b060e 0xb4416986650f3e) (w 0x27cc38186f90dee 0x27ce11f84c70a8a 0x12da3c4c38d0f11 0x143c25a896b92d6))) (q (q (w 0x122c59687550f12 0x19841c683fd0996 0xe3469683c70bba 0x131c33085dd078e) (w 0x1a1c0c68178871b 0x145c30f834f0d22 0x151c222843f16b2 0xf1c5b488ab16ae)) (q (w 0x5f411f84c70b32 0x1f6a0bcc3a701a2 0x131c0bc8a6b118e 0x145c5074179847e) (w 0x32c21c1c39d0706 0x17744dc838d02f2 0x31c21c6c2e10cc2 0x8cc640461f860a))))))) (q (q (q (q (q (q (w 0x1e2614a87488cc3 0x1ecc2ee87a50c02 0xb843d487ad0b9e 0x3443c442e1871a) (w 0xb861c682e10c03 0x14bc2e7876b1911 0x32fc447438d961e 0x131c1ff86b90dfa)) (q (w 0x1f6e2cc8713074e 0x1f143ed838d0f95 0x11843de438d878e 0xb843cd87cb071a) (w 0x2b1c479438d8862 0x1dca3edc7c5074e 0x1dce00d8c5512de 0xffc429831f0165))) (q (q (w 0x1bdc323885f18aa 0x2c3c2878bc50e06 0x1ed43e087db03ee 0x1f142638ce7047e) (w 0x1dac51847db878e 0x1f6c3de85dd0b6a 0x2d5a3edc2e10f36 0x1a543df48ab9836)) (q (w 0x1e6c263838d0fb6 0x10c41e382e10f8a 0xe362978a0a85c3 0x2d5a3edc5131809) (w 0x20c1bb48f38942 0x283e0b284ea9373 0x1dd2518c18d04e5 0x122c64989db1492)))) (q (q (q (w 0x323c53e8a9e8eeb 0x2cb6692895694fb 0x18f442f88c110a5 0x404096805b0392) (w 0x1d7c06880c5078e 0x30c42d8485381a2 0xabc42188c18b16 0x6845004b5985c2)) (q (w 0x254c12e80051642 0x16a4155838f0512 0x14bc0dc89d3097a 0x2304165893705b2) (w 0x1f1c245879107fa 0xb8442182e1078e 0x174c6214a0196b2 0x251c41d4b599032))) (q (q (w 0x210c5008b59104a 0xb843e387af0862 0x10fc6848636928f 0xe0c45487cf088a) (w 0xa6a31bc2b1056e 0x2dc429f47cf85c2 0x6e44f384bd0a1e 0x16c458284ed0a0a)) (q (w 0xa22500c48b0b32 0x5140acc1bb02b2 0x29f468d80891766 0x1e4422f87070a0a) (w 0x2f5a53ec10102d6 0x2160448205010a 0x28042b6858d14f9 0x206415787910f9e))))) (q (q (q (q (w 0x8fc26389470c6e 0x20bc3f184311076 0x18de17087c70f5e 0x306060843b07b9) (w 0x18dc21dc6951049 0x251c3d784c7078e 0x18de21882e11076 0x341c080856d1a75)) (q (w 0x10fc3af89db0a32 0xb542f489f3088a 0x20bc23983a71152 0x20ec2da87910fc6) (w 0xc5c5208b4a85ab 0x222446e83ff19a2 0x9d432d866310be 0x24dc0dc8d3b04ba))) (q (q (w 0x16641e381011402 0x9d234ac48b0706 0x19bc44488d3137e 0x522454c2e90cda) (w 0x6ec2d280851766 0xa244ed893703da 0x1a542b6858f1a76 0x5d445482cf0202)) (q (w 0x1f8c41783df0f9e 0x20ec263823f0f22 0x18dc16a88190916 0x10c43e387af128e) (w 0x30415642d585c2 0x10ea156c26b127e 0x131c1e3894705aa 0x10c4170883b0f5e)))) (q (q (q (w 0x10ee23f85ae85ab 0x276c0f685a50109 0x216245856d1a76 0x22c31bc0710fc9) (w 0x141c2828027025a 0x4c404285b10876 0x50c0a487910202 0x5cc12c402782ea)) (q (w 0x109c028812d045a 0x174c155895317b6 0x6e44e9852b071e 0xb0c49b82d90a5e) (w 0xf7c24588c10596 0x1d7c062879107fa 0x1f1c16a884301a2 0x2f72045c2e10862))) (q (q (w 0x209441d8b59098e 0x1ebc21888430116 0x9a045c2e105aa 0x5d41ef81430266) (w 0x17ec1d58a6c804f 0xbf405580370e7e 0x8ac11183730622 0x63425e849b0a1e)) (q (w 0x4b44298bdb0316 0x1414681848108fe 0xff422b845f0e0e 0x6e464884c7047e) (w 0x1e440bc881902ea 0x34ec136856d018a 0x32c068875f0202 0x88e41787e301a6)))))) (q (q (q (q (q (w 0x26c04c822b17bd 0x9c11189368137 0x5e440c80c50f22 0x1ebc41d80d10ebe) (w 0x1f1c16a808b0862 0x87c0e6402785c2 0x88e17c876e839b 0x14a2161c4c71449)) (q (w 0x1374526443b8ba2 0x1a5617b8bca8a53 0x26a3b7c4df0fb5 0x149c197409b844a) (w 0xcbe2608c1e844b 0x9323b2c4d10ec9 0x89c112424d82d2 0x1f3e49b8b04844b))) (q (q (w 0x27f23edc1891921 0xa3c170485389ba 0x23060ce8c8e85c3 0x251e26384c51045) (w 0x34524f9c29305c1 0x24dc2d785b30b1e 0x163c65a81ec93fb 0x492500c7cf0ad2)) (q (w 0x1c2a512c15f00d6 0x15b414446a98d52 0x293622b8cbc9483 0x29042d88a6d8a0a) (w 0xabc50081af05b6 0x306440c4a018f22 0x20bc3af82d50f8e 0x153c6264a7d93e6)))) (q (q (q (w 0x5fc59082750b0e 0x28041448c3904ba 0x254c6478037021e 0x2eec2458391196a) (w 0xff424f81b31712 0x12fc3c887e3078e 0x1184421882f039e 0x177c63d417f93e6)) (q (w 0x5fc41284c11076 0x1f1c1fe83df14fa 0x20bc3af82d5039e 0x5fe16a829113e6) (w 0x34d464782ad03d9 0x122c69d8ba5123e 0xb5641284c904ca 0x494310885f108e))) (q (q (w 0xf1c1ef83fd00de 0x27cc0b1817f0f22 0x153c2a0883a8a9f 0x1d7c0b189d701e2) (w 0x5fa2a7c9f31032 0xa2c0bf4a7d851a 0x27cc53e854f0f5e 0x29f64e387ae8a9f)) (q (w 0x100442380f105a9 0x1e441e383df07fa 0x153c556817e85ab 0x68c467454f93e6) (w 0xcc40788675119f 0x29f411f89d70c52 0x5fc132828b0f5e 0x27cc3af854f1076))))) (q (q (q (q (w 0x39c0ac87e493af 0x21409f8149028a 0x3c469d87cf0b1e 0xf1c5548cf7104a) (w 0x153c41d82650f22 0x1bc0ae83df1086 0x275c164828b0f5e 0xa344f9875f02fe)) (q (w 0x153c41d408582fe 0x2b1c3af415993e6 0x5fc4f983a7051a 0x1ebc0428b5902b2) (w 0xb04133454f93e6 0x122c4e48ba91a16 0x12fc26088250332 0xf7c0ac854f039e))) (q (q (w 0x5fc4f98791105e 0x234c68f4085810a 0x5fe0c8827682b3 0x18fc31e888902b1) (w 0x73e59682ea82b3 0x1de2133ca930381 0x11e423b88210736 0x217c31586cd0246)) (q (w 0x20ec03782d50d7a 0x3440b187c703ee 0x20bc042875f019e 0x20ea0fbc7af0fc6) (w 0x2143e3843102f2 0x210c0fb828d0f5e 0x22a0bcc2e11032 0x5e40fbc5b5051e)))) (q (q (q (w 0xa2415584bc85ab 0xab40f681b90a5e 0x25c22a7c2d90916 0x2dac0d1806f063a) (w 0x9942a788251956 0x1e442c583df07fa 0x67c3a2883b0592 0x1d7c1648a5f033a)) (q (w 0x16d40458085018a 0xb5616a87af02f2 0xb522a7c0750259 0x5e42da808b051a) (w 0x132c2968aea85ab 0x7dc40c452d8916 0x16ca0bcc17905aa 0x10c20fbc2c914da))) (q (q (w 0x209216ac17916c2 0x22c01384319552 0xb8416a883b078e 0xb840bc81f7004f) (w 0x32ac69d84308117 0x50c09981ed04ca 0x297c0ce819f02d6 0x21406283c70592)) (q (w 0x20ec2e988430f22 0xb840bc808b0bbe 0x22e1458027804e 0x5e611d82330709) (w 0x3443af8291004d 0x1f1a013c9f3010a 0x9e4f980270116 0xc52042c2e510fd)))))))))) (q (q (q (q (w 0x2e0c2aa408b86da 0x326416c41f78916 0x1cca145c5d10912 0x16f2145c28b0312) (w 0x15c42878289059e 0xc5c07884b90976 0x217c44483ff0802 0xb86087869e85ab)) (q (w 0x6243cc8523096d 0x15a42d74431830a 0x16b428083a48913 0x16dc53b89028b5b) (w 0x1ca45c28a6b10ae 0x1a7e17c855d0db2 0x1fc4399cd191a2d 0x21e643c811e8e8b))) (q (q (w 0x3cc43c487f81e2 0xf5432e4879879e 0x240e61282ea8cbb 0x20ec3fc87dd102d) (w 0x1e843ee87a493af 0x24dc1e049f38f5e 0x29b62e7877f1892 0x16f45c2839b16d9)) (q (w 0x18844448b4b158e 0x1bc092862b0db2 0xe344ed4a7782c6 0x316c53b89ad107e) (w 0x1bc092862311a6 0x16643ef882b0f1a 0x2c3c28781630996 0x226467c833094ef)))) (q (q (q (w 0x29dc53ec23f02c6 0xc5c5594a778786 0x1a344fd8499155b 0x2a0c31381a30316) (w 0x132c24581250662 0x28ba559c4c700de 0x1fc466385dd08c2 0x33a2517c4cb0916)) (q (w 0x132c4ed87750506 0x12dc4e48a168507 0x72407881a30316 0x188c31f81210962) (w 0x131c03784cb0916 0x1bc0ac81c88eeb 0x323c6508d0e82b3 0x62c4e487f7160b))) (w 0xff415782e502b2 0x1dfc0ae84cb0916 0x159903a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25389877416324768745963524),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(19,16979255381),(39,113260906021007),(41,972895731106242695),(44,7305658333200229924999),(52,31433842382078812268691473),(66,11363748326797423681556),(69,116562259910788),(77,1040455773099253903),(78,1144052860663316666),(89,108099036849946628),(90,155035032051733),(92,12544200348019135275027),(94,7342691439533838475398),(96,117661972979867),(107,886453928013460644046087454743),(124,3173137230899041058820),(125,84122774044758),(127,3121521),(133,136353871487108),(151,9187550532977523703905),(159,846776246486589580),(167,10134651020),(169,4612122917624860639254),(172,7095851326898050259713098056644511167218011219251602551804691782415097876),(188,1842034377115516977),(189,633902075796053850299794063534),(190,548888),(191,11363433067675876753413),(192,7674633757517434462344),(201,1315075283132653572),(202,1315079681447600132),(208,810742502202318980),(213,32038674249289998237229062),(214,1324114368627269638),(222,1035923583082487942),(229,1121523314164293758),(230,126455716831369),(231,4685752250888028946452),(235,1153045214162182304),(238,4649056922773817245740),(242,1040433780048076967),(246,102266259734690),(251,72846488539946318512423080),(268,13577312602188096593959),(272,594274089346039146732810502280),(273,32039670540121858879045636),(274,72846599139315178533879943),(294,95119098388615),(300,131953274978448),(301,131956429430928),(305,19949416080169151068422148),(307,1000345016164209719624771862536),(312,11806154924345126027285),(321,42540448223629559823360548350052286624),(325,1148557009375518889),(336,9445872513896787853474),(340,124258908332187),(341,1630359),(342,75566202618122521378521275),(353,1477242804748230673),(362,124830151204883445431590994),(364,140200551743650),(368,1143997328278978686),(374,1724912746170286112),(377,80273342496835),(381,138554573168781),(382,887298196832829572),(383,896305396087570564),(384,950348591616016516),(385,124804368744580),(389,1459212463857246212),(394,116561924366468),(403,12027736550504854511622),(407,572024230469492823),(408,34153925476212827893211156),(409,8486475169637499846790),(413,37782732329133344192692262),(421,1567320846489067599),(423,15053020595190753755202),(425,923326993851793540),(427,932334193106534532),(429,986377388634980484),(430,119860593524899),(448,115465033918169381509677135),(449,4685981958660562739248),(450,1842030525603495980),(451,15680227902597896912910),(452,117661771554950),(454,140203303690415),(463,154488296628306),(466,75566386968450975256559766),(478,594278926303732227210487120008),(480,140204713124028),(481,1139547611097104552),(494,981902380739747986),(518,10920940892388331929625),(520,14020088513050473570349),(522,123709488275652),(536,1085495069048594558),(537,15385147558010829815834),(541,1148557009375174818),(551,11363937490076401287193),(580,140754468757692),(595,140204713124013),(600,10920981424784978264089),(626,1720444884832018511),(627,25389988159855548839403526),(628,7342619381939397869702),(629,436893148346974240),(634,1639371844329504812),(635,1639378441399410732),(645,103364831641747),(646,1135039063399170220),(656,13503521126143398363182),(660,309519165997544756919495245870),(661,631419243840446821342454792354),(662,140204444541135),(665,1144046262788145326),(666,1144045712428351662),(669,8195039380925048233427537897537589),(672,508960086958481428),(679,65287897906426778783719557),(682,132506990731428),(691,1860053722890649650),(713,1148555905367113890),(715,1144046262788087982),(726,5192923331761462127942326671392918),(735,945894393560854487196821405758),(737,13208364209916567248966),(758,1751936540138848260),(759,3481897),(760,1769950938648330244),(761,1139534965237235890),(762,7674638263316085088398),(763,15385147558008749203476),(764,1751958533056086060),(765,1823994134176776196),(766,1842008532686258180),(767,7748447747163028619411),(768,9187235200177556226069),(769,3579060207452397240342),(770,27808430103891370167140360),(771,4612100396326377136148),(772,34156139369251541321482288),(773,1481701871268839432),(776,3318031),(778,3481873),(779,3547409),(781,16644759756),(783,76473118397787979639717957),(786,72845455256526777146785932),(788,3514649),(789,3547417),(790,14497259653),(791,3318043),(792,3252517),(794,3350821),(795,9150274191577006022788),(797,3350823),(800,117112082825237),(801,257506036793998641153001570312),(803,3547433),(804,1769972931565568044),(805,14352044320389790793794),(806,137454121820307),(807,14499618272979467206722),(808,1819512527466643500),(809,140754468946101),(812,2515298597341762042045660530327618),(814,959364587232329875),(815,1787965337157812228),(816,14905478176593420918833),(818,3547445),(819,3187007),(820,31434358922440823179313160),(821,80273342496875),(827,3547457),(828,3252549),(830,3285317),(831,3318085),(832,3318087),(834,3318109),(837,3023177),(838,3481929),(839,12101573076290661130248),(841,14942340130748496445506),(842,262474421489161483201370275844),(843,14610298737421724516418),(844,756685010740740136),(845,954843394345042004),(846,1134987379439861884),(847,1069618581469871414994426028064),(848,1080944183911415920),(849,2271892347914856037619194541916176),(852,103371717906756765747961938),(853,2150190453584585897409895756611588),(855,1783483730447679532),(857,2810153),(859,188574768013374),(861,188574767988846),(863,436899745551056928),(864,963850593599782998),(867,1035908187637710950),(869,684627416702812184),(874,3514721),(875,1008886589873487968),(877,810728206269186100),(878,2941225),(880,3449191),(881,3481959),(889,51177427936563469212387987540404125700),(894,3481969),(895,51177427936563469212387987541813526534),(898,8302007694811517321352),(899,136354073264332),(900,1080947483116970008),(901,1044962122311188649),(902,9445818464106941522125),(904,1745043),(905,1035926876180766772),(910,14295416979),(911,6936846554941240811728777253167108),(918,8855473082259450224692),(921,633901773564580931693899858082),(930,42540427911504256961989674510232322132),(934,1013422626436186257),(935,1585329197751697433),(941,33853944816841031409844268),(946,77380587593332081292550306),(948,1035946675980648595),(950,9445872508951669842082),(951,279808000370424893023302664236),(953,279805884528780543951089344517),(954,2550262668478542079352573708928980075824091797767537762324),(956,123314344747336099095494722),(958,136903627808789),(960,981897982156251301),(962,1148554810352263394),(964,136900472274968),(965,83572547723273),(967,89464348038143194538647559),(969,1535760461839237140),(971,139104932995260),(975,15384967400829514850324),(981,140199007617064),(987,9445872479810987868322),(993,210015244632123),(999,139104999555234),(1001,1130522268155822230),(1003,1441214007192395808),(1005,9335074909682649972884),(1006,1139547610493493461),(1008,7933045805483725848723),(1010,136349240836228),(1012,14429888659),(1014,139104932995240),(1019,1044959372659425413),(1027,12101532530699741241369),(1034,14647106653327127003140),(1040,15089828501747556081668),(1046,1711436585125765173),(1048,10330568516986596392967),(1050,117661570228375),(1052,11843278092225183096840),(1059,188023401275474),(1060,1540287703248683087),(1061,13023869716791220797448),(1062,2892057),(1063,154487894016032),(1064,210015244755006),(1065,56494725401866776300593043830074408966),(1066,114860497212369227316109380),(1067,210015244410942),(1068,154487222747158),(1069,3210048738393241862152),(1070,11363577188362316300313),(1071,3383639),(1072,2810185),(1073,3800421129737895854088),(1074,3416445),(1075,4612194978516762591264),(1076,4612235516962065219661),(1077,4686036004055785578528),(1078,77380439978837199902269574),(1079,1071984270166614182),(1080,14093884496544566927422),(1081,140754468946161),(1082,140754468872411),(1083,2810137),(1084,391830761445163027),(1085,123708749807668),(1086,188022327238678),(1087,5571308568509990248468),(1088,138003206545556),(1089,9445872513348710080660),(1090,140204713017569),(1091,1531274456680013844),(1092,3383679),(1093,3137917),(1094,140204713124076),(1095,1062948476562669620),(1096,1067469668241768532),(1097,3579060210198156328980),(1098,209460992016416),(1099,2271904730338006202848682145497134),(1100,4169401048307872243732),(1101,3579082729299630096406),(1102,3137889),(1103,210562986934304),(1104,1148557009912398040),(1105,3121461),(1106,197369250111570),(1107,3416405),(1108,4685752250888029077524),(1109,34156213156227836696403993),(1110,2892097),(1111,176478126473248),(1112,1445688469291941924),(1113,3449173),(1114,14094852773213029195798),(1115,237501021814816),(1116,12618469267208731410519),(1117,1148557009912430780),(1118,3137857),(1119,140204712927420),(1120,105015508508834),(1121,855768601864618126),(1122,115464148397858562643484718),(1123,3137905),(1124,8486011239495138730032),(1125,140754468872380),(1126,262470492037476332793191841836),(1127,11806717930374378610720),(1128,31434285135464528206888968),(1129,3416373),(1130,1153060609002676412),(1131,1153060606586691772),(1132,29319845709414273399390228),(1133,117111143162004),(1134,3514709),(1135,972895730301034646),(1136,3383655),(1137,210015244476478),(1138,1445673074249875464),(1139,1585320401255964704),(1140,1715904446934171668),(1141,37783433282875301464260644),(1142,37783433282875301464145940),(1143,127558517137613),(1144,8855482114753982767310),(1145,911158024905830677678376951847),(1146,136903425425432),(1147,11843025890646184722440),(1148,2531625),(1149,2629929),(1150,1144037465017401499),(1151,628941247698974383220416757902),(1152,1017933926403367090),(1153,122113314269300151577575456),(1154,1589788262325714952),(1155,3449175),(1156,210562315862086),(1157,3449161),(1158,3837359660480470450184),(1159,31435650392705809076453384),(1160,3837359660480604667912),(1161,12101532525202183102489),(1162,1540287703248216083),(1163,1148554258851414220),(1164,1080995314088083621),(1165,756695457309204614),(1166,9298240004618700030148),(1167,1139514621721690274),(1168,3449129),(1169,1711437685778513980),(1170,1878069772278267964),(1171,1589839396126556220),(1172,37783433305410893599178784),(1173,76171182117836391251017861),(1174,11990861078954968186946),(1175,4169428084752466501714),(1176,2793801),(1177,1139538264241840292),(1178,7674768860557446594696),(1179,139100905914530),(1180,1387199398496583700),(1181,4686022487209253781536),(1182,136897586765848),(1183,137454121795771),(1184,235851754471504),(1185,3121495),(1186,3514711),(1187,131956831232041),(1188,4686035998007800537158),(1189,193521630584864),(1190,37782916796576829731733536),(1191,2515281262251981731508037960171586),(1192,3579082729299630407712),(1193,117661570228358),(1194,2287666510258040504352),(1195,2287666510258040471572),(1196,1585329197751697440),(1197,136905304703000),(1198,4612235510914415558688),(1199,1153058409375523029),(1200,4612235516959716245536),(1201,4612235516959112167456),(1202,1711436586065731629),(1203,14362927238),(1204,792359005287501339999246712864),(1205,8781695141208057888967),(1206,3514697),(1207,2695465),(1208,4169401048307872350216),(1209,1445708812874547232),(1210,1071983720074371111),(1211,118761551200403),(1212,127556503052325),(1213,75261240653228356362051608),(1214,115461677160245954446614625),(1215,563000536660877337),(1216,54407860551667615931891737),(1217,7748752081750438496603893685411872),(1218,3579082699059235029000),(1219,75868175800576053846638739),(1220,139654687866932),(1221,136900472373288),(1222,120409141018772),(1223,1017933926738911410),(1224,1135011022027194523),(1225,1441184868859117585),(1226,38388006967749042185756720),(1227,14020088513049064480837),(1228,277331515939624790701357154348),(1229,1639371844329504829),(1230,12101573072442370629640),(1231,12101573072442370629657),(1232,11363577184513824161817),(1233,103915996954786),(1234,15385147558010427047996),(1235,8855193813449732988937),(1236,13023910283276955811888),(1237,1589827848435712068),(1238,1157562001888608368),(1239,26296719305453682473222161),(1240,1265544484197007380),(1241,137451705696443),(1242,137454121795751),(1243,15384967400829044949012),(1244,1062963875027648657),(1245,8707709976289488437393),(1246,29319845686869884097691656),(1247,210015244238899),(1248,1481731012152557588),(1249,4169401048307872301064),(1250,6493974575108024533128),(1251,1261030437799796756),(1252,1139538264241578148),(1253,4685981958110806417416),(1254,102767254974397362526109716),(1255,37783433377477281918033952),(1256,1265559329550417942),(1257,1153061709319880894),(1258,188022327517254),(1259,9335133492758467838036),(1260,563003285439946777),(1261,140754468323490),(1262,3449113),(1263,2629913),(1264,226506979418144),(1265,1261037034869563397),(1266,10330415389651463372805),(1267,15101165767),(1268,127558517104804),(1269,139654687866904),(1270,1337626268631859208),(1271,118761551200325),(1272,1720444884832100455),(1273,9335097428776002945064),(1274,38388006967750141697196080),(1275,314473646385444449813093171270),(1276,127558852591782),(1277,136904701427878),(1278,1153060609002422434),(1279,1116992224464355462),(1280,76473708720644675188473917),(1281,314470321470415540720478142508),(1282,846771848775729300),(1283,9445881522744169005080),(1284,1860043827621584934),(1285,130857454854319),(1286,132506654728337),(1287,436893148346974225),(1288,13208422760010325221446),(1289,945889561695021247654955507734),(1290,1044962122310926407),(1291,345768261881412394424243233618915667214486),(1292,9334836222201068519572),(1293,13208364209916567371863),(1294,1720444885033427047),(1295,1080981565830127687),(1296,1044962122310688903),(1297,12101951378660031537177),(1298,153933305774097),(1299,1017921279804940452),(1300,12101532530699741241361),(1301,572017629976723488),(1302,8301971678658546483336),(1303,42041886280970315965745063569367236692),(1304,11363464594523139973161),(1305,111225861386506744800010288),(1306,131951059410985),(1307,1017928977191755954),(1308,1080961229026295973),(1309,8855121781692070961176),(1310,38387453524891685070815270),(1311,130857454854342),(1312,138001461330070),(1313,1153060609606885573),(1314,1720444885033402430),(1315,138004548583588),(1316,42207694957195132043991038613238579350),(1317,13208440776058102145091),(1318,16644841676),(1319,1657386792460812368),(1320,1261030437799796758),(1321,12987070831176964505632),(1322,208924121587772),(1323,118761551708181),(1324,1711436584052031547),(1325,14094753694022032130095),(1326,532378596029967657688230993928),(1327,103366241058964),(1328,14020966716625668907040),(1329,208915598639163),(1330,10330559509787811454981),(1331,1148557008368713906),(1332,139654084812974),(1333,25636626539),(1334,9408979025202297700448),(1335,118211795779732),(1336,175934544527392),(1337,12101532530699875459097),(1338,1540278906819649555),(1339,42041886258671979756789693533267370004),(1340,1441221708136013856),(1341,108312969494662),(1342,75264155175732806896787476),(1343,118211795386437),(1344,257506036793989630105254789128),(1345,257506036793989633953746812936),(1346,115465402853036562720612384),(1347,118211795779765),(1348,118210252128422),(1349,10330361346455935041543),(1350,8892262985418631422092),(1351,1139515171947372722),(1352,1711436584052285500),(1353,1819512527466668073),(1354,1085495069049110703),(1355,981902380337037398),(1356,108202698242201285109817351),(1357,1072113504565287500310502473736),(1358,508939744919584785),(1359,1139540459775164578),(1360,13245230641827243393032),(1361,227057674960958),(1362,140754603188397),(1363,210022760964218),(1364,572019281995948114),(1365,7674638256168252850309),(1366,1477290092405784584),(1367,1085481319381696648),(1368,1540287703248683030),(1369,616563959199382477717211652116),(1370,4686035998008135876640),(1371,7859209291242790887558),(1372,118211728097364),(1373,136903627808916),(1374,436899745416740896),(1375,1585335794821406752),(1376,154487893917728),(1377,3579028655863706583048),(1378,72845455265533976401526924),(1379,436893147071717396),(1380,15385147574503235821645),(1381,3579082728200118468628),(1382,1715941285204705342),(1383,4686022494356415152160),(1384,210015244755054),(1385,923341288442593425),(1386,1153061709319905485),(1387,7674638264415596716172),(1388,8892267488468502978700),(1389,6493974569610130817159),(1390,1148554810352271576),(1391,1144046262788169902),(1392,959370086871089316),(1393,886471457437845056170932953120),(1394,572019281995890755),(1395,1117012568382750917),(1396,1441184869127495697),(1397,9408961004756541432034),(1398,1711436586065690677),(1399,1139548160853377249),(1400,4665489063924366846413394807013524),(1401,38388006873161903863463958),(1402,1724948484660625468),(1403,4612122918174348247072),(1404,227056064061522),(1405,732948758678933967724783665156),(1406,1612350795918622799),(1407,1720444884228038718),(1408,279807698175895011507852148768),(1409,1085495068713197741),(1410,1575595504487647196851149002826120417416593376757268119648),(1411,4686036001307006525525),(1412,136905037242564),(1413,972895731307823254),(1414,136904701427847),(1415,136905171460193),(1416,1720444884227874895),(1417,33249297426094277419122710),(1418,12654934865557425012774),(1419,118761551708229),(1420,61147003104704681136571173945312116802),(1421,137454457340082),(1422,38387896287281850679427104),(1423,136904700715105),(1425,1067452079008948356),(1426,1950091627557437460),(1427,9445881522749269926050),(1428,238048294338592),(1429,972895731106570390),(1431,1139548161390158012),(1432,117661570228367),(1433,1148554809748234456),(1434,140754200355032),(1435,1148531168368721960),(1436,1121528813937500375),(1437,1139543212446990500),(1438,8560307180278941778052),(1439,8744680027829260558468),(1440,1711436586065559597),(1441,1062977070576410805),(1442,1261025489527685137),(1443,118761551708313),(1444,14430150809),(1446,127006747730084),(1447,9445872495206566863053),(1448,1657386792662138897),(1449,1135039063399170237),(1450,2695489),(1451,13577312605488242360361),(1453,11363577188362718978073),(1454,4685968444012920029216),(1455,8892253978219376681096),(1456,139104395993269),(1457,140754200436952),(1458,8560307171481238175876),(1459,8560239617486827618436),(1461,140199679279254),(1463,17114833137),(1465,1139510223473770644),(1466,11806479210458009477145),(1467,87970863480893),(1468,1144046262788145329),(1469,124808865546388),(1470,9408924972660920205478),(1471,1153058409375604949),(1472,887308094182588581),(1474,193520556679200),(1475,1711436585126035509),(1476,15503769769),(1477,4686036005155297206304),(1478,2150175605558518084890695901233196),(1479,15385147560759206117436),(1480,981897982155882520),(1481,959366236768223379),(1482,9445881522748464136354),(1483,1017926228882333860),(1484,15385147558008279416877),(1485,1139547611097530584),(1486,34155991763780351859884040),(1487,1711437685778513973),(1488,10330361346455935025169),(1489,119311306506264),(1490,1139538264241643693),(1491,1080990362929848399),(1492,1044959372592316565),(1493,9187559531922454118424),(1494,193520556802065),(1495,131406002446470),(1496,8560329705974331129990),(1497,136349710721158),(1498,12876304794493026664514),(1499,70126220951341720818466950),(1500,13208337187768711299079),(1501,15973802153),(1503,5152328797761643523430703074508974),(1504,136355548766289),(1505,51177002013391246151768800441105793030),(1506,13577312605488242499632),(1508,1008926177124515936),(1511,140754468831411),(1512,130303739035796),(1513,262472305979671137239970709570),(1514,6247145584145743035067464222392326),(1515,8707881132868618190980),(1516,1071983720075411495),(1517,117661570228361),(1520,38388006967746290587762736),(1521,129757539246117),(1522,10330559516384411435016),(1523,1544748417559986184),(1524,202864056467488),(1525,1337602078235050020),(1526,116561924366485),(1527,8707908162161353261224),(1528,9187491977934352736390),(1529,1842030525804879918),(1530,1860056472005304382),(1531,2150190453584401461496005454520324),(1533,1441205211233648665),(1534,1711436585126027349),(1535,1387207095547764772),(1536,10920940892388331913241),(1539,59485062437019034444379781391863300100),(1540,21104030009139818081447655068085469228),(1541,851279296895164548),(1542,136349105791001),(1543,13209409048328719360087),(1544,4686036005155767115863),(1546,15384967400829514850329),(1547,972894631594852505),(1550,14130701413602044952663),(1552,12986944723789992796192),(1553,74961665921339463050657940),(1554,1819524075560099884),(1555,11363464594523140005933),(1556,13208422760010325221414),(1557,15237582624166152822822),(1558,119989023840511190087385094),(1559,8296352310013454361379438493581316),(1561,108203546882508916916019270),(1562,1216014784571498502),(1563,89464347790445215033270289),(1565,14094452012774811754606),(1566,1711436585125773371),(1567,1720513054888566887),(1568,10920981455571303841800),(1570,13577312604388730732561),(1571,208915598762037),(1573,208915598770235),(1575,124807321796758),(1577,1044962122311188615),(1579,7305658334849832984711),(1580,227056332455986),(1581,1387137825308483604),(1582,123315119627687931564097602),(1583,89464532510089730620424200),(1584,108099036648620036),(1585,119688268305299409180672066),(1588,98967322140813),(1589,12101532534548031938567),(1590,12101532540045590077457),(1591,132506990731460),(1592,76473118397796776538341508),(1593,13577312604388730732585),(1594,981897982156111924),(1595,1135026966690889852),(1596,1035947774888738918),(1598,981897982156013608),(1599,114859316620739711664037924),(1600,1819512527668027438),(1601,8264952076524132671509),(1602,1139543212446744740),(1603,8855247886883912065045),(1605,1085469776657326242),(1606,9334836216703376064657),(1607,12819202210),(1609,1153060608398868653),(1610,1657456062096015377),(1611,382835106928304134),(1613,111225344837137533896097839),(1615,619027450555899340452879679642),(1616,123155436830816),(1617,15089819494548301324294),(1618,72846340961457692071968918),(1619,13577375657532561621039),(1620,1482915),(1621,16644235396),(1622,75264155684703894810968198),(1623,122406949266701350246432772),(1624,9187487453986377342997),(1625,945861452287701431454964391988),(1626,1139538264241578153),(1627,1384500),(1628,8892375605650314879142),(1629,1117016417277452433),(1631,13577871053491303743529),(1632,1148557009174143166),(1633,1044959372592316548),(1634,3023169),(1636,842272648067317908),(1637,815249400700108948),(1638,17114792140),(1639,76171182117836391183908996),(1641,1914087021606387720),(1642,140204377383116),(1643,2150158273491163044391430960373764),(1644,188023401275477),(1645,103374521163246356008189972),(1646,1153061709319626942),(1648,138548599619708),(1649,2535563671855448907461402672087084),(1650,8892344070006422151300),(1653,97868280283286),(1654,9445818456959042035872),(1655,15680241429891131383856),(1656,120407261872268),(1657,9335178537557949006012),(1658,93098061247583763556368388),(1660,136904700387367),(1662,32039855016569794759639046),(1663,9187523510829667180641),(1664,3210116303933598277654),(1665,140754468946125),(1666,77380144830941916288377008),(1669,631419546256495266526410383522),(1670,127558852419759),(1672,136354877808745),(1673,8892407130847169839230),(1675,77380587593332633263112354),(1678,9445818463007429484711),(1683,633898146602654644319360024744),(1684,8707908162161353302184),(1685,1121519467081941204),(1687,945824577910272768729101647916),(1688,5050916748534422440199289138298977),(1689,136904633532440),(1690,76473819441645366543745186),(1691,972865490711117960),(1692,626467785914823264191076696196),(1693,127005539819670),(1696,8781695141208057888974),(1697,628946084066479763373568934062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610774,get4 s2610774 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610774 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27243fb85a91609 0x56413c818b092e 0x1dfc141877511a6 0x57426384cb0916) (w 0x9c11f8ab3145e 0x28bc3ee8a6d07fa 0xff453b83c313ae 0x24fa0acc4cb004e)) (q (w 0x56414d45a987a6 0x17ec640827482b3 0x3d4032855f05a6 0x47c09285b70b7a) (w 0x1b3431586651112 0x1ecc23c88790db2 0x1dd60b187a90f3a 0x14140f685a918f9))) (q (q (w 0x14b42e785ab1926 0xe9c3ba858b071a 0x4bc1e1850f0f5a 0x1d9c3d084cb13e6) (w 0x122c01381590f5e 0x1ef453e87c482b3 0x1e6c26587dd0786 0x9c0ac87c70f72)) (q (w 0x1f3c0ef8a1682b3 0x1d8c45a897d01e2 0x2c3c287874707fa 0x1d4426587dd0eaa) (w 0x173c50345a9804e 0x11e40ae85a9071a 0x1c0442f88890daa 0xe9c28785450dee)))) (q (q (q (w 0x1d74587823f098e 0x132c3ee83c30eaa 0x5643af87490ea2 0x26a423c4159804e) (w 0x1dd606e89768b53 0x2b0a426c84d023d 0xfea43cc06f074e 0xc4c3fb88b58062)) (q (w 0x2416037890492ef 0xffa4c1c98308f1 0x7b217cc2f705f2 0x198417749a98372) (w 0x276a330cc2505d6 0xe2c05649f38372 0xc3424d438b812e 0xa4c3fd4a078a0a))) (q (q (w 0x1b544a54a17804e 0x16ec28087271076 0x1e444218163191e 0x3c452082cf0526) (w 0x29b62c5857f0366 0x188442f88891425 0xa4c4218163023e 0x16cc2d7858b14da)) (q (w 0x17a2509c1b30912 0x62c27c8a07199a 0x9742b885b104ee 0x24e2536c2891482) (w 0x224354820d0aca 0xe443918707120e 0x163438584b70b76 0x322c2d885690afe))))) (q (q (q (q (w 0x210c2f4850109a2 0xb3c16f8c8f05ae 0x284c0d980f114da 0xf3434f46a98f22) (w 0x17a420085371273 0x252c41d4a6d9086 0x47c31586d90516 0x18ac42f8a6d02c6)) (q (w 0x58c354811f0c42 0x285c24f8a130526 0x73c42146a982b2 0x21fc1448b6b059e) (w 0x58c13a825d0aca 0x1aa415781b30526 0x5a40c046a982b2 0x9ac5e7820903da))) (q (q (w 0x27c167873f0512 0x284c15782f105d6 0x11e402d80f10732 0x1e440b18125023e) (w 0xb5243fc1b30526 0x17a429b84d11272 0x24e60d9849f1086 0x11e449c828b1781)) (q (w 0x19bc43f829302c6 0x234c33286290daa 0x564354865b0cc6 0xa2c14988188517) (w 0xa4c3e3428b82b2 0x165a145c1590516 0x15b425b870b1a76 0x12260d985af0912)))) (q (q (q (w 0x24dc041824715ad 0x1cfc0b88a4d076e 0x122624482af153a 0xa4c3c883fd0e65) (w 0x11843c884888d53 0x2eda244c2931076 0x43c24587338366 0xff4354848910ff)) (q (w 0x1f6c3994489899a 0x1aa60d9800501d2 0x350a49cc2931401 0x117c24085710302) (w 0x9340398c8f0512 0x6cc38e86a90fca 0x5c42ef85d30f22 0x93643f89388303))) (q (q (w 0x1cfc3fd83fd0301 0xa4c2ef883b153a 0xff4126887f004e 0x93666986268303) (w 0x1aa6512806b0756 0xa2c24484cd0301 0x119c63a418182b2 0x122611d8c248517)) (q (w 0x1c76245819b0fed 0x143c25d886f1171 0x157442b85b7059e 0xb56444885f05aa) (w 0x56c1b8813907f1 0x2f3c385822b13ce 0x34ec2b8857310de 0x5ac1658937191e)))))) (q (q (q (q (q (w 0x98413a41398366 0xbac24482f08e17 0x12240ea8c808913 0x12262fd81d58cc2) (w 0x198616c826b0511 0x215e0d984cd05a9 0x1d7a43fc25f04e9 0x5660ac81810526)) (q (w 0x210a0c0c0dd0a15 0x7c4178450b88c2 0x2cd245cc2b704f2 0x1430f4939883e) (w 0xe444a984c7068a 0x27ec4eb84b7062e 0x187e24584cb0786 0x12f249cc5dd1271))) (q (q (w 0x444a949d78a62 0x1c7465581389403 0x4e62d78791099a 0x12e425b83911401) (w 0x16341fc81e5061a 0x1334245856b0b1e 0x155c087838883cb 0xb2c1248527194a)) (q (w 0x134468b876513fa 0x79409c43898366 0x314266848b1926 0x4e640c83fd02b2) (w 0xbf20f2c23d0391 0xc341ae8011002a 0x174244471d8626 0x47606380cd023a)))) (q (q (q (w 0x9c3fd81390535 0x215c0b189e08273 0x1e441c447659076 0x4e609c83fd0eca) (w 0x4740ea8caf0245 0x31c066866d0c42 0x4e609c829a8713 0x33407a81190911)) (q (w 0x1c741fd4489818e 0x1ccc195847f08ae 0xff424584cd1712 0xc7c42d4733818a) (w 0x1ccc0ac476580be 0xa6c09c85b50bd2 0x2062399c0270ff6 0x1cce09c87330bbe))) (q (q (w 0x12dc49b85490b61 0x308c2b5856f1972 0x11cc1fe81b30f22 0x11cc2f480c509a2) (w 0xa6c01387fb0b6a 0x4e60ac81390e66 0x185e05186170db1 0x1d92399c0f51515)) (q (w 0xa4c09c476581ea 0x1dfc0ae828290af 0x9c613881c88507 0x189c31485ef0cea) (w 0x285420149e18246 0x15e41fa83c50ade 0xa0c39c8c8d0372 0x131c4f0815d02be))))) (q (q (q (q (w 0x8fc3bf83fd00de 0x16d40628939102e 0x187a141c85f0996 0x100e3d284b10346) (w 0x1224338890b1242 0x56401383fd0236 0x8fc40987d50272 0x474201461f8f4a)) (q (w 0xa0c336863d0d0e 0x205c3d2823f0c3e 0xff449c87d51026 0x215c09c8159004e) (w 0xa0e42b81390786 0x1a7c08e823f13c1 0x2944314862b0cea 0xbdc4448a6b02c6))) (q (q (w 0x217c20083cd080a 0x1b6433b8488823b 0xe9c486847905ea 0x100e26381190236) (w 0x25f40c281b90f9d 0x122644484cb05aa 0x58c09189a708f1 0x187e24486cd0c42)) (q (w 0x15cc524857b07e9 0x5a464681df1a76 0xea41d3878d0e7a 0x187c078811908f2) (w 0x3141fe84890d9a 0x4e40ac84730b6a 0x4e41e1828310ae 0xff4517428390ae)))) (q (q (q (w 0x131c08e4489804e 0x12240b183890806 0x1e843fa87cd093e 0x1d1208ec0270ff2) (w 0xe26013877707fa 0xa0414389370b59 0x222416a897d0372 0x100e09c84cf0bb6)) (q (w 0x345c29382af12d1 0x1b3423c839913fa 0xe240b184030cda 0x1ddc08e85db099e) (w 0x56409c80270506 0x176c3b6411d90ae 0x157465942838786 0x1b34444885f0802))) (q (q (w 0x201a1c4c3a708f2 0x1e6c0118403898e 0xe2407a82930006 0xe9c23c86d11216) (w 0x24e43de81630f6a 0xa0a1c4c0270f72 0x5641c487c50ed6 0x2a4a08ec11d0272)) (q (w 0x4e617882eb05a2 0x2062141c1b30535 0x2c9a1c4c11d0a16 0x10ec46a44898b16) (w 0x15ee08e88428877 0x2daa2d6c62d1955 0xfd42b985ad0506 0x31423983fd085a))))))) (q (q (q (q (q (q (w 0x1fec0ac83890af6 0x191c1384283804e 0xe2645b82718cee 0x1bc1d38163047e) (w 0xa4c3d9857b898e 0x20fa2d6c939103a 0xa0c14985ad0786 0x48a2d6c11d02b2)) (q (w 0x1dfc244461f9582 0x32b42bd87668d3f 0x3c0c281890f1a 0x173c34f83fd0912) (w 0x10c4244469f9272 0x16b42e7869f099e 0x10c61418159023a 0x173c2c58777164d))) (q (q (w 0x47401384310ffe 0x141463a42838506 0x1f2c2cc888f08ce 0x47414187cb08de) (w 0xbc01580a6823b 0x10c608e875e8507 0x5f42f6861901a9 0x16b60b48c8c81ab)) (q (w 0x184202803f12e1 0xf3c2004619863e 0x1dca059c0d50166 0x2ca34fc4c70046) (w 0x8fc34f885f0c32 0x1bdc4bd8b568c33 0x131c1d380270c32 0x1d5414987490eba)))) (q (q (q (w 0x1d8c01387511272 0x56608e81590862 0x10c40ac82930785 0xe9c11f84ea82b3) (w 0x173c3a3848889d7 0x47608e843102b2 0xe5438e415981ca 0x6ec096804b097a)) (q (w 0x10c621083fb020a 0x1f92244c02b1a6d 0x5d4244856f0862 0xfec1fa83d507a6) (w 0x90c39744318842 0xb6c5204489847e 0x1d162d789db0c33 0x12f409a839508e1))) (q (q (w 0x323c04d88ff1186 0x1f6c3a282cb126e 0x1dfc1fe816713e6 0x47421885e90202) (w 0x244053415982b2 0xc0417e83f28863 0x44005801506ba 0x12140eb8875076a)) (q (w 0x5bc3a2c5df0842 0x56640c811d02b2 0x5be0e488f904f1 0x562161c3050585) (w 0x1fec0acc11d052a 0x177459a476d804e 0x5643f8876d084a 0xfd20acc11d004e))))) (q (q (q (q (w 0x135456e442587a6 0x1dce1e983f28edb 0x1884469885f19b5 0x7da42bc11f0c46) (w 0xf1452b41f78992 0x100643e840104ea 0x2541c588fd02b5 0x21d6035873e8717)) (q (w 0xffa43ec3d30ae9 0x93409248f98aca 0x23f64d88124849b 0x303a305c60b068d) (w 0x1334685490d8a1e 0xf0c2b48b429273 0x135427c88731196 0x25a62b583f29197))) (q (q (w 0x25c651a878b0391 0x220a4bdc4d50fb9 0x290c3b94883883e 0x123c4b4497d8b1a) (w 0xc02247c5b30b5e 0x15ac681801106ba 0x1c741f987750c5a 0x107c24787dc92d3)) (q (w 0x1eb426087a6934f 0x8c417749b1928e 0x79603681e493c3 0x7b24f0c2d313c1) (w 0x7fc12b49f38496 0xcbc2ae8aa89403 0x284e10e81dc865f 0x208250acbb508a1)))) (q (q (q (w 0x18c4f24a1780c6 0x222442f8982945f 0x290e5b383f29307 0x29262db821d0a41) (w 0x126c24e848b09b5 0x72418284ed0316 0x9040368a290a8e 0x295e2f6867a9453)) (q (w 0xc741e28b170689 0x7341444a6d908e 0x29f6125838a94ef 0xc2a545c0110601) (w 0x2aa61a3833f003e 0x17f2559c3cd1429 0xb82560c0cd018e 0x309c17842e18212))) (q (q (w 0x2c5e0878300960b 0x16e2489c31d1225 0x43c14445b98a3a 0x2c9e01183449643) (w 0x2cb607a83250809 0x301a53ac3cf14e9 0x30da5a1c31d122a 0x11448d42418482)) (q (w 0x2c82022c0af0156 0xc341fc4b218376 0x67c189849a9697 0x217c4708b4296b3) (w 0x17c03286cd1687 0x2da618e891108f2 0x19525b6c57b1131 0x11e232ac2450bf2)))))) (q (q (q (q (q (w 0x16b2425c06d1096 0xea44254a0d941a 0x2552425c165047a 0x8d45498c2504be) (w 0x19d446784b092ab 0x8fc31386290bde 0x20cc4e7882a919f 0x138c26e85cf0baa)) (q (w 0x2c00a866a939f 0xb6466e84630022 0x273c3c38d03094e 0x2764419858b02c6) (w 0x18ac1388124894f 0xe9c11f8a4f0e06 0x58c26a882b00de 0x129c3fa895f097e))) (q (q (w 0x1ea43e08163139e 0x20dc4178293051e 0xa82253c759100a 0xa3c41742a18ba6) (w 0x116622c8812939f 0x1162527c86515d9 0x116641b8805094e 0x1164253c295105d)) (q (w 0x2dc626a8b9a88b3 0x12d251fc525147d 0x222c5764b838996 0x2e6e38e83f29117) (w 0x104a5dac45b1009 0x2ede1e884170226 0x21e441983c31055 0x1ea406884dd10d6)))) (q (q (q (w 0x1fd441781630f82 0x20bc149882f176e 0x1bc4e1882a976f 0xc5c14987a90786) (w 0x20cc4458a6a9387 0x1f0427184dd1386 0x222e4178bb702c6 0x222a4e1c0d1023d)) (q (w 0x1d645da8813139e 0x11664028459094e 0x352253c4ed15d9 0x3560be865f18c6) (w 0x222e40d85e11079 0xa224e7c4c71789 0x59423c4107820e 0x150e6628542976b))) (q (q (w 0x2ede0c381890ae9 0x1eea02bc0570511 0x2fba5dec7b9004e 0x71a5e0c497040a) (w 0x6144d44bc78d56 0x2f524d4c48b097a 0xaec4684bcb89e2 0xa22468c163046a)) (q (w 0x1aba5e6c2651956 0x17a25eeca6114c6 0x2f7e2d985b10b16 0x28c25c1c48b1705) (w 0x7c1114a31857a 0x4941f583e50072 0x9b43f0401f823e 0x178459a47e187b2))))) (q (q (q (q (w 0x28a61d58a2897f3 0x1262551caa30cd9 0x33fc5684c038996 0x301e1d48910980b) (w 0x14f2609c2b905d1 0x8fc5f0476f8ede 0x306e0af89929833 0x127260fc3cd108d)) (q (w 0x9d40c5855f094e 0x2efa253c2b904f2 0x12e25dfc35106da 0x31d2611c1850312) (w 0x2d92613c46908c6 0xa543c84b6589aa 0x30de11f86989863 0x15523a3cc310e8d))) (q (q (w 0x3c5d8455589f2 0x2f4a5d8c189030a 0x141424d4c3186d6 0x30b60658c2c9873) (w 0x27a2621c41d0fc9 0x3e24f4c1890306 0x2fa45e24c498086 0x267c5aa82ee978b)) (q (w 0x1f925f4c163047e 0x313600780130012 0x1a62628cc371789 0x12f4269831717d2) (w 0x3c0048013096e 0x31563a38189030a 0x4c25f84d318a1 0x1d1c0b1800f0012)))) (q (q (q (w 0x22842048bb689a7 0x2ec461187990b16 0x315428784d30b7a 0x1e6453883c08813) (w 0x222420486c715fe 0x11e436c86cd0cee 0xe9c00780090026 0x10263c8874702c6)) (q (w 0x4c14b8c3717f5 0x1dac3a3800f0012 0x1d1c36c867716ea 0xa5e20487950f22) (w 0x10265b682930ecd 0x1d1c0b182971295 0x134e147876a852f 0xb3c0c281871511))) (q (q (w 0x2ec2538c2970ecf 0x1e0c5388c378996 0x10242694783989a 0x1e0c6268747063a) (w 0x10243b386c08813 0xa5c00780130012 0xc1c2778854852f 0x3445b9876a8813)) (q (w 0x61e0c18187018a 0x2a0a269c5eb0b99 0x2723c1c163047e 0xf445db81eb08a6) (w 0x12dc599859690ab 0x106c538c4cb13f6 0x79c0c481850a6e 0x2dce61b82970efe)))))))) (q (q (q (q (q (q (q (w 0x52417d808317ad 0x34454e801702ee 0x1b6c16680ef0572 0x6240c181e10a6e) (w 0x45c14b877f03d6 0x3c00487770f2a 0x2ba0f5c7470026 0x1e5618a837306da)) (q (w 0x1dfa0f5cca903d5 0x1dea5ebc29708c2 0x2f5c42a8799065e 0x1b1c14b877f03d6) (w 0x3c004801316e6 0x25a409e81d683d7 0x123c4be888310ab 0x123e20f85dd0fba))) (q (q (w 0x1f7614b877f03d6 0x1d9c29f88c710e1 0x15fc3cc84ed0a22 0x1b1c59788bf0b66) (w 0x1a6411f84bf16e6 0x1b0420d857d09b2 0x17743ee8777004e 0x1dfc00780090026)) (q (w 0xd723b3c1eb052e 0x75c242849b06de 0x60c00481770f2a 0x234c37f41898312) (w 0x10c311818d034e 0x1aa451280690662 0xabc0c4801702be 0x95c03d823f0ece)))) (q (q (q (w 0x14dc36d84d90d32 0x1e1c3b881e703c2 0x61c5b986c7022e 0x15f425f84530e8e) (w 0x1ddc01386c10836 0x3c00980090fba 0x7ac14b877f0bba 0x57c1784187851e)) (q (w 0x57c5d041898486 0x240c387e483c3 0x104a0c3c00f0026 0x61c18082ff1886) (w 0x2f240b18b9101f6 0xd4c1ab835b08b6 0x24da07dc3fd030e 0x79e5e785b31a76))) (q (q (w 0x16820f5cc431721 0x173c4af42578886 0xd7614787e4852f 0x103409180c91891) (w 0x1bc43c84c7133e 0xa4c34c823f14ca 0x1b4431586471216 0x1a6c1d384790db2)) (q (w 0x104c22d84171792 0xbfc1ad82f30226 0x61c180835306ae 0x3ee3f280fb07fa) (w 0x7aa204c44b0811 0xd6c1ab835301f6 0x40c20941eb830e 0x3ec5c8830105fe))))) (q (q (q (q (w 0x61c1ad835706a6 0x33c2fd40fb83d6 0x89c29941eb8192 0xfda113c4b9096a) (w 0x1bc5f243f7882e 0x15f6286849a89b3 0x15f23b3c44708e9 0x80c502457d8342)) (q (w 0x1e1e5e8849b0ee3 0x344354801702ee 0xbf418186cb01de 0x1b6c260831d07be) (w 0xd6c1a980fb152e 0x15f414a818706ae 0xc0c29b8bc90526 0x2a5c013828f05fa))) (q (q (w 0xd6c1a9835701f6 0x111c4974017830e 0x2a5c1e380270d3a 0xd6c1a9835701f6) (w 0x247200bc017030e 0x14dc00b86c70996 0x2a5c01382fd0606 0xd6c1a9835701f6)) (q (w 0x7f45134017830e 0xbf420f83f28afb 0x5c34d81870602 0x21c62118c168fbb) (w 0x21c4365cb6d0d95 0x247426586c7063a 0xbf418185370b32 0x2a5c3ee8bc90602)))) (q (q (q (w 0x1a6c149869901f6 0xd4c14786db002e 0x5e0c3835b06ae 0x1b1c18e82950d95) (w 0x5c34e8c710996 0xa4c34c87dd1792 0xbf4181828f0db6 0xd4c1ab80fb152e)) (q (w 0xfea00bc18706b6 0x5c3f243578842 0x15d421e8014802f 0x4921adc48b0652) (w 0x2d4a273c12309ce 0x2d6452f84990992 0x1b2e2458313033e 0xfe42b583d319e5))) (q (q (w 0x4743fd827d04f6 0xf5415447dd804e 0x1c743ee48719726 0x16340f689a90a62) (w 0x16c23eec7910b1e 0x1f940dd84b90922 0x67c24587dd0c9a 0x2f323eec27b033a)) (q (w 0x6ec45fc791191e 0x25f60cf87e512d3 0x20ea43ec59110f9 0x31c2f8499f898e) (w 0x26be0af89ae8be3 0x31fa4c9c1651325 0x2d0a502c8d310ca 0xfea513c06500be)))))) (q (q (q (q (q (w 0x1bc30f4b2f8926 0x28fe1948a3e8c3f 0x77c0fe820702f5 0x26264c4884282f7) (w 0x20fc15c823f02dd 0x16cc25f84d5108a 0xae40b74b4396fe 0x20fc422823f098e)) (q (w 0x80c5a185e10bba 0x31401881a1040e 0x2d0e3d9826f0316 0x46455d8401101d) (w 0x217c33982790fae 0x18fc31e85ef11a6 0x8fc26382b90392 0x17842ee883f108a))) (q (q (w 0x2dfa200c06f083e 0x1bc5a18401165e 0x1d8c20f87b30316 0x1e0e2bd87828803) (w 0x2074263806f0316 0x210c3b187b30802 0x22d601a88b4965f 0x306c11e81a311ed)) (q (w 0x5340a587430512 0xae40a3814902d2 0x1d8c3d9857307de 0x58c15c88fc8297) (w 0x52c1fa80c5029b 0xf0c26a88451486 0x8140378b2f107e 0x62c45a81a10406)))) (q (q (q (w 0x20743b187b304de 0x276a0a5c8430802 0x22640a68845135a 0x81c5848829063a) (w 0xc41f881a103be 0x9bc0c58799018a 0x105c4078401103a 0x22d63d9876300de)) (q (w 0x15ec41f84d502f5 0x62c2d98845029a 0x5ee101820700de 0x81c3b18b090af2) (w 0x1d0c33b8c1a9487 0x131448981690d22 0x4d46894b2f8ec6 0x2cbc414812f1687))) (q (q (w 0x20742cc82b90bce 0x26b42638782965f 0x1d8c037881d165e 0x15ec5a1883e935b) (w 0x5ec422812f029a 0x5240a389ad0b66 0xc14249848d061a 0x81c10182051486)) (q (w 0x100440e826f0342 0x62c45a8417101e 0x5ee3d9876300de 0x1d0a102c8391835) (w 0x20a42628205155e 0x125427d800b1a62 0x1bc1fc8b7b07a6 0x20fc26a83130ec6))))) (q (q (q (q (w 0x20740a682b90af6 0x1e0a102c76300de 0xf0c037883f128e 0xb41028845023a) (w 0x2074137817b0052 0x22d420b880f0802 0x5ee3d987630316 0x8164ac8a050d9d)) (q (w 0x1354200c4fb0929 0x210c0bd814a891b 0xea44b989928297 0x124e11f8c1282f7) (w 0x52e42182950295 0xfda2bdc39b0c05 0xfde1e880350062 0x26240a582931085))) (q (q (w 0xe5425a414b8ffe 0x17c01f81228c07 0x2a40a880ae807f 0x5044c8814882a3) (w 0x1a5c06a8a908f07 0x35632f839d0746 0x5221b0c3610615 0x126c18a802f0066)) (q (w 0x196241cc5b10ad2 0x122c6014659873a 0x25ce232871c916b 0x9e21abc0e506ad) (w 0xb320f8c1f303e2 0x5241bb82a30a12 0x7ce041874d076e 0xa2a151c1630b51)))) (q (q (q (w 0x2a9428282d919ba 0x173c2da876b111e 0x237c144428b8f92 0x129425181a3062e) (w 0x223e3f687c4859b 0x1f2414587cb065e 0x1efc14a811c91bf 0x237e14987c911be)) (q (w 0x2d5a4c4c3b915b1 0x13143e2872d074e 0x2504380472d8f7e 0x131c58f8b571283) (w 0xa4c3cd87c5074e 0xf8401f84e69323 0x58c4038125081a 0x131c3da874b00de))) (q (q (w 0x18ac3cd823f074e 0x1bec48587030c8e 0x131c5ab829509cf 0x2c7c149879b074e) (w 0x27f24c8c7c51322 0x176c587876b0a4e 0x2c02293c7c91322 0x8fc288872d09ce)) (q (w 0x1efc2628537074e 0x1cb63a581630f36 0x1eec149841d111e 0x1f2c29387c911be) (w 0xa54396488f8516 0xa4c4478b710f8a 0xa2c3e585270f92 0x1cb611e81c68a4f))))))) (q (q (q (q (q (q (w 0x2ef44bd832f0f89 0x1f2414587cb0f76 0x1ef422d85270f7a 0x106c59a428b8a4e) (w 0xa2c3df811d0f76 0x149c3de82950bba 0x2cd43df428b8f92 0x1b344448cb28a4f)) (q (w 0x16042238475111f 0x223a46fc3a70516 0x11d2447c28b0b02 0x25ee2238927924e) (w 0x25ca482c90512b1 0x237c3dc497388d6 0x131c11b854691bf 0x122c4b58b82846f))) (q (q (w 0xbb4428496b8996 0x1c7427d8c6e85db 0x2136426847a9323 0x26b6032805f0cbd) (w 0x1d2a521c2930f35 0x21244664a91852a 0x16c42a485ae954b 0x11942358c74955f)) (q (w 0xc2401083e69603 0x132451f4b1f832a 0x292652485ba947f 0xc9a597c0710861) (w 0xc9e19f83490076 0xf8a5a1c39b08e9 0x104a111c0cf0446 0x205434b4413865a)))) (q (q (q (w 0x1c1240ac51b108e 0x25cc1f9470581ca 0x5845a24b7387a2 0xd1c1b0834482c3) (w 0x2d1604880aa86c3 0x2e865b984170f8d 0xdda5e6c31314dd 0x174456a4bd784b6)) (q (w 0x2f960b480a495ab 0x32d2601c2290a65 0xc5260bc48b099a 0x2b42017c02f06e6) (w 0x310e32d8c379112 0x2f622f8c0cd0be1 0x8fc5ab81c70a1e 0xa24027815a97b3))) (q (q (w 0x35a027c26b0266 0x217c20283ff0ac2 0xf6c48040d791c2 0xa1e14385fe87b7) (w 0x282c480c2290511 0x2ebc25c4c498372 0x2ebe1ec800d0916 0x122c156827b1985)) (q (w 0xf641ea856b000e 0xa145d784b6855b 0x254a142c48b055a 0x12dc1448391021a) (w 0x15d4153800d0972 0xab62458265050a 0xa1c06f827d1751 0x122c14282a9055a))))) (q (q (q (q (w 0x82406d827e850b 0x6e40f6819d092e 0xa1400982650916 0x125c27e8c02850f) (w 0x15d40f6827d0b92 0x2ec05f8c490512 0xe44142801304ca 0x122c14384b70972)) (q (w 0x125c104827e8177 0x42462440bf833a 0xa1405d80bf03da 0x2ee132848b0026) (w 0x9fc0f683dd146d 0x254c5d484fd06b2 0x826002819f092e 0x14cc48f8d35155d))) (q (q (w 0x12dc02a832b1892 0x2e9413281bb0972 0x9c36042858916 0xa1605d82850d36) (w 0x60c0c385550f19 0x14c44a984b8850f 0x9fc48f81b91416 0xa14002819f1752)) (q (w 0x7b2142c2650916 0x2fc13f850d0582 0x126424b8ba90622 0x6ec17f819f0412) (w 0x12dc25a8a0b030a 0x61605d82650916 0xb64060891f193d 0xa14533858b0a5e)))) (q (q (q (w 0x614132848b174a 0x6745d480be8183 0xf72104c2650916 0xa241538575086a) (w 0x122c0dd84b900aa 0x2ec1ae80bb04ca 0x2a142c20903da 0xa942928575086a)) (q (w 0x2ea4188827f0a1a 0xa140cf8499092e 0x614132848b03da 0x12e2060c2090182) (w 0x6e42988c49106a 0x614132848b0182 0x100400840c19952 0xa9c2ba83d30e3a))) (q (q (w 0x12cc4a980550512 0x2a5458181ed04ca 0x14940608bb10916 0xa160dd89fe830b) (w 0xab624c87f705f9 0x6ec156828f0509 0x122c05d81850972 0xab20c2c0c11762)) (q (w 0x12d40dd82ff033e 0x2ec405d848b096e 0x5c35042858182 0x1006156819f0723) (w 0x67405f83ef0931 0x165c2e482d90aea 0x12e402a8c490512 0x99424584010376)))))) (q (q (q (q (q (w 0xa140608bb10176 0xd7205fc285030a 0x2ec15680c1833e 0x314a0c2cca90916) (w 0x14942864285865a 0x9fc24b800b0582 0xbf40198a7b0622 0x30424c42ad8916)) (q (w 0x8240f6898f055a 0x12e425a8c230372 0xa140c280bb04ca 0x1432060c48b017e) (w 0x15d40dc8cb90b4e 0x2c4c783d703da 0x125c5d4831104fe 0x82417f819f0932))) (q (q (w 0xa140c280bb04ca 0x2fc06083290916 0x60c4f48b3c8177 0xa140c280bb0012) (w 0x1e3205dc48b017e 0xb6404e40bf830e 0xd5415385090a0a 0x60e460849a8183)) (q (w 0x20ea0c2c27d0fc1 0x61e05d84c90996 0x30e2104c3d70be5 0x9f60cf800b0622) (w 0xba40ae82af027d 0xd14348867705de 0x1d7c3d7823f00de 0x300209fc305005e)))) (q (q (q (w 0xedc51642ad91f6 0xb3c09f818286bb 0x5414682890a0a 0x82413e80fb021a) (w 0x132c25f82650916 0xc5c26480bf099a 0xca419680bb095e 0x674665413f830e)) (q (w 0x4dc04e82d90307 0x36c2ff82890aea 0x994245810d07b2 0x4de05d84c9017e) (w 0x9fc1628c8f1511 0x4dc17f819f01ce 0x12bc26480bf04ca 0x4fc1aa832d0176))) (q (q (w 0xfbe5a9849a826f 0x2fc200c2c5191d 0x169e47287d68967 0xcc13f84b31511) (w 0x994245819f0936 0x12ce05d84af0992 0xf641ad81850935 0x122c25980fb062a)) (q (w 0x4dc0c3832d04ca 0x9fc06d84e8830b 0x4dc0c2849116a6 0x2ec26480bf04ca) (w 0x1fea09bc13f065a 0xfba09fc0bb0996 0x9fc0c2c27b0592 0x254c1a8831501b6))))) (q (q (q (q (w 0x2920c3c007001a 0x82c40c873f02d6 0x22fc5f486a90402 0x132c25f875f0f5e) (w 0x12bc1468317099a 0xaac14482cf0176 0xbfc028804b018a 0x12bc09b818701ce)) (q (w 0x132405f848b04ca 0x2dac04e40a58176 0x15d4153880b004e 0x126c18a835507ba) (w 0xaac14480e7014a 0x12bc09b813f030e 0x99405d84c90996 0x100413f40a58916))) (q (q (w 0xa2426480bf014a 0x99405d84af0556 0x99415582891182 0x2ec26480bf095e) (w 0x2ec26584c91076 0x15408482fe814b 0x67c0ce8c8f0512 0xc4c0c2413784ca)) (q (w 0x254c1a8810905fe 0x122c16d828900aa 0x2fc25780a504ca 0x2fc4d180bb0992) (w 0x2b8209fc0bb0992 0x2fc2578265026e 0x4fc05280bb0992 0x6164678124827f)))) (q (q (q (w 0xc3406081370935 0x4345c9828906b6 0x2adc2ba8bcd05fe 0x29409f832d07a2) (w 0x2fc132848b095e 0x2d2a052c0bb0992 0x11ac00a40c187a2 0x4345c9843d0182)) (q (w 0x122c13283d10aea 0x3ee07d86a08183 0xa241ca85c71805 0x4de08a81bb097a) (w 0x30209fc0ed1799 0x4dc09f80fb01be 0x99424583d10aea 0x30605280bb0992))) (q (q (w 0x3ee0ce82c704fd 0x7b44d481b91201 0x2ec26480bf04ca 0x21c40c18137814a) (w 0x42424580df04ca 0x2741ac853281bf 0x60e1328182827f 0x7b450385310e0d)) (q (w 0x163c07d87dd1352 0x2fc132848b0b1a 0x202c14680a50992 0x30605d84cb0182) (w 0x2741aa86cb117d 0x26a40f684ad0a5e 0x132c26480a5017e 0x25f413f41878176))))))))) (q (q (q (q (q (q (q (q (w 0x3040c18187054a 0x15d406f80bb0996 0x53a060c48b04ca 0x281c545418385f6) (w 0x9ec24d818304fa 0x60e1e9871d017e 0x60c13f819f162d 0x26a409b81ed0a62)) (q (w 0x132405f82650916 0x30406f80a50176 0x1e8c62088088307 0x8060ce8b96830f) (w 0x82e29982d91641 0x2fc13281bb097a 0xd4405280bb0992 0xc34100818303d2))) (q (q (w 0x67c664427b8916 0x3040c1827b0602 0x2ec26480bf04ca 0x122c186820101be) (w 0x9940f4820a8183 0x43c09b41e9817e 0xd4c0dd84bd03d2 0x132405f80c101da)) (q (w 0xd4406f80a50176 0x306245830d0402 0xe54008887d1805 0x12f406084c904ca) (w 0x2ec052848b0376 0x60a0f4c2651642 0x1b2c13f85070582 0xe44076819f16b2)))) (q (q (q (w 0x99424580c103d2 0x30606f80bb0992 0x4da06fc0e70721 0x9fc076c2bf058a) (w 0x7a608987a28307 0xe9206fc0db01bd 0x9fc061819d0ad6 0x2fc13280ed0262)) (q (w 0xe42076c0bb0992 0x13240cf819d12d2 0x60c100c0bb0996 0x53a076c26501da) (w 0x169c0af873f00fe 0x99413f82af1956 0x1d7c03784c91076 0x132c26687af051a))) (q (q (w 0x60e07680f10176 0x3b40c1819f1955 0x126a076c0bb0996 0x14fc05384ed005e) (w 0x143c0bb8047009a 0x62c25e881901be 0x1cfc0d18399074e 0x28a42068bd91802)) (q (w 0x189c2f7868d0dfa 0x8fc24580f10242 0x3143d7806f1076 0x14fc42982e8809b) (w 0xa2401b850f059e 0x68c1ce80df097a 0x1bf433a840d17b2 0x189c31488a70bde))))) (q (q (q (q (w 0x8fc3f182650c46 0x60e062806f1076 0xd4405583150af9 0x22fc2998adf0102) (w 0x6ec04884bd16d6 0x1cfc69d80e701be 0x60c0928a2502ba 0x1bc07680c5009a)) (q (w 0x1ebc420828d0ebe 0x12fc132848b0ff6 0x2ec26684cb0992 0x20e2026c0c1014a) (w 0x22fc299850706a2 0x8a4164815d16d6 0x612076c2650512 0x3b425e418380de))) (q (q (w 0x39c06f82010376 0x122c06281830fd2 0x13343d780a504ca 0x9c40584c91076) (w 0x1fec146875f009a 0x29605d80c10996 0x9fc2ba83d90401 0x3ec09b82c10b1e)) (q (w 0x202c132848b014a 0x13406087fb004e 0x202c08980bb0996 0x2ec26587fb004e) (w 0x1d4a026c04d0182 0x1e8a052c751004e 0x16c205dc7a1004e 0xcb41ee8a071816)))) (q (q (q (w 0xb6460b85cb097a 0x1342458a670512 0x306282858b0376 0x302c50382a1084d) (w 0x172c25b84cb0b62 0x122c16e82d9182e 0x3b6282858b009a 0x132c2558cc1084d)) (q (w 0x14142458497140e 0x6162c585b0826f 0x61460582031271 0x122c19680ed026e) (w 0x3b628281bb009a 0x3b429582cb0309 0x6ec24580c104d6 0x10b2060c0110a0a))) (q (q (w 0x41408a89fb110a 0x6ec28280c100aa 0x27ec14d40c18022 0x3b65c4804d0376) (w 0x4162ba85c90511 0x4de3d28b57102d 0x10841bb8c5704b5 0x1c7424d8c6901da)) (q (w 0x122c5c48011009a 0x3b61c8810f0376 0x3520c2c25d16d5 0x2d5c01080d10196) (w 0x219437e827504e6 0xae4337867311a6 0x242c16187868403 0x16439f8b510df6)))))) (q (q (q (q (q (w 0xa6c09581270a56 0xb3c0ae828904d6 0x6141008c1305e2 0xdc05f823f0572) (w 0x1f8c25e850f097e 0x12e45c487af105e 0x1f1c420883b0916 0x1fec02681bb13f6)) (q (w 0x43c07681bb13f6 0x3b61c880bf0182 0x7b416c826b1641 0x12f429780ed0a12) (w 0xe4400881bb0916 0x1c7424a40ed817e 0x80633081ec8257 0x13345a6838d032e))) (q (q (w 0x22d45918b088417 0x10b421482930e3a 0x3b4196804d08c2 0xef45eb42298722) (w 0x31a40d081fd0a12 0x1440258011009a 0x108438e839101da 0x2904269425b8452)) (q (w 0x126428484ab05b2 0x108c210825b0936 0x440dd848b0e3a 0x3b402a80bf0182) (w 0x1eba12dc2290722 0x302c0a4427b933e 0x7b428484971782 0x2dac026848b04d6)))) (q (q (q (w 0x6ec1c68129024e 0x8a402a80bf0022 0x1cfa094c39101da 0xd1c182806d03e6) (w 0x31406580d5067e 0x242c13982750322 0x19bc33888d310ca 0x210415c882f02fa)) (q (w 0x290423f85cc81ab 0x5d40c280d483e7 0x20ec420823f1826 0x1f1c08b87fb0f5e) (w 0xb3c026842704f6 0x109c09484ab03e6 0x440dd803704b6 0xcb418b80bf0182))) (q (q (w 0x3b4114829500aa 0x30611482910722 0x1ebc40c884b0e7d 0x14402588f10152) (w 0x31a40c5829504f6 0x7f42308291009a 0x142424b83910916 0x80424583910022)) (q (w 0x1540dd80bf071a 0x120449a40d58722 0x22c05340ed8906 0x281c0b6849b005e) (w 0x96407685eb0a0a 0x173413581ed045a 0x68416c8a410512 0x12c008804d0916))))) (q (q (q (q (w 0x2fc148829500a2 0x12ac1c881bb00aa 0x9c40540ed81aa 0x2fc3e741298ff6) (w 0x6ec52080ed03be 0x17aa076c39100aa 0x29042e680ed08c2 0x12ac0dd8055052a)) (q (w 0x35616f839101aa 0x2cd426585c515d5 0x304026848b0536 0x15cc1f940c181aa) (w 0x3b638e820a81ab 0x9ac24b81971a15 0x122c105810506e2 0x3b41ee8bbb099a))) (q (q (w 0x2fc19680550182 0x3061c880110376 0x1c740958b3f1169 0x2c22076c4cb0916) (w 0x273a082c37506e6 0x1e2c51d899d0d16 0x246405441858eba 0x6162878749030a)) (q (w 0x7ce1e484430865 0x11dc23c84411719 0x88c1f54201970a 0x2f741198c9a8417) (w 0x214410e8ad08447 0x9663c983e6843b 0x269a12dc5dd1105 0x1084382427b8bba)))) (q (q (q (w 0xa86194860284fb 0x29c2152c4c51225 0xdc45df42a78916 0xafe18c857a8557) (w 0x253a034c23d00d1 0x2cac57842c186c6 0xb1e0378a268587 0x2f0a0bdc16502f5)) (q (w 0x3443e442dd85ea 0x25e450242ff8ec2 0x219418283e1170e 0x80c0a4435b8572) (w 0x1e0a1b1cc690f06 0x2ba21b9c2fb17a2 0x31641a743758576 0x3d4079882104c6))) (q (q (w 0x137427181db15da 0xe420edc821069e 0x1bd452442638016 0xe8461043a598ba) (w 0x224281837687df 0x10ce16481488803 0x2b1223fc4d51671 0x115c63c44818776)) (q (w 0x20942ee841f03ae 0x120e40180270fe6 0x96c09ec13d04f5 0x107c2ee8b4f0906) (w 0x200c01387f3104a 0x120c09e84848907 0x1fcc412841f0bba 0x209412d8803004e))))))) (q (q (q (q (q (q (w 0x116c40180270fe6 0x120e14987b0827b 0xa2a248ccfd0689 0x21dc26c44ab851e) (w 0xe7a256c3c71562 0x2704152439f878e 0x2be434344af878e 0x14441d744b3878e)) (q (w 0x221c612834b0b7e 0x229c371872718b6 0x1ad435c89450cca 0x13141e383ff0d7a) (w 0x13142598a73063a 0x3442578307063a 0xebe23088448697 0x1a943648a250696))) (q (q (w 0x12bc18488210bf6 0x12b407980f5073e 0x11cc3f38833104e 0x34420d880d0906) (w 0x107c3fe82950ec2 0x62c45389cc8697 0xe7e0928a830c46 0x115c5bc835d18ed)) (q (w 0x2f6c0dd8051096e 0x122c265822717e2 0x106c255834b08c2 0x31dc27d8d268967) (w 0x12cc2f083bb08ae 0x132c1378483037e 0x117c255834b0916 0xa543b0815f0e82)))) (q (q (q (w 0xc40b583628967 0x22d458482070342 0x188c45383e7060a 0x6fc1a584b3024a) (w 0x20341e3848300de 0x1d84068826f0836 0x107c3fe84ab052a 0x143418684988697)) (q (w 0xa9c0ef8bef0342 0xa0419788270996 0x120c29b81bf0ae2 0xa9a259c34b051e) (w 0x12f62658c490376 0x12f4269c32f104d 0x14dc25987110d3a 0x18b41d78ce10696))) (q (q (w 0x295c1b043af8696 0xebc22d880c8967 0x138e14782fe875f 0xe7c2658847104d) (w 0x8fc26381830ae2 0x494310885f078e 0x20343b0848300de 0xebc3fe84e308b6)) (q (w 0xd744f34183852a 0x117c686809b17b6 0x132c14082a713f6 0x1184422832f104e) (w 0x116c40685370ae2 0xd2c0c1815f0e82 0x89a04dc2950ec2 0x12f422f818392a6))))) (q (q (q (q (w 0x211426984cb0916 0xd2c22d880d0a6e 0x1f2204dc4610136 0x26c078828f1a02) (w 0xebc3fe845b101a 0x26e14a87610906 0x26c41e888b16c5 0x28ca04dc4730696)) (q (w 0x1b644c142a78986 0x11e21a5c6210c56 0xcdc1f3435d8736 0x1b34453885f13aa) (w 0xcde1e3835d0d9e 0x4921cfc09b1081 0xe7c40d834b066e 0xebe2558840866f))) (q (q (w 0x206c3b082ff1125 0x120e1d7826f073e 0x33f225ec2951081 0x221c4228337087e) (w 0x188c4538add07ce 0x1bc09280f301ea 0x10a417f848302c6 0xff441984bd0ec2)) (q (w 0xe7c40d83c707be 0x1ec41d7826f1082 0x1d8219bc84109aa 0x209c18e8b6d097a) (w 0x20f43d888410996 0x12ac1cf881b066e 0x27e441343af9082 0xcc418b831d0346)))) (q (q (q (w 0xcdc41e823f1132 0xe7c40d8163075e 0x21043b084e30f62 0x1743214337897a) (w 0x210202ec1a901ea 0x1a7219bc3370526 0x33f21cfc07500e2 0xfac1f283c90796)) (q (w 0x110c22586a2875f 0x120e1e486588797 0x2afa25ec06f1309 0x702269c8a70d9e) (w 0x2fec10b806f163e 0x7ac31986511526 0x18ac3238a610e66 0x58c3da87c10cee))) (q (q (w 0xcdc53183c707ca 0x7063dd8bbd0f72 0x58c0e086d9157d 0x1ee43dd8bbd066e) (w 0x1c6436a8abe8383 0x2ef419b81630382 0xcdc26987b90f76 0x1eec0b187b9177a)) (q (w 0x47c50b81248383 0xf7c22381c0842f 0x134e0b18a528383 0x129628a81a70949) (w 0x138e2238ba10f71 0x22d2274c32f0f7d 0x68c0c589fb155a 0x242c49081c71802)))))) (q (q (q (q (q (w 0x5dc022450380de 0xe6424b8d291782 0x2d442a284ed0e62 0x1e6c263823f0a7e) (w 0x118427487ca808b 0x254c1a889e689d3 0x143c5c184b70376 0x131c28186fb008a)) (q (w 0x122c11f82950e96 0x13a41fe879b0996 0x8f417640458526 0xbb616882b302be) (w 0x30f2274c25113e5 0x155c276850f159a 0x1cc41dd84e90ab2 0xa7415982d105da))) (q (q (w 0x178414a874b0ed6 0xa4c3cd80450f8a 0x21ea14ec28b0b02 0x349c02287c509f6) (w 0x133c14985e10776 0xbb624580450f8a 0x13ec12a8d0518e9 0x122c22b8d2709fa)) (q (w 0x2f045f6814884ab 0x25ac2a58c6f03ee 0xbb40b58255076a 0x133c5bf848b152a) (w 0x1143e285e107fa 0xed443d42558526 0xdd45328bc685db 0xa7433b862b0c8e)))) (q (q (q (w 0x26bc3e586bd01e6 0x1ed43e08461108e 0xf1c3df84c50e26 0x1d2c037815f047a) (w 0xa2c14a82930f36 0x2b6429a870c853b 0x118443d845f0106 0x1143e282ed0bc2)) (q (w 0x1ee414e873102e2 0x1143e285e116fe 0x1143e284d504aa 0x11422d87ba808b) (w 0x1ef4271828a808b 0x179c2934255808a 0x166427a853713e2 0xa2c3e58581008a))) (q (q (w 0x17e43748b0106be 0x19dc44482b313c2 0x1b64366895d03f6 0x1d2c0b18abf10d6) (w 0x95402287bd0f82 0x1ee42c082930f36 0xa2c23687cb1742 0x7cc05a8aca853b)) (q (w 0x3094501862f0792 0x2e2c36782b30576 0x160423b895d1276 0x7ce14a829c816b) (w 0x1ccc092800314a1 0x1143de81630f6a 0x133c3df429d80de 0x1ee444c87c514da))))) (q (q (q (q (w 0x188442f828b0382 0x1bc09286270d1a 0x1ef40b181f30f76 0x1f12176c4bf008a) (w 0x1c4c19a84cf17b2 0x15bc25f82ed062e 0x189c37e85ef07e6 0xc141fd80c5024a)) (q (w 0x1bc14581c10f72 0x1ef40b181f30f76 0xfec0748b67008a 0x1ee40df830507e6) (w 0x1ef414581f30382 0x2ca2176ca43008a 0x201c63986910b36 0x1e6c273823f098e))) (q (q (w 0x58c08b828b0526 0x1143de83a705da 0x242c2018a4289c7 0x58c27189590da2) (w 0x1143de83a705da 0x22f410e44e38f8a 0x1b544c144e793c2 0x234228ac66d0cea)) (q (w 0xe844668815031e 0x2cb40b184c51222 0x1f040c7c3ff079a 0x217c0b184e70f6a) (w 0x1efc272885105a2 0x1eec568850f161e 0x2b743e588890b02 0xa4c3cd84e309aa)))) (q (q (q (w 0x1143de828b03e6 0x2b442878b0f0e26 0x135456e87cb1112 0x1143de828b09c6) (w 0x2c3a293c1f30f76 0x4415287bf0a4a 0xfd418686db07a6 0xc1fd80190eea)) (q (w 0x1ccc0918125018a 0x1ed429386210d0e 0x1ee427182ed02c6 0xa2c149879b0382) (w 0x7cc3dd80450f7a 0x2a44149879b00de 0x1b3c2ae89248033 0x2d5c28186fa8383))) (q (q (w 0x8fc1d38b0f0a1e 0xa4c3cd81f3898e 0x1d2c3de87850f8a 0x223c4a542ed808a) (w 0x138e02287bd02c6 0x29e401081ad04cd 0x18ec0b1821709ce 0x1c7c4d68a430002)) (q (w 0xe6c1a786930d2e 0x241c36a8a7508f2 0x112433b862b0c8e 0x1ca439187270882) (w 0x4bc2878ad1159e 0x160427187c5099e 0x1f043dd82ed0f96 0x1d2c0b1828b0f6a)))))))) (q (q (q (q (q (q (w 0x624f80450f7a 0x1b3426788891809 0x58c46f8abf0f8a 0xa2c3dc80450f7a) (w 0x1f2c3a58019082e 0x2442000c2ed0002 0x2010c39b0632 0x2362000c2950916)) (q (w 0xc8465186050672 0x85e1e68950835b 0x174001c69f0005 0x1bc11f88990c16) (w 0x290c26083a702c6 0xf7c02287bd0f6a 0x99e42c8a5080bb 0x1ef40b182930f36))) (q (q (w 0x286a176c74b008a 0x2dac28781a31542 0x15c4243818b0b9a 0x1bc262849d0ad2) (w 0x31d43cd84fb091a 0x11bc23382930e3a 0x175417680f105be 0x1d2c02e87c509aa)) (q (w 0x49401182a480bb 0x58c3108687053a 0x8e03780450f7a 0x217c5fa82d1031d) (w 0x2444608839b0046 0x1e6c03784c509ce 0x58c14587b50f82 0xa4c02287bd0e96)))) (q (q (q (w 0x10a41ef805d0f96 0xa5400c83fd0e26 0x8e00087bf008a 0xe8423680b50f95) (w 0x1e6c03784c5121e 0x58c3da87c10526 0x1143de82950e96 0x1ee412a80010f7e)) (q (w 0x6401187bb082e 0xe8405a405d8516 0x16e432840b582c6 0x22241d781eb184a) (w 0x1b3415982bb114e 0x58c26989290d9e 0xc6c19080b50b02 0x2ff453084f4816b))) (q (q (w 0x1bbc1a786770e32 0x82c0d686b111ba 0xc840b183a1066a 0x13d45fe418f8636) (w 0x309a0d6c6ef069e 0x298465181ad06be 0x19dc4538865075e 0x63c26986d90d9e)) (q (w 0x1f2c18d832102c6 0x95420b87b9016a 0xa2c02287bd0032 0x88a05ac7c10f6a) (w 0xebc06780c90cbe 0x19dc45388650dfa 0x256436c86cf0da6 0xc6c05a83a70982))))) (q (q (q (q (w 0x9543dc805d0642 0x1efc01187bb082e 0xa543a581630002 0x1143de87b50f82) (w 0x1892000c0190516 0x164c49f40198102 0x3842a7402383da 0x84410a84a8808b)) (q (w 0x11d41b2859c80bb 0x13c411b40b58892 0x6b6224864e831f 0xd220f5c30b0681) (w 0x40c096420b80ca 0x600087c68423 0x2a5a10ac367132d 0x16a2111c45508ba))) (q (q (w 0x13fc1bb42378a22 0x11a448b42558772 0xa7602680008517 0x1ff2159cc3313e1) (w 0xe42176c80d066e 0x34a21b2c0e901ba 0x2e435544cf8a9a 0xe5e1cb815a89a7)) (q (w 0x43608a810d0721 0x24e0db80930459 0x1432271c4491811 0x122c45a8497061a) (w 0x3392273c1a10996 0x150c17844f1806a 0x241c47c82728a4f 0x2b4439487230cca)))) (q (q (q (w 0x14be49883ea8a57 0x2b1a298c16906c5 0x58c4f088cd0736 0x152e1588b5a8a87) (w 0x316c1f788e70a86 0x18ac46986750db2 0x34409286230c52 0xe121f7c06f02c6)) (q (w 0xe9462d87c313c2 0xe8446988890cea 0x188c31086290696 0x1bc0b18125158e) (w 0x278464081388697 0x1b545c283a48273 0x19b433a85151112 0x31c2fd85fd0272))) (q (q (w 0x20343b2834b019a 0x1f9c1f787fd082e 0x1d841d2c1631066 0xa4c59a87b1052a) (w 0x143c0268001093e 0x211429b84cb025e 0x20322a1c48b0f0a 0x31453d834b050a)) (q (w 0x4ac1e983f50eea 0x127c1d283ef0ffa 0x1f9c29285370a1e 0x125c3c288451066) (w 0x4bc2a18549092a 0x13400084cb0916 0xa543b082930f62 0xfb44c3864c8697)))))) (q (q (q (w 0x42418a878107e2 0x156401a8a7b06da 0xa4c2678525092e 0x132c245812f009a) (w 0xf6e1ed8014874b 0xc4c005898f0851 0x13ec0f683db05fa 0x2a5423983a509fa)) (q (w 0x132c245812f0a4a 0x2f040a343a5822e 0x10f44b084ed03ee 0xfb438e8b1b0afe) (w 0xa2421482cf07e2 0x6ec1428b0d00aa 0xae42928473074a 0x132c245812f0526))) (q (q (w 0x1340008163022e 0x30dc38741478af2 0x13b40a5858115da 0x143c0a38b09116a) (w 0x132c245812f0f0a 0x51e026800113b2 0xefc510805117c9 0x15645e08a7b06da)) (q (w 0x27ec27e8495092e 0x9b4135828103da 0x2a542398579028e 0x4bc14984cf0a4a) (w 0x51e02684cb0916 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,18777313042187366711442504163709329414),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496881),(12,8892267487368991350926),(15,56497869158019043824780075127055523860),(16,3837359664329499344904),(17,9408857406568056324258),(19,16979255381),(23,14228693133),(31,1261029338288168967),(34,7969714099905612619909),(38,1892533),(39,7600914345112611504272),(41,972895731106242695),(43,896320791397974151),(44,7305658333200229924999),(46,13208337187766832341039),(52,3837107434709196111889),(66,11363748326797423681556),(69,116562259910788),(73,8781505959783715446919),(77,138555177050236),(78,1144052860663316666),(82,1139528367697231896),(89,103366367688835184147349508),(90,14021110831815758454861),(92,12544200348019135275027),(93,1139528367697362984),(94,7342691439533838475398),(95,1966243),(96,631421964108098477984668860548),(106,118761551593651),(107,124832438029156795439169576),(111,131953543258246),(118,5050891985501732191076794517225604),(124,3173137230899041058820),(125,1139510223473844372),(127,3121521),(130,136904701485197),(131,968378385436033177),(133,136353871487108),(134,131955824976004),(142,1139537711398584407),(148,139104865665236),(149,8707908162163903733966),(151,9187550532977523703905),(155,911196412728114770315634802768),(156,122113314269300151107788832),(158,139103657795686),(159,76776087835077566113726638),(163,616566985868124290549323407385),(165,139649050722388),(166,37782510770018034500403208),(167,10134651020),(168,936845489248239752),(169,4612122917624860639254),(172,9372085527155850346583),(176,1261061223655587857),(183,257509664014224383754369138696),(188,1842034377115516977),(189,436899745416683537),(190,548888),(191,11363433067675876753413),(192,117110606135443),(193,628946084066479763373568934022),(194,2676414768329786937942740739799457136627990552),(195,732933046702085125956226564104),(196,1441214007192264721),(199,13577366650331427348521),(201,1315075283132653572),(202,1315079681447600132),(208,810742502202318980),(213,32038674249289998237229062),(214,973058653721318497156032217154),(222,1035923583082487942),(224,1589839394113216572),(229,1121523314164293758),(230,126455716831369),(231,4685752250888028946452),(234,122113314269304002955354144),(235,1153045214162182304),(237,4605621133465306571621582010157976594623422468),(238,4649056922773817245740),(240,1261030437329993745),(242,1333122667058069521),(243,9445872506202890715286),(244,92369110876200),(245,812186591862011579436510543876),(246,102266259734690),(248,1387137825576951828),(249,9187518942350196154393),(256,7139717697535322519705594347487264),(258,309519165554831896453243502624),(260,1139534965237276850),(261,12101532530699741110277),(264,7969961801733610045576),(266,1711436586065436741),(267,3579082731498989207584),(268,13577312602188096593959),(270,210015244754991),(272,594274089346039146732810502280),(273,1148541614400569430),(274,72846599139315178533879943),(275,76775645027646455489872070),(276,5172608729973542781193851900149892),(283,314470925970277394523451949088),(288,89464680084040120937947153),(294,31435023104301719850483720),(298,9335137981520325779596),(299,14020088513048997437500),(300,25692699239116721896062996),(301,1139547610023633044),(305,8855419053362740609158),(307,3210048743341513973782),(312,1072087508048020365558646218760),(317,1139547610023633084),(318,1013427024415604872),(321,7674732831760427630725),(322,1044962122311327879),(323,16980435107),(325,140204377301196),(331,9408979025202364735701),(334,1892404),(336,1044962122311327951),(337,34156213156237183216386073),(338,12101528030948404568089),(339,111225861386506744732450857),(340,124258908332187),(341,628946386297930151885222052014),(342,11843278096073809494041),(345,115465624213973144286584902),(351,436896997912608790),(352,307041169708493863709477290050),(353,569517707998579912017085382804),(355,1022569908321504767206054109193),(358,7261637493191042538686624377397346),(362,15238055567002373709911),(364,140200551743650),(366,6247192628587318973648626002313222),(368,139648111247486),(374,138552828133500),(377,80273342496835),(380,22951944259),(381,138554573168781),(382,887298196832829572),(383,9297969744653746610197),(384,950348591616016516),(385,124804368744580),(389,1459212463857246212),(394,116561924366468),(403,812187197062890234389511913540),(407,69826572509271),(408,34153925476212827893211156),(409,8486475169637499846790),(411,138546787311701),(413,37782732329133344192692262),(421,9298280541963483578465),(423,15053020595190753755202),(425,923326993851793540),(427,123709353918617),(429,126039076547071979991506965),(430,193520556695584),(432,99143871166979901547937796),(433,9297969753452591710356),(434,131955690741894),(441,9298240007364391731348),(442,1441220603255398417),(448,115465033918169381509677135),(449,4685981958660562739248),(450,1842030525603495980),(451,15680227902597896912910),(452,2109610783327867051223565520248840),(453,42207532655818064223487422742362464392),(454,140203303690415),(456,131951194325124),(459,932349587209011350),(463,9297848144166682435708),(471,102762605791365006471888902),(478,594278926303732227210487120008),(480,140204713124028),(481,1139547611097104552),(485,20771459326487225480858085001590751248),(494,981902380739747986),(503,314468810091757570052927594521),(507,1121514519010779269),(512,1085481873164501165),(513,12101573063096387575833),(516,14021056788619625930829),(518,10920940892388331929625),(520,14020088513050473570349),(521,8523368657784918950023),(522,123709488275652),(530,120411020501140),(536,7674566190327542120583),(537,1139510222265680012),(541,9445881522748665733282),(551,11363937490076401287193),(556,876630),(575,136905372737751),(576,72846082454832482526281868),(577,2515298597341762042042911885500482),(580,92368641335345),(582,1121528813534683332),(583,139104932864213),(584,54500498020118270004719266001252843526),(585,11806479219254102499369),(594,108203030288100962167283753),(595,114859317102682050759401492),(597,16711122996),(598,31133049971380634846961686),(599,31133049971388881184170004),(600,10920981424784978264089),(601,6652887866915944311476880993730564),(606,3579082704007507157012),(617,31058091872988832152401219494363735365369504915460),(620,10330559516385485201430),(625,2576175538225075449395465035399212),(626,1720444884832018511),(627,5111783786803857598217099603673220),(628,1085469776657268881),(629,508960088233680928),(632,8892344070006422151333),(634,1639371844329504812),(635,1639378441399410732),(641,127248630033377119743320089),(645,16644841598),(646,1135039063399170220),(650,11843381705806361255968),(656,13503521126143398363182),(659,34156213174242234534854688),(660,309519165997544756919495245870),(661,314474552969025094856703647780),(662,140204444541135),(663,1481734860644581396),(664,9297969753452591612049),(665,1144046262788145326),(666,1144045712428351662),(669,8195039380925048233427537897537589),(672,508960086958481428),(677,1387155418434150425),(682,139104396042404),(691,1860053722890649650),(715,1144046262788087982),(724,34156213156237183216386080),(726,1139506374109200529),(737,13208364209916567248966),(758,1751936540138848260),(759,3481897),(760,14499438108649850052614),(762,7674638263316085088398),(763,15385147558008749203476),(765,1823994134176776196),(766,1842008532686258180),(768,9187235200177556226069),(770,27808430103891370167140360),(771,4612100396326377136148),(772,34156139369251541321482288),(773,31435023104301719850500104),(776,3318031),(778,3481873),(779,106690655276233193636855816),(780,138000454697110),(781,16644759756),(783,3579028660811978711062),(788,3514649),(789,3547417),(790,14497259653),(792,3252517),(794,3350821),(795,9150274191577006022788),(800,117112082825237),(803,3547433),(804,1769972931565568044),(805,14352044320389790793794),(806,137454121820307),(808,1819512527466643500),(809,140754468946101),(810,277330607474187983474303238160),(812,307043285808320561773151920194),(814,959364587232329875),(815,1787965337157812228),(818,3547445),(819,3187007),(820,31434358922440823179313160),(821,80273342496875),(827,3547457),(828,3252549),(830,3285317),(831,3318085),(832,3318087),(834,3318109),(838,3481929),(839,12101573076290661130248),(841,14942340130748496445506),(842,262474421489161483201370275844),(843,14610298737421724516418),(844,756685010740740136),(846,1134987379439861884),(847,4169401036213244305413),(849,2271892347914856037619194541916176),(852,4169432573504190054417),(853,2150190453584585897409895756611588),(855,1783483730447679532),(857,2810153),(859,188574768013374),(861,188574767988846),(863,436899745551056928),(864,963850593599782998),(867,1035908187637710950),(874,3514721),(875,1008886589873487968),(878,2941225),(880,3449191),(881,3481959),(889,51177427936563469212387987540404125700),(894,3481969),(895,51177427936563469212387987541813526534),(899,136354073264332),(900,1080947483116970008),(901,1387141674135879699),(904,1745043),(910,119861063303365),(911,6936846554941240811728777253167108),(918,10920940888539839733768),(921,10330568516987066195975),(930,9335137992516583030937),(931,1335320),(934,1013422626436186257),(935,1585329197751697433),(941,33853944816841031409844268),(946,47830903496711),(947,1585335794821406800),(948,1035946675980648595),(950,140204444623064),(951,500914421643819640010504582637496452988972),(952,95118830076052),(953,120411020501188),(954,14497259667),(956,123314344747336099095494722),(958,136903627808789),(961,9297969755651279323276),(962,1148554810352263394),(963,1017921279536398484),(964,136900472274968),(965,83572547723273),(967,89464348038143194538647559),(970,64080337249461892902092932),(971,139104932995260),(975,15384967400829514850324),(981,140199007617064),(987,9445872479810987868322),(993,210015244632123),(999,139104999555234),(1001,1130522268155822230),(1003,1441214007192395808),(1005,9335074909682649972884),(1010,136349240836228),(1012,14429888659),(1014,139104932995240),(1019,1044959372659425413),(1034,465527381693886843984203389445086791122948),(1040,15089828501747556081668),(1046,1711436585125765173),(1048,10330568516986596392967),(1059,188023401275474),(1060,1540287703248683087),(1062,29319845686869884097708052),(1063,154487894016032),(1064,210015244755006),(1066,633901772974222062693268299925),(1067,26296350424615403810635796),(1069,3210048738393241862152),(1070,11363577188362316300313),(1071,3383639),(1072,2810185),(1073,3800421129737895854088),(1074,3416445),(1075,4612194978516762591264),(1076,4612235516962065219661),(1078,77380439978837199902269574),(1079,1071984270166614182),(1081,140754468946161),(1082,136349105725449),(1084,4169401032364349661204),(1087,1387141674538803220),(1088,138003206545556),(1090,140204713017569),(1092,3383679),(1094,140204713124076),(1096,1067469668241768532),(1098,209460992016416),(1099,2271904730338006202848682145497134),(1100,4169401048307872243732),(1101,3579082729299630096406),(1102,3137889),(1103,210562986934304),(1104,1148557009912398040),(1105,3121461),(1106,197369250111570),(1107,3416405),(1108,4685752250888029077524),(1109,34156213156227836696403993),(1110,2892097),(1111,176478126473248),(1112,1445688469291941924),(1113,3449173),(1114,136904701411492),(1115,237501021814816),(1116,11807303344999421444116),(1117,1148557009912430780),(1118,3137857),(1121,855768601864618126),(1122,115464148397858562643484718),(1123,3137905),(1124,8486011239495138730032),(1125,1153060609539842216),(1126,262470492037476332793191841836),(1129,3416373),(1130,1153060609002676412),(1131,1153060606586691772),(1132,29319845709414273399390228),(1133,117111143162004),(1134,3514709),(1136,3383655),(1137,210015244476478),(1140,1715904446934171668),(1141,37783433282875301464260644),(1142,37783433282875301464145940),(1143,127558517137613),(1144,8855482114753982767310),(1145,911158024905830677678376951847),(1146,136903425425432),(1147,11843025890646184722440),(1150,18135842811238431282331656),(1151,628941247698974383220416757902),(1153,122113314269300151577575456),(1154,34155733486817281692606484),(1155,3449175),(1156,210562315862086),(1157,3449161),(1158,13209409119247219351639),(1159,31435650392705809076453384),(1160,3837359660480604667912),(1162,1540287703248216083),(1165,756695457309204614),(1166,9298240004618700030148),(1168,3449129),(1169,1711437685778513980),(1171,4612235510914415722556),(1173,76171182117836391251017861),(1174,11990861078954968186946),(1175,4169428084752466501714),(1177,1139538264241840292),(1178,7674768860557446594696),(1179,139100905914530),(1181,4686022487209253781536),(1182,136897586765848),(1183,137454121795771),(1184,202866405638224),(1185,3121495),(1186,3514711),(1187,131956831232041),(1188,4686035998007800537158),(1190,37782916796576829731733536),(1192,3579082729299630407712),(1193,117661570228358),(1194,8194407948684001405658753210286112),(1195,2287666510258040471572),(1196,1585329197751697440),(1197,136905304703000),(1198,4612235510914415558688),(1199,1153058409375523029),(1201,4612235516959112167456),(1202,1711436586065731629),(1203,14362927238),(1206,3514697),(1207,2695465),(1208,89469365773264254690205732),(1209,14430150853),(1210,1071983720074371111),(1211,1044959372861153413),(1213,4612235510913945960508),(1215,563000536660877337),(1216,54407860551667615931891737),(1220,8892253977669620867212),(1221,136900472373288),(1222,120409141018772),(1223,1017933926738911410),(1224,8892371094902989766861),(1225,1441205211099373585),(1226,38388006967749042185756720),(1228,277331515939624790701357154348),(1229,1639371844329504829),(1232,11363577184513824161817),(1233,103915996954786),(1234,15385147558010427047996),(1237,1589827848435712068),(1238,1787965337627672585),(1240,131956831748201),(1241,137451705696443),(1242,137454121795751),(1243,15384967400829044949012),(1244,1062963875027648657),(1245,8707709976289488437393),(1246,29319845686869884097691656),(1247,210015244238899),(1249,10330559516384881221654),(1250,6493974575108024533128),(1251,1261030437799796756),(1252,1139538264241578148),(1253,4685981958110806417416),(1255,13577312605487772336169),(1256,1265559329550417942),(1257,1153061709319880894),(1259,8523413689382341042342),(1260,563003285439946777),(1261,140754468323490),(1262,3449113),(1263,2629913),(1264,1441221702901375008),(1265,1261037034869563397),(1266,10330415389651463372805),(1268,15570935971),(1269,139654687866904),(1270,1337626268631859208),(1271,118761551200325),(1272,1720444884832100455),(1274,38388006967750141697196080),(1275,314473646385444449813093171270),(1276,127558852591782),(1278,1153060609002422434),(1280,1080967826297438376),(1281,314470321470415540720478142508),(1282,15385147558008749203492),(1284,1860043827621584934),(1285,130857454854319),(1286,9335137995811695263889),(1287,436893148346974225),(1288,13208422760010325221446),(1289,4649079464411789738028),(1290,307041169708493863709275947074),(1292,9334836222201068519572),(1293,13208364209916567371863),(1294,1720444885033427047),(1295,1080981565830127687),(1297,12101951378660031537177),(1298,153933305774097),(1301,572017629976723488),(1303,10330415394599735599109),(1304,11363757328498919055401),(1306,131951059410985),(1308,1080961229026295973),(1310,38387453524891685070815270),(1311,132506655056079),(1312,138001461330070),(1314,1720444885033402430),(1315,138004548583588),(1317,13208440776058102145091),(1318,16644841676),(1319,1878069772278399029),(1320,1261030437799796758),(1322,208924121587772),(1324,1711436584052031547),(1325,14094753694022032130095),(1326,532378596029967657688230993928),(1327,103366241058964),(1329,208915598639163),(1332,139654084812974),(1333,25636626539),(1335,118211795779732),(1337,12101532530699875459097),(1338,188022327025683),(1339,8486358055704008507529),(1340,1441221708136013856),(1341,108312969494662),(1342,42207877481547381159018757182532493448),(1343,118211795386437),(1344,257506036793989630105254789128),(1345,257506036793989633953746812936),(1346,115465402853036562720612384),(1347,118211795779765),(1348,118210252128422),(1350,8892262985418631422092),(1351,1139515171947372722),(1353,1819512527466668073),(1354,1085495069049110703),(1356,108202698242201285109817351),(1357,1072113504565287500310502473736),(1358,508939744919584785),(1359,1139540459775164578),(1361,176480140083262),(1362,465523892308099012833568045482388725547052),(1363,210022760964218),(1364,99143871166979902219583558),(1365,7674638256168252850309),(1368,1540287703248683030),(1369,2515281262251871051044695214489666),(1370,4686035998008135876640),(1372,118211728097364),(1373,136903627808916),(1374,436899745416740896),(1375,1585335794821406752),(1376,15089733919008555704326),(1377,3579028655863706583048),(1380,15385147574503235821645),(1384,210015244755054),(1385,923341288442593425),(1386,140204713058509),(1387,7674638264415596716172),(1388,8892267488468502978700),(1389,6493974569610130817159),(1390,1148554810352271576),(1393,886471457437845056170932953120),(1394,572019281995890755),(1395,1117012568382750917),(1397,9408961004756541432034),(1398,1711436586065690677),(1399,1139548160853377249),(1401,38388006873161903863463958),(1402,1724948484660625468),(1403,4612122918174348247072),(1404,227056064061522),(1405,732948758678933967724783665156),(1406,1612350795918622799),(1407,1720444884228038718),(1410,96725429033764857116467232),(1411,4686036001307006525525),(1412,136905037242564),(1413,972895731307823254),(1414,136904701427847),(1416,1720444884227874895),(1417,33249297426094277419122710),(1418,12654934865557425012774),(1420,61147003104704681136571173945312116802),(1421,137454457340082),(1422,38387896287281850679427104),(1426,1950091627557437460),(1427,12101532525199028715525),(1429,972895731106570390),(1431,7674566194725924208775),(1432,117661570228367),(1433,1148554809748234456),(1434,140754200355032),(1435,1148531168368721960),(1437,1139543212446990500),(1440,1711436586065559597),(1441,193520556802127),(1442,7674638256168252833927),(1443,118761551708313),(1444,14430150809),(1445,117112082899092),(1450,2695489),(1451,13577312605488242360361),(1453,11363577188362718978073),(1454,4685968444012920029216),(1455,8892253978219376681096),(1456,139104395993269),(1458,75264524619575474135564420),(1460,17282053276058649830957140070461866009),(1461,140199679279254),(1462,4169401048308677681177),(1463,17114833137),(1464,139104932995288),(1465,14497276117),(1466,11806479210458009477145),(1467,87970863480893),(1468,1144046262788145329),(1469,124808865546388),(1470,9408924972660920205478),(1471,1153058409375604949),(1472,887308094182588581),(1475,1711436585126035509),(1479,15385147560759206117436),(1480,981897982155882520),(1482,9445881522748464136354),(1484,15385147558008279416877),(1485,981903480318476494),(1486,34155991763780351859884040),(1487,1711437685778513973),(1489,119311306506264),(1491,1080990362929848399),(1492,1044959372592316565),(1493,9187559531922454118424),(1494,193520556802065),(1496,127558852722851),(1497,136349710721158),(1498,193520556703761),(1499,16778936483),(1500,13208337187768711299079),(1506,34156213156237182008426528),(1508,1008926177124515936),(1509,419248647526212502388084480795719975976966),(1510,118211795386501),(1511,140754468831411),(1512,130303739035796),(1513,262472305979671137239970709570),(1514,6247145584145743035067464222392326),(1519,9335169525961855860924),(1520,38388006967746290587762736),(1521,129757539246117),(1523,1544748417559986184),(1525,1337602078235050020),(1526,116561924366485),(1527,8707908162161353261224),(1528,9187491977934352736390),(1529,1842030525804879918),(1531,2150190453584401461496005454520324),(1532,1121528813870391512),(1533,1441205211233648665),(1535,1387207095547764772),(1536,10920940892388331913241),(1537,1144046262788145343),(1539,3837359654980496269320),(1542,136349105791001),(1543,13209409048328719360087),(1544,4686036005155767115863),(1546,15384967400829514850329),(1548,38388006967746290587762729),(1549,1441184868859060241),(1550,14130701413602044952663),(1551,188023401308247),(1554,1819524075560099884),(1556,13208422760010325221414),(1557,15237582624166152822822),(1558,14647097636781151133702),(1559,8296352310013454361379438493581316),(1560,269902968640626434002379194434),(1562,1216014784571498502),(1565,14094452012774811754606),(1567,1720513054888566887),(1569,169883070341230),(1570,13577312604388730732561),(1571,208915598762037),(1572,1044962119089774742),(1573,208915598770235),(1575,124807321796758),(1581,1387137825308483604),(1583,89464532510089730620424200),(1584,108099036648620036),(1585,119688268305299409180672066),(1588,98967322140813),(1589,12101532534548031938567),(1590,12101532540045590077457),(1591,132506990731460),(1592,76473118397796776538341508),(1593,13577312604388730732585),(1598,981897982156013608),(1601,8264952076524132671509),(1602,1139543212446744740),(1603,8855247886883912065045),(1607,12819202210),(1610,1657456062096015377),(1611,382835106928304134),(1616,123155436830816),(1618,72846340961457692071968918),(1619,13577375657532561621039),(1621,16644235396),(1624,9187487453986377342997),(1627,1384500),(1629,1117016417277452433),(1631,13577871053491303743529),(1634,3023169),(1638,17114792140),(1639,76171182117836391183908996),(1642,140204377383116),(1643,2150158273491163044391430960373764),(1644,188023401275477),(1646,1153061709319626942),(1649,2535563671855448907461402672087084),(1653,97868280283286),(1654,9445818456959042035872),(1655,15680241429891131383856),(1656,120407261872268),(1658,93098061247583763556368388),(1660,136904700387367),(1662,32039855016569794759639046),(1665,140754468946125),(1670,127558852419759),(1672,136354877808745),(1678,9445818463007429484711),(1683,633898146602654644319360024744),(1684,8707908162161353302184),(1685,1121519467081941204),(1687,945824577910272768729101647916),(1689,136904633532440),(1692,626467785914823264191076696196),(1693,127005539819670),(1696,8781695141208057888974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610774 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c3bb84171761 0x13400084cb13b2 0x125c1f88362828f 0x1cac2768169092a) (w 0x19dc432899315da 0x160456887290e42 0xae421187490ec6 0xd8e47a81f78002)) (q (w 0xa543b18af515a1 0x1e14265812f0a1e 0x13400082b90916 0x143c3c28363088e) (w 0x4bc1498147009a 0x51e1a584cb0916 0xae4502872115a1 0x3146218278874b))) (q (q (w 0x4ac1e983db87ea 0x1d8c1d284470ea2 0x62c02680010572 0x26621d2c48b092e) (w 0x29542cf847906f6 0x110422488650daa 0x2ad4390872705ee 0xbde2c08ad10a56)) (q (w 0x1bc1fa80c511f9 0x1fbc3d1812b07a6 0xdee0b184970316 0x2c6c21bc4370139) (w 0xa1453d826d07b2 0x58c0a582f706f6 0x78c0f783a513b2 0x125424b8bef0316)))) (q (q (q (w 0xa4c14a8b350a92 0x14941a582b9028e 0x13400085370f0a 0x132c245812f0a1e) (w 0xe9c11f8526828f 0x52e18987a10ff2 0x25da17bc1f30f45 0x1fe21a5c4cb0916)) (q (w 0xd2c1bdc7a103e6 0x44ec81470526 0x27641bd43a5809a 0x2f521bdc04d0002) (w 0x30221ec275018e 0x19341c88b0d08ce 0x170414983a506f6 0x14b4265848b025e))) (q (q (w 0x11cc0a38b350bce 0x19341a5839086f7 0x7cc3d843a58916 0xa4c1bd883d099f) (w 0xd6c4d2437b828e 0x273c30386f906b7 0x1d44223823f0572 0x428783a50a87)) (q (w 0x122c09785c1009a 0x1d742398b350bce 0xdec3a48761028e 0x153614984cb052a) (w 0x1bec182890b067d 0x131c4e787730a9f 0x150c18b80c1074e 0x15340068005161a))))) (q (q (q (q (w 0x1d743b08749047e 0x2cd42f3852d06f6 0x1340008293052a 0x122c097850f08e6) (w 0x24721bdc1470996 0x131c1aa8b570a9e 0xd8c3a48229074e 0x1341ef84231756)) (q (w 0x132c245812f0a1e 0xcac006837b028e 0x11cc6958b0d062e 0x3b45c8436386f6) (w 0x19340fb85910a5a 0xd8c1c882950852 0x4bc2878473009a 0xdec0a384cb0916))) (q (q (w 0xd8e14a876083ef 0x520fbc29303ee 0x4fc2c8852d01da 0x78c0ef848b0c9a) (w 0x8a2076c04d09ce 0x2c34195859708ce 0x139c0ef80ed0722 0xa4c0fb81170852)) (q (w 0x122c0978473009a 0x7de1bd81470996 0x14ca114c50d17dd 0x15d466783510b8e) (w 0xe4413683d91892 0x7dc20b8285021a 0x51c265848b025e 0x101c011410d86f6)))) (q (q (q (w 0x7de265848b071a 0x101e41e89d90ff1 0x27644b185810ffd 0x101c24484cf02c6) (w 0x8ac18b80a9030a 0x7dc299822716f2 0x2fc097841d082e 0xd44478810506f6)) (q (w 0x51c24584cb08e6 0xa4584850909da 0x43418888b50336 0x22c20c2c04d0002) (w 0xae44b182f10abe 0x149a273c163099e 0x1cac38482b902ca 0x143c24484e706c6))) (q (q (w 0x66c0c584ed025e 0x108c0268001116a 0x1424113802307ba 0x12e40dc83111612) (w 0x132c002835112a6 0xd540a380bf0916 0xdec0868007030a 0x28d447b89928913)) (q (w 0x1eb439e82b90f16 0x66c0c58489107a 0x68c0268001116a 0x89c01183dd0846) (w 0x6e41888b090a12 0x141a889530972 0x51c05f848b0996 0x434003818506aa)))))) (q (q (q (q (q (w 0x6e451c815106f6 0xa40c289530972 0xc4447888b50336 0x132c2458351020a) (w 0x434002814708e6 0x616203875c820b 0xdee1b185430e91 0x133c15c89d90295)) (q (w 0x143c0c2837b02c6 0x125c276892b025e 0x41448e8a7b0526 0x1c0a384cb0916) (w 0x134000810d000a 0xe340114105852a 0x51e1ca8226821b 0x52e265848b025e))) (q (q (w 0x141469c84650015 0xca42cb81df17de 0x132c245812f0296 0x52e0268293020a) (w 0x29605d81f30149 0x272428382031175 0x52c0f9c8a103ee 0x132c2458293014a)) (q (w 0x7ca052c105050e 0x52e14384cb0916 0x1f7c14983ef0f59 0x52c41f804d0002) (w 0x294404875d0ff2 0x414026811d08b2 0xa4c17b40a5852a 0x19344bb83908297)))) (q (q (q (w 0x14cc0ef8bef0b4a 0x105c4af82850542 0x122c265804d0526 0x1d4c0a5880883e7) (w 0x52e0268105023a 0xa540a5829703e5 0x132c245812f014a 0xa4c46540a5820a)) (q (w 0x414052812f8bb6 0x9b41ec8b1a814b 0x132c245828514f6 0xd440028182820b) (w 0x22d448e82070342 0x52e265848b1612 0x2bb426385030e29 0x206c2c08183847e))) (q (q (w 0x20743d288170eaa 0x157c5f541f38836 0xae411f81831802 0x167a0c1c001098e) (w 0x80e2c082791146 0x1fe441f8c870572 0x344101426d8002 0x60c04d42038572)) (q (w 0x191c11089708307 0x167c4b1871b02ba 0x24f411f8581098e 0xdbc63481830ec6) (w 0x26c136848b123a 0x81c0d083f70052 0x2c2427688b50316 0x13426582950002))))) (q (q (q (q (w 0x1e8410187b28307 0x179c04d81830e92 0x414a81f3166a 0x6841fb818b09da) (w 0x22d40268b09040e 0x7ce35487388307 0x23c406884c70152 0x1e9440b87550fe2)) (q (w 0x3434505822b08a6 0x16341eb893f03da 0x2fc24585050016 0xfdc6348001052a) (w 0x2c2410381a10052 0xc5c26588b5009a 0x103c14440298652 0x8c16c81cb0ae6))) (q (q (w 0xa40c185b5071a 0x81c05f84cb0916 0x2cd2011cb09116a 0x132c25a81f70b8a) (w 0x8c25a81470916 0x122c58488b5040e 0x179a011c4cb017e 0x2a014c20908a6)) (q (w 0x5440f941478622 0x1d543f880d1098e 0x2742ee87a5102e 0x15d46948bef03c6) (w 0x1ec04583d906e2 0xbc0a38391062a 0x2cd414080290e3a 0x1340008295050a)))) (q (q (q (w 0xc5c57584b70046 0x122c26584b50652 0x131c4f684b08053 0x205c3aa823f00de) (w 0xc5c014841b0f4a 0x122c25b84b50346 0x8c18284cb052a 0xf2432c81368053)) (q (w 0x1e7c1f383eb0572 0x3443ea8689114e 0x22e40b87a5098e 0xf9c1f582b90905) (w 0x12c431f88a70f3e 0xd1418b84b90346 0x140c37d808b0806 0x8fc068806f098e))) (q (q (w 0x1e9440b87550fe2 0x122c20d84170faa 0x17042cb408b8996 0x2fbc08281df0fa6) (w 0x134265848b092e 0x11945e44137966a 0x89c0ef8596828f 0x51c2ee8b330452)) (q (w 0x2cd41ca813706e2 0x44c014850f0116 0xa5422c8023060a 0x4265848b07fa) (w 0x29a2011c0a5009a 0x1774114802983be 0x2cd402684cb0916 0x200408e85e68117))))))) (q (q (q (q (q (q (w 0x22e1b8808a826f 0x4dc045802917dd 0x132c14a8b350916 0x157c5764029809a) (w 0x125c13a84ed0117 0x23740c586650e32 0xf1c1f382590d62 0x1c7209bc2b901a2)) (q (w 0x4dc3f8815188ce 0x175c40d87551002 0x122c01488a10a5a 0x13400084cb052a) (w 0x4340a54029966a 0x24741a5835507ba 0x1c05f84cb0916 0x13458482070342))) (q (q (w 0x1774400410d916a 0x1c6674183823a 0x2742ba83a507ba 0xd441ac822903c6) (w 0x2bac0dd828112a6 0xc1401484b7096a 0xa5459a8183021a 0xa602684cb0916)) (q (w 0x78c1ee809d1369 0xd6418a8229000e 0x107c5f8814b06a2 0x12dc0dd84b5009a) (w 0x272086c48b0996 0xfb41148b1b03c6 0x21b40a5835106b2 0xa0421484cb0916)))) (q (q (q (w 0x134014810d0bce 0x132c25b81bb096a 0x26c40d409d8916 0xf741408b1a821b) (w 0x333c0f18007027e 0x6e41a883590452 0x132c24584b9044e 0x8a2003c41f009a)) (q (w 0x165c0ef8bef06e2 0x132c245814b000e 0xdc40a54007809a 0x165c0ef8bef0452) (w 0x15d20e5c4cb0916 0x4dc09f87f107da 0x2474114830503c6 0x89c0dc828106a2))) (q (q (w 0x1c3aa81cb0972 0xa4265848b013a 0x1e0268001021a 0xc3449580ed0721) (w 0x122c18281370fe2 0x43402680010996 0x140c37d853e813b 0x27458484ed098e)) (q (w 0x1e9411f850f161a 0x144a9409d902e 0x2c2445a82070342 0x10a2076c52d009a) (w 0x1d5404e80ed02a2 0x1c575852d0052 0x1c23084cb0916 0xd12003c0a50046))))) (q (q (q (q (w 0x18fc344818719f2 0x1e8c263806f182a 0x11840a5409d9012 0x107c3f7809d060a) (w 0x1c3a988010572 0x8c014804d0002 0x1e14a80a5021a 0x235c5f6816b0291)) (q (w 0xc14017809d055e 0x2ddc13c409d8fde 0x2a0c31f815d11a6 0x62c63480310392) (w 0x131c04e88b518e2 0x107c3f780d100de 0x1e8c3a98801047e 0xa5408e81831012))) (q (q (w 0x122c0118029000e 0x29402680010996 0x149429883be800f 0x34a42a984971a4e) (w 0x30c17e40238916 0x329413582a90376 0x8a014ca9503da 0x328401484fd0af2)) (q (w 0xc341f883ed0626 0x132c3f6848b0efe 0x1e0a011c41f009a 0x19dc60d873902d2) (w 0x31a40188aed0e36 0x22d45b284ed09fa 0xae42c080231612 0x107c3d28755103a)))) (q (q (q (w 0x1e140268001052a 0x8e3f6810d0916 0x1c6c3328cb104f1 0x1fc415c858115da) (w 0x2bb2014c001103a 0x5ac3c1409d9146 0x62c63480310052 0x22d45b284ed09fa)) (q (w 0x122c3c2804d1612 0xa601187ed021a 0xc624b84f11a4d 0x1fb40b5804d0f05) (w 0x13f427d8bed005e 0x132c02685e10062 0xa543aa40318916 0x1fc42658801026e))) (q (q (w 0xc1401180310916 0x43f6810d0052 0x13f43c140c3809a 0x1e52076c4971752) (w 0x2e0401a81fd1236 0x49439c815d01da 0x1bc33786231836 0x1d54641802f0f3e)) (q (w 0xae40618295050a 0xc1401887a50fe2 0x426580230052 0x1fb4086848b009a) (w 0x125c21b81048047 0x132c0f184fd092a 0x2f22014c48b0f0a 0x7b427d826b131e)))))) (q (q (q (q (q (w 0x13451f802917de 0x1fb424584cb152a 0xa60118bf90efe 0xc62ca8435127d) (w 0x12d4018838f1791 0x2fbc0f684fb0a92 0x1343bf848b152a 0xf4c28783da8063)) (q (w 0x2c341958011096e 0xc343ba86d70376 0x62c01a81370fe2 0x13f424a8497060a) (w 0xa44008b350062 0x122c3c2881d0eaa 0xa543f6810d0572 0x2fe402680010996))) (q (q (w 0xa4c05280070046 0x8e1db8484800f 0x59463682710d21 0x444209402980da) (w 0x13604582748063 0x46c4d682bf0d2d 0x268c0a4408b818e 0x149419484ba814b)) (q (w 0x2dd445e88508187 0x114038830081db 0x105c1f94045825a 0x90c507407187a2) (w 0x11042c18926820b 0xae41ad8606826f 0x5b4597413f888e 0x5400882628297)))) (q (q (q (w 0x8e0bb802282a3 0x2fea0b6c5170a51 0x141411141838cee 0x229c1d74187911a) (w 0x78e28f8b5c8397 0x1fba0f9c2b112ad 0x26b409141f793b2 0x75c22a815083fb)) (q (w 0x16044b142038046 0x88614780008413 0x2bc04a8a010291 0x5a4019802b0506) (w 0xeec397402b80fe 0x2be26a8b7e8067 0x2aa2111cab50f65 0x3a45e6422789de))) (q (q (w 0x8ae2378b368453 0x212cc0070f5d 0x9ae15c826381d6 0x1e22038c30d00e1) (w 0x1ec403887a113b2 0xa3c4c0426d9316 0x1e843d88281888e 0xf145a542838f12)) (q (w 0x129a147cab1050f 0x1a341a284bf061a 0x188c313802511a6 0x26b406689e511fa) (w 0x1e741a786971042 0xa5e15c835f0f52 0xa3c14b82871091 0x1e9c48a831d02c6))))) (q (q (q (q (w 0x110410b4287800e 0x20844d689e4851f 0x1a5c0fe834f0d2e 0x1c6431586d506ba) (w 0x1e7448a82870e36 0xc74147835f0f52 0x7f600387a702c6 0xa1e08f808b0245)) (q (w 0xd7414380f3052d 0x217c31588650d9a 0xa3c0fe86bd0d6a 0xd7c3d4879d063a) (w 0x7f60b180070f4e 0x10c2143c79d1359 0x27c397808302d2 0x27e02d84790732))) (q (q (w 0x159400e884903b5 0x17dc13a82790882 0x19bc42f88d310ca 0x1aba0edc2b90cda) (w 0x199413a81f104be 0x84c04f82870db2 0x1e9c0ed8b7505e2 0xd7c15c8163000e)) (q (w 0x27e079879d0f52 0x159412f82131549 0x22e42208b7505e2 0x17dc42f867504ea) (w 0x188c310862911a6 0x4920f8c1630572 0x1a640f8811f013e 0x7f406280e901ba)))) (q (q (q (w 0x1e9c3d4879d02c6 0xfea04fc35f000e 0x108c07280dd861a 0x262c3d1809f0e92) (w 0x27e141826d0f62 0x40fec2b90c0d 0x3143d8844701c6 0x38c07287a081c7)) (q (w 0x11942358c7c81c7 0x11242fb426d813e 0x98c141c62303e2 0x1c3d387a90f3a) (w 0xa043d0826b0f46 0x27445c4287818a 0x74295409d83ea 0x233427185fb0646))) (q (q (w 0x76c178809d184a 0xb4416984410892 0x160413180ed156a 0x3d4079822b0f66) (w 0x9ac143811f024a 0x1e743d182810f42 0x31400387a70f52 0x38c3a4826d02c6)) (q (w 0xb0a071c7b1013e 0xe9c4d541f5808a 0x9a6134800084d7 0x216a140caf712a1) (w 0x492045c8570116 0x7aa0f8c16303e2 0xe6c1ae86d11216 0x17b42fe867b069e)))))))) (q (q (q (q (q (q (q (w 0x3cc3b281f1019a 0xa3c14084490116 0x7ae15c831d02c6 0x119c42f88150f65) (w 0x31f436686d3070e 0xde41cd835d011a 0xbc430786970426 0x76c03589ad16ea)) (q (w 0x3cc0f580650236 0xa043b284490116 0x1d2418e8163051e 0x1e9c3d4879d0846) (w 0x23615c83df000e 0x7c40ed809d05e1 0x23341a78821019a 0xb4416984410892))) (q (q (w 0x1ecc111858101da 0x1e9c3d4879d08de 0x58c1bc82b9000e 0x112434a808a813b) (w 0x215c44d80c7019a 0x1e740b1809d02a6 0xae400387a70f52 0x160c220895c8117)) (q (w 0xf140458788813b 0xf4c63e87a307ea 0x1ec44c5808d07ea 0x9b43d180e3013e) (w 0x8ac58387b28117 0x22c3d080070f4e 0x9b43d1809f0f62 0x23615c898a8117)))) (q (q (q (w 0x29204fc4290ed9 0xb1400040a581d6 0x3ae13f800081c7 0x2077c26f01dd) (w 0x36c00040e781ce 0x54e146800081b7 0x20edc2650001 0x67400041998332)) (q (w 0x67e0cf8000833b 0x6820f5c26f0535 0xb2400041a184de 0x88e137898083e3) (w 0x2132c9a30001 0x297c000427f8fd2 0xa363298000850f 0x214bc26f0785))) (q (q (w 0x9bc641429b96c2 0xaa61378c868543 0x4720acc26f02b1 0x9bc3c1411d84de) (w 0xb2613782fe858b 0x207dc0fb0001 0x9bc1b940df81be 0xb66219800084df)) (q (w 0x217bca870001 0x15944d04001814a 0x1c3f940a587ce 0x25d41a342ff8ff6) (w 0x63413c4301838e 0x43c08486c08627 0x5fe066817e8213 0x13646988650099))))) (q (q (q (q (w 0x266218bc1310721 0x167c27284490882 0xcda1a2c5810b42 0x63462f4337804e) (w 0x38406c83528697 0x1e3c4b7836081b3 0x131433f85fb0642 0x255415640e180de)) (q (w 0x33406380e10272 0x38603784c511fa 0x19bc44488650689 0xdac27a42ad8cda) (w 0xd1615c85a115da 0xd1438c86d50401 0x278453c83850dde 0x58c070818d055a))) (q (q (w 0x2032070c2b90b02 0xab615782b90b66 0x141c27582af1175 0x2d5a1a9c5cf172a) (w 0xa5440543598a22 0x9a6134865c86b7 0x6442b184a50de5 0xdbe13c8275031a)) (q (w 0x15a023c0470511 0x14e4508405580aa 0xffa02bc5a30b42 0xc8c42f88e10b86) (w 0xec2fe43718a26 0xdce0ce80ea8077 0x2dca1bcc3a91769 0xe363d7837b882e)))) (q (q (q (w 0x2d721c7c41716e1 0xa543d74395874e 0x173c681822a874b 0x1e9c19787b30b16) (w 0xe343d187af000e 0x8ac3f687ac8457 0x2bc3d2422b8f5e 0xefe3d7822b0116)) (q (w 0x1b845bf84bf181d 0x28742888723120e 0x1c3d383bf0f5a 0x1e943d8838d0f46) (w 0x1ecc3d7822b0116 0x8ac04587a508c2 0xcbc3d643bf8f5e 0xefc2eb85e10f66))) (q (q (w 0x1e8c115808b0f4a 0x1ebc00387a7071a 0xcbc22d87a28457 0x219449184470f4a) (w 0x8ac3d08a1d0e42 0xa8a046c7af011a 0x1e943a483a70476 0x10c20d841d0356)) (q (w 0x238461582b3059a 0x156c3e187af0f52 0x44c16982cf13e2 0xa8e3d185110b7a) (w 0x8ec13981f90a7d 0x13dc29f4273856e 0x9dc01282e307d2 0x18041398cf504ea)))))) (q (q (q (q (q (w 0xe1435786ef0c62 0x196c35386f704e6 0x157416982210546 0x27c42de87c30abe) (w 0xcdc3d785110f52 0x862139c22b0f42 0x106c0d587a5074e 0x30a425182cd0086)) (q (w 0x14443d4855b0b12 0x15e402942198f46 0x16cc2b58a41037a 0x13b417482af0b62) (w 0x83c1698ca70466 0x33d401283e680a7 0x1abc31880d11342 0x1e240dec5610ac6))) (q (q (w 0xcdc3d187a9059a 0x9de110822b0f42 0x1d241d381631639 0x1ebc20d841d0f4a) (w 0x2d6c3c442a38f46 0x14c15182770562 0x144424f82210432 0x199433b87a30f5e)) (q (w 0x1b8439088a70e52 0x9cc39286fd0e46 0x8ac3d083370f62 0xcdc0f44053811a) (w 0x6aa0f4c22b0f42 0x10e51e84a30086 0x8820d5c1630729 0x1ca433287af037a)))) (q (q (q (w 0x1b840218721114e 0x1ea428882730e46 0x1ebc3c4822b0f42 0x1d242a582208087) (w 0x1ebc11587a1074a 0x8661d28748837b 0x16cc2ee87a517f6 0x8cc27682e9055e)) (q (w 0xb3c0de8043194e 0x19dc3d781e900a6 0x1c9437e87290cca 0x10e04687b104e6) (w 0x7ec110860104f1 0x10c11d853f03f2 0x1ca433287af0a22 0x1e8413987250dfa))) (q (q (w 0x14dc4d8808d0456 0x9b43d24043893e 0x33643d1405388fe 0x241c3d787ed00a6) (w 0x10c3d6822b0f42 0xdd40198550811b 0x88c5768ce309da 0x146c3d285e10442)) (q (w 0xb4426a808b0a1e 0x21443d7858115a2 0x1e8c05d8337043a 0x8ac3d0879d0f52) (w 0xcc02987ae8067 0x23433887150e46 0xce02187ad0432 0x157c157885d03e1))))) (q (q (q (q (w 0x1eba029c5b71876 0x10c3d680330fda 0x118c2828c7c8067 0x22c05d888d08d2) (w 0xcc3d9822b0f5e 0x22e0688a248087 0xcc3d980430f55 0x1fc07381488067)) (q (w 0x2361d387668087 0x34ec23685e9179d 0x2ee0038bdf126e 0xce01982590f4d) (w 0x292073c39d0a79 0x125424b83050316 0x30b41d740a581a2 0x7a62ae89f0837b))) (q (q (w 0x7ee2ef81f10b65 0x4e210cc7450251 0x1f9210eca2f0bf6 0x88e019807700e6) (w 0x45608a81b719d5 0x95a115ccb70065 0x1aac5dc42338b06 0x97c130819106de)) (q (w 0x131413a82790ac6 0xcfc00d803a84af 0x111c17f401b8692 0xee24f80071082) (w 0x9663ff8027101d 0x23f2130c04101f1 0xa5a136c0cd00c6 0x6640194273837e)))) (q (q (q (w 0xe9c28785a88333 0x200c261877b06a6 0x2024019823f000e 0xd6c3a98163025e) (w 0xa5e11f85a884ef 0x8fc26183a70b51 0x1d4c019851102c6 0x2024003880306b6)) (q (w 0x9dc40742a3825e 0x33bc31342778546 0x226419881250942 0x58c11f84c300de) (w 0x9dc0c388008547 0x1c0c31589c6859b 0x200c1ad8753054e 0x316c12b4331800e))) (q (q (w 0x19b433788e111a6 0x200c3e888050fae 0xd6c3a980d1000e 0xab427683308693) (w 0x344166880f0692 0x1d4c0978809047e 0x20042ee803306b6 0x33143eb42ad84ee)) (q (w 0x9ec40782af054e 0x8fc0038803030e 0x2004019812f1012 0x61e15687ef04ee) (w 0x16cc2d5858d10a9 0x96c20f818709da 0x20042ee82ad0fde 0x1ea0c3c22104ee))))))) (q (q (q (q (q (q (w 0x2ac01581cd008e 0xedc5e78377014e 0x115c0a885050106 0x1dec4ed809505b6) (w 0x1cdc22f812f000e 0x5741ad875302be 0x9dc40085dd030e 0x119c68181508057)) (q (w 0x11e2e7858b19ba 0x3112015c2930055 0x23d43fd407b8756 0x1c07e8768825f) (w 0x31412b40fd883a 0x51e2358146830f 0xbc416882350709 0x7364f08bf305d6))) (q (q (w 0x96e0a982210ebd 0x58c23082211031 0x124218427784b6 0x7ee28081fa8093) (w 0x6742b484db1391 0x77c0fd87cf053a 0x16c20fdc221196e 0x6dc0a88a410a0a)) (q (w 0x98c4c68a1908be 0x323c08781f10252 0x50c0168316836f 0x7c406f82d9050e) (w 0x37c22d81b681bf 0x8840ae81fb0536 0x1f9206fc2210f22 0x2b6413280430092)))) (q (q (q (w 0x76c1448a4d0106 0x5540a240498776 0x323c13280810032 0x1220aac3bb05b6) (w 0x10e0aa80431956 0x25424080831499 0x36c0a1404984ca 0x1cfc02480430262)) (q (w 0x126048815a8087 0xb6c64780890001 0x8840ae804281b7 0x8843c8825b02be) (w 0x2ac10f82888087 0x36c000814f02ae 0x115c0a880830e9a 0x117c13180bf03b6))) (q (q (w 0x54205fc04302ba 0x117c05f83b708ae 0x116c21540bf8086 0x88422b81510046) (w 0x9dc2f1815308be 0x2fc11080df0086 0x96c0af82210e7e 0x88412d81631032)) (q (w 0x2fe2438be28087 0x54206dc5df11a9 0x16c206fc46308d2 0x1a24152414f948e) (w 0xe4426a87e482ab 0x7ee2f080ae836f 0x96e17e87910722 0xc52057c5d9015d))))) (q (q (q (q (w 0x1e441c884d513d2 0x1a2212dc2fd04b6 0x2edc152857f149e 0x2b744af83ed0d82) (w 0x5c07087990baa 0x1b5c18282f30cd6 0x1c363874704b6 0x125c2768b3b0d3a)) (q (w 0x29ec181839109aa 0xa4c01982fd07be 0x13544f483150442 0x5e3f282fd0722) (w 0x51a084c1130211 0x252419b414788b6 0x996003876884b7 0xcda13bc3511321))) (q (q (w 0x2b2419b427b957e 0xab626e875a850f 0x2662166c4df112d 0x5dc10142d989ba) (w 0x5b628c816c8407 0xcda026c2b90099 0xb5c02742f38676 0xbf622383ca809f)) (q (w 0x11218ac58114b5 0xeb4082404582e6 0xa611e8028820b 0xca14cc2990065) (w 0x135c019424f849e 0xcc62668032862f 0xca19dc4d10065 0x94c01942938526)))) (q (q (q (w 0x926124803284a7 0xca123c2470065 0x1dc019407980f2 0x1ce039803280ef) (w 0xca148c2910065 0x6c401941af835e 0x6d60da80328363 0xca0d9c1b30065)) (q (w 0x66c0194197832e 0x7460e880328337 0x682019c1d30065 0x6fc26d41a1837e) (w 0x6fe0df81ea83a7 0x12620f5c2b90505 0xa4c3f242838332 0xd240d082208693))) (q (q (w 0x1f9424a8499040e 0x6de0db80170606 0x125424c82070341 0xd260d984b8840f) (w 0x81a1a9c64104f1 0xdd4481436f89aa 0xdbc149438582be 0xc0c00b83910fca)) (q (w 0xc0e1ea83f8802f 0xe400e88b90de5 0x3444e18279024a 0xabc49b81f1041e) (w 0x18ac33b8791105e 0x9240f6436f8cca 0xe9c65f438d849e 0xe4640c883b17be)))))) (q (q (q (q (q (w 0xe5639386e50565 0x10ea1d2c447170d 0x3a41fc43ad8ba2 0x1fec187c3d1061e) (w 0xf0e22d87ee877f 0xf1627d830d0939 0x300c6218bff00a9 0x143c00680c11086)) (q (w 0xae41a48d4112a6 0x62c0cd81991082 0x125424c84c70a0a 0xd4413b848b1076) (w 0xc3420a84bf06aa 0x20c39f43cb883e 0x198c3148a2507a7 0x3143af82b904f2))) (q (q (w 0x2dec1eacaef1082 0x62c0cc812b0ad2 0xed41e284fb06ee 0x209468884c51076) (w 0xd541a884bf0796 0xf2e20f8421061a 0xf5e39f88750d1d 0x1274323818b0481)) (q (w 0x14dc1eb81d30d22 0xc344dc41d38e7e 0x942594241876e 0x245420681c90352) (w 0x1bc18e89071242 0xa9c2854025854a 0x921edc83b104a 0x1bec1ed40259216)))) (q (q (q (w 0x13ec41d823f004a 0xf2c1ef824109da 0x2094210875f0fc6 0x107c18684151016) (w 0x74c276807a8483 0x1cfc4058825063a 0x6dc01b808e83a7 0x98c04386110606)) (q (w 0x21041ba82b90ca2 0xabc14f821b01b6 0x57c4178c1b05de 0x284051837f047a) (w 0xed427d837700fa 0x184c37d81d31076 0x57c11e80250ce2 0xf7c03782410e7e))) (q (q (w 0x10843af87e30796 0xc3420a880b104a 0xf540cc4087883e 0x12742b48b7b0316) (w 0x13ec18b83770256 0x10841aa8351076a 0x23e043841f061a 0x62206dc6a907a5)) (q (w 0x20c39f83d716aa 0xc743af81990572 0x2dec06280da8333 0x1d7c1e581990936) (w 0x202c412831d0842 0x1054047883b010e 0x36e20f8841061a 0x36c442832f1085))))) (q (q (q (q (w 0x23c41d847d06ee 0xc3420a880b104a 0x144c07340db883e 0x160c576822a81cf) (w 0x66457c870e8333 0x107c20a880b079a 0x49459383608333 0x39c34b8679135a)) (q (w 0x217c48586fd122a 0x1c3c38a87170c56 0x2aa20e9c31d0e36 0x17f434b8683073a) (w 0x86e032805f135a 0x2e1c15782630291 0xe745e982418b46 0xf5c0bb821b068e))) (q (q (w 0x1f8c41783df08e6 0x2f4c0bb82408437 0x11cc03d80e70e7e 0x1ee3f1882f07be) (w 0x217c48589150435 0x1ee03d86f70df6 0x20bc1ef819903a6 0xc74210875f0fc6)) (q (w 0x107c42084151016 0x1ee18e807a82ef 0x39c349863901ad 0x1ec38787170dfa) (w 0x1ee18e87e3105e 0x2bb4000824715ad 0xf3442386b510ca 0x57c39f807b0b06)))) (q (q (q (w 0xbec420817702ba 0x11f406d84ed0a0a 0x1d7c3c883cb06be 0x21c40588250842) (w 0x105420f808f1076 0x90c1044001861a 0x2a4060873f1086 0x254c0258051001a)) (q (w 0x122c1aa83510692 0x21040e883311076 0x13b428282fb0336 0x4ac47782830932) (w 0x105424583510662 0x107c000835504ee 0x6fc14e400d861a 0x107c0008421001a))) (q (q (w 0x1440538c0c801b 0xbec1a489530096 0xcc409588ef0a0a 0x122c1aa827706a2) (w 0x1d7c00681bf02ba 0x107c18684150842 0xb40d0400d8002 0x4006829c805b)) (q (w 0x24cc0cb8a9e8003 0x27bc1a1400d8a0a 0x1fda025c06d1216 0x146198848b0336) (w 0x1ee44481e90acd 0x2bfa038c071028d 0x18f40e340879112 0x211a047c4c31856))))))))) (q (q (q (q (q (q (q (q (w 0x2062054c3c70d7a 0xad443f40c1852a 0x36e1b582ac81af 0x2912073c07315b5) (w 0x20c20bbc2d30a3a 0x66607a832513a2 0x18e031819102dd 0x6da0b7c71d14dd)) (q (w 0x2e0058011002a 0x1c7a008c0350341 0x211c2b283cd02fe 0x5fe22e800a802b) (w 0x65e2838197092d 0x1baa0bcc179069d 0x20ca0c9c1930c62 0x162c146419b988e))) (q (q (w 0x64c1a241d18ba6 0x74e04b800a8327 0x4c004800f036d 0x11242cd876e8013) (w 0x118c005400f8882 0x132009c469075a 0x2a0f4c0d7055a 0x1d5210dc46708de)) (q (w 0x44402c40c18182 0x44619681b500e6 0x22120dac17315a5 0x38c1b942418a0a) (w 0x67428389ba81c7 0xdc4559419d83e2 0xbba121c85f108e 0x41a141c4930086)))) (q (q (q (w 0x28c40e1825d0346 0xda41564107831a 0x167c22582ac851b 0x18467e429f8b42) (w 0xc0e1cd81ca85f7 0xe945c78a630519 0xa3615c8865088e 0x23aa15ac2b514b1)) (q (w 0xc6c55443258572 0x50409880168687 0x2d7c041807300ee 0x20c073401784a6) (w 0x1ce114800b036e 0xb64416407782d2 0x3940da40e783b2 0x5be062816e83b3))) (q (q (w 0xe9c0c7800f04ad 0x74c056400f81ae 0x2a056c16916be 0x94c5af80ad0766) (w 0x16dc04285bc815b 0x74e1d38358810b 0x1414232846b02a1 0x2d5c509849282a3)) (q (w 0x79e00481e68453 0x11ac09d89890015 0x24dc16d809502b6 0x2423281690226) (w 0x56e0e687788277 0xbc3c3802d029d 0xb62d881490ad2 0x53e19f82fb068d))))) (q (q (q (q (w 0xee40da814b01b1 0x3640a441cd8106 0x2a54142802f126e 0x13fc24584c918de) (w 0x119451f800b0012 0x1840d481c4805f 0x4ec0e6800a81b3 0x716004846508d6)) (q (w 0xab20e6c133072d 0xa443af42859462 0x7ca1a3c29305f7 0xa4c42141f384be) (w 0x340c06f425f88da 0x6aa06fc5cf0b16 0x2b943ec41ab8a2e 0x20940a881e68693))) (q (q (w 0x7cc0bc8bc50a22 0x1f8c1fe84590356 0x34423985b50bd2 0xe520d5c11302c6) (w 0x5e418d84790daa 0xe9c28885a9074e 0xdbc45b417985a2 0x20940d98a410b5e)) (q (w 0x44c0d582cf02f2 0xd1c3f185e902c6 0x111421f84730526 0x97c2da83fd08b2) (w 0xce402e4179874e 0x233431586e1024a 0x16f41cd87290e46 0xadc5018b5d1456)))) (q (q (q (w 0x1760b181f3039e 0x5e60bc82931075 0x16c0d5c1690159 0x1e423280ac839f) (w 0x1e60ae81650e7e 0x289409281cf0e7d 0x62c18b8c84839f 0x3443cf8279060a)) (q (w 0xd74466425f91a6 0x234c33a86d91172 0x73c31186290c56 0x1f8c41782d108ca) (w 0x97c337433981a2 0x9140c1425f85d6 0x2b0c23c806b0db2 0x2334324839b0cae))) (q (q (w 0xce40f9825f056e 0x3443f1882f0a6e 0x8344df844e80d7 0x93c04488d31112) (w 0x73c65286230c42 0x30c38380d10226 0x13fc004833b0366 0xcec0d980c30e0e)) (q (w 0x24dc068805d104a 0x210c03582d3041e 0xa4c41787e30026 0x2421f844502f2) (w 0x146c5ae405d88ca 0x15b42d840c38736 0xa4c02e82fa8307 0x58c03c875e80bb)))))) (q (q (q (q (q (w 0x1ca45428ae280f3 0x1720f9c6d90dce 0x1760bc829300f2 0x111421f806b05f5) (w 0x24009884300f2 0x2a7c2b481968027 0x2449b84f90b62 0x12fc009820f00d7)) (q (w 0x11b4421401380ba 0x44c5208d0280f3 0x16d42f484650e0e 0x12dc1948c0308e6) (w 0x17a44ed81b10972 0x12fc23980790b6a 0x20ec02e8d110916 0x17a2009c0090026))) (q (q (w 0x122c4ed800d0516 0x11b441f400d8012 0x5e614c875680bb 0xa2a009c2930025) (w 0x7bc652419795aa 0x20bc1758c250226 0x30940f1420d8012 0x6cc10682b717e6)) (q (w 0xd0c412833b03c7 0x1b6436886771216 0x1b2434284790cfa 0x2854228839b0d8a) (w 0x1952106c7e3105e 0xbbc1bc82b70562 0x1c9c33b86d505d6 0x1da122c8e30e52)))) (q (q (q (w 0x1de388825308d6 0x1cfc43a83a914b9 0x58c2178077049f 0x97e3fd8b490ebe) (w 0x834145c35f0c35 0x1d7c0b1859904be 0x1fec0cb88431692 0x2fcc582420d8026)) (q (w 0x146c1698c25118a 0x1b6433286770186 0xe6c23c86cd1112 0x30c0f188248187) (w 0x11e433386d90cee 0xe6c36186c90d0a 0x1f8c4178a1508a2 0x4ac1a8861a8187))) (q (q (w 0x9141678a890ae2 0x1ac27c820f035e 0x65c4218537105e 0x12fc5a4875f02c6) (w 0x9dc383412b885e 0xa2c09580c283c7 0x65c421820d097e 0x2d243af81630b32)) (q (w 0x752061c0130ff6 0x11440f986850cee 0x2094145812b942a 0x8360b187e3105e) (w 0xefc0db8111049d 0x186c3fd8b490ebe 0x58c2cc820d0e22 0x4c3fd8b490ebe))))) (q (q (q (q (w 0x83603c80c31076 0xc14537811106c9 0x242c0ea8681064e 0x1b6436888250cee) (w 0x161c23c824f163a 0xff41d3820d069a 0x2d243af8163105e 0x30c41d80130ff6)) (q (w 0x102c1fa420d80f2 0x6c425c832d06ca 0x12fc688848b001a 0xf44061883b041a) (w 0x3600984730ff6 0x2c72009c0df0ffd 0x30e1d3812b0b0e 0x32095c2990ea1))) (q (q (w 0x9ac23c400d8526 0x13043ab41b1874e 0x1d7c5d18b46841b 0x9161e883fd041f) (w 0x21d41d4816f1585 0x11ac23280770e7e 0x111c3fd824502c6 0x6da0b7c00d1082)) (q (w 0x414187873f0222 0x125a082c7110c36 0x2c7441241118662 0x11b44218581020a) (w 0xae41d3824502c6 0x111c0b7883b0ff6 0x36149800d1082 0x4160b182b909d5)))) (q (q (q (w 0x6fa0b7ca3f03c5 0x2f340db41e3822e 0x31406380f9006e 0x27745178a51024a) (w 0x97e03787e307fa 0xf441fe81e3041d 0x111c55c41e38ff6 0x1f3408280e106f6)) (q (w 0x78c1bd82ff0fea 0x4ba107c00d088e 0x111c0f1820f06f6 0x9c436c412f801a) (w 0x1bc1c4887883c7 0x20ec263823f074e 0x20ea0cbc163032e 0x58c275816f82de))) (q (q (w 0x95441d420f88ca 0x2b4c06283f110f2 0x5ba135c1690106 0x2f4585416f898e) (w 0x2b4c0a283f30062 0x93c0b4808304d6 0x42c10782af02de 0x58c232861b077e)) (q (w 0x210441283d107be 0xc6004800d025e 0x2f633b862b0439 0x30c41d897304a9) (w 0x93c30d835f0106 0x1f8c41781971086 0x4bc42083df02c6 0xc6018800d098a))))))) (q (q (q (q (q (q (w 0x131411f83a7046d 0x132427c80a48187 0xabc1c840a58916 0x29441d84c70fae) (w 0x234c45386fd0cea 0x271c31186270c52 0x2094068816308e6 0x4bc42080310ff6)) (q (w 0x280c02940a5801a 0x13e42a58c5b1086 0x20ec469888916de 0x271c15186230c42) (w 0x111421f81630fc6 0x4bc420800d01a2 0xc605280310ff6 0xc43af8b490ff5))) (q (q (w 0x40c28280ba80a7 0x2104239861b0012 0x296018875f025e 0xabc36986fd0721) (w 0x131c23984eb08f2 0x2092085c83b074e 0xb2c0d040a5814a 0x13e4637802d006a)) (q (w 0xf7c42081670aaa 0x1d7c097800d018a 0xba016c0530062 0x1b3c1bc873f02e6) (w 0x31bc0c58305136e 0x4bc420855509f2 0x14c1ef80310ebe 0xb641280a5005a)))) (q (q (q (w 0x5444448c3f0b55 0x210c2f481d30dee 0x4bc420847308da 0x20ec016800d0986) (w 0x19944448084806b 0x1c0c37b8297014b 0xc6c33b815a828b 0x13141bc89110db2)) (q (w 0x71439f83a900da 0xc43af87e3105e 0x14c5b78843005a 0x4bc4208035001a) (w 0x5940e2873e805b 0x1d7c0978841005a 0x7d2016c0350062 0x1cec018c1730206))) (q (q (w 0x1d5c014841d01fa 0x251c06280d107c2 0x34ca01ac009000e 0xdec17f80350a82) (w 0xb40038823001a 0x2cec0088494806b 0x135427c88730ad2 0x176c4fe81df0023)) (q (w 0x4bc0068827006a 0xd6004802d000e 0x12c4063803f0439 0x19dc315864702c6) (w 0x4c0e9870311ea 0x130c11f87cd0fea 0x1ff40628abb0ff2 0x4bc00680c51576))))) (q (q (q (q (w 0x1d82009c035005a 0xa8c47a403f8546 0x34009837b0ff2 0x842009c035005a) (w 0xa43a08173073e 0x130c20e80c501fa 0x14e1f082c9107a 0x3f401480310e85)) (q (w 0x107426180c5000e 0x34406f87630012 0xa602e805307c2 0xacc00d831b0ef1) (w 0x1bec47088891216 0x32c1d381d30dee 0x130c068817d07c2 0x256c01483fd08b2))) (q (q (w 0xa5401f401b81a2 0x37c3b140298036 0x6c01482950546 0x5140e9402980ba) (w 0xa428884c3074e 0x7cc0ad40318036 0x58c314862b0cea 0x1c4e38947007f)) (q (w 0x256c3ef882b02c6 0x4c00d80290062 0xd4016812f001a 0x6e1bd87fc8027) (w 0x21cc68e81130c31 0x27f41c7889109aa 0x4c29b801b0bb6 0x6e004812f005a)))) (q (q (q (w 0x492008c5db0021 0x58c262806f007e 0x1d8416488330fce 0x11b4422402984e6) (w 0x6c14a82730052 0x4bc01680350026 0x4f4408400d801a 0x6e3b6881c8027)) (q (w 0xdec3f883fd0785 0x441494029801a 0x242ed89fd03be 0x5445e78a88805b) (w 0x27c2018c8a9059e 0x13b42bf82a7118e 0xc415785b30b5e 0x205c11f808f0346))) (q (q (w 0x4c3aa82a100de 0x682018c02d000e 0x24cc19982cb000a 0x15c42b981830aee) (w 0x44c0a38a8902a2 0x23c0d188a9059e 0x1c009806f047e 0x2140924005902e)) (q (w 0x1bdc31586651112 0x1bbc27b82a70e06 0x69c00282b717e6 0x8fc4098599011e) (w 0x1c00988170a22 0xc42bc875500de 0x2072002c02d0542 0xa4c016800501be)))))) (q (q (q (q (q (w 0x116c0068029052a 0x94407782c4800b 0x2b641bb82ab0622 0x2c27d83b90106) (w 0x306a016c46b02d2 0xd6045803193be 0x44c13284650059 0x1ce4016c4d5000e)) (q (w 0x1d5415c83df006a 0x78201fc10d0b6a 0xfc00d40318062 0x2b6429a85508037) (w 0x5a41dc808309f6 0x15e42358147007f 0xc439c84d5000e 0xa8408682b90b6a))) (q (q (w 0x207200dc7550036 0x6e00d805388da 0xa4a02ec3090325 0x14a200dc8170036) (w 0x14444ca89f5073a 0xb4416980858986 0x1c40887d51832 0xae4029823f021a)) (q (w 0x110c00d8293021a 0x340148005021a 0x2a8c1754005852a 0xec41db800a8037) (w 0x1622d80048053 0x14006845b1031 0xbbc4ef89c6800b 0x14e62d8344801b)))) (q (q (q (w 0x37e41e84470ff1 0x6da077c2bd0625 0x227c27240fd80a2 0x21d460341138736) (w 0xc24105412f8e7e 0x234c06b88cc827b 0x13645408623031a 0xc020a2c06f01a2)) (q (w 0x17f20a3c5ef0d1a 0x6940c8859b0e16 0x12c40e4853f19c6 0x17bc37e80ef01ae) (w 0x344311862711a6 0x110c1a784c700de 0xea44de40d78896 0x1c1a0adc73f10ea))) (q (q (w 0x24dc3db416f951a 0x11942358073048e 0x2102039c00902d2 0x17ec0588073173e) (w 0x20bc2da81d50bd2 0x1b6433b81630fc6 0x20ec3a786cf10ca 0x19403c80051032)) (q (w 0x56c42681250072 0x1d3c36c862b02c6 0x1440c883b074e 0x1c4407e8d1080e7) (w 0x17c0918041173a 0x75403c4037806e 0x33406380370bf6 0x19dc315816300e6))))) (q (q (q (q (w 0x206441d874f0db2 0xde002882f0fc6 0xe405c856505b9 0x23644e183e5024a) (w 0x229c01b87fb01a2 0x1b64367862b0cca 0x58c00283a70e9e 0xde3af88191076)) (q (w 0x2ad201cc46500ed 0xe40ad40418572 0xd02039c163000a 0x18ac485816104c2) (w 0x2eb41d486d90da2 0xff401c873f10ea 0x3340638a7f0fc6 0x20640028073018a))) (q (q (w 0x181418282548073 0x2b4383805b0106 0x2104232816908d6 0x1fec06889d902b6) (w 0x20640b180050072 0x78a01bc75f006e 0x2414037874f098e 0x11da01cc23f02c6)) (q (w 0x14388825f0da2 0xdc40c875f02c6 0x11ac232800a80e7 0x58c06884bc80ef) (w 0x1cc3fd8005015b 0xde01b88190ebe 0x1ce184852f0279 0x24da058c00903d9)))) (q (q (q (w 0x2454f40b98012 0x48e0048c8e81fb 0x286209ec0091949 0x242d6415b8012) (w 0x5ce0048a0c82c3 0x1120c1c00909d1 0x2405d40458012 0x26004838c8177)) (q (w 0xda0c9cbf7038d 0x25fc3fd403788b6 0x2cac2328b9a832f 0xa4401b41a587a2) (w 0xe9c002847483bf 0x13040e987010daa 0x20ec412884303be 0x2d0a0f0c46d1032))) (q (q (w 0x1120f1c4e5113a 0x72a022c2c307b2 0x1b3c190831b04e2 0x5945d6890f0db2) (w 0x131403683a9047a 0x1cfc0e280368397 0x716002882f0396 0x1abc0e380610379)) (q (w 0xb4417381070d56 0x22cc0bb85bb059e 0x1c5432386651112 0x32c069871b0e1e) (w 0x7f4020892303c6 0x71442082b90b02 0x10643fd81df098a 0xdc41787e3000a)))))))) (q (q (q (q (q (q (w 0xb0a083c8251086 0x3941e881670206 0x3140224177806e 0x59c420810303fa) (w 0x1fec0e581c50e7e 0x1408381df02ee 0x11b44128037105e 0x11622d881903c2)) (q (w 0x2ea083c1170489 0xdc081804502a2 0x210c2c0897a8177 0x2ec42082b908da) (w 0xe9c01b81070ff6 0x11205dc8191076 0x2d240b380bb005e 0x2a9c2a8402f806e))) (q (q (w 0x179430d84fb0772 0x4fc39085b50b02 0x206415c817b0e7e 0xdc08387fb000a) (w 0x1e402284c91082 0x116c05d81df005e 0xf94588801e805f 0x144457e8b18803f)) (q (w 0xf2400f8757041a 0x1bf41f284590ac2 0x18ac45388e11112 0x1b6436786cd0da6) (w 0xd2446c847b060e 0xa4c017401f874e 0x3440b1801e806f 0xa8c3f9401f92fe)))) (q (q (q (w 0x3e45284045800e 0x2e7436c83210c56 0x334063806f12b2 0x1fcc4a3804502c6) (w 0x1d443fc80070f9a 0xff420b801f008b 0x25040e9401f800e 0x2ee3ab8947074e)) (q (w 0x12f200fc007003e 0x1bc4de40f982c6 0xebc2b08a988207 0xe6c45388e107ca) (w 0x40c19a86230c42 0x40e0378605024a 0x7c3ae82a901f1 0x7e20b83fd008a))) (q (q (w 0x103462d854b09a5 0x191c33288a709b2 0x2d5c38186f90c56 0x204c3ea8073047e) (w 0x144420b87f101a2 0x1ce003841b1022 0x229c47085c307c9 0x49419a86230c42)) (q (w 0x15844fb41078c0a 0xfac1f283350aba 0x294353413f8a22 0x1cc083813f0d62) (w 0x1d5403780d1128e 0x205c28884170fe2 0x1c20d801f1022 0x12a436e84b0803f))))) (q (q (q (q (w 0xfac1d783350352 0x3441514073873a 0x20a440e883f0ffe 0x1401b801f0ec6) (w 0xbc20d8417000e 0x1b6423a401f88da 0x482052c3a70c56 0x2940d280f10efa)) (q (w 0x58c4de40a580de 0x11406883a700de 0x3e2022c3fd014a 0x58c08140a58efa) (w 0x34441580071046 0x1c4a380a50ff2 0x1c05d4045808a 0x1d8a05dc0450eba))) (q (q (w 0xdc02280bb08da 0x7e00f802f000a 0x95a022c97f0fe5 0x1c6c0c68a4b0cca) (w 0x17dc2d088ed0dbe 0x7c03840bb8b02 0x6a437f4103805e 0x103462d82d305ca)) (q (w 0x191c3328087024a 0x1bc35886a70c56 0x1ec37b4087847e 0x15942ae856116ae) (w 0x8fc04383e500e6 0x204c40e88170a22 0x20443f882a10faa 0x40c22d8007128e)))) (q (q (q (w 0xbc002801f006e 0xdc22d8754806f 0xbc14a846d003e 0x21144ec87fe803f) (w 0x1ce09d8796806f 0x209a03dc97f0219 0xa4a043c8290082 0x1cd2038c071014a)) (q (w 0x5ec07c80d100e6 0x1c41498797055e 0x10405687fc814b 0xa4c052803702c6) (w 0x9cc03d403780e2 0x11fc03880370fe2 0x15e401640378526 0x11ac232800b007e))) (q (q (w 0x1d440e5872b00e6 0x1d643ab875506f6 0x11fc26a8293006e 0x7c0178005000e) (w 0x1fcc4ec8826800b 0xa542368004803f 0x23bc5264005805e 0x146406b402d890a)) (q (w 0x112c26384d9028a 0x4cc058402f8886 0x2094197880a806f 0x202c420811d0083) (w 0x2092038c843000a 0x140204073865e 0x58c45781d48083 0x1ee3498bd3074e)))))) (q (q (w 0xd7c2248a4d1031 0xcac0008706814b 0xcc44fc87e5005a 0x178c0d9848b00a2) (w 0x6fc388816b0b32 0x1ec21784411032 0x20bc3f187fb014a 0x210c03880410ebe)) (w 0x2d9076 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123709622493389),(1,18777313042187366711442504163709329414),(2,1761333),(3,2040039),(4,132503634845736),(5,14631420108),(6,2287612460464234242068),(7,275402997032959603723732355320020881688228911336726548),(8,9335174030106942677033),(9,139103656788064),(10,465557455375871997211187723817059923337241),(11,72845344517508942663163944),(12,8892267487368991350926),(13,572024227046588448),(15,76170813092814747005788185),(16,3837359664329499344904),(17,1153045214162165905),(18,8539151965798574574463154324316185),(19,16979255381),(20,123709689569425),(21,139104932773974),(22,628948502212911040314460454965),(23,11602063196714194082870996485611390487818104152086),(24,270238519308484625),(25,11074084904),(26,3136216737648075808785),(27,11678351515),(28,4169401060403305586713),(29,1135034113918247005),(31,633902075796035834800162578577),(33,426017),(34,69521056610334465084268569),(35,1148557009912463550),(36,7010483408622471749767),(37,8539429297615085131903717203058705),(38,1878069771338424340),(39,927844338314166416),(41,7708216962828134863785686638862356),(42,109414159106183),(43,63145591211940777074078479154420432956),(44,7305658333200229924999),(46,63140865403075183066573095506928795685),(49,257509664014224383753630941189),(52,3837107434709196111889),(53,1139543212446564392),(56,9372062965723246239797),(57,1117019159948828759),(59,1761484),(60,16644759678),(66,21104030014091577980213152048996532265),(67,628949710769570595687635525664),(69,1261054628464893969),(70,1585335795895246933),(71,38387564200822287305588744),(73,8781505959783715446919),(77,138555177050236),(78,563003285842657312),(79,77078208564471987105857688),(84,237501424525397),(87,1148554810352214229),(88,12483674284),(89,103366367688835184147349508),(90,14021110831815758454861),(92,16980091054),(93,172884213875445638686747434708670475477012),(94,71947041400341472943126195090382536710),(95,129749016420389),(96,15033171992),(97,4685981958111477702688),(106,118761551593651),(108,10920940922624901677063),(109,4132561616001506328620),(110,118761551667348),(111,9298239993615932465245),(112,172884213855163228780642912426682931814425),(113,97868145918004),(115,7707625168250699820634121687228469),(117,846774597487591476),(118,4686035998006122553369),(119,11363757328498583478292),(125,1139508573870653492),(126,139104060031148),(127,3121521),(130,4612194978515151822873),(132,10134519894),(133,9335169525952526229536),(134,138555176222816),(136,1062976520820391976),(137,4686022490508124348448),(138,118209446797447),(142,1139537709519003701),(145,1564844),(148,139104865665236),(149,1121512861085270040),(151,74958713946827929441009689),(155,563003285842821180),(156,122113314269300151107788832),(158,8892375605646690926742),(163,8620613410834464250672930269503496),(165,936832844864520327),(166,37782510770018034500403208),(167,54500498020118270004728277602044026898),(169,1253428),(170,15348154987921285652505),(172,9372085527150213128245),(173,1139506374780387476),(176,139099899068561),(182,314474553079813667132507963450),(183,614091105309879644986851598476),(185,1139543212379242641),(188,1121522757897879576),(190,548888),(191,140202833821900),(192,117110606135443),(193,132503634845841),(194,76171182027723709994508341),(195,487335527730980436373971169861802125525033),(196,1441214007192264721),(199,13577366650331427348521),(201,3300654586388159899672982579552849538878341124),(202,1315079681447600132),(203,9150539892406591332377),(204,31133049957863237821300743),(205,208924121587765),(206,1139507474359001140),(207,11074052148),(208,774709854475821097),(213,1085487366695616552),(214,973058653721318497156032217154),(215,11745419304),(216,4169432588350617321504),(217,15503515688),(218,923341287972831377),(219,9798992004),(223,136349642825769),(224,1589839394113216572),(230,932349589020999830),(231,693321384292941511191492239380),(232,140204712927284),(234,122113314269304002955354144),(235,1153045214162182304),(236,959379433189482641),(237,1466420),(238,4649056922773817245740),(242,1333122667058069521),(243,1153060608667345046),(244,8458527413570010636967726121582612),(245,46691668915620048241965111133295812628),(248,16980090932),(251,64685353331873199203721241),(253,136905372737749),(254,563000536660877332),(256,7139717697535322519705594347487264),(257,9445881515600766501009),(258,309519165554831896453243502624),(259,8560307171478016008233),(260,4686036004052832485408),(266,1711436586065436741),(267,3579082731498989207584),(268,76473708761177074854789273),(269,2089164),(272,2039860),(273,1116972981668618280),(274,72846599139315178533879943),(275,6653432572926306143540192748372038),(276,4103772698897169973895175988701582777739739177),(277,426024),(281,1711436583985127484),(288,140204712927437),(289,562167075479499767774363877153175889346626),(292,132503030849576),(294,31435023104301719850483720),(297,132503030603816),(300,1144053407936053374),(301,572010484829167686),(305,14295408692),(307,3210048743341513973782),(308,959349193935314996),(310,18135842833758628912242693),(311,9298240007363049455669),(313,1139547611096064041),(317,1585320400987529248),(318,1013427024415604872),(319,14429610036),(320,37782510945686460534587424),(321,11806479219254102458409),(322,51177813416251232398275582572271878185),(323,1878068120661958733),(326,1032479775828377674835174998060),(327,4612122917624860950560),(328,1253416),(329,2039848),(332,16711360552),(333,139104395993140),(334,1892404),(335,7707625171273826057926338605858860),(337,4169428084749043441684),(338,12101528030948404568089),(342,4132561606655657492524),(346,1711436584052023349),(351,436896997912608790),(352,307041169708493863709477290050),(354,9297933720256385220661),(355,1022569908321504767206054109193),(358,277332120254960645426268094510),(362,15238055567002373709911),(364,33853944744784538091667500),(368,139648111247486),(374,138552828133500),(377,3800466176182483124262),(379,118211795779636),(380,22951944259),(382,2535578531065224425210870703341584),(385,1032474032877309665139050577926),(389,1459212463857246212),(394,14094753694022233456687),(395,16175145000),(402,4612235508163019161636),(407,69826572509271),(411,8322211925),(413,132506789404712),(418,114861382656092463297896492),(421,89464532510094128935411720),(423,15053020595190753755202),(425,93095147369165524635656228),(427,123709353918617),(429,14362550358),(432,99143871166979901547937796),(433,138555176222744),(440,15237519568823500070991),(444,23623114769),(448,115465033918169381509677135),(449,4685981958660562739248),(450,1000352270494192435406259298321),(451,15680227902597896912910),(453,42207532655818064223487422742362464392),(459,932349587209011350),(478,594278926303732227210487120008),(480,140204713124028),(482,1085495067840979108),(512,1085481873164501165),(516,14021056788619625930829),(518,10920940892388331929625),(520,14020088513050473570349),(530,120411020501140),(536,7674566190327542120583),(542,6247145584145743035067464222449670),(556,876630),(582,1121528813534683332),(583,139104932864213),(584,54500498020118270004719266001252843526),(585,11806479219254102499369),(597,16711122996),(598,31133049971380634846961686),(599,31133049971388881184170004),(600,10920981424784978264089),(606,3579082704007507157012),(629,508960088233680928),(645,16644841598),(650,11843381705806361255968),(656,13503521126143398363182),(669,8195039380925048233427537897537589),(759,3481897),(760,14499438108649850052614),(762,7674638263316085088398),(763,15385147558008749203476),(765,1823994134176776196),(766,1842008532686258180),(771,4612100396326377136148),(772,34156139369251541321482288),(773,31435023104301719850500104),(778,3481873),(779,106690655276233193636855816),(783,3579028660811978711062),(788,3514649),(789,3547417),(790,14497259653),(792,3252517),(794,3350821),(795,9150274191577006022788),(803,3547433),(805,14352044320389790793794),(808,1819512527466643500),(815,1787965337157812228),(818,3547445),(820,31434358922440823179313160),(827,3547457),(838,3481929),(841,14942340130748496445506),(843,14610298737421724516418),(847,4169401036213244305413),(849,2271892347914856037619194541916176),(853,2150190453584585897409895756611588),(855,1783483730447679532),(857,2810153),(859,188574768013374),(861,188574767988846),(863,436899745551056928),(874,3514721),(881,3481959),(894,3481969),(895,51177427936563469212387987541813526534),(900,1080947483116970008),(904,1745043),(910,119861063303365),(918,10920940888539839733768),(921,10330568516987066195975),(934,1013422626436186257),(935,1585329197751697433),(946,47830903496711),(950,140204444623064),(952,95118830076052),(954,14497259667),(975,15384967400829514850324),(1005,9335074909682649972884),(1010,136349240836228),(1040,15089828501747556081668),(1059,188023401275474),(1063,154487894016032),(1064,210015244755006),(1067,26296350424615403810635796),(1069,3210048738393241862152),(1071,3383639),(1072,2810185),(1073,3800421129737895854088),(1074,3416445),(1075,4612194978516762591264),(1076,4612235516962065219661),(1079,1071984270166614182),(1082,136349105725449),(1088,138003206545556),(1092,3383679),(1094,140204713124076),(1098,209460992016416),(1104,1148557009912398040),(1106,197369250111570),(1107,3416405),(1109,34156213156227836696403993),(1110,2892097),(1113,3449173),(1116,11807303344999421444116),(1118,3137857),(1121,855768601864618126),(1124,8486011239495138730032),(1126,262470492037476332793191841836),(1129,3416373),(1133,117111143162004),(1136,3383655),(1140,1715904446934171668),(1145,911158024905830677678376951847),(1146,136903425425432),(1151,628941247698974383220416757902),(1155,3449175),(1156,210562315862086),(1157,3449161),(1158,13209409119247219351639),(1159,31435650392705809076453384),(1160,3837359660480604667912),(1162,1540287703248216083),(1168,3449129),(1169,1711437685778513980),(1174,11990861078954968186946),(1175,4169428084752466501714),(1178,7674768860557446594696),(1181,4686022487209253781536),(1185,3121495),(1186,3514711),(1187,131956831232041),(1190,37782916796576829731733536),(1197,136905304703000),(1198,4612235510914415558688),(1202,1711436586065731629),(1203,14362927238),(1206,3514697),(1209,14430150853),(1213,4612235510913945960508),(1215,563000536660877337),(1225,1441205211099373585),(1229,1639371844329504829),(1238,1787965337627672585),(1241,137451705696443),(1246,29319845686869884097691656),(1250,6493974575108024533128),(1251,1261030437799796756),(1253,4685981958110806417416),(1257,1153061709319880894),(1259,8523413689382341042342),(1260,563003285439946777),(1265,1261037034869563397),(1266,10330415389651463372805),(1269,139654687866904),(1274,38388006967750141697196080),(1282,15385147558008749203492),(1284,1860043827621584934),(1293,13208364209916567371863),(1295,1080981565830127687),(1297,12101951378660031537177),(1314,1720444885033402430),(1318,16644841676),(1333,25636626539),(1337,12101532530699875459097),(1338,188022327025683),(1339,8486358055704008507529),(1342,42207877481547381159018757182532493448),(1348,118210252128422),(1351,1139515171947372722),(1353,1819512527466668073),(1354,1085495069049110703),(1357,1072113504565287500310502473736),(1358,508939744919584785),(1361,176480140083262),(1364,99143871166979902219583558),(1365,7674638256168252850309),(1368,1540287703248683030),(1370,4686035998008135876640),(1374,436899745416740896),(1376,15089733919008555704326),(1377,3579028655863706583048),(1384,210015244755054),(1386,140204713058509),(1388,8892267488468502978700),(1395,1117012568382750917),(1398,1711436586065690677),(1401,38388006873161903863463958),(1405,732948758678933967724783665156),(1417,33249297426094277419122710),(1418,12654934865557425012774),(1426,1950091627557437460),(1432,117661570228367),(1437,1139543212446990500),(1440,1711436586065559597),(1442,7674638256168252833927),(1451,13577312605488242360361),(1455,8892253978219376681096),(1460,17282053276058649830957140070461866009),(1461,140199679279254),(1462,4169401048308677681177),(1463,17114833137),(1466,11806479210458009477145),(1469,124808865546388),(1470,9408924972660920205478),(1484,15385147558008279416877),(1485,981903480318476494),(1491,1080990362929848399),(1497,136349710721158),(1509,419248647526212502388084480795719975976966),(1512,130303739035796),(1513,262472305979671137239970709570),(1520,38388006967746290587762736),(1523,1544748417559986184),(1544,4686036005155767115863),(1548,38388006967746290587762729),(1549,1441184868859060241),(1550,14130701413602044952663),(1551,188023401308247),(1554,1819524075560099884),(1558,14647097636781151133702),(1559,8296352310013454361379438493581316),(1560,269902968640626434002379194434),(1562,1216014784571498502),(1569,169883070341230),(1573,208915598770235),(1575,124807321796758),(1581,1387137825308483604),(1584,108099036648620036),(1585,119688268305299409180672066),(1589,12101532534548031938567),(1593,13577312604388730732585),(1610,1657456062096015377),(1611,382835106928304134),(1621,16644235396),(1629,1117016417277452433),(1638,17114792140),(1642,140204377383116),(1643,2150158273491163044391430960373764),(1654,9445818456959042035872),(1656,120407261872268),(1662,32039855016569794759639046),(1672,136354877808745),(1687,945824577910272768729101647916),(1689,136904633532440),(1696,8781695141208057888974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610774 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8e39f80231499 0x27642158a9d1032 0x178c01683df01a2 0x1d7c00282b90b32) (w 0x29ca016c83b00e2 0xf42b2843d098e 0xe741c3840507fe 0x1440587e30632)) (q (w 0x2194483890b12ca 0x2b4439087230e4a 0x160401685171886 0x20ec3af80710572) (w 0x9437d402d9086 0x1ca01ec23f16ae 0x20ec4218841023a 0x1212020c0051016))) (q (q (w 0x115c5268cbb0002 0x5c40cb85990bc6 0x1c6436a874f1032 0x1c6c33b81890e7e) (w 0x210c15c883b1246 0xb63af8041005a 0xdda020c00101b9 0x215a028c0890a12)) (q (w 0x1d9415f834f1582 0x7745e58c4a80e3 0x2dac109823b04ba 0x19944328b7505e2) (w 0x1b3c07880f30cee 0x1d9423c80710db2 0x1f8c22081050366 0x1440585b5105e)))) (q (q (q (w 0xae441d8867074e 0x122c088407b82c6 0x8144a6818b09da 0x20ec1d3807b0072) (w 0x210415c8163005a 0x1d7c002880b023a 0xd9c1214039904a 0x1f8c23c81b10d9a)) (q (w 0x34441ef8163105e 0x202c18e83a7093e 0x1584423407b800a 0x243c366885f058e) (w 0x58c3f1807b0e9e 0xc741d3849f1a22 0x1ee002880b1076 0x17c56081eb023d))) (q (q (w 0xa3c15f860b069e 0x2c9202fc31d02c6 0x2da436c811b0ac6 0x219c02f84791222) (w 0xc745b6807b0572 0x202c41787e3074e 0x20ec6888163000a 0x276419b405f893e)) (q (w 0x202c01c805f0ff6 0x17d201cc75f000a 0x118440c405f83fe 0xda016c02d0072) (w 0x32ac3f283970126 0xecc04b80191556 0xcc6278b3a806f 0x6bc04c822d044a))))) (q (q (q (q (w 0x1ac65581b705b6 0x4a43ba83170c5a 0x163c16b89b28067 0xcc12480090172) (w 0x7ac4f240099082 0x1c44108ac100ca 0x44c3b28449069e 0xae40b18581156a)) (q (w 0x1f8c0f581ce8067 0x14016880b105e 0x333201cc75f02c6 0xe4062806581ba) (w 0xa3c019884308ce 0x1f8c00489d90ff6 0x58c216802d105e 0x209418e875f1032))) (q (q (w 0x802004c0051016 0x3c4366813d03de 0x11240d9807105aa 0x3b416982d1013a) (w 0x58c41787e3156a 0xae4016833b0ebe 0x14405811d1082 0x21bc02a89668073)) (q (w 0x148c0d982df16fa 0xb419d80391086 0x2640c8009000a 0xb041a78ac10979) (w 0x2f435e40398742 0x24440798039183e 0xc7419b876510b6 0x58c03784c50042)))) (q (q (q (w 0x260df80088073 0x5ac526800119d9 0xb442081290bbe 0x167a000c009000a) (w 0x1562c089231862 0x13433a88b901b5 0x188c31488d30bee 0x30d2035c2b9024a)) (q (w 0x2b4405080a306fa 0x19b433988890c2a 0xb4c32883850472 0x1ee2c0801b05a2) (w 0x1ec39f80171499 0x19440f782c500fa 0x31c2f885fb0c1a 0xb4403580c5019a))) (q (q (w 0x1f8c3b2801b05a6 0x16640168537105e 0x1604004816b0572 0x14405875f0002) (w 0x9e40fc805c802f 0x234c432804d0f3e 0xb34568405d8572 0x1c8418a88470702)) (q (w 0x17203dc66f0d6a 0xf1c221807b018a 0x1c440a087fb032e 0x2d7c055822302ae) (w 0x94c526835f0106 0x5c0af873f0776 0x14dc40587e30b02 0xae43af8005005a)))))) (q (q (q (q (q (w 0x142c004816b0002 0xd3429040018012 0x28142268ad1054a 0x13cc444890b0616) (w 0x19b43378671031a 0x2a4c09c8c250412 0x17ec37886830d92 0x33406385f11582)) (q (w 0xb4c168806b01a2 0x160415c87650036 0x60df8000802f 0x1bc02d84570355) (w 0x243af800110ea 0xe4c5984001805a 0x144c496400991fe 0x6e2a38545044e))) (q (q (w 0xb620880ff031d 0x1ae2238af31085 0x1b342cf80b50509 0x24ba044c70f0cb6) (w 0x24e1d384750382 0x244204cc9090b6d 0x2822050c31d098a 0x275c23840a3898a)) (q (w 0x2543ed88c30872 0x56c39f80090372 0x42c5e881650246 0xcbc41285e903ce) (w 0x20ec42181670202 0x29607284731016 0x160411f8aa30505 0x23340b688688157)))) (q (q (q (w 0x4dc28c80ab05a2 0xae42c0802d13ea 0xb6263823f074e 0xb442080a50251) (w 0xa4411f84c70706 0x441787e31076 0xb6002880b1086 0x282052c2910001)) (q (w 0x264a050c06d0752 0x162055c379115a 0x1d431b40598376 0xc7c64b81fc80eb) (w 0xcdc035825b0076 0x1440587fb0252 0x2d7c0b7403b9086 0x39467882c504a2))) (q (q (w 0x2402c406b8002 0x1fc04087e50246 0x1c440b9807500d6 0x1cfc016803b01ca) (w 0x11cc05280ab02ce 0x260008101000a 0x230a01dc2db14f9 0x48c05880910266)) (q (w 0x1ac03f80810fca 0x1c4403a803b02c2 0xc7412d87fb01ca 0x59c0808009104a) (w 0x210c00080ab0e7e 0xb423980051016 0x8f430b4009814a 0x1b41d4816506f2))))) (q (q (q (q (w 0x5cc0a4873f00fa 0xabc052802d02ce 0xae4420812901ca 0xee00080050012) (w 0xe2a02cc1650141 0x58403a818305b6 0x59c0c081430266 0x1cfc09480e50202)) (q (w 0x210401d882500b2 0x29400482af0572 0x202c2398001005a 0x7fc4e24009800a) (w 0x3940ec8141058a 0x236a016c08302ce 0x87c0538b6b06da 0x1d410d83bd0106))) (q (q (w 0x584388846f012a 0x5740b2873f0202 0x409480e50216 0x29423980050012) (w 0x1c4403a802c8077 0x1bf4114402d8002 0x157c2c286771732 0x25ec36c86cf0da6)) (q (w 0xb43fd8447011a 0x13ac0b2873f0436 0x131c01d88410572 0x20bc41d83a7014a) (w 0x1aa016c0090b6a 0x1cfc10d80750106 0x40b387110156 0xb45b788410572)))) (q (q (q (w 0xa3201dc0a50012 0x2af43678213046a 0xae4223827b0d7e 0xec3fd80a5066e) (w 0xb429b80051016 0x1d4098814080b3 0x2ecc01d8427025a 0x86c04183b90296)) (q (w 0x5740b2873f0202 0x11cc000802d00b2 0x2b9a004c0050012 0xb622b848503ae) (w 0x209201dc1270001 0x178c39f89cb02b2 0x202c388802d00ea 0x5d442184211076))) (q (q (w 0x4004881906ae 0x40413e805b000a 0x1fec00488190002 0x39406e8cd4805b) (w 0x43fd8421005a 0x1a4a016c0091032 0x1c9429d84090466 0xae433987170d5a)) (q (w 0x122c64a814680b3 0x1b41d589cb104a 0x1ae37e823f098e 0x6d40ab805f0589) (w 0x29341db874d0106 0x164035873f0076 0x20bc3f1823f0706 0x210c0ba8027098e))))))) (q (q (q (q (q (q (w 0xb4052883b066e 0x2440c80051016 0x1ac011403b8002 0x178c11f838300b2) (w 0x20bc3f188430076 0x20ec26380091032 0xb419b8027014a 0x206423080051016)) (q (w 0xc3452640238012 0x4004881906ae 0x8cc0c68d2e805b 0x191c432872703ca) (w 0xd7c35e86b5128a 0xf1c3f18a4d108e 0x1fec19b82b90b02 0x202c05284c5005a))) (q (q (w 0x20940048819000a 0x1d413e403b9086 0x206400081010e22 0xdf417e40598012) (w 0xc141f1833f0b6e 0xddc453868d0e4e 0x13ec35a86b9128a 0xf1c52688470106)) (q (w 0x20bc3f180590ff6 0x86442085810a6e 0xc74000884302ea 0x209426280051016) (w 0xec39f83bb014a 0xee01180091032 0x16617488bd1489 0xb443908865053d)))) (q (q (q (w 0x7bc02c8ad105a6 0x2a546a080b10a1e 0xb43fd84c90916 0xae429b845f009e) (w 0x40411e803b0b02 0x5d410c88410e7e 0x20640528023000a 0xb600088430012)) (q (w 0x1d3416281570031 0x2934041814b1766 0x1400081750432 0x2440c802d0776) (w 0x2440c84610046 0x260c8826c8003 0x61a011c35b0ea5 0x19c41d5804b031e))) (q (q (w 0x19bc469866d11c2 0x2032016c6730dfa 0x278c2fd402b8056 0x18ac42f81d514ea) (w 0x11e436c86cd0cee 0xee1d381630eca 0x13aa025c2930001 0xec41483c1055e)) (q (w 0x1c40f87d902c6 0x13e18e8b6c8077 0x4002802b0076 0x13c413403b8096) (w 0x401580070076 0x204201dc04b000a 0xb7c0234059865e 0x1c02c881d008f))))) (q (q (q (q (w 0x14015803b021a 0x1c699403b8002 0x202fc00100b3 0x24344e9406b93d6) (w 0x1bdc167885f11c2 0xabc27685470c12 0x1ac2e783c1111a 0x17c261832f074e)) (q (w 0x12c11f80010056 0xd8c002803b0182 0xe201dc0010076 0x1c411882b0fbe) (w 0x1ac023883e80d7 0xec41e88170096 0x256c00280010056 0x26a01dc0010076))) (q (q (w 0x11e000803b091e 0x96422a824102fd 0x1c2398013065e 0x11c3fc803b0136) (w 0x14000802b066e 0xee02581050027 0x13bc332885f0029 0x31cc34886870a26)) (q (w 0x1bec18e8a73007a 0x56261823f004a 0x72415280bf1435 0x1ae4323868d0dc6) (w 0x211c27685390d7a 0x130c2c183cd15da 0x229201ec23f00de 0x2f4c2d080570aba)))) (q (q (q (w 0x541ce83a3007a 0xae411f80250e2a 0x204c3ea83df063a 0x200400388110986) (w 0x400980050076 0xe8448740158096 0x112466b403b8892 0x24140802110b6)) (q (w 0x1bc15c8163013a 0x1f7c0098a1f128e 0x400388231056 0x5440b80051012) (w 0x1c0bc40158096 0x1bdc1b8864a807b 0xe9c554801b0cf6 0x1a7c059401b863a))) (q (q (w 0x28c380800f0352 0x25b4332885f11c2 0x112400d86910d0e 0xe9c0be81370126) (w 0x8c3ac823f0572 0x40038947000a 0x402c82950026 0x54060804b001f)) (q (w 0x54000895b07be 0x6e2308762802b 0x1c740d180d50511 0x117c023c457011e) (w 0xae460c82cf0212 0x15e316806f047e 0x248437e88f30961 0x6243388673005a)))))) (q (q (q (q (q (w 0x175c10187370756 0x20144018057101e 0x5420f80050fa2 0xae40008007128e) (w 0xb60258013047e 0x3144858a2307f5 0xeac0c48a9d0ce2 0x12142bb820680af)) (q (w 0x2e6c014871d0ade 0x15c39d845f08ae 0x5420f862d02d6 0xae40008007128e) (w 0x10c2035c04b0026 0x20c06a8b4514ee 0xb3c014800b0e3a 0x6dc338849308ae))) (q (q (w 0x18b4012845f05c2 0xcbc11f87eb0e86 0xf7c15c805702d6 0x251c20f877508c2) (w 0x16c49a4057800e 0x115c02380290016 0x5ac087845f0122 0xb402b806a808f)) (q (w 0x402580150026 0x125c3b881a0805b 0x18b438e81d70aee 0x107c1fa856f084a) (w 0x3940ba835704de 0x11c38489f480af 0xae42888c19059e 0x18b40db801b047e)))) (q (q (q (w 0x1c4a3841f0eea 0x12c016805900ae 0x5400080130b32 0x306c0128670805b) (w 0x48c53b4025847a 0x3540288b450862 0x2c014871d0106 0x9439e845f08ae)) (q (w 0x1f7c1ef816b021e 0x6da012c8230572 0x107c3ba80250c5a 0x15c3ae4025800e) (w 0x16640258947004a 0x400380150026 0x56002802d1012 0x2042012c1f71001))) (q (q (w 0x69c37f401f803e 0x191c33284b101de 0xf1c06880a90332 0x8fc3ea88130fe2) (w 0x9400f804b009e 0x16640008007000a 0xa600982b9002a 0xb6014803d0001)) (q (w 0xf622383c7125d 0x4c00a80010256 0x1401480230182 0xf4007402d805a) (w 0x17c00980050046 0x3e01480c1005a 0x205c0c282990001 0x3c00a80130b32))))) (q (q (q (q (w 0x63435582f28053 0xae44328a05056a 0xb60fe80d30196 0x208c01686b5108d) (w 0x20ac3ef8001000e 0x20243fc83c701be 0x4c2cc8817000a 0x3e014800f002a)) (q (w 0xb4c16884430109 0x1fbc5f080d10176 0x143e888051006 0x8fc00982b9002a) (w 0x4003804b128e 0x18c66b802e8053 0x3441c1844b0886 0x1f6440f87f3008a))) (q (q (w 0xae400a8029065e 0x12c4a38013047e 0x203a014c001000e 0x3c002802d88c2) (w 0x1184414402f8052 0x11843ff403d800e 0xe7428988aa808b 0x12bc46480f319fa)) (q (w 0x34411f831d095a 0xf1c06884430332 0xbc01e804512fe 0x4c00780150052) (w 0x4003804b128e 0x8c197805f0053 0x27aa017c0050052 0x4014802f08c2)))) (q (q (q (w 0x26b41a04029801e 0xbf407a869719fa 0x22c48a8ab10702 0x188c34486b50e42) (w 0x20ac3ef8a1f00ba 0x110c2258581078e 0xae440480d10c0e 0x543fc80071046)) (q (w 0xa40008013000a 0x2e9c35d8846805f 0x12b425780f319fa 0xbc0cc80d1078e) (w 0x208c2c086070886 0x3441e3882b000e 0x202400a87f90572 0x40098029000a))) (q (q (w 0x4c230883e8027 0xa44ad8029001e 0x14dc070400f8002 0x200c40287d1001e) (w 0x4015804b000e 0x8c41784013800a 0x234c33a844903d2 0x6343118629109e)) (q (w 0x58c15c814d024a 0x2dec246401580de 0x119c237800b0e3a 0x14dc00a80c50053) (w 0x3c00987ef101e 0x14000802b0096 0x4c0fd88008027 0x1400780010fde)))))))) (q (q (q (q (q (q (q (w 0x115c01f800a8027 0xd439b801588be 0x178415c80070b6a 0x12c26a802b004a) (w 0x400983df000a 0x64c13a402f801e 0x189c0c688d30bde 0x22c03480090c46)) (q (w 0x1314068815f047a 0xbc016403580de 0xac00983df004a 0x2282009c0050002) (w 0x963fe87ff0852 0xe418e828f0065 0x2c38e848c8057 0x12c139800e805b))) (q (q (w 0x145409c402f8002 0x2084079834f0bf6 0x1124220800900e2 0xbc41380870572) (w 0x16d402581630eca 0x4003881f0fb2 0x7ec40840338026 0x400780070066)) (q (w 0x16cc16580108067 0x3c27c80010bb6 0xffc0d18b148023 0x9742b185650512) (w 0xbe443082a48073 0x3074535403d85ea 0xac01fc4df09c2 0xae2628163007a)))) (q (q (q (w 0x5e015806f002d 0x21441a582d10559 0x1c9c5768215062a 0x251433b864710ca) (w 0x218c20286bd0d6a 0x160415c831d098a 0x1542b288e8808b 0x11e15c8c1f108e)) (q (w 0x1c9c1a583150dfd 0x19dc3238665009a 0xae435e86b5128a 0x146c6218274809b) (w 0x13442380470aca 0x131403780f50232 0x5c02282b90056 0x4017810d002f))) (q (q (w 0x1bc1ef800f0a6e 0x4c02580330056 0x3c0fd87d4808f 0x7ec409404f8002) (w 0x3c015804f008e 0xcc00980010096 0xbc00b82ec8057 0x143f987f50f9a)) (q (w 0x3c29b8001000e 0x12c03780130056 0x1cec2f08014802f 0x4003801f09aa) (w 0x9c01585b5001e 0xcdc06882b90062 0x7e0258013002e 0xf1c19b804d108d))))) (q (q (q (q (w 0x66401f82f5098a 0x34400f84c5095e 0x4c0378017078e 0xc8c04c40178096) (w 0x3145bd401f8a36 0xf14413818b029a 0x2c016871d15aa 0x5c414846f08ce)) (q (w 0x4003800f09aa 0x1c3f9804b00de 0x58c13340278002 0x208401d834e8057) (w 0xae414780090056 0x20dc0108011108a 0x13140b1806f002e 0x4c013831d0096))) (q (q (w 0x6841cc8400805f 0xf1406280e9049a 0x11bc38e800b0052 0x12c03784d508ce) (w 0xd3a014c001001e 0x1a2401d88650336 0x84410868306c2 0xae4147802b0012)) (q (w 0x260b1806f0b32 0x131418e81630051 0xbc009804b004e 0xa426a80248053) (w 0x3c00080050012 0x13142398017022e 0x4c013831d0096 0x12c0098027007a)))) (q (q (q (w 0x1fcc05788108013 0x400780071052 0x2072012c009002e 0x1b9a013c7ff03f6) (w 0x2c4c25180f11536 0xf142e6818b0a1e 0x2c2b48571090e 0xb7c233846f005a)) (q (w 0x9c26285d509aa 0x1bc012831d002e 0x2400780130096 0x118401340258002) (w 0x1fc4000800f002e 0x2042004c009004a 0x4003882908c2 0x4c19b89d9002e))) (q (q (w 0x543a140258012 0x207401a84d50bc2 0x3c0008007106e 0xcdc4ec82b9002e) (w 0x4c06884af05ea 0x118421440138096 0x3c00080050eda 0x9400983df022e)) (q (w 0x2dc62d40098012 0x39c16c865f0112 0x167c05a84410d2e 0x199443286cd0b42) (w 0x19c35e86b510be 0x14dc022840500c2 0x160415c817d001e 0xc74608851b0a3a)))))) (q (q (q (q (q (w 0x131400280090046 0x18740d683248027 0x5f463080f70322 0x22405a80e6802b) (w 0x6a4051870f0d9a 0x307c1ff83cf002a 0xae40be800f0a6e 0x304428d851d0b02)) (q (w 0x140048023063a 0x214200ac013098a 0x2514044872705a2 0x3c29b801510be) (w 0x304428e85810572 0x131400280090046 0xffc16786b6802b 0x3c400a85650072))) (q (q (w 0xc7400887610026 0x1c3ab8759098a 0x24011804b0002 0x460008295000a) (w 0x27aa009c2950001 0x4600480010022 0x1fcc00ac4230ed9 0x3c00480070eae)) (q (w 0xd4a00bc0010022 0x143c50d86e70cca 0x15bc243818b0b9a 0x2c01683c50ad2) (w 0xb7c233846f0e3a 0x175400280090046 0xae4007800109aa 0x13140078b6f0ec2)))) (q (q (q (w 0x4400780150012 0x23d400b804b0002 0x3a005c0090002 0x400480c103f6) (w 0x2447a400b8016 0x27a005c00b0002 0xf7c0078001000a 0x2c23980110026)) (q (w 0x234c43280528023 0xae429b807b0b02 0x1a4c376800f0096 0x1d5c1e3801f0886) (w 0x5f42c08001000e 0x8c19b844b0eb2 0x4e00580050012 0x219406c818d0689))) (q (q (w 0x31ac34886890c8e 0x1bb400983e1185a 0x112c2218c630d26 0x1d640be800f0a6e) (w 0xf1c00f804b098a 0x160400080070eae 0x24011800b066e 0x6a43964013800a)) (q (w 0x325c183833d0d46 0x307c55883e3029e 0x191c42f88b31216 0x1c6c38787150196) (w 0x7c009892303fa 0x5f400785370b02 0xcdc15c8011078e 0x8c18e87590016))))) (q (q (q (q (w 0x1c3ab84c5000a 0x6c02580090002 0xa5400480110182 0x48c54440018002) (w 0x48c0e680b0800b 0x1e04b83b30032 0x1fc0918049036d 0x1c4409a8cf10102)) (q (w 0x7c42d8400988e2 0x40a9400b8002 0x464b982f6801f 0x42005c8810015) (w 0x411540118002 0x4131800a8027 0xc30f400b89f2 0x1bc3f18ac30eca))) (q (q (w 0x41d3823f02c6 0x11cc216800b1076 0x202c007875f07be 0xe00988410022) (w 0x2104001829b1031 0xa74039400b8002 0x20ec008880b0002 0x744421400b8016)) (q (w 0x210400188190016 0xe00084ab0002 0x9a2005c0010441 0x54c3af40158002) (w 0x4440540178002 0x1c12580368023 0x38c00a80090246 0x143c078816904c6)))) (q (q (q (w 0x16d4608885b025e 0x10c1fe84c503b6 0x209418e800308e6 0x4c0378011053a) (w 0x192003c001002e 0x1c421800104c6 0x45c1fe8473085a 0x182a003c011002e)) (q (w 0xa8c1d3869f1042 0xd3c003883b047e 0xc14780210076 0x131403787e3105e) (w 0x4418e80170026 0x4021829d104a 0x98c0208a4c8007 0x88400080031032))) (q (q (w 0x266c2d040038002 0xc0c31140078b3a 0x9fa004c125137a 0x407540118002) (w 0x6600081da802b 0x67a00dc0010329 0x40f840238002 0x9e0008afa804b)) (q (w 0xa72014c00101f5 0x4021402b8002 0x6000819c805b 0x18d42fe81a9004d) (w 0xd3c2218006804f 0x32401340078dde 0x2f9c48a4027819e 0x307a017c5fd1042))))))) (q (q (q (q (w 0xbc1a780071286 0x6642578309060e 0x1bc1e38581003e 0xa1c10a8154805f) (w 0x9c3598c2e8063 0x9e06480cf078e 0x1fea003c031000d 0xc600580038006)) (q (w 0x6dc08a8a8f0161 0x3f2008c0190022 0x41dc808315b2 0x1cfc27c807702d2) (w 0x6009822f047a 0x68c06280290009 0xb400c8669001a 0xac41284c500de))) (q (q (w 0x8c00840058026 0x271c0628029002a 0x68c20686450c52 0x400282cf1512) (w 0x4c00c84c5004a 0x1d7c0158825005a 0x641d8841001e 0x4c01680c31031)) (q (w 0x116c000802b104a 0xb449d400180f2 0xc400084470b02 0xb8c4ae40059032) (w 0x111c0028581005a 0x3640c80310002 0x3e32286d508ed 0x70c0e3801d0035)))) (q (q (q (w 0x4c3578631001e 0xaec44a8b40801f 0x2a240d1800d001e 0x1416782d305a2) (w 0xb400c8819088e 0x160401883fd08b2 0x4c262845b0002 0x2c03c802b104a)) (q (w 0x1600580019016 0x242c3998c1f0921 0x1c3c38a862b10be 0x32401380070e36) (w 0x4c037831d005e 0xcdc2c083c7003e 0xac41287e3005a 0x5c0018005105e))) (q (q (w 0x4c0158825098a 0x9c0cc8008800f 0x8410b803b069e 0x111c037831d098a) (w 0x5c009802d1032 0x1f8c00183c7066e 0x14417802b104a 0x1c001c84308c2)) (w 0x1cc00040058016 0x2c00180050056 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h27 h28 h32 h36 h44 h58 h59 h64 h78 h79 h91 h92 h100 h110 h111 h114 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4124,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3331⟩,⟨(R u78 Z287 78),(R u92 (R u91 Z1369 91) 92),(R u111 Z2469 111),Z3639⟩,⟨(R u91 (R u79 Z544 79) 91),(R u101 (R u65 Z1703 65) 101),Z2794,Z3831⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1970 37),(R u57 Z3106 57),Z4003⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4149,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1158 85),Z2262,Z3432⟩,⟨Z374,(R u85 Z1475 85),Z2613,Z3684⟩,⟨(R (R Z589 u28 28) u44 44),(R u36 Z1775 36),Z2829,Z3882⟩,⟨Z930,(R u36 Z2022 36),(R (R Z3181 u58 58) u64 64),Z4023⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4165 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1201,Z2332,Z3510⟩,⟨(R u65 Z450 65),Z1533,(R u36 Z2653 36),Z3735⟩,⟨(R (R u78 Z719 78) u110 110),(R (R u36 Z1840 36) u44 44),Z2882,Z3916⟩,⟨(R Z1010 u28 28),(R Z2062 u100 100),Z3239,Z4044⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1245 57),(R u111 (R u79 Z2418 79) 111),Z3568⟩,⟨(R u78 Z496 78),(R u79 Z1599 79),(R u37 (R u21 Z2719 21) 37),Z3787⟩,⟨Z795,(R u37 Z1906 37),(R u57 Z2926 57),Z3938⟩,⟨(R u85 Z1061 85),Z2135,Z3307,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4129,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1111 85),Z2198,Z3339⟩,⟨(R u78 Z293 78),(R (R u91 Z1393 91) u123 123),(R Z2511 u50 50),Z3653⟩,⟨(R u91 (R u79 Z550 79) 91),(R u36 Z1727 36),(R u114 Z2798 114),Z3861⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1985 101),(R u57 Z3118 57),Z4008⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4153,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1170 85),(R Z2271 u100 100),Z3437⟩,⟨Z402,(R u85 Z1490 85),(R Z2619 u59 59),Z3708⟩,⟨(R u92 Z610 92),Z1808,Z2841,Z3886⟩,⟨Z946,(R u36 Z2029 36),Z3199,Z4028⟩⟩,⟨⟨(R u65 Z117 65),Z1215,Z2343,Z3517⟩,⟨Z463,(R u78 Z1545 78),(R u114 Z2674 114),Z3749⟩,⟨(R (R u78 Z723 78) u110 110),(R (R u36 Z1844 36) u44 44),Z2887,Z3922⟩,⟨(R Z1015 u28 28),(R u57 Z2070 57),Z3252,Z4048⟩⟩,⟨⟨Z158,(R u121 Z1271 121),(R u111 Z2425 111),Z3610⟩,⟨(R u78 Z503 78),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2745 85) 101),Z3810⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1911 37),(R u121 Z2939 121),Z3983⟩,⟨(R u85 Z1066 85),(R Z2142 u58 58),(R Z3315 u96 96),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),(R u111 Z2214 111),Z3388⟩,⟨(R u79 Z331 79),(R u92 (R u91 Z1428 91) 92),(R u114 Z2580 114),Z3660⟩,⟨(R u79 Z556 79),(R u114 Z1757 114),Z2811,Z3874⟩,⟨Z897,(R u101 Z1996 101),(R u121 Z3143 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4157 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1187 32),(R u37 Z2281 37),Z3491⟩,⟨Z406,(R u32 Z1501 32),Z2636,Z3715⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1813 u100 100),Z2851,Z3901⟩,⟨Z969,Z2046,(R (R Z3209 u110 110) u122 122),Z4032⟩⟩,⟨⟨(R u65 Z127 65),Z1224,(R Z2354 u14 14),Z3524⟩,⟨Z475,(R u32 Z1557 32),Z2680,Z3760⟩,⟨(R u111 (R u79 Z759 79) 111),(R u101 Z1889 101),Z2906,Z3929⟩,⟨(R u92 Z1026 92),(R u121 Z2093 121),Z3292,Z4083⟩⟩,⟨⟨Z172,Z1305,(R u111 Z2429 111),Z3616⟩,⟨Z512,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2768,Z3820⟩,⟨(R u79 Z812 79),(R u101 Z1937 101),(R u121 Z2943 121),Z3991⟩,⟨(R u21 Z1077 21),Z2158,Z3319,Z4115⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4138 u60 60),Z35,Z35⟩,(R u21 Z1142 21),Z2253,Z3412⟩,⟨(R u79 Z343 79),(R u92 Z1440 92),(R (R u114 Z2591 114) u122 122),Z3666⟩,⟨Z566,(R u36 Z1770 36),Z2815,Z3878⟩,⟨(R u114 Z924 114),Z2011,Z3158,Z4016⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4161,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1196 32),(R u111 (R u101 Z2317 101) 111),Z3505⟩,⟨(R u1 Z421 1),(R u32 Z1513 32),(R Z2644 u123 123),Z3721⟩,⟨(R u78 Z703 78),(R u36 Z1825 36),Z2862,Z3909⟩,⟨(R u91 Z980 91),Z2053,(R (R Z3233 u59 59) u64 64),Z4039⟩⟩,⟨⟨Z139,(R Z1233 u96 96),(R u111 Z2414 111),Z3560⟩,⟨(R u78 Z486 78),(R u91 Z1592 91),(R u114 Z2688 114),Z3764⟩,⟨(R u111 (R u79 Z766 79) 111),(R u101 Z1895 101),Z2911,Z3934⟩,⟨(R u21 Z1046 21),(R u121 Z2106 121),Z3298,Z4089⟩⟩,⟨⟨Z184,(R (R Z1314 u28 28) u58 58),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3620⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 (R u1 Z1677 1) 37),(R u114 Z2790 114),Z3827⟩,⟨Z830,Z1958,(R u92 Z3097 92),Z3997⟩,⟨(R u21 Z1083 21),(R (R Z2168 u110 110) u122 122),Z3323,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4126,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1107 85),(R (R Z2194 u44 44) u59 59),Z3333⟩,⟨(R u78 Z288 78),(R u92 (R u91 Z1370 91) 92),(R u111 Z2471 111),Z3641⟩,⟨(R u79 Z545 79),(R u101 (R u65 Z1704 65) 101),Z2795,Z3832⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1971 37),(R u57 Z3111 57),Z4004⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4150,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1159 85),Z2265,Z3433⟩,⟨Z379,(R u85 Z1481 85),(R Z2615 u59 59),Z3689⟩,⟨(R (R Z590 u28 28) u44 44),Z1782,Z2837,Z3883⟩,⟨Z936,(R u36 Z2023 36),(R (R Z3184 u58 58) u64 64),Z4024⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4166 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1202 32),Z2335,Z3512⟩,⟨Z455,(R u78 Z1536 78),Z2654,Z3742⟩,⟨(R (R u78 Z720 78) u110 110),(R u36 Z1841 36),(R Z2883 u64 64),Z3917⟩,⟨(R Z1011 u28 28),(R Z2063 u100 100),(R u111 Z3240 111),Z4045⟩⟩,⟨⟨Z155,(R Z1256 u27 27),(R u111 Z2420 111),Z3569⟩,⟨(R u78 Z497 78),(R u32 Z1608 32),(R u37 (R u21 Z2720 21) 37),Z3789⟩,⟨(R u32 Z796 32),(R u37 Z1907 37),(R u57 Z2927 57),Z3939⟩,⟨(R u85 Z1062 85),(R (R Z2138 u44 44) u58 58),(R Z3312 u96 96),(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4130 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),(R u111 Z2201 111),Z3341⟩,⟨(R Z296 u69 69),(R u92 (R u91 Z1422 91) 92),(R u121 (R u114 Z2516 114) 121),Z3654⟩,⟨(R u79 Z551 79),(R Z1737 u50 50),Z2799,Z3866⟩,⟨Z883,(R u111 (R u101 Z1986 101) 111),(R u121 Z3132 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4154,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1171 85),(R Z2273 u100 100),Z3439⟩,⟨Z403,(R u85 Z1493 85),Z2626,Z3710⟩,⟨(R u92 Z611 92),Z1810,Z2842,Z3895⟩,⟨(R Z957 u27 27),(R u36 Z2030 36),(R (R Z3205 u110 110) u122 122),Z4029⟩⟩,⟨⟨(R u65 Z118 65),Z1218,Z2346,Z3519⟩,⟨Z469,(R u78 Z1546 78),(R u114 Z2675 114),Z3756⟩,⟨(R u79 Z751 79),(R u37 Z1873 37),Z2888,Z3923⟩,⟨(R u92 Z1017 92),(R u57 Z2074 57),(R u111 Z3257 111),Z4049⟩⟩,⟨⟨(R u36 Z159 36),(R u121 (R u91 Z1274 91) 121),(R u111 (R u79 Z2426 79) 111),Z3613⟩,⟨(R u78 Z504 78),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u101 (R u85 Z2746 85) 101),Z3813⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1913 37),(R u121 Z2940 121),Z3984⟩,⟨(R u85 Z1069 85),(R (R Z2143 u44 44) u58 58),(R Z3316 u96 96),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1131 21),(R Z2220 u123 123),Z3394⟩,⟨Z332,(R u92 (R u91 Z1429 91) 92),(R u114 Z2583 114),Z3661⟩,⟨(R u91 (R u79 Z557 79) 91),(R u114 Z1758 114),Z2812,Z3875⟩,⟨(R Z906 u50 50),(R u101 Z1997 101),(R u121 Z3144 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4158,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1191 32),(R Z2299 u47 47),Z3495⟩,⟨(R u1 Z408 1),(R u32 Z1504 32),Z2639,Z3716⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1814 u100 100),Z2856,Z3905⟩,⟨(R u91 Z971 91),Z2047,(R (R Z3210 u110 110) u122 122),Z4033⟩⟩,⟨⟨(R u65 Z128 65),Z1227,(R u111 Z2409 111),Z3525⟩,⟨Z479,(R u32 Z1562 32),Z2682,Z3761⟩,⟨(R u111 (R u79 Z763 79) 111),(R u101 Z1890 101),Z2907,Z3930⟩,⟨(R u92 Z1029 92),(R u121 Z2096 121),Z3293,Z4084⟩⟩,⟨⟨Z173,(R (R Z1310 u28 28) u58 58),Z2435,Z3617⟩,⟨Z516,Z1659,Z2773,Z3823⟩,⟨(R u78 Z814 78),(R u101 Z1938 101),(R u121 Z2944 121),Z3992⟩,⟨(R u21 Z1078 21),(R (R Z2164 u110 110) u122 122),Z3320,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4139,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1143 21),Z2255,Z3417⟩,⟨(R u79 Z346 79),(R (R u92 Z1446 92) u96 96),(R (R u114 Z2592 114) u122 122),Z3668⟩,⟨Z567,(R u36 Z1771 36),Z2823,Z3879⟩,⟨(R u114 Z925 114),(R u36 Z2016 36),Z3178,Z4017⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4162 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1197 32),(R u101 Z2320 101),Z3506⟩,⟨(R u65 Z434 65),(R u32 Z1515 32),(R Z2645 u123 123),Z3722⟩,⟨(R u78 Z705 78),(R u36 Z1830 36),Z2863,Z3911⟩,⟨(R u91 Z982 91),Z2057,(R (R (R Z3234 u47 47) u59 59) u64 64),Z4040⟩⟩,⟨⟨Z141,(R Z1234 u96 96),(R u111 (R u79 Z2415 79) 111),Z3563⟩,⟨(R u78 Z491 78),(R u91 (R u79 Z1596 79) 91),(R Z2698 u100 100),Z3774⟩,⟨(R u79 Z771 79),(R u101 Z1898 101),(R u57 Z2923 57),Z3935⟩,⟨(R u21 Z1057 21),(R u121 Z2109 121),Z3301,Z4090⟩⟩,⟨⟨(R Z191 u100 100),(R u92 Z1325 92),(R (R Z2461 u44 44) u64 64),Z3632⟩,⟨(R u79 Z539 79),(R u37 (R u1 Z1678 1) 37),(R u114 Z2791 114),Z3828⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1959 37),(R u92 Z3098 92),Z3998⟩,⟨(R u21 Z1085 21),(R (R Z2169 u110 110) u122 122),Z3325,(R Z4121 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4127,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3335⟩,⟨(R u78 Z290 78),(R u92 (R u91 Z1372 91) 92),(R Z2487 u110 110),Z3649⟩,⟨(R u91 Z546 91),Z1712,(R u114 Z2796 114),Z3833⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1974 37),(R u57 Z3112 57),Z4005⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4151 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1167 85),Z2268,Z3434⟩,⟨Z400,(R u85 Z1482 85),(R Z2616 u59 59),Z3696⟩,⟨(R (R Z591 u28 28) u44 44),Z1785,Z2838,Z3884⟩,⟨Z942,Z2025,Z3186,Z4025⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4167,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1205,Z2340,Z3514⟩,⟨Z459,(R u78 Z1543 78),(R u36 Z2657 36),Z3746⟩,⟨(R (R u78 Z721 78) u110 110),(R (R u36 Z1842 36) u44 44),(R Z2884 u64 64),Z3920⟩,⟨(R Z1013 u28 28),Z2064,(R u111 Z3245 111),Z4046⟩⟩,⟨⟨(R u36 Z156 36),(R u121 (R u91 Z1265 91) 121),(R u111 (R u79 Z2421 79) 111),Z3570⟩,⟨(R u78 Z498 78),(R u32 Z1609 32),(R u101 (R u85 Z2736 85) 101),Z3791⟩,⟨(R u32 Z797 32),(R u37 Z1908 37),(R u57 Z2928 57),Z3981⟩,⟨(R u85 Z1064 85),(R (R Z2140 u44 44) u58 58),(R Z3313 u96 96),(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,(R u111 Z2207 111),Z3384⟩,⟨(R (R Z321 u5 5) u15 15),(R u92 (R u91 Z1423 91) 92),(R u114 Z2577 114),Z3656⟩,⟨(R u91 Z554 91),(R u114 Z1755 114),Z2803,Z3868⟩,⟨Z894,(R u101 Z1987 101),(R u121 Z3137 121),Z4010⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4155,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1180,(R Z2274 u100 100),Z3443⟩,⟨Z404,Z1496,Z2627,Z3712⟩,⟨Z613,Z1811,Z2849,Z3899⟩,⟨(R Z962 u27 27),Z2031,(R Z3206 u122 122),Z4030⟩⟩,⟨⟨(R u65 Z125 65),Z1220,(R Z2351 u14 14),Z3521⟩,⟨Z473,(R Z1548 u96 96),(R u114 Z2677 114),Z3758⟩,⟨(R u79 Z753 79),(R u37 Z1879 37),Z2889,Z3926⟩,⟨Z1021,(R u57 Z2076 57),(R Z3259 u123 123),Z4081⟩⟩,⟨⟨(R u36 Z160 36),(R u121 (R u91 Z1277 91) 121),(R u111 (R u79 Z2427 79) 111),Z3614⟩,⟨Z505,(R (R u32 Z1630 32) u64 64),Z2753,Z3816⟩,⟨(R u79 Z808 79),(R u101 Z1932 101),(R u121 Z2941 121),Z3989⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2145,Z3317,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),Z2250,Z3395⟩,⟨(R u79 Z334 79),(R u92 (R u91 Z1430 91) 92),(R (R u114 Z2588 114) u122 122),Z3663⟩,⟨(R u91 Z558 91),(R Z1760 u100 100),Z2813,Z3876⟩,⟨(R Z908 u50 50),(R u111 (R u101 Z1998 101) 111),(R u121 Z3150 121),Z4014⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4159,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1193 32),(R u111 (R u101 Z2313 101) 111),Z3496⟩,⟨(R u1 Z411 1),Z1507,(R Z2641 u123 123),Z3718⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1819 36),Z2858,Z3907⟩,⟨Z972,Z2051,Z3211,Z4036⟩⟩,⟨⟨(R u65 Z129 65),(R Z1229 u96 96),(R u111 Z2411 111),Z3545⟩,⟨(R Z481 u14 14),(R (R Z1579 u15 15) u27 27),(R u114 Z2684 114),Z3762⟩,⟨(R u79 Z764 79),(R u101 Z1891 101),Z2908,Z3931⟩,⟨(R u21 Z1044 21),(R u121 Z2100 121),Z3295,Z4085⟩⟩,⟨⟨Z178,(R (R Z1311 u28 28) u58 58),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3618⟩,⟨Z521,(R u37 (R u1 Z1666 1) 37),(R Z2776 u50 50),Z3825⟩,⟨(R u78 Z816 78),(R u101 Z1941 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3995⟩,⟨(R u21 Z1080 21),(R (R Z2166 u110 110) u122 122),Z3321,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4140,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),Z2259,Z3424⟩,⟨(R Z349 u69 69),Z1447,(R (R u114 Z2593 114) u122 122),Z3670⟩,⟨Z576,(R u36 Z1773 36),Z2824,Z3880⟩,⟨(R u114 Z927 114),(R u36 Z2017 36),(R (R Z3179 u58 58) u64 64),Z4020⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4163,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1199 32),(R u101 Z2322 101),Z3508⟩,⟨(R u65 Z437 65),Z1518,(R Z2646 u123 123),Z3724⟩,⟨(R u78 Z709 78),(R u36 Z1831 36),(R Z2880 u64 64),Z3914⟩,⟨Z985,(R Z2058 u100 100),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4041⟩⟩,⟨⟨Z149,Z1235,(R u111 Z2416 111),Z3564⟩,⟨(R u78 Z492 78),(R u91 Z1597 91),(R u37 (R u21 Z2710 21) 37),Z3784⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z3936⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2112,Z3302,Z4093⟩⟩,⟨⟨Z247,(R u92 Z1328 92),(R u111 Z2466 111),Z3635⟩,⟨Z542,(R u101 (R u65 Z1692 65) 101),(R u114 Z2792 114),Z3829⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1961 37),(R (R Z3099 u122 122) u123 123),Z3999⟩,⟨(R u85 Z1103 85),Z2170,Z3327,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u111 Z2197 111),Z3337⟩,⟨(R u78 Z291 78),(R u92 (R u91 Z1375 91) 92),Z2488,Z3652⟩,⟨(R u91 Z548 91),(R u36 Z1723 36),(R u114 Z2797 114),Z3854⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1983 u47 47),(R u57 Z3117 57),Z4007⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4152,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1168 85),(R Z2270 u100 100),Z3436⟩,⟨Z401,(R u85 Z1488 85),(R Z2618 u59 59),Z3707⟩,⟨(R u92 Z607 92),Z1791,Z2839,Z3885⟩,⟨Z943,(R u36 Z2028 36),Z3193,Z4027⟩⟩,⟨⟨(R u65 Z116 65),Z1214,Z2341,Z3515⟩,⟨Z462,Z1544,(R u36 Z2666 36),Z3747⟩,⟨(R (R u78 Z722 78) u110 110),(R (R u36 Z1843 36) u44 44),(R Z2885 u64 64),Z3921⟩,⟨(R Z1014 u28 28),(R u57 Z2067 57),(R u111 Z3251 111),(R Z4047 u60 60)⟩⟩,⟨⟨(R u36 Z157 36),(R u121 Z1268 121),(R u111 (R u79 Z2424 79) 111),Z3606⟩,⟨(R u78 Z502 78),(R u32 Z1614 32),(R u101 (R u85 Z2742 85) 101),Z3792⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3982⟩,⟨(R u85 Z1065 85),(R (R Z2141 u44 44) u58 58),(R Z3314 u96 96),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4132,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,Z2211,Z3385⟩,⟨(R (R Z326 u5 5) u15 15),(R u92 (R u91 Z1424 91) 92),(R u114 Z2579 114),Z3658⟩,⟨(R u91 (R u79 Z555 79) 91),Z1756,Z2806,Z3873⟩,⟨Z895,(R u111 (R u101 Z1995 101) 111),(R u121 Z3138 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4156 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,Z2276,Z3447⟩,⟨Z405,Z1500,Z2630,Z3713⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1812 u100 100),Z2850,Z3900⟩,⟨(R u91 Z967 91),Z2035,(R (R Z3207 u110 110) u122 122),(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z126 65),Z1221,(R Z2353 u14 14),Z3522⟩,⟨Z474,Z1553,Z2678,Z3759⟩,⟨(R u111 (R u79 Z757 79) 111),(R u37 (R Z1888 u5 5) 37),Z2900,Z3927⟩,⟨(R u92 Z1023 92),(R u57 Z2080 57),Z3291,Z4082⟩⟩,⟨⟨(R u36 Z161 36),Z1288,(R u111 (R u79 Z2428 79) 111),Z3615⟩,⟨Z509,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2767,Z3817⟩,⟨(R u79 Z810 79),(R u101 Z1934 101),(R u121 Z2942 121),Z3990⟩,⟨Z1076,Z2152,Z3318,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4137,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1140 21),Z2252,Z3399⟩,⟨(R u79 Z335 79),(R u92 Z1435 92),(R (R u114 Z2589 114) u122 122),Z3665⟩,⟨Z565,Z1765,Z2814,Z3877⟩,⟨(R u114 Z922 114),(R u111 (R u101 Z1999 101) 111),Z3155,Z4015⟩⟩,⟨⟨⟨Z88,Z4160,Z88,Z88⟩,Z1195,(R u111 (R u101 Z2316 101) 111),Z3501⟩,⟨(R u1 Z414 1),(R u32 Z1511 32),(R Z2642 u123 123),Z3719⟩,⟨(R u78 Z650 78),(R u36 Z1822 36),Z2859,Z3908⟩,⟨(R u91 Z979 91),Z2052,(R (R (R Z3232 u47 47) u59 59) u64 64),Z4037⟩⟩,⟨⟨(R u65 Z130 65),(R Z1230 u96 96),(R u111 (R u79 Z2412 79) 111),Z3546⟩,⟨(R Z484 u14 14),(R u91 (R u79 Z1591 79) 91),(R u114 Z2686 114),Z3763⟩,⟨(R u111 (R u79 Z765 79) 111),(R u101 Z1894 101),Z2910,Z3933⟩,⟨(R u21 Z1045 21),(R u121 Z2102 121),Z3296,Z4086⟩⟩,⟨⟨Z179,(R (R Z1312 u28 28) u58 58),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3619⟩,⟨(R (R Z533 u15 15) u27 27),(R u37 (R u1 Z1672 1) 37),(R Z2778 u50 50),Z3826⟩,⟨(R u78 Z818 78),(R Z1957 u110 110),(R u92 Z3096 92),Z3996⟩,⟨(R u21 Z1081 21),(R Z2167 u122 122),Z3322,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),Z2261,Z3427⟩,⟨Z372,(R u21 Z1449 21),Z2594,Z3680⟩,⟨(R (R Z588 u28 28) u44 44),(R u36 Z1774 36),Z2826,Z3881⟩,⟨(R u114 Z929 114),Z2019,(R (R Z3180 u58 58) u64 64),Z4021⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4164,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1200 32),Z2330,Z3509⟩,⟨(R u65 Z441 65),(R u78 Z1532 78),Z2647,Z3733⟩,⟨(R u78 Z718 78),(R (R u36 Z1839 36) u44 44),(R Z2881 u64 64),(R Z3915 u60 60)⟩,⟨Z989,(R Z2059 u100 100),(R (R Z3237 u47 47) u59 59),Z4043⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1242 57),(R u111 (R u79 Z2417 79) 111),Z3566⟩,⟨Z495,(R u91 (R u79 Z1598 79) 91),(R u37 (R u21 Z2716 21) 37),Z3786⟩,⟨(R u32 Z794 32),Z1905,(R u57 Z2925 57),(R Z3937 u60 60)⟩,⟨(R u85 Z1060 85),Z2117,Z3304,Z4095⟩⟩,⟨⟨(R u78 Z284 78),(R Z1339 u122 122),(R u111 Z2467 111),Z3637⟩,⟨(R u79 Z543 79),(R u101 (R u65 Z1698 65) 101),Z2793,Z3830⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1962 37),Z3105,Z4000⟩,⟨(R u85 Z1104 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3328,Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
