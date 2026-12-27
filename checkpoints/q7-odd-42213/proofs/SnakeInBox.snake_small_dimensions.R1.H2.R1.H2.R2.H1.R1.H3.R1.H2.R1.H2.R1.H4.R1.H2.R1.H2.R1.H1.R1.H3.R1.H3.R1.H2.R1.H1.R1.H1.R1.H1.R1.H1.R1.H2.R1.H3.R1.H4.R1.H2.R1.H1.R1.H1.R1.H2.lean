import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2598907 : Store4 := (node (node (node (node (node (lf 57349) (lf 1548469) (lf 69826438291503) (lf 14228111444)) (node (lf 114910844559497) (lf 14832738501) (lf 16980599003) (lf 114910844559497)) (node (lf 122056126677134) (lf 51682885648406) (lf 3211569) (lf 122056126677134)) (node (lf 11879686309) (lf 123709958095056) (lf 10201251864) (lf 11879686309))) (node (node (lf 10000343173) (lf 5167947781) (lf 1007715) (lf 15435915366)) (node (lf 10182836929063844724740) (lf 1712209) (lf 69827176546398) (lf 10182836929063844724740)) (node (lf 12148088997) (lf 8255168603) (lf 3260747) (lf 12148088997)) (node (lf 26941055115281) (lf 60480052543526) (lf 126455112319016) (lf 26941055115281))) (node (node (lf 13355786375) (lf 113263053914246) (lf 2056419) (lf 16107159664)) (node (lf 30238247673875) (lf 132506252353741) (lf 3211535) (lf 30238247673875)) (node (lf 88859811120685952352403462) (lf 139103053766869) (lf 3342691) (lf 88859811120685952352403462)) (node (lf 92484965266054652776169490) (lf 16712016041) (lf 136351522422836) (lf 92484965266054652776169490))) (node (node (lf 92919001325703) (lf 1925325) (lf 16712130791) (lf 92919001325703)) (node (lf 17593863946248) (lf 50583239802948) (lf 3326241) (lf 17593863946248)) (node (lf 1044931881915957412) (lf 69825364451415) (lf 13087408144) (lf 1044931881915957412)) (node (lf 9002857884217955877012) (lf 13429734148749316948012) (lf 15033983072) (lf 9002857884217955877012)))) (node (node (node (lf 1597573) (lf 12685058221) (lf 1974385) (lf 1925206)) (node (lf 1543675923) (lf 5436465223) (lf 68726792364093) (lf 1543675923)) (node (lf 303139) (lf 123709622493337) (lf 3244349) (lf 303139)) (node (lf 15906218149) (lf 1892579) (lf 15771828248) (lf 15906218149))) (node (node (lf 13221666949) (lf 14295801989) (lf 811059) (lf 138553901154406)) (node (lf 117108257235091) (lf 53331750412305) (lf 3162371) (lf 117108257235091)) (node (lf 810742502202318980) (lf 53332555817045) (lf 3178845) (lf 810742502202318980)) (node (lf 11879686313) (lf 9076870068535266394310) (lf 136350717116456) (lf 11879686313))) (node (node (lf 1677795335) (lf 5369282628) (lf 1728691) (lf 1677795335)) (node (lf 47832447000599) (lf 1080978823360118928) (lf 3326229) (lf 47832447000599)) (node (lf 26940786663461) (lf 15101305045) (lf 3285391) (lf 26940786663461)) (node (lf 33538661834773) (lf 893035) (lf 14227767350) (lf 33538661834773))) (node (node (lf 1207006484530044932) (lf 1925339) (lf 136905708437720) (lf 1207006484530044932)) (node (lf 118757524684948) (lf 121510599237829) (lf 3309861) (lf 118757524684948)) (node (lf 876603) (lf 15101321435) (lf 126453501706256) (lf 876603)) (node (lf 3691397142) (lf 139104396091597) (lf 16107724912) (lf 3691397142)))) (node (node (node (lf 106662426886276) (lf 1548465) (lf 62129722499121) (lf 1032278)) (node (lf 1220629) (lf 7449731143) (lf 68726725247036) (lf 1220629)) (node (lf 1351717) (lf 123159866671256) (lf 3227973) (lf 1351717)) (node (lf 3288719399) (lf 1099008067021586596) (lf 10201579544) (lf 3288719399))) (node (node (lf 1543577607) (lf 6912860231) (lf 2056437) (lf 16643981419)) (node (lf 12147957909) (lf 62128917192781) (lf 3227907) (lf 12147957909)) (node (lf 56628003282983) (lf 68725987057749) (lf 3342685) (lf 56628003282983)) (node (lf 16174686377) (lf 9076870067985174806694) (lf 13087703092) (lf 16174686377))) (node (node (lf 1677795333) (lf 647245) (lf 16712114389) (lf 1677795333)) (node (lf 10256777027746147745798) (lf 5704933395) (lf 3293463) (lf 10256777027746147745798)) (node (lf 26391030841380) (lf 16980353237) (lf 3187075) (lf 26391030841380)) (node (lf 32988906012692) (lf 1941739) (lf 876598) (lf 32988906012692))) (node (node (lf 11610988677) (lf 6241787981) (lf 2056315) (lf 11610988677)) (node (lf 155037179535378) (lf 9002984002601856041108) (lf 3309863) (lf 155037179535378)) (node (lf 1417261) (lf 53332690051105) (lf 136349106503696) (lf 1417261)) (node (lf 8254890043) (lf 9298240007368015970476) (lf 14227783764) (lf 8254890043)))) (node (node (node (lf 4630585349) (lf 1728707) (lf 62129655382064) (lf 131956428636256)) (node (lf 29138736029701) (lf 7449731087) (lf 1139548160517701820) (lf 29138736029701)) (node (lf 10773132750418740527108) (lf 6376104027) (lf 3227975) (lf 10773132750418740527108)) (node (lf 495422350444249102) (lf 1099008067021340836) (lf 13087604776) (lf 495422350444249102))) (node (node (lf 4764917767) (lf 56630687948871) (lf 2056439) (lf 1032299)) (node (lf 12147925125) (lf 62128917192721) (lf 3318163) (lf 12147925125)) (node (lf 56628540203047) (lf 12839492374438441861196) (lf 3342687) (lf 56628540203047)) (node (lf 3959857203) (lf 132506789404841) (lf 126455917625396) (lf 3959857203))) (node (node (lf 2751602697) (lf 876635) (lf 16980549813) (lf 2751602697)) (node (lf 18143619768341) (lf 14295916691) (lf 3178785) (lf 18143619768341)) (node (lf 128104447402121) (lf 69825498701915) (lf 83572547584016) (lf 128104447402121)) (node (lf 846776247694688404) (lf 1941613) (lf 16912449590) (lf 846776247694688404))) (node (node (lf 13892722831) (lf 7315628109) (lf 8523833435) (lf 13892722831)) (node (lf 120956615032972) (lf 52232641470487) (lf 3244331) (lf 120956615032972)) (node (lf 4094009381) (lf 53332622835744) (lf 98966247473176) (lf 4094009381)) (node (lf 68723570810925) (lf 62129856897071) (lf 15772319828) (lf 68723570810925))))) (node (node (node (node (lf 155653) (lf 16980091061) (lf 110620845065368920025317422) (lf 15033172054)) (node (lf 792713258540826760) (lf 15906480325) (lf 2072701) (lf 792713258540826760)) (node (lf 53328528744465) (lf 47834259308566) (lf 3277107) (lf 53328528744465)) (node (lf 15906250925) (lf 123709958062288) (lf 123155503644696) (lf 15906250925))) (node (node (lf 13221568645) (lf 5704818693) (lf 1007699) (lf 15772467302)) (node (lf 10182981044251920580612) (lf 6510223439) (lf 8523825262) (lf 10182981044251920580612)) (node (lf 11342749829) (lf 4501428942933745877018) (lf 3293515) (lf 11342749829)) (node (lf 62125695672361) (lf 56631426072614) (lf 11275165736) (lf 62125695672361))) (node (node (lf 7305658333200028598407) (lf 5436399685) (lf 2056403) (lf 138555109113976)) (node (lf 47830433718291) (lf 123709085556881) (lf 3178773) (lf 47830433718291)) (node (lf 127004935774343) (lf 14832853205) (lf 3178861) (lf 127004935774343)) (node (lf 12148170899) (lf 136905372803241) (lf 138550545711156) (lf 12148170899))) (node (node (lf 84122371432581) (lf 1695939) (lf 2039929) (lf 84122371432581)) (node (lf 17593863929864) (lf 50583239802900) (lf 3178789) (lf 17593863929864)) (node (lf 385069) (lf 69825364418639) (lf 116557896908816) (lf 385069)) (node (lf 1098981675319459988) (lf 13429788191944845393964) (lf 15436636262) (lf 1098981675319459988)))) (node (node (node (lf 1204359) (lf 139100905971885) (lf 62129856946257) (lf 16107044950)) (node (lf 3422724115) (lf 6376005711) (lf 68727664902236) (lf 3422724115)) (node (lf 319523) (lf 136903762026649) (lf 3309885) (lf 319523)) (node (lf 12684992653) (lf 15906709669) (lf 131951596797976) (lf 12684992653))) (node (node (lf 13221798021) (lf 954875284410613892) (lf 679987) (lf 15436071014)) (node (lf 12147925139) (lf 6510223437) (lf 3187075) (lf 12147925139)) (node (lf 1368103) (lf 68725987057755) (lf 3244381) (lf 1368103)) (node (lf 11879686289) (lf 9076870068535266394278) (lf 138549740404776) (lf 11879686289))) (node (node (lf 2751537159) (lf 4698177544) (lf 9224480056518695862450) (lf 2751537159)) (node (lf 47832446984211) (lf 1728595) (lf 3211543) (lf 47832446984211)) (node (lf 22542605918217) (lf 139103322218701) (lf 3309935) (lf 22542605918217)) (node (lf 29140480991253) (lf 909419) (lf 704566) (lf 29140480991253))) (node (node (lf 9731940485) (lf 1053962173398220994) (lf 1121531563521933528) (lf 9731940485)) (node (lf 118757524684936) (lf 9003002018649834406084) (lf 3326245) (lf 118757524684936)) (node (lf 10994736881380318609442) (lf 15101321423) (lf 9664552976) (lf 10994736881380318609442)) (node (lf 30239925518358) (lf 139104396091565) (lf 16644595832) (lf 30239925518358)))) (node (node (node (lf 1089541) (lf 1540272) (lf 62129789829200) (lf 126458870415456)) (node (lf 29138736029715) (lf 5302181903) (lf 1139548161054703836) (lf 29138736029715)) (node (lf 29140078370853) (lf 136354006204568) (lf 3293509) (lf 29140078370853)) (node (lf 7449485359) (lf 1062977070576468132) (lf 442403) (lf 7449485359))) (node (node (lf 2617319431) (lf 6912925767) (lf 2007267) (lf 16644923512)) (node (lf 14295441557) (lf 7584096337) (lf 3252619) (lf 14295441557)) (node (lf 30239321546759) (lf 68725987057741) (lf 3211615) (lf 30239321546759)) (node (lf 16174686353) (lf 16175145191) (lf 116560312827956) (lf 16174686353))) (node (node (lf 2751537157) (lf 745549) (lf 16712114357) (lf 2751537157)) (node (lf 10268893331) (lf 6107619411) (lf 3326231) (lf 10268893331)) (node (lf 22542538801160) (lf 16980353229) (lf 3219847) (lf 22542538801160)) (node (lf 29140413874196) (lf 1958123) (lf 1925174) (lf 29140413874196))) (node (node (lf 918828891648401540) (lf 7315529805) (lf 8523849851) (lf 918828891648401540)) (node (lf 1269907) (lf 9003002017000365523092) (lf 3326247) (lf 1269907)) (node (lf 3288703013) (lf 53332689952801) (lf 138548129792016) (lf 3288703013)) (node (lf 549472143847866394) (lf 1957999) (lf 123159530176596) (lf 549472143847866394)))) (node (node (node (lf 2483200005) (lf 1859779) (lf 1085498367919587536) (lf 136354475212896)) (node (lf 46730922074117) (lf 4058707078566841466894) (lf 9335178535360133824700) (lf 46730922074117)) (node (lf 99517413531813) (lf 6241869907) (lf 3162443) (lf 99517413531813)) (node (lf 1450033) (lf 1892455) (lf 116559507521576) (lf 1450033))) (node (node (lf 4765048839) (lf 56630687883271) (lf 2023651) (lf 1925246)) (node (lf 14295408773) (lf 101553901350691461298487312) (lf 3326211) (lf 14295408773)) (node (lf 56628003266567) (lf 12839492372788973043788) (lf 3162467) (lf 56628003266567)) (node (lf 3557187603) (lf 136904835915945) (lf 12080472116) (lf 3557187603))) (node (node (lf 2751668233) (lf 1486246157188972620) (lf 2007253) (lf 2751668233)) (node (lf 13745439023113) (lf 981901281160872082) (lf 3211553) (lf 13745439023113)) (node (lf 128104984289445) (lf 53332690001999) (lf 92368640737296) (lf 128104984289445)) (node (lf 1098981675319574692) (lf 68727060930637) (lf 1032246) (lf 1098981675319574692))) (node (node (lf 1187857) (lf 14027432133) (lf 8523833403) (lf 1187857)) (node (lf 120958896783508) (lf 47834326425623) (lf 3309867) (lf 120958896783508)) (node (lf 3020201997) (lf 53332488618016) (lf 10200989720) (lf 3020201997)) (node (lf 1423171021246464044) (lf 69826572574799) (lf 131955623329876) (lf 1423171021246464044))))) (node (node (node (node (lf 155655) (lf 1548461) (lf 110621361574202983892762670) (lf 15435874390)) (node (lf 936828446616682632) (lf 13758931085) (lf 68727732019261) (lf 936828446616682632)) (node (lf 158331889188880) (lf 51682885550102) (lf 3309875) (lf 158331889188880)) (node (lf 12684992677) (lf 123709823844560) (lf 126454038577176) (lf 12684992677))) (node (node (lf 13221601413) (lf 1459212463857246212) (lf 1007667) (lf 131956831289446)) (node (lf 10268876947) (lf 7583965263) (lf 8523825246) (lf 10268876947)) (node (lf 12148121765) (lf 9224371956933029675162) (lf 3342667) (lf 12148121765)) (node (lf 62125695639569) (lf 60480052314150) (lf 15771959336) (lf 62125695639569))) (node (node (lf 1122313) (lf 4765294601) (lf 2056371) (lf 16644030584)) (node (lf 30238247673863) (lf 132506252353681) (lf 3227925) (lf 30238247673863)) (node (lf 11275657350) (lf 123709890928845) (lf 3309933) (lf 11275657350)) (node (lf 1482805) (lf 1117024664621465768) (lf 12080627764) (lf 1482805))) (node (node (lf 92919001325701) (lf 1925327) (lf 1121531563521933528) (lf 92919001325701)) (node (lf 84122707067016) (lf 46734747664404) (lf 3227941) (lf 84122707067016)) (node (lf 483373) (lf 12913153249393756520526) (lf 9664380944) (lf 483373)) (node (lf 30239992635415) (lf 16980517101) (lf 1597547) (lf 30239992635415)))) (node (node (node (lf 1597575) (lf 16980091061) (lf 62129856946225) (lf 16643981398)) (node (lf 3422740499) (lf 7449747535) (lf 68727664902204) (lf 3422740499)) (node (lf 417827) (lf 136904298930329) (lf 3350935) (lf 417827)) (node (lf 15906349229) (lf 15906414757) (lf 136349643374616) (lf 15906349229))) (node (node (lf 7231862348606289805445) (lf 1630279) (lf 67076786634802) (lf 16107044971)) (node (lf 14295408787) (lf 7583965261) (lf 3195139) (lf 14295408787)) (node (lf 30239724216359) (lf 68725718605909) (lf 3277149) (lf 30239724216359)) (node (lf 16174686381) (lf 8781695141208057757862) (lf 11275321384) (lf 16174686381))) (node (node (lf 1140924421) (lf 5369282568) (lf 16980582645) (lf 1140924421)) (node (lf 47832446984199) (lf 5839167571) (lf 3227927) (lf 47832446984199)) (node (lf 26940786663433) (lf 15101305037) (lf 3342703) (lf 26940786663433)) (node (lf 33538661720085) (lf 876643) (lf 15033172022) (lf 33538661720085))) (node (node (lf 11611021453) (lf 1679437) (lf 136905708339416) (lf 11611021453)) (node (lf 118757524668552) (lf 8117540287063797563540) (lf 3211559) (lf 118757524668552)) (node (lf 1925293) (lf 1843297) (lf 15771762704) (lf 1925293)) (node (lf 3691298838) (lf 16980484301) (lf 16913031292) (lf 3691298838)))) (node (node (node (lf 1409359877) (lf 1614019) (lf 62129789829168) (lf 15033262176)) (node (lf 46730922074131) (lf 7449862223) (lf 1139548161054703804) (lf 46730922074131)) (node (lf 29139809902597) (lf 136354476007576) (lf 3342661) (lf 29139809902597)) (node (lf 3154436111) (lf 1099005867595432100) (lf 98967321215016) (lf 3154436111))) (node (node (lf 4764803079) (lf 5839052807) (lf 2007251) (lf 16912449643)) (node (lf 117108257235077) (lf 6510223377) (lf 3260675) (lf 117108257235077)) (node (lf 56628540153895) (lf 68725718556749) (lf 3277151) (lf 56628540153895)) (node (lf 1466419) (lf 16712016103) (lf 12080300084) (lf 1466419))) (node (node (lf 22541666230281) (lf 876621) (lf 2072821) (lf 22541666230281)) (node (lf 10268893319) (lf 5839151123) (lf 3244315) (lf 10268893319)) (node (lf 26391030841352) (lf 1826911) (lf 3309947) (lf 26391030841352)) (node (lf 270245118056103956) (lf 1925347) (lf 16107044918) (lf 270245118056103956))) (node (node (lf 1216014783430647814) (lf 6241755205) (lf 8389615707) (lf 1216014783430647814)) (node (lf 1794203) (lf 9003002018649834291348) (lf 3162411) (lf 1794203)) (node (lf 4094042157) (lf 53332622934096) (lf 9664708624) (lf 4094042157)) (node (lf 1548349) (lf 69826572574823) (lf 126458065109076) (lf 1548349)))) (node (node (node (lf 4630683653) (lf 1613893) (lf 1085498367919587504) (lf 138553498501216)) (node (lf 46732801155093) (lf 14966989007) (lf 1139544861982818492) (lf 46732801155093)) (node (lf 11611218085) (lf 8255152219) (lf 3195211) (lf 11611218085)) (node (lf 26941189333009) (lf 61029808365607) (lf 11274993704) (lf 26941189333009))) (node (node (lf 10134560903) (lf 12027736550504854511622) (lf 2023635) (lf 136355548954736)) (node (lf 14295670933) (lf 132506252353743) (lf 3350935) (lf 14295670933)) (node (lf 56628540137479) (lf 123709890978005) (lf 3228003) (lf 56628540137479)) (node (lf 3959873587) (lf 16712081641) (lf 15772057652) (lf 3959873587))) (node (node (lf 84122371432583) (lf 1679555) (lf 2007221) (lf 84122371432583)) (node (lf 17593863946260) (lf 1744981) (lf 3244321) (lf 17593863946260)) (node (lf 128104984289417) (lf 69825498701911) (lf 98965710602256) (lf 128104984289417)) (node (lf 1098981675319574676) (lf 68727060930605) (lf 14228676692) (lf 1098981675319574676))) (node (node (lf 44533509529617) (lf 14832771277) (lf 8255135803) (lf 44533509529617)) (node (lf 120958896734348) (lf 52232641372183) (lf 3326251) (lf 120958896734348)) (node (lf 7315234853) (lf 1013431976714764496) (lf 13087473688) (lf 7315234853)) (node (lf 1423205656064114732) (lf 69826572574767) (lf 136353669906516) (lf 1423205656064114732))))) (node (node (node (node (lf 1161947396767268868) (lf 2072765) (lf 131957436268750) (lf 876630)) (node (lf 1204243) (lf 1695823) (lf 68727731888189) (lf 1204243)) (node (lf 158336117121040) (lf 136904298930389) (lf 3178813) (lf 158336117121040)) (node (lf 11611185293) (lf 1594332549051342882) (lf 10201423896) (lf 11611185293))) (node (node (lf 11074183301) (lf 14295867589) (lf 811091) (lf 136354877866086)) (node (lf 99516071190675) (lf 62128917192783) (lf 8523726942) (lf 99516071190675)) (node (lf 12148056197) (lf 1810525) (lf 3211601) (lf 12148056197)) (node (lf 11216124826914795126800) (lf 128108608413863) (lf 131952670539816) (lf 11216124826914795126800))) (node (node (lf 22541666164743) (lf 5436399625) (lf 1859763) (lf 16912466044)) (node (lf 47830433718279) (lf 1008921229322190992) (lf 3277077) (lf 47830433718279)) (node (lf 1384489) (lf 139103322218709) (lf 3342701) (lf 1384489)) (node (lf 33538661834789) (lf 1925227) (lf 1597494) (lf 33538661834789))) (node (node (lf 92919001391241) (lf 1794243) (lf 136905708437736) (lf 92919001391241)) (node (lf 972861642219094152) (lf 50583239688212) (lf 3260709) (lf 972861642219094152)) (node (lf 876589) (lf 12913288357932669026382) (lf 123154966773776) (lf 876589)) (node (lf 3691397158) (lf 16175177901) (lf 1925315) (lf 3691397158)))) (node (node (node (lf 1597587) (lf 16980091053) (lf 62129856716849) (lf 16912449622)) (node (lf 14161191059) (lf 6375989319) (lf 68727664771132) (lf 14161191059)) (node (lf 811043) (lf 136354476007636) (lf 3178821) (lf 811043)) (node (lf 15906218125) (lf 1099008067021586628) (lf 138548666662936) (lf 15906218125))) (node (node (lf 1105927) (lf 5839118407) (lf 2023669) (lf 16108052592)) (node (lf 10268876933) (lf 5436448785) (lf 3219847) (lf 10268876933)) (node (lf 25841275035655) (lf 53332555767885) (lf 3293533) (lf 25841275035655)) (node (lf 11879653521) (lf 9076870068535266164902) (lf 12080037940) (lf 11879653521))) (node (node (lf 22541666164741) (lf 5369266184) (lf 2040053) (lf 22541666164741)) (node (lf 10256632912558071889926) (lf 6107603027) (lf 3277079) (lf 10256632912558071889926)) (node (lf 26940786647049) (lf 16980386013) (lf 3252619) (lf 26940786647049)) (node (lf 32988906012708) (lf 1007723) (lf 15435874358) (lf 32988906012708))) (node (node (lf 13758505101) (lf 5436448837) (lf 136905574121688) (lf 13758505101)) (node (lf 155035032051730) (lf 9003002018649834406036) (lf 3227943) (lf 155035032051730)) (node (lf 1917100) (lf 53332690051153) (lf 131951059927056) (lf 1917100)) (node (lf 4094124083) (lf 16980484269) (lf 1597566) (lf 4094124083)))) (node (node (node (lf 2483101701) (lf 1630403) (lf 62129789599792) (lf 15772418144)) (node (lf 46732801122323) (lf 6375989263) (lf 1139548161054572732) (lf 46732801122323)) (node (lf 10773096719422698307588) (lf 1794139) (lf 3211591) (lf 10773096719422698307588)) (node (lf 7449468967) (lf 1099008066618687652) (lf 11274731560) (lf 7449468967))) (node (node (lf 2617434119) (lf 6912794631) (lf 2007219) (lf 16913358972)) (node (lf 117110136316053) (lf 7583965201) (lf 3293443) (lf 117110136316053)) (node (lf 30239724199943) (lf 12839366271999406669900) (lf 3318163) (lf 30239724199943)) (node (lf 3691421747) (lf 15638257833) (lf 123157382692916) (lf 3691421747))) (node (node (lf 1677860873) (lf 745551) (lf 16980549845) (lf 1677860873)) (node (lf 1253401) (lf 14698586323) (lf 3293467) (lf 1253401)) (node (lf 26391030824968) (lf 53332690034775) (lf 3342715) (lf 26391030824968)) (node (lf 32988905898004) (lf 2056427) (lf 16643981366) (lf 32988905898004))) (node (node (lf 9731956871) (lf 7315497029) (lf 8389615675) (lf 9731956871)) (node (lf 103364428988556) (lf 52232641470535) (lf 3195179) (lf 103364428988556)) (node (lf 7315267629) (lf 53332622934048) (lf 92369177608216) (lf 7315267629)) (node (lf 68723570860085) (lf 62129856897103) (lf 14227955796) (lf 68723570860085)))) (node (node (node (lf 4630814725) (lf 5704884293) (lf 1085498367919390896) (lf 15033417824)) (node (lf 46732801122309) (lf 8781650092566125265038) (lf 69827243663455) (lf 46732801122309)) (node (lf 99517145063557) (lf 6376087635) (lf 3244363) (lf 99517145063557)) (node (lf 62125695688745) (lf 60480052543558) (lf 123156577386536) (lf 62125695688745))) (node (node (lf 11208302727) (lf 127007486173319) (lf 2023603) (lf 138554572243056)) (node (lf 1237015) (lf 123709085573265) (lf 3178765) (lf 1237015)) (node (lf 88859811084653856798556166) (lf 15101305051) (lf 3309923) (lf 88859811084653856798556166)) (node (lf 3691405331) (lf 16175145129) (lf 131953475846196) (lf 3691405331))) (node (node (lf 92918464454791) (lf 1794253) (lf 16443416757) (lf 92918464454791)) (node (lf 13745371906056) (lf 51132995510293) (lf 3293473) (lf 13745371906056)) (node (lf 792726454291169416) (lf 69825498701903) (lf 9664118800) (lf 792726454291169416)) (node (lf 1098977826827436180) (lf 62129722466349) (lf 1597526) (lf 1098977826827436180))) (node (node (lf 2951695233922430500872) (lf 15906513101) (lf 114248139091603012690067514) (lf 2951695233922430500872)) (node (lf 10403111055) (lf 51682885648454) (lf 3178801) (lf 10403111055)) (node (lf 7315365933) (lf 123709958095064) (lf 116558433779736) (lf 7315365933)) (node (lf 12685058221) (lf 69826438291535) (lf 138552693194836) (lf 12685058221))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfa23fc3cf08fd 0xd4424d46498466 0x76421b81e28c97 0x193605c811f03b3) (w 0xc02327c4730949 0x61c07b4651859a 0x108c1704653830a 0x108c25246558916)) (q (w 0xa1614280728caf 0x126624e84310931 0x77224ec09d03a1 0x10cc1cc46598402) (w 0x4b40f343938726 0x13e408b816b0733 0x12c425584b309c6 0x124a32dc0070952))) (q (q (w 0x197622b848107ca 0x7a232fc05701c1 0xda41354661884a 0x10ac180466386d6) (w 0xbd421a82ec8ccb 0xbd60db81e885db 0x170a21ac2cd05c5 0x17fa333c5bf07ca)) (q (w 0x124a334c5fb07ca 0x10bc236466b8872 0x154c28e446d88de 0x19b616682fe88df) (w 0x11a2232c45108c9 0x108c250466f889a 0x33a339c2ff0ce3 0x6a40b746758996)))) (q (q (q (w 0x19e60db81d28cef 0x19ee19383d90935 0x134233ec3e50931 0xfd420b44b98972) (w 0x13ec29b852289a3 0x19ca33fc16b04b6 0x125a149c2930532 0x125a14cc4590406)) (q (w 0x13f2339c32703ea 0x133227ec16b097a 0x2cc2d944cd8a9e 0x115c17746818162) (w 0x12f4269468386a2 0x1a160c0816e89a7 0x12622f5c5eb0021 0xb921a9c35307d2))) (q (q (w 0x60c0b743e9859a 0x1a2623c84a48d0f 0x129a27dc4fb02d5 0xd3c14c468b87ea) (w 0x1a3e32b83008d1b 0xe42348c2070425 0x11cc247469387b2 0x1a5e227846a8d2b)) (q (w 0xdd234cc35d05fd 0x6dc0f3469b864e 0x1a7e2a784b08d3b 0x146c255850f0449) (w 0x6241f846a184b6 0x922351c38f072a 0x1a7c28f46a5845a 0x19d234fc25b000e))))) (q (q (q (q (w 0x12be00384ad095e 0x1a62353c1b7039d 0x87417046a9859a 0x1ab607a83248d57) (w 0x5ba357c12503b5 0x12f425d420f841e 0x12f6349848a8977 0xdd2349c4730915)) (q (w 0xacc1bc46b18566 0x1ad623084668d67 0xdea120c2170481 0x113c23346b78566) (w 0x1aee159824c8d73 0x32418246bd80b6 0x1b060db81ea8d7f 0x5ba361c35d0d7d))) (q (q (w 0x1b161098205840a 0x119a15cc2b906f1 0x12c400346c788a6 0x113c1c744b18966) (w 0x1b26081837a8967 0xe9e1d384610d71 0xf8235cc2770915 0x96c28d84ab0a86)) (q (w 0x1b3604e86788d97 0x1b22367c05b0499 0x6dc0e846c98566 0x13e627c816a8da3) (w 0x92a369c42903cd 0x147c12d46d580b6 0x826104816e8a3f 0x1b5e14c844503c1)))) (q (q (q (w 0x119a36cc09d03a5 0xfbc1c846db889a 0x1b7e21284a48dbb 0x12a625584a9000d) (w 0xb34255c0c90605 0x1b8e06280e08dc3 0x7aa372c09901c5 0x1b9e06483030856)) (q (w 0xc0a374c2290729 0x6940aa46eb8856 0x3cc07d46ed80b6 0x16741ae85ac8ddf) (w 0x1bce05f80e48de3 0xbba37ac30b08c9 0xc9c24546f786a2 0xf740fc848c8df3))) (q (q (w 0x2fc02280e48df7 0x96c23785328dfb 0x1bfe229846a88df 0x75a380c12703bd) (w 0x16c0aa47038222 0x1bfe18686fe8e0b 0x37a383c2b70831 0x109c1cf470980b6)) (q (w 0xe2c0ed470b8606 0x11a421c843f092a 0x76a1c5c45308da 0x60c24a84450302) (w 0x1c3e092816e8e1b 0x1282388c2b70499 0xc1c234471387ea 0x6040ec471588a2)))))) (q (q (q (q (q (w 0x18dc10447178426 0xed423347198406 0x1c7610e83968e37 0x19fa38dc4610e35) (w 0xe8a38fc3ff0802 0x4d41d24721884e 0xe2a392c3f50e47 0x11cc250438b8406)) (q (w 0x16c42de86628e4f 0x84c0d6816e8cc7 0x1ca61de863e835b 0xec2395c33f06fd) (w 0x84074472d845a 0xc9c176402181d6 0x11841da86968e5f 0x1cce15b824e8e63))) (q (q (w 0x6ac0b7473580b2 0x82439bc2130357 0x1cee227871a8e73 0x125a39ec7210605) (w 0xf641cb473f869e 0x1d0e1f284948e83 0x10723a2c2330c15 0x1a140f147478766)) (q (w 0x2dc17841e38426 0x1d2e1fa87268e93 0x76a3a6c3b10789 0xe123a7c433088e) (w 0x12ec003427f84fe 0x1d4602c824e8977 0x1d4e32081a50ae9 0xc0a380c45d0e01)))) (q (q (q (w 0xef423647558466 0x1d6611983a48eaf 0x126a3adc2b709a1 0xa7a3aec3d908e2) (w 0xfd43ac429f80f2 0x15cc0d2863e8eb3 0x18940d285688ebf 0x1d8e1de84668ec3)) (q (w 0x12523b2c34705dd 0x11cc251476788aa 0x1dae22083968ed3 0xf4424a476d8926) (w 0x80c0ee81e3088a 0xa16012828483c7 0x8aa16dc21905b5 0xf4c203422b842a))) (q (q (w 0xfc61e883f0880f 0xf8a32cc0b10cb1 0xf241f043e38792 0x506085814087c3) (w 0x70209fc10b027d 0xf2c20241c1821a 0x100e1e58402880b 0x45a1c3c3cd070d)) (q (w 0x42408c41178212 0x1b7622a86dc8233 0x1d22374c45b0dd1 0x11543b6474988be) (w 0x1c36105870c8edb 0x1c7a149c3630525 0x174c0b7471f8796 0x426084865a8edf))))) (q (q (q (q (w 0x1a25bc4b7000d 0x12d400344ad895a 0x12d627a816a800f 0x7020b5c4f702d5) (w 0x14140e044f58a06 0x13de28d825a8383 0x96a281c51d04b5 0x148c12d45058a42)) (q (w 0x96e292825a8a37 0xe1a28ec53d070d 0x14fc1c345218a82 0xe1e29d83868a47) (w 0x11fa292c55708fd 0x154425a447f8aaa 0x13de2a884f6896b 0x12b21c3c551070d))) (q (q (w 0x154c0b544ad8aa6 0x140e2a9850282d7 0x1392262c54f0989 0x153c27744e58a9e) (w 0x14462a7851089df 0x147228cc54f0a31 0x1524273451d8a9e 0x1e2a4800689cf)) (q (w 0x135a282c5490a09 0x14dc26f44d78a6e 0x144e29b851289bf 0x12da297c5370a5d) (w 0x14dc28d44b78a6e 0x13ae28684ea8a37 0x1322279c50d09e5 0x143427044c98a1a)))) (q (q (q (w 0x14362f3801089c3 0x42131c2630021 0x85400842198432 0x14de2f28010842b) (w 0x4210bc2170021 0x974008421b8436 0x99e133801084bb 0x4229dc5990021)) (q (w 0x17b4008453d8bba 0x15062f780108a7f 0x422a4c5e90021 0x171c008454f8bbe) (w 0x154e2f180108aa3 0x422aac57d0021 0x16c400845578bc2 0x462b080108afb))) (q (q (w 0x9aa007c00f04d5 0x3413540098012 0x9ae0878520801b 0xe1a290c10f0a45) (w 0x43c28e4387821e 0x147622c870c821f 0x24006800f0bd5 0x8cc2dc45238c66)) (q (w 0xb5411a84b08ac3 0x16e22ccc301060a 0x8522d8c5bf07ea 0x87417945c785b2) (w 0xec41f984a28bbb 0x7a22efc44108e2 0x9c0ed45e1836a 0xb44167869e804f))))))) (q (q (q (q (q (q (w 0x1796159824e8bc7 0x12c22f3c6870931 0xd6434445e98182 0xa9c158825a8bdb) (w 0xdec33d84188bdf 0x18cc0d585708cb7 0x19ee06c81e88c67 0x24406c85e103c1)) (q (w 0x146c2a283e28d0f 0x1a7e0df81e887c7 0xd641bb470d8182 0x10ac0f447718652) (w 0x1dd605e82ee8ee7 0x19fa3aec75d0941 0xdd41fd847b065e 0x1dde2f684a7094a))) (q (q (w 0x20a3bcc13303d5 0xf2c209477b80da 0x3142f4477d8792 0x1dfe02d80e08bd3) (w 0x8f23c0c3f50825 0x123431a47838266 0x7ea3c2c3c9079e 0xf3c24547878a0e)) (q (w 0x1e2e0de842c8f13 0x13a23c6c477091d 0x128a3c7c119096e 0x64c25347918326) (w 0x69c25a84fe8f27 0x1e560de81e689ff 0xe8a3c4c3c90f11 0x26c07143a38072)))) (q (q (q (w 0xdc1d14797809e 0x1e6602d81528747 0x12c429680950675 0x12823cdc51f0a0a) (w 0x12923cec3cf0796 0x116436b479f88f6 0xde414684a08daf 0xac10a47a186be)) (q (w 0x1e9602d80e28f47 0x54a3d3c0470dc5 0xd5432747a98036 0x1eb61af84a48f57) (w 0x19523d7c47b0945 0x100a32ac26f04e6 0x11d424747b18a9a 0x24006854e8f67))) (q (q (w 0xb823dac609001e 0xfcc25047b7859e 0x1eee00685508f73 0x1ef61af83590a35) (w 0x1efe1af83590a3d 0x8f23e0c4050829 0xcc42ec47c38a2e 0x1f1e10081d88f8b)) (q (w 0x20a013c02703b9 0x6d4216408380ee 0xea41d383aa8f93 0x78e22c81e2874f) (w 0xec23e5c34705d9 0x117432c403f807e 0x17406a80ea8f9b 0x3a401e80ec8f9f))))) (q (q (q (q (w 0x1c863908648807b 0x1f461f381250721 0xe421c6c38d05e5 0x8cc35447d38712) (w 0x1f5616686488d53 0x1f5e057806301c9 0x1b123ecc1270a75 0xe241d341ab8356)) (q (w 0xb8a3edc461076a 0x31c25d47dd813a 0x147c12d85990186 0x8bc149829a8b33) (w 0x19ac3b1429387f6 0x1d8a14dc44f07ca 0x7fc357466b889a 0x1abe02b871083ff))) (q (q (w 0x1c4618c831f05c5 0x42e085810d03cd 0x1e8a086c4730859 0x1e8e0ec81dd0386) (w 0xbba3efc1b70859 0x115424b47e188b6 0x1f9616283808fc7 0x124a3f3c12103b1)) (q (w 0x1fa61f2849388aa 0xf943f5c2070931 0x1fbe15083808fdb 0x45a325c4570c95) (w 0x115c3b247f189ca 0x19e03380e48ecb 0x11b23b1c44f0ec5 0xd1417647f3861a)))) (q (q (q (w 0x1fde09081de8feb 0xae23fcc45303b9 0x2cc37b42b98206 0x80c3f346f788ae) (w 0x9fe13f84988ff7 0x1da23fec0d501c9 0x8043f347ff87ea 0x3ea401c0911003)) (q (w 0xe241ca48058402 0x20261a482ee900f 0xdf23a1c4550e85 0x6341f8480b869a) (w 0xc9619f832487e3 0x1a5a235c3bb08d5 0x83433e46978782 0x203e05887e6901b))) (q (q (w 0xcc417048118402 0x205609581549027 0xbaa40bc45b05d5 0x3a240cc34708ae) (w 0x29c0ef481b8166 0x7aa053c45d0242 0x3c29e481d8cca 0x207e2fc800d0012)) (q (w 0x208605280af0a79 0x1be1a6806f01f1 0x208e13c831904b5 0x1942232c30708c9) (w 0xac09448258192 0x1fde04887f6904f 0xab424582750491 0x27c25d482987b6)))))) (q (q (q (q (q (w 0x3c2aa482b812e 0x20b62c48009001a 0x1996064866503d1 0x123400d84bb1045) (w 0x20be0e7848f03a2 0x123a418c0d501cd 0xc3c074483383f2 0x6ec00f84ae906b)) (q (w 0xb7c0e881d7036e 0x11041038494895f 0x1de408b48378866 0x13e425b84e5019a) (w 0x5f4248483989f6 0xc0a41dc1f9039e 0x20f606681eb0076 0xe4a41fc35d0ca1))) (q (q (w 0x11d42164841843a 0x19c633883009087 0x78a422c05501c5 0x2fc07548478162) (w 0x212e13b82489093 0x1c4a426c2830455 0x10d2427c47306ba 0xf8424648518662)) (q (w 0x215605b880090a7 0x164a42bc24306e9 0x116c179410b8216 0x21661e087f28b27) (w 0x1afa355c3270d55 0x8cc35e46bf8466 0x217622182f290b7 0xe1242fc3510cf9)))) (q (q (q (w 0x11e4216429d853a 0xa24211869890c3 0x19407648638f42 0xae015822a90cb) (w 0x9fa433c19b0d21 0x81c1a9427f8696 0xd4e04886788697 0x208a1d3c461074d)) (q (w 0xd0432e48238792 0xf8e1e483e28683 0xa4a2efc4390bbd 0x10ec1d7429386c6) (w 0x70c05343ad875a 0xebe19a8654814f 0xa4a32ac35d0c91 0xcbc12d4293854a))) (q (q (w 0xd3c406465d8652 0x1b5c221838c90d3 0x8341a884970932 0x9ac216438d817a) (w 0x21ae09a81ea8daf 0x1c2236dc3c30db5 0xa04015486d8192 0xa6c1c7839110df)) (q (w 0x30c181487187ca 0x21d6119887385aa 0x79a43bc31306fd 0x1b4c1d0487983de) (w 0x8cc1cf46d38326 0x92416585dc90f7 0x32406f45dd85fe 0xc0c01b83a490fb))))) (q (q (q (q (w 0x12ec290823507ea 0x109c149825b0a36 0x14cc1b3487f8216 0x6fc0f548818a06) (w 0x1ae417048838196 0x65c2024885866a 0x12a426180a0910f 0x5cc08c48898216)) (q (w 0x68c0d082ba9117 0x27404a878e911b 0x54c06f81730136 0x1e3e085805b02aa) (w 0x223e06a80d30aad 0x34004800f0021 0xa741bf40118ada 0x32c0668888853b))) (q (q (w 0x88c2f148918192 0x12241ed82e305ce 0xd3c24d48938216 0xb041a68380912b) (w 0x6440cb8416912f 0x105c0bb83e29133 0x62c0b7489b8826 0x34207cc0f901f6)) (q (w 0x62e0f481e7006e 0x19fa44ec6610945 0x227e085836106c6 0x2224ec1b90939) (w 0xdda450c2c3057e 0x1c7a451c37904e2 0x42c3bb471f8216 0x12a608584a88eef)))) (q (q (q (w 0x12b2003c10b000d 0x42c2f144ad8216 0x12ee08584ba8bc7 0x12da258c10b0961) (w 0x42c27d44b78216 0x13f608584fc89f7 0x12d227cc10b09f1 0x42c0b544b58216)) (q (w 0x19fe085867e82d7 0x1e6a27fc10b09fd 0x42c2f4479b8216 0x166608585988bd3) (w 0x20ba257c10b095d 0x42c415482f8216 0x42e08588389057 0x17ea41cc2a30cfd))) (q (q (w 0x17aa452c58b0616 0x4fa453c0a5015e 0x14b2454c4b709e2 0x12dc27448ab8a0a) (w 0xacc20b48ad822e 0x22c61ae84a6915f 0x3c004800d0aad 0x12ec12d48b38c2e)) (q (w 0x7ac21483a0916b 0xefc20e48b7826a 0x111c21b87409173 0x63c0c680fc888f) (w 0x13dc29483368e83 0x74400d88ac9177 0x65c34e48ad839e 0xcb433f8769117b)))))))) (q (q (q (q (q (q (q (w 0x22fe0fc81f7066a 0xfec250828b0825 0x4ec20083a49183 0x147c415810f046a) (w 0xbfa09dc67f04b6 0x23161b188c3845e 0x8cc11a882b04d5 0x19d62568674918f)) (q (w 0x147a464c0891111 0x100a465c35b06ae 0x87c45a44038326 0x1cb6095872c919b) (w 0x6dc467c0c903d1 0x1f6e1e987da91a3 0x1d9e1e883d70ecd 0x27405f80e90b11))) (q (q (w 0x1ed421a86510122 0xe141c1832706aa 0x99413082c911a7 0x20541d548d584d2) (w 0xe4240ac3d507a6 0x10bc015c38f0056 0x6c42d28059102a 0x66c00888d50766)) (q (w 0xf44134826504c2 0xaa46ac2dd07aa 0xae1ea83d104c2 0x23440f488490b11) (w 0x2042e98609036e 0x99413088d511a6 0x7dc33f408184d2 0xf1c1fe869506b2)))) (q (q (q (w 0xf741ba863b052a 0x18da424c33107b6 0x22bc20c88490ece 0x8440cd862f0566) (w 0xb1c1d9841a9093 0xf4c42481b30837 0x98413288b307a2 0x206040884984d2)) (q (w 0x18ec469c35d0c9d 0x15b40d9862e91ab 0x22cc46a87b491af 0x236e020824091b3) (w 0x7a42c480bf1035 0x1ed42e981b711a2 0x17e4134826504c2 0x1a742e940818102))) (q (q (w 0xac21783ab0256 0xf541e982dd076e 0xeb410e86a48757 0x79c22d812b071e) (w 0xf541e883d3036e 0x17e41db85d3056e 0x9940d780110756 0x6c4317826104d2)) (q (w 0x1a9610887668757 0xac02c842f1029 0x66c0d983b30022 0xae134826504c2) (w 0xd5420586f90701 0x18ec239864f0ed2 0xec4116824d0542 0x7a237cc3d507a6))))) (q (q (q (q (w 0x8c01481b70de6 0xe5c2e983130456 0x44409586f9085e 0xf44130815702aa) (w 0x392379c2dd07aa 0x1a7405f814b06a6 0x174c02281b703d2 0x18bc379805b0b12)) (q (w 0x66c16e88490056 0x1f6c1d585a50102 0x2362015c6a50c6e 0x9a413282610612) (w 0xe043d5863a86a7 0x93c15082b30c2e 0x116c1cb821d05d2 0x20b402d81570222))) (q (q (w 0x9a4132826106a6 0x174a1a9c3d507a2 0x182441686f391a2 0x9a413282610612) (w 0xd4c31781b30836 0x1a9431b802b0bf2 0x66c04083ab0b4a 0xf44132826107a6)) (q (w 0x6d446785d28057 0x56c2d2408183b6 0x8b406f83ad00b6 0x4ac0ee84ab0122) (w 0x7a40f681b50856 0x20604083d30192 0x9841848609105a 0xc5422f826904ca)))) (q (q (q (w 0x84401585bd0ba6 0x1bf40f4415b8fb6 0x169408881b502ae 0x2dc42a81d903ba) (w 0x174c22f819b02b6 0x56e108802b0b7a 0x7743d184490e91 0x6ce22f80b7007a)) (q (w 0x20b422f80810c11 0x98413282690366 0xac2de821102b6 0x1174225415b8ba6) (w 0x9a41eb800b05b6 0x1432005c5bd07aa 0x9c0ee844b011e 0x1622013c3d507ae))) (q (q (w 0x1174013408f8162 0xac2de82110016 0x204047400b82b6 0x10bc0ee85d30c12) (w 0xac2de82110016 0x9e087851e8017 0xb341b0842d110a 0x128c14a839b078e)) (q (w 0x9843da864f08e6 0x17e431d826904ca 0x125431b81b502b6 0xf441eb8211086e) (w 0x116424a400b8016 0x1962015c3d107ae 0xe740f34081887e 0x11cc21684a3011f)))))) (q (q (q (q (q (w 0x7740da82cd0c76 0x2c31180b10ba6 0x84401586370c12 0x6ce09a81e682b7) (w 0x56c2fc88550b4a 0x2c40ee81b50ba6 0x117400586230422 0x6ce0db81b282b7)) (q (w 0x16f42d286230ba6 0xadc268863a8423 0x6bc0d880110c5e 0x994130819b0422) (w 0x56c005862304d2 0xfd402a88d682b7 0x18ec09a876902aa 0x56c416819b0ba6))) (q (q (w 0x188c130826504d2 0x18bc0d885a50016 0x2c311863b0ffe 0x1c72005c6a50c6e) (w 0x55c12780558222 0x1d9a0adc3d507a2 0x9a631b8211840e 0x1b0216dc3dd0cfd)) (q (w 0x5521a9c0c9026a 0x1c6401543ab826a 0x66c3ad402b8c6e 0x10de11683ac8837) (w 0x92a0adc05b02b5 0xf4402d815700aa 0x8aa02ac5a507aa 0x10ac255422b8052)))) (q (q (q (w 0x209c1c7444983d6 0xb54216444b8722 0x1a961d9862e89a3 0x20237cc0cb0601) (w 0x1b7c0f34081885e 0x3243b984aa8dfb 0x1c7611987208e33 0x8ee11d80cd0e79)) (q (w 0x76a38ec1350e39 0x55a390c42f087e 0x25c33a473d80b6 0x1d9e17b842c8e93) (w 0x84a3d1c4730919 0x4d43ac47db8402 0x20561ae83748eb3 0x17407548278566))) (q (q (w 0x1d1e1e987469093 0x2c1e883d31171 0xf443a3862e90ab 0x1c3425647478016) (w 0x1b4c0d3801f0a02 0x54c127823702e6 0x4d402d86cf02aa 0xb1c03d88550b4a)) (q (w 0x107c150826504c2 0xf441e9800b0c46 0x18220d3c5d30c5e 0x15b402b824d0466) (w 0x1d1c31181a7058a 0xf441e9841f0542 0x69e2c4862f0016 0x73a130c32b06e9))))) (q (q (q (q (w 0x146411e42c78372 0x14063ca84fe883f 0x15b61af83ff0941 0xdea369c3611169) (w 0x1d1e155824f04ea 0xf5c22c820d1129 0x116c0ad479587a2 0x19fc0bc873c90ab)) (q (w 0x225613883c7065a 0x22e6108864f0c6d 0x1c4433f81f70939 0x56c22e85bd013a) (w 0xf6c1fe83fb0bf2 0x106420b885507ba 0x12760d38589078e 0x11cc246840b0ed1))) (q (q (w 0x21560d382110c6e 0x14cc21682cd06c9 0x140c0f788cf8a42 0x122c18c88950a36) (w 0x21543b483fd0816 0xa2c23983c7075e 0x69c1088637093a 0x6fc21643af8b12)) (q (w 0x146c12d84bb0a42 0x21f41b082f70036 0x15401d85d30c12 0x1c1402d82ad02ae) (w 0xa2c1d785f908b6 0x11cc1e388b9093a 0x16940d382110c6e 0x84431b87ff0b12)))) (q (q (q (w 0x13840834055834e 0x1034245831904b6 0x69423983c70ed2 0x69c10886370c9e) (w 0x127614786ce875f 0xebc1ed83350915 0x18dc239864f093a 0xebe0d385890422)) (q (w 0x1276048834905e5 0x10f42e9860910fa 0x4440a9812b0762 0x93c116821d072e) (w 0x17e422d805b0d9e 0xf441e98623075e 0xebe2c4861707aa 0xeba3ccc1350f31))) (q (q (w 0x15410886370ffe 0x1da21d7c1a70b4a 0x18dc02a83af081e 0x7ea1d7c1a70422) (w 0x12d43888507013a 0x174a42ac3c70cfe 0x25429084b70f4e 0x1e5c18f8711085a)) (q (w 0x146c28188ce863f 0xf1c42a81ef063e 0x10343b4431f88e6 0x69c10886370f4f) (w 0xcd43ff831e90ab 0x2154460848b091a 0x84431b84730c9e 0x69c0d1819f0b12))))))) (q (q (q (q (q (q (w 0x18dc3d38054863f 0x93a3d3c1a70422 0xf1c45d485580b6 0x9d41388854912b) (w 0x122c45c8319112a 0x15418f87a71182 0x84431b8473075e 0x1560d385890b4a)) (q (w 0x56a18fc6b1034d 0x126c193831f06e6 0xf441eb820708aa 0x81c24d415b8b12) (w 0x81c32d431f864e 0x56c22a82b307ae 0x1dda0adc637034e 0xdce02a81a7078e))) (q (q (w 0xebe27c81330961 0xdc417084230945 0x126c13c837a8937 0xd641af889b04ee) (w 0x68c206841106e6 0x169402a815b033e 0x81c325415b834e 0x17e431b83d107ae)) (q (w 0xacc20c415b82b6 0x11ec33f4373834e 0xa9c20784a108f2 0x124a153c3c70562) (w 0xf5c1538375064e 0x68c0cf863707a2 0x1822153c1a706e6 0x56c15382b186ba)))) (q (q (q (w 0x193a0adc5a500aa 0x15602a815b0562 0x18ea0adc1351039 0xc64245405580aa) (w 0x31c25d42a788ea 0x7dc24642b18186 0xff427c437388ee 0x188c1db83ac881f)) (q (w 0x1540d383d30e26 0x8b431d84230256 0x32440e83050602 0x48422e83968823) (w 0x105c0bb84128927 0x174c208858882ef 0x14b419c44118c12 0x14b61b1849b8a0a))) (q (q (w 0x112232dc2350961 0xce06480350066 0xc643db821d0925 0x104402a83d507a2) (w 0x124e40180548893 0x6412d870d0975 0x10d443e83350066 0x12ac147849307d2)) (q (w 0xb3420883c70ba6 0x162430482690892 0x5ac27643e98b7a 0x124e13884188893) (w 0x7b41fe803b027d 0x13cc38c87ff0ed2 0x1540a383c704b6 0xd8c2c481a704d2))))) (q (q (q (q (w 0x77202ac41106c2 0x12340fa80bd0bc2 0x9a4239805507b6 0x1624064845f034e) (w 0xfa42fc85d30c76 0x22ea02ac6090b7a 0x9c420941a787b6 0x1822134c3db0916)) (q (w 0x15602a85890de6 0xfa6145828f0491 0x18da208c449027d 0xb3444244498f2a) (w 0x90404083b08b13 0xf5413283d3028a 0x10401f45e180aa 0xf4c058808101ca))) (q (q (w 0x15201fc05507aa 0x5641d440418162 0x2042f082410762 0xf5413283d3007e) (w 0xfe02a804101ca 0x32c040c2230975 0x8cc3aa824b019a 0x162412d803f0c46)) (q (w 0xc2402285f9059a 0x1541e380e901ca 0x1c0201fc0410ba6 0x3540f4850d036a) (w 0x10401f80bf01a6 0x193c251829506c2 0x11242e9805508e6 0xadc44c403f8c12)))) (q (q (q (w 0x56601182ec8083 0x22d2120c34f0fd5 0xcb404b88c5107a 0xf1c18485f9059a) (w 0x1482132c1b700aa 0x20f425b84498366 0x6dc1668097085a 0x6cc08745e18036)) (q (w 0x193c46283190a3e 0x116c17782cb085a 0x11cc1e385e10bf2 0x17860488327036e) (w 0x3b406980650a19 0x17842d280e9007a 0x24413c801b04ca 0x123c368848d039e))) (q (q (w 0x18dc0db847300aa 0x174c01f85bd0422 0x193c1b0813a84cb 0x10b446288bf086a) (w 0xc242fc82cd0b12 0x6dc2398055078e 0xfc2de81f703f2 0x1bce02e88308bc3)) (q (w 0x3cc01282850a1a 0x2cc17680fb01fa 0x9602a816d0692 0x1a742518197113d) (w 0x942fc85890c9e 0x7d40fc81f70bc2 0x18dc23983c704ca 0x174c01f85bd0422)))))) (q (q (q (q (q (w 0x7b2012c6170c12 0x9431d403f8256 0xd74327802a804b 0xe82015c0250c76) (w 0xfd438980558842 0x12d428381fc82db 0xf5c18f88268423 0x1a94132c02507a2)) (q (w 0x8b41d683b1085e 0x18dc09586990c46 0x193c34e86570366 0xd741ea83d30ba6) (w 0xac2de80250c76 0x10bc1d842858b4a 0x1a643118265045a 0x195c34586370256))) (q (q (w 0xf541e988d50d3a 0xd7401585bd0ba6 0x1072015c0250c76 0x195c32486230772) (w 0xf441e9802b0c5e 0x9431d835d0016 0x334258400b850a 0xae3f884f8804b)) (q (w 0x133a09ec13d0475 0x123a132c18b000e 0x5fc20c42858662 0x2e0058608863f) (w 0xf1e02380c701bd 0x105a1e8c03b02a9 0x23221e9c2950516 0x194417f83d58072)))) (q (q (q (w 0x7c0ab43d7859a 0x141e1478302883b 0xf3c0b484f50859 0x169618e842c8a1b) (w 0xbfc2dec2910e4d 0x95c19c45d386c6 0xc0c02383d084af 0x14321e8c2b10976)) (q (w 0xcb43d9450d879a 0x55c0c881408bc3 0xac432e45f982a6 0xb8c1b8835b01ba) (w 0x11c06f4609859a 0x188e1b085da8c2f 0xc0c317c03b02a5 0x176a023c0c7008e))) (q (q (w 0x111434685cd06ba 0x18de22c820d03c2 0x70231dc5290671 0x17e4216811902ca) (w 0x166427684e9063a 0x12dc135805b045e 0x30c06482b1095a 0x143413a82ff018e)) (q (w 0x31c06180c9000e 0x150c23b88528383 0x1a2e19684f70cfe 0x4640aa81630281) (w 0x7020b1c5f91116 0x19440e287d50446 0x1a3616682e305ca 0x70617f82330381))))) (q (q (q (q (w 0x13b4274823302c5 0x26c06d84ad096e 0x32406180c70d1a 0x714166865105fe) (w 0x1b3c145825a8d1b 0x32415880070a1a 0x10b2352c2fd0186 0x1a2c31d439d873a)) (q (w 0xd8c27b463b89ee 0xce42ed85d10a52 0xe743b4468b8906 0x11cc33f863b03de) (w 0x41c1b381a50342 0x13cc27085350bf2 0xdc4166825b0a0a 0x17440ab81530322))) (q (q (w 0x1a2c2ec85db06c6 0x6400f879706e2 0x1c440e280c90d4a 0xb9413a83c70d1a) (w 0x18b21cec2cd05c6 0xe7438444e18826 0xb3431186a4873b 0x141606380c9038a)) (q (w 0x2c2ec870f0c6d 0x1a4c13b82e08a6b 0xb341b38535066a 0xdea129c25304a2) (w 0x94c32e82e104de 0x14cc286850504a2 0xb3425680070976 0x26c048868d038a)))) (q (q (q (w 0x36406380c9012a 0x222c0234253873a 0x11e27583d10976 0x58a1e8c47f0859) (w 0x12b425b84ed09d2 0x59c0fd848c88ff 0x96c19c83cf02d2 0x12dc138850b0a62)) (q (w 0xc64411823510aa 0x11c181828f05be 0xb340e2809b012a 0x18d4434862c82cf) (w 0xf2c30a86931136 0x5a61b0825b0792 0x6840ab817b00fd 0xc8421681bd09f6))) (q (q (w 0x1d40b4836704b2 0x13a40838163025a 0x1e3c26084db09da 0x38413584ad096e) (w 0x8cc10f8243046a 0xa3c0b382e100b6 0x25402385390606 0x1d616681c50136)) (q (w 0x5520b3c37d0c29 0x19720bdc1531116 0x18e412d41fb8c72 0xd5c0fd82e1043e) (w 0xa3c023807506ba 0x26c04a82530606 0x714166868d073a 0xc0c12280de80eb))))))))) (q (q (q (q (q (q (q (q (w 0xdc400c80e283f7 0xb3417282e30c12 0xe76064859684a7 0x7ee16681fb05c9) (w 0xe72246c075073a 0x5a42d644c180ea 0xb7c12182350976 0xc0c14780950136)) (q (w 0x12342608651059a 0x3cc3ec416980ea 0xbc41e81b503c2 0xc64402825b0976) (w 0x168c0b482e1064e 0xc0c14780950136 0x165c2608651059a 0x117424680910402))) (q (q (w 0x21da0b4c21f00ea 0x5a4170848d864e 0xb3416e84630b3e 0x1304328835501ae) (w 0x130432886f100ea 0x5d4108407580ea 0x5540ca807e82d3 0x10b40dc84fb033a)) (q (w 0x1a40838259063a 0x14842fc81130672 0x91407182330486 0x14c425b80c90382) (w 0x12b427684db0562 0xbfc06184a9097e 0xb9413a8651018e 0x18e2034c2cd05c6)))) (q (q (q (w 0x8bc2cc83cb0e4e 0xb9413a8069065a 0x1a616682ff05c6 0x16ba03fc22f04b5) (w 0x19440648069013a 0x26c11182e480d3 0x1d41668069032b 0xa2c0b3825a80d3)) (q (w 0xac436783130542 0x7ec1aa80d705fa 0x9d4193871105ba 0x118c16682e305ca) (w 0x162412d416780d2 0x7061b0836308e6 0x1712121c34f10ed 0x11c12185c30382))) (q (q (w 0x27404a85bb0b6e 0x1d416682dd02ce 0x1a41aa846301ae 0x11c1668194808f) (w 0x13b41cf85f8808f 0x64433f816b052a 0x16ba034c15302ae 0x18e20b3c6510192)) (q (w 0xac403f41958f3a 0x5d40c8821080ff 0x75c0a981570372 0x65403f801f0db2) (w 0xca41978331048a 0x59c04e82e305ca 0x12fe166865105fe 0x12fc260c35d0b89))))) (q (q (q (q (w 0x94a282c04700ea 0xd74282809d0c72 0x11e03a8047097e 0xa7413f83e50591) (w 0x904103807b070a 0x136c08385ab0626 0xb7403f84ad065a 0x9d419385a301ae)) (q (w 0x88c2cf80c70186 0x194417f824501c6 0x165404e82e305ca 0x11c2318075059a) (w 0x1ec1aa887680f7 0xb8c19382dd0b3e 0xb340238595013a 0x1ee23180d700ea))) (q (q (w 0x7c36c86df0b59 0xca432882ff00fe 0xb9413a807b04a6 0x16542d1809d05c6) (w 0x1d61668075008e 0x147c27184ef02c5 0x7940bd407b89ee 0x13cc0b1407f885a)) (q (w 0x9fe1c3826b09c6 0x9fc216831d00f5 0x1fa03dc47f011a 0x1fe13584e9063a) (w 0x236111822f1169 0xb34111822f00f5 0x1f54122803904ea 0x1ee32882cd05fe)))) (q (q (q (w 0x23425d84b700fd 0x8cc12282cd0446 0x1ec13a80390196 0x1ee32882cd05fe) (w 0x191c03fc2030425 0xb8c03d82e4897f 0x1a140ed407b859a 0x11740da865889b7)) (q (w 0xf342c385bb085a 0x1d403d8505879e 0x4c433f407b859a 0x7c421642398472) (w 0x107600c841c8a17 0x55a286c0150f51 0x10a29ac0150036 0x10b2304c07700ba))) (q (q (w 0x762311c3cf079a 0x1ec04882010e1e 0x104a31bc00b038a 0x19d231dc2890522) (w 0x5ea342c2ff0072 0x87c12d468b89d2 0x194416686848d1b 0x1a960ce84f88d0b)) (q (w 0xb8417f801d07a9 0x2321eac2cd0ca2 0xbfc01c80cb0d12 0xb8c17282750ca2) (w 0xe43a44689859a 0x27c32882cd05fe 0x23446388608db3 0x1bc604b82cd043e)))))) (q (q (q (q (q (w 0x14d223fc01d08fd 0x1d403d83d710ce 0x1c3e33e85d48e03 0x115424b84710949) (w 0x1a140dd81d103ea 0x1a1616682e3064e 0x1c3c27687130281 0x7d40ba819102d6)) (q (w 0x55c0a984250372 0x45400c81d303ae 0xbfc01c879d0d0a 0xb8c19382e50ca2) (w 0x188c344416b859a 0x5ae166816b036e 0x109612282330bf1 0x1bc2342c6d902d5))) (q (q (w 0x1b6616681b70c46 0x4260db81130211 0x9ac21684710fc5 0x7f40ba8151026a) (w 0x1e7c08481cf03ea 0x188c36c82e1064e 0x12c42848685036e 0x5ac04f80971056)) (q (w 0xb3417f803900ea 0x5ae38084830ca2 0x170a342c3ef072d 0x5ac31b86d98c9e) (w 0x1c0632785d88c6f 0x1c3e1e587270c69 0x1ac29f80770085 0xc9c07d80fd01e6)))) (q (q (q (w 0x91402c82e10ae6 0x55c0a880450256 0x7d432781fd02ea 0x14243cf8109039e) (w 0x1a24048809f0962 0x1c3c38081b70196 0x8b401c816b0c6e 0xb3432880bf05fe)) (q (w 0x8e427785f88087 0x13da0b5c15309f2 0x9d419c8529045e 0x8bc11980268473) (w 0x121c344c42d0c6f 0xf42380c2750472 0xf4611786370a36 0x13e2387c5210859))) (q (q (w 0x147a3a4c1a3033e 0x1a923bbc335065a 0x7dc16341a18342 0x8cc122847e858f) (w 0x95e128825688ff 0x502352c0890ce9 0x8bc119825b09e6 0x13ce02185da8283)) (q (w 0x9d404685210b49 0x6dc31182e305ca 0x93a3c7c233059a 0x14923cac69d0296) (w 0x1e5e18e852583e2 0x19e23cec12d02a1 0x1e3a3d3c09f022a 0x1e523c7c7a7096e))))) (q (q (q (q (w 0xb7c18e833904e2 0x4b434e431d8a62 0x96c23e810b0f2b 0x44c18e82e1043e) (w 0xc7611781b7059a 0xb840ba824502ad 0x73c0f8879703fa 0x7c60db82cd063a)) (q (w 0x1ddc23a868d05c1 0x188c463842d03e2 0x8bc28482cd036e 0x1e3c3d384b10976) (w 0x12420f8c0cb019a 0xf5c03d41fd84ee 0x10c16682ff03e2 0xc76279865100ea))) (q (q (w 0x14d40cd84bf0b89 0xbfc0f8807b063a 0xb3427980430ca2 0x11dc44684fc88fb) (w 0x96c281842d0a4e 0x11f43bb832d021e 0x14d4117824f04e2 0x4d4096801d05c2)) (q (w 0x540a981e50c46 0x7c403d831d0036 0x13cc328804305fe 0x215c17041e5859a) (w 0xf4428581d083e3 0xb3431b808d0376 0x197441582e5063b 0x8bc1668329065e)))) (q (q (q (w 0xbfc01c863903e2 0x7c21e8c2cd0ca2 0xb3417f83d10662 0x17120f2c1e50086) (w 0x6c0ab819b0fb6 0x1ec03a83d7002a 0xc72021c04303ca 0x1c0c3b6407b846a)) (q (w 0x7961f2867d03ea 0x18520f8c0310499 0x8d4046431d869e 0xd431743d1843e) (w 0xdc018815287af 0x421ebc3d70606 0xe0415e87e90902 0x7942ea40118fca))) (q (q (w 0xb94193821d0bb2 0x20dc1cb41e585c6 0x96c41583d70222 0x1fb418e845507ca) (w 0xb8410f821d059a 0x175416687ed064e 0xd841b181e50bb2 0x10c16685db06ba)) (q (w 0x126c13c849283cb 0x55223ec3d30632 0xf2c2514493808a 0x104a25fc49b079e) (w 0xf241e586150fde 0xb9413a84be89e7 0xd841b182cd05c6 0x14262ed804306ba))))))) (q (q (q (q (q (q (w 0x10b40cf847b113d 0xdc08981cb02aa 0x20ac18183d70096 0xb3443f825b07a2) (w 0x25c04f836306c2 0xc7618e84f28a17 0x1eea279c21f0a15 0xafc07a80f300d6)) (q (w 0x157c1c080fb01fa 0x9b40d285cd040e 0xb8419384bf08fa 0x1424048831d09e6) (w 0xd841ae8355059a 0x7942ed804306c6 0xc0a0f2c5d90016 0x32c254431d8cea))) (q (q (w 0xce411c85290606 0x32c181423984ea 0xd7446584b100f6 0xb9438882750472) (w 0x20f431187a705c6 0x10b203dc2cd036e 0xb340db83210892 0x73c292842c8473)) (q (w 0x1a7409a814b04d6 0xd9c147828b049a 0x20ac11c8539036e 0x11261668097096e) (w 0x11241b083630d19 0x20ac16681b70c46 0x7a417e82488893 0xb8418c833904e2)))) (q (q (q (w 0x1ec41585310892 0x6dc41e87a70086 0xb8219cc1e5059a 0xd6c465865d043e) (w 0x25c41584b10672 0x188c3d3804300f6 0x79416681b7107a 0x7961e983e080f7)) (q (w 0x6ec2e8808d0639 0x1c7c1d2408d859a 0x43c299813106ce 0xc7628f85030cfe) (w 0x9ac1d2814b0499 0x53c0a581988673 0xa5419c84fd049a 0x10b418e828b052e))) (q (q (w 0x44c0fb84870e02 0x23431181d303a2 0x1c4417183350662 0xaea046c2cd05ca) (w 0x9340aa819f033a 0x8d40258527025e 0x1e12097c5030cfe 0x7c418141998906)) (q (w 0x7c6147819d8516 0x6e40e38199025e 0x4ba0ccc3d70226 0x7440fb8701033a) (w 0xf5c08981990c46 0xb8c19a8331011a 0x23616682e50e22 0x6442e8816b00d1))))) (q (q (q (q (w 0x55c21481b903f2 0x640e981d702a6 0xcd40468001022a 0xb3417182e50e22) (w 0x19d4212830280d3 0x72c1eb84ad09da 0x23604b809f059a 0x12c43bb86750a0d)) (q (w 0x25c04f82cd07ae 0x72404682e10f0a 0x1a416684830396 0x231c190842c811b) (w 0x27c33a830307a2 0x2341668623012e 0x7c4440412f80d2 0x17840fe82cd0c46))) (q (q (w 0x4bc1eb81cd0d2a 0x1a4166808d05be 0x5ae03a804300f6 0x12c2a286bb07c1) (w 0x124413b851b046a 0x7340b5835b06ae 0xb7c09783d70226 0x1ec046862300d2)) (q (w 0x4be16680750086 0x33e14780cf0605 0x20ac003825b099e 0x1e04b809f059a) (w 0x5ae11a804b0495 0xb8418c8335000e 0x1a40468623025e 0xb3403d804300ea)))) (q (q (q (w 0xa5425d833880d3 0xc0c18e80cb0516 0x7dc2438701085a 0x74419883350226) (w 0xb8c17286790e22 0x6dc41e86230f4e 0xfa43bb408d859a 0x25c258862305be)) (q (w 0xb340db883d011a 0x12dc11c412f8f4e 0x20f404687a7012e 0x13ea0ccc2cd036e) (w 0x7340fb81a10f3a 0xdec41d8491020a 0x96c1b3826f04ee 0x12420cec539036e))) (q (q (w 0x73c089814f03ca 0x13ea0a7c251036e 0x11dc0a781f90f2a 0x934391826b085a) (w 0x674147828b052a 0x136409782e10332 0x12dc25885470382 0x23404b882b0952)) (q (w 0x1e9c03d804300ea 0xb340db883d0c46 0x9140b1406980d2 0x160a03dc3030eaa) (w 0xfd4387408d90ee 0x144c274412f893e 0x5ec01b8302829f 0x13a411a81638096)))))) (q (q (q (q (q (w 0x66600081f10a36 0x22427484f100f5 0x19d423f830280f7 0x17120cec01d059a) (w 0x1ec0ce41a183c6 0x7410f81990a36 0x78c2d7407b859a 0x142403485d90122)) (q (w 0x796065869e838f 0xd8c12d81fd8976 0x16ec0cc82230b8a 0xb8c17282750e22) (w 0xecc1c74239859a 0x19041c483e504a3 0xe0214bc4590c56 0xb22008c0110582))) (q (q (w 0xe0424c873707da 0x102430f800b0406 0xa3c14a8723052e 0xd5431c8881050e) (w 0x2060f28080850f 0x12ec00f801902a5 0x20412d42979106 0xaee1b182cd0332)) (q (w 0x6d410184db0d21 0x116414382bb0c46 0x87419387110472 0xb3417182e504ea) (w 0x14b432342398016 0x1c4413a82390c6a 0x8e616682e305ca 0xc0a143c015049d)))) (q (q (q (w 0x2440d042bb9122 0x9461c482508343 0x1b120b7c00b02dd 0x2c10742c98016) (w 0x8260058208841f 0x81218ec00b0d45 0x2c0d642058016 0xce60058736835b)) (q (w 0x179a004c00b0011 0x2c00643d38016 0x3e005800e801b 0x6aa212c00b0e71) (w 0x2c33b41ab8016 0x112600588a08853 0xf42005c00b01f1 0x78c1b085bb03ca))) (q (q (w 0x3e611c81a10122 0x120c0e381a10471 0x6860a3804300d2 0x126c4448271050d) (w 0x2440f1416b82d6 0x1a424181c70472 0x16fa143c1470086 0x220c0a6801108fa)) (q (w 0xa840b5824f0ea2 0xa1c2db85bb0702 0xd5416682e1064e 0x11c03481c70472) (w 0x6841b183610906 0xaea008c1470086 0xb34008801d01f2 0x120c03481c70472))))) (q (q (q (q (w 0x2222008c1470086 0x7444440f98a1a 0x5360a3804700d2 0x53406683d10605) (w 0xd5c24181c7059a 0x18e40a380430022 0x51c021801106ba 0x51c24181c703ca)) (q (w 0x226c4068640829b 0x1434050416b8906 0x5ac2e241a19106 0x6840b5c135110e) (w 0x146c27b854b0986 0xc9c1b7832f0c72 0x1a4166814d05c2 0xd6c24181c7008e))) (q (q (w 0x10c008835706ba 0x5ac14b414d828e 0x146c0cc865d0a96 0xc9c1b7832f0c72) (w 0xb340a682e305ca 0xd6c24181c700d2 0x10c008835706ba 0x740fe4011828e)) (q (w 0xd5c1ad825b0332 0x5ae3c48634829b 0x10c166821f0299 0xb7c0b5814700d2) (w 0x11c0b5807b0022 0xd5c1ad801100d2 0x53616f81470086 0x191a08cc17d0231)))) (q (q (q (w 0xb341ae814d1026 0x53600881470086 0xe1c21681ef09e9 0x178408c84e309ce) (w 0x1e2403d8321054e 0x7416f81c7008e 0x1a40f883d7000a 0x46616681470086)) (q (w 0xc0c216824504fd 0xb340ce80890116 0x740a38069008e 0x1a4021807b0642) (w 0x1ee08c8147008e 0x46403d86a50a0d 0x11c00e85d10086 0x58a03dc2cd028e))) (q (q (w 0x131c27b84e7051e 0x405085d10986 0x4344404005800a 0xc0c045828f0c6e) (w 0x33a045c6a51112 0x13b427885030972 0xc00a801b0bf2 0x162e880050116)) (q (w 0x104c202819f0831 0xc6419a80048117 0xb340e3807b05c2 0x51c021804700d2) (w 0x8d41814005829a 0xb34050c0cd00f7 0x33c0f28888819f 0x140a3804700d2)))))))) (q (q (q (q (q (q (q (w 0xcd432340cf803a 0x100a086c3191102 0x14d444f84a30346 0x7942168889037a) (w 0x43c099812d0a96 0x1ddc26481a10a36 0xb340e08473066a 0x10c18c804700d2)) (q (w 0x61c0b74119828e 0x170c10080fd03b2 0x1a4021810d0232 0x5340488011028e) (w 0x1406782e1064e 0x33c1244005859a 0x10c002828f0516 0x11dc3c54005828e))) (q (q (w 0xb342828004819f 0x160a38069008e 0x1754086c2010359 0x176c2d781198ffe) (w 0x536002814700d2 0x3e20b1c0bf0ea9 0x8ec0a38069008e 0x53400281351106)) (q (w 0x1140b180e481f3 0x8ec25484e302f6 0x163c09a88830a1a 0x24400280f9038e) (w 0x51c0238069059a 0x11412640058022 0xc0c05f80b101ca 0x1c44440828f0516)))) (q (q (q (w 0xb8c42883350086 0x18e40028147059a 0x11c23182dd011a 0x21440a3804306aa) (w 0x1416682e3064e 0x3e6004857c811b 0x2340a380690b89 0x1dda008c0110c8e)) (q (w 0x6d421685d1021e 0x11cc22e86590232 0x202046c5af0af6 0x1a416681c10332) (w 0xcd40a3804306c2 0x10d4172808d0a0a 0x140348047059a 0x51c021801106c6))) (q (q (w 0x11c11c81c6808f 0x10c002801106ba 0x1e1a002c14700d2 0x3c29f4011896a) (w 0x3c00685528087 0x1d42bb40478012 0x6dc41e4069800a 0x1242040c82b00eb)) (q (w 0x11740fa81df088e 0x3e2046c7e70242 0xe4207cc00f001a 0x4661df811d07ce) (w 0xb220a6c0050b59 0x4e431541638362 0x7dc0b084f9076e 0x1a7425888ad0256))))) (q (q (q (q (w 0x5c408e81b700ea 0x25c214816f0bb6 0x87400e808d0b8a 0xb34048864705c2) (w 0x23621a814d000a 0x4e616e82430b6d 0x536004800f0a75 0x70c06a811f0a81)) (q (w 0x47e0ee883503b2 0x1fa0b0c4290d21 0x5842d6407f8852 0x202046c08d000a) (w 0x13f41354081859a 0x6661db8806830f 0x10e004800d0085 0x6762c1809d0b6d))) (q (q (w 0x6861df83e50725 0x26c07080330f35 0x117409081988067 0xcc419a88808333) (w 0x1b84147808d0632 0xcbc0198252838f 0xa3c064831906e2 0x79425840338dc2)) (q (w 0x2040e982e5003e 0x2061668075036e 0x5ba0f8c0c903f5 0x83c0fdc0fd00da) (w 0x14e441582e48473 0xc64440836704ea 0x14c4040852a8477 0xb3403a823b04ae)))) (q (q (q (w 0x94e2718116848b 0x93c12480350475 0x7e4129423b87d2 0x88c25786790952) (w 0x2204145823b05be 0xc0c06583350632 0x171403a8881051e 0x16b418c82cd1022)) (q (w 0x2341988335000a 0x71e2ed81c70b22 0xcc30f82dd0485 0x2341aa84630b22) (w 0xce2ed81c70c8e 0x116410680b1023d 0x197446580810b8a 0xb741b6835b065e))) (q (q (w 0x142d6808d08c6 0xcc2ed81c70c8e 0x47e106880e8103 0x16b40e386470066) (w 0x9142e24033800a 0x71c2ed80810066 0x3cc0054033811a 0x23623a83228103)) (q (w 0x19403080f30af9 0x210a005c0e50016 0x1ddc17083d1118e 0x340a641c7845e) (w 0x8ee1e882fe829b 0xcc2c888250bb5 0x18405385408487 0x2fc05880e500ca)))))) (q (q (q (q (q (w 0x90c01985c50ca2 0x71a121c0050b5a 0x1d40db809f0962 0xb342ed82ff0196) (w 0x71e01982430ca2 0xb94171832d07a1 0x176c06582ff038e 0xce0198651059a)) (q (w 0x16b401981610c8d 0xfe420b4033800a 0x90e19883d4838f 0xc0c3e686370f91) (w 0x1624166806906c2 0x92a122c03308e6 0x39425d80450446 0x91405f82fd0112))) (q (q (w 0x165c05080910382 0xb3400280690066 0x94e1968688848b 0x16ac23982450949) (w 0xcc002809103c6 0x165c05081fc83c7 0x16aa0fec36104b6 0x32c1e8832d108e)) (q (w 0x7f432882ff0b2e 0xb9417182750446 0x1a42ca88c503c6 0x1a60198005059a) (w 0x228c158828904b5 0x36404d83790ee2 0xd7412140d986ba 0x78c3fd858e83c7)))) (q (q (q (w 0x1a404880d90af2 0xcc34c835d0ca2 0x16642bd40d9859a 0x9d41ae88c50446) (w 0x364171832905ca 0xf420f1c033059a 0xb8c19481e30196 0x194434c80d905ca)) (q (w 0x36601982cd06ba 0x7020f1c80300d1 0x200403441fd8562 0x8fc46d815e8487) (w 0x50e1f981430762 0x1c843ff84a30b9e 0x1dbc08d81a90e9e 0x11cc2a8810d0baa))) (q (q (w 0x1a405580b90402 0x16120afc2430066 0x1c843ff84a30286 0x5bc08d81a90e9e) (w 0x193440080ab0aaa 0x7c408682010b16 0x78c239806902be 0x1ec25d410d8066)) (q (w 0xb3404a809b03fa 0x43401985790382 0x1ec0f885ae80f7 0x163a03dc10d0af2) (w 0x1fc2ec410d80fe 0x7c4034807b00ff 0x1a403d8803021a 0x46c09c85c28237))))) (q (q (q (q (w 0x1ec1aa80d908c6 0x366327803280f7 0x1ec06c807f00d1 0x1fc412810c80ff) (w 0x1fe03d806901b2 0x1ec03f81670af1 0x1ec408806880f7 0x43603087fc80ff)) (q (w 0x4c25d81bf0d11 0x2fc06983030afa 0xb342d780a1021a 0xb84193800a8237) (w 0x15f404384b10446 0x28408d80e500ca 0x147c08682cd0b5e 0xd8423981c10b12))) (q (q (w 0xcc03d806906c6 0x1a24181400b80fe 0x12ec06581bf0237 0x15f401785af0446) (w 0x162417280af014a 0x11cc00580910382 0xd8403f81610b86 0x1ec0348033059a)) (q (w 0x193c0b085c28017 0x1fc01980690016 0x1a60cb813e8017 0x88c17280150495) (w 0x1fe1a7808080f7 0x12ea09cc2231199 0x128a0a1c0950136 0xc4125415f87fa)))) (q (q (q (w 0x157a0b3c2350606 0x9c41274197856e 0xb342398252837f 0x7c6135886083c7) (w 0xb34172837f0339 0xd741aa800b038a 0x118c18983270066 0x5842ec419d85ba)) (q (w 0xb94003833503fb 0xd8400582cd02ce 0xb84019819d01ae 0xaf41c04007859a) (w 0x14003859682cf 0xf440dd81e2800f 0x2040328550833b 0x227a0f1c10d01ca))) (q (q (w 0x122420a83a50322 0x754097852103ee 0xbc09c81bb085a 0x78c05780a50aa2) (w 0x58c2ea86fb022e 0x88c0ce8303017e 0x11cc2c4851b000a 0x704275836106c6)) (q (w 0xc9c166800b0066 0x10b208bc00705be 0x20cc0e481f70276 0x162408b8695086a) (w 0xd8400582cd08e6 0x14b208bc03306c6 0x1c1b0811704ea 0x175209dc03306ba))))))) (q (q (q (q (q (q (w 0xb40d0806b032e 0xc40328123049a 0xf4401783030aa2 0xd8c1b082cd0272) (w 0x1fc04b8007043a 0x4ec21a80910016 0xd742e681170bb2 0xff420a40078066)) (q (w 0x15ec24687dc805b 0xb3416e80070b9a 0xd741aa800b08c6 0x36400285970066) (w 0x1e002859703fa 0xc60db82fd03d1 0x96c03fc2710491 0x1ec06584bb0272))) (q (q (w 0xb3403a80310606 0xd8c1b0800b000e 0x1a425340318066 0x27c25684ed0d3a) (w 0xcc119800505ca 0x32c16680750cda 0x1a6003800b0ca2 0x88c09c84bb03e1)) (q (w 0x2314119806900f7 0xb3403a81b70066 0x2c32880cb0cda 0x4e2018c031000e) (w 0xcc034c36106c6 0xb8c04b807505c2 0x2c00382cd0062 0x364378866c81b3)))) (q (q (q (w 0x6dc01882e105c6 0x2c01982cd00ea 0x6643104007800e 0x168c1e683cb10f6) (w 0x2e10e8005000e 0x2c22e87f705c9 0xf341e7842d036a 0x16ec16680050b46)) (q (w 0x6dc2e84005800e 0xf3416683cf085a 0x16e2002c007000a 0xb343aa40078caa) (w 0xc61dd86b48017 0x17aa019c11d0db9 0x148a06cc0d301aa 0xdac0b3411786d6))) (q (q (w 0xb34239811a8277 0x17aa08dc32d066a 0x59e08680e500ca 0x59a0cbc2730491) (w 0x10d2053c0a70162 0x76c04881b50236 0x1174100864503b2 0x163208dc0050242)) (q (w 0x46c05f80c9014e 0xa62053c0050bae 0xd3c10681db088a 0x14321812108ba) (w 0x59e1f7816e8237 0x186c328835d0c89 0x163208dc0050236 0x190c08d80c9023e))))) (q (q (q (q (w 0x29e00285d7014e 0x19ba08dc3c308d9 0x1e44016411f861a 0x1441fe88a8805b) (w 0x1184235419d8946 0xe44014884c8343 0xfd443d4029872a 0x10fc01481de8383)) (q (w 0x48436381c98876 0x29c22982dd0782 0x7561ed82da814f 0x3a0f1c0d30af9) (w 0xb820f8c33f069a 0x32400541fd859a 0x16fc20d855c841b 0x16e40b181ab0592))) (q (q (w 0x170422785c50062 0x20fa053c0a7000a 0x59c24a41638192 0x90e02480de847f) (w 0x189a122c3f30759 0x34c2a042538eaa 0x10a4164425781aa 0x9fe160838484e3)) (q (w 0x912143c31108d9 0x5e41084245845a 0x846186838282f3 0xe9a144c67303a1) (w 0x45408442978f72 0xa66103823e8213 0xac608f8439089a 0xa2421a42bb8b3e)))) (q (q (q (w 0xaee15d85768513 0xaea16dc3d30591 0xaee0b086a90366 0x184a190c2070e7d) (w 0x1c6c2c243238e36 0xac622683230562 0xb8c17283290475 0x1944166835d0196)) (q (w 0x1ec170423b86ba 0x6dc16688c30cba 0x334415809706ba 0xac41ae823b0ca2) (w 0x1ad42e7407b8576 0x8ec1da85ce8477 0x8ee354807b089a 0x113421c83210b99))) (q (q (w 0xac408f85cc8563 0x1ee03d857b0476 0xed431581b30bb5 0x58422684670b5a) (w 0x8ec21c82988477 0x5ba03dc07b089a 0xa66109823b8a3a 0xac62dc86550b6d)) (q (w 0x17142db83b5000d 0x80c14c40078406 0x171215dc5790533 0x84c1da823b0562) (w 0x1c2268467059a 0x11341668467023e 0x10e4226823e800f 0x1ec15d8207000e)))))) (w 0xf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8120885333),(3,9335173955884203810840),(4,119860593524869),(5,56630687997974),(6,119860593524871),(7,119860593524883),(8,3910984495093021786156),(16,118757524684933),(18,14647106637931078631428),(19,3911169165220282744908),(20,9003056067342853505173),(21,32038674249289998237212676),(22,572024230469533743),(24,136905574113449),(25,1139538264241578153),(30,118757524668551),(31,11207630870),(32,62125561405457),(33,1135026966690889852),(35,1035947774888738918),(42,67627347927078),(51,761192459732680849),(52,314468810017979611403778146310),(55,1013422626436186257),(58,391858251249393671),(63,51132458647620),(64,14765162643),(65,792713258406576263),(69,906210194089666827543739220009),(70,4612109407376003186714),(71,499956190131183666),(80,47834259185671),(83,761166616981053492),(103,563003834994483255),(108,1116976830361927800),(124,981897982156111924),(132,262460819782265591832420433926),(133,17614035657403322143307737144580259844),(134,92919001415815),(135,26643054691),(139,9150598493086273863800),(140,1099010815397568681),(141,136905372663977),(143,1139547611433017497),(151,122106193763040056035655730),(156,32039855016569794759639046),(157,132506252443855),(158,56630687752199),(159,10847144907794660253702),(160,2150158273491089234890542324965382),(161,1842018978516606982),(166,981897982156013608),(167,2662693),(172,8117540287059636330629),(173,3800452665381587591190),(175,69827176570927),(176,2072745),(177,4685909891720541560857),(179,2072813),(180,4575269945379467436078),(181,16912310364),(182,572019281996005414),(183,172),(187,62129789599789),(188,4575269945379467411493),(189,10773132748769539981316),(195,3911169165218134999084),(197,10256777044790389964818),(202,876638),(203,59928551669828),(204,127006747828393),(206,21103969166862462948950953845099405318),(208,1121530463137759401),(211,2535581007852477025574502607257678),(213,145),(214,1974460),(217,56628540252201),(223,51132458631176),(224,572019281996038231),(227,508963388110798895),(228,9113790578279174283428),(234,309519165997616821111408246830),(236,103366241058964),(241,6641517000300547833908),(242,5838921747),(248,123709890871443),(253,120958896734353),(254,50583374045252),(255,134152566751405),(258,189),(260,1548469),(262,463918596079673369),(263,2072765),(264,1121520017173250201),(266,108311694327940),(267,109411205955716),(268,116008275722372),(269,124804368744580),(277,116561924366485),(284,139102986076305),(287,139105000128700),(288,16980476129),(289,13745371906055),(290,1044962118283944007),(296,1099010816069132484),(297,9150620954450769625110),(299,84122774044798),(301,1837526928123871308),(302,112709740839044),(304,563003286044237904),(305,113809252466820),(306,25993934488755812022927364),(307,120406322233476),(308,563017031214809165),(309,27381252195),(312,169),(319,1085491220020134093),(322,563017030140862524),(323,1121523865598197912),(324,626473226744531301293019774996),(329,69826572378191),(331,75264192600716634617757790),(332,2072757),(333,139104932995292),(334,123709823844559),(335,8781650092566125265041),(339,68726725271643),(348,508960090515251217),(355,68723436593188),(356,176),(365,16980345020),(374,990910679573102740),(378,3691421718),(398,76171329727821077353693380),(399,508950742452011053),(400,139105000128737),(402,9224385468831423414426),(412,1540241),(416,139104395944149),(421,16980517069),(425,3800421122591875735577),(441,68726724976693),(451,26106183779),(453,139104932790453),(454,139104597221557),(457,129757942939812),(460,30239925592105),(462,756652568838610967),(465,56631425687559),(469,463901001410486280),(470,1071984270166769830),(471,2150079035656061487387155575750660),(483,391835709247488007),(488,32039855025580842439712786),(489,139102986404017),(496,1639371844329504812),(497,4575283472122610548780),(504,1135039063399170237),(515,16108085454),(519,119688342123810798424244268),(520,262474118076930293647676858374),(526,37936372719621),(527,14647174208971610841094),(530,1482897),(538,50583374045204),(539,1071984270166507591),(548,1013429776952729733),(549,73753182904654541010337960),(562,1121531562716569813),(566,16712007896),(567,1580821749363753036),(585,75319768064038),(588,139104060407996),(590,9003024534998502375445),(596,213856219611140),(597,391858252256043033),(598,216055242866692),(600,218254266122244),(601,1121526065158439108),(602,1751958533056086060),(603,222652312633348),(605,224851335888900),(606,73753035303646265017843804),(608,810701265616691252),(610,3252501),(614,3252503),(616,549493036447842323),(617,3350807),(619,3318043),(623,3318049),(624,1080924390957080656),(626,3252517),(631,3252519),(635,1751958535203831884),(636,1783483730447679532),(637,1819512527466643500),(638,1842030525603495980),(639,33853833920188962826453008),(640,277330607363507519032045912080),(641,1769972933713313868),(646,22542538678277),(648,3252549),(649,3318085),(652,3252551),(653,1824016129241759820),(655,1783483732595425356),(656,27112816739),(657,1117012568181407864),(663,3318109),(666,26391030702085),(667,80273342496875),(669,756685010740740136),(670,954843394345042004),(671,1134987379439861884),(672,80273342496894),(676,1080944183911415920),(679,80273342496854),(680,80273342496822),(681,1035908187637710950),(682,684627416702812184),(683,1008886589873487968),(688,1035926876180766772),(694,572024229798355023),(702,810728206269186100),(713,990909030104334484),(716,262471701406067351385574416388),(722,441403896880578610),(728,8855473082259450224692),(734,572025878461669447),(739,959382732328190084),(745,572025877991931983),(750,604181237950323938583386914886),(751,1130530513351917695),(753,32039670540121858879045636),(754,62128917086216),(756,1787959290313760772),(757,1116972980930379896),(758,8523620443),(759,15053052129185513554001),(764,88859811120683203371794438),(772,7305658334849832984711),(779,184661330094096391),(785,7181320242),(793,136351321096208),(795,3911155649473396965447),(797,62129655373895),(804,56631157776466),(805,1139548160517644476),(807,8523849822),(809,95118830026900),(810,572013784035156050),(811,8523595859),(812,134152566751385),(813,1787976885586771972),(815,17593863946257),(816,8254840854),(817,1013432525396541492),(818,51682885427225),(819,1067452076055724084),(820,1067469668241768532),(821,139104933036273),(823,139104933036248),(824,572017632124526614),(828,30240126828564),(829,247725469510869013),(830,139104395952316),(831,32039854985043497118449708),(832,84122639433780),(833,1139529467276443796),(834,9335151503864080212132),(835,604171565363247436982514819093),(837,14905203421280479543300),(839,69825297309718),(840,2072752),(841,69827377856604),(842,69827377725500),(843,136905708208297),(845,121502545199184),(846,3691421734),(848,32039855012066195602448388),(851,32989040255012),(853,121509256011858),(854,1126021967399051474),(855,62127104794641),(856,62128917299292),(857,62128917299232),(859,62128917282848),(860,563017029805252677),(861,62128917102600),(862,508960088904769561),(863,463922444504588313),(864,30240126844950),(865,4685909891719534927897),(868,508960090381033489),(869,33853944816848729333661740),(870,382836208453320729),(871,43985163067417),(872,32989040254996),(873,2576128491667288945098401473675268),(874,38487470710809),(875,1837535725022232626),(876,1135006070667460660),(877,1139547611433148585),(879,8523595827),(881,247715573369208839),(882,238708374114467845),(883,391851654179504153),(884,1044959372659425413),(885,47833453846550),(886,508929300431577105),(887,120958896734355),(889,972861642084851847),(890,1121531562716471449),(891,1139529467276443801),(892,423386199232012307),(893,563017031214342189),(894,69825297047590),(895,9187586561774139646105),(898,26391030841369),(899,62129655119889),(900,22541666271252),(901,495452589698629654),(902,3691192339),(904,52232909922324),(905,572024230469492830),(906,136905708282069),(907,103366241132692),(908,47833453879321),(910,463922444504588329),(911,38387490413869084560539692),(912,135802303979684),(913,495452588557656105),(914,4685981958109665878057),(915,69827377872990),(916,1135044010932404336),(917,123709958086872),(918,9076870067985173766183),(919,972894630654935133),(920,16711999704),(921,62126970511368),(922,62126970707985),(925,2040039),(926,26391030824985),(928,130306893258900),(929,139105000104124),(930,131948912369735),(931,53331481591816),(932,14610330271413866733609),(933,572025879736934494),(934,5030646720749273548753976197185702),(935,124807187701924),(936,43985028849681),(937,1080943083862237225),(938,56630687973398),(939,16712081624),(940,4685981958110806728745),(941,572019281995628561),(942,626471412470813050467133530206),(943,9298239956233342033961),(944,8855473062466562695209),(945,16712122609),(946,9335065929974743187604),(947,4501446958981254275122),(948,8523849838),(949,1130537662727880868),(951,1409078),(953,5570486294),(954,9003002018649834406069),(955,14610384314611744284750),(956,247725470047715335),(957,792728651904958600),(958,7584178256),(959,22542136057878),(960,572019282331623504),(961,807167736395659412763515887655),(962,16912310332),(964,8389484636),(966,68725651243067),(968,69827176046639),(969,69825296998447),(970,30240126918697),(972,463901000940683289),(975,8523595835),(976,572024229395554336),(977,69827377856572),(978,22542136057876),(979,382836208453361669),(981,14966317181),(982,69827176439887),(983,8523726907),(984,15053047628335000698926),(986,119860593524822),(990,14942434715138039472204),(991,14610393321811267543116),(992,906210194089666827543604756526),(993,14462706768234515324934),(994,1134960438653132854),(995,12148048020),(997,9335065929974743072916),(999,118757524643975),(1000,9003096603038974386349),(1001,1099008067021627556),(1002,56631157776469),(1003,84122707042437),(1007,549493036112338997),(1008,990910679573217428),(1009,139104999932092),(1012,139105000104156),(1013,16980476124),(1014,16980517084),(1017,136904768757913),(1018,8302007727800557535380),(1020,1121499673456427156),(1023,69827377897575),(1028,9003024536647971258516),(1029,1013431976446263501),(1034,572010485164728400),(1035,990910679573217476),(1036,9335065929974743187652),(1037,118761551241366),(1038,423386197419933718),(1039,981901280825409620),(1040,954847243642388564),(1042,423386199433338905),(1043,572019281593335895),(1044,563017031214538822),(1045,1842018980395655174),(1046,981897982155882520),(1047,20771662150582959212592493219796893702),(1052,262472608100405039658971807788),(1056,129757942677573),(1058,184665178586120209),(1059,16980025497),(1060,972861642219069575),(1061,59928753053766),(1063,4686036006804967399511),(1066,43985028849689),(1068,136904298537113),(1069,4169428084752130580505),(1070,9261364524271848161428),(1071,139104395894972),(1073,4685909891720273322016),(1074,972870438513442949),(1077,463901001544704022),(1078,391843406902665236),(1079,121510263562405),(1080,76473745668184818457526484),(1081,47833453633555),(1082,56630687506451),(1084,33539064520742),(1086,391843405828882440),(1088,38085074460002242498510924),(1089,47832447107091),(1090,563017029335531597),(1095,1008890439305035872),(1097,2535581007852476976026658422292486),(1099,132506252460237),(1100,62127776063527),(1102,69826370789398),(1103,314468810017979606455237853228),(1105,53332622811168),(1106,9187559531922454118424),(1107,1116976830227726456),(1108,30829305680793252013326340),(1109,1571814550109012044),(1110,18135842874295424141901830),(1111,62129789739056),(1112,69826371133527),(1113,1008926177124515936),(1114,32039854985043494433767428),(1115,495452587550908438),(1117,32040076413534074370113612),(1118,61026586763311),(1122,69824827506767),(1125,14610298741271156154444),(1128,47832447229977),(1129,69827377766487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598907,get4 s2598907 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598907 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6a03dc1031089 0x2741038435064e 0xb7418884688477 0xdb400380d7089a) (w 0x16e435f85ae8563 0x1b340a580de8577 0x27406481b703d6 0x92c03487d485cb)) (q (w 0x16c3aa80c70186 0xb3417285cf0466 0xc8e04e870880d3 0x9021b7c3110cdd) (w 0x199c120416782ce 0x120c2dc85af0eb2 0xb740b3836e8483 0x1a1b7c00701ae))) (q (q (w 0xd7415d423b8476 0xae4212855e8577 0x80c3a188250baa 0xd7423084390576) (w 0x8ee11d836f000e 0x1a211fc203047d 0x1a6003836f08c2 0x1a42cb81b70511)) (q (w 0x1c0b0844d013a 0x16da034c36f0872 0x902144c44d047e 0x10e42268289047e) (w 0x1a411d836f08c2 0x8ec11f85948477 0x11341b7843900d2 0x1ec2ba406982c2)))) (q (q (q (w 0x80c3fc8091084a 0x16b42ed88d10b8a 0x1c0b082b1087e 0x1134190400780d2) (w 0x1a41b784390c3e 0x19543104007800e 0x11341668467076a 0x1a60038639000e)) (q (w 0x119c1da87550c41 0x174211dc44d059a 0x8ec08f85870192 0x1a600380690c2a) (w 0x1254390818902dd 0xb343ef85bb0406 0x10e41e683cf089a 0x1e00380690ba2))) (q (q (w 0x21c2034c3eb02dd 0x1a6c1e9411f889a 0x1aac1cb423b8d22 0x5bc1f7818107a6) (w 0xb3410384550426 0x1c00286270712 0x90610e85e4847f 0x1264193884105c1)) (q (w 0xf140b781810306 0xe6c1668213035a 0x9c42d44181828e 0x81c003823f0302) (w 0x6141c84007800a 0x10e421d87430896 0x6061de83e508aa 0x1f4a0c1c12b0489))))) (q (q (q (q (w 0x63c07b41858766 0x11042388296831f 0x8fe10782da8427 0x17aa122c113039d) (w 0x2cc410428980ba 0xac622e838c852f 0x7520e4c42f0391 0xef408f41d58792)) (q (w 0x50611a8140823f 0x20215cc3cd0c6d 0xf244494081814a 0x19ac21d811e814b) (w 0xab402988b4823f 0xc861b081388577 0x92a08bc369022d 0x4e415dc2490576))) (q (q (w 0x74e08a81d286df 0xc020f1c0d503c5 0xafc1be40c7818e 0xe961a887ea871b) (w 0x1ec2af82070671 0x218c1bc43a78b2e 0xf4e13a8224879f 0x17e21d3c3a70af5)) (q (w 0x2ec07e43d5822a 0x112404240bb80d6 0x8fa042c0f501fe 0x17242e680ff868e) (w 0x21211fc3a7000e 0xcc0b7408580d6 0x1a3a019c3b70712 0x1a41d243a786ba)))) (q (q (q (w 0xce019823e80d3 0x21f211fc1b903a1 0x8d40f681e5033a 0x67606486610e32) (w 0x22741f984370e31 0xe96064803f0192 0x6742df83d78772 0xcc1cd814711a2)) (q (w 0x67601988d10b8a 0x20740c1c1830ce1 0x21b42ca43e78d86 0x676019819d11a2) (w 0xf9a056c0ad0ddd 0x1cc21f3c35d0192 0x7d416d43e9860e 0x15fc1a385790da2))) (q (q (w 0xfae0ce8033000e 0xce42ac82b50475 0x160c36881f506ba 0xcc0ce857907d6) (w 0xc12019c19d0b22 0x67606681eb0076 0x89c006800f0429 0xd4416d423b8452)) (q (w 0x1c2e48339840e 0x42e089810a87d7 0x1fa21fcc8d107d5 0x130433244038902) (w 0x101407f85b6880b 0x1c1f583f90b66 0x42e0db810a87d7 0xc021fcc8d10bb5)))))) (q (q (q (q (q (w 0x15fa202c36105a6 0xfac2c1800701fe 0x12a426180a281ff 0x105c1ef840e882b) (w 0x147c3a482ad0832 0x105400d81ce87bf 0x22400a8414881f 0xb2c10e83010bca)) (q (w 0x177417782ed046a 0xacc18a8827064e 0xd741b6857f0122 0x10a616a86f88837) (w 0x164407f841b0b15 0x1c019857f08ae 0xf94325441b87d6 0x6c22181cf03ea))) (q (q (w 0x15fc04884150d06 0x10a41b68007062a 0x15ec0db835d033a 0x164401980ff0836) (w 0x1052019c3eb0af2 0xed410940ff8112 0x115c1a88207092e 0x15fc1f4858306ba)) (q (w 0xcc1f58591000e 0x8ea0cec0b30067 0xb5c3e58347053a 0xcc0ce83090eca) (w 0x19e40f28108833b 0xfa606687788427 0xbca109c1b70426 0x93c2ab821d05b2)))) (q (q (q (w 0x159c0228065056e 0x4ba033c06701ca 0x4cc17c83eb896e 0x1ebc3cf81e903ca) (w 0x19e408a821310f2 0x1c40b7441b836e 0x7d407e80ad0aae 0x129417c812e80e3)) (q (w 0x12dc23d87af03d2 0x4260db83e90212 0x1b440e7801b03ca 0x19c2cf8071025f) (w 0xd440db861508ae 0x2fc0f440678166 0x19e30c81b700ce 0x1c17a80cb0829))) (q (q (w 0x18242b3407181ae 0x92c399812b045a 0x1c400e80150a1a 0x35401786150836) (w 0x167c0db8615025e 0x17340598067021a 0x6742db861f0c32 0x85440c40678066)) (q (w 0x34004800f0432 0xe1414e83410582 0x19c038c309068e 0x13f43d8419d8066) (w 0x6dc20786d08683 0x10d60fa885e881f 0x73c08883e50309 0x115c2e681b7086a))))) (q (q (q (q (w 0xca0cec067033a 0x19c0ce85b700e2 0x1c607a881e80cf 0xd3c24c874102dd) (w 0x5842cd841b0122 0x16cc2fb81f50b92 0x4ba0cec0070bf6 0x17ec0ce85c9036e)) (q (w 0x17cc0b0859b0bee 0x3ea097c0070b66 0xd3c09d834b00e2 0x612038c1f50122) (w 0x44433480fb88aa 0x102424186790277 0x1c409d81ce833b 0x10242e481b7033a))) (q (q (w 0x18042f98483025e 0x19e00380670b66 0x19ba038c2d705dd 0xba4259412f8616) (w 0x1b6c21d83e50536 0x1b9a09dc3c30236 0x8cc373419d826a 0xc2c236429b826a)) (q (w 0x1fa421c846485d3 0xe0a1a5c347077a 0x14d21e1c2bd06d6 0x19220b4c41502d2) (w 0x5b220dc7130846 0xfd445b416d826a 0xcee455833a886b 0x1b9221bc05d01c9)))) (q (q (q (w 0xd741e7404f809e 0xe4c1c483c4879f 0x8741ec8111072e 0x1643a8841902ae) (w 0x32c01243c5834a 0xf241e584e0804b 0x92400c82248883 0xbdc1cf4019849a)) (q (w 0xcc2c24443884e 0xddc451833a888f 0x112e11986d48893 0x1d52226c30906f9) (w 0x14412544538ee6 0x220429984ad0442 0xb4c1e5829506ce 0x4f4255870b060a))) (q (q (w 0xd9e43a82330192 0x110631682b30881 0xe82209c2b30825 0xbaa1d0c3cd0796) (w 0xf2c1cf44598476 0x4b41d743cd879a 0xda419e837c875f 0xe361b5838c88cb)) (q (w 0x7aa235c27707c1 0x24c04c83af0bd2 0x1c2da41eb836e 0x1c29e44718b66) (w 0x154251447d8672 0x8b41f9874c88ff 0x1ed4003881e8903 0xd7c1fd84a6890f))))))) (q (q (q (q (q (q (w 0x16d405386808913 0xd14175448d8b76 0x7e412244918476 0x1256195825a848b) (w 0x172224bc3631175 0xf1224cc5cb000e 0xd7420d449b856e 0x11dc23a81d4893f)) (q (w 0xb4c1b08648894f 0x1c19c85f28957 0x12ce19c8470895f 0x202a07dc3e501f5) (w 0x9d403f44b98586 0x11be237836480ff 0x6dc04b809f04c9 0x25c16882e284cb))) (q (q (w 0x13063aa8552897f 0xbb2261c0050a9d 0xcf41bf44c78692 0xb4c1b080c68993) (w 0x2740498337096e 0x12da063c52f0132 0xbaa04ac0950136 0x101c1d444cf8692)) (q (w 0x24439743a9876a 0x136e22884ce880f 0xdba270c29b0aa1 0x15021b7c0cd0196) (w 0x98c13387b506c2 0xfdc39144e784ba 0x98c13387b50466 0x139c1b743f784ba)))) (q (q (q (w 0x1ed41fb82330a6e 0xbfc133826304ba 0x98c3da8233059a 0xb221b7c26704ba) (w 0x14ec23680eb02ba 0x324416830d06de 0x98c45980bf0f6a 0x5762a8826704ba)) (q (w 0x1ed416686550a81 0x574133825d04c6 0x113c1da831c82bb 0x86c204815d0aa6) (w 0x98c3da8007042a 0x13020aec26704ba 0x1024227831d076a 0x1c16682150436))) (q (q (w 0x99c12e82630f6a 0xeec37a415d82ba 0x136a1b7c4610066 0x14f410c8215060e) (w 0x11841d4415d82ba 0x10242a0849f0aa6 0x22cc3da82170436 0x99c12e826302ba)) (q (w 0xc9c413854082bb 0x854459831505d6 0x1ed4002853d0432 0x17ac133825d04c6) (w 0x23442a8421782ba 0x97413187b505d7 0x14fa1d4c55504ce 0x98c3da847d0ffe))))) (q (q (q (q (w 0x154a1dac26704ba 0x8541da81998332 0x14ec10a8198876b 0x15441b683668333) (w 0xea42be83b50332 0x97413187b50a76 0x66610b855504ce 0x6642a8849d10d9)) (q (w 0x14f410c8215042e 0x97413187b5000a 0x15540ae85eb04ce 0xb4c15382fe8333) (w 0x14f422d8198842f 0x97413187b5000a 0x6660ae85eb04ce 0x22cc184829705d9))) (q (q (w 0x133a153c3270656 0xd5c1ba43678612 0x116c1b388b30566 0x14f410c8215054e) (w 0x1ed423e853f000a 0x17ac133825d04c6 0x542153c19902ba 0x14ec0ea819f1132)) (q (w 0x154c21683b703de 0x6411982f70572 0xc741cb85110222 0xf6c1ad88cb08b6) (w 0x123c245837507b2 0x85429b821b0812 0x11f429f80050a7a 0x99c12e82630f6a)))) (q (q (q (w 0xacc153815d0bd6 0xc9c14b859282a3 0x14f410c821502a2 0x97413187b5000a) (w 0x6640ae85eb04ce 0x22cc184881682a3 0x14f40cc821902a2 0x1ed40ae85eb000a)) (q (w 0x854133825d04c6 0x14f40a888b30692 0x97413187b5000a 0x5460ae85eb04ce) (w 0x15020aec309098d 0x11f429f815108e6 0x99c12e82630f6a 0x66604984ac82a3))) (q (q (w 0x146a14bc3310c8d 0xccc1bd42a7845e 0xa6c31542b98556 0x9fe1a2827e863b) (w 0xeba1b3c0490dc5 0x9bc11243a983ee 0x116c038823a84df 0x576059815c80e3)) (q (w 0x171a1dac20307e1 0xf407682ef0046 0x2cc011c34902ba 0x89c3fa43bb861a) (w 0xb0c15f80f887ef 0x16d42b0872488c3 0x16bc39885b90b8a 0x16fc42c8595061a)))))) (q (q (q (q (q (w 0x16ca23ec7f3077a 0xc2c39840a7814e 0x127c2dc849d8066 0x11c42e2866b0b7e) (w 0x127c2dc44c18b86 0x4ec2df44c78b7e 0x17141b785b9093e 0x131a09dc5c308e2)) (q (w 0x4ec260849d0302 0x16d42e184710b8a 0xaf416080f88277 0x106c1aa837e81f3) (w 0xc1c1a3834b0b7e 0x170c2e285b508e2 0x16d20c0c13b0b6e 0x11f40c085b90066))) (q (q (w 0x4ee2e1813b0b6e 0xef40c0c5b10ed1 0xc1c05343478276 0xd1c2da85bb08da) (w 0x165414d85ae814f 0x16d42dc847d0af2 0xef417440a7814e 0xd2e10281ac868f)) (q (w 0x171409d88d30b69 0x68c20c413b8b82 0x171439d80a686df 0x29e09d85b70b82) (w 0x4ee02880490961 0x11c62da80050b65 0xd242db449d8612 0x142d985c5102a)))) (q (q (q (w 0x29c19382a10b6a 0x128414882488983 0x8f2263c35f0546 0xd6124824f006a) (w 0xa8e1af82a306e9 0xdfa086c48d0219 0xb82246c3830982 0x562170c09b0bc6)) (q (w 0x118c0534159816a 0xd0e1a186ac814f 0x197a260c5110449 0x9bc12544cf8206) (w 0x2640cc44db849a 0x26400b86788333 0x11743e844e78dca 0x13ae0a8854889d3))) (q (q (w 0x1174092820b03c1 0x2ac05c84ea8417 0x15fc00385808157 0x117409286848173) (w 0x127624e85c089db 0x13ce2fe80070c19 0x236167832d0119 0xd1619e83450299)) (q (w 0xf94128886f01f5 0x10de06a843681f7 0x49c0ee81c302a1 0x2820eec1d908ba) (w 0xcac41c44f58856 0x1416451837706f2 0x65a170c2e105cd 0x1fc25b86930442))))) (q (q (q (q (w 0x65e200871f09f6 0xbe40de808f019d 0x7942298361032e 0x4f411983cb0c9e) (w 0x146c14983e0811f 0x9cc42540cf8796 0x33a03fc07f0d26 0x151c39382ff05a6)) (q (w 0x33e27d84fd113e 0xd0a09ec4510775 0x11f424e419785ae 0xd061e5834085ff) (w 0x13aa1a1c1470935 0x9c21643bb8012 0x5f435340278c46 0x1a4a0bec1f90f46))) (q (q (w 0x13dc29481d5066e 0x11d418c848e8803 0x114e0f781e88633 0x11541f2876b0e85) (w 0x1c19c85f487cb 0x126e14785bc88fb 0xa2e146828b0e4d 0xa362d583390b35)) (q (w 0x10a24ec3690991 0x1cc431444c9869a 0x163c06485d889ef 0x16ac1e0860f0fe6) (w 0x2c01886288a0f 0x141c2ff844f0b56 0x110c3aa40318c1e 0x191c1fa860f0836)))) (q (q (q (w 0x46c31f81a10c52 0x113c2d58031060e 0xda439540318a0e 0xd5432484f68237) (w 0xb34186827d06fe 0x4f6307813d0bfe 0x1cc431483ab0bb1 0xafc3af857300b2)) (q (w 0xc409e8043057a 0x10e186811b061a 0x8441b4836b0991 0x10e1868043070a) (w 0x10c2c7829b0c1d 0x1cec31440318062 0xc62ec80310087 0x15ca07ac0f50649))) (q (q (w 0x14321411b8206 0x4f20d0c031027b 0xd740ad40438086 0x1c74021413d8192) (w 0xd7432340438b56 0x17640d0861d0086 0x17fc307804384e2 0xb3c168813882b7)) (q (w 0x5ba0d0c2e705c6 0x62a108c1d9024a 0xb3c168825b09a6 0x85c45a427d8856) (w 0xb4637581e8859f 0x2152192c2a10d9d 0x81c0d64443843e 0x110e15584428993)))))))) (q (q (q (q (q (q (q (w 0x1b62269c3dd06dd 0x16dc2da835d0966 0xbfe17f84f78b8a 0xe02283c051049d) (w 0x13dc25985c30f56 0x198c27b43818b8a 0x14cc1b2864e8a13 0x16ec002821f0a06)) (q (w 0x29c2e084f706da 0xbcc21880f486cb 0xb5c2da887d0122 0x170c24d83650b66) (w 0x93c126821d0806 0x157418b80570a12 0xa8416282c101f2 0x17142d784f70702))) (q (q (w 0x90e062824281f3 0xb0607c834f09ed 0xb1624781f50359 0x171416085c308e6) (w 0x198a07cc0f9064e 0x13dc17f848d04fe 0x170423880f90af2 0x12cc2e140f9814e)) (q (w 0xbfc34083f68583 0xb4c18080c90af2 0x198c3cf826d0802 0xff41b685bb06aa) (w 0x13dc00285b307f6 0x29c2e085b50b5e 0x171416080f90b7e 0xd0c3e7855c84db)))) (q (q (q (w 0x16cc22d810d0b2a 0x16fc05385c1000a 0x2d4073410d81f2 0x2a407440e780c6) (w 0x39e073857d05ff 0x2d443283430b29 0x39c2ae82ff0afa 0x142d9845b021a)) (q (w 0x3e42df80a70b82 0x10f40a283b081cf 0x2d4432822905e2 0xfcc07381e301aa) (w 0x16d400285b308b6 0x39e1c480a70b82 0x165443680911011 0xec41d6843d076e))) (q (q (w 0x142d9845b07e6 0x29c2e0838909ee 0x32401f85af0b6a 0x16bc2da80e70af2) (w 0x39e06481ec807f 0xbcc230829f0475 0x2442ae8349032e 0xedc2ca886d0686)) (q (w 0xec41d68439087a 0xc242bc80e70256 0xfcc22d8389007e 0x16d427b80050b66) (w 0x3e42df85af04da 0xb043b480a70b82 0x3e40c0403f8b8a 0xfe160803f0b8a))))) (q (q (q (q (w 0x100417c81bd004d 0x141b0807f05a2 0x13dc1b685bb0b6a 0x11cc1cd803f045a) (w 0x16fc2d783fb07fa 0x29c2e0864f01f2 0x1da42e240a78b8a 0x128a053c2c1014e)) (q (w 0x8b41cf810d8842 0x29c2dc85b1007e 0x82401fc5c501f2 0x3e6101803e814f) (w 0x1c5a0a2c2750d71 0x8420c0c16f0412 0x13a20cbc201017a 0xfa20f1c3890766))) (q (q (w 0x57c365420189ea 0x193c25182950cfe 0x8262f487be8407 0x3d2108c71f0681) (w 0x1c2fd40f586d2 0x7dc3c6426d8672 0x6ee0dd84d084eb 0xb0630880050c01)) (q (w 0xbc630280050be9 0x18120cbc19702b5 0x12bc301431788fa 0xe440c6818e869f) (w 0x24c456418d8ca6 0xc430e418f83a2 0x2ec056815086cb 0xfc05e87c68177)))) (q (q (q (w 0xe0601b826482a3 0x79a1d6c4ad0f85 0x79e0db81e90702 0x43c41587770341) (w 0xea21c0c7df04d6 0x25c04f83a983f2 0x27e0048218812f 0xcfc1d8c00d0775)) (q (w 0xec20f8c34d03e2 0xabc12d434d801e 0x27e006809e855f 0x13e21d8c3370f11) (w 0x6dc12286d103d6 0x9fc1e1814c8777 0x1d6c2d6414d893a 0x6ac164855b0336))) (q (q (w 0xd2c2d3873b0b42 0x100e1a284588787 0x15da14ec3490539 0x142ce44398166) (w 0x14404c80de88b3 0x10c6218885c88c3 0xdd222cc4590b35 0x2272238c28b06be)) (q (w 0x105a246c0c907ea 0xa32257c3fd0f26 0x21cc167428d800a 0xb3e0288049048e) (w 0xfa259c4770375 0x2c401f40bd817a 0x70e0e1803e8163 0x1fc18288730da5)))))) (q (q (q (q (q (w 0xff43c8841689a3 0x7dc0dc818e89d3 0x17da0c7c4730df6 0x19a27ac6350672) (w 0x17b433f44f7908e 0x88420e819f0346 0x120c27a80530bca 0xa4c1ae879f000a)) (q (w 0x942f683de8443 0x120c27a82930442 0x8861ae879f000a 0x88409688c50681) (w 0x22c43cf86fd0cae 0x5c41cd835d074e 0x1419c860102de 0x2440da820a825b))) (q (q (w 0x2e4064886d03d2 0x5bc096806709ee 0x58414640678672 0x1c62033c48300ce) (w 0x1d9c00c40b98466 0x122c28881ef0816 0x22ec28f8521091e 0xa4c1b0889f0a36)) (q (w 0x4b623983fd07ea 0x19fc20082b309a5 0x514156824e82c3 0x5840b2812c82e3) (w 0xd841ae829307fa 0x6d6239815e825b 0xa841aa844d0c29 0x17dc3be81950882)))) (q (q (q (w 0x65602d84090b0e 0x4427e826b0375 0x9a415683f506de 0x6541ef81610962) (w 0x7543d18693064e 0x12c1498473036a 0xd84327404b80a6 0xfa025c04b02c3)) (q (w 0x76c01f41958cb2 0x76e0ef803e836b 0xfa05bc0b7007d 0x76401f41df83c2) (w 0x78622e803e83b3 0xfa105c45f007d 0x49401f41218242 0x49e093803e824b))) (q (q (w 0xfa094c1c50251 0x1d3c01f42218dfe 0xd06343803e84d3 0xfa1b7c425007d) (w 0xac401f41c98392 0xe2e1c5803e8563 0xca1d3c1c5088d 0xed401f4033838a)) (q (w 0xa6614c803e838b 0xfa055c0ab007d 0x13b401f41dd83ba 0x65e0cb803e876b) (w 0xfa0c0c181007d 0x1dd401f41e383c6 0xfe0ff803e87bf 0x7fe2fe873b0be9))))) (q (q (q (q (w 0x185a0abc1a502ad 0x1c44101440b818a 0x10961a5860a8407 0x128c327829508dd) (w 0xdb4196833508e6 0x17c40b3815b0c0e 0x11cc30582c5052b 0x932162c16702b6)) (q (w 0x37a196c28b0936 0x25c10143358bd2 0x5fc239869d03ee 0x181c00840978c9e) (w 0x178c1f5420382fe 0x2941fd85350112 0x114c0f788790266 0x10341fd80970406))) (q (q (w 0xf6c251864f02be 0xa542478693058a 0x59c0ad860708e6 0x9c42ce85f10b96) (w 0x12041c940898582 0x105c12684330256 0x55410e811107b2 0x55c38382b70686)) (q (w 0x118c0d280590e66 0x75a04bc1470812 0x2640e940a58226 0x1cec0d986048227) (w 0x8e18480228267 0x2e42fa83b907cd 0x55e2cd85f10c02 0x4d42fa83b307cd)))) (q (q (q (w 0x17c41ae80c9103a 0x60c182415782ae 0x207a0c1c3b3103a 0x225c1c1833f057a) (w 0x17d40c1835506fe 0x32406b829b0626 0x55c2f984630be2 0x74e1db83a48307)) (q (w 0x16c0b8812d0cc9 0x74c2cd876908e6 0x17c424685f50bee 0x2e41eb85f4825b) (w 0x4b42fd81830b36 0x8ac0ef412d8be2 0x1d0c1f28281088a 0x60e0f080f90cfa))) (q (q (w 0x76a021c0070085 0x3920e9c42f087e 0x18cc3bd41d7914e 0xd0c30541db8ae2) (w 0x9e41f041df88c6 0x80e3de850483df 0x764115c12502dd 0x3aa05bc0a7016e)) (q (w 0x1ffc302424d8926 0x183a14ac73b0503 0x182c14a82c582ce 0x183418687570c22) (w 0xc161fa88ae852b 0x181421282950c06 0xb240cd860d0e76 0x22f420b42958c22))))))) (q (q (q (q (q (q (w 0xc3c01e433f833e 0x70c0ec81270a9e 0x118c0588195014e 0xa5405b808903c2) (w 0x5940f78372816f 0x6560cf81c6824f 0x27a08dc11b0b1d 0x1f8404fc2d905ae)) (q (w 0x22a20e1c2ed04f6 0x8cc2cb80e703ca 0x37c028804909a2 0x13a414985a3073a) (w 0x16b4239814d0b4e 0x244150859d051a 0xa741a281c30872 0xd1403882ec8387))) (q (q (w 0xe741804071853a 0x2cc1be857706aa 0x97c22d84030596 0x70c2ce829d068a) (w 0x11941a6407180e2 0x70c0a6829d00e2 0xab416780e080e3 0x137c3838419020e)) (q (w 0x1044278817507ba 0x1da41fe80e7027e 0x32422980b90526 0x2e40d685a68173) (w 0xa340fa836d0b46 0x15dc2d6859d0b2e 0x1c6205cc0710612 0x15dc2cb80b9046a)))) (q (q (q (w 0x1c62ce80710612 0xdb416e85a3092d 0x9e432783190b5a 0x11cc03887a3091e) (w 0x1c62ce828d0b5a 0x1c42cf88d30519 0x22f425140718b5a 0x1c6038859c8173)) (q (w 0x1c603883c30b51 0x1162073c3630e25 0x1c61e185a900e2 0x92209fc09d03cd) (w 0x1520a6c21f0556 0x4202ac7910322 0x31422981ed026e 0x1a7401b82f48023))) (q (q (w 0x2c60588180806f 0x11e291873b008d 0x25a09bc8d30085 0x51c23183c5085e) (w 0x30406284a8812f 0x6463e285c8818b 0x6b630080070c21 0x17240e1c0050b95)) (q (w 0x4860908070838f 0xe2c0f3c1330b95 0x1c423182950622 0x81c16d816706a2) (w 0x11c413e41ef84e2 0x97e34b80708493 0x177213cc1a50eb5 0x1c213dc3630516))))) (q (q (q (q (w 0x21ac038427d80c2 0x1d6c2ea428b836e 0x176c0d5834b0abe 0xb240cd873b0b9e) (w 0xa8624f85da851b 0xa2a155c34b0ba9 0x88c28f802504e2 0xd5c1ad81fd043e)) (q (w 0x18e416680b10c92 0x7f6198828d109e 0x1cec0fe88d30c55 0x4dc1a5864083fb) (w 0x1641d541fd83fa 0x9c40cd857500e2 0x1cec31582c90356 0x1d6430c421f851a))) (q (q (w 0x7f439d86130696 0xa34138821f00e2 0xa2c05f824c83fb 0x1c4058830d026a) (w 0x18941498380849b 0xd2c0cd824d0c42 0x87c239873b0592 0xa3416680a103fa)) (q (w 0x118c14a82710162 0x66c02182948337 0x127c394419b88c6 0x18a41b2864705d2) (w 0x118c14a873b02b6 0x10f418586f683fb 0xa52097c1fd025e 0x17cc23181ff093e)))) (q (q (q (w 0x66c09781fd02ce 0x87e097819b0c02 0x4bc10f811f0bf5 0xa5208fc19b03fa) (w 0xd7438e412f88c6 0x1c408c816e83fb 0x18043f985f303fa 0x1d8c1de844f0876)) (q (w 0x118c0ff85fb025e 0x180208cc19b0b92 0xa5408c81ff093e 0xf043f985f308c6) (w 0x1c94300412f8336 0x4bc03882950466 0x66c2e4846303fe 0x1ffc08f41198232))) (q (q (w 0xd7434d8158823f 0x118c06982950aa6 0xf4076881b0566 0xc2c39d811f0166) (w 0x1244023403d8232 0x1c5421e849d053a 0x1cec08f803d0c26 0x464185845108c6)) (q (w 0x1cec1a38624807b 0xa2a023c03d0232 0x3542ea84eb10ca 0x206c05980bf01a6) (w 0xf408c830b0162 0xf608c8347008e 0x1c2011c0b30045 0xd1c32040478782)))))) (q (q (q (q (q (w 0x176a06ac119007a 0x21243a9411f807a 0x11405481550a82 0x1024075802101d2) (w 0x18ac08f813501aa 0x464185873b007a 0x2fc145402180e2 0x2c439d862b0042)) (q (w 0x95a010c11f007a 0xc2c07680eb016a 0xbfa022c03d0232 0x184032854104ae) (w 0x4641858021008a 0xbec15d4021807a 0x143c36082a504de 0x42c25483a9067e))) (q (q (w 0xb540db83e9022a 0x92a01ec1f705a6 0x14c00e8171054e 0x19e41cc841509f6) (w 0xb4c20781f7007a 0x9141f4842305aa 0x11d428d403d836e 0x9ac11782ad085a)) (q (w 0x7409a824b049e 0x22a022c0530a1a 0x11d4242851b055a 0x1d5414786d708e6) (w 0x12c401284290606 0x13ec27e854d008a 0xe6435382c709f2 0x6dc12283e90cf2)))) (q (q (q (w 0x11cc25387c0808b 0x43c2a68149085a 0x42c27c84fd1106 0x84a030c115036e) (w 0xf643d18373039a 0x8cc30981850c3e 0x1a72045c1110c2a 0x2a628784db0296)) (q (w 0x22c18180cb0952 0xfa42f9811508b6 0x143401240d5836e 0xcda08cc13510d6) (w 0x1fc0678693042e 0x13f429880050c3e 0xbdc36b40cf8c2a 0x187c0678473094a))) (q (q (w 0xb1c27e84f90232 0x91430a86790732 0x22c05440cf836e 0x35416a845b0952) (w 0x17cc1f480cf022a 0x1e02045c1b7000a 0x6c07f40a987b6 0x181206ac037019f)) (q (w 0x142b140ff8e76 0x9ea08cc5650ae2 0xce424c411f845e 0x17240e185d6825f) (w 0x14fc03484ea830b 0x14fc13384868337 0x66e0cd826304ba 0xf7a0e1c04309e9))))) (q (q (q (q (w 0x78401f42138416 0x3ee22a80fa807f 0x15210bc3c90d95 0x45408540558326) (w 0x64e04e82648217 0x1c20d4c1a900e1 0x6c403841af835e 0x87e1df80708363)) (q (w 0x1c2117c3b700e1 0x17c038406580ca 0x47608e807080bf 0x4a2038c12300e1) (w 0x10241a14123828e 0x25e20480968253 0x51e19386930a81 0x9360f081210729))) (q (q (w 0xe541c781890245 0x87c22d83948247 0x47608e816e8313 0x86c10a84eb0312) (w 0x154c0d985508313 0x85422d81230766 0x2c40c484eb0436 0x62610f824c8247)) (q (w 0x48e09184c30a79 0x48e09180210bd5 0x153c09182eb0aa9 0x93622d8396843f) (w 0x154c09184e10aa9 0x85427581890e76 0x153c2f5821f0436 0xbca12bc54f000a)))) (q (q (q (w 0x9441ec8219028e 0xa6c43685530122 0x14f410581890aa2 0x155410f854f04ae) (w 0x13ac10a821b0246 0x4b42ff41238336 0x19e0338316825b 0x16120a3c167069d)) (q (w 0x620c4c73b0042 0x12ec28f8515054a 0x6602880490276 0x5420cdc0050259) (w 0xadc04b41518242 0x163c19c857e8417 0xce019847c842b 0x8bc1c480710dd1))) (q (q (w 0x866023846680e3 0x5f4047c08f0ed1 0x2c41a7861d0b9a 0x7dc0f2882e8437) (w 0x9460db84730f3e 0x13f4135803d0859 0x80430c829304a2 0x86c06b86150116)) (q (w 0x173405c81b702fa 0x186c1a7861d08e6 0x6340b7408b8042 0x39413e855701e6) (w 0x8bc038888f0166 0x86c30983890116 0x1c605885f308b6 0x1d43ef8251030d))))))))) (q (q (q (q (q (q (q (q (w 0x174c058817d0172 0x11cc30a8071059a 0xd3c30e85cd0436 0x7c00e867880e3) (w 0x11601e8044803b 0x19e436881f70215 0x22e0fb823e80eb 0x20a038c0710c3d)) (q (w 0x3ec33e405f80be 0x109c1d14083841e 0x16c06f82e30342 0x3ee14d85d481cb) (w 0x3c00680090245 0x3618483828013 0xdfc15e833d0011 0x36184800d04fe))) (q (q (w 0x10ac16981130b31 0xdac004400f8c92 0x19410f4123893a 0x1c4301406584fa) (w 0x5d60ba831e830f 0x1cca0c6c31b0b49 0x5433c4201809a 0x83e00e85e5002e)) (q (w 0x19e404581f90055 0x61c2c1402b8da2 0x3b406980648437 0xfc40ec406581d2) (w 0xe441ca80290506 0xe24117812103c2 0xa0c0e281d881a7 0x7841c883950052)))) (q (q (q (w 0x3a61c4822f0242 0x7160fb84770509 0x12fc258827509f1 0x8fe0cf88ae843f) (w 0xc8c38280c10751 0x9442f4874884a3 0x9a401442518646 0x29c05581dc8053)) (q (w 0x36c271817a8157 0x982062c50d018a 0xacc44c814106ae 0xe1c25984a881b7) (w 0x454112850f096a 0x36c3828153033e 0x8cc15984d300b6 0x105403a40db846a))) (q (q (w 0x122a0a0c1b707d2 0x7c20cfc63b1176 0x2c42bd407980f2 0x7c60db824483bb) (w 0x5fe247817f0915 0x1b0211ac33509f1 0x5e436842458bd2 0x7425641798cf2)) (q (w 0x62c09f84cb05ce 0x4fe25f81b7006e 0x19fc0ba86df03a1 0x1e7c1978329013a) (w 0x1d74209418b895e 0x8c4210839e84af 0xf8a12ec56d07fe 0x1aec45784190522))))) (q (q (q (q (w 0x5d443c814b0292 0xcfc368867902f2 0xff411f41498566 0x144c11284c68297) (w 0xb1c2a28115042e 0x11cc0b28373024e 0x145a093c32b0666 0xe420b2c23d0332)) (q (w 0x113c10c4175845e 0xafc16180088333 0x2960fc80a48013 0x89210cc2970c01) (w 0x88c283422f803e 0x6c60d882c88447 0x7e60fb81f909f1 0x6a616481a902dd))) (q (q (w 0x8f621b87d70bd5 0x55211fc35907c5 0x68202ac13100aa 0x17bc05441318816) (w 0x175a0aac3590f7a 0x9862c6860d11a2 0x16c06f81cd0e79 0xe2422d817484c7)) (q (w 0xbd42eb417587b2 0x3b405a80d884cb 0x234c32240b581d6 0xf4c39a40eb8c1a) (w 0x4e00984a90a1e 0x1ce1f683ef00e5 0x1cc32582410861 0x32c2b880590026)))) (q (q (q (w 0x3f40d48043019a 0x98430682650166 0x190c2798351040e 0x4c056823c8027) (w 0x13cc05f82070166 0xc9c13082650c86 0x1914306835d0d62 0x4e07585d70c7a)) (q (w 0x191426488d30c85 0xa22009c0130c1a 0xd4411c407380c6 0xa4c3ad8380815b) (w 0xb340508473034a 0x40403c80808143 0x1cc079806f022e 0x98431880a10ae2))) (q (q (w 0x18f40d480130c36 0x206a037c60d0bae 0x4c30d82610612 0x5bc03b81da80e7) (w 0x2842b8826103ae 0x59c32180730bfa 0x6a4009861b0bae 0x1ba03bc6310c1a)) (q (w 0x15c403b805d114e 0x190c03985fd0142 0x984306863102ce 0x175c009861b0352) (w 0x2d202ec6450c7a 0x984184834902b2 0x3da037c0130c36 0x18c0358085040a)))))) (q (q (q (q (q (w 0x17f40508571015e 0x183431880d900de 0x190c13085d70352 0x1914009861b02ce) (w 0x4e1a5805d0c7a 0x164202ec09f05dd 0x842bf40638042 0xc1c023846c80d7)) (q (w 0x1ce14a858080df 0x183a03bc0210b15 0xce4314407983de 0x1732040c0130e76) (w 0x6a403c829b0542 0x18a042c0810026 0x21410d809f893e 0x20600980790102))) (q (q (w 0x1cec18b813d0931 0x17fc2f9806b035a 0x1e402181a90102 0x3ec0d440818026) (w 0x1cec040862500ee 0xc2040c01300f2 0xc6009808102ce 0x18aa040c1e70025)) (q (w 0xacc1bc873b06ba 0x40c0d58568810b 0x216c009873b010a 0x1732042c1a90102) (w 0x180c39d86130536 0x2160d48013010a 0x1cec312819d0ba9 0x4c39d86250e8a)))) (q (q (q (w 0x2160d480850c16 0x1cc009809f0311 0x19204fc0850436 0x162c05982dd114a) (w 0x196042809f0026 0x1942ea81fd0c81 0x86c039873b0c4a 0x1960428013013e)) (q (w 0xd24009830706fd 0x1bc032408580ca 0x4cc009409f8026 0x24413186d08143) (w 0x48c00483f70ec2 0x284064808506d2 0xd2439d8385013e 0xd4c0328013060e))) (q (q (w 0x173a042c09f0142 0xc941be40a18e76 0xc1c1a4841b06aa 0x172c2ed80a10466) (w 0x214009809f00ca 0x6243ac8062810b 0x284010857a8143 0x27c042802180e6)) (q (w 0x3ec03740858026 0x19439d862500ee 0x196042860b0026 0x1cec2fa829b0b91) (w 0x4c2f8806b0352 0x2040d4406580ca 0x1cec17285ce80d7 0x106c073832080df))))) (q (q (q (q (w 0x30c22585db08e6 0xc414d800b0ba2 0x19404e81a9078e 0x1940d4806b00de) (w 0x6a400980210026 0x6a41a985d48017 0x182c009873b0c4a 0x4c00580770016)) (q (w 0x9fc091400b8696 0x4e183834906fe 0x16142c881750f45 0xc601d84da8043) (w 0x19627c84110489 0xbd407885e909a9 0x11ec3cf81f306b2 0x74404986a70036))) (q (q (w 0x1d1c3df401b836e 0x5543a5406b8bd2 0xfec1af84a080df 0x14400f85e48103) (w 0x1dfc03586b280a3 0x1c341d6406b80b6 0x8e2042c35f006e 0x1e7c19381790122)) (q (w 0x19c2b280850d62 0x1ac081814b0d7a 0x2160058441041e 0x1ac04281ab0235) (w 0x2160d48441041e 0x130200dc01b0775 0x6c0fb81f904a2 0x83c042847302e2)))) (q (q (q (w 0x52c02d85e50882 0x36c2e540858352 0x4bc2ec847302e2 0x118c042818505ba) (w 0x16c2f286bd0882 0x15d2042c00b0352 0x6a404fc1ab012e 0x21604282b30016)) (q (w 0x182a050c03902c9 0x2d631f80af84da 0x7e42b781eb00f5 0x5f400d81ab03ee) (w 0x190405a85d50f2a 0x6e0d48441010a 0x1ac40c584790675 0x1af411882b30e26))) (q (q (w 0x17941fa841304ee 0x5dc13b823f00b6 0xacc2f283f50826 0x184435e823100b6) (w 0x1ee35e82330882 0xacc03d87ff013d 0x1ee00581a90036 0x1d141ae807f001d)) (q (w 0x974057863f0c16 0x110400d807b0c82 0x82c2b3400f8352 0x6e30c800b0356) (w 0x144c25b803102a5 0x9d424784fb039a 0x6a4007801a8063 0xd411782c6801f))))))) (q (q (q (q (q (q (w 0xcc4288851909f6 0xdec3df87bd06ba 0x6e15982b90d66 0xacc00580970ab1) (w 0x6a42c181ab0b16 0xc5c314400f801e 0x22c2038274806b 0x50406581e880f7)) (q (w 0xacc0db820f067e 0x24c02483ac810b 0x27e23080dd01c2 0x91c04f80a101c5) (w 0xb14007409f854a 0x2e40c780648143 0x11cc37d836709ce 0x741008106815f))) (q (q (w 0x90c27d806509be 0x11cc05c817d0116 0x172a032c1b70cf6 0x172a057c611015e) (w 0xdb4057861100ca 0x8d2032c0a1001e 0x6dc089867b0116 0x54c0e5818c815f)) (q (w 0x14bc26d803b066e 0x13ec288810f0962 0xc4049805b09f2 0x24c02d81710df6) (w 0x1b5404f88548077 0x4441ec824d043a 0xec1c482c706e6 0x13c3d2809d0be2)))) (q (q (q (w 0x2bc2e5404f8c0a 0x11cc37d815f009e 0xdb4032861100b6 0x18e2027c0a1001e) (w 0x28402783cb0ed2 0x1960b385fe809f 0x13c05087ff0c21 0xcc46885d8809f)) (q (w 0xf542584033809e 0xce4323409d89de 0x4340e0409f8582 0x13c019809f07ea) (w 0x69c3d140338016 0x2c14980050d2a 0x5c40ea819e813f 0xadc02b86af09d2))) (q (q (w 0x1b43b7405788e6 0x157c0d780bb00be 0x27c0fa80570692 0x141b6829302c2) (w 0x23442ed800b0116 0x174400588d1038e 0x104382405791a2 0x137427c8749020e)) (q (w 0x95412c83b08083 0x274295804100bf 0x21b41e380df0186 0x15c02d87a5014a) (w 0x2c045800506da 0x23443ff85da8083 0x13c00780330082 0x147c32d824a8083))))) (q (q (q (q (w 0x2c00281710d42 0x13e41ed802c80af 0x12409d818f0a3e 0x58402b84730df6) (w 0x632016c29308e6 0xec06381b90a42 0x264002803100ae 0x57c37d82930126)) (q (w 0x2c239805b02e2 0xb60498099005a 0x15ac05d802f0951 0xadc19381f50a52) (w 0x17dc3c4878500be 0x264002802d0efa 0xfe400584830126 0xdb402780410066))) (q (q (w 0x6402b402d801e 0x11cc14984ab00fe 0x2c11983cd000a 0x24c019802d07f2) (w 0x6602780410132 0x6430588d10ba9 0xb60b3858e8033 0xc00080d103d1)) (q (w 0x7e426681b70056 0x2e400c85870da2 0x64007802d08e6 0x92a000c0190af6) (w 0x5c21681e905f6 0x6dc015810f003a 0x2e436881f90cf2 0x161c000857b08e6)))) (q (q (q (w 0x164400c800f005a 0x642c040018032 0x1a9c08880208007 0xb4c0b88400802f) (w 0x43c051842d002a 0x5c0fb81f9098a 0x42c3836d03ca 0x162c14980050afe)) (q (w 0x2c00180b9036e 0x64007802d08e6 0x642c880190af6 0x143ff82148003) (w 0x2c00c80010b16 0x600c85910006 0x19e4045803d00c1 0x3e3ca829303e2))) (q (q (w 0xb540658405004d 0x1a9c1ed81150212 0x5623981b70f46 0x3c00a81cd0089) (w 0x15ec2c8800f8526 0x1400085870b16 0xc1d3858f0016 0x227c32740038032)) (q (w 0x1bec025817102be 0x6cc000401588e6 0xd2c00c857b0006 0xe09785d88003) (w 0x6dc16380d503d1 0x660938274802f 0x181a010c2c50c05 0xce4032402b8386)))))) (q (q (q (q (q (w 0xb61a78021000a 0x842018c3330929 0x1c9c04681050552 0x13ec3de837706ea) (w 0x2019c4b509b2 0x224011c45b0046 0xee00081870016 0x3613f81230019)) (q (w 0x401d802300e1 0x73c06781d08047 0x2b201dc00101ae 0xf600085650166) (w 0x10615a804d049d 0x42c35381690cf1 0xfa41ae879f0852 0x6dc015800101ae))) (q (q (w 0x182a015c1a90f2a 0xb74015860f00d2 0x115c0ef803c808b 0xac30780450812) (w 0x191c00581a905ba 0x3201ec3390006 0x99c11d400d8612 0x7d420780870452)) (q (w 0x15cc379838d0176 0x5741a4821d0e6a 0xc2416e80d70166 0x6a40db83e90002) (w 0x40c3800d0c7e 0xf40058021005a 0x9cc12740218006 0xc434983e108d6)))) (q (q (q (w 0xae41014031865a 0x150c0188059020a 0x13ec25a84fd09be 0x6a400080d70032) (w 0x1bc082801a8033 0x35c27d84fd09be 0x5c045401b8002 0x6200bc00101ae)) (q (w 0x660d4879503e2 0x20415980970035 0x1e5423980170032 0x2c0d481f105ba) (w 0xdc01d40198c0e 0x184200dc1b705ea 0x10427f40198032 0x9403a801d0a6a))) (q (q (w 0x7dc0fc81e90196 0x6c0d481f1036e 0x640d481b70732 0x406b808505ba) (w 0x18e416e80190352 0x13fa00cc01911a6 0x14d4196824f055e 0x504169801d00a6)) (q (w 0x43c0dd842d00ea 0x6dc00b84f909fa 0x7c404784730f2a 0x5e00080d70352) (w 0x6601080190045 0x172c00088d3030d 0x400680210032 0x642ed80190baa))))) (q (q (q (q (w 0x8446985da801b 0x400c81870b96 0x89c1c6805c8037 0x9d403d8091064e) (w 0x116c00083090116 0x7400a85da803b 0x6c22d81290abe 0x642e885cb001a)) (q (w 0x6a423182dd0042 0x6cc01a400d8016 0x182c0ad81a90106 0x56006800b038e) (w 0x6b400a80050055 0x40c381c702b6 0xca00ac00b001a 0x1b0401c80ef029a))) (q (q (w 0x13ec1d7821f09ae 0x7143d38795097e 0x181c2f886110662 0x61c00a81f101ae) (w 0x6a400681c70002 0x234c30040198016 0x61c00a8019000a 0x56005800d0002)) (q (w 0x661b6802d02b5 0x6e005800d002a 0x2c00680890029 0x142fb8016802b) (w 0x6c16081c7002a 0x52200ac00b001a 0x17b409f8193065e 0x71c0d480d7006e)))) (q (q (q (w 0x181c0008187002a 0x2c00686110be2 0xf6c12487de802f 0x13f4349806f04d6) (w 0x11cc19881c509f6 0x18443ca801703e2 0x6a406b86070be2 0x40c38015038e)) (q (w 0xaa00bc00b001a 0x5c002860111a6 0x340e38001030e 0x3404480178016) (w 0x64005401b8016 0x1da41fa800e8033 0x6c00285f70032 0x71c00a80170582))) (q (q (w 0x6a400080d7001a 0x2e05880018016 0x65a006c00102a1 0x4158800f8002) (w 0x10d4104816c802b 0x405b8580802f 0x7a417c80268033 0xd842398401037a)) (q (w 0xbf4229804a8037 0xf6c41481710f46 0x1ffc239864f0036 0x234c3b483fd0526) (w 0x161c00c834b0b16 0x5416e800d0162 0x1cb40f6401b8002 0x2c2c8401d85a2)))))))) (q (q (q (q (q (q (w 0x85a00dc01b0043 0x4d4302402384e6 0x16c3d280e1018a 0x5cc28040258002) (w 0x1e641d580550742 0x892013c05b026a 0x7c0a2817b029e 0xeac013807d10aa)) (q (w 0x11cc02d81350f32 0x5401286050002 0x5ba00fc61105ba 0x182c00f800103c6) (w 0x1e640288016803f 0x7c1408014802f 0x1efa012c01b001a 0x1a543278011083e))) (q (q (w 0x2f439740278002 0xc54269821d004e 0xdb415986bd0bca 0x11cc0b8832d01ae) (w 0x9e000860700b6 0x2f4053834903f5 0x9c301802b8002 0x4a4012839b0aca)) (q (w 0x3400f801503c2 0x7e30880010036 0x784053822b0681 0x5140df40258002) (w 0x51442a40279176 0x1a4c0bf821704e6 0x94070402d88e6 0x96064886d00b6)))) (q (q (q (w 0x6e00d801f001a 0xb200fc00103ba 0x16c196864f06b2 0xce00d85ca8063) (w 0xcc2ed88d30029 0xb201ac01b0b9a 0x584239805b004e 0x174416e81e1023e)) (q (w 0xd2405e801506da 0x562ed80010812 0x1754094802b0abd 0x78401a800d002a) (w 0x400d8033003e 0x542318072802b 0x97c05e81d28037 0x7e00080150242))) (q (q (w 0x4d41b786ed0ac9 0x5439d86050c16 0xd2c00685cb0002 0xd24109401b8036) (w 0x18a013c43d0002 0x62400d800d03fa 0xdbc2b4402b802a 0x1cec006829b099e)) (q (w 0x6c01580c9002a 0x4c10d402b8002 0x4c309402d802a 0x1cec006802d0536) (w 0x1c940314013802a 0x1dc1198307003e 0x4c00a81890436 0xc1c01384688027))))) (q (q (q (q (w 0x6c14d8012803f 0x184a006c02b001a 0x784015800d003e 0x3600080150e76) (w 0x6c1a582a10ba9 0x54006873b0b9e 0x10fc01f816e8027 0x4c2e6830708d2)) (q (w 0x400a81e1001a 0x15fc09b8590801b 0x4e00c800d0016 0xddc1bd83590045) (w 0x8ac0c140158f42 0x340ab86008033 0x7e198800e8037 0x4c00d83270fda))) (q (q (w 0xb9c215867a8047 0x1eb410b8277110a 0x5fc34980150bda 0x6c204800f08e6) (w 0x3400c80230026 0x14308400f8002 0x3e009801b001e 0x17640c880310361)) (q (w 0x3c2ed84090026 0x40068019001a 0x340968600801f 0xf3c2028448802b) (w 0x17dc2f880c906ba 0x17c200cc6010906 0x641b8816d00ce 0x542fd81a90c02)))) (q (q (q (w 0x56009800f001a 0x542f888270c01 0x56007800d0bf6 0x5bc09283410261) (w 0x18fc35b80a703c2 0x1224000801f02d6 0x3c00a81a90c7e 0x107425840198026)) (q (w 0xf6c206851f05c2 0x1da43d680110062 0x1a4c0bf870d0bda 0x5ac00c84730d2a) (w 0x6a40098015003e 0xdbc2ba40118002 0x4432082190d92 0x40068013001e))) (q (q (w 0x6d422287e28023 0x4840f08327040e 0xed40b740198002 0x9a404882e7043a) (w 0x48400c80f903b2 0x1c30540198002 0x95c1fd81388037 0x102c06f83710182)) (q (w 0x215411182df00d6 0xca4193805b0566 0x6c220800103c2 0x110c00c401f840e) (w 0x8e0088013002a 0x139428c878302f5 0xa8c00b82230f7e 0x16c15986b10d76)))))) (q (q (q (q (q (w 0x7c00d80070046 0x3c00a80110032 0x3c22080010026 0x71c0068011035a) (w 0x9a425e4007801a 0x682007c00103c2 0x58c30640118286 0x175c322800d0bfa)) (q (w 0x762003c013000e 0xef414340158052 0x35c003836d001a 0x10c03c40178026) (w 0x6e00685fb0033 0x190423980a7001d 0x6c1988121008e 0x1c00b800d0bf6))) (q (q (w 0xa6c305400f8002 0x175439d8625001e 0x3e00380170026 0x400681e10029) (w 0x29c0008121008e 0xa6c2f840158002 0x118c00681ff002a 0x5600a8006802f)) (q (w 0xca419787af0cfd 0x65418282310346 0x11041fa82b30d7a 0x2440c0401b8812) (w 0x6c35e82310342 0x102422080ab005e 0xa6200dc001002e 0x4dc302401f8002)))) (q (q (q (w 0x6e39d80170036 0x39404a809b0d15 0x4d435e8231046e 0x62011c00100b6) (w 0x110401140198662 0x18ac20480170032 0x1c39d80150036 0x64200ac013001e)) (q (w 0x5e00a800d003e 0x15b41ac801104b5 0xc23980a90e96 0x1024055802f002e) (w 0xacc39d85cf0ba2 0x1c007800d0b92 0x176c0008013002a 0x2c2bf4003802a))) (q (q (w 0x3e0008220800f 0x34a008c0010391 0x407440138002 0x11c008800e8003) (w 0x162a007c11d001a 0x4a00ac34b0016 0x143014013801a 0x5e001800d0be6)) (q (w 0x18f439d820d0c49 0x182c00685fb000a 0x5615580150696 0x34188801104bd) (w 0x5c30d8047023a 0x184a00bc003030e 0x1430d873b086a 0x180c10d80c9002e))))) (q (q (q (q (w 0x54001800d0be6 0x2e005858c802f 0x4602380110331 0xbc200cc0ff0c19) (w 0x51c0ad87ff0026 0x542048003001a 0x22400b40138016 0x51c0cd401b801a)) (q (w 0x4c001800d0036 0xb3400082528037 0x6c30685fd0192 0x54204800d0026) (w 0x6006811d0022 0x5c00680890c19 0x3400280068023 0xa7a003c0110016))) (q (q (w 0x12e407a834d0012 0x1cd400e8119087a 0xf4409583f30bbe 0xb440f68769045a) (w 0x1c34327835506c2 0x32406b83130812 0x189c1c4815b0c62 0x59c0cd85fd0536)) (q (w 0x5400080070022 0x11fa003c00d002e 0x118c00c813507ea 0x243ac81888013) (w 0x9400a8001000e 0x5400080070012 0x1912003c6110003 0x343008007000a)))) (q (q (w 0x3c2c840058002 0x18aa001c0030436 0xc3088601041a 0x400680050e76) (w 0x1e00080208007 0x1cec000831d0c21 0x60018007000a 0x6ac2ed82790abd)) (w 0x175c39d85cf0352 0x3400a8001038e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h15 h28 h33 h36 h44 h52 h58 h59 h64 h78 h79 h81 h92 h95 h96 h100 h107 h114 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2598907 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 (R u78 Z1538 78) 96),Z2824,(R Z4123 u127 127)⟩,⟨Z398,(R u101 Z1936 101),(R u121 Z3137 121),Z398⟩,⟨(R (R u79 Z772 79) u80 80),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3546,(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1103 85),(R (R Z2485 u80 80) u128 128),(R Z3930 u107 107),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u36 Z1725 36),(R u57 Z2923 57),Z4148⟩,⟨(R Z480 u14 14),Z2011,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z480 u14 14)⟩,⟨(R u114 Z924 114),(R u37 Z2290 37),Z3666,(R u114 Z924 114)⟩,⟨Z1194,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4027,Z1194⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1813 u100 100) u107 107),(R u121 Z2939 121),(R Z4164 u127 127)⟩,⟨Z515,Z2051,Z3384,Z515⟩,⟨Z962,Z2361,Z3774,Z962⟩,⟨Z1256,(R u114 Z2688 114),Z4047,Z1256⟩⟩,⟨⟨Z175,(R u101 Z1892 101),(R u121 Z3027 121),Z175⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3475,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R Z1037 u92 92),Z2394,Z3905,(R Z1037 u92 92)⟩,⟨Z1339,(R Z2776 u50 50),Z4086,Z1339⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u78 Z1543 78),Z2859,(R Z4128 u107 107)⟩,⟨(R u1 Z408 1),(R u37 Z1959 37),Z3178,(R u1 Z408 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2262,Z3601,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1109 85),(R u121 (R u114 Z2516 114) 121),Z3935,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u114 Z1758 114),(R u57 Z2927 57),Z4152⟩,⟨Z489,Z2020,Z3317,Z489⟩,⟨(R Z930 u81 81),Z2330,Z3742,(R Z930 u81 81)⟩,⟨(R u96 Z1219 96),Z2641,Z4031,(R u96 Z1219 96)⟩⟩,⟨⟨(R u36 Z150 36),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z2944 121),(R u36 Z150 36)⟩,⟨Z522,(R Z2060 u100 100),Z3420,Z522⟩,⟨Z990,(R u78 Z2368 78),Z3823,Z990⟩,⟨Z1294,(R u37 (R u21 Z2710 21) 37),(R Z4054 u91 91),Z1294⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u101 Z1901 101),(R (R Z3101 u92 92) u128 128),(R (R Z272 u5 5) u14 14)⟩,⟨(R (R Z614 u80 80) u92 92),Z2154,Z3495,(R (R Z614 u80 80) u92 92)⟩,⟨(R u21 Z1057 21),(R u79 Z2412 79),Z3911,(R u21 Z1057 21)⟩,⟨(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2793,Z4096,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u96 (R u95 Z1634 95) 96),Z2875,(R (R Z4132 u107 107) u127 127)⟩,⟨Z459,(R u37 Z1970 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z459⟩,⟨Z883,(R (R Z2271 u100 100) u107 107),Z3635,Z883⟩,⟨(R u21 Z1130 21),(R u114 Z2589 114),(R Z3939 u127 127),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u36 Z1771 36),(R u121 Z2931 121),Z4156⟩,⟨(R u78 Z497 78),Z2025,Z3321,(R u78 Z497 78)⟩,⟨Z943,Z2341,Z3749,Z943⟩,⟨(R u96 Z1226 96),Z2646,Z4037,(R u96 Z1226 96)⟩⟩,⟨⟨(R u36 Z156 36),(R u37 Z1873 37),(R u121 Z2975 121),(R u36 Z156 36)⟩,⟨(R Z534 u15 15),(R u57 Z2074 57),Z3428,(R Z534 u15 15)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u78 Z2374 78),Z3866,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 (R u85 Z2736 85) 101),(R Z4059 u91 91),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z290 78),(R u37 Z1907 37),Z3105,(R u78 Z290 78)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z2167,Z3505,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z1076,Z2439,Z3915,Z1076⟩,⟨(R u21 Z1456 21),Z2803,(R Z4114 u107 107),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4137⟩,⟨Z473,(R u37 Z1974 37),(R Z3208 u128 128),Z473⟩,⟨(R Z908 u50 50),(R u37 Z2278 37),Z3645,(R Z908 u50 50)⟩,⟨(R (R Z1154 u31 31) u151 151),(R u114 Z2593 114),Z4021,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z103 1),Z1782,(R u121 Z2935 121),(R Z4160 u127 127)⟩,⟨(R u78 Z502 78),Z2031,Z3326,(R u78 Z502 78)⟩,⟨Z954,(R Z2353 u14 14),Z3757,Z954⟩,⟨(R u57 Z1242 57),Z2680,Z4043,(R u57 Z1242 57)⟩⟩,⟨⟨(R u36 Z160 36),(R u37 Z1885 37),(R u121 Z2979 121),(R u36 Z160 36)⟩,⟨Z566,(R u121 Z2100 121),Z3469,Z566⟩,⟨Z1025,Z2385,Z3895,Z1025⟩,⟨(R Z1335 u92 92),Z2753,(R Z4063 u91 91),(R Z1335 u92 92)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1913 37),(R u57 Z3117 57),(R u79 Z335 79)⟩,⟨(R (R u78 Z719 78) u80 80),Z2183,Z3521,(R (R u78 Z719 78) u80 80)⟩,⟨(R u21 Z1081 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3923,(R u21 Z1081 21)⟩,⟨Z1518,Z2813,Z4119,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z1539 96),Z2829,(R Z4124 u107 107)⟩,⟨(R Z400 u80 80),(R u101 Z1937 101),Z3158,(R Z400 u80 80)⟩,⟨Z795,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3559,Z795⟩,⟨(R u85 Z1106 85),(R (R Z2486 u80 80) u128 128),Z3931,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u36 Z1727 36),(R u57 Z2924 57),Z4149⟩,⟨(R Z481 u14 14),(R u36 Z2016 36),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),(R Z481 u14 14)⟩,⟨(R u114 Z925 114),(R Z2299 u173 173),Z3668,(R u114 Z925 114)⟩,⟨Z1195,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4028,Z1195⟩⟩,⟨⟨Z139,(R u36 Z1819 36),(R u121 Z2940 121),Z4165⟩,⟨Z516,Z2052,Z3412,Z516⟩,⟨Z972,(R u78 Z2362 78),Z3810,Z972⟩,⟨(R u121 Z1271 121),Z2691,Z4048,(R u121 Z1271 121)⟩⟩,⟨⟨Z178,(R u101 Z1894 101),Z3052,Z178⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3488,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1044 21),Z2399,Z3907,(R u21 Z1044 21)⟩,⟨(R Z1340 u92 92),(R Z2778 u50 50),Z4090,(R Z1340 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1544,Z2862,(R Z4129 u107 107)⟩,⟨(R u1 Z414 1),(R u37 Z1960 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z414 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2265,Z3603,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1110 85),(R u114 Z2580 114),Z3936,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1760 u100 100),(R u57 Z2928 57),(R Z4153 u127 127)⟩,⟨(R u78 Z491 78),(R u36 Z2022 36),Z3318,(R u78 Z491 78)⟩,⟨Z936,Z2332,Z3745,Z936⟩,⟨(R u96 Z1222 96),Z2642,Z4032,(R u96 Z1222 96)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z2945 121),(R u36 Z151 36)⟩,⟨Z528,Z2064,Z3424,Z528⟩,⟨Z992,Z2369,Z3824,Z992⟩,⟨Z1296,(R u37 (R u21 Z2716 21) 37),(R (R Z4055 u91 91) u107 107),Z1296⟩⟩,⟨⟨(R u78 Z284 78),(R u101 (R Z1904 u69 69) 101),(R Z3102 u92 92),(R u78 Z284 78)⟩,⟨(R (R Z616 u80 80) u92 92),Z2164,Z3496,(R (R Z616 u80 80) u92 92)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u79 Z2417 79),Z3912,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2794,Z4098,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4134⟩,⟨Z462,(R u37 Z1971 37),(R Z3205 u128 128),Z462⟩,⟨Z894,(R (R Z2273 u100 100) u107 107),Z3639,Z894⟩,⟨(R u21 Z1133 21),(R u114 Z2590 114),(R Z3985 u91 91),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u36 Z1773 36),(R u121 Z2932 121),Z4157⟩,⟨(R u78 Z498 78),(R u36 Z2028 36),Z3322,(R u78 Z498 78)⟩,⟨Z944,Z2343,Z3752,Z944⟩,⟨(R u96 Z1228 96),(R u114 Z2674 114),Z4039,(R u96 Z1228 96)⟩⟩,⟨⟨(R u36 Z157 36),(R u37 Z1875 37),(R u121 Z2976 121),(R u36 Z157 36)⟩,⟨(R u79 Z539 79),(R u57 Z2076 57),Z3430,(R u79 Z539 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u78 Z2375 78),Z3868,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 (R u85 Z2742 85) 101),(R Z4060 u91 91),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z1908 37),(R u57 Z3106 57),(R Z296 u69 69)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2168,Z3506,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1077 21),Z2444,Z3916,(R u21 Z1077 21)⟩,⟨(R (R Z1470 u31 31) u157 157),Z2806,Z4115,(R (R Z1470 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 (R u65 Z1704 65) 101),(R Z2906 u128 128),Z4138⟩,⟨Z474,(R Z1983 u167 167),Z3209,Z474⟩,⟨Z920,(R u37 Z2281 37),Z3661,Z920⟩,⟨Z1182,Z2594,Z4023,Z1182⟩⟩,⟨⟨(R u1 Z104 1),Z1785,(R u121 Z2936 121),(R Z4161 u127 127)⟩,⟨(R u78 Z503 78),Z2035,Z3327,(R u78 Z503 78)⟩,⟨Z955,(R Z2354 u14 14),Z3765,Z955⟩,⟨(R u57 Z1245 57),Z2682,Z4044,(R u57 Z1245 57)⟩⟩,⟨⟨(R u36 Z161 36),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 (R u114 Z2980 114) 121),(R u36 Z161 36)⟩,⟨Z567,(R Z2112 u107 107),Z3470,Z567⟩,⟨Z1028,Z2387,Z3900,Z1028⟩,⟨(R Z1336 u92 92),Z2767,(R (R Z4064 u91 91) u127 127),(R Z1336 u92 92)⟩⟩,⟨⟨Z353,(R u101 Z1932 101),(R u57 Z3118 57),Z353⟩,⟨(R (R u78 Z720 78) u80 80),Z2185,Z3524,(R (R u78 Z720 78) u80 80)⟩,⟨(R u21 Z1082 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3924 u91 91),(R u21 Z1082 21)⟩,⟨(R (R Z1521 u14 14) u32 32),Z2814,Z4120,(R (R Z1521 u14 14) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u96 (R u78 Z1540 78) 96),Z2832,(R Z4126 u107 107)⟩,⟨(R Z401 u80 80),(R u101 Z1938 101),Z3167,(R Z401 u80 80)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3560,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1107 85),(R (R Z2487 u80 80) u128 128),Z3933,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1737 u33 33) u50 50),(R u57 Z2925 57),Z4150⟩,⟨(R u78 Z486 78),(R u36 Z2017 36),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),(R u78 Z486 78)⟩,⟨(R u114 Z927 114),Z2325,Z3670,(R u114 Z927 114)⟩,⟨Z1201,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4029,Z1201⟩⟩,⟨⟨Z141,(R u36 Z1822 36),(R u121 Z2941 121),(R Z4166 u127 127)⟩,⟨Z520,Z2057,Z3415,Z520⟩,⟨(R (R (R Z983 u81 81) u87 87) u91 91),Z2366,Z3816,(R (R (R Z983 u81 81) u87 87) u91 91)⟩,⟨Z1288,(R Z2698 u100 100),(R Z4049 u127 127),Z1288⟩⟩,⟨⟨Z181,(R u101 Z1896 101),(R Z3099 u128 128),Z181⟩,⟨(R (R Z612 u80 80) u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3491,(R (R Z612 u80 80) u92 92)⟩,⟨(R u21 Z1046 21),(R Z2404 u15 15),(R Z3908 u107 107),(R u21 Z1046 21)⟩,⟨Z1355,(R u114 Z2790 114),Z4093,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u78 Z1545 78),Z2863,(R Z4130 u107 107)⟩,⟨(R u1 Z420 1),(R u37 Z1961 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z420 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2268,Z3613,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1111 85),(R u114 Z2586 114),Z3937,(R u85 Z1111 85)⟩⟩,⟨⟨Z87,Z1765,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4154⟩,⟨(R u78 Z492 78),(R u36 Z2023 36),Z3319,(R u78 Z492 78)⟩,⟨Z941,Z2335,Z3746,Z941⟩,⟨(R u96 Z1223 96),Z2643,(R Z4033 u127 127),(R u96 Z1223 96)⟩⟩,⟨⟨(R u36 Z154 36),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z2973 121),(R u36 Z154 36)⟩,⟨Z532,(R u57 Z2067 57),Z3425,Z532⟩,⟨Z995,(R u78 Z2370 78),Z3825,Z995⟩,⟨Z1305,(R u37 (R u21 Z2719 21) 37),(R Z4056 u91 91),Z1305⟩⟩,⟨⟨(R u78 Z287 78),Z1905,(R (R Z3103 u92 92) u128 128),(R u78 Z287 78)⟩,⟨(R (R Z617 u80 80) u92 92),Z2165,Z3500,(R (R Z617 u80 80) u92 92)⟩,⟨(R u85 Z1064 85),Z2435,Z3913,(R u85 Z1064 85)⟩,⟨(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u114 Z2796 114),Z4100,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4135⟩,⟨Z463,(R u37 Z1972 37),(R Z3206 u128 128),Z463⟩,⟨Z897,(R (R Z2274 u100 100) u107 107),Z3641,Z897⟩,⟨(R u21 Z1141 21),(R u114 Z2591 114),Z4017,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u36 Z1774 36),(R u121 Z2933 121),Z4158⟩,⟨Z500,(R u36 Z2029 36),Z3323,Z500⟩,⟨Z945,Z2346,Z3754,Z945⟩,⟨Z1235,(R u114 Z2675 114),(R Z4040 u107 107),Z1235⟩⟩,⟨⟨Z158,(R u37 Z1876 37),(R u121 (R u114 Z2977 114) 121),Z158⟩,⟨(R u79 Z543 79),(R u57 Z2080 57),Z3445,(R u79 Z543 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2382,Z3871,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1313 u58 58) u154 154),(R u101 (R u85 Z2745 85) 101),(R Z4061 u91 91),(R (R Z1313 u58 58) u154 154)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u37 Z1910 37),(R u57 Z3111 57),(R (R Z326 u5 5) u15 15)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2169,Z3517,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u21 Z1078 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3917 u127 127),(R u21 Z1078 21)⟩,⟨Z1500,Z2811,Z4117,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1712,(R Z2907 u128 128),Z4139⟩,⟨Z475,(R u101 Z1986 101),(R Z3210 u128 128),Z475⟩,⟨(R u114 Z922 114),(R u37 Z2284 37),Z3663,(R u114 Z922 114)⟩,⟨Z1188,Z2607,(R Z4024 u107 107),Z1188⟩⟩,⟨⟨(R u65 Z116 65),(R Z1791 u33 33),(R u121 Z2937 121),Z4162⟩,⟨(R u78 Z504 78),Z2045,Z3328,(R u78 Z504 78)⟩,⟨Z956,Z2356,Z3769,Z956⟩,⟨(R u57 Z1248 57),(R u114 Z2684 114),Z4045,(R u57 Z1248 57)⟩⟩,⟨⟨Z172,(R u101 Z1890 101),(R u121 (R u114 Z2981 114) 121),Z172⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z2117,Z3471,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z1034,Z2388,Z3901,Z1034⟩,⟨(R Z1337 u92 92),Z2768,Z4082,(R Z1337 u92 92)⟩⟩,⟨⟨Z373,(R u101 Z1933 101),(R u57 Z3124 57),Z373⟩,⟨(R (R u78 Z723 78) u80 80),Z2188,Z3525,(R (R u78 Z723 78) u80 80)⟩,⟨(R u21 Z1083 21),(R Z2483 u80 80),Z3927,(R u21 Z1083 21)⟩,⟨(R (R Z1524 u14 14) u32 32),Z2815,Z4121,(R (R Z1524 u14 14) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u96 (R u78 Z1542 78) 96),(R (R Z2856 u87 87) u127 127),(R Z4127 u107 107)⟩,⟨Z406,Z1958,Z3168,Z406⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z2261,Z3598,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1108 85),(R (R Z2511 u33 33) u50 50),Z3934,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u114 Z1755 114),(R u57 Z2926 57),Z4151⟩,⟨Z488,Z2019,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),Z488⟩,⟨(R u114 Z929 114),Z2329,Z3690,(R u114 Z929 114)⟩,⟨(R Z1206 u32 32),Z2630,Z4030,(R Z1206 u32 32)⟩⟩,⟨⟨Z149,(R u36 Z1825 36),(R u121 Z2943 121),(R Z4167 u127 127)⟩,⟨Z521,(R Z2059 u100 100),Z3417,Z521⟩,⟨Z989,Z2367,Z3817,Z989⟩,⟨Z1293,Z2700,(R Z4052 u91 91),Z1293⟩⟩,⟨⟨Z184,(R u101 Z1898 101),(R (R Z3100 u92 92) u128 128),Z184⟩,⟨(R Z613 u80 80),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3493,(R Z613 u80 80)⟩,⟨(R u21 Z1048 21),(R Z2406 u15 15),Z3909,(R u21 Z1048 21)⟩,⟨(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u114 Z2792 114),Z4094,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u78 Z1546 78),Z2869,(R Z4131 u107 107)⟩,⟨(R u65 Z441 65),(R u37 Z1969 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z441 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2270 u100 100) u107 107),Z3632,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1112 85),(R u114 Z2588 114),Z3938,(R u85 Z1112 85)⟩⟩,⟨⟨Z88,(R u36 Z1770 36),(R u121 Z2930 121),Z4155⟩,⟨(R u78 Z496 78),(R u36 Z2024 36),Z3320,(R u78 Z496 78)⟩,⟨Z942,Z2340,Z3747,Z942⟩,⟨(R u96 Z1225 96),Z2645,(R Z4034 u91 91),(R u96 Z1225 96)⟩⟩,⟨⟨Z155,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 (R u114 Z2974 114) 121),Z155⟩,⟨(R Z533 u15 15),(R u57 Z2070 57),Z3427,(R Z533 u15 15)⟩,⟨Z1001,(R u78 Z2371 78),Z3854,Z1001⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 (R u21 Z2720 21) 37),(R Z4058 u91 91),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z288 78),(R u37 Z1906 37),(R (R Z3104 u92 92) u128 128),(R u78 Z288 78)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z2166,Z3501,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87) u93 93),Z2437,Z3914,(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87) u93 93)⟩,⟨(R u21 Z1452 21),(R u114 Z2797 114),(R Z4102 u127 127),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4136⟩,⟨Z469,(R u37 Z1973 37),(R Z3207 u128 128),Z469⟩,⟨(R Z906 u50 50),Z2276,Z3644,(R Z906 u50 50)⟩,⟨(R u21 Z1142 21),(R u114 Z2592 114),(R Z4018 u91 91),(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u36 Z1775 36),(R u121 Z2934 121),Z4159⟩,⟨Z501,(R u36 Z2030 36),Z3325,Z501⟩,⟨Z953,(R Z2351 u14 14),Z3756,Z953⟩,⟨(R u57 Z1239 57),(R u114 Z2677 114),Z4041,(R u57 Z1239 57)⟩⟩,⟨⟨(R u36 Z159 36),(R u37 Z1879 37),(R u121 Z2978 121),(R u36 Z159 36)⟩,⟨Z565,(R u121 Z2096 121),Z3447,Z565⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2383,Z3872,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 (R u85 Z2746 85) 101),(R Z4062 u91 91),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1911 37),(R u57 Z3112 57),(R u79 Z331 79)⟩,⟨(R (R u78 Z718 78) u80 80),Z2181,Z3519,(R (R u78 Z718 78) u80 80)⟩,⟨(R u21 Z1080 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3922,(R u21 Z1080 21)⟩,⟨Z1507,Z2812,Z4118,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u36 Z1723 36),(R Z2909 u128 128),(R Z4140 u127 127)⟩,⟨Z479,Z2009,Z3225,Z479⟩,⟨Z923,(R u37 Z2287 37),Z3665,Z923⟩,⟨Z1189,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4025,Z1189⟩⟩,⟨⟨(R u65 Z117 65),Z1810,(R u121 Z2938 121),Z4163⟩,⟨Z512,Z2046,Z3372,Z512⟩,⟨Z959,(R u78 Z2359 78),Z3773,Z959⟩,⟨(R u57 Z1251 57),(R u114 Z2686 114),Z4046,(R u57 Z1251 57)⟩⟩,⟨⟨Z173,(R u101 Z1891 101),(R u121 Z2982 121),Z173⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2135,Z3473,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R Z1036 u92 92),Z2390,(R Z3902 u91 91),(R Z1036 u92 92)⟩,⟨(R Z1338 u92 92),Z2769,(R Z4084 u107 107),(R Z1338 u92 92)⟩⟩,⟨⟨(R Z376 u136 136),(R u101 Z1934 101),Z3129,(R Z376 u136 136)⟩,⟨(R u79 Z761 79),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3545,(R u79 Z761 79)⟩,⟨(R u21 Z1085 21),(R (R Z2484 u80 80) u128 128),Z3929,(R u21 Z1085 21)⟩,⟨(R u96 Z1537 96),Z2823,Z4122,(R u96 Z1537 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
