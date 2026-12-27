import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925155) (lf 57349) (lf 57349)) (lf 11879686285) (lf 6376005711) (lf 1117020815994978472)) (node (node (lf 756683911430455428) (lf 1925187) (lf 756683911430455428) (lf 756683911430455428)) (lf 12282388647) (lf 118761551708308) (lf 1728691)) (node (lf 954848892909928580) (lf 1040447) (lf 68725987057741) (lf 3227907)) (node (lf 55528894341157) (lf 127008023109831) (lf 106993846205060452603936802) (lf 3309933))) (node (node (node (lf 1409359877) (lf 15033761888) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 16040714383) (lf 68726792429645)) (node (node (lf 26939175854089) (lf 136352864600136) (lf 26939175854089) (lf 26939175854089)) (lf 16644473000) (lf 122609976631495) (lf 17114816699)) (node (lf 1476558856) (lf 680003) (lf 6510338139) (lf 3326223)) (node (lf 8412526040113556504708) (lf 114912455614661) (lf 130307766132901) (lf 116557896908816))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 3288702993) (lf 123709085573321) (lf 69826438291535)) (node (node (lf 10134659219) (lf 15772336214) (lf 10134659219) (lf 10134659219)) (lf 4094124085) (lf 136904298930389) (lf 140754468946108)) (node (lf 88521223397525) (lf 97926681115943859833552900) (lf 140202833862875) (lf 3309867)) (node (lf 15637749927) (lf 745549) (lf 131407143526599) (lf 109961632350236))) (node (node (node (lf 13355901063) (lf 16644489336) (lf 13355901063) (lf 13355901063)) (lf 12550824083) (lf 14430150867) (lf 60480388137040)) (node (node (lf 3557007381) (lf 139653278580836) (lf 3557007381) (lf 3557007381)) (lf 139100906021045) (lf 6376087579) (lf 1153061709118554334)) (node (lf 51681207468046) (lf 56630151028807) (lf 141302345490649) (lf 3244363)) (node (lf 1433763) (lf 6241787981) (lf 7047258185) (lf 1491107)))) (node (node (node (node (lf 9518817198302440767492) (lf 16644333688) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 5302181903) (lf 876643)) (node (node (lf 86321394720901) (lf 16644595832) (lf 86321394720901) (lf 86321394720901)) (lf 12282290327) (lf 1761367) (lf 140754200363224)) (node (lf 5838659603) (lf 140200551833775) (lf 51132995575837) (lf 3326211)) (node (lf 99517413531813) (lf 7896134315035445444742) (lf 55531981545509) (lf 3342703))) (node (node (node (lf 2483200005) (lf 1925288) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 5436465225) (lf 139104127590573)) (node (node (lf 88520417992841) (lf 123159530176596) (lf 88520417992841) (lf 88520417992841)) (lf 4094124059) (lf 999917878962176198) (lf 68727732019261)) (node (lf 10404369013426366930962) (lf 1728707) (lf 69825498701903) (lf 3195173)) (node (lf 100616656707719) (lf 128107668906183) (lf 1062977070778040484) (lf 126453501706256))) (node (node (node (lf 4764803079) (lf 138550545711156) (lf 4764803079) (lf 4764803079)) (lf 97318524493969) (lf 114912724066449) (lf 131407143362735)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (lf 68723570860061) (lf 1008925627905638600) (lf 69826438225983)) (node (lf 88521223348365) (lf 125908377215173) (lf 140202699612375) (lf 3350935)) (node (lf 11879653513) (lf 12175328519692063703106) (lf 1071984270166999206) (lf 125354795368476))) (node (node (node (lf 1140924423) (lf 13423370312) (lf 1140924423) (lf 1140924423)) (lf 33538661720085) (lf 14430134419) (lf 1007715)) (node (node (lf 5704687637) (lf 138553901154406) (lf 5704687637) (lf 5704687637)) (lf 139100905971869) (lf 14698569883) (lf 1148555359906676926)) (node (lf 15033704604) (lf 56630687948871) (lf 141302345490593) (lf 3211601)) (node (lf 1925307) (lf 7315628109) (lf 128108608659657) (lf 13422362659)))) (node (node (node (node (lf 1597573) (lf 17046986878) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 14027448519) (lf 1925347)) (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (lf 855784546461073558) (lf 47834259308566) (lf 8389615675)) (node (lf 5838659591) (lf 4161241136) (lf 105180088500219139439820828) (lf 3227913)) (node (lf 125905424130181) (lf 44535120453701) (lf 486445941139456036) (lf 3277179))) (node (node (node (lf 11074084997) (lf 12215287860) (lf 11074084997) (lf 11074084997)) (lf 12819226767) (lf 6510223437) (lf 1135037413930401964)) (node (node (lf 7674638247921714299016) (lf 15772319828) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685107355) (lf 999917328870719638) (lf 68727664902204)) (node (lf 102265051635858) (lf 55530505183301) (lf 6376087639) (lf 3211559)) (node (lf 127005875364007) (lf 128107668906121) (lf 1892455) (lf 138548129792016))) (node (node (node (lf 9597689991) (lf 13423263816) (lf 9597689991) (lf 9597689991)) (lf 3959857203) (lf 941365585509941392) (lf 1076488969238724782)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (lf 4094009373) (lf 1117015867454554312) (lf 69826371108926)) (node (lf 846763051944411276) (lf 117111747289221) (lf 1144036915530088654) (lf 3293509)) (node (lf 385069) (lf 1695939) (lf 1908841) (lf 136349911810076))) (node (node (node (lf 4899086345) (lf 14362894422) (lf 4899086345) (lf 4899086345)) (lf 32988905898004) (lf 51132995510293) (lf 811059)) (node (node (lf 99516339626131) (lf 16912449643) (lf 99516339626131) (lf 99516339626131)) (lf 1135011022429913244) (lf 68725987057755) (lf 141304224751841)) (node (lf 319523) (lf 98531217785703672605851654) (lf 1153045214564909264) (lf 3277149)) (node (lf 4094042157) (lf 15906513101) (lf 128108608430249) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 1597608) (lf 1335443) (lf 1335443)) (lf 3288719375) (lf 14966972615) (lf 7315693645)) (node (node (lf 113809185431687) (lf 125357748158536) (lf 113809185431687) (lf 113809185431687)) (lf 16711590057) (lf 119311441748119) (lf 17114833147)) (node (lf 117657878806662) (lf 491568) (lf 105181121531399715324264476) (lf 3293453)) (node (lf 6641602578041397330052) (lf 468418346611163204) (lf 130307497681093) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 116560312827956) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 53331750363153) (lf 7449927727)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 12550824091) (lf 123709622509769) (lf 139105067180221)) (node (lf 1286173) (lf 55531042086981) (lf 8523604055) (lf 3162411)) (node (lf 11342766245) (lf 8560262138234951729288) (lf 495453140528185382) (lf 98966515908636))) (node (node (node (lf 10134610055) (lf 15302312036) (lf 10134610055) (lf 10134610055)) (lf 12550840499) (lf 6107603027) (lf 7449747505)) (node (node (lf 3556941843) (lf 15301697636) (lf 3556941843) (lf 3556941843)) (lf 68723570810909) (lf 8255152219) (lf 141304358756543)) (node (lf 6375858199) (lf 8412634141899923931268) (lf 6510329948) (lf 3293511)) (node (lf 10994736881380318609442) (lf 1925339) (lf 8121032807) (lf 1376419))) (node (node (node (lf 92918464454789) (lf 15302418532) (lf 92918464454789) (lf 92918464454789)) (lf 12685058197) (lf 50583239688212) (lf 2056403)) (node (node (lf 117108525670533) (lf 138555109113976) (lf 117108525670533) (lf 117108525670533)) (lf 516155) (lf 68725718605853) (lf 141304157634784)) (node (lf 1368227) (lf 113812943986823) (lf 9445746397715736690848) (lf 3342687)) (node (lf 7315234853) (lf 15906480269) (lf 136904835670185) (lf 15301640227))))) (node (node (node (node (node (lf 155653) (lf 1335403) (lf 155653) (lf 155653)) (lf 15906250925) (lf 7449747535) (lf 1925227)) (node (node (lf 900812293645844612) (lf 1597547) (lf 900812293645844612) (lf 900812293645844612)) (lf 12282388631) (lf 972894631594852500) (lf 137454121795762)) (node (lf 954862087049461892) (lf 8523341883) (lf 53332555702301) (lf 3252619)) (node (lf 55528894275589) (lf 118211393151111) (lf 15504023779) (lf 3342701))) (node (node (node (lf 2483101701) (lf 15302197348) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 8781650092566125265038) (lf 68726792429613)) (node (node (lf 216182128902242312) (lf 138551887888456) (lf 216182128902242312) (lf 216182128902242312)) (lf 1531963) (lf 122609976631447) (lf 16846119099)) (node (lf 180232) (lf 811075) (lf 53332690001999) (lf 3277077)) (node (lf 1368103) (lf 119310502125765) (lf 128108474179749) (lf 117657408552976))) (node (node (node (lf 1006706695) (lf 12080472116) (lf 1006706695) (lf 1006706695)) (lf 401453) (lf 114912858284177) (lf 110621361574202983892762670)) (node (node (lf 10403094675) (lf 136353804124246) (lf 10403094675) (lf 10403094675)) (lf 4094124061) (lf 136903762026697) (lf 139105000063164)) (node (lf 88521223397517) (lf 117111747322053) (lf 123710025162959) (lf 3326251)) (node (lf 11879653541) (lf 745551) (lf 127008828350631) (lf 116558702215196))) (node (node (node (lf 13356032135) (lf 16912924796) (lf 13356032135) (lf 13356032135)) (lf 6863008549520194945170) (lf 14698586323) (lf 60480388137008)) (node (node (lf 5704491029) (lf 15435915366) (lf 5704491029) (lf 5704491029)) (lf 139100906021021) (lf 4501428942933745877018) (lf 1153061709118554302)) (node (lf 51681207435278) (lf 56630687899719) (lf 123710025179297) (lf 3260747)) (node (lf 1532079) (lf 7315529805) (lf 66527500738633) (lf 1597475)))) (node (node (node (node (lf 1106053) (lf 16912449571) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 7449862223) (lf 1007723)) (node (node (lf 95118293082253) (lf 16912449603) (lf 95118293082253) (lf 95118293082253)) (lf 105015642841239) (lf 52232641470487) (lf 2056315)) (node (lf 188423) (lf 105015844192430) (lf 68725718556701) (lf 3350935)) (node (lf 95119098552453) (lf 8486430125394151096454) (lf 57731139018789) (lf 3252619))) (node (node (node (lf 4630683653) (lf 16644374648) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 6510223439) (lf 130307497500845)) (node (node (lf 97317584773257) (lf 125358553464916) (lf 97317584773257) (lf 97317584773257)) (lf 8254890043) (lf 999917878962176150) (lf 68727731888189)) (node (lf 102814874558611) (lf 1859779) (lf 6510338127) (lf 3227941)) (node (lf 127005875314855) (lf 128106595147913) (lf 1044961022799544484) (lf 9664552976))) (node (node (node (lf 2617434119) (lf 139650057355316) (lf 2617434119) (lf 2617434119)) (lf 97318390276241) (lf 123709085556881) (lf 140203773255855)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 4094074925) (lf 1117015867454570708) (lf 69827176546398)) (node (lf 103914654638229) (lf 117111478853765) (lf 140202699579599) (lf 3178821)) (node (lf 15637815465) (lf 1695949) (lf 1044962122311188646) (lf 126454307012636))) (node (node (node (lf 4899020807) (lf 14227767363) (lf 4899020807) (lf 4899020807)) (lf 32988906012708) (lf 14698569875) (lf 1007699)) (node (node (lf 46732801187861) (lf 139653412798566) (lf 46732801187861) (lf 46732801187861)) (lf 139100905906333) (lf 16846119067) (lf 141304359002361)) (node (lf 15033704592) (lf 56630151012359) (lf 141302345441489) (lf 3178845)) (node (lf 1053944579064430754) (lf 7315496973) (lf 128108608659625) (lf 13423108168)))) (node (node (node (node (lf 1204359) (lf 12080971828) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 14966989007) (lf 2056427)) (node (node (lf 1140973575) (lf 116561655005256) (lf 1140973575) (lf 1140973575)) (lf 12282405033) (lf 51682885550102) (lf 8523833435)) (node (lf 118209782145171) (lf 507964) (lf 105181121531399715726983196) (lf 3293449)) (node (lf 99517413499013) (lf 40136939708425) (lf 468429893160960036) (lf 9663963152))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 53331750395921) (lf 1957999)) (node (node (lf 7674638256168252850316) (lf 136353669906516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16845873339) (lf 123709622509781) (lf 68727664771132)) (node (lf 119857237680274) (lf 55531042054213) (lf 8523604059) (lf 3227943)) (node (lf 127005875298439) (lf 8560262142083443769540) (lf 495453140528414790) (lf 139647641436176))) (node (node (node (lf 10134560903) (lf 14228570196) (lf 10134560903) (lf 10134560903)) (lf 3557187603) (lf 1008921229322190992) (lf 1144045712696787118)) (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8389107757) (lf 1794139) (lf 141304358985967)) (node (lf 846764701413179532) (lf 125907840311429) (lf 1843297) (lf 3342661)) (node (lf 483375) (lf 1794255) (lf 7047274597) (lf 138548935098396))) (node (node (node (lf 9740205138888510980100) (lf 15033172035) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12148170917) (lf 50583239802948) (lf 679987)) (node (node (lf 117108525670547) (lf 16913358972) (lf 117108525670547) (lf 117108525670547)) (lf 1135011022429847708) (lf 53332555816989) (lf 141304291885304)) (node (lf 417827) (lf 98531217821735768159698950) (lf 1013431976446263456) (lf 3293533)) (node (lf 3288702989) (lf 14027432077) (lf 136904835899593) (lf 14362632278)))) (node (node (node (node (lf 1597587) (lf 13423149128) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 16040714439) (lf 7315693613)) (node (node (lf 113811198713999) (lf 126457259802696) (lf 113811198713999) (lf 113811198713999)) (lf 12215287976) (lf 122610110881991) (lf 16980599003)) (node (lf 1543675913) (lf 1597507) (lf 1826911) (lf 3162383)) (node (lf 8412526040113757855906) (lf 468414498119122952) (lf 130307497681061) (lf 12214992912))) (node (node (node (lf 13221666949) (lf 117659824472116) (lf 13221666949) (lf 13221666949)) (lf 3288719377) (lf 5436416017) (lf 8523735119)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (lf 16845856923) (lf 136904298930391) (lf 141304224653501)) (node (lf 33537050976269) (lf 55531042021381) (lf 8523604047) (lf 3195179)) (node (lf 92919941079177) (lf 8560262142083443769480) (lf 131407277777095) (lf 12215091228))) (node (node (node (lf 11208351879) (lf 15436529766) (lf 11208351879) (lf 11208351879)) (lf 12148170899) (lf 5704933395) (lf 7315726385)) (node (node (lf 5704425491) (lf 15772450916) (lf 5704425491) (lf 5704425491)) (lf 68723570745373) (lf 6241869851) (lf 140204578824415)) (node (lf 34086605471758) (lf 8412670172895966150788) (lf 6510329936) (lf 3342663)) (node (lf 1433773) (lf 1053962173398220994) (lf 7047274569) (lf 12080021539))) (node (node (node (lf 110510650499205) (lf 15435874371) (lf 110510650499205) (lf 110510650499205)) (lf 12148056213) (lf 117112149942421) (lf 2056371)) (node (node (lf 117110136348821) (lf 139654620758136) (lf 117110136348821) (lf 117110136348821)) (lf 8523341883) (lf 53332555767885) (lf 3162371)) (node (lf 1466531) (lf 127008023060679) (lf 1153045214162190496) (lf 3228003)) (node (lf 7315365933) (lf 1062963875027648652) (lf 1117020816129425576) (lf 15302156388))))) (node (node (node (node (node (lf 155655) (lf 1925283) (lf 155655) (lf 155655)) (lf 12684992677) (lf 6375989319) (lf 893035)) (node (node (lf 1155085) (lf 1925315) (lf 1155085) (lf 1155085)) (lf 12819292327) (lf 117112082825364) (lf 2039929)) (node (lf 1237015) (lf 8523341871) (lf 68725987057693) (lf 3260675)) (node (lf 10773132750418740527108) (lf 127007486173319) (lf 8634112179769926238370) (lf 3244399))) (node (node (node (lf 4630585349) (lf 15436415078) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 1712209) (lf 110016824868412175078228012)) (node (node (lf 360314359609671688) (lf 139651399532616) (lf 360314359609671688) (lf 360314359609671688)) (lf 4228358203) (lf 118211661586583) (lf 9372081034554964132026)) (node (lf 163848) (lf 1614019) (lf 69825498701911) (lf 3293467)) (node (lf 1324083581831888902) (lf 110514274869385) (lf 130307497435301) (lf 123154966773776))) (node (node (node (lf 1543577607) (lf 15772057652) (lf 1543577607) (lf 1543577607)) (lf 3288702993) (lf 123709085573265) (lf 140203773452495)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (lf 8389107771) (lf 136904298930377) (lf 140754468831420)) (node (lf 103914654638235) (lf 125907840344261) (lf 140202833862871) (lf 3277107)) (node (lf 11342749833) (lf 876623) (lf 131407143297191) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 17047142526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482805) (lf 14295916691) (lf 60480119504944)) (node (node (lf 3556941829) (lf 15772467302) (lf 3556941829) (lf 3556941829)) (lf 103915996946589) (lf 14967070931) (lf 1153061709118423230)) (node (lf 123705863938193) (lf 47833655336967) (lf 141302345490641) (lf 3293515)) (node (lf 1925295) (lf 6241755205) (lf 8121032777) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 16912769148) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 7449731087) (lf 1941739)) (node (node (lf 112710479126669) (lf 16913031292) (lf 112710479126669) (lf 112710479126669)) (lf 100617327796375) (lf 51682885648454) (lf 8523849851)) (node (lf 712727) (lf 139650796044462) (lf 68725718491165) (lf 3178761)) (node (lf 125905692598437) (lf 8486466157489704943750) (lf 59930162274341) (lf 3187075))) (node (node (node (lf 4630814725) (lf 16912810108) (lf 4630814725) (lf 4630814725)) (lf 11745419407) (lf 53331750395977) (lf 139104127393965)) (node (node (lf 6493974569610265067656) (lf 126458065109076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819341499) (lf 972895731106496662) (lf 68726792364093)) (node (lf 120407060603027) (lf 1613893) (lf 8523620447) (lf 3309861)) (node (lf 127004935774343) (lf 128107132035269) (lf 1062975421309026468) (lf 15771762704))) (node (node (node (lf 4764917767) (lf 1491011) (lf 4764917767) (lf 4764917767)) (lf 97318457409704) (lf 123709085524113) (lf 1144045712696983758)) (node (node (lf 14161207443) (lf 15033262176) (lf 14161207443) (lf 14161207443)) (lf 4094074909) (lf 1117012018962530504) (lf 69827176546366)) (node (lf 720662262378037388) (lf 125907571875973) (lf 1008928926708973774) (lf 3195205)) (node (lf 15637749897) (lf 1679555) (lf 1071984270166769830) (lf 10469859356))) (node (node (node (lf 1140924421) (lf 14228676692) (lf 1140924421) (lf 1140924421)) (lf 32988906012692) (lf 8043744303020015894674) (lf 1007667)) (node (node (lf 46732801122309) (lf 16643981419) (lf 46732801122309) (lf 46732801122309)) (lf 851282596235411612) (lf 1126021967331868826) (lf 141304359002337)) (node (lf 1335331) (lf 56630687883271) (lf 123709622460577) (lf 3195229)) (node (lf 1417261) (lf 3984911095072614285324) (lf 136904835915977) (lf 14227767331)))) (node (node (node (node (lf 1335431) (lf 1491112) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 16040730831) (lf 1941613)) (node (node (lf 9961593105863934074886) (lf 117661166649416) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16711606453) (lf 122610110882003) (lf 8523833403)) (node (lf 118209782145159) (lf 4161241136) (lf 105181121531399715726917660) (lf 3326217)) (node (lf 125906229502117) (lf 44535120453641) (lf 486444291670442020) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 5436448785) (lf 8523735143)) (node (node (lf 7674638256168252850312) (lf 138552693194836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819325107) (lf 119311441764553) (lf 68726725247036)) (node (lf 119859250954395) (lf 46734143692805) (lf 69825364418639) (lf 3309863)) (node (lf 6715398561535624495238) (lf 7969930299079227113608) (lf 495453140528414758) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 14362787926) (lf 11208302727) (lf 11208302727)) (lf 11289668610479358230546) (lf 1728595) (lf 7449976913)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (lf 8389107741) (lf 6376104027) (lf 141304358887647)) (node (lf 4228079639) (lf 125908377182341) (lf 53332690051153) (lf 3211591)) (node (lf 876591) (lf 1925327) (lf 66527500755045) (lf 139648446742556))) (node (node (node (lf 92918464454791) (lf 15033983072) (lf 92918464454791) (lf 92918464454791)) (lf 12148170901) (lf 50583239802900) (lf 67076786634802)) (node (node (lf 117110136283283) (lf 17046683755) (lf 117110136283283) (lf 117110136283283)) (lf 1135011022027194524) (lf 68725718605909) (lf 141304291885280)) (node (lf 811043) (lf 118211393167559) (lf 1153045214564909216) (lf 3211615)) (node (lf 7315267629) (lf 15906480325) (lf 136904835899561) (lf 15033172003)))) (node (node (node (node (lf 873787397950718084) (lf 14228455508) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 13893165199) (lf 8389501005)) (node (node (lf 113261375774854) (lf 13422649416) (lf 113261375774854) (lf 113261375774854)) (lf 16644489396) (lf 122610110881943) (lf 16980598971)) (node (lf 1476558856) (lf 565315) (lf 53332690034775) (lf 3244303)) (node (lf 8412490009117514285188) (lf 468418346611163144) (lf 125909316706469) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 401455) (lf 6510223377) (lf 8523735087)) (node (node (lf 1812111379) (lf 126458199326806) (lf 1812111379) (lf 1812111379)) (lf 9224227824150620029082) (lf 136903762043081) (lf 140754468946156)) (node (lf 51131384569877) (lf 97926090784102505085681668) (lf 105785658228184424664186958) (lf 3244331)) (node (lf 11879653543) (lf 8560262142083443753096) (lf 131407277777063) (lf 10469531676))) (node (node (node (lf 13355835527) (lf 1491051) (lf 13355835527) (lf 13355835527)) (lf 12550856883) (lf 6107619411) (lf 7315529777)) (node (node (lf 46732801122323) (lf 136354743648356) (lf 46732801122323) (lf 46732801122323)) (lf 95509714816837451367415836) (lf 6376087635) (lf 140204578824383)) (node (lf 51678791516174) (lf 1630279) (lf 6510313552) (lf 3162443)) (node (lf 1417379) (lf 1679437) (lf 66527500755017) (lf 12080930868))) (node (node (node (lf 110512261111941) (lf 15436636262) (lf 110512261111941) (lf 110512261111941)) (lf 846776247694688404) (lf 119311307415701) (lf 1859795)) (node (node (lf 117110136283269) (lf 139654889193596) (lf 117110136283269) (lf 117110136283269)) (lf 516143) (lf 68725987057749) (lf 3187075)) (node (lf 1859747) (lf 118210990497927) (lf 1859683) (lf 3178861)) (node (lf 11879686309) (lf 1695823) (lf 1049465172316979368) (lf 15435874339))))) (node (node (node (node (node (lf 548871) (lf 16643981347) (lf 548871) (lf 548871)) (lf 11611185293) (lf 7449731143) (lf 909419)) (node (node (lf 9887797121271134789636) (lf 16643981379) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819292311) (lf 118761551593620) (lf 17249018073)) (node (lf 188435) (lf 140200551866551) (lf 68725718556749) (lf 3293443)) (node (lf 10773348923200854310916) (lf 127008023044231) (lf 1876069) (lf 3285391))) (node (node (node (lf 1409392645) (lf 1376363) (lf 1409392645) (lf 1409392645)) (lf 11879702671) (lf 53331750412361) (lf 139104127590605)) (node (node (lf 360314359609655304) (lf 117661971955796) (lf 360314359609655304) (lf 360314359609655304)) (lf 4094124083) (lf 122609976533143) (lf 2072701)) (node (lf 1269787) (lf 1630403) (lf 6510338135) (lf 3178789)) (node (lf 127005338443943) (lf 119311039013063) (lf 1062977070778040516) (lf 125353990062096))) (node (node (node (lf 2617319431) (lf 136351522422836) (lf 2617319431) (lf 2617319431)) (lf 401425) (lf 123709085556937) (lf 140203773452463)) (node (node (lf 14161191059) (lf 139652339056726) (lf 14161191059) (lf 14161191059)) (lf 68723570860085) (lf 9150593986187843240136) (lf 2089087)) (node (lf 103914386186389) (lf 112713432342661) (lf 140202833862863) (lf 3277117)) (node (lf 15637749925) (lf 745539) (lf 1071984270166999238) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (lf 29140480991253) (lf 14698602707) (lf 59380607877168)) (node (node (lf 5704425477) (lf 136354877866086) (lf 5704425477) (lf 5704425477)) (lf 139100905971885) (lf 16846151899) (lf 1153061708313116862)) (node (lf 10805805200) (lf 56629748359175) (lf 123710025113761) (lf 3342667)) (node (lf 1532067) (lf 7315497029) (lf 136904835916005) (lf 1597603)))) (node (node (node (node (lf 1335429) (lf 17046683683) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 4058707078566841466894) (lf 1958123)) (node (node (lf 112710479093893) (lf 17046683715) (lf 112710479093893) (lf 112710479093893)) (lf 105015642742935) (lf 51682885648406) (lf 8389615707)) (node (lf 5838659591) (lf 4228358193) (lf 105181121531399715726983244) (lf 3211529)) (node (lf 125906229469349) (lf 1646665) (lf 486445941139456068) (lf 3219847))) (node (node (node (lf 10000343173) (lf 17047027838) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 5436448841) (lf 1067481769849749676)) (node (node (lf 7674566190327676371080) (lf 14227955796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685107379) (lf 999917878962077846) (lf 68727664902236)) (node (lf 120409073885339) (lf 46734412161093) (lf 69825364451415) (lf 3326245)) (node (lf 100617059360903) (lf 119310502109321) (lf 1062977070777794724) (lf 136349106503696))) (node (node (node (lf 4765048839) (lf 1597622) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 1008921229322191048) (lf 1144045712696983726)) (node (node (lf 12013756563) (lf 15772418144) (lf 12013756563) (lf 12013756563)) (lf 8389107765) (lf 1117015867454570696) (lf 69827176415294)) (node (lf 846764701413228684) (lf 125908377247941) (lf 1144037465621479630) (lf 3227973)) (node (lf 8560081976655523119240) (lf 1794253) (lf 1071983720075411622) (lf 15771861020))) (node (node (node (lf 4899020805) (lf 14362001475) (lf 4899020805) (lf 4899020805)) (lf 29140413874196) (lf 1744981) (lf 811091)) (node (node (lf 83418980840616371454885892) (lf 16644923512) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1135011022429913260) (lf 53332555817045) (lf 141304358969569)) (node (lf 303139) (lf 98530627489893313900199942) (lf 141302345441441) (lf 3244381)) (node (lf 3288703013) (lf 14027432133) (lf 136904835915945) (lf 14228414548)))) (node (node (node (node (lf 1597575) (lf 1376323) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 14027448463) (lf 8389501029)) (node (node (lf 96216999387271) (lf 123158724870216) (lf 96216999387271) (lf 96216999387271)) (lf 16711606441) (lf 119311441748167) (lf 114248139091603012690067514)) (node (lf 100065692762246) (lf 507952) (lf 105181121517887267174711324) (lf 3178765)) (node (lf 125906229436549) (lf 44535120437257) (lf 486445941139210276) (lf 11275468816))) (node (node (node (lf 13221601413) (lf 109963242962996) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715618958) (lf 6510223433) (lf 7449927759)) (node (node (lf 7674638256168252833928) (lf 139652204838996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16845889723) (lf 136903762043093) (lf 141304224768237)) (node (lf 119859250946194) (lf 55530236715013) (lf 6376054863) (lf 3326247)) (node (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 468430992672604198) (lf 11275567132))) (node (node (node (lf 13355786375) (lf 15033876576) (lf 13355786375) (lf 13355786375)) (lf 12282405043) (lf 5839167571) (lf 7449976881)) (node (node (lf 1946329107) (lf 126459138850916) (lf 1946329107) (lf 1946329107)) (lf 68723570810925) (lf 6241869907) (lf 141304358887615)) (node (lf 4228046863) (lf 7822338331541218279556) (lf 53332622934096) (lf 3227975)) (node (lf 876603) (lf 1794243) (lf 57731273498697) (lf 1376291))) (node (node (node (lf 110512261111943) (lf 15301640259) (lf 110512261111943) (lf 110512261111943)) (lf 12685058213) (lf 46734747664404) (lf 2056419)) (node (node (lf 99516339626117) (lf 17047576702) (lf 99516339626117) (lf 99516339626117)) (lf 1564735) (lf 51133398294557) (lf 141304291852512)) (node (lf 1351843) (lf 127007486189767) (lf 1153045214564843680) (lf 3318163)) (node (lf 4094009381) (lf 13758931085) (lf 128108474212521) (lf 15033720928)))) (node (node (node (node (lf 1089541) (lf 14362673238) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 16040845519) (lf 8389500973)) (node (node (lf 1187857) (lf 15772221512) (lf 1187857) (lf 1187857)) (lf 16644489384) (lf 119311441649815) (lf 17114816731)) (node (lf 180244) (lf 581699) (lf 69825498701915) (lf 3293455)) (node (lf 8412526037914533249156) (lf 468418346611146760) (lf 130307766132933) (lf 109960827043856))) (node (node (node (lf 7231862348606289805445) (lf 125356405981236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719377) (lf 101553310987325458780586000) (lf 7449731119)) (node (node (lf 3025491222364862709779) (lf 14362173526) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1548349) (lf 123709622493385) (lf 1153060609606910140)) (node (lf 414364153013288980) (lf 97926681079912863791333380) (lf 123710025195735) (lf 3260715)) (node (lf 11342766217) (lf 647245) (lf 128108608413863) (lf 13087506460))) (node (node (node (lf 11208417415) (lf 1925302) (lf 11208417415) (lf 11208417415)) (lf 12282388627) (lf 5839151123) (lf 7047094321)) (node (node (lf 1946329093) (lf 138553766936676) (lf 1946329093) (lf 1946329093)) (lf 103916399665309) (lf 8255168603) (lf 140203773386943)) (node (lf 51681207468054) (lf 47834058006599) (lf 123710025179345) (lf 3195211)) (node (lf 1532077) (lf 5436448837) (lf 8121032805) (lf 1490979))) (node (node (node (lf 110512261177481) (lf 876611) (lf 110512261177481) (lf 110512261177481)) (lf 12819292339) (lf 118761551708356) (lf 1859763)) (node (lf 810733704834072708) (lf 8523341871) (lf 53332555767837) (lf 3195139)) (node (lf 1351717) (lf 127007083520135) (lf 6913040483) (lf 3260781)) (node (lf 12685025453) (lf 5436465223) (lf 1117020816129196200) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x123234bc60b0d2d 0x148c24648ff86c6 0x176442d490186d2 0xa44251854c9207) (w 0x47a482c68109ca 0x1a34367490781d2 0x242e22b848e9213 0x2436357866b08e5)) (q (w 0xeda487c66b0d9d 0x149c24949118be2 0x2456074826c9227 0x61a48bc54b0951) (w 0x2437d86fd0e4e 0x246e33f85c89233 0x1b8248ec6350d99 0x30c098491f8cf2))) (q (q (w 0xac409b41418282 0x48a490c14d02a6 0x19cc247492380e2 0xec079801c924b) (w 0x1202493c47f0902 0x1af2494c6bd0cf2 0x115c23a492b8d32 0x24be34686b2925b)) (q (w 0x24c62a18375095d 0x9b2499c34b0905 0x24d633982cd01c2 0x24aa489c10d1225) (w 0x15fc2d949378dd6 0x1dfe3c3877e9273 0x123249dc6990d81 0xb9c360493d88ae)))) (q (q (q (w 0x1a2249fc6ed0d32 0x176433249418dd6 0x251633785929287 0x172a4a3c5f70b4d) (w 0x252e1bd89498356 0x12b24a6c37b0b95 0x1a34365494f86f6 0x254e33586ca92a3)) (q (w 0xd0c23f4955891a 0x256622b847692af 0x1afa4adc68d0d99 0x236c0f5495d8d32) (w 0x6260bb8189031e 0xaf24afc6ed1275 0xd0c24349618d3a 0x259617b831692c7))) (q (q (w 0x259e45186eb1149 0xf243a087770ec9 0x3d400e496983b2 0x1024206895492d7) (w 0x25561be801c8813 0x1d0e0ec870b0e85 0x1924b6c4610901 0xba436040658352)) (q (w 0x25c631a86d092df 0x25ce1dc83ef0775 0x724bac1fd03d5 0x121a444c8091112) (w 0x17324bbc34301e6 0xc1c0f549798356 0x2556193895492f7 0x13b24bec6930d9d))))) (q (q (q (q (w 0x19cc23b497f8d36 0x1d063a081d89303 0x4b6235812d09d9 0x123a4c1c66d04dd) (w 0x14b42ad4985921e 0xe041bb8894930f 0x214414b881a9313 0x25ae07e896a9317)) (q (w 0x21524c6c6170d69 0xf6a4c7c81f0356 0x25ac240846312c6 0xd0c07c84869323) (w 0x118c23283db003a 0x6ac40f4993924e 0x265e167892e932b 0x20724ccc2470631))) (q (q (w 0xd242d5499b8356 0x267e3518682933b 0x264626181791321 0x156a4d0c67304d9) (w 0xb3c35949a3886e 0xe242308926934b 0x269e0318179064e 0xc5a4d4c32d0731)) (q (w 0x1a6437049ab8602 0x26be3c58700935b 0x18c24d8c0090e7a 0x26ce2d385ab0412) (w 0x26d617082e703d5 0xf2400489af0ec1 0x26de3c58760935f 0x12324dcc6690b21)))) (q (q (q (w 0xccc23949bb8a4a 0x26fe22b89ba937b 0x16a24e0c6270b4d 0x1a7434149c38c4e) (w 0xbac0f549c584c2 0x8b404e49c785c6 0xc0429686ce9393 0x1c2638587089397)) (q (w 0x1a0a385c25b01a5 0x77c37a82630d3e 0x119c1ab800d0c62 0x273614c83db1366) (w 0x11cc4e7c66f0b1d 0x274e30a86ae93a3 0x1a8c4eac25d0d05 0xa0414d46a388ce))) (q (q (w 0x1a3435749d784e6 0x276e34d868293b3 0x277627f80eb08e9 0x1a741ed862d03d5) (w 0x271c36286c10d36 0x278627e855893bf 0x185c42c49e38a36 0x279e167826c93cb)) (q (w 0x20c24f4c4370ab9 0x6d414c84fd134a 0x1b84373868b0456 0x1714031817913c6) (w 0x27ae28d855893c7 0x278c27e82850dce 0xa1418549e38b8a 0x1b8437386a10456)))))) (q (q (q (q (q (w 0x1a2426183890832 0x27b60318327114e 0x1b9c4f7c49b0d11 0x27be4f786e093e3) (w 0x8ac142830b056e 0x1a224f6c9ed13e2 0xb3c18949f3896e 0x214a4fbc83113eb)) (q (w 0x1a7c2a649f99336 0x27ee37386e30832 0x1a0c20c84e50a99 0xc2c15b82b50dc2) (w 0x12244fd822b050a 0x17142df855313da 0x7aa15ac9e30b86 0xb3c18c49e38d42))) (q (q (w 0x2074261881a93db 0x27f630f86b093f7 0x263c29289a313f5 0x27ee41785bf0d12) (w 0x14944ffc9a310a1 0x280e26188529403 0x27ec0d588651402 0x27ee2df8689131e)) (q (w 0x16fc4fd89f313f1 0x41409149f9856a 0x281621e855a93f7 0x1ee2503c09d0169) (w 0x10942ae4a0981c6 0x283630b89d89417 0x283e27e82991096 0x1a340dc89d30b51)))) (q (q (q (w 0x170c2df884b107e 0x2192507ca0f09fa 0x283c0d584fd132e 0x1c040044a0f8532) (w 0x283c41747018e06 0x11d2381c9f9056a 0x1c0a508c26f0ce6 0x1c0e4fc84fd132e)) (q (w 0x7435284eb01a5 0x9cc13d81970d06 0x20c4139c1e503c6 0x284e3538179036a) (w 0x1aba50ac2951025 0x28344174a178c2e 0x1a9250cc4fd1046 0x21140cc83cf03be))) (q (q (w 0xa0414a83570d06 0x16a42d38a13007a 0x5e434686af0c2a 0xcb44864a138d4e) (w 0x286e2d485ab0c2a 0x212c14a81b504e6 0x11bc35381791426 0x132424b849f09fa)) (q (w 0x170c2a983270d12 0x1c0c50c838f08de 0x16fc15a89f9141e 0x244c41d427380c6) (w 0x28661ae883706f6 0x279250ec6171131 0x1c0c1398a19052a 0x27e427e868d0d5e))))) (q (q (q (q (w 0x286614a886484e7 0x1c0c1398a1f9096 0x274c2d34273856a 0x11bc2a984c90746) (w 0x284a4e9c68d09fa 0x274c1bd849f092e 0x1c0c3448273105e 0x27e423784fd141e)) (q (w 0x16fc0318327056a 0x119c4cf42738b86 0x20dc199883e856b 0x1c0e082811e893f) (w 0x274e42c833310a1 0x1aba4fcc2951029 0x63c40a4a0f87ce 0x288606a84789427))) (q (q (w 0x762511c1a703d5 0x27a440d49b19362 0x289e336826c944b 0x26964d282cf01d2) (w 0x9843414a299026 0x2692516c6a11457 0x27a441b4a2f89fa 0x28ce21b83989463)) (q (w 0x1ba239ec73d03b1 0x6ac4284a3585ee 0x6ac4324a379036 0x19a42c74a39905e) (w 0x1d863b083c89477 0x28f617282df03d5 0x11cc51fc66b0d65 0x289627e8a249483)))) (q (q (q (w 0x28bc518837b0532 0x11e2518c37b09fa 0x29161998a4381d2 0xe62523c8df1092) (w 0x2382524c3330bc2 0x259a525c8df0dd6 0x1a644f74a4d93d2 0x293e45288a313df)) (q (w 0x6d414c89ef148d 0x5e44f882850456 0x3a450f4a4780c6 0x291c470833308f2) (w 0x20ba523ca4d149e 0x23dc3ea89df034e 0x13fc0bc832711fa 0x29460ef830a949b))) (q (q (w 0x237c529c4371491 0xd745278a4d13de 0xe041bd85c50b7e 0x3a414c884a949b) (w 0x259c1ae8a52949f 0x16fc5238a4d1496 0x16a24b3c37b0b8a 0x6e41ed81eb0c56)) (q (w 0x1b840da869f0d42 0x27c424d822b050a 0x18c0bc83270d12 0x16ac1fa89cc948f) (w 0x6ac0bc81b90b52 0x23cc47e8a47105a 0x17142df8553064e 0x27361c0837b0b86))))))) (q (q (q (q (q (q (w 0x7ac525c4691389 0x29360c8818d003a 0x1f5452ac4ff08f1 0xdc34182b902a2) (w 0xf6c1ab84670076 0x189c1968a4f03d6 0x16ac35d86b70c52 0x20bc0d38a4d0b52)) (q (w 0x5e419386eb11ee 0xdec2e185bf00c6 0x11bc4b389cd0702 0x3a41968a54949b) (w 0x277c42585ab0faa 0x5e40d382990372 0x29344f7882f11ee 0x16fc1938967139a))) (q (q (w 0xe0423785c30b8a 0x9dc102819892cf 0x27362d3803d0d8a 0x27324ebc1b913ad) (w 0x178433349cd8c4e 0x2c43cb8247087a 0x208c11682230062 0xfe41f881eb033a)) (q (w 0x184c0bc86150c5a 0x8140cd42238d3a 0x88c362819b84ee 0x1a6c30983db139a) (w 0x5e419389d70d06 0x125c0dc881b0372 0xdec2e185bf0d12 0x260413742238702)))) (q (q (q (w 0x1a0c34589ca845b 0x275c51889670b86 0x273607187c09397 0xf42d3819b0d85) (w 0x272c33c8469003a 0x16fc0318179064e 0x208a0cdc1b90b86 0xf6c313881b14a6)) (q (w 0x183435b868308ce 0xc9c0dc89d70336 0xe041bd85c306ba 0xc4041419b8446) (w 0x272e074826e8447 0x98a4ebc0e91411 0x294c42c4a09819e 0x2740584a4d90a2))) (q (q (w 0xdec1ae8a4c949f 0x10dc21e879e949b 0x113c04e80b1130e 0x16ac4e18357006e) (w 0xc9c0de81bf149a 0x11bc2e180630aa6 0x6ac0cd838106f6 0x28c44b385bf034e)) (q (w 0x293621b89868337 0x1e5a4b3ca3112ce 0x18a42d44a5780e2 0x296e196847694b3) (w 0x66c1bd89671035 0x259e33686ce8337 0x2252ec4fb08e5 0x20b237dc6fd0df6))))) (q (q (q (q (w 0x66c37ec8630356 0x13fc23a419b9462 0x297e27f85589463 0x298627e80e91259) (w 0x16a2531c1050925 0x284e30a89e51426 0x6d411589eb0dd1 0x284c357868b0532)) (q (w 0x16fc03181791062 0x284e27e85c30b8a 0x28524f1c61313c5 0x26ec50f8a130356) (w 0x272a509c45706ba 0x284a50ac16f02e6 0x66c4ca8a1394c2 0x1bf40cd8a1310aa))) (q (q (w 0x26560d5882e8dfb 0x115c4dd86eb1471 0x47a509c98f06ba 0x284c37e4a1f81aa) (w 0x1a643714a138336 0x1eec4ee883094cb 0x8ac0da89df0532 0x26ec43286990dc6)) (q (w 0xc9c42a885f08ae 0x1714031817906ba 0x284c34484c906ee 0x11bc0cd85bf0dfa) (w 0x26fc41749dd8aa6 0xa14532835d103e 0x284c2e289dd0356 0x12420cdc19b0dfa)))) (q (q (q (w 0x13fc3dd46fd88ae 0x229c2618388937f 0x6c440a49dd864e 0x130c40e49df834e) (w 0x206a509c3270712 0x284c1bb8a679346 0x1224344819b0a4a 0x299441785bf00c6)) (q (w 0x5e44ef81b5050a 0x26ea509c5c500c6 0x28044324a6988aa 0xc9c1c48419135a) (w 0x284c0d58a030912 0x1a240cd85c500c6 0x130c4534a018b7e 0x66c4294a0386f6))) (q (q (w 0x231a535c1ab1427 0x106421b89ad130e 0x29ac25b89dd112a 0x280450185c500c6) (w 0x27762df819b0d12 0x277440e84b7103d 0x16fc344819b1402 0x66c4cd8a1293bb)) (q (w 0x130c0d58a668337 0x299a4cdc19b0a5a 0xf6a500c1ab0a5a 0x29a4341869b12ae) (w 0x207c1ae83271052 0xa04500837b06ee 0x66c2e181ab1336 0x20c449a89ba9337)))))) (q (q (q (q (q (w 0x264c4c7835d0f76 0xc9c1bd837710be 0x14b44ff806302f2 0x27fa4c7c99b0336) (w 0x14b44cd898f0986 0x1bac432498f8336 0x263c4ca89dd131e 0x26424c7c9dd0dd6)) (q (w 0x1bac50c499186ee 0x18c19389909337 0x280625b896c9323 0x156a501c3270712) (w 0xe0440f8a138a4a 0x264440d8a03086e 0x5e4031896b1052 0x263c4cd8299064e))) (q (q (w 0x27e24b5c9dd0336 0xd542d5498f8532 0x83415982f29323 0x277607281249337) (w 0x156a501c68b1469 0x249c3db4a198a36 0x299e1ae8912924f 0x130c4c94a6990aa)) (q (w 0x18c0bc83270712 0x29ae33686b29327 0xe045344a6d84da 0x29be127826c94d3) (w 0x29c6231869f0d06 0x29ac4f3c0e113cd 0x29ce167850514d7 0x264c1bd84b7134d)))) (q (q (q (w 0x29a453987bb1327 0x66c4b5886310be 0x29a606c811e934f 0x121a53ac5050f6d) (w 0x25ac4164a7786aa 0x156253cc9a70356 0x146c309899314ea 0xa2414084ab0d06)) (q (w 0x170c1c084b708c2 0x29e44d381ab0336 0x5e4193892694eb 0x6ac33c868700c6) (w 0x207a493c19b134e 0xbdc1894a7b9226 0x154c37a86e914fb 0x2a0606a848494ff))) (q (q (w 0x2a0e40f8525105d 0x1714359868b14fd 0x29e4167841912d6 0x119412f8682950b) (w 0x14144938a7e950f 0x171453c82cf150a 0x263c409841912d6 0x269e4d38830924f)) (q (w 0x249e4c789270356 0x29fe43182971059 0x9ce4b5892704e6 0x27a2493c2971025) (w 0x264c3dc88490a0a 0xe244c58a75108a 0x9cc4c7896b064e 0x269a53ac0630336))))) (q (q (q (q (w 0x263c40949a7931e 0x269c544c297150b 0xf6c5388a829517 0x19c21283bd0686) (w 0x1414092855d0ab2 0xdec2e1832701c2 0x9cc16789a7052e 0x66c2df8a750986)) (q (w 0xa5c4c987b71516 0x20a40cd8273134e 0x21220cdc9a7052e 0x25ac4c7819b14f2) (w 0xb64075826c8337 0x25ae23084aa84e7 0xaee15d82b90d05 0x263e30f82d70d61))) (q (q (w 0x1ba24c9c2b105dd 0x78c35081b5060e 0x77c17a49a782f2 0x131441042f185e2) (w 0x1b9c20c86890712 0x6d411582f593e2 0x27c6031832702f2 0x106437382f713ed)) (q (w 0xc9c42b84c50712 0x18c34c88630d12 0x29c612389ec93ef 0xe2453ac4c50d11) (w 0xa644fb86e10832 0x17142df819b13e2 0x66c42b8063064e 0x29e62a2885693ef)))) (q (q (q (w 0x185c541c2cf0d61 0x12ec41e88d31192 0x184c3458a470d12 0xe044f78a790dc2) (w 0x16fc4f8829913ee 0x170e0cd85c50b86 0x170c0d5828505e9 0x17142df8063064e)) (q (w 0x265443282f58336 0xfd42d442f585ea 0xcb424345c38b56 0x27be2088572932b) (w 0x215a4f8c2d50631 0x28e437788210356 0x1b3a17ac19b05ea 0x1aca4fbc5390602))) (q (q (w 0x19c42c84a398a16 0x6400a8118948f 0xd8c29c849294f3 0x2a3633785b29517) (w 0x38c3dd4a8f8922 0x2a4e21d839c9523 0x11d254ac6350d95 0x77c1864a978a16)) (q (w 0x160c2e54a9983b6 0x46254ec5e71537 0x54a54fc00d0016 0x191c0f54aa18116) (w 0x2a9615682f29547 0x2a9e233853f0951 0x44c554c4690959 0x2ab608988889557)))))))) (q (q (q (q (q (q (q (w 0x1d32557c57f0b69 0x106c329474d8f1e 0x2ace2c185c89563 0x16ca55ac635155d) (w 0x111c2bd4ab78cd2 0x2aee29f85749573 0x173a55ec6170d61 0x185c2cb4abf86ba)) (q (w 0x2b0e1cb85969583 0x25aa562c3630925 0x2041dd4ac78966 0xa3c02f81b48103) (w 0x18d4456428f8456 0x89611289749593 0x16aa4bac0570b95 0x10ec1cf4acb8066))) (q (q (w 0x2b3e1f8857a959b 0x12ba384c7090011 0xd8c2dc4ad18a8a 0x25ee184897a95a7) (w 0x12aa56ac37f0775 0x18d43314ad78a8a 0xbdc31986e895b3 0x2b7621d866695b7)) (q (w 0x27da56fc57f0b6d 0x7f412649f78d1a 0x2b8e0758a9695c3 0x1eea572c59f0d79) (w 0x1d3a573c86305aa 0x26de19f83c9136e 0x672574c6170c3a 0x2722575c035040e)))) (q (q (q (w 0x5e414749c980b6 0x2bae0bb8aea851f 0x1a92131c17b04c5 0x183c32646a58c26) (w 0xe36193838c8c9b 0x193a328c60f0ca1 0xc9c1c5464f8c1e 0x161619585848717)) (q (w 0x11b21c4c3270711 0xc941ad446d8652 0xd5e192835686b7 0x24c21acc32506b1) (w 0x5e40da49318972 0x6de0bc81b6836b 0x18ba329c60f0ca5 0x1834318462f8c1a))) (q (q (w 0x6760bb819c8c63 0x67a0ccc1770331 0x5dc0d0419f82ee 0xae615c8a088343) (w 0x8924cdc6b91335 0x183c558422582ee 0x189630286249413 0x9520d2c1710349)) (q (w 0xc741a0425582e6 0xcfe18e833e8683 0xdca1b7c31f06dd 0xc7c1b84373863e) (w 0x6160b7818486e3 0x190a19ec31d0679 0x18242c046438c0e 0x61e0b781868b03))))) (q (q (q (q (w 0x2ad2545c10d1515 0x14d42044ab18ba6 0x2ad63028ae88813 0x2248cc16f1231) (w 0x1bfc00447078e0e 0x2638280088dff 0x762382c73903b1 0x1cfc0ec47398e76)) (q (w 0x9563a2825483b3 0xf2239dc75d0791 0x1d8c1e4473f8ebe 0x1d763b283c88e8b) (w 0x16021e4c7670791 0x1e4434b45818ef6 0x1c6e3c6871a8d2f 0x1cea382c78d0e09))) (q (q (w 0x1e3c394473b8f1a 0x1d7e3c7876c8e53 0x1ce237fc78f0dfd 0x1e3c39f47398f1e) (w 0x1c463c587108e7f 0x1cca395c78b0e55 0x1e2c3a747338f16 0x1d5e3c587568e9f)) (q (w 0x222c0c78b0b01 0x1e1c0ec40098f0e 0x1d163c3874483b3 0x1c62389c7770e25) (w 0x1ddc38f47198eee 0x1c963bb87248e3f 0x1d623a8c7770ea1 0x1ddc3b947598eee)))) (q (q (q (w 0x1c1e3bb87068ec7 0x1c823aec7770eb9 0x1d2439747218e92 0x1cde3a487368e5f) (w 0x7238ac7490e29 0xf4400e4749910a 0xca6194801c87a3 0x72192c3250039)) (q (w 0x220c00e47658fc6 0xc6e18d801c8ecf 0x72193c3270039 0xf3400e432b8656) (w 0xf5e1eb801c879b 0x723b6c8190039 0x21a400e477390f2 0x1dee436801c8eef))) (q (q (w 0x723c3c88d0039 0x21c400e478b9122 0x1e3e427801c8f1b 0x723c8c87d0039) (w 0x20d400e47e390ea 0x1e763ce801c9033 0xf6a00ec7bf0039 0x1f9c1ed401b8036)) (q (w 0x4600883da8f7f 0x1efa00bc01707b5 0x20143a443db900a 0x16160be85848e93) (w 0x1d9215cc17b0571 0x200c3b3476582da 0xc6e3f2831a8ecf 0x1602195c17d0655)))))) (q (q (q (q (q (w 0x1f643b6458182ea 0x1dce3fd87728edb 0x1dea3bbc7eb0eed 0x20343c3477b8fde) (w 0x1e2e408878a8f0f 0x1e3a3c6c7f30f19 0x1ffc3c8478f8fc2 0x1efe3fb87e28f23)) (q (w 0x1e723f1c7dd1031 0x1ed400e47958f2a 0x1e7618e8ab4803b 0x16b23f3c67104dd) (w 0x206635a88058c2a 0x121c232834b0651 0x9444d848358902 0x6c444484f84a6))) (q (q (w 0x21a64778011002e 0x18bc436c20d0d81 0x121c1fa867910e3 0xc4a43ac9290902) (w 0x21f616688798602 0x220e41b83631081 0x26b437282330615 0xd9438048858d32)) (q (w 0x2236247849308be 0x224629b85310eb9 0x21924d8c6351081 0x91c18b4ab58602) (w 0x2bb62ef883e95d3 0x2382577c5df10b1 0x2262578c8a50bc6 0x2142579c5df0bca)))) (q (q (q (w 0x237a57ac8590bc6 0x177c4554af78bbe 0xb3c16a87b895f3 0x21c643886bc95f7) (w 0x1a6457ec47f07ea 0x179456e4aff9256 0x2c060d585c895bb 0xcf2581c32d0909)) (q (w 0x19a43574b058e96 0x11644d74b078b22 0x38c23c49af88b6 0x2c2e21b839e9613) (w 0x12c2584c4ff1611 0x26041364b0d8a36 0x2c4634c86e4961f 0x25f2589c067016d))) (q (q (w 0x10c41e44b158a3e 0x18643304b178856 0x2c6e33c84ac9633 0x1b8258ec5210ab1) (w 0x189258fc6330a36 0x11d23c0c75d0f02 0x147c2ac4b2188b2 0x2c72592c4ef1647)) (q (w 0x41c08f4b2789de 0x21a2595c0db1653 0x186c3314b2d8a92 0x7643a34b2f8c66) (w 0x2439142dd85ba 0x1d1e2798b228e47 0x245a591c51b0d9d 0x35c3834b3186ea))))) (q (q (q (q (w 0x2cd631a85b29667 0x5c3c54b378afe 0x2da59cc8f70022 0x198259dc08900f6) (w 0x10c42ae4b3d8c2a 0x2d060858122967f 0x2d0e30286070cc1 0x5bc0ba85910ff1)) (q (w 0x2d1e2058660968b 0x1e2a5a4c6350cc1 0x185c2c74b4b822a 0xc8c43b888b169b) (w 0x13f42ae4877863a 0x182c35888f0969f 0x13f45834b518c0a 0x3542404b538c2e))) (q (q (w 0xfdc01b835896ab 0x2d5e07d8153090a 0x12025acc60b0d5d 0x2d7607d8b5b896a) (w 0x2ab25afc6910d65 0x86c3664aad822a 0xc742394b61842e 0x86c3684b638642)) (q (w 0x95c14f4b65842e 0xdec2544b6784fa 0xcf4384875296d3 0x12aa5b5c31d0056) (w 0x16425b6c461096a 0x19c42db4b6f8c12 0x2d663028b5896e3 0x27425b9c1f10d69)))) (q (q (q (w 0x2d7a5bac6210672 0x28ec3574b5f858a 0x3ba5bbc62107be 0x1342db40ef8e46) (w 0x86c10a8aae8e47 0x2dee2bf859096f3 0x11d423c8339135d 0x102c2d94b7d96c6)) (q (w 0x12c3914b7f880a 0x2e061ef833c8e47 0x1d825c1c57f0b1d 0x35c28b4b85884e) (w 0x1d14380877101b6 0x11845ad4b878ec2 0x9f433d86c096b7 0x182c30386ca9713))) (q (q (w 0xbec34a86ce9717 0x2e3e2388b6a971b 0x2e4610b821902c5 0x145a5c9c3e90b1d) (w 0xdec2e34b958ede 0x2e662bf8722972f 0x5825cdc4610909 0xafc18941618552)) (q (w 0x1b045cfc2f7173b 0x156c20186ca9743 0x18145b74ba38a52 0x188c0f886b096df) (w 0x2e9e17d8312974b 0x1ac25aec46116b9 0x109c1ce4a3b9476 0x2eae05d80ee9753))))))) (q (q (q (q (q (q (w 0x165a5d6c03d0649 0xbe41894baf8d5a 0x56a5d9c2c51763 0xe7a10cc2170432) (w 0x26e45d24bb58872 0x5c3b94ba58c46 0x2dca5dbc0110036 0xf7c2394b7383ea)) (q (w 0x2eee37c86e49773 0x2ef623084b5129d 0x2efe23080fb0909 0x165a5d6c1771759) (w 0xf8c4e84bc182fe 0xbf418b4bc387be 0x1814304858e978b 0x2f2634a86cc978f))) (q (q (w 0x24325e5c01b064d 0x12c25e6c3df07c6 0x2e9a147c6e9051e 0xbfc18b4ba7858a) (w 0x4400b878c979f 0x1ba25e8c8c10036 0x2ab42554bd38cee 0xdf408a84ac955b)) (q (w 0x2f5e23084b097ab 0x1b0a5ecc45908e5 0xcdc1cd4bdb8d3a 0x12d42308b6897bb) (w 0x2f7e1bd83ba96d3 0x15625f0c4010ab1 0x441ac4be38a5a 0x14a428f875c97cb)))) (q (q (q (w 0x23dc00d8b3897cf 0x2fa6375895c9673 0x1ba25f5c6170ccd 0x10cc2ae4bed8836) (w 0x2fc6282855897df 0x183c30986e111ed 0x2fd61ae84b097e7 0x19f42e54bf7820a)) (q (w 0x13f44314bf98962 0x13f430b89d097f7 0x3ec07e801c97fb 0xdd41be8bca97ff) (w 0x300658b855c9797 0xdec5b486d50b99 0x301607a83269807 0x301e22483470779))) (q (q (w 0xc62604c68f0d5d 0x3d45ff4c0b85a6 0x5ec4ed83da97ff 0x6d2606c32b064e) (w 0x303e2e585c7045e 0xeea603c07b180d 0x18442c24c118826 0xeec01983b28b0b)) (q (w 0x30561ad83b29827 0x194260bc0f50905 0x2c444d68c198466 0x3076346891c9837) (w 0x307e1be8115095d 0x54a610c4690651 0xc043684c23811a 0x9f2613c52d184b))))) (q (q (q (q (w 0x194a575caeb0d02 0x1c45da4c29882a 0xe64202855a976b 0x30b614988589857) (w 0x30aa617c72f0309 0x1ac0914c2b884e 0x8ee11d8bc49863 0x163a619cb79062d)) (q (w 0x21aa61ac3310c42 0x1cac0c24c3796c6 0x30ee1fa83589873 0xe7c1cc806b06e5) (w 0x2dfe5bf855a987b 0x243261fc04f06dd 0x1aca310c6210672 0x2f842ae4c418d1e))) (q (q (w 0x310e03381ce97c3 0x2dfc20183ff0b65 0x31161ae839896ff 0x156a120c2410631) (w 0x15242544c478a56 0x312e0fc81849893 0x313619d80e708f1 0x171c17ac2f50b91)) (q (w 0x106c1c54c4f8d8e 0x129c1c44c518b76 0x4da629c0610832 0x19ac47f4c558192) (w 0x316631a895098af 0x28ea62dc59f10e1 0xccc1cd4c5d8c2e 0x318602b838a98bf)))) (q (q (q (w 0x31724bac05512e9 0xb3c4c64c63859e 0x319e30a858e98cb 0x6da634c5df1045) (w 0x31ae031822f0b8a 0x1562636c0570ed9 0x10f42ae4c6f8a4e 0x12ac20c838a98e3)) (q (w 0x31d623484ad18e7 0x31de31b83610b65 0xc0463cc52d12e1 0x2c9c3978b1698f7) (w 0x31f619d81850aba 0x31fe40d85dd1049 0x320637d874b067d 0x1b0a641c5d91049))) (q (q (w 0x66c2e44c858c52 0x149c2ad4c878b8e 0x179c2c185a69913 0x323623084ac9917) (w 0x206a647c0f10ed9 0x3d43b64c91897a 0x6cc54e4c9381fa 0x325e11c8662992b)) (q (w 0x32662f38583190d 0x1c2264dc63b0d95 0xf244468109021e 0x10242074c9d8ec2) (w 0x11fa204c63b06be 0xccc2c9440f88c2 0x12fc1a4847e993f 0x328e259896c9943)))))) (q (q (q (q (q (w 0x2a4a566c0711599 0x32963cb8a9380e2 0x1642653c1151919 0x323a654c57f0ba6) (w 0x14742ac4c8f81ee 0x14044f44cab89e2 0xb4c5b98318995b 0x135426e847496e7)) (q (w 0x18cc17b895a89bb 0x32c60748476995f 0x1a0a659c31d0642 0xec2404cb58b06) (w 0x38408f4cb788fe 0x3e41a584869973 0xc7c2f28a329977 0x32cc4354cbd863a))) (q (q (w 0x19141bb85c6997f 0xc8418f89ba9983 0x27be2a189ee9987 0x33162a184410ae5) (w 0x331e190831f0921 0x1212664c2090331 0xd242414ccb8b4a 0x333e1bd83b8999b)) (q (w 0x15e260acc131829 0x10642564cd1888a 0x12dc2554cd38956 0x2c8e59184aa99ab) (w 0x1a2266bc6eb1621 0xb3c1354cd98bda 0xdec2f6897299b7 0x33762f3868892e7)))) (q (q (q (w 0x337e25480610955 0x337a670c3f50c5d 0x16aa671c461096e 0x17c2564ce586ae) (w 0x33a6315819899cf 0x24a4243859f0d11 0x1b8460c86e499d7 0x33be1a485a699db)) (q (w 0x1184678c4b512ad 0x33d61c184b099e7 0x172a67bc1c704f9 0x33e61bf8583035a) (w 0x337a67dc6150d85 0x2b3c3624cfd8cf2 0x33fe06a8958959f 0x1202680c349090d))) (q (q (w 0x83c3184d0388ca 0x341e2328ccc9a0b 0x25fa684c5830b55 0xc7c1cd4d0b8a7e) (w 0x1a7c2764d0d863a 0x19e435e4d0f8a82 0xfbc1f88d1188fe 0x27f616989fc9a27)) (q (w 0x3456123843b0cc9 0x337a68bc20d0c61 0x176c2d94d1988ce 0x346e31a8323063e) (w 0x347619088ff10cd 0x219a68fc51b0da1 0x5fc2d74d1b9a36 0x348e1c584a89a43))))) (q (q (q (q (w 0xc8c18e85d50b1d 0x349e1a4840e9a4b 0x169a694c4670955 0x34ae33e85ab1992) (w 0x24aa696c6150ccd 0x15143704d2f8dda 0xc8c18f8b349a63 0x34ce1038198966b)) (q (w 0x124269ac5dd0b65 0xc7c1908d37821a 0x32f44334d3990de 0x34e425984b510e6) (w 0x20cc14988169a73 0x34e4435884d1966 0x34ee174827c9a73 0x5c008801b0ef5))) (q (q (w 0xe1c6104d3d9162 0x532610c4af0956 0x8a43294d3f811a 0xfa426a83c89a83) (w 0x351626086889a87 0x6926a3c03d0331 0x35262d985b7043e 0x31da6a5c5831291)) (q (w 0x271c5ed4c778bb6 0x3b43844bdb83d6 0x13f45204d4d81ba 0x119407a870a9a9f) (w 0x342e2338d0a9aa3 0x354e2208447002d 0x7aa6aac97b14c9 0x1b0435e820d055a)))) (q (q (q (w 0x31413a82629aaf 0x213e427826c84eb 0x123a624c4671891 0x92c0e74d59821a) (w 0x16b26adc0790316 0x17ac6a54d5d8c56 0x357e0fc86b49a97 0x358611a84210ca1)) (q (w 0x357e16b8d5f04d5 0xbbe0ed81e305dd 0x336a6b1c3ff06e1 0x35963ed816f02e6) (w 0x21a6b3c4550ce9 0xc044c243eb87d6 0x52405849858a72 0xd8c2db4149816a))) (q (q (w 0x16d26b4c17502e2 0xa4c3eb4d6b8c6a 0x35be16a83129adb 0x123a4c2c10d1309) (w 0x2aca6b8c6e90a36 0x254c2474ab38362 0x35ce008876492a7 0x4400b801b0ec9)) (q (w 0x35d60ca8a588ecb 0x35de23084b51999 0x26726b6cd6d0fbd 0xafc3614d798cfa) (w 0x199c18c86151af7 0x12c26bec247087a 0x2e5a2e0c6830b82 0xfd41ab4d7f8b06))))))))) (q (q (q (q (q (q (q (q (w 0x1ba433c84b09b03 0x5d40b88d6a9b07 0x172420d83889ad7 0x35a62ee8d689b0b) (w 0x35926c3c6330cc1 0xd242424d659ada 0x362e6c289489b13 0x6b46c6c37f0b95)) (q (w 0x364614b87d69b1f 0x1f6a6c9c3f10b4d 0x18ba6cacd6d142a 0x2cfa6cbc3f9041e) (w 0x5cc1374d9989f6 0x366e6b687db02de 0x9c26c8cd910fbd 0x367e15f8d9d81aa))) (q (q (w 0x15ea6d0c6790909 0xf8428b4da38826 0x369e15f826a9b4b 0x202c0b7817312be) (w 0x203c6b687db1aca 0x177c5a24da9930a 0xddc6b94dab8ff2 0x352c231846506fe)) (q (w 0x17643f487fd1b12 0x352a6b9c8010bca 0x10942ad4a6794ce 0x1ba41db8dad8a36) (w 0xd741a485f700fe 0x16d42db87e90c66 0x1e4c53387fd1ad2 0x18a44bd8d731afa)))) (q (q (q (w 0x1f5c3ef8dab0c4e 0x35415f86c30c2a 0x36a43fa826f04d6 0x5c44c2880f0d32) (w 0x5bc400816d02e6 0x202c6ca87ed02ea 0x1f6c6c888071aca 0xb3413841719ada)) (q (w 0x1d9640087648f27 0x35aa4a5c5831295 0x299e6c888070bb2 0x369a6b4ca150fd9) (w 0x35b43ed816f02e6 0xe0432485c69ad7 0x18a431381eb0eca 0x299c3fe8d6b0d8a))) (q (q (w 0x1a6434e869b101e 0x1fc4400816d0cee 0x35ac360416d82e2 0xcb42ca416d82da) (w 0x3a43f68461090a 0x5d40b78d9b01aa 0x35b43ed81710fe2 0x1fe46b586c50c2a)) (q (w 0x17ac3fc416d82da 0x2e6c19687d70b26 0x366c06a80e90fda 0x5c43f8817502de) (w 0x5b42e88d6d0fb6 0x18542cf8b4482eb 0x1fb44078b9b1256 0x366c0748a6701aa))))) (q (q (q (q (w 0x5c43f88d6d0fb6 0x5d43fe816d0ba2 0x5d6259848082db 0x5b66b2816d1015) (w 0x16566c885e5100d 0x1d960b68d910df1 0x12c437482870fbd 0x198428d835d0c66)) (q (w 0xcb430a855b0732 0x1d9434c8b9b0d86 0x118406a826b057e 0x5c43f88a150fda) (w 0x1f6c0b7817304de 0x1bdc3fa84371ada 0x28543f684b30b2a 0x1f6c6c881710fe2))) (q (q (w 0x35a20b6c16d1ada 0x1fc40b687e9096a 0x5b66b687db02e2 0x3546ca896d0fd9) (w 0x366c0b681710fe2 0x5be28d89a282db 0x5c60b2844d1675 0x34120b9c3230b01)) (q (w 0x118466a458187f2 0x1d9625a8d268b2b 0x2aba3ebc5d515bd 0x17545cc47db8baa) (w 0x1fa625e89728fbf 0x34fa3f6c4b91989 0x18146a147f182ca 0x1fe62f5894a8feb)))) (q (q (q (w 0x2cda3fec4bf1069 0x17545bd48018ba6 0x18862838620900f 0x2bfa405c01318e9) (w 0x18143c0480f8dda 0x20d62ef8b4c8f03 0x302a4a5c1ef1749 0x14d420449738486)) (q (w 0x2856375893a8813 0x2f0a533c50716e9 0xf845bb4adf87c2 0x2cde2838bcc95ff) (w 0x1eba204c4290811 0x22225a2c82b00fe 0x2aa25a6c82b00ee 0x13ec1e44aa98182))) (q (q (w 0x37c5994b7789de 0x19e46654b3382da 0xba436086c51712 0x33842424b7b81f6) (w 0x2e2436286790412 0x2e2607d82e912de 0x2e963628d9702a5 0x32025e1c18304dd)) (q (w 0x1bb44d64bcd82da 0x31d61fa86c49817 0x1242640c44d0af5 0xd8c662c45f0212) (w 0x34161b185b299ab 0x1a0a5dbc8db176d 0x11c0d24d278d32 0x48c05d8b6a9a7f)))))) (q (q (q (q (q (w 0x123a5b5c16d024a 0x147422e8d438212 0xcf43a5873b0df6 0xd8c2484d6582da) (w 0x35ae30c858e9ad3 0x30126b6c66f0662 0xe8c2404c0581fa 0x12c26b9cc05090a)) (q (w 0x13d42394d9188ce 0x5b43848bcd0792 0x14b429388c69b2b 0x369e29389a29b37) (w 0x1a0a6d4c6470b99 0x185c6544dab8da6 0x26e64dc8abc9b5f 0x2a8e2e7860f1545))) (q (q (w 0x26b26d1cda30ae9 0x15142584db18dd6 0x85410f86649b67 0x326e3358c9a9b6b) (w 0x1e026dbc4b308fd 0x36e6330866503ea 0x12ba6ddc2d30d65 0x25a26dec05300ae)) (q (w 0x164c2c883e70c36 0xdec5534dbf82da 0x1a4c29786ca9b83 0x434298848e9b87) (w 0x371e3ad83709b8b 0x5b4297853512d1 0x372e2f183989b93 0x4248ac2511229)))) (q (q (q (w 0x12126e6c44b088a 0x4340914dcf8cfa 0x156c1f085589ba3 0x1bee0b686fa9ba7) (w 0x1bfa004c16d0011 0x5b44d746ff82da 0x1c260b68708935f 0x1c1a380c16d0e01)) (q (w 0x5b43a0470782da 0x1d0e0b687428e83 0x1c1239ec16d0e79 0x5b439c470582da) (w 0x7660b681d88e73 0x2df2446c16d1119 0x5b44b44b7d82da 0xb760b682dc92d3))) (q (q (w 0x2e1a5c7c16d171d 0x5b40774b8782da 0x2eae0b68baa81df 0x213a64ec16d1939) (w 0x5b46a6484f82da 0x3536213896882db 0x375623083491b6d 0x163a6ebc0f30ed9)) (q (w 0x1d143b84dd98662 0x35fa6eecda51bb7 0x1c1c3a04d7f8bd2 0x1c1c39a81a49bbf) (w 0x2ec05e815e9bc3 0x6ac2f585c88177 0x30c2764de38b06 0x1cc37d870c9bcb))))) (q (q (q (q (w 0x1cf439981a49bcf 0x37ae29a86d09bd3 0x1efa6f6c4370cc9 0x233c00d8011002e) (w 0x37be38483c88f7f 0x37c623481130955 0x1f0a6f9c67b0d79 0x37de0748df581c2)) (q (w 0x83e107820d02a5 0x1442511c1791445 0x12ba3b5c73b0ed6 0x2462610cc210716) (w 0x2466135826d0052 0x18ec36584010cc1 0x37ee086811e9bf3 0x37f60ed81e305d9))) (q (q (w 0x172a6ffc18104d5 0x380e0d68e01870e 0x3816291851d0ec1 0x381e28580eb14d9) (w 0x173a704c97b0dd1 0x1b144794e0b8356 0x33ba706c60d09fa 0x383e308860d0bd2)) (q (w 0xdc2708c5eb0b51 0x2fca709c7610eae 0xf561ec83d50a9a 0xf66308860d19dd) (w 0x348a5f9c0e90241 0x25a2677cce308c2 0x3a44ac4e158c3e 0x385e19688b11182)))) (q (q (q (w 0xe621ecc5f707b1 0x11843414e1986c6 0x386e12b86110c26 0x1fd270ec159023d) (w 0x1c246e34e1f8e12 0xa441ae8a629b8f 0x1b0c4794a638b9e 0x388e01d83569c43)) (q (w 0x18442e481ab10bd 0x351c2d34e258c1e 0x30c1934d478b52 0x184c35e4e278076) (w 0x6242d44e298c1a 0x18340f481e511b6 0x183c58041898c22 0x13141c441e58c22))) (q (q (w 0x11846db41e98976 0x36de2308cb69603 0x38ae308860f1c15 0x3882716c239062d) (w 0x183430982bf059e 0x38be0748b0e9c43 0x183c30985450dd1 0x38ce18088f69c63)) (q (w 0x7ec2c84e359c62 0x184c6984e3783ee 0xb3c1884d318c1e 0xb0416587429c73) (w 0x38f616989689c77 0x38fe17b81050521 0x614720c72b0e79 0x1a3c27a86ae9c87))))))) (q (q (q (q (q (q (w 0x1b8a5c0cb811c8b 0x391e307861305ee 0x1e22673c06319cd 0x5fc13547898e86) (w 0x392e31c89689c93 0x393642f82971051 0x3592727c68d0d61 0x90c4b44d65805a)) (q (w 0x352438387349ca3 0x39560bf82709ca7 0x395e30d861912d1 0x11da72cc05d0715) (w 0x93c7244e5b8666 0x164c625858e9c93 0x3976128826a9897 0x2c3a72fc02b1755))) (q (q (w 0x21e2730c0e90666 0x386c42f4e63859e 0xccc27a8bd89ccb 0x39a617b89f49ccf) (w 0x2302735c0e904e1 0xba43614e659cca 0xcc45c9855c9cdb 0xbec5e44e6f885a)) (q (w 0xffc64d848c9ce3 0x18343098e6c9ce7 0x39d625f84869cdb 0x211273bc44d0ae5) (w 0x2c5a3e7c7cf1cda 0x4344854e6d8e86 0x1a3c26a86ae9cf3 0x156c2788b169cf7)))) (q (q (q (w 0x43c3844e7d8ab2 0xb1c3584e7f8212 0xd747154e818d22 0x2a54741c48d11ca) (w 0x3a16414869308ba 0x227c47285f103c9 0x3a1e1f1842f15b2 0x239430c8de311b5)) (q (w 0x7ec31a863b12d2 0x180c30786670cca 0x1f3a744c8291102 0x25a23e7c2cb05a2) (w 0x3a2473987cf1d0e 0x22043018e850632 0x217c17d82ff1052 0x17640f288e48f9f))) (q (q (w 0x217c3e78e738ba2 0x1f3e4148e4d11de 0x23dc723c6ed1c8d 0x3a0a3e7c8cf0f9e) (w 0x1b44487885f0c6a 0x34bc47b4e879052 0x233c30687cf1d0e 0xbdc71a47cf91e6)) (q (w 0x393473988ee9c6b 0x38d418b4e739052 0x1f3e46787cf1182 0x19a40878de90b69) (w 0x3a1e31a8a9512a6 0x12342048d6d12d1 0x17c41ae88db113e 0x23940f28e2b1bc6))))) (q (q (q (q (w 0x183c17d8e851d0e 0x39cc41488810c06 0x3a1672388f710be 0x2e344878e871d05) (w 0x20a442f8e730c06 0x23dc3768e289d07 0x90c11e8e851d06 0x391c7194e2991e6)) (q (w 0x236c6ec889e9c67 0x25a40f28de30be2 0x18d431d865711ca 0x1b445c686690d26) (w 0x2204301860f0d9e 0x39cc11e82431052 0x34c63768d3083cb 0x23dc71981e510bd))) (q (q (w 0x7c44b441e59a62 0x38a40f288c09a63 0x79647988cf0f9e 0x117c3e7c02101dd) (w 0x47c16782d50092 0x43418c8493091e 0x79473c88811ba2 0x117c01087009bb3)) (q (w 0x124c247811f0092 0x37445d9810d0e7a 0x90c0f288810c06 0x233a6eccdd9047a) (w 0x37666ec88c11c6a 0xc4c16782931089 0x217c6ec81e51052 0x37662f88e2483cb)))) (q (q (q (w 0xb4c712c2430621 0x17645cb88e49c53 0x23bc308860f0ba2 0x268c44f4e339c9a) (w 0x391e0f288291bb2 0x3a0e33281f50cc1 0x37a40d28737162e 0x16d42d9821d009e)) (q (w 0x18d433486930d2a 0x180c72388e5152a 0xcb44ac4e479102 0xd7407383b51d0b) (w 0x1234084810f0e02 0x115c48584cb0ec2 0x2204301846f09de 0x230472681e50aa6))) (q (q (w 0x16cc0278d648997 0x201c2bf8aaf0b1e 0x393447788810c06 0x196432e83d911b6) (w 0x22c436182bf0632 0x183430988c10996 0x10ac21285591ba6 0x20a421e87ad00fe)) (q (w 0x7942ad8437113e 0x90c6bd831887b3 0x1d22265c60d0c26 0x12d45438bd5196e) (w 0x25a459388b108c2 0xf6417e82f90996 0x10ac44f8dd911ca 0x184c2ad8dd3086e)))))) (q (q (q (q (q (w 0x20a444086110c06 0x217c4798e7303ca 0x236c529889e87b3 0x38ac6f18dd906ba) (w 0xc4a3a4c8290c1e 0x183430987ad9af6 0x217a1ecc3d911e6 0x391c0f24a539ce6)) (q (w 0x35ee37c86e29acb 0x184c17b8d6511ee 0xf6435385530c1e 0xf526b2ce4d03ca) (w 0x242435385530df2 0x39341ec81e51aca 0x386c4fa884487ab 0x35941ea89e11162))) (q (q (w 0x294c42f81e507b2 0x1b821eac53903cb 0xf6630786130dda 0x233c1ec83d511ed) (w 0xf560f2851b11e6 0xf841ecc3e90cc1 0xbec18c82431b92 0x220430186c905fe)) (q (w 0xd943804a5383ca 0x184c71a87ac9acb 0xf5446088f30c1a 0xa4c41443d5919e) (w 0x8f448a87408f5b 0x132c3328be7057e 0x180c2aa84fb1c1a 0x1b1c37b81e51102)))) (q (q (q (w 0x26ba265c5531c9a 0x11e45088431005a 0x18d4265855d08ea 0x239444086030a52) (w 0x49402281e50e92 0x1eb442280e9023e 0x1d2627d855c8997 0xb04508c23d12d1)) (q (w 0xc4c18b852b0596 0x3a437484dd05ee 0x1eb4265884511ee 0x2204301860f0c26) (w 0x217c6cc81e50a36 0x792265c3d511e6 0x22c473283d50a4e 0x1bdc35e44cb8996))) (q (q (w 0x388418982f70dd2 0x146c306860f0c26 0x21142a98e4d03ca 0xf5647983d50996) (w 0x169c4228e331c2d 0x236c0c4889f1c1e 0x17642ef85e511ca 0x18341ea81898ba2)) (q (w 0x20a472688ef0c22 0x15d422684cc87ab 0x1eb442f44cb8aee 0x217c3d688448c07) (w 0x1abc1f086608f5b 0x294c497485f8c3a 0x1ba447b488187aa 0xb3c18982f71102))))) (q (q (q (q (w 0x79428d860f0c26 0x1eb63d683d51182 0x220620084050731 0x398c1ea489f865a) (w 0x38c2458c603108a 0x211445888f71cd2 0xf5446787ad0c06 0x180c29681e48c07)) (q (w 0x23dc37c86e08f5b 0x146c30786130f5a 0x180c2a986a703ca 0x1d020f2ce4d07aa) (w 0x7921eac2ff05f6 0x20a4308860d0312 0x24720c4ce4d11de 0x1a5448e41e5956e))) (q (q (w 0x183607c8a768c07 0x16d2307c7370349 0x18d454a86118cd2 0x1eb620189688c27) (w 0x16d2414c50117dd 0x199a422c21d0442 0xccc4a248b183f6 0x102c20086649183)) (q (w 0x236e16a8a38919f 0x1242472c6ed1621 0x39fc38488ef86da 0x23de26a8bd891e7) (w 0x11ca4a2c3d51bd5 0x19d251cc3391726 0x75e30581d704aa 0x145212ac4d90ce9)))) (q (q (q (w 0x145226cc7450ee2 0x358c24647458786 0x29de38a807294a7 0x31020ebc60903ad) (w 0x13bc3b04b9389ea 0x12346e9855907fe 0x15725f7c4570ab6 0x148c7028b7715be)) (q (w 0x1c0400481d717de 0x2622b810f1cfe 0x12441b48dc50791 0x15fc4798a39021a) (w 0x75e413881708ae 0x1d6c1e48e6706e1 0x2b7e4c2882e9473 0x28e25f7c2e912be))) (q (q (w 0x1246e84a398e12 0x20b45338a391ac7 0x242c248840517de 0x115c41081d7021a) (w 0x209c40b80db01ce 0x75e6fd80e30f6e 0x2ddc1e4833908e5 0x124291851d0e12)) (q (w 0x24091890b0922 0x36c40b882703ae 0x99422b8dfb01ce 0x75e73f8b768013) (w 0x115c23a8523023e 0x299e34886b09473 0x372601283931799 0x10140128393136d)))))))) (q (q (q (q (q (q (q (w 0x4926ecc4910242 0x11dc51c8deb804a 0x13746ec4a3988ae 0x11d423b83e51216) (w 0x38360868dd988ae 0x383e0048827102e 0x199a5dccbb90ab9 0xf9c0398e17848e)) (q (w 0x1bfc6e4870f07be 0x205c6e880490726 0x383c06d80e70012 0x2622b810d0922) (w 0x386e38480490245 0x101441388170792 0x20b2710c4d50922 0x11cc710850717de))) (q (q (w 0x36c07388210012 0x242c70780e30f6e 0x1572004c457021a 0x2ddc5dc4bef87be) (w 0x48c02487090792 0x209c40b80090a3a 0x101470780db01ce 0x43448584570922)) (q (w 0x2ee60cb876c8013 0x383e165818104e1 0x204c710c0e91bf5 0x299a004c0091c57) (w 0xd7c6f74a67858a 0x6cc2e54e31866a 0x1eec376896e9c67 0x19d271ac69910ae)))) (q (q (q (w 0x1982723c60b0c12 0x39361ff8407880e 0x1b3a732c63d0da1 0x156a733c695054a) (w 0xfa43124e7387fe 0x141c27a87609d0f 0x39761638e5c9d13 0x3a2e17c82fd0e79)) (q (w 0x2f323a2c3bf0e89 0x3a3623a847707ca 0x38c619783651c61 0xf24248811102d9) (w 0x37422b832f1c62 0x34ca06ec5370a62 0x26da088c5ad006a 0x34b206ec0ed01ba))) (q (q (w 0x191c6054d2d884a 0x4f609e83129a67 0x271a0f5c18903d5 0x62451e49c78312) (w 0x26ce0c489b2947b 0x25ea112c1890449 0x6244da497b8312 0x460c48010936b)) (q (w 0x6a00bc189002d 0x6245f2401b8312 0x2f2e0c48bca97cb 0x35526abc1891aad) (w 0x6246a94d558312 0x2f6e0c48bda9aa7 0x38226e6c1891b99 0x6245114e098312))))) (q (q (q (q (w 0x288e5ac88f08313 0x18ba718c0110fc5 0x54c36183f9041e 0x4400d878e9d1f) (w 0xba434c8e8e9d23 0x6c00b87909d27 0x17c41d94e958022 0x3a661ae84909d2f)) (q (w 0x11d274dc2690d69 0x3a7e4258e9d81d2 0x38c274dce9b160d 0x2062718c01b002e) (w 0x6c3b64819865a 0x3a44184ea18022 0x3a963918d489d47 0x1ad2753c089007d))) (q (q (w 0x20c44318ea9859e 0x1c2402484909d57 0x115c06d8e7f0246 0x148c757c3c91d5b) (w 0x11cc0158b630a3a 0x19b41354eb188ae 0x11cc5f78eb09d67 0x22758c92d08ae)) (q (w 0x21347574eb58526 0x115c239802b0a6e 0x16aa75bc531125a 0x17dc15f827d0cfe) (w 0x214435a8815031e 0xce419783e710b2 0xcb449680d51d6e 0x342275bc45708e6)))) (q (q (q (w 0x3adc4314d098bd6 0x16cc2f5885a9d6f 0x2164202840b0b5e 0x9ac0bf858d01ba) (w 0x1acc5c9866d0cd2 0x20c475582cf0c2a 0xcb423a884d102a 0x37622b8eb708e6)) (q (w 0x11cc06e83e71d55 0x1d0206ec4571d6e 0x2122755c2c10596 0x11d406e8eb981d2) (w 0x1eda06ec4571d6e 0x3ad406e4eb785aa 0x3af6074883c9d77 0x2d8c19c85371d5d))) (q (q (w 0x115c49684730056 0x43c1ce8bcc9d7f 0x101420084910236 0xac5b180db1d5e) (w 0x3afc496845708e6 0x1c3411d80729d83 0x1c0437d8dd10e7a 0xd746a5884106da)) (q (w 0x20fc1698d3701b6 0xcbc1f38ea90d6a 0x2d8c06e8ebf1d82 0x115c239802b16be) (w 0x14c40048ebb125a 0x37675986b28013 0x3a7442445318b1a 0x2622b80091d76)))))) (q (q (q (q (q (w 0x115c23a80e31c6a 0x2d8e75a88651d62 0x11d269bc57f0b25 0x3a7622b8b631d46) (w 0x1b0c045808d0c5d 0x271c49d4eb182a6 0x3aee37687dd1277 0x1bb4588830901d2)) (q (w 0x149c49689d71d7a 0x3a745b180090a36 0x2622b8b631d3e 0x21345bb80e71d59) (w 0x28e2496c0090a46 0x24b675a892d109a 0x13546fd80e71d5d 0x14dc4268a398012))) (q (q (w 0x218c004850716c7 0x38d42848b629d3b 0x24b649680091d3a 0x34225b1c2c50625) (w 0x3ad44964e35831e 0x24ee376893a925b 0x28e274ec0690245 0x2428388330a6e)) (q (w 0x352c4414009925a 0x3aec4eb4a3986ba 0x1a6437283091bf6 0x24424883d0dda) (w 0x146c49688310a4e 0x24b617c89688013 0x2274fc10d1971 0x343c00d40099c42)))) (q (q (q (w 0x3ab62bf8d489a1f 0x3abe0048eb510c9 0x247578e211095 0x3abe149883c8013) (w 0x299275dc17f0b21 0x26d43604ebf8c8e 0xc565bc83149d83 0x138a761c3f1076d)) (q (w 0x2473c44e38d1e 0x39e611c89648013 0x1b0a762c02d1d19 0x37fa763c62905d6) (w 0x34cc49d4dff8596 0x3a8600b8ea09d93 0x1992748c0171d21 0xcd41cd4ecb8c72))) (q (q (w 0x39fc1ff83c89d9b 0x39c2ad8b251ba6 0x2522767c31f0a4a 0x7aa768c7910be2) (w 0x39c3844ed3857a 0x3b443bb4ed581b6 0x7bc18c4ed18656 0x1b3276cc1f71daf)) (q (w 0x3abc42b4edb8c7a 0x264c280089dbb 0x3b7e6a58a091bc5 0x3b863198de31361) (w 0xf5436686570621 0x1a3416786b1131e 0x3b961ea895a9dc7 0x198a773cb610621))))) (q (q (q (q (w 0x1ccc3b04ee98c7a 0x9b40fb81869dd7 0xf841cc4eed84de 0x210c75a885c9ddf) (w 0x172a004ce210012 0x17226c2c5ef1b0a 0xc246ab4eb59412 0x3bce2c0803e9de3)) (q (w 0x43c3834ef58b5e 0x242c767848c9def 0xd744a44ecf88ae 0x3bee1f284d89df3) (w 0x21a277ec18d14b1 0x2ada77fc4450896 0x18a40f54ab78c6a 0x3c0e3768a649e03))) (q (q (w 0x199a782c3cf0aa1 0x2d847744f078486 0x16a401d8d809e13 0xda42494d818b56) (w 0x187470a4f0b8a46 0x1e3c07887ba9c2b 0x113470b87989e1b 0x3c463348dbe9e1f)) (q (w 0x3c4e33384030cc5 0x23ea78ac0711ba1 0x72c05a4f1793ee 0xb9413e4f19839a) (w 0x3c7637786889e37 0x271a78fc3571365 0x19146054f218466 0x15042a388689e47)))) (q (q (q (w 0x48c03887989e4b 0xbfc7734f2782ca 0x185c1998a3a9dcf 0x289e5138a829e53) (w 0x8f47744f2b859e 0x43c03581209dd3 0x3cbe1218dde9e5b 0xee41de84110719)) (q (w 0x3cc631985cc871b 0xe22799ce7f0791 0xd342d74f358c8a 0x37ba79bc5f70322) (w 0x3bcc79b436586ca 0x2c3a779c191069a 0xbfc6f44f39805a 0x3cf631d89689e77))) (q (q (w 0x25a279fc58102a5 0x11da7a0c50709ea 0x1c047454f438b12 0x294e52985569e8b) (w 0x37be1b683691bdd 0x3cc27a3ca091291 0x1a4c54a4f3186ba 0x17dc67c4f498a5e)) (q (w 0x92c12481ea99f3 0x3d36394870e9e97 0x3d3e23b8efb08e9 0x11dc23a833b03ad) (w 0x8f433341d788ae 0x18ec3b189449ea3 0x156a4a2cefb0a2a 0xc044b84efb8856))))))) (q (q (q (q (q (q (w 0x3d5615f81529ea7 0x3b165878ec504e1 0xe727abc02304e1 0x10bc26c44398872) (w 0x43c1b68a8e9eb3 0x3d764e386c09eb7 0x2c427afc4fb08e9 0x1a643718f61883e)) (q (w 0x3d962f68a749ec7 0x29d27b3c0e3023d 0x10ac5c34a758be6 0x215c26288509ed3) (w 0x1ee44eb8a309ed7 0x3db610281989463 0x1b3c31e863b1e21 0x2372788cb8d0da2))) (q (q (w 0x65c2d54f6f8bc2 0x5b43ad4f71869a 0x5b622b847514a6 0x294e1968e550b55) (w 0x172272ac5df1191 0x6446844f738c8e 0x2aca7bbc34d1eeb 0x3ad42e54f798452)) (q (w 0x3dee0098c0e9d6b 0x67a7bec3770b99 0x94c7464f7f8072 0xc7c49e4e8d9966) (w 0x4400b8776927b 0x37ac5e64f818036 0x2f36087810912b2 0x3dca6f5c5d911ad)))) (q (q (q (w 0x27027b9c1eb0312 0x7f42d449c1868a 0x1a6c3614f839a8e 0x355432389c69f0b) (w 0x3e263238d549f0f 0x29927c3c2eb1f0d 0x89c1264f8b8ca2 0x3c027c6c0b7015e)) (q (w 0x189c35e4f018d3a 0x3e461f187809f1f 0x21c27c9c25112d1 0x59405a4f9587e2) (w 0x1b0478086c49f2f 0x3d8c7c54f01938e 0x3e6615682ec9f17 0x1b127cacf950d79))) (q (q (w 0x3e6e4e381eb0c5a 0x3aaa7cec6c90cc9 0x191c5594f9f847a 0x392e31b8e4a9f43) (w 0xd14224808d07f5 0x191448f4fa38c4e 0x344274846c9f4b 0x9744ea82bd09d3)) (q (w 0x370625c8dc09f4f 0x36da6c8c5491b21 0xf945c74db78966 0x35b62f08d6c971f) (w 0x37124d7c321135d 0x176456c4dc588ba 0x33be25b8cee95b3 0x37226e3c31f1b8d))))) (q (q (q (q (w 0x1f47794dc9863e 0x26de18e89b69de7 0x3852709c31f1c25 0x181472b4e158c0a) (w 0x37be18f8dee9caf 0x36fa725c6071c95 0x26bc6ca4dbf96de 0x2dee5bd8b889b2b)) (q (w 0x381a5c4c0491b91 0x1bc47b24dc985b2 0x3ea62228ea09c0f 0x20ba7d5c0710249) (w 0x14e47a94fad9e3a 0x3ec633d82909f5f 0x237274cce991291 0x7ec3314fb39cb6))) (q (q (w 0x111c22080109f6b 0x24fc7c489b49f6f 0x1e24321493f92be 0x3ee61458d268f13) (w 0x38aa7ddc0e30f6d 0x1ed2715c82b13f2 0x314c7044fbd81c6 0x191c2f482910b9e)) (q (w 0x3e9c0f58fa10362 0x313a7dfc97b0b06 0x3f062c185e70c8a 0x37f47c582ad0615) (w 0x38ac14b8ea29f87 0x3f1671582991bf6 0x211a7e3c62f17b5 0x3f267e28dfb01d2)))) (q (q (q (w 0x3f2e121823d0e85 0x3f14715829310c1 0x26d47df4fc59f92 0x20bc34c87d91f42) (w 0x20942c18d7504ae 0x3efe2e88c690bb2 0x3f2640d85e31045 0x3efa7e6c5e51035)) (q (w 0x1224150829f130a 0x3f14004868508de 0x149473989ba9f7f 0x13bc7094e7388ae) (w 0x123c026816d09f6 0x14944dd8e7308ae 0xfbc1ab416d88ae 0x2e2c0b64e138742))) (q (q (w 0x294c4ac416d8a4a 0x242e880eb059a 0x5b6659816c94a7 0x39ce47085d511d5) (w 0x21927e7c5271ab1 0xa4c7df4fd18526 0x2e241ff81d69fa7 0x4944dd8b8b0ab6)) (q (w 0x47c2ac810909f6 0x149449e845712b2 0x2bbc1498aec83af 0x37aa4ddc0e9127b) (w 0x19dc3604deb8bbe 0x3efc4dd8dfa9fab 0x3dca4ddcfc50012 0x3b7a7ebc67f04ba)))))) (q (q (q (q (q (w 0x149c2464fd98466 0x3efc6a5835d08ae 0x2f346ec4fdb9376 0x11d41f2831d11c6) (w 0x17942ec895908ae 0x26ec2c380091fb6 0x23347064bcd9f8a 0x161c4ac831d179a)) (q (w 0x3a44204bcd9376 0x2f3475e85d91fb6 0x21025e6cfc50012 0x11ac5154dd98bb2) (w 0x3dcc67c8e910f1e 0x270443286991982 0x1794428816d1eee 0x160c77e85b10fc2))) (q (q (w 0x242e889bb1f7e 0x20c20b6cbcd1f8a 0x5b442b4a2b979a 0x2f344818bcd1456) (w 0x1bf20b6cfc50012 0x352c1ae8a2b821a 0x37625e6c9bb1f7e 0x3f140048bcd1c42)) (q (w 0xf543ac8370979b 0x242c2468967009a 0x21944a283c30a5e 0x9bc15f82cb12be) (w 0x34242f2817f04e2 0x11d4196885d07ca 0x2422b86a712b2 0x21340b685531f7e)))) (q (q (q (w 0x160c5e68a530b62 0x20c40748fc51376 0x2f340048903179a 0x3a1471a416d9f8a) (w 0xdc67df89bb02da 0xf0e4818fd302d9 0x96c19281891b19 0x214413e8f7704b2)) (q (w 0x1f8454885e505d2 0x160c77e8e35031e 0x5b406a82930ba2 0x3f140048fbf1376) (w 0x3f1400483c306e2 0xdc6149890282db 0x1a221e1c5d91135 0x94c13749458986))) (q (q (w 0xf5473287409377 0x2f36084811e94a7 0x363616082cb14a5 0x383c1388183109d) (w 0x3f161ea83129c1b 0x20847e9c6f11a89 0x121a7edc82b103a 0x3cc6814fdd8072)) (q (w 0xd547ee89909a07 0x1a64436892a9fbf 0x3f863848b1690db 0xc5a7f1c1b103d5) (w 0xf547cfc3131f3e 0x320625f8c809fcb 0x3f9e04480f902a5 0x3fa62c185e91339))))) (q (q (q (q (w 0x3fae313834f0b59 0x362a7f6c0ff0901 0x38fc1894d8b8356 0x90c1ea4fef823e) (w 0xb345378fee9fe3 0x82410181ce94df 0x160c0c889909fe7 0x3d1e7a385c89feb)) (q (w 0x3fde19583271291 0x6ac0be81e11e8d 0x3f667ec8de29e8f 0x3de422681490ff9) (w 0x106c0308389046a 0x3d1c6a58de31dbe 0x24ec4368f889e8f 0x42477b4ff98dda))) (q (q (w 0x1d0277bcbc3023e 0xc62161c2c305a2 0xfb2168c3131fe2 0xfb630c8331085e) (w 0x223422e8d6d0ec1 0x942c9488d891e 0xb440e88eaa9fe3 0x3fee3838fe59fca)) (q (w 0x3ff64bd825d0521 0xef27ffc25104d9 0x3cc3f15001889a 0x40160798888a007) (w 0x3b5e1658ed704e1 0xd62803c5ed1289 0xfbc20884511b9a 0x2f9420a85cea013)))) (q (q (q (w 0xbac1f790090312 0x1a6c2428ba50aee 0x3e5417186770cf2 0xe22804c577174a) (w 0x172c2e4841b002e 0x1a6c2428189069e 0x17ac2c186790d3a 0x340625f8d00a017)) (q (w 0x3c1643883cb1e09 0x154420f84190b9d 0x62478286770d36 0x158c5d282eb05c6) (w 0x19e4650900a8aa3 0x73c2318cca9e0b 0x106c1148975002e 0x352c6f18edf1b16))) (q (q (w 0x1eda665c5eb0b06 0x6c192500b81c2 0xd541a783db002e 0xe741988364a01b) (w 0x1ac3834365873e 0x36861ac8da0a01f 0x3436686811b198d 0x1232808c0490925)) (q (w 0x2522809c31f0642 0x1ff4240837f0cfa 0xd023fec4bf0be2 0x43c61850158e96) (w 0x130466e88749863 0x249c41850178de2 0x8f40358dde924f 0xc6409182a30486)))))))))) (q (q (q (q (q (q (w 0x1b0410682bf05da 0x1f1c34c8d2f0dda 0x1f363ea87cd0f7a 0x21c400c83f91241) (w 0x1a646978ff90a82 0xe3c24490090aa2 0x40262f5855190ea 0x1ecc5888b9f12bd)) (q (w 0x402480cc1650ac6 0x332a804c5eb10ea 0x362c35e80151ff2 0x160c77e8f051f1e) (w 0x40642a84ccb8356 0x1c48048ccb10ea 0x20ba2a8c38f0912 0x48c2a887d91ff2))) (q (q (w 0x21d4231900c8aa3 0x25ec7b18481090e 0x1fdc46a84cf10da 0x15461c784890aa2) (w 0x3f9c758808d1b41 0x90c7454ccb82a6 0x3ac618c8da18626 0x1bb447a8ccb057e)) (q (w 0x3aac7244ccb82ca 0x35041098291039e 0x3b7c7ec8f470836 0x332c2f58d4b1bc6) (w 0x1ecc38387010356 0x19c038806b105e 0x1bb447a888f0246 0x33ea665c38f0912)))) (q (q (q (w 0x18cc3238661138e 0xe5441081ab0b9e 0x19f4248812306ba 0x1a642f2848108aa) (w 0x1bdc46887f7099e 0x12243e685511996 0x394070898501aa 0x15461c78dfb01b2)) (q (w 0xafc3238a7d0dc5 0x1a644af893b0dda 0x1f843dd886510ae 0x37ec07089850aa2) (w 0x112c69e4551821a 0x3b246d1857b0a82 0x374403887a102ca 0x1f0c45484cd0dda))) (q (q (w 0xe3c2a887ef116e 0x3844c2816d0912 0x340443a45519bf6 0x1f0437687cd897e) (w 0x20ba665c7d50f8e 0x219440888a50ffa 0x1ff64c28dfb01aa 0x1f3442887eb1ff1)) (q (w 0x37ec06a87fd0dda 0x21b47c48f5c8ffb 0xc62764c6991c93 0x379c123823b1d56) (w 0x4b400d4f058e0e 0x173476886451e8f 0x12041d1834b0686 0x124c22a851b090a))))) (q (q (q (q (w 0x3c1402080490922 0x1a642d881ab0be2 0x36407281231042 0x225c466887310ae) (w 0x154466587fd11aa 0x37ec06a80e1130a 0x59426547fd821a 0x1a424987a10a36)) (q (w 0x374478284890092 0x1bb4457886b021a 0x1ff445b87c31152 0x3844c2816d0aa2) (w 0x132e6fd80d901ca 0x371a2a8c0491e09 0x11547e747fd8856 0x12241c784cf0902))) (q (q (w 0x37ec26580d50aa6 0x3d8e322900c9997 0x271c3618ff30c5d 0x36241d183431b52) (w 0x17c434c84850902 0x1ff602487fc9f13 0x121424083af1f11 0x32243fe8912875f)) (q (w 0x36407281230ffb 0x132c66585b1021a 0x2a7c1484ccb9bf6 0x17241bf83270dae) (w 0x1a0433e84651292 0x3b240d585f1075e 0x1ff63fe8dd0875f 0x156c6e980491ed1)))) (q (q (q (w 0x244c6e28c6f0246 0x3e2608685271ed3 0x1a9c665886b115e 0x132c6fd80e502da) (w 0x366c0868f688997 0x235424488f5111e 0x405c07289850d4e 0x332e6fd80d50996)) (q (w 0xa5c80587d91d91 0xf3c2a64f698dd6 0x546c2454d8796 0x191c14d8f5d0312) (w 0x21b480385831932 0x1a6437586c105c6 0x221442b854d10e2 0x3da43dd86c105c6))) (q (q (w 0x405c66586990dd6 0x37ec07080d50912 0xa5c40e48858996 0x214c442816d0996) (w 0x2cca265c16d110a 0x1d043dc851b2022 0xbf41218ff90dca 0x374441882f705f2)) (q (w 0x20cc42183130632 0xafc376810d0d32 0x212c6fd87dd12be 0xa42442c4cb130a) (w 0x37c3fe41198232 0x20c41d787b901ae 0x12244d188371026 0x20e46fd80d50b62)))))) (q (q (q (q (w 0x2614425816d0fba 0x132c442883d0a4e 0x173c0e085c6875f 0x117424747fd8cee) (w 0x156c3a38b84910b 0x91c3cb4b859ba6 0xfbc20a80169933 0x3da616683129997)) (q (w 0x11fa7e7c35908fd 0x11542404ff388c6 0x402e0ec8696a013 0xaf2804c0d52011) (w 0x118c34142bd8266 0x29460ed8a50a023 0x5c19480ff0909 0x40341ed801b0022))) (q (q (w 0x38409250178c4e 0x21c41fa8486a033 0x21c280dc6991256 0x19e423f454d8a9a) (w 0x407e06a8dfaa03b 0x2a3a7e7ccb71f9d 0x17941e150218c66 0x408e22085708787)) (q (w 0x30407f5025897e 0x40a62f58f72a04f 0x3f3a38ec71d0129 0x3e54689902b8cf2) (w 0x33ae2608ceaa05b 0x2b9634d8ae51fe5 0x1b14360859f2039 0x403480b8d10a05f)))) (q (q (q (w 0x40c61ed83289a23 0x183433c8f8f002e 0x4034688847f1a06 0x13048178fd29a23) (w 0x206c2ed8824a05f 0x3c8e2a38f22a067 0x35521f3c3e70679 0x140c2ae50358c66)) (q (w 0x362281cc42d206f 0x37c7c4503b81aa 0x315c54a40df9bf6 0x3e2680e86c098af) (w 0x37a80ec431206d 0x37e41388170d4e 0x10ac81ecdc51bb9 0x1a9c6e985590ab6))) (q (w 0x149c413881702da 0x2bac0a940df81be 0x376c28b4aeb96ae 0x40fe0d88da896af) (w 0x410631b83691271 0x1d2a5c5cb8b11e9 0x110c75050438df6 0x10458892))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,6980034645),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(50,59848580340445931772117127),(64,4706053881015717925517961905356932),(93,51681207427091),(110,563000534983155748),(111,139099495997527),(119,207993875794555023565875363844),(136,71335072983970160288530573),(140,64684541936387269961334918),(150,1126021967331434643),(158,51131451678741),(160,102265387180181),(164,62870636581021727692275848),(176,423372453927411726),(182,16979255381),(183,14966071369),(184,8301940153461960220805),(185,218259904036963),(186,1013428127954256020),(194,1315079681447600132),(195,1315106069726666756),(196,1040433780048076967),(204,810742502202318980),(205,1121523314164293729),(206,1026915284316102788),(207,1026919682362613892),(208,1026919682631049348),(210,161631296610310),(218,819750800968704134),(219,1035923583082487942),(235,572010484829167636),(236,1806001728584532012),(242,4685968447862754295870),(244,9187491977934352736390),(245,102266259734690),(263,1067448230181314708),(268,26941189210134),(273,900812295524917382),(274,105015844151461),(278,382843355278901268),(285,385041),(288,4026900497),(298,441403896880578610),(305,837769598330101906),(313,562996686222671901),(314,102266796662933),(327,5172633490890096238072543470485671),(346,1017933926738911410),(348,100067639189659),(349,124258908332187),(350,619035913110468662295442718866),(353,1819512527667970077),(360,222109872504892),(366,307041168527758110209454997532),(375,138551150149807),(376,138551150149788),(378,75264413966151874183225470),(394,3837386693622704341039),(397,80273342496835),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(414,11953868503918762827780),(415,11953940561512800755716),(416,11953940565911115702276),(427,954875284611965060),(428,1026932878649892996),(429,1026937276964839556),(434,1182081069770091215976833608105109136569597956),(439,12027664488512367419398),(440,1035927431439917161),(441,12027736550504854511622),(452,963883583378350214),(453,1035941177416278150),(454,574473699433001609407595872390),(471,139103724535895),(481,126457259958377),(484,15053020595190753755202),(486,923326993851793540),(488,932334193106534532),(490,1819524075560099884),(491,986377388634980484),(492,495453139857178701),(493,119860593524899),(499,11953981098307493601284),(501,9887945740058838016004),(502,454914145067278348),(515,486445939730014279),(516,69824827482185),(519,118761685950660),(540,3837359656632313847816),(566,981902380739747986),(591,8412616116498780954676),(613,1139537711398051893),(620,2515281263158786803703400460992540),(622,52232909922324),(625,4612109407376003186714),(628,117661972979867),(664,37782953708079374922121269),(678,77380587633862830416715990),(680,262465051612988606784187998212),(704,16913375373),(706,15436906723),(714,1121518367436087446),(736,619042261483807790925434208406),(737,1044961022799618212),(769,69825901084731),(774,1031443076219117701),(775,224853215207430),(776,554003234286264358),(777,572014334193680422),(784,68726255427661),(786,13429788191944442740780),(791,130307430383788),(792,138554371571884),(801,13503584176538181550126),(806,139654017630414),(807,139654017630382),(808,131407076245678),(809,139654017433774),(843,14757962780698666025018),(849,1017933926738911415),(850,1144052860663316666),(893,1751936540138848260),(894,47834460635158),(895,1769950938648330244),(896,1787965337157812228),(897,1237012),(898,1751958533056086060),(899,1823994134176776196),(900,1842008532686258180),(901,7748447747163028619411),(904,3252489),(905,3318025),(906,3350793),(908,3318029),(909,3186959),(910,14610172612438741082118),(911,3318031),(912,3350799),(913,468430992672219143),(914,3318043),(916,3219749),(917,3252517),(919,3350821),(921,3252519),(923,3350823),(924,1769972931565568044),(925,14352044320389790793794),(926,1783483730447679532),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(930,12839492374438441771036),(931,69825498669085),(932,53332018856013),(934,3219781),(935,3252549),(936,3318085),(939,3252551),(940,3318087),(942,14942340130748496445506),(943,3219805),(944,14610298737421724516418),(945,3318109),(946,125908511531209),(947,80273342496875),(949,2150173130585465956269840052797468),(950,92368775725188),(953,1026900988382969956),(955,900800198816596040),(957,954843394345042004),(959,3285357),(960,307042076661112988414421516332),(963,1134987379439861884),(964,311994441502579288907440308268),(965,1143994578694602878),(966,963850593599782998),(967,100065357119620),(968,1035908187637710950),(969,29139474292756),(970,657604719426961424),(974,37782953658532082641051652),(982,2251609936497483573855380341899308),(991,1008926177124515936),(998,9445872500154369122452),(999,207993875794555023565875388422),(1003,544992186539229222),(1005,544996034964398118),(1007,544992186538844167),(1009,810728206269186100),(1011,54429382639636),(1012,9187518998432538239112),(1014,1013428127551529120),(1016,8301958157414907936913),(1018,15053034108739421585474),(1020,8523427204579471057065),(1022,1130534363857469609),(1024,69825901404230),(1026,1031448572636463213),(1027,544994935452770340),(1029,8486475169636828758163),(1031,77078356079878331516494034),(1036,69219341839917901509337148),(1044,68725986926609),(1050,563016480653590596),(1058,468430992672546863),(1063,2150098844208105591415719610859524),(1071,563017031013433421),(1076,1117012568181407864),(1078,140754603188397),(1080,1153060609606844620),(1082,9445872501803837989012),(1083,138553766772803),(1084,1040444),(1086,8523259933),(1088,468426593351049284),(1089,8486403092793753395252),(1090,51683154124822),(1092,1116972980930379896),(1094,2150185510287979557487456865665028),(1096,14942340133497879494722),(1103,887266307572621385),(1112,468418345805676589),(1120,3837377677628765970468),(1127,57180980633648),(1133,68727664713757),(1138,1148557008301703358),(1143,463918595878076423),(1145,123616465476733269268643844),(1147,52232909922372),(1151,463922444504809545),(1152,463924093772251215),(1153,126456051998825),(1154,67708074096648892068585638),(1155,5704687638),(1156,69827377741886),(1157,51682885672982),(1158,563009333223923780),(1159,69825297276990),(1160,69823140833611887920095368),(1161,6510272582),(1162,46733271195701),(1163,9408812373322977894598),(1164,247607957346947703477347958790),(1165,1071984270166614182),(1166,69827176489022),(1167,1153061708313116883),(1168,8043501078399339872396),(1169,4899127313),(1170,51682885394454),(1171,16711581748),(1172,9445872506201884500116),(1173,140754603188460),(1174,262470492037476332793527386156),(1175,69827377725500),(1176,1013428127551529110),(1177,7969952822025367224453),(1178,5570469917),(1179,140204713124076),(1180,495453140528439366),(1181,9408979012004332454045),(1182,1026913631894052916),(1183,633902378470208089876535353506),(1184,1148557009912398040),(1185,544996034964226096),(1186,1153058409375506633),(1187,8707894651363880632489),(1188,8560329705973257527465),(1189,563007134804353069),(1190,8560329705974398525606),(1191,8523368657784919367830),(1192,69827377872990),(1193,572017632124526614),(1194,7933005284632488460420),(1195,972894631594926281),(1196,47834460618772),(1197,69827377872958),(1198,1153061709319864508),(1199,140204712927420),(1200,9334908288592877338778),(1201,972894631259349140),(1202,1564720),(1203,69825297104947),(1204,262470492037476332793191841836),(1205,999917878962200726),(1206,118761685950612),(1207,1153060609606459549),(1208,69825901346878),(1209,1024045),(1210,1044962122310688903),(1211,7969952819276588228755),(1212,8781695141206178586793),(1213,1148522920622260386),(1214,69825297342526),(1215,1139532766213980314),(1216,46733808001044),(1217,67623522172948),(1218,1040471),(1219,8523620432),(1220,1040445326731427912),(1221,16711745608),(1222,68726255484988),(1223,68727664451629),(1224,8560320698775009263749),(1225,1135011022027194523),(1226,118761551200325),(1227,69827377725493),(1228,491537),(1229,138004615635100),(1230,8560320698775009566884),(1231,1017933926403367090),(1232,45633759518740),(1233,6510329929),(1234,68725651447861),(1235,77077802650513628523192454),(1236,887266306565939270),(1237,1040432),(1238,1153061709319880926),(1239,32039670540121858879045636),(1240,1035926878865449012),(1241,9298203974172413624516),(1242,1139514621721690274),(1243,262473514794756239832910438404),(1244,4612172464368527048740),(1245,29139474219027),(1246,454914145604223049),(1247,819740900598718549),(1248,9335097462319832735945),(1249,9335097462319832735908),(1250,1139534964633067667),(1251,1139514621251829917),(1252,13825794191),(1253,46732801359908),(1254,900805693085909013),(1255,486445941139333188),(1256,3984965149814021595204),(1257,1026930678417760325),(1258,1126024165750956215),(1259,98966516178965),(1260,69827377856604),(1261,1139534965237235890),(1262,3556835333),(1263,15503581351),(1264,68725987065941),(1265,1148555905367113890),(1266,125356540403821),(1267,68723033915421),(1268,6510313545),(1269,14966071388),(1270,8389042224),(1271,8302007728900203405472),(1272,8389001245),(1273,1153058409375523029),(1274,8389115957),(1275,8523849815),(1276,16711590056),(1277,1237000),(1278,8389607469),(1279,109963377385566),(1280,136903627808916),(1281,1148548761762357311),(1282,6510329873),(1283,515045322516465976012119801990),(1284,139654017376430),(1285,14026547292),(1286,69827377799260),(1287,563017029805252677),(1288,262470492037476332793191866412),(1289,69825498636368),(1290,140204713124028),(1291,68727664844892),(1292,14966071376),(1293,70126147164337935236169813),(1294,1026930674592751688),(1295,1220630),(1296,81919790981188),(1297,16912310364),(1298,900812292840235093),(1299,563009331076177940),(1300,810740300292784213),(1301,5839167558),(1302,1148542163887808659),(1303,68725986992181),(1304,6641530481409327251508),(1305,468427692459999300),(1306,1148555359906676799),(1307,127007016149064),(1308,567036991036003969187728384052),(1309,4612172464368527114300),(1310,851279847053607069),(1311,68725651431484),(1312,563000536661000252),(1313,50583239688245),(1314,454914145604149301),(1315,486445941139071012),(1316,454910296977907782),(1317,1139534964968611987),(1318,8523620425),(1319,515045322516465967765447049350),(1320,12819284141),(1321,14905541226990418739244),(1322,436895897662758932),(1323,92368641007625),(1324,9335097462319832473764),(1325,108307600261140),(1326,436895898602676292),(1327,53332622876701),(1328,563003285574426677),(1329,4827785482278566801817606686490711),(1330,1153061709319880894),(1331,8389492795),(1332,3556950035),(1333,563000534983155741),(1334,563000534983155732),(1335,824249994830913556),(1336,8389042193),(1337,68725986730013),(1338,1153058409174278345),(1339,15089760920264280948740),(1340,14362632343),(1341,117659019255878),(1342,1564732),(1343,16913473660),(1344,117112082825237),(1345,68727664902197),(1346,16711483444),(1347,1126024165952250003),(1348,16711606324),(1349,69825901289545),(1350,495453140528291910),(1351,4058752127208035762198),(1352,100066027806741),(1353,57179504164881),(1354,69827176489054),(1355,562996688168656916),(1356,17047216301),(1357,1044962122512515238),(1358,1121523316177813670),(1359,14362534021),(1360,6936754982421794029713),(1361,631419243840446821342454792354),(1362,1135012122142802076),(1363,1013430327178879174),(1364,972895730300788883),(1365,972895730301067411),(1366,614085362838499057492575682680),(1367,495453140528439334),(1368,69825901404198),(1369,8781695141208258961583),(1370,17047142463),(1371,572024779621326918),(1372,9445746394416463552672),(1373,9445746396066469306528),(1374,68727664844860),(1375,1071983720075149383),(1376,563007134804508708),(1377,32644834507270416788389897),(1378,463922444504735766),(1379,1013431976379195542),(1380,1035944471051493460),(1381,8560320698771720708229),(1382,57179504148497),(1383,77380587521266241387331744),(1384,9408852906269715513494),(1385,4058752127208035786790),(1386,70126220906302428157116551),(1387,9408852906269715611798),(1388,572023680378134576),(1389,1148555358832025663),(1390,544994933439070225),(1391,17047027799),(1392,97318457376933),(1393,562996688168853533),(1394,77380587557302186171629781),(1395,138550680191037),(1396,507921),(1397,4624916812542544200404156116344980),(1398,1026919679208005684),(1399,125356540371049),(1400,9371972920119112179817),(1401,125357748330601),(1402,1026930678418055273),(1403,1135032458745421929),(1404,1026937271394050132),(1405,98966516506685),(1406,633901773896644841368937210066),(1407,563007134804615245),(1408,123709488275652),(1409,117112082432069),(1410,14315051745353585434628),(1411,4612172464368527310884),(1412,53332018757661),(1413,468427692459982856),(1414,968389381894357087),(1415,382843355748802580),(1416,1153061709319749822),(1417,7674638256168252833801),(1418,69825498669118),(1419,15053020599039849799746),(1420,495453140394049613),(1421,1130522268155822230),(1422,6510313563),(1423,1153061709117513823),(1424,50583642480660),(1425,65289927304980064185040958),(1426,69825498669141),(1427,6510305365),(1428,163859),(1429,696339),(1430,77078171589914098054824056),(1431,1076417492324581421),(1432,9408812373322977894601),(1433,1823994134915096582),(1434,69825968529475),(1435,68725181653069),(1436,1144034165945630846),(1437,62871559003799854209179781),(1438,130299510718544),(1439,6510313549),(1440,65543),(1441,7181500496),(1442,1117003217701371920),(1443,486445940736655439),(1444,572016533284118608),(1445,76774722469722402436710526),(1446,9150490364358582894712),(1447,68725986992208),(1448,16912310332),(1449,4612154448320481894436),(1450,118761551708181),(1451,2515281262251981731506388558430236),(1452,8389484636),(1453,118211795820692),(1454,968391031363379357),(1455,8389361723),(1456,69827176046639),(1457,8389115963),(1458,69825296998447),(1459,9150431836806961201300),(1460,1040453574143418569),(1461,3099395317541934006278),(1462,999917329072070806),(1463,58830852235300),(1464,468430990793400358),(1465,8389361709),(1466,4612154448320146350157),(1467,123314344747336099095494722),(1468,468430992873758767),(1469,1153060607123431581),(1470,262473817100029646078455365636),(1471,468430992672825423),(1472,802222928373695967318749257732),(1473,486445941273698372),(1474,980486898419940586668629180445),(1475,20605184100368234123130393486312914948),(1476,3689691127350883926025),(1477,17046528094),(1478,8523595835),(1479,3431418694817707868166),(1480,51680335224854),(1481,68725584339004),(1482,119688231353262817271185436),(1483,8781695141208057897161),(1484,468430992873545735),(1485,118211795779732),(1486,1548350),(1487,1564861),(1488,140754468946111),(1489,69827176439887),(1490,77380587534761644086501524),(1491,8523849787),(1492,3837359659931050491912),(1493,207993875794555024665588318212),(1494,108312969494662),(1495,37782769240639187515318308),(1496,491579),(1497,1024059),(1498,468427692459982865),(1499,1026940575633997924),(1500,8449424029661579591814),(1501,77078319285482020820205758),(1502,1040449725718405270),(1503,968391031027835037),(1504,743153319124181060),(1505,454892702778163205),(1506,393263),(1507,58830852235332),(1508,69826370846779),(1509,65894390187793823386845316),(1510,5838635027),(1511,8523218991),(1512,981902380337037398),(1513,1148548762098712766),(1514,7969961829224622252167),(1515,999917329072046230),(1516,50583642480708),(1517,9335115446478148223133),(1518,3837377671030823256069),(1519,70126220906306276918108296),(1520,6510313551),(1521,8523620444),(1522,8412697195593711812805),(1523,122408425186410819356295234),(1524,1148557009912430780),(1525,563007134804607024),(1526,9408965499558397796542),(1527,53332488593477),(1528,68725987065885),(1529,46732801130504),(1530,999917328870326343),(1531,999917328869679127),(1532,70126220933327874010955926),(1533,1135007168165814357),(1534,4612154448320481894468),(1535,959366236432547868),(1536,15053020599039984091202),(1537,636378257774015593834987724966),(1538,7859209291242790887558),(1539,8560262140434175893637),(1540,68726725247067),(1541,1148557009174143198),(1542,626461136084909589234153734276),(1543,70126220951332925597876358),(1544,70125925758396699048984712),(1545,8560262142083443769477),(1546,574473094970082798742581878982),(1547,7969952822025031950483),(1548,131407076245695),(1549,9445881522747927675086),(1550,69827377815614),(1551,8191327264457543311495),(1552,4503229787095005882048728666259588),(1553,7564011834922329342097),(1554,8523726942),(1555,8523726945),(1556,139654017458350),(1557,468427692862677060),(1558,125356473655396),(1559,1842000837849948164),(1560,5839069191),(1561,468430992873865263),(1562,4612154448320548937801),(1563,14227832899),(1564,1787957642321502212),(1565,1067478469435760772),(1566,807168341448901064183173947460),(1567,12027664488512367419431),(1568,68725651497020),(1569,8560081976655523119113),(1570,896273505820680260),(1571,6510215247),(1572,1148538315999994054),(1573,88255422209552704338296836),(1574,55531511914501),(1575,9408961004756541432034),(1576,1076488417469587590),(1577,122608969900183),(1578,119859250946199),(1579,572013783833829449),(1580,69827377815646),(1581,77380587633867778822865093),(1582,563007134804508732),(1583,3837377677628094857224),(1584,1035941177416278153),(1585,563007134804508725),(1586,68726255484981),(1587,1067410293070250052),(1588,125355600846953),(1589,131404995559591),(1590,896308694622478468),(1591,6510313559),(1592,6510313489),(1593,569517707998579934010404946054),(1594,1153060606586691772),(1595,56631426146377),(1596,69825901371454),(1597,8523669601),(1598,17614319707708280186160449214828871717),(1599,1035937876733272169),(1600,9445746392766927339665),(1601,126455112474729),(1602,1139548160047677613),(1603,9187550532977523703905),(1604,6510272592),(1605,1121526065091354820),(1606,972895731307823254),(1607,815243902068105350),(1608,1121515618656649288),(1609,959366237707739270),(1610,9187519006128649724039),(1611,97314161918056),(1612,11275468849),(1613,69825297277007),(1614,2150168177918503742550628840783876),(1615,3837377684775725768740),(1616,1031448024021876937),(1617,123709488275604),(1618,756683909215363142),(1619,7969961830873688367239),(1620,59380540940324),(1621,68725987041367),(1622,68725986926665),(1623,131404458352765),(1624,46734747664437),(1625,5704802357),(1626,1126026915805282482),(1627,118761551708293),(1628,3557007382),(1629,972894630990553221),(1630,66526963638339),(1631,14227628085),(1632,9408884439714182586569),(1633,69825498636355),(1634,5839044627),(1635,5839020054),(1636,1067452079008948356),(1637,1076480171736342663),(1638,8449581680390569533588),(1639,70126220906306276448305288),(1640,77379554490087314904318097),(1641,972895731106570390),(1642,56630687899667),(1643,1148557009912316094),(1644,1153058409308422345),(1645,68723033915428),(1646,1153058409308528856),(1647,999917878962176135),(1648,130307430326444),(1649,1121518367436087431),(1650,574473397570472581674774593668),(1651,972895731106242695),(1652,71637304344289428509073540),(1653,77380587629359780612186260),(1654,9445881521098660233422),(1655,75264118773201901591314632),(1656,968391031967555785),(1657,118211795853513),(1658,8191322758109539254407),(1659,8597029514596345782420),(1660,1040457421494231175),(1661,139104999669869),(1662,1130525566757953671),(1663,81919455436868),(1664,1031448024021803156),(1665,118761551274131),(1666,4058752127208774099017),(1667,8449581680389965119635),(1668,1040457421158686884),(1669,1139534415481462938),(1670,468422194901835797),(1671,77077322981134964322680979),(1672,633901773121796015282944852148),(1673,9445872495206566863053),(1674,60480119447569),(1675,138554371571901),(1676,999919528296767623),(1677,109959686447171),(1678,900776556631875651),(1679,122604070223934),(1680,1062977070777794597),(1681,569519521424225367597751271558),(1682,544994935452770371),(1683,1148557008368713906),(1684,999919528296767638),(1685,70126147096801536703266948),(1686,130306154496048),(1687,140204713017569),(1688,2150158270771006118243477641109550),(1689,9408979015306290380975),(1690,4464607518428148342854),(1691,468430992873914404),(1692,14563614787),(1693,9334867750697129189524),(1694,981901280825409620),(1695,161631296610313),(1696,139654017433777),(1697,51682885648403),(1698,1153058409375604949),(1699,71335183677961894102401192),(1700,10847153946333888954374),(1701,1040457421293019305),(1702,17614238560735380151456110419145769004),(1703,563003285440069692),(1704,959366236768223379),(1705,1013429776953188487),(1706,77380661434355418943291554),(1707,9445872513896787853474),(1708,6308946002),(1709,8560068465856640852101),(1710,8449626711987856973988),(1711,563000534513369133),(1712,16040902799),(1713,5839052807),(1714,119989097659022580941733892),(1715,116006664814642),(1716,463918595878494230),(1717,468429893161033796),(1718,55530907869257),(1719,8389115933),(1720,77078245444430635421286422),(1721,64383048432322900221247622),(1722,9335097462319832539309),(1723,1031442526463664276),(1724,8560320691628049768612),(1725,77078319285482021759746238),(1726,1139548151658323985),(1727,1071983720276877513),(1728,70126147164364328548991125),(1729,77077802650529023699435670),(1730,616563963369094323334083297414),(1731,131398888128592),(1732,1031441426750709908),(1733,574474002033391393988452622470),(1734,14905541226990418763829),(1735,8560329705973458739335),(1736,1148538315932745878),(1737,8560320698774741164228),(1738,170158797759864815615706548080821821030404),(1739,15906668685),(1740,6510256205),(1741,139652338819167),(1742,81917643235364),(1743,103913848479780),(1744,217710416330801),(1745,1153045214162182304),(1746,105181121517887267174752284),(1747,6510272585),(1748,9408884439712303276198),(1749,9482775003198496850098),(1750,14966988897),(1751,68726389776420),(1752,1148557009912447198),(1753,9408852905719624155286),(1754,57179973738535),(1755,123709488275589),(1756,2515291169097210980392989583048770),(1757,68727664771117),(1758,999917878961578119),(1759,2109620692289712716714784967737380),(1760,1040455223679312073),(1761,69826371084375),(1762,745559),(1763,30830486416546749686530052),(1764,68725181423645),(1765,4464566973385440542788),(1766,1013429776952729733),(1767,124808865546388),(1768,712712),(1769,6510329933),(1770,1031448024156119241),(1771,7859069666459330330756),(1772,1035926878462746676),(1773,12876304794493026664514),(1774,20605184100368234344513846969725632540),(1775,262463237744553761983627837444),(1776,2435177404754204606468),(1777,1071983720276615337),(1778,9224371956382669381779),(1779,21763099804354644795244548),(1780,3910970977696532979718),(1781,126459139006569),(1782,495453140125556784),(1783,262474421489161483201370275844),(1784,999917878961954963),(1785,140754468831411),(1786,954848888547090453),(1787,116558701961237),(1788,572024230133956687),(1789,712724),(1790,103915929854108),(1791,55528894382125),(1792,8560329705974398238855),(1793,8560329705974398263431),(1794,119687567288493311217205314),(1795,1139547610426384585),(1796,77078245444448234050519202),(1797,8781690634857772146857),(1798,262473816140686350512724017158),(1799,55528894341140),(1800,8707903660214080315556),(1801,954878033323925636),(1802,37782953658532082238308398),(1803,59380607877137),(1804,3837386685927331012676),(1805,15089756444153316786180),(1806,6375858196),(1807,269899643983874462136911577092),(1808,5839167541),(1809,954875284611965077),(1810,4161241133),(1811,7342691439533838475398),(1812,8389115949),(1813,92367030509653),(1814,1450046),(1815,46733808074805),(1816,981897982156111924),(1817,8560329705973257527431),(1818,1040457421158785193),(1819,468429893160902701),(1820,68723637919792),(1821,1842030525804879918),(1822,2535563670948496279326199804018734),(1823,824256599484260375),(1824,1319612968828518444),(1825,32038674276312695781498884),(1826,68726725238869),(1827,7181320242),(1828,633902378470293661567990120605),(1829,33551491928950896100589612),(1830,59380607868999),(1831,69827377856572),(1832,262470492037476332793191866414),(1833,257522661627091300586346299396),(1834,1026943868463816800),(1835,32946955232168386186657838),(1836,1035941177416278159),(1837,454910297112125460),(1838,68723436593188),(1839,207994783005536658841307095046),(1840,454910296508039221),(1841,8523849781),(1842,69825297104943),(1843,69825297096763),(1844,12818817077),(1845,46733271146532),(1846,262472608100405034161413668908),(1847,3837377684776531107913),(1848,8523726907),(1849,9371981942711529709673),(1850,1013427027637207188),(1851,8302034751047320469649),(1852,1564849),(1853,68726725271643),(1854,15053106172381042032706),(1855,1842020080779714564),(1856,68726724976693),(1857,60480119504941),(1858,108307734503444),(1859,13429788191944442880044),(1860,119688268305299409180672066),(1861,217710416355372),(1862,2028451434957481429006789376000004),(1863,76473782489586229948162196),(1864,119860593524918),(1865,77078356079854138502127764),(1866,1035947774888738918),(1867,69823436013043914066395305),(1868,574474002033251765351130742806),(1869,37782916828106975730901013),(1870,1476534279),(1871,5838905373),(1872,119860593524904),(1873,100067638419477),(1874,10847153946333888954391),(1875,59243416400319521383055493),(1876,68726725247029),(1877,1819512527668027438),(1878,10847153946334090280966),(1879,1008906933187117108),(1880,26575978556),(1881,67623992074276),(1882,9371990951566763212966),(1883,92369446740029),(1884,1135006070466060309),(1885,743153319124181090),(1886,1008905279020638229),(1887,9445881522747994521775),(1888,9445872513896116764834),(1889,71637415024765417651994760),(1890,16617074155171688346079515024168206342),(1891,1139548160047554717),(1892,77380661434351570652512413),(1893,468430991464464431),(1894,3837305613436785328133),(1895,38387305919408949462474773),(1896,490279570148915054280358805576),(1897,619027450555899340452879679642),(1898,1842018981268070406),(1899,3557138452),(1900,368677),(1901,69827176153135),(1902,123156644495412),(1903,9371986446864738533545),(1904,69217755492009348130791476),(1905,1819524076835520565),(1906,14905541237436853338156),(1907,69827176136751),(1908,69826236973103),(1909,10884056434532395089986),(1910,10773348928149528936452),(1911,3837341644433029382212),(1912,77380661434362016550019234),(1913,9298190447976543060101),(1914,623991905946860888497117528197),(1915,122407465870133548290555924),(1916,8560329705972250779719),(1917,6510329935),(1918,9335097462319832473769),(1919,9150598490336890331256),(1920,9445872502350774812829),(1921,1148557009174143166),(1922,262465051428462600009879175172),(1923,59380607877165),(1924,572024230133956655),(1925,463924093772226582),(1926,6715430076285440786460),(1927,557136191468897813023758614580),(1928,2576128494387888620130674825216036),(1929,59380607868976),(1930,5839069201),(1931,1144050653183541335),(1932,8597119579990615269518),(1933,6678523090535292575892),(1934,1148554809748234456),(1935,623991905946996022877976330372),(1936,9335128966624020021405),(1937,1148557008704381135),(1938,9408956494009484279928),(1939,68008718906355283084607510),(1940,4612154448319676489788),(1941,68726724927508),(1942,47833654919175),(1943,262463237744567273882021576708),(1944,1044962118283944007),(1945,262470492369526738817313333252),(1946,77077839584549018143350918),(1947,1062975419631083653),(1948,3136216737647807332357),(1949,38387305766266768036519942),(1950,2576140874392338474293128824471596),(1951,9298226469626132537492),(1952,2535563671855448907461402672087084),(1953,3726688205987186515988),(1954,32038969473756369778688004),(1955,9224371949235441213587),(1956,69825901322327),(1957,837766848812695697),(1958,2400521),(1959,20605184107795874617124120365495451668),(1960,59380607877167),(1961,8523669598),(1962,720662261975318589),(1963,270245116042616837),(1964,20605184107796781495951768475314700316),(1965,495453140528324615),(1966,9445872513895646904477),(1967,436895898602676244),(1968,9445881522748531531966),(1969,77077839584557265688633541),(1970,1153058409308496073),(1971,5704491030),(1972,4161183773),(1973,1121515616441466952),(1974,851279296895164548),(1975,1117018059967373385),(1976,8560320698774204096645),(1977,631419546256495266526410383522),(1978,1040457421158686853),(1979,1040457421494231173),(1980,8560329707621518287023),(1981,70126220951332925597876371),(1982,8781695141206782714022),(1983,1026919682362613909),(1984,981897982156275784),(1985,71335183677961894102442152),(1986,139104060399804),(1987,633902378470208070085325897885),(1988,9445872495206566756540),(1989,9445881522747927412910),(1990,62870489056614781230874760),(1991,1153060609606852813),(1992,307042076661112990063823175724),(1993,2150158270771006118239079124811820),(1994,1153060609606844625),(1995,68009751991577410062631048),(1996,860291444757594268),(1997,77380587431177754084917405),(1998,4685941421315644186672),(1999,222108462858293),(2000,9408884439714383716527),(2001,9335083938325132976273),(2002,9445881510652762808527),(2003,619038331847659695132846284983),(2004,8302016732800721682577),(2005,4899110929),(2006,9187523507530461675646),(2007,8523669591),(2008,1130507972356915350),(2009,74961813071883310419484692),(2010,495453137709432877),(2011,1013429776953188485),(2012,77078356070862884246577303),(2013,92369446412309),(2014,89620667342869),(2015,139099495915605),(2016,1148554809681158351),(2017,633902378470203566485631565980),(2018,1819524075560075308),(2019,76472970724752899894952093),(2020,1026930677478531177),(2021,224857241894961),(2022,109962438058089),(2023,8412688192243150454984),(2024,139650124816510),(2025,1139547610493493461),(2026,140754468757692),(2027,631419546256301607894142754978),(2028,9371986446865275478185),(2029,9335097428777613656148),(2030,972894630655074437),(2031,8560320698775210991749),(2032,262472608100405034158728986628),(2033,8523233532201361793186),(2034,222109872504885),(2035,7859159740101682143365),(2036,1040457422299799716),(2037,9335083949870810767524),(2038,65289853518020263967604868),(2039,824256599484235796),(2040,3837377684772436910085),(2041,120411020501188),(2042,8560329707623531487365),(2043,574474000446768720772995268740),(2044,77078356093389128183595165),(2045,38387305779774816394461188),(2046,77075920906969478210011286),(2047,32989308690452),(2048,70125999545369695016329352),(2049,64381941429492603098791988),(2050,74961259836229473207877752),(2051,1153058409308397769),(2052,118761550667797),(2053,311998371138700355953962106924),(2054,1031444175731146949),(2055,14942191498762626605060),(2056,1126024166355148978),(2057,6308945987),(2058,14315123807345938309124),(2059,626469297182805273467113865372),(2060,3557007368),(2061,77380661434349923600081044),(2062,6510190621),(2063,1220695),(2064,8818012098225100079126),(2065,9445746397715736682697),(2066,9445746397715535356105),(2067,810733704968315012),(2068,631419243951253386574278500514),(2069,9261292464478787043528),(2070,77380587534777040806486216),(2071,77380587629359780612186300),(2072,65894242622850078675615876),(2073,126457260343401),(2074,77380661434325181635248239),(2075,53331683287069),(2076,53331481927709),(2077,1031441426750709781),(2078,20605184100367327650149135997844602908),(2079,9408884439712303341743),(2080,468430992874070095),(2081,1463706163987136516),(2082,981899631222128785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8c3378ea50925 0x5c194504791fe 0x15642798b16a093 0x1d7c6d2504b8ab6) (w 0x23fc823845d0e62 0x36961af888c8ebf 0x413641b829310a1 0xe741cc80250681)) (q (w 0x2160428152a09f 0x414633083e916ad 0x414e07280d90e11 0x38142ad83950925) (w 0x13cc5c35055a072 0x15646e9849307fe 0x10cc81b50578ab6 0x415403990571c0a))) (q (q (w 0x35c38086ff0e1e 0x41442ae44338042 0x17dc1a483b6a06f 0x415659e85a6a0a3) (w 0x48c22f80e51bcd 0xdb4809848f023e 0xda46ee50578926 0x416674f8dc51226)) (q (w 0x1d7a81ece9f2079 0x415a3afc8ff126a 0x1a9c3af8d7d021a 0x1a642ac855b02da) (w 0x24d622f80ee8ebf 0x124c01080490866 0x404c091811f091e 0x5b44218433821a)))) (q (q (q (w 0x3fc23afc75f0d4e 0x41627f8c9dd0306 0x374c809816d0d4e 0x415e5c585590ab6) (w 0x415c82cc9851095 0x10ac81e475f8ebe 0x374c809816d0d4e 0x210447185590ab6)) (q (w 0x1d7e29383af0ebe 0x5b43af82650865 0xa4c42e503d8d4e 0x1d7c06f903d20af) (w 0x17dc4ce475f8a4e 0x8c0128596a07b 0x41762f288a4a0b7 0x169a82fc5e510a1))) (q (q (w 0x113c830c3f107de 0x1d7c1d78902a0c7 0x1a9c2938432a0cb 0x419442e826502da) (w 0x41962ec87ca8867 0xca2833c293075d 0x38453750698022 0x212c070879294df)) (q (w 0x373c6cf86c28f27 0x30c07f4d9f8cee 0x11546cd848ea0d7 0x5f481e506d9b12) (w 0x21fc382506f82ee 0x43c0c387270df6 0x9c410b825104a6 0xc4c136811f1dae))))) (q (q (q (q (w 0x21fe16680e10632 0x21fc83280f91b9d 0x177c00f8191207a 0xf0c1a482931bb2) (w 0x37c3af84331bd6 0x3d5e7ab8124a0e3 0x21fe16680e110fe 0x93c340903b04dd)) (q (w 0x414293848ea077 0x25ec341829108aa 0x2e8414850738d32 0x407c6c44ba18cf2) (w 0x41b25d0d03b1742 0x2e84082811f01aa 0x6e481d90730dee 0x154c342903d02fe))) (q (q (w 0xf0c1498dd920de 0x18a406f84890866 0x73a5d0c75f1bd6 0x19c0d482911cf2) (w 0x47c092832b020a 0x166c6e780d501e6 0x21fc8328ba10cfe 0xa4c6ec90710bbe)) (q (w 0xf0c2e884330692 0x2e8606f875f1bd6 0x169c2d7817f1b3d 0xd241498dd91742) (w 0x174406f8deb0786 0x10cc83384330ebe 0x25ec7ec40df81be 0x1d7e06f88208867)))) (q (q (q (w 0x35525d0ca8b105d 0x21b440a810d2042 0xd8c5d08d9f8fb2 0x1cfa5d0cfcd1036) (w 0x1cc456c866507c6 0xbfc6f481a50486 0x19a4025891d05f6 0x341454785b91b86)) (q (w 0x209c41784090c6a 0x1bb47e68363102e 0x20943af8ba11036 0x10267d7882e8097) (w 0x3e541ae847b0765 0x1bb46cf880f2036 0x17ec20484bf0d32 0x176406f88210d0a))) (q (q (w 0x407c68044098096 0x12c06f88210812 0x90c56c404b904a 0x203e06c8bcc8813) (w 0x5e43f08a790521 0x1bc5ee4a7982f6 0x124c06c85509743 0x4346fd8dd11fe2)) (q (w 0x24e41b68de08aa3 0xdb42494bcd955e 0x117c6a14bdd821e 0x23342bf85509a87) (w 0x36477b4d9f90e6 0x3fc45e64de184a6 0xdb40d287351bc2 0x15fc4228aaf1272)))))) (q (q (q (q (q (w 0x11746b68eea9bc3 0x146c6cf88ff208e 0x21cc6f086330dd2 0x235434c9041119a) (w 0xa4c42b4d6d85ee 0x37c6b68edc9b3f 0x1cc482385509adb 0x21cc2bf8d430dfe)) (q (w 0x33547294e79919a 0x379c6e84e5386c6 0x13848054eeb90e6 0x37fc33a826d0552) (w 0x42412980d9017e 0x39e47298eeb08be 0x2334439857f0d4e 0x2fe2bf8ff115d2))) (q (q (w 0xdb43eb80471ba1 0x33ec33140bf817e 0x84c11e8639138e 0x1fdc7b487c7017e) (w 0x3abc06f88d50d32 0x2fe06f8d6d10ae 0x146c086888d0aa1 0x15fc6f086330dce)) (q (w 0x2f32154d04105ee 0x60c1548607101e 0x34bc37686151952 0xaa66f5857f108a) (w 0xcb434b8d670909 0x6041338b8303b2 0xbe406a8dbf1cae 0x23d42bf8dfb1b8a)))) (q (q (q (w 0x211435390410552 0x12c6f580bf0afe 0x349430a8d2e84cf 0x394418c42a9911e) (w 0x15466e284e185f2 0x41042a890571085 0x257c43882bf07ba 0x211415486990dda)) (q (w 0xa4c42546978afe 0x99c34b888d90ca 0x37ac02580bf0552 0x1a5e5ce895e84cf) (w 0x2de416082691b7d 0x37ec6e283170626 0x2fc15490410afe 0xaa61338deb0096))) (q (q (w 0x22325e6c1651ced 0x2fc13382a90d2e 0x2a3a05fcdeb0096 0x36407286331bde) (w 0x4346fd8dc51aaa 0x1bb446c87fb10b2 0x23844af8d2f041a 0x20fa133c0df1192)) (q (w 0x18bc1ee8267185a 0x2384697895f041a 0x12c06f80bf1192 0x40f205fc9851bd6) (w 0x35a2133cca10cfa 0x133c0868dfb2012 0xaa63428489071e 0x1214782845511dd))))) (q (q (q (q (w 0x374406a80d901ca 0x22361a4810d1bf6 0x233443982a9112e 0xaa606f8edd01be) (w 0x1ac477c66f1ca5 0x37ec6e88d6901ca 0x30b60868cc7021a 0x29e442890351eb5)) (q (w 0x91c17b8d011bce 0x331c06a80d901ca 0x37ec6e883190626 0x1bb44368489021a) (w 0xaa4616895f057e 0x2292663c0bf0096 0x331c44788f5111a 0x22364c280bf185a))) (q (q (w 0x1ac037832111dd 0xc860868dd11ad2 0xc8480f8d012099 0x12c05f888d0552) (w 0xaa66a983bc817f 0x124a05fc5d9017d 0x146c086855107fe 0x2c441ee82fd0cc2)) (q (w 0x25ec31786970c66 0x238c43d885b1aaa 0x1854376886d0ffe 0x23ac4af82bf1a5e) (w 0x154606f80bf1196 0x1a5e420829310b5 0x3cba2a8c9850aa1 0x1ac03780d905f2)))) (q (q (q (w 0x37446fd83130632 0x354680889a911b 0x3c041098dfb111a 0x238c43d887f0f96) (w 0x154437685870ffe 0x2fc465895f057e 0x12c475869701be 0x37ac2a8c985017e)) (q (w 0x1e4403b82a8911b 0x99c7f984650322 0xf0c25f83491942 0x232c2a885d1111a) (w 0x12e06f804b017e 0x124a05fc67f181d 0x118c49042679b4a 0x15461d7804a8553))) (q (q (w 0x15443af80df1b3d 0x19f42f88d8e81bf 0x223611c82368ebf 0x205441786ed127d) (w 0x37c2a8804b0fb2 0xfd436148ef930a 0x21943768ebe927f 0x29f453c89b50526)) (q (w 0x3f4253cc489057e 0x12c4c28a7912be 0x12e477855101be 0x37e0cb83550b59) (w 0x20aa2a8c229039d 0x369c41048ef8096 0x154c7ed4a799036 0x29e42fe804b02da))))))) (q (q (q (q (q (q (w 0x29e44fc83ae94f3 0x25f478848ef91de 0x29e643e882e92fb 0x199c33082430f11) (w 0x106c3284c2d9cae 0x3ec4258822f0b8a 0x331e37286e70cf2 0x33ee2f0833317f9)) (q (w 0x34962a284b90951 0x177c44e87f911b1 0x2c426b3c8270bca 0x23c43768efd12f6) (w 0x17ac14988431506 0x182c40186050b06 0xa4c4134d6d8a8a 0xdec2f885ca9b1f))) (q (q (w 0x369621b8b429b3f 0x2fe65fc86df0b99 0x21746dfc297104d 0x37fe25d8f1c9bc3) (w 0x2d0c21b8d6d1199 0x359c41387f9113a 0x238c6f088ed11b2 0x236642e88bf11ea)) (q (w 0x22741bd84b91d2d 0x109458088af0666 0x2f1c19688e31686 0xdec03f89109acf) (w 0x10dc21e889d0f56 0x359c4668b43084a 0x22fc4138bc7065a 0x23b23d5c8e311b2)))) (q (q (q (w 0x1eac46c8de10bbe 0x236627e86b28f57 0x2d0e302860b1505 0x17746d24bc791e2) (w 0x1eac42e8dbf11da 0xdbc307875a9acf 0x17642d985b5009e 0x181c0ea83c51ace)) (q (w 0x21746df88ed0c12 0x200c6ab41d58f56 0xf162a28b110d32 0xf12307c6ed1aad) (w 0x15143768b110612 0x363c5418842878b 0x182c30283c511e2 0x12a21e2c85d119a))) (q (q (w 0xf123d5c4610966 0x75647a88bf03aa 0x3540748ca3115d 0x182c70e86cc878b) (w 0x210c1e28b8b0c0e 0x22fc0ea86c71b1e 0x14b45c543c590ba 0x1154258460b8d8e)) (q (w 0x233430581d49acf 0x181c69a41d5878a 0x268423a43c58c12 0x182e2f685c68c13) (w 0x263269ac6151505 0x18c0da4d6d8a0a 0x306a0dac5c90b8e 0x5140984d8f8dda))))) (q (q (q (q (w 0x4c636080c90562 0x36fe1e783d308a1 0x1a6c6df8ca11f29 0x175c5c14dbf88c6) (w 0x29d47ca4e778666 0x1a6c1e788709cf3 0x1b0415f89989d2f 0x59c2ba4eaf8d36)) (q (w 0x1b1275fc571089a 0x15d475f8145167a 0x1ecc31a85d9084a 0x306c2b8844d0f52) (w 0x3abc3d18d0b1b82 0x5b42b883d3089a 0x3ac1668b0e9d5f 0x1c4074812481d7))) (q (q (w 0x3b7614485c89d7f 0x3bae7b48ed71d15 0x1c0477582931075 0x494595806f00d6) (w 0x1f140718855103e 0x5b443788bf112a 0x4c60988d289dd7 0x5947758ef79a16)) (q (w 0xf3c1e98eaf08a2 0x3abe2ba85710d36 0x342c2ba869b0261 0x231c2ed8b488263) (w 0x18bc66e8ced117a 0x1b0435e8615041a 0xf4c09888c3112a 0x15c4212869b079e)))) (q (q (q (w 0x230a775ceaf02da 0x1a6c7758e791dee 0x3abc0b685710aea 0x229c78a88929cf3) (w 0x502757cdbf0f42 0x120441d84ed05c2 0x3bae34d804b08c6 0xc4c45b82f71621)) (q (w 0xafc77588a7130a 0x4c42ba869b0d82 0x3a7c3e14eeb9cf2 0x41ac2764ef7914e) (w 0x3bdc2318481196e 0x3abc0b28eeb04ca 0x39e42ba85710d36 0xac40a041318262))) (q (q (w 0x1a6c231848109da 0x3e542fa881c8283 0x50445985710d12 0x15d434d81310d82) (w 0x26643d041319cf2 0x36fc34d86c1057e 0x39e42b88131089a 0x48c5fb839c8263)) (q (w 0x19cc1298ec48283 0x5ec0be86828563 0x18e031829097ef 0x36fe40d8a570249) (w 0x39e641c816d1075 0x1dea757c04b1039 0x12a2762c04b02da 0x36dc7f64eeb86ea)))))) (q (q (q (q (q (w 0x408a788c4610966 0xccc5c14f2f8a86 0x16a41038d469fa3 0x3f6e0b6881e9fb3) (w 0x3bae2a184b91dd5 0x1b1423b8615139d 0x3f8a7f6ce2f057e 0x3f8e2c185cf02f2)) (q (w 0x3cba804ca571035 0x3f6c40e500b8972 0x2f440b68d3c9fb7 0x12a433e85cea037) (w 0x408e33e84a8a043 0x40d620880170715 0x6c1ed83251601 0x112c6e68d3d002e))) (q (q (w 0x33462a18cd09a7b 0x45a6e6c53f0261 0x176c70c503b8016 0x19141c085c69c33) (w 0x4540898324a07b 0x2544798848ca08f 0x48c010811e9e63 0x2dcc5af873ca09b)) (q (w 0x23962a288e4a0af 0x47c092804516f9 0x1a6437b4b7d989a 0x73a626c6c50d86) (w 0x41960c885ab0066 0x419e2c185e70b8d 0x2c8a835d00d08fd 0x1202591c6790d16)))) (q (q (q (w 0x944d7506d8d02 0x49423c8475008a 0x1242db506f823e 0x41c63ef8123008e) (w 0x34a839c0fb1945 0x34e234825f0226 0x41d619383290951 0x14143bd8bbf0039)) (q (w 0x2eac092401d89fa 0x21540b688529757 0x1d0c3c18624a0ef 0x1e0e2188b188c4b) (w 0x16aa58cc52518ad 0x1a3c70a50798bce 0x392c330507b8d22 0x2a3c58f8492a0fb))) (q (q (w 0x19b469a85ae951f 0xb3c138826d02fe 0x5b402588a8963f 0x5e40be85caa0ff) (w 0x420e3f9837b2103 0x42162a585491c61 0x39e641d804b1cf1 0x7bc1b787570e79)) (q (w 0x39366548ad91c9a 0x173a843c6350f21 0x1fea844c17d02f2 0x17bc3b6508b8b56) (w 0x423e3758f8aa11b 0x5400780190ed9 0x424e2308bf6a123 0xe7411c8c430fb1))))) (q (q (q (q (w 0x5e40bb84371bda 0x3bbe1f28eee9887 0x425630b865d209d 0x424a84bc3e90ed5) (w 0x151460550998d32 0x42762f587faa137 0x422284fc5f10ed9 0x5dc2d450a186f6)) (q (w 0x189c2d650a382fa 0x5f40bb8345214b 0x10742108d82a14f 0x42a61b387009b07) (w 0x12c2855c45b08e9 0x10441c550ad8716 0x42c651f8474a15f 0xafc3ee8bff04f9))) (q (q (w 0x203418989f51ade 0x640048ec50ef6 0x5dc00a800f02f6 0x5dc2e14bff85ee) (w 0x2ecc4b445c382fa 0x17ac32883fd1b72 0x1f64121823d07d2 0x268c26a8ded0cc2)) (q (w 0x200c3f281e113d2 0x10dc2c385d10c66 0x423c5cf8be8a167 0x7843308617101a) (w 0x3c00c8773086e 0xf2c317908f802a 0x17d42f786510c9e 0x17443ec81e103ba)))) (q (q (q (w 0x1854847464f8c66 0x10dc33085e10b0e 0x18c2847c5b10bc2 0x1e3a85ac5a90b86) (w 0x5dc40250b7852e 0x1a6437450b982fa 0x204485dc6e70df2 0xbdc28d86330d92)) (q (w 0x200c3f2892c8d93 0x310c524909ca17b 0x42f41fe84050ca2 0x1a6484c86e90fde) (w 0x135428d81e11022 0x90c3ec82f71346 0x19841f48ded047a 0x1e344f484370bca))) (q (q (w 0x5400c800f1d8a 0x1f945f383d49887 0x42cc85143d59006 0x1be430b86e70ff6) (w 0xf544088c43101a 0x1984121861507d2 0x154c17b86c91bda 0x27a44d1851b086e)) (q (w 0x6400788890bca 0x2d1c4b443d5802a 0x2d8c28086ad0d93 0x135418988030fca) (w 0x2d1e18b823d0486 0x1f7413e82931e19 0x5ec3ae8eab0586 0x1f940bb8015001e)))))))) (q (q (q (q (q (q (q (w 0x1fba621c2bf1006 0x42e484c87731492 0x22043308811065a 0x6420584050a52) (w 0x3c3621b8015001e 0x18cc84490871021 0x1dec81b835d2132 0x310c28184fb1dde)) (q (w 0x2034762878d1e1a 0xc5c11e87d9168e 0xc4c4d189e909aa 0x5400780190bca) (w 0x2d1e21b88030fca 0x422a621c2970ed9 0x5f40bb864f211e 0x64621464f8c66))) (q (q (w 0x193a621c015001e 0x426460d83cb06ae 0xe3c40886eb1b62 0x2024293878d0a36) (w 0x3c00c8791168e 0x1722327c52d002a 0x540078019211a 0x423260dc17d02f2)) (q (w 0x3c3600a800f0032 0x1a644a0849717ed 0x306c78690811412 0x64293878d0c9e) (w 0x20240f08015001e 0x193e21b855b168e 0x203260dc2990ed9 0x1f72327c64f13ea)))) (q (q (q (w 0x64007864f1836 0x193e5a38809002a 0x1e3c3278c4307a9 0xf5600a800f0032) (w 0x42d2327cd870b9d 0x20260be817703ba 0x2d1e3a9872f030d 0x306e197861d1219)) (q (w 0x2da2786c5e50011 0x395a843d0a1083e 0x25c45c6821d0d26 0x15fc309858f0d96) (w 0x1d9423f8773065a 0x118425a87e50a36 0x1e4431a85d907fa 0x641ea87eb210e))) (q (q (w 0xdd42548015001e 0x11841ea87eb096a 0x3b143c690991022 0x421e00a8019001e) (w 0x421c1ed869b2125 0x1e341ea87eb19e6 0x6400788891d8a 0x10048375087802a)) (q (w 0x119c34d8bf6a113 0x640078ec50f1a 0x2dfc72b508b802a 0xf5440187e51c9a) (w 0x25c442286950d26 0x1b2c33485b3009e 0x39362ec86130c6a 0x1d6c3b08ed51ebd))))) (q (q (q (q (w 0xf6c1fe836f0eae 0x13c72687fb214e 0x19a433586930b66 0x200c3f286cb0c26) (w 0x5476283d50fd6 0x18d42ec800f0032 0x3936408852d2116 0x1d6c39f8ed509b9)) (q (w 0x13c202836f0eaa 0x1f9449c8783155e 0x1f72557c3d51006 0x3540748fbd1a76) (w 0x36e269dc17702f6 0x11d426e855509f6 0x119c1ed83fd1a76 0x1fec8538bf708aa))) (q (q (w 0xf543f587e5155e 0x64007878d0d4e 0x17dc3b64aaf802a 0x115423b832d0b56) (w 0x1fac0be817717ee 0x5400c800f07aa 0x16ca7afce4d0d32 0x3d7a61fc5b5187e)) (q (w 0x30fc2bf87fb1a76 0x200c3f287610eae 0x156c2158d9907aa 0x17647268699155e) (w 0x3c00c80151d8a 0x1764557855909de 0x3c7628e4d0d32 0x1ca557c0150032)))) (q (q (q (w 0x11546be8477004a 0x11434c83d517ee 0x2ddc38a8125023e 0x39346cc8d3b20de) (w 0x18dc3f288030bb2 0x427c8414aaf955e 0x421c3f78aaf0ffe 0x22241ea87eb1d8a)) (q (w 0x1ffe00a8019001e 0x1f64557c2930f1d 0x6400787dd17ef 0x38142474d3b802a) (w 0x1d3c3f98e7f1c9b 0x121c19e84b50ea6 0x1644280832d0cde 0x200c3f28b070b2e))) (q (q (w 0x64007877b0fd6 0x43c7264753802a 0x12d419e87f30e9e 0x26543358501171e) (w 0x9a451d8abd0d6a 0x39406c877b0ea6 0x177c30b8d3b01d2 0xf543f588030fca)) (q (w 0x3c44487ff101a 0x1d4e06a80150032 0x23cc1e484f11811 0xf746c484551202) (w 0x1e442d686150c62 0x35dc7f483490fe6 0x3a407280d90ef6 0x54007801903ba)))))) (q (q (q (q (q (w 0x200c3f2817d02ee 0x35ea479c0d5101a 0x1a34328881117fe 0x18c435883cb0d16) (w 0xd243f985ad0c2a 0x7840be81dd1aee 0x3c444880d0aa6 0x17a42e880150032)) (q (w 0x5ec13e82bf1012 0x206452041dd82ee 0xafc0ee87ef09fa 0x1fec47987dd04fa) (w 0x5dc0bd80d50ea6 0x20341ea87eb02fa 0x1aac136417d8ffe 0x6455741dd8cda))) (q (q (w 0x1f8a1eac015001e 0x1e3c1ea82911cd2 0x5e40bd811f020a 0x3c3ff880d02fa) (w 0x5f684880150032 0x2f0a1eac45508ed 0x5f2355c183148e 0x3c00c878f1886)) (q (w 0x1514563417d802a 0x172478e8a088ea7 0x42423f5c5e7153a 0x540078019216e) (w 0x1b1461d8f888fe7 0x40b407f857b0296 0x545fb47fb90ea 0x31723ffc00f0032)))) (q (q (q (w 0x28fc54b4809865a 0x11c435a48198a16 0xc4c71f878e91e7 0xa4c3b64a3f823e) (w 0x3c00c878e9483 0x29f408c4a47802a 0x20341678a4702f6 0x22243ff87e31d8a)) (q (w 0x640bc800f0fe6 0x28fa08cc0150912 0x54007817b0032 0x257c40647f382f2) (w 0x3a43f982bf059e 0x3c3ff87e30fde 0x5f43fb80150032 0x12cc5aa87f28fdf))) (q (q (w 0xb3c230817d0fee 0x1e343f79099101a 0x543ff87e30232 0x4823f7c019001e) (w 0x12cc3fd47f3808e 0x48c06c900e901b 0xa44082811f209a 0x1ddc186878f1fca)) (q (w 0x79c0f0817902f6 0x1fbc40888030fca 0x6400787ff0fc6 0x1fb4503417b802a) (w 0x1f64226807f02ca 0x2ba411c87b50f2a 0x7844d583011ed2 0x4643c6817d0fee))))) (q (q (q (q (w 0x1ffc3f187ef1022 0x5ec00a8019001e 0x46625d84a8802b 0x3a40bdcaaf0fc5) (w 0x36cc082811f0eda 0x15143d5877b0652 0xed20bec015064e 0x5ea0f0c4a91b5a)) (q (w 0xa4c3f141e7920e 0x13bc4b4878f0582 0x146c2ad85590856 0x36640f381050962) (w 0xca4193831b0ece 0x1db411e82430626 0xf440be87bf062e 0x79e00a83d7079a))) (q (q (w 0x47c4d181051619 0x2e6c25a80d50eee 0xca4193832508fe 0x5f43df87b5802a) (w 0x541eb83cd07a2 0x27ca0f3c1e70ef6 0x268c3bb47e58dd6 0x12c4256851b096a)) (q (w 0x1fb600a8329064e 0x12a23f7ca410fc5 0x744f447ff93d6 0x12d469387770f0e) (w 0x95c19483250656 0xf440be87bf0f1e 0x1dde00a83d7079a 0xbf43a18b271801)))) (q (q (q (w 0x1d9c00e897305f2 0x1efc0f383250636 0x5f41eb83cd07a2 0x1dde3bb877b002a) (w 0x1e1a401c2571a4d 0xca43c788030eee 0x743ff80150656 0xcac3c788030f0e)) (q (w 0x1efc1948327064a 0xf5c1e683d102fa 0x287c243401d802a 0x28bc3da877a8eef) (w 0xf341e8817d0f7e 0x743f1801507ae 0x45c14186828f6b 0x1a6400a83290656))) (q (q (w 0x39b23dac7b50f0e 0x3a476b855b164e 0xc6c3b387ed0ef6 0xf341e8817d0f7e) (w 0x146c00e87e307ae 0x1ed425882fd05f2 0x79c00a8329064e 0x1e443198e0a803b)) (q (w 0xc9c19589710da2 0x306a0f3c76d002a 0x3a43f747b58a0e 0x1efc259877b023e) (w 0x12c483a81050a5a 0xf4419383d70a36 0x1e2c00a8329079a 0x79a3f6c78f003a))))))) (q (q (q (q (q (q (w 0x743c587ed0602 0x39c383401d8f1e 0x8bc32941e781b6 0x120a3f6c5cb0b8e) (w 0x1d5c61f47ef896e 0x2eda503c7610fff 0x26cc5db4805900a 0x46251fc5d10bbe)) (q (w 0x19c0f04a478a8a 0x78625681050246 0x222254bc5f31365 0x11fc4d984c31d8a) (w 0x379a586c32b0bee 0x49408f90710212 0x148c4b44b8f8afe 0x13c411f8245176f))) (q (q (w 0x31c441486670ab6 0x13c45db423f887a 0x15742ad821b0a02 0x2e3a122c6610cce) (w 0x3fc45b58de701b2 0x1e442bf8b8320e2 0xc9421284311222 0x8fc3ca807f064e)) (q (w 0x3b143c386171d02 0xc6c00e8bd10bbe 0xf441eb8f810ece 0x8fe3b68015079a) (w 0x8fc333894b0489 0x177c740831b0ece 0x2f4476287870c2e 0xf5c1e683d1003a)))) (q (q (q (w 0x12fc44487bf002a 0xf441eb8f810986 0x8fe2378015079a 0xf4400e8dfb17a1) (w 0x35400a83d7079a 0x2c343b9823f090e 0x745e88329064a 0xf341e883d71f02)) (q (w 0x1e3a11fc76d002a 0x22122c5d91da2 0xc941958889147e 0x7480d877b17a2) (w 0x541e883cd07ae 0x131451787be8637 0x1e1c3bd8f810636 0xf5c00e823f2036))) (q (q (w 0xc6e00a83d1079a 0x2f4419382450011 0xf341e883d7003a 0x8fc3bd876d002a) (w 0x1fc5388794848b 0x91443485f90772 0x8fc80d87870636 0x7419383250eda)) (q (w 0xf341e883d71f02 0x174c004423f802a 0x5ee11f817a848b 0x11fa11fc2570d05) (w 0x5ec3b6431b8986 0x1d9e0868d6882f7 0x1db2245c48b0ab5 0xb645354773a16e))))) (q (q (q (q (w 0x2af44028a828f23 0x9b4138866d02fe 0x18d46824795859e 0x121406a8794900b) (w 0x1dec19483250656 0x3b143c385e50012 0xf341e8801d17a2 0x1dcc444801507ae)) (q (w 0x3c244b4417b82f6 0x143427c82c905b6 0x1f8c557876c8593 0x6ac300417b82f6) (w 0x123216dc5cf0b8e 0x337a195c45d1cf6 0x14fc66f43d18a86 0x1e5633584908f0f))) (q (q (w 0xe0434184eb0035 0x397c09248298b06 0x345c5b34a3f8246 0x160c149819701be) (w 0x9dc4cd85ac94d7 0x354423282ba9337 0x2c3634f9010955f 0x26ca5b5c6ed0261)) (q (w 0x19ac4de4b8f9b26 0x24fe33b893e976f 0x27646fc82c91579 0x1aba164c6170d1a) (w 0x36437f4bb7976e 0x15fc422831497ef 0x15fc4228c32862b 0x6147a68072908b)))) (q (q (q (w 0x3052002c0050006 0x2ce25ffc5ed06ee 0x21d2600c4450896 0x1a2243ac4c119d6) (w 0x24a433c83f518b6 0x11ca494c481090e 0x1ac72948c19182 0x14042ae4c0980de)) (q (w 0xf42d1819e982b 0x32dc1a4819e9867 0x3dfc2434c4388fe 0x3f72619cc330be6) (w 0xd246954c5b807a 0x316c0cf8c431866 0x2dc20b80ac833f 0x30ce2918492882f))) (q (q (w 0x1fba621c66d1579 0x1fbe230803d0072 0x194a62dc29710c9 0x316c47d4c5d83b6) (w 0x63c4174ceb905e 0x35ee3b288b69a77 0xe0c34184e71671 0x337c653859d069e)) (q (w 0x212a1c1c46108fe 0x1bdc780459d859e 0x1bc380873d0426 0xe0c2598ed7024a) (w 0x20443c580ff0082 0x94c342888f11ea 0x21942ce88fd04a2 0x9c4137824f0072)))))) (q (q (q (q (q (w 0xe0e0bf80d51096 0xe0c07982cd0fa9 0x22dc69d884b04e2 0x35ec4528ceb02fe) (w 0x107c254438381aa 0x411c432459d8b8e 0x12ba69dc8111673 0x25b26c9c41b083e)) (q (w 0x28ca6d6c8b70706 0x235419684b106ba 0x35ec4528dad0966 0x2352705c8b708c2) (w 0x35ec4528e0b02de 0x41746d688b70966 0x2d026bdcceb1af6 0x2e6a5a0c70100d6))) (q (q (w 0xe0e45b83831af6 0x21945a5c1131695 0xe0e1c1882f0322 0xc3443281ab0521) (w 0x36b669b88ea9af7 0x382e4758e731a6d 0xf2c1e7854f0955 0x97c18682909c7f)) (q (w 0x76c0ef83870f16 0xa4c2a781a10962 0x34ec4328dad0356 0x2bc41ac83cb079e) (w 0x5fc4b684b50966 0xf419688e108c2 0x76c0ef8d7a861b 0x1e2c60280c50342)))) (q (q (q (w 0x118440884ad070e 0x382c186847d007a 0x20bc19688e102fe 0x2ce445b8ceb0706) (w 0x373a186c811007a 0x6ec3c58d9f0182 0xdec1dc803100a6 0x2bc473984b5177a)) (q (w 0xb3c13841bb8ba2 0x22dc186840e8a9f 0x1e2e540826e881f 0x2e52408ca810249) (w 0x9c412982cf0e02 0xa4c42587930f16 0x5fc230888f0236 0x135403583370662))) (q (q (w 0x22941cb855b0aba 0x20bc18688e1096a 0x103c25988d50706 0x2a0408f440f916e) (w 0x11841868811081e 0x1e2c3388593116e 0x11840bf82931096 0x20bc18681bb11c2)) (q (w 0x6ee45b8ceb0706 0xc360fd81f50631 0x305a0ddc1bb10c9 0x185c47e438388ca) (w 0x6ec46388b70096 0x2244492440f99d6 0x85c3a08707021e 0xfa418683190626))))) (q (q (q (q (w 0x94413880dd01ca 0x63c42582cf04a6 0x23d420788e1105e 0x12c47e817f111e) (w 0x33ac0dd88c7116e 0x103e149882e84a3 0x19b41288a831096 0x231c45b804b11fa)) (q (w 0x9464328ceb0376 0x336c425840f10c9 0x12c47e817f04a2 0x22dc67581bb118e) (w 0x5344c981528377 0x17bc40587fa84a3 0xa7414d86f113e6 0x6fc041440f9b6e))) (q (q (w 0x4c04e80b10522 0x37f40b381ff1532 0x1a740a582ed1e22 0x1af43628df30af6) (w 0xf2c6db8c3b0902 0x2c047e783f707de 0x3d620b3c461081e 0x14fc69442ed8852)) (q (w 0x1e2e2c19078881f 0x3a9a3c9c0d90e0d 0x3d4240481186aa 0x7bc138492588ca) (w 0xbd4833499383e2 0x9a47a742f58b06 0x32dc813840e95e3 0x2ce623384b30902)))) (q (q (q (w 0x1b8414385bb15a1 0x1b9a5cac5450dca 0x2b5c5238c51050e 0x3d945ca867919fa) (w 0x2e562a284bb0dde 0x305e27e8b370ab9 0x42675c07f0f31 0x6225e5cbcb06ea)) (q (w 0x3bf46cf87e31496 0x37642c18f771c06 0x292e2e88aed1026 0x1fb41e5841517fd) (w 0x1114718460b8c16 0x8d404e4bff8896 0x35ee3778fa49a77 0x25126d6c8011081))) (q (q (w 0x25ec4184df38bf2 0x36645bf8a069c17 0x1ffe3ff873c940f 0x1202726c00b01fd) (w 0x2e7435f4e53a04e 0x45408987e28d7f 0x203407990269cbf 0x1bc46db816710ea)) (q (w 0x14fc5ff41678976 0x20360b285750af6 0x291a734cc130fc5 0x291e33c8cfd18a2) (w 0x186c56c81ef1951 0x39ce1c38ca698a3 0x3b1630b85d31705 0x36b61ae837b1b59))))))))) (q (q (q (q (q (q (q (q (w 0x1a0a784c4e90575 0x30406284ab09ce 0x160c23084811e9b 0x3d662f288369e9f) (w 0x19c0914f5f8eca 0x3d7e7af8aec9eff 0x98a516ca2d1ee5 0x329c341865303c6)) (q (w 0xe1c27390850b9e 0xf3c2308ce719be 0xe4684881299cf 0x339c3f183550906) (w 0x120e2c184611e9e 0x41aa673c5eb1025 0x1672241c4610906 0x1184241838119ce))) (q (q (w 0xae427644838b06 0x403434f8683150e 0x160c516818d0b56 0x29344254a2d8bd6) (w 0x118481e8a2c99cf 0x5bc67385eb0b06 0x20dc259883d0fba 0x380c7fa87e3096a)) (q (w 0x204c2f585830906 0x28b65b289688907 0xe2a673d0850955 0x24227c0cc491a32) (w 0x165a484c51b0602 0x185c0c28b0708e2 0x3bcc39e883f0e56 0x90c42186a71766)))) (q (q (q (w 0x35400f8813047a 0x34ee2108d3a960f 0x49c779c2f902b5 0x146c295897f12d2) (w 0x134c2338d990ab6 0x11242268e31107a 0x212405884250886 0x47c4eb8089160e)) (q (w 0x20cc6f3810b0086 0x8f412182391086 0x204c123879900fe 0x7c41c8b2b106e) (w 0x156c29583c8960f 0x38c441e84d31b32 0x10942218449089a 0x42c04487090162))) (q (q (w 0x2c1c092812313ae 0x20cc005801f1a76 0x1e6403f82391086 0x2cac41b8813048e) (w 0x1ac3804b079072 0x5047dec06f1f4b 0x11046e08e309f9f 0xd242c189b29fbb)) (q (w 0x104448f89169fd3 0x1184254491f882a 0x19f454b500f896e 0x40462618ccd0692) (w 0x8f439e874f209d 0x20cc5af8e4b1286 0x187c26984251086 0x328441b85db0c3a))))) (q (q (q (q (w 0x185c41f8a0b107a 0x33ba80dc83908c6 0x3fca833c3d30a7e 0x406c42384c11352) (w 0x328441b85db084a 0x185c41f8a0b107a 0x3b924d4c83908c6 0x12cc624884b0c6a)) (q (w 0x220c1b0883b0eba 0x328441b89a906ba 0x187441f8a0b107a 0x210c419861f0c2e) (w 0x16c441c846309a6 0x220c624883a9353 0x37a42db4ee586ba 0x19a43ca8045047a))) (q (q (w 0x1abc1ce866705a6 0x176442186b516be 0x339c03090aea037 0x3b9480d883b1892) (w 0x212c2d8883908c6 0x17644d484251692 0x406a83cc3cf106e 0x41e4259883b1106)) (q (w 0x20e42128837089e 0x26a42d883cf07a6 0x282c787883ca037 0x26a421285d92036) (w 0x3c745a4884a9e1f 0xeb62608425075a 0x419c41d88830731 0x10941d68b49906e)))) (q (q (q (w 0x13047f9832d0b62 0x20dc650883e875b 0xeb480dc5db0ba6 0x282c41e43ad88c6) (w 0x26a47878847075a 0x3b1441f43ad9072 0x113c18d8349065a 0x26a623183cf07a6)) (q (w 0x20fc787c6171705 0x16c42128b491942 0x118c2608ff3065a 0x26a623189a92036) (w 0x20fc3cc86171c2d 0x17642128ca1089a 0xf241218c2e9693 0x30d463b8667005a))) (q (q (w 0x15fc30b8ca91706 0x10944218833107e 0x2d2441b85d909a6 0x1bcc4064c2f88c6) (w 0x20ec2598b391dca 0x109419683991c32 0xf4c22888370d4e 0x17642318b49079e)) (q (w 0x20e42d889a9108e 0x940359042901b 0x3864777839d209e 0x12cc41d888319aa) (w 0x30bc2c3880d08fe 0x10944198b49106e 0x211c2ec85b108c6 0x203641c83ad1352)))))) (q (q (q (q (q (w 0x379a617c4251911 0xb41218a3f000a 0x201c5c1866720e2 0x1d9441f86170afe) (w 0x10944198c2f1076 0x20e44d488470bb2 0x114c04f844f071e 0x20f428283d3079e)) (q (w 0x7921d6c3ad101a 0x30c78841e58c6a 0x3e52061ce791a16 0xf4c22786f70eca) (w 0x1b0a229c69b079e 0x12040618147167a 0x18d422984b31a16 0x1a6c23184251096))) (q (q (w 0x30e4238e790bb2 0x12d47f983a11891 0x30c8428d8f089e 0x212449388471cf2) (w 0xf4c41c85b1075a 0x1bb422740c3879e 0x120c842887116d2 0xf3c1e988391cf2)) (q (w 0x3f9c57d41478d3e 0x28ec57d8165057e 0xf5c50f8487065a 0x2b1c3c381050192) (w 0x185c22784510966 0x421441f84ed16d2 0xf4c3ee8f5f0906 0xeb634f8463079e)))) (q (q (q (w 0x2b4229c0671ba1 0x94417781ff013a 0x2c0448fe701f2 0x185c7a88c2c85df) (w 0x14dc4188a39107e 0x117c6a188130922 0x37ec82680ef1766 0x1044218833021a)) (q (w 0x4b40b282ef0fc6 0x1b1c26984250272 0xf4c228844f0d3e 0x21241d6883b079e) (w 0x20e40618841028e 0x1b942b5848085df 0x2c07f8d6f05ee 0x113c34f84630026))) (q (q (w 0x11463dc83cf07a6 0x160c6a582b91b55 0x18cc3308617107e 0xbdc40986e50dd2) (w 0x1ee422883891ade 0xeb41e9842505de 0x30c42081471092 0x1a7c41c846309da)) (q (w 0x142c4eb90b08187 0x41ba0a3c13905aa 0x20f2177c84313ae 0x292c73c43ad984e) (w 0x39e2228c927108e 0x201e49388470eca 0x26c2406c52d1079 0x27ea438c6331afe))))) (q (q (q (q (w 0xeec25789a980ce 0x28e649388471cf2 0xeb251fc5f71025 0x249c4238e790972) (w 0x2fc7bb817a875b 0x1a0c02f80cb051a 0x270471884671b22 0x160c2f485cb0c8a)) (q (w 0x211c73c837b1afe 0xae205fc699124e 0x36442768683051a 0x421434c8e3108ce) (w 0x32e49388471cf2 0xa36340828d0961 0x2c42d580370651 0x6f40dc81bf0352))) (q (q (w 0x6da0decd610542 0x108c0ed8efd0132 0x11a40de86991c12 0x6de34c828d0d06) (w 0x6f63dc84ff05dd 0x32c22181b71061 0x1f740d185b906ba 0x20f434c8d7d0f32)) (q (w 0x2fc42084510972 0x211c73c89c1210a 0x32e1d6884b124e 0xedc2d38b071a59) (w 0x19c145834d0dd2 0x454091868302f6 0xe3c08284990226 0x421434c8451096a)))) (q (q (q (w 0x249c4238e791382 0xa8477e897a836f 0x6dc25886810522 0x270484287dd1062) (w 0x212c49388471cf2 0x204a0dbc0cb075a 0x33c11c8c0d20ca 0x1a0c30a84ed0cc6)) (q (w 0xe8c24b8bcb0b4e 0x32c0db837506fa 0x11443ee89c1210a 0xeb442586991cf2) (w 0x281a065c927108e 0x210c419857d164e 0x12d441c838f0912 0x114473c84b9107a))) (q (q (w 0xeb442580bf1082 0x32a067c927108e 0x20c2065c0cf147e 0x1b0c31480cf9c12) (w 0x1ba417b8313057e 0x6f43cc8fa3210a 0x210434c86371afa 0x18cc4388d7f1096)) (q (w 0x20f441c8d990196 0x39e43ee84b9096a 0x32e493884708a2 0x189c3149085019d) (w 0x21c442586990fba 0x249c4238e790c66 0x1ba45cf86c2819f 0x6de34c855b0a36))))))) (q (q (q (q (q (q (w 0x196418c82bf1899 0x426c41e80cf036e 0x39e431988711096 0x1ba2067c927108e) (w 0x297c105851b1f32 0x112436187b907f6 0x1a6431383451f46 0x20c20dbc8071072)) (q (w 0x16cc2be86830516 0x339c37484a906ba 0x33c06581b7210a 0x1a646be87991cf2) (w 0x249c42380bf1082 0x28fc51c41b788a2 0x42147188bcb0886 0x35f43cc80cb0fba))) (q (q (w 0x6dc23384510d32 0xa3649388471cf2 0x189c1a289471025 0x6de0db867d051a) (w 0x35f43cc807f1025 0xef2146c4510d32 0xa3614680cb147e 0x20e4239832d1416)) (q (w 0xd742d942ef900e 0xeb622a866f0952 0xa342128b070cc9 0x2f2c09687e3069a) (w 0x1a641c787dd06fa 0xbbc27f87b9036e 0x2fc4209085075a 0x39e422880cb019e)))) (q (q (q (w 0x201c41c8927108e 0x271c2cf8c4c8933 0x110c325828d1472 0x1ee424c8c491c62) (w 0x42141d682ef09fe 0x39e406780cb0fba 0x35f43cc85531072 0x2fc42088070d32)) (q (w 0x6dc2288927108e 0x19446fe86c2851b 0xa341e586271f46 0x1a646be8799036e) (w 0x30620dbc451017e 0x426c47286ed1e5e 0x39e406581b7107a 0x2fe4938847017e))) (q (q (w 0x160c2f4822f0b95 0x6de326865306f6 0x147c29483e91b71 0x20cc2ae855b0cc2) (w 0x1d7415f82d0851b 0x1b2c34586930d82 0xa34218842b0a5a 0x210c419883d0dee)) (q (w 0x212c067858708a2 0xa363538927017e 0xdec420830103c9 0x38c16e42ef86ba) (w 0x47c5e48243047a 0xc0443c89ab075b 0x146c17784af020a 0xa346ea8839184a))))) (q (q (q (q (w 0x32c06780bf1096 0x249c4238e791086 0x20e205fc4510d4e 0xc044d58879075a) (w 0x41442184a908c2 0x249c4238e79095e 0x12e440640cb8d4e 0x249c4238e790196)) (q (w 0x20fc73c8dad0a36 0x30944938847017e 0x33e0e082a08197 0x204a0e0c04f1bd1) (w 0x6ac810428d8be2 0x14b441e84b91026 0x32c4d8837b0c66 0x20c449388471cf2))) (q (q (w 0xa345cb42ef8a36 0x173a1d6c67d051b 0xafc7ea8b97019e 0x3664592875d05a2) (w 0x210c419883d0dee 0x1b1c1bd863b0c66 0x32c4d88bbd1072 0x126649388471cf2)) (q (w 0x126425c83ad0959 0x32c4d8837b0c66 0xeb649388471cf2 0x25f400f82431c85) (w 0x4540bd83011356 0xbbc5c683ad0226 0x20cc065863d1062 0x20fc2288e791086)))) (q (q (q (w 0x32e4938847017e 0x2c1c5d680391b9d 0x252476885cd039e 0xe3c08981150356) (w 0x39e41bd85b108a2 0x17c411c8927108e 0x91c3cc881300fe 0xb72177c927053a)) (q (w 0xbe417e86e9165e 0x38c18b831905ee 0x210c5b48839023e 0x39e405f883f08a2) (w 0x1a643538927108e 0x20c21d6c0cb1096 0x20f40f08347208e 0x1514842849d0946))) (q (q (w 0x212c3ee82ef075a 0x39e41bd81050196 0xcf20f0c927108e 0x32a42c9874d0c32) (w 0x1cc0028b2b0e1e 0x48c82690711bce 0x4141c788330afe 0x211c0f08841107e)) (q (w 0x90c05f8451124e 0x2ccc16e4005848e 0x41c41528e370e82 0xc5c18c8845023e) (w 0x784420857f000a 0x11444218833020a 0x249c42380bf107e 0xa3442040058d4e)))))) (q (q (q (q (q (w 0x198c2be857f0c66 0x6f20f0c61b1c6e 0xb7409c904b119e 0x366442188330e86) (w 0x2ef441c82fd051b 0x239441e81e1054a 0x1418c831705ee 0x2fc41f80cb1096)) (q (w 0x249c4238e7908a2 0x146c5b642ef8d4e 0xb74146904b1072 0xbbc42088450e86) (w 0xa94472883d03c2 0x20cc18b831905ee 0x1473c883f1086 0x114405f80cb1096))) (q (q (w 0x7863538927108e 0x118425a8cf319cd 0xa3649388471cf2 0x68c32b8ebb039d) (w 0x21042bf85b71272 0x12c41d4835d06f6 0x20fc228908519ce 0x39e4065884b017e)) (q (w 0x8e40028927108e 0x91c3cc881300fe 0xcec32b8b828347 0x19d422c89af140e) (w 0x4e416e82ab054e 0x15fc5bf9071037a 0x39e424488431066 0xa3441c883f071e)))) (q (q (q (w 0x2fc065884b000a 0x1a9c493884708a2 0xa9e0f0823d0486 0x24fc63a86d5172d) (w 0xdec2f889110962 0xbbe2a28d8e8557 0x210419ec2a7107a 0xf2c1ee84490556)) (q (w 0x212c0028e790346 0x1fc49388470196 0x78412387991026 0x16c419e42ab857e) (w 0x212c49388471cf2 0xcf61ee83cb0196 0x1d7c48883470651 0x112419e884106f6))) (q (q (w 0x1e64409807f0fba 0xaac23481e1048e 0xcf649388471cf2 0x21042f88645172d) (w 0x24c441e8d99054e 0x19f4233833d1c62 0xa3441c8e790556 0x211c065884b000a)) (q (w 0x3b4a153c813124e 0x2d44e3808b0286 0x360c32581bd0162 0x119c71883fd0886) (w 0x42140d186e90d02 0xa3441c86990fba 0x204c03f8239000a 0x239441e82470f32))))) (q (q (q (q (w 0x212c49388471cf2 0x1d7c04e41a38196 0x2340588d61046a 0x6f622483cb00fe) (w 0x1ba44e489051061 0x28c404681bd0162 0x20f417b807f08aa 0x24b20dec4490796)) (q (w 0x156c2ac842b09de 0x366442188330a36 0x18cc49c88408557 0x12c4374835d06f6) (w 0x36640d181bd0556 0xc4c17b88e5107a 0x91c3cc8813054e 0x78411c8243047a))) (q (q (w 0x39e405f883f08a2 0x20e434c8927108e 0x32c4258005051a 0x2fe1978a5c800b) (w 0x32e1868ed90b2d 0x68e2c185eb1c05 0x6f607389af08e5 0x2e120f0c3870959)) (q (w 0x2c54516428d8e02 0xc5c18981f1171a 0x210c213852d0602 0x261c2968dd31066) (w 0x11940798484854f 0x2f5441842ab8692 0xcf62308837096a 0x400a1a3c52112d1)))) (q (q (q (w 0x30419343a981f2 0xeb68078ce30b2a 0xf5a228c1f70b2d 0x2f2c1a584ed0192) (w 0x118471f43d788c2 0x8f416144998d8e 0x1c1c42189ab10f2 0x2e4092806b00de)) (q (w 0x354419803b01fe 0x11844b6847f0272 0x147e23089568947 0x128e28f84a3106d) (w 0x21e415f8b230d85 0x126458083f50602 0x59448485728a3f 0x3547d5879917fe))) (q (q (w 0xf3c24c851f1092 0x128c3dc83a9067a 0x41450f449992da 0xcf224cc96d0932) (w 0x128e4b683a9054e 0x25aa28fc0131c99 0x25b406a811f020a 0x11fc71384ec8b2b)) (q (w 0x20dc037828c8c9b 0x2fc44248107000a 0x49402285950a36 0x20cc25187b9023e) (w 0xa364b680d51086 0x128e29f85431c61 0x47c2cac105158d 0x128c4b680d50d97)))))))) (q (q (q (q (q (w 0xa3624c828d107a 0x47c0828c45095d 0x128e7d287608933 0x20da3a6c1f1062d) (w 0x12cc41e84b5054e 0x1a7c676428d851a 0xcf41d48480854f 0x201e230838f096a)) (q (w 0x48a406cd870dd1 0xd545cd48718f9e 0x24b67de81229223 0x12d41a183a9090d) (w 0x212219ec837067a 0xcf400287b90a0a 0x151441e9085106e 0x38f24a3c28d1096))) (q (q (w 0x2ecc18b831905fa 0x15140b7883c92d7 0x251e4a3828d1096 0x1b946ab82331359) (w 0x18b4705496d8d32 0xbdc18982bf0d86 0x261e42486990fba 0x14ac26a8b871c39)) (q (w 0x185462682bf0626 0x261c37486330cc2 0x268c0a0806f00d6 0x210c4198553086e) (w 0x1a641ee894708c2 0x1441b828d1096 0x249c4238f5f1092 0x21244b686ed107a)))) (q (q (q (w 0x251c146884b0fba 0x2e6c06a8e1c930f 0x1ab441f8313201a 0x1b9c31986610c2e) (w 0x10dc4d183cf0796 0xa344258f5f128e 0x261c28287b9067a 0x1ab411e86c8940f)) (q (w 0xc4c18b8b631c52 0x10dc4d18a0705ee 0x141427887b9067a 0x210c419883d0df2) (w 0x3d7c4c386a707ba 0x3040be433d908e 0x2b5c66f8cb70902 0x28020bec4610966))) (q (q (w 0x118425b8cb7075a 0x212c0be833c875b 0x1f744a383ad051a 0x1b2608a8830867b) (w 0x1be421b8d870dc1 0x5942b94987907a 0x1a9c30b8986940f 0x282e2138c46930f)) (q (w 0x12cc2ca8f270ae5 0x201c7af80c3106e 0x11bc3ee83ad108e 0x1656146884b128e) (w 0x2c4516c2310139 0x2e6c31980370dd2 0x244441f8987206e 0x210c41983a9003a))))) (q (q (q (q (w 0x30c26983d30272 0x268c295812d08de 0x1e644098f4b00ce 0x20f421b814100e2) (w 0xeb44238f5f0b2a 0x20dc146884b0fba 0x251c276812f100e 0x50c05a4a3188c2)) (q (w 0x12c402e81438162 0x204c7a58a310d92 0x50403380710f32 0x4bc2ca883d086e) (w 0x118423784ed0186 0x20dc7af828d1096 0x251c1d68847100e 0x1b2467a40c38fba))) (q (q (w 0x3ee22cac94708c2 0x39bc08b86e90afa 0x212481b8b570c66 0x74488883f130e) (w 0x41408f80ef0172 0x4e423788431066 0x1bc4d184d507fa 0x118421b814100d6)) (q (w 0xea4146884b1ebe 0x30c718883d0b2a 0x211c4038837067a 0x16563ee8947075a) (w 0x1b845ab86a70df1 0x12c41ae841b1dde 0x20f44d184d50b2a 0x118423788431066)))) (q (q (q (w 0x4e47af828d1096 0xeb44238807106e 0x38c41fe87dd128e 0x3c9a2cac33d0186) (w 0x2b5c3d589ef020a 0x30c71885950966 0xcf4146884b08c2 0x30e4a38807106e)) (q (w 0x2ecc2caca1112d5 0xff428084f113fa 0x5f47188849107a 0x30c345869f0d32) (w 0xa3442588431066 0x3f3a061c33d128e 0x1bc3b08b871652 0x268c295814100d6))) (q (w 0x21240028837086e 0x20f428284f30a06 0x3d7c23088431066 0x1f744a383ad108e) (w 0xbec0c30f72 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139101711269940),(4,6980034645),(8,119860593524869),(10,163),(11,119860593524871),(13,119860593524883),(14,118207298977924),(37,139102516093015),(49,7342659925882862485639),(50,59848580340445931772117127),(64,4706053881015717925517961905356932),(66,846764701413179405),(93,51681207427091),(95,436895898602676297),(97,7933059317382320463924),(101,57181383196717),(103,136355079684263),(105,968374535534575763),(110,563000534983155748),(111,8707894651364685815941),(117,46733808017437),(119,207993875794555023565875363844),(136,71335072983970160288530573),(140,9187491980683735875782),(150,1126021967331434643),(152,9445872500154973249752),(158,51131451678741),(160,67103316034376716025143304),(161,62870636581025026227159176),(163,98964435804189),(164,62870636581021727692275848),(176,423372453927411726),(179,5152358512251447689838106418675892),(182,16979255381),(183,14966071369),(184,8301940153461960220805),(185,218259904036963),(186,1013428127954256020),(189,9798992004),(190,8265109736051832496180),(194,1315079681447600132),(195,1315106069726666756),(196,1040433780048076967),(204,810742502202318980),(205,1121523314164293729),(206,1026915284316102788),(207,75263602223827742281236645),(208,1026919682631049348),(209,1040457422433755271),(210,161631296610310),(218,71939646596776408078729384),(219,9372022475663905243337),(221,139649050722388),(222,262471096758649569837196681222),(224,3911029531088892821543),(234,876630),(235,572010484829167636),(236,1806001728584532012),(238,563017579627978772),(240,8523368657784918950023),(242,572014334193483838),(243,1824004582758588422),(244,9187491977934352736390),(245,102266259734690),(263,1067448230181314708),(268,26941189210134),(273,900812295524917382),(274,105015844151461),(278,382843355278901268),(285,385041),(287,1126024165750923445),(288,4026900497),(290,56631627538517),(296,76168968238295280820322444),(298,441403896880578610),(305,837769598330101906),(307,262473817173825626826856382468),(313,562996686222671901),(314,102266796662933),(326,968391029953650740),(327,5172633490890096238072543470485671),(339,9445881510103007060174),(340,64383085141140370959253644),(341,1031441426146369683),(344,2028451431934945550567630908325894),(346,1017933926738911410),(348,100067639189659),(349,124258908332187),(350,619035913110468662295442718866),(353,1819512527667970077),(356,38388006936221645569277981),(360,222109872504892),(365,614090199095238393812951285943),(366,307041168527758110209454997532),(374,2515281263158786803705049527107612),(375,9408979014756534509774),(376,138551150149788),(378,9187550532977523728510),(390,892973),(394,468430992873848879),(397,1121513419298119876),(400,57181517570121),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,563009333156831302),(414,7933059331127759314996),(415,11953940561512800755716),(416,11953940565911115702276),(419,2150175607069564678944540112306220),(427,954875284611965060),(428,1026932878649892996),(429,1026937276964839556),(434,1182081069770091215976833608105109136569597956),(439,12027664488512367419398),(440,1035927431439917161),(441,12027736550504854511622),(449,972894630655205523),(452,963883583378350214),(453,1035941177416278150),(454,574473699433001609407595872390),(468,7859123709654858776628),(470,1121518367436087458),(471,139103724535895),(481,126457259958377),(482,544994385696727110),(484,15053020595190753755202),(486,923326993851793540),(488,8302007728900404797575),(490,116004181540884),(491,340319257359066983783325689011814809133190),(492,495453139857178701),(493,119860593524899),(499,11953981098307493601284),(501,9887945740058838016004),(502,454914145067278348),(515,486445939730014279),(516,572023680378134573),(519,1013430327178879126),(523,7637744768020833730696),(537,69823915551818739499737250),(540,3837359656632313847816),(552,3984965149812410785837),(553,1122391),(566,981902380739747986),(577,8523427204580276338740),(581,436896998181437463),(588,549710667369536402072363630612),(591,8412616116498780954676),(593,2150158270771006149771421127090180),(613,1139537711398051893),(620,2515281263158786803703400460992540),(622,52232909922324),(624,262470492037476332793527500846),(625,4612109407376003186714),(628,117661972979867),(655,98966516703367),(664,37782953708079374922121269),(678,77380587633862830416715990),(679,68723033800724),(680,72241877799447149084442760),(704,16913375373),(706,15436906723),(714,309517049676330112222436474924),(718,574474002033400409435856822470),(736,619042261483807790925434208406),(737,127558718431395),(769,69825901084731),(772,414377898989232148),(773,42208039760636390337863859306329874630),(774,1031443076219117701),(775,77078356178957521640603810),(776,554003234286264358),(777,572014334193680422),(784,68726255427661),(786,307042076882518952194490089516),(791,130307430383788),(792,138554371571884),(801,13503584176538181550126),(806,41542878105493658759592678039093420166),(807,69823804902870144489685072),(808,131407076245678),(809,139654017433774),(843,126455179427892),(849,1017933926738911415),(850,1144052860663316666),(853,3984965149811403816965),(863,1153060609606910014),(869,1013431976379195412),(893,1751936540138848260),(894,47834460635158),(895,1769950938648330244),(896,1787965337157812228),(897,1237012),(898,1751958533056086060),(899,1823994134176776196),(900,1842008532686258180),(901,7748447747163028619411),(904,3252489),(905,3318025),(906,3350793),(908,3318029),(909,3186959),(910,14610172612438741082118),(911,3318031),(912,3350799),(913,468430992672219143),(914,3318043),(916,3219749),(917,3252517),(919,3350821),(921,3252519),(923,3350823),(924,1769972931565568044),(925,14352044320389790793794),(926,1783483730447679532),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(930,12839492374438441771036),(931,69825498669085),(932,53332018856013),(934,4161249325),(935,3252549),(936,3318085),(937,1148541614467752086),(939,3252551),(940,3318087),(942,14942340130748496445506),(943,1040447525889581191),(944,14610298737421724516418),(945,3318109),(946,125908511531209),(947,56630687973449),(949,2150173130585465956269840052797468),(950,92368775725188),(953,136898996650116),(955,118761551593494),(957,954843394345042004),(959,3285357),(960,307042076661112988414421516332),(961,495453140394188877),(963,8302021240249378291847),(964,311994441502579288907440308268),(965,1121523316177797284),(966,963850593599782998),(967,100065357119620),(968,68725651185693),(969,14942159966418610733060),(970,67625804152854),(974,37782953658532082641051652),(981,1013431976379195590),(982,2251609936497483573855380341899308),(986,68725181620297),(991,1008926177124515936),(998,9445872500154369122452),(999,207993875794555023565875388422),(1003,544992186539229222),(1005,544996034964398118),(1007,544992186538844167),(1009,810728206269186100),(1010,9408979025202364735701),(1011,54429382639636),(1012,9187518998432538239112),(1013,616563963479828844718918582438),(1014,9371990951566763475142),(1015,1121514519010779269),(1016,8301958157414907936913),(1017,21441953300487),(1018,15053034108739421585474),(1020,8523427204579471057065),(1021,42540427879315699766978629355024040068),(1022,1130534363857469609),(1023,149741855825782718108923087000120150310956),(1024,69825901404230),(1025,9408979012556504359093),(1026,4685941425714898853961),(1027,7933059328928736583732),(1028,887277853048873020),(1029,8486475169636828758163),(1030,77078245372373042792824912),(1031,5838905363),(1032,567040919343837847599174451333),(1036,562996686692261908),(1044,4685803659969039927738732335292563),(1050,563016480653590596),(1058,57181517684783),(1063,2150098844208105591415719610859524),(1071,563017031013433421),(1076,1117012568181407864),(1078,140754603188397),(1080,207993875794555024115832602630),(1082,9445872513349314060436),(1083,138553766772803),(1084,1040444),(1086,8523259933),(1087,54981420294173),(1088,468426593351049284),(1089,8486403092793753395252),(1090,51683154124822),(1092,1116972980930379896),(1094,8781505959233355628593),(1096,14942340133497879494722),(1103,887266307572621385),(1112,468418345805676589),(1120,31435797966661147733557284),(1127,57180980633648),(1132,563017030140862524),(1133,68727664713757),(1138,1148557008301646014),(1143,9335079439123485098071),(1145,4612172453921019101205),(1147,52232909922372),(1151,463922444504809545),(1152,463924093772251215),(1153,126456051998825),(1154,67708074096648892068585638),(1155,5704687638),(1156,14966317181),(1157,51682885672982),(1158,563009333223923780),(1159,69825297276990),(1160,1031442526463230085),(1161,6510272582),(1162,46733271195701),(1163,9408812373322977894598),(1164,247607957346947703477347958790),(1165,1071984270166614182),(1166,69827176489022),(1167,77380661294731738014687439),(1168,8043501078399339872396),(1169,4899127313),(1170,118761551470739),(1171,16711581748),(1172,9445872513348710080660),(1173,140754603188460),(1174,1787969188669866002),(1175,69827377725500),(1176,1013428127551529110),(1177,7969952822025367224453),(1178,1764777634531941232193454146109444),(1179,140204713124076),(1180,495453140528439366),(1181,9408979012004332454045),(1182,1026913631894052916),(1183,1139535514053419196),(1184,1148557009912398040),(1185,544996034964226096),(1186,1153058409375506633),(1187,8228216247904413392948),(1188,8560329705973257527465),(1189,563007134804353069),(1190,8560329705974398525606),(1191,8523368657784919367830),(1192,69827377872990),(1193,572017632124526614),(1194,7933005284632488460420),(1195,972894631594926281),(1196,47834460618772),(1197,69827377872958),(1198,1153061709319864508),(1199,140204712927420),(1200,9334908288592877338778),(1201,972894631259349140),(1202,1564720),(1203,69825297104947),(1204,262470492037476332793191841836),(1205,37782842978067640652152880),(1206,1153061709319749794),(1207,1153060609606459549),(1208,69825901346878),(1209,1024045),(1210,1044962122310688903),(1211,7969952819276588228755),(1212,8781695141206178586793),(1213,1148522920622260386),(1214,314468810350084060072934621220),(1215,1139532766213980314),(1216,46733808001044),(1217,67623522172948),(1218,1040471),(1220,1040445326731427912),(1221,16711745608),(1222,68726255484988),(1223,68727664451629),(1224,8560320698775009263749),(1225,29140346839060),(1226,118761551200325),(1227,69827377725493),(1228,491537),(1229,75868544807525020297765020),(1230,8560320698775009566884),(1231,1017933926403367090),(1232,45633759518740),(1233,6510329929),(1234,68725651447861),(1235,77077802650513628523192454),(1236,1237129),(1237,1040432),(1238,1153061709319880926),(1239,32039670540121858879045636),(1240,1035926878865449012),(1241,9298203974172413624516),(1242,1139514621721690274),(1243,262473514794756239832910438404),(1244,4612172464368527048740),(1245,29139474219027),(1246,454914145604223049),(1247,819740900598718549),(1248,9335097462319832735945),(1249,9335097462319832735908),(1250,1139534964633067667),(1251,1139514621251829917),(1252,13825794191),(1253,46732801359908),(1254,900805693085909013),(1255,486445941139333188),(1256,3984965149814021595204),(1257,1026930678417760325),(1258,1126024165750956215),(1259,98966516178965),(1260,69827377856604),(1261,1139534965237235890),(1262,3556835333),(1263,15503581351),(1264,68725987065941),(1265,1148555905367113890),(1266,125356540403821),(1267,68723033915421),(1268,6510313545),(1269,14966071388),(1270,8389042224),(1272,8389001245),(1273,1153058409375523029),(1274,8389115957),(1275,8523849815),(1276,16711590056),(1277,1237000),(1278,8389607469),(1279,109963377385566),(1280,136903627808916),(1281,1148548761762357311),(1282,6510329873),(1283,8302034751047790207121),(1284,139654017376430),(1285,6510207049),(1286,69827377799260),(1287,563017029805252677),(1288,262470492037476332793191866412),(1289,69825498636368),(1290,140204713124028),(1291,68727664844892),(1292,14966071376),(1293,70126147164337935236169813),(1294,1026930674592751688),(1295,1220630),(1296,81919790981188),(1297,16912310364),(1298,900812292840235093),(1299,563009331076177940),(1300,810740300292784213),(1301,5839167558),(1302,113262516625542),(1303,68725986992181),(1305,468427692459999300),(1306,1148555359906676799),(1307,127007016149064),(1309,4612172464368527114300),(1310,851279847053607069),(1312,824258247410106500),(1313,50583239688245),(1314,454914145604149301),(1315,42374233867021091497122782124558704840),(1316,454910296977907782),(1318,8523620425),(1319,515045322516465967765447049350),(1320,12819284141),(1321,14905541226990418739244),(1322,436895897662758932),(1323,92368641007625),(1324,9335097462319832473764),(1325,108307600261140),(1327,53332622876701),(1328,563003285574426677),(1329,4827785482278566801817606686490711),(1330,1153061709319880894),(1331,8389492795),(1332,3556950035),(1333,41875712476804072622985496182511534213),(1334,563000534983155732),(1335,100616454447133),(1336,8389042193),(1337,68725986730013),(1338,1153058409174278345),(1339,15089760920264280948740),(1340,139649251450909),(1341,117659019255878),(1342,1564732),(1343,16913473660),(1344,117112082825237),(1345,68727664902197),(1346,16711483444),(1347,1126024165952250003),(1348,16711606324),(1349,69825901289545),(1350,495453140528291910),(1351,633902378358955601204949336086),(1352,100066027806741),(1353,57179504164881),(1354,69827176489054),(1355,76171514145718918536831172),(1356,17047216301),(1357,1044962122512515238),(1358,1121523316177813670),(1359,14362534021),(1360,6936754982421794029713),(1361,631419243840446821342454792354),(1362,1135012122142802076),(1363,1013430327178879174),(1364,972895730300788883),(1365,972895730301067411),(1366,614085362838499057492575682680),(1367,8338887690853832376467),(1368,69825901404198),(1369,8781695141208258961583),(1370,17047142463),(1371,572024779621326918),(1372,9445746394416463552672),(1373,9445746396066469306528),(1374,68727664844860),(1375,1071983720075149383),(1376,563007134804508708),(1377,32644834507270416788389897),(1378,463922444504735766),(1380,1035944471051493460),(1381,8560320698771720708229),(1382,57179504148497),(1383,77380587521266241387331744),(1384,9408852906269715513494),(1385,4058752127208035786790),(1386,70126220906302428157116551),(1387,9408852906269715611798),(1388,572023680378134576),(1389,1148555358832025663),(1390,544994933439070225),(1391,17047027799),(1392,97318457376933),(1393,562996688168853533),(1394,77380587557302186171629781),(1395,138550680191037),(1396,507921),(1397,4624916812542544200404156116344980),(1398,1026919679208005684),(1399,125356540371049),(1400,1382790497985034689441634664727682702763139100),(1401,125357748330601),(1402,1026930678418055273),(1403,1135032458745421929),(1404,1026937271394050132),(1405,98966516506685),(1406,633901773896644841368937210066),(1407,563007134804615245),(1408,123709488275652),(1409,117112082432069),(1410,14315051745353585434628),(1412,53332018757661),(1413,468427692459982856),(1414,1148542164492001458),(1415,382843355748802580),(1416,1153061709319749822),(1417,7674638256168252833801),(1418,69825498669118),(1419,15053020599039849799746),(1420,572013784035156041),(1421,1130522268155822230),(1422,6510313563),(1423,8560320682276428357652),(1424,50583642480660),(1427,6510305365),(1429,696339),(1430,77078171589914098054824056),(1432,9408812373322977894601),(1433,1823994134915096582),(1434,69825968529475),(1435,68725181653069),(1436,8302021239699488014492),(1437,62871559003799854209179781),(1439,6510313549),(1440,1787969188669833220),(1441,8389484597),(1442,1117003217701371920),(1443,1463724857429893124),(1444,37388858054694327021556288458683375668),(1445,9371914363979785339006),(1446,9150490364358582894712),(1447,68725986992208),(1448,16912310332),(1449,4612154448320481894436),(1450,118761551708181),(1451,2515281262251981731506388558430236),(1452,8389484636),(1453,118211795820692),(1454,968391031363379357),(1455,8389361723),(1456,69827176046639),(1457,8389115963),(1458,69825296998447),(1459,9150431836806961201300),(1460,1040453574143418569),(1461,9408979012007554146520),(1462,999917329072070806),(1463,58830852235300),(1464,468430990793400358),(1465,8389361709),(1466,4612154448320146350157),(1467,123314344747336099095494722),(1468,468430992873758767),(1469,1153060607123431581),(1470,3911164657772029132820),(1472,802222928373695967318749257732),(1473,486445941273698372),(1475,20605184100368234123130393486312914948),(1476,3689691127350883926025),(1477,17046528094),(1478,8523595835),(1479,9298203974172413665476),(1480,51680335224854),(1481,68725584339004),(1482,77078208528447039115813047),(1483,8781695141208057897161),(1484,468430992873545735),(1485,118211795779732),(1486,1548350),(1488,468429891483254789),(1489,69827176439887),(1490,77380587534761644086501524),(1491,8523849787),(1492,3837359659931050491912),(1493,207993875794555024664715902980),(1494,108312969494662),(1495,37782769240639187515318308),(1496,491579),(1497,1024059),(1498,468427692459982865),(1499,4612172462718655832137),(1500,8449424029661579591814),(1501,77078319285482020820205758),(1502,1040449725718405270),(1503,968391031027835037),(1504,743153319124181060),(1505,454892702778163205),(1506,393263),(1507,16912310325),(1508,69826370846779),(1509,8043748802220925706402),(1510,8302034751047320445073),(1511,8523218991),(1512,981902380337037398),(1513,1148548762098712766),(1514,7969961829224622252167),(1515,999917329072046230),(1516,50583642480708),(1517,9335115446478148223133),(1518,56631157776391),(1519,70126220906306276918108296),(1520,6510313551),(1521,8523620444),(1522,8412697195593711812805),(1523,122408425186410819356295234),(1524,1148557009912430780),(1525,563007134804607024),(1526,9408965499558397796542),(1527,53332488593477),(1528,68725987065885),(1529,46732801130504),(1530,999917328870326343),(1531,14499438108649581494276),(1532,631419546256445733528854118550),(1533,1135007168165814357),(1534,4612154448320481894468),(1535,8302016732799110881332),(1536,9371959419221404950654),(1537,636378257774015593834987724966),(1538,7859209291242790887558),(1539,8560262140434175893637),(1540,31435871780660139847598089),(1541,1148557009174143198),(1542,626461136084909589234153734276),(1543,70126220951332925597876358),(1544,70125925758396699048984712),(1545,8560262142083443769477),(1546,68725986951245),(1547,68725986992205),(1548,131407076245695),(1549,563000536661073993),(1550,69827377815614),(1551,8191327264457543311495),(1552,4503229787095005882048728666259588),(1553,7564011834922329342097),(1555,8523726945),(1556,139654017458350),(1557,468427692862677060),(1560,5839069191),(1561,436896997912920086),(1562,4612154448320548937801),(1563,14227832899),(1564,1787957642321502212),(1565,1067478469435760772),(1566,807168341448901064183173947460),(1567,807170154911494033511581073480),(1568,68725651497020),(1569,68726255222835),(1571,6510215247),(1572,1148538315999994054),(1573,88255422209552704338296836),(1574,1139547061006106812),(1575,9408961004756541432034),(1576,572023680042573869),(1577,122608969900183),(1578,119859250946199),(1579,572013783833829449),(1580,69827377815646),(1581,139654688219262),(1582,139654017433773),(1583,3837377677628094857224),(1584,1035941177416278153),(1585,563007134804508725),(1586,68726255484981),(1587,1067410293070250052),(1588,125355600846953),(1589,131404995559591),(1590,896308694622478468),(1591,6510313559),(1592,6510313489),(1593,569517707998579934010404946054),(1594,1153060606586691772),(1595,56631426146377),(1596,69825901371454),(1597,8523669601),(1598,17614319707708280186160449214828871717),(1599,1035937876733272169),(1600,9445746392766927339665),(1601,126455112474729),(1602,1139548160047677613),(1603,9187550532977523703905),(1604,6510272592),(1605,1121526065091354820),(1606,972895731307823254),(1607,815243902068105350),(1608,1121515618656649288),(1609,959366237707739270),(1610,9187519006128649724039),(1611,97314161918056),(1612,11275468849),(1613,69825297277007),(1614,2150168177918503742550628840783876),(1615,3837377684775725768740),(1616,1031448024021876937),(1617,123709488275604),(1618,756683909215363142),(1619,7969961830873688367239),(1620,59380540940324),(1621,68725987041367),(1622,68725986926665),(1623,131404458352765),(1624,46734747664437),(1625,5704802357),(1626,1126026915805282482),(1627,118761551708293),(1628,3557007382),(1629,972894630990553221),(1630,66526963638339),(1631,14227628085),(1632,9408884439714182586569),(1633,69825498636355),(1634,5839044627),(1635,77380661294731186580938902),(1636,1067452079008948356),(1637,1076480171736342663),(1638,8449581680390569533588),(1639,70126220906306276448305288),(1640,77379554463065167384281233),(1641,972895731106570390),(1642,56630687899667),(1643,1148557009912316094),(1644,1153058409308422345),(1645,68723033915428),(1646,1153058409308528856),(1647,999917878962176135),(1648,130307430326444),(1650,574473397570472581674774593668),(1652,71637304344289428509073540),(1653,7416401858482093326352),(1654,9445881521098660233422),(1655,75264118773201901591314632),(1656,968391031967555785),(1657,118211795853513),(1659,8597029514596345782420),(1660,1040457421494231175),(1661,563005485268770889),(1662,1130525566757953671),(1663,81919455436868),(1664,1031448024021803156),(1665,118761551274131),(1666,4058752127208774099017),(1667,8449581680389965119635),(1668,1040457421158686884),(1669,1139534415481462938),(1670,468422194901835797),(1671,77077322981134964322680979),(1672,633901773121796015282944852148),(1673,9445872495206566863053),(1674,60480119447569),(1675,138554371571901),(1676,999919528296767623),(1677,109959686447171),(1678,900776556631875651),(1679,122604070223934),(1680,1062977070777794597),(1681,569519521424225367597751271558),(1682,9408852905719624179910),(1683,1148557008368713906),(1684,999919528296767638),(1685,70126147096801536703266948),(1687,140204713017569),(1688,2150158270771006118243477641109550),(1689,9408979015306290380975),(1690,130300517498933),(1691,468430992873914404),(1692,14563614787),(1693,16040190086),(1694,68010121102127861117100116),(1695,161631296610313),(1696,139654017433777),(1697,6308945939),(1698,1153058409375604949),(1699,71335183677961894102401192),(1700,10847153946333888954374),(1701,1040457421293019305),(1702,17614238560735380151456110419145769004),(1703,563003285440069692),(1704,959366236768223379),(1705,1013429776953188487),(1706,77380661434355418943291554),(1708,6308946002),(1709,8560068465856640852101),(1710,8449626711987856973988),(1711,563000534513369133),(1712,16040902799),(1713,5839052807),(1714,119989097659022580941733892),(1715,999917328065019987),(1716,463918595878494230),(1717,468429893161033796),(1718,563005485268566045),(1719,8389115933),(1720,77078245444430635421286422),(1721,64383048432322900221247622),(1722,9335097462319832539309),(1723,1031442526463664276),(1724,8560320691628049768612),(1725,77078208519436541124829391),(1726,1139548151658323985),(1727,1071983720276877513),(1728,70126147164364328548991125),(1730,616563963369094323334083297414),(1732,1031441426750709908),(1733,574474002033391393988452622470),(1734,14905541226990418763829),(1736,1148538315932745878),(1737,1076479072627450006),(1738,170158797759864815615706548080821821030404),(1739,15906668685),(1740,6510256205),(1741,139652338819167),(1742,81917643235364),(1743,8523413693780588830886),(1744,217710416330801),(1745,1153045214162182304),(1746,58830852202569),(1747,6510272585),(1748,9408884439712303276198),(1749,9482775003198496850098),(1751,68726389776420),(1752,1148557009912447198),(1753,9408852905719624155286),(1754,57179973738535),(1755,123709488275589),(1757,68727664771117),(1758,999917878961578119),(1759,109962438246420),(1760,1040455223679312073),(1761,69826371084375),(1762,745559),(1763,30830486416546749686530052),(1764,68725181423645),(1765,4464566973385440542788),(1766,9445872500154771898583),(1767,124808865546388),(1768,712712),(1769,6510329933),(1771,7859069666459330330756),(1772,1035926878462746676),(1773,12876304794493026664514),(1774,20605184100368234344513846969725632540),(1775,262463237744553761983627837444),(1776,2039915),(1777,1071983720276615337),(1778,9224371956382669381779),(1779,21763099804354644795244548),(1780,3910970977696532979718),(1781,126459139006569),(1782,495453140125556784),(1783,262474421489161483201370275844),(1784,999917878961954963),(1785,1153058408100339881),(1786,954848888547090453),(1787,116558701961237),(1788,572024230133956687),(1789,712724),(1790,103915929854108),(1791,1148554809748234455),(1792,8560329705974398238855),(1793,8560329705974398263431),(1794,119687567288493311217205314),(1795,1139547610426384585),(1796,77078245444448234050519202),(1798,262473816140686350512724017158),(1799,55528894341140),(1800,8707903660214080315556),(1801,954878033323925636),(1802,37782953658532082238308398),(1803,59380607877137),(1805,15089756444153316786180),(1806,6375858196),(1807,269899643983874462136911577092),(1808,5839167541),(1809,954875284611965077),(1810,4161241133),(1813,92367030509653),(1814,1450046),(1815,46733808074805),(1816,981897982156111924),(1817,8560329705973257527431),(1818,1040457421158785193),(1819,468429893160902701),(1820,68723637919792),(1821,1842030525804879918),(1824,1319612968828518444),(1825,32038674276312695781498884),(1826,68726725238869),(1827,7181320242),(1828,633902378470293661567990120605),(1829,33551491928950896100589612),(1831,69827377856572),(1832,262470492037476332793191866414),(1833,65289853518020263967645828),(1834,1026943868463816800),(1835,32946955232168386186657838),(1836,1035941177416278159),(1837,454910297112125460),(1838,68723436593188),(1839,7932924209393097015348),(1840,454910296508039221),(1841,8523849781),(1842,69825297104943),(1843,69825297096763),(1844,4706053881015717925524559109341236),(1845,46733271146532),(1846,262472608100405034161413668908),(1847,3837377684776531107913),(1848,8523726907),(1849,8523368657785120546951),(1850,1013427027637207188),(1851,486445391383535689),(1852,1139528365549494324),(1853,68726725271643),(1854,15053106172381042032706),(1855,1842020080779714564),(1856,68726724976693),(1857,60480119504941),(1858,108307734503444),(1859,13429788191944442880044),(1860,119688268305299409180672066),(1861,217710416355372),(1862,2028451434957481429006789376000004),(1863,76473782489586229948162196),(1864,119860593524918),(1865,77078356079854138502127764),(1866,1035947774888738918),(1867,140754468765915),(1868,574474002033251765351130742806),(1869,37782916828106975730901013),(1870,1476534279),(1871,5838905373),(1872,119860593524904),(1873,100067638419477),(1874,10847153946333888954391),(1875,59243416400319521383055493),(1876,68726725247029),(1877,1819512527668027438),(1878,10847153946334090280966),(1879,1139503072822354004),(1880,26575978556),(1881,67623992074276),(1882,9371990951566763212966),(1883,92369446740029),(1884,1135006070466060309),(1886,1008905279020638229),(1887,46734143561745),(1888,9445872513896116764834),(1889,71637415024765417651994760),(1890,68726389776452),(1891,1139548160047554717),(1892,77380661434351570652512413),(1893,468430991464464431),(1894,3837305613436785328133),(1895,38387305919408949462474773),(1897,619027450555899340452879679642),(1898,1842018981268070406),(1899,3557138452),(1901,69827176153135),(1902,8781695141208057634967),(1903,9371986446864738533545),(1904,69217755492009348130791476),(1905,1819524076835520565),(1907,69827176136751),(1908,69826236973103),(1909,1013428127752904905),(1910,10773348928149528936452),(1911,468425493705203782),(1912,77380661434362016550019234),(1913,32437338030094),(1914,623991905946860888497117528197),(1915,963886878959501365),(1916,8560329705972250779719),(1917,6510329935),(1918,9335097462319832473769),(1919,9150598490336890331256),(1920,9445872502350774812829),(1921,1148557009174143166),(1922,262465051428462600009879175172),(1923,59380607877165),(1924,1017931177758515355),(1925,463924093772226582),(1926,66526292648009),(1927,563007134938996804),(1929,59380607868976),(1930,5839069201),(1931,1144050653183541335),(1932,8597119579990615269518),(1933,6678523090535292575892),(1934,1148554809748234456),(1935,623991905946996022877976330372),(1936,9335128966624020021405),(1937,1148557008704381135),(1938,9408956494009484279928),(1939,68008718906355283084607510),(1940,4612154448319676489788),(1941,68726724927508),(1942,47833654919175),(1944,574473999819390250738065793106),(1945,262470492369526738817313333252),(1946,77077839584549018143350918),(1947,1062975419631083653),(1948,3136216737647807332357),(1949,38387305766266768036519942),(1950,2576140874392338474293128824471596),(1951,9298226469626132537492),(1952,2535563671855448907461402672087084),(1953,3726688205987186515988),(1954,32038969473756369778688004),(1955,9224371949235441213587),(1956,69825901322327),(1957,837766848812695697),(1958,68312389455026564260602003),(1959,69823915677937673894011027),(1961,8523669598),(1962,720662261975318589),(1963,32988905766917),(1964,900818889641631796),(1965,495453140528324615),(1966,9445872513895646904477),(1967,7933059317379904643124),(1968,9445881522748531531966),(1969,77077839584557265688633541),(1970,1153058409308496073),(1971,5704491030),(1972,4161183773),(1973,1121515616441466952),(1974,851279296895164548),(1975,1117018059967373385),(1976,8560320698774204096645),(1977,631419546256495266526410383522),(1978,1040457421158686853),(1979,1040457421494231173),(1980,8560329707621518287023),(1981,70126220951332925597876371),(1982,8781695141206782714022),(1983,1122326),(1984,631418941461512557183219908808),(1985,71335183677961894102442152),(1986,139104060399804),(1987,633902378470208070085325897885),(1988,9445872495206566756540),(1989,9445881522747927412910),(1990,62870489056614781230874760),(1991,1153060609606852813),(1992,307042076661112990063823175724),(1993,2150158270771006118239079124811820),(1995,68009751991577410062631048),(1996,860291444757594268),(1997,77380587431177754084917405),(1998,4685941421315644186672),(1999,222108462858293),(2000,9408884439714383716527),(2001,9335083938325132976273),(2003,619038331847659695132846284983),(2004,8302016732800721682577),(2005,4899110929),(2006,9187523507530461675646),(2007,8523669591),(2008,1130507972356915350),(2009,74961813071883310419484692),(2010,495453137709432877),(2011,1013429776953188485),(2013,92369446412309),(2014,1787969188669833225),(2015,139099495915605),(2016,1148554809681158351),(2017,633902378470203566485631565980),(2018,1819524075560075308),(2019,76472970724752899894952093),(2020,1026930677478531177),(2021,224857241894961),(2022,109962438058089),(2024,3984965150914137202761),(2025,1139547610493493461),(2027,631419546256301607894142754978),(2028,71335183677961894102368397),(2029,139102583947432),(2030,571996308160240326075376631860),(2031,8560320698775210991749),(2032,262472608100405034158728986628),(2033,71939609694265668510605484),(2034,222109872504885),(2036,76170886965429261538263241),(2037,9335083949870810767524),(2038,633901768509583003671410941972),(2039,824256599484235796),(2040,468429893160837125),(2041,120411020501188),(2042,8560329707623531487365),(2043,574474000446768720772995268740),(2044,77078356093389128183595165),(2045,38387305779774816394461188),(2046,77075920906969478210011286),(2047,32989308690452),(2048,70125999545369695016329352),(2050,74961259836229473207877752),(2051,1153058409308397769),(2052,109962438246409),(2053,1153045214095073481),(2054,1031444175731146949),(2055,1121518367436087494),(2056,76171514145711771711250580),(2057,6308945987),(2058,14315123807345938309124),(2059,626469297182805273467113865372),(2060,3557007368),(2062,6510190621),(2063,1220695),(2065,1022439175701061830),(2066,9445746397715535356105),(2067,810733704968315012),(2068,631419243951253386574278500514),(2069,9261292464478787043528),(2070,77380587534777040806486216),(2071,77380587629359780612186300),(2072,65894242622850078675615876),(2073,126457260343401),(2074,8486484173537817460935),(2076,53331481927709),(2077,100065692762245),(2078,9408884439714182652111),(2079,9408884439712303341743),(2080,468430992874070095),(2082,981899631222128785),(2083,7932987261437885997188),(2084,65894242622850079749456004),(2085,15053020599040118112285),(2086,180229),(2087,802216581217963559589350285382),(2088,69218862422772157221511304),(2089,1842008535035191302),(2090,70126147164355526415679568),(2091,1783494179029745710),(2092,139650057035828),(2093,486445941138726917),(2094,1144024264971591785),(2095,109963377582185),(2096,1044961022799651021),(2097,70126147164370926223081672),(2100,65894242622850079749456006),(2101,8449590689239293116622),(2102,118761551454356),(2103,3911124121526622322708),(2104,4464580496830585651207),(2105,1013428127954018461),(2106,67103352950414751847989380),(2107,139102583947446),(2109,4612240021110173220910),(2110,2190757759855712394223207185858604),(2111,1139533859148005463),(2112,127558852591779),(2116,32040039515539578343227412),(2122,6571810229540028448037765835702321),(2123,2211045119104011747347490360803356),(2125,1148557009174143191),(2130,9335083949870273822884),(2132,119989687954832939647385604),(2133,50583239294995),(2134,569519521387309359252768997510),(2136,563000536660934676),(2141,9408956501156377116862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b260be80c31671 0x13e406b8fbd0ec1 0x212408f81230a1a 0x38c41fe841b2136) (w 0xcf442188330d92 0x251c3d580c30f72 0xa344258ad7020a 0x30e0be84b308c2)) (q (w 0x2f2c34f83d70eed 0xcf43ee80c3106e 0x4144a38cdf0f56 0x1184146884b15ae) (w 0x280a061c17d0966 0x24e435983130c66 0x1d94403883f15f6 0x2124061828d1096))) (q (q (w 0x3d7c5b48841000a 0xcf624d86e882fb 0x2ef21ebc2330ca5 0x21a364c34b208e) (w 0x24c05280a3086a 0x1d043808719010f 0x91c17e82f91d16 0x2de48388dde8127)) (q (w 0x17ac77e40a38afe 0xfdc1ab46e18b06 0x273c72d4777806e 0x1e2a403c3330c2e) (w 0x6fc0e285cb074a 0x2fda1d2c5830be6 0x11a408b494781ca 0x261e2a284a915a2)))) (q (q (q (w 0x334c25683ab18c1 0x44608883fa8757 0x2fb24e7c0e10f89 0x3d1220cc3890832) (w 0x1c024f7c1070216 0x1c12501c1070216 0x3202518c2fd05f2 0xf042894a3982ca)) (q (w 0x12c43543c18a32 0xdfc71945139116 0x28fe149882c8a33 0x17224cfc46b133d) (w 0x3e9c142897b07ae 0x2976144870a9497 0x2acc563c2330521 0xab45254ad78362))) (q (q (w 0x160c2e582910836 0x19e40ef801904ae 0x292e066846908ca 0x16ac2d483f50c61) (w 0x3e9c1708277160f 0x119433c81df0b06 0x292c2e44b2388d2 0x292e2c18b23050a)) (q (w 0x292c34189e31d69 0x78c00c858304ae 0x9ec5834b2383be 0xaec34e8b2314ba) (w 0x160c0ef8a4b0d06 0x33043524a4b84ae 0x14144ec4a5d87a6 0x15c441787b71042))))) (q (q (q (q (w 0x1bcc3f683a30742 0x297400d84e70d3e 0x31c6c08a3f0d06 0x9f414a80f101ea) (w 0x16a41fa8615041a 0x7ac0ca8d750b56 0x95c2c181ab0362 0xf5a1d0ca4b0032)) (q (w 0x31c14886830dba 0x172c20d82570182 0x28fe2c183a10b92 0x6542d4820d04f9) (w 0x270434d801a94bb 0x20846cd8950960f 0x1bf44624b23905e 0xe8c2b88b23116a))) (q (q (w 0x139c6b989b31c26 0x2c1c37986a5079e 0x44c06683890d06 0x3e8456b8295020a) (w 0x28fc1498a5d03d6 0x17241ae841b0c66 0x6452583a10b96 0x95c2c1800d0026)) (q (w 0xe1456b86528743 0x6cc2e585c900c2 0x1e3251fc58304ae 0xe8451f877b1f7e) (w 0x26d413e477b8526 0x3dc454f8d8115ae 0x95c2c1877b032e 0xb840f5477b802a)))) (q (q (q (w 0xd4c52e827d0c62 0x3dc42d585a91b02 0x5e40d98327032e 0x160c2e485c71566) (w 0x3b4a0bcc3a104ae 0x191c4bd84e9136a 0x35d43bd8d270d32 0x1dee0bc82570b06)) (q (w 0x65c5d6851906ad 0xf3c31889b30b52 0x160c4f1868308da 0x1e363bd83a104ae) (w 0xec6c085190649 0x160c0ca8a5d0b56 0x172a51fc3a104ae 0x5e42c181b31412))) (q (q (w 0x292c7fb876c9497 0x1e3651f878d0742 0x16ac2d483530c61 0x1dec2c1878d032e) (w 0x3dc41c4477b947e 0x2b5c2e58061064e 0x160c3bd81b10c92 0x540bc83a104ae)) (q (w 0x16ac4c8832482f3 0x6cc19381970ef7 0xe842c185c90b8e 0x5ea3c6c179002a) (w 0x1dee3bd8a4b832e 0x65452e847b0b55 0x282436e897b0d06 0x172c0308ad70522)))))) (q (q (q (q (q (w 0x95c2c1877b0366 0x1e340bc80150742 0x160c1d0877a82f3 0x11ec0078a4088f7) (w 0xe1c719447b8742 0x16a417086308f1b 0xec5d6835304fa 0x16aa520c583064a)) (q (w 0x28fc0f58a411772 0x172c6a590810362 0x1e3423d83a104ae 0x18c2520c58302f2) (w 0x4423386830d72 0x16a46c0835304fa 0x28fc19381970b56 0x1e3423d83a104ae))) (q (q (w 0x29041c0837b0b06 0x170c67243a182f2 0xdec1d0800f02ee 0x5e43c6847b1482) (w 0x25ec35241778b06 0xf3c15b862b0c4e 0xe8613d80d282f3 0x429223dc46713b5)) (q (w 0x170e0cb801106a6 0x3ef436788f70ec1 0xe642148817105e 0x2e4196881b0736) (w 0x276e2258f9691ef 0x276c51fcca51035 0x1c2c1188135189a 0x9dc13d822503d6)))) (q (q (q (w 0xadc47b85ad032a 0x189c04182f70d16 0xa443418d2707ba 0x7408984690036) (w 0x95c2c1847b0b86 0x17ac2f385e90ba2 0x5dc2df835d002a 0x12240ea8381070e)) (q (w 0x23de52b839c8463 0x28fa4edc0f7007d 0xd742f585e90ba2 0x65478d4a4182ee) (w 0x1a0c09586a512f6 0x11a4078870b0522 0x5412b85830226 0x2a405582368257))) (q (q (w 0xafc51e8a7d1242 0xd4c07b89db04fa 0x2340958327032e 0x16ec00a82571482) (w 0xf3c1c381770b7e 0x266c50f827c8153 0xc9c341819706a6 0xa440828113094a)) (q (w 0x16fc00a82570b06 0x8c4054838702ee 0xbc7c68dbe8157 0x2a9413e412b81aa) (w 0x12842b881690256 0x1bcc23484970652 0xfc40bc897b0d06 0x160c2d085810c56))))) (q (q (q (q (w 0x17ac2f385e904ae 0x2a41c38177002a 0x16b2095c0ab0462 0x8420bcc19706a6) (w 0x4d406982791c5a 0x1ddc00a897b05ee 0x1a944bd81950b5a 0x742348683056e)) (q (w 0x95c2c1812b02f2 0xe1c0bb80150bd2 0x2ac11880a9079e 0xe644e68fee8153) (w 0x5340b28a3e8157 0x12ac2688a9905e6 0x10dc410412b850e 0xe6c52b839902ca))) (q (q (w 0x48a0bcc14d1036 0x109405882b7a012 0x76c0ff809d0156 0xa44082817905e6) (w 0x13ac27382bf0256 0xec341827d0d3e 0x119c19687770066 0x65c00885ad056a)) (q (w 0x17a42e882570b06 0x16fc1ae85eb0bce 0x2a41c0838702ee 0xe842d640ab8462) (w 0x741ab84691052 0x17a412b85830156 0x2ae054838702ee 0x20b43db850b0d5d)))) (q (q (q (w 0x3c4095c6830d16 0x4aa0bcc25708d2 0xc9c00880f708ce 0x168468b827d02f2) (w 0x160c05480ab0c2a 0x5dc00a85eb04ae 0x20741188381070e 0x2072054c1770bd6)) (q (w 0x207a055c1770bd6 0x5dc2f585d10012 0x3ef2054c0ab0152 0x4346e8849108be) (w 0x205c1ae8b630e7a 0x2ae025882d104e 0x1ac22f83fd1c3d 0x41341c486b30d62))) (q (q (w 0x1843ca81230922 0xc3c1488a63020a 0x12c41680ab05ee 0x8f440b882b1036) (w 0x17a412b85830486 0x16ec1ae85eb0bce 0x2ae05481770b7e 0x1244826806b1269)) (q (w 0xa440828123023e 0x20b418b89f105ee 0x95c13288171036 0x17a4025846f06ba) (w 0x2a40bb85bf0bd6 0x17ac2f3882b0156 0x5dc2f5881f02ee 0x4ae1a784848157))))))) (q (q (q (q (q (q (w 0xc9c0898d511052 0xe1c2308c051222 0x5412b80a90156 0x2ae230812a8153) (w 0x4d417586291899 0x107c2a58fe30d4a 0x13ac25980ab0036 0x35445578aab0962)) (q (w 0x2a40bb85e70226 0x160c12b84610d06 0x107c36d83d68157 0x6cc25885cf0522) (w 0x3f4488412b822a 0x7407a80aa82f3 0x1184341812b02f2 0x2ae05482570b06))) (q (q (w 0x4ae0ca82e704f9 0x7ac7f181b1158d 0x5e6054801504ae 0x65413e82e50269) (w 0x354455784eb02f2 0x160c54380f504ae 0x1a6c7f5801a826b 0xad64fb882e8463)) (q (w 0x107e40f83a1905a 0x7ac55186490462 0x2a414485cf002a 0x5dc2f580ab026a) (w 0x9dc2c18a870566 0x105468781688463 0x2c4056834f1852 0xb940ff820b1336)))) (q (q (q (w 0x2a1c232823103b6 0x34ec00680830192 0x2a42c182890b9e 0x4d408282b70026) (w 0x4d60bb85e90bd6 0x4d413e85a30909 0x3d40bb846504ae 0x5a63508aa2826b)) (q (w 0x7fe35283d30ca5 0x173c0ff869f1ec5 0x266c06f83250366 0x65413e82e5041a) (w 0x95c2c181db03be 0x82e09a80a9002a 0x5dc05585eb083d 0x1a0c054801502d2))) (q (q (w 0x9f2118c58304ae 0x6cc7f182b31496 0x5dc10582310b7a 0x95c34181350152) (w 0x4034242420b8b06 0x4ac7f181eb0c92 0x54105869b0d3a 0x160c12b86830152)) (q (w 0x31543f882b68417 0xbcc68b8487099e 0x3fac8244231820a 0x9dc2d682310b86) (w 0x8c6231900d002a 0x256c13bc9851189 0x16840dd86c30602 0x191c324823104fa))))) (q (q (q (q (w 0x3f8c0bc81eb0c66 0x179c2f482570b06 0x2a40bb80150bd6 0x19e409a80ab08de) (w 0x8f470a42318416 0x35c431986610cca 0x12444bd8537072a 0x434416882f091e)) (q (w 0x12c4c28dd11b8a 0x174440b881b103e 0x5dc00a85eb0bd2 0x82c22a86790156) (w 0x179c41582310546 0x3572105c1770bd6 0xd3c10582b3832a 0x9e415e420b8b06))) (q (q (w 0x78c32986a112f6 0x5e213cc01504ae 0x6cc2e782790e06 0x35407e80fb079a) (w 0x4d405480150416 0xd3c15983cf0796 0x256c416420b8b06 0x12c40f4279905e)) (q (w 0x20ac417830104f2 0x160c2e785eb0c66 0x5dc2f380ab0152 0x2c3400b40ab8366) (w 0x173c05582798c8a 0x95c10580a90366 0xb8411840ab8b06 0x37c535827d0c52)))) (q (q (q (w 0x2ac0bd80fd032e 0x179c12b85830416 0x1a92055c13502ee 0x134415d84eb1b66) (w 0x11a455580d30d06 0xb7c172817881a7 0x160c08980d281bf 0x5dc2f385e904ae)) (q (w 0x1be2069c0ab0152 0x6cc4d386e30a8a 0x25ec35082910b7a 0x17ac2f3825702f2) (w 0x206209ac177002a 0x37c3db820b9f76 0x37e0bb85eb057e 0x20bc2e78caf0521))) (q (q (w 0x6540bd81350366 0x160c06f827d032e 0x34c41680a904ae 0x174400485eb103e) (w 0x3ef475840df82ee 0x9f40918b2b057e 0x41408a817b032e 0x206c40f80d301be)) (q (w 0x95c00481d5102e 0x5dc2f585e90ba2 0x5dc2f580ab103a 0x142c16a90b081a7) (w 0xacc22a8a5a81bf 0x191436e8ea10d06 0x256c4178d91026a 0x173c148863305ee)))))) (q (q (q (q (q (w 0x37c3db8c8f0366 0x20744168009103e 0x2a42e882570b06 0x3540bb85eb0156) (w 0x34c06a870301a6 0x3c407b817a81a7 0x18a44b081ea81bf 0xec14381330b5a)) (q (w 0x19244da827d01be 0x65c2e182890b9e 0x160c23d811502f6 0x34c054801504ae) (w 0x2ac0bb85eb1fb6 0x44c7ed413381a6 0x2ac0bb85eb0266 0x31d4159413381a6))) (q (q (w 0x150c0bc801b05ce 0x12c4268869d0ac2 0x11ec2348aab0d06 0x2a405581331fb6) (w 0x5dc2f485e70bd6 0x4d62c1825701a6 0x6cc2e783d70521 0x3f6c23d85c302f6)) (q (w 0x17ac05480ab0266 0x160c12b80d302ee 0xe5c0924195826a 0x207440d84770cc2) (w 0x18542d0827d01aa 0x18cc32489b50d86 0x115433c801504ae 0x3f6c0ca85430962)))) (q (q (q (w 0x17a405580d30266 0x5dc2f585d10152 0x5e406f82bc8463 0x65c314827d050a) (w 0x6cc4da817b0d86 0x19e411885cf0362 0x11ec00a85430962 0x2a405581331fb6)) (q (w 0x95c06981770bd6 0x5e60ca81350b06 0x364c2e781b11d81 0x5e437b84d11636) (w 0x4cc7ed8015032a 0x179c2f580a90156 0x160c06981770bd2 0x173c36f829082f3))) (q (q (w 0x152c2e1817b0366 0x2ac0998fdb08f6 0x34c0bb85eb0152 0x5e409a858304ae) (w 0x170c080812a832b 0x3c8c376896f12f6 0x65425784d111ca 0x11ec09a81790d32)) (q (w 0x2ac06981331fb6 0x179c2f580150152 0x160c12b81770bd2 0x1b7c36b896c8153) (w 0x3fac7b686c28157 0x2ac2e7838708da 0x349c148897b0dc2 0x1a640d980a90b06))))) (q (q (q (q (w 0x183c26340d38c4e 0x179c3618f6d1fd6 0x25ec37080ab0b92 0x1a6405485830612) (w 0x3c0c26340ab8c4e 0x16a47f585e70b76 0x1b0a080c6270b06 0x814814412b8d32)) (q (w 0x2ac080812b1eda 0x2a42c1838706fe 0xa82055c6270366 0x2ac6a58101953a) (w 0x6cc05480d304ba 0x34bc26740ab802e 0x4542e58a9d0bd2 0x160c31380ab00c2))) (q (q (w 0x402055c0170366 0x34e6a580a90366 0x40634186dd0521 0x169a069c0d302f5) (w 0x3ff40f54133a01a 0x17ac6848fa1031a 0x133480682a1026b 0xe1c1bf80610152)) (q (w 0x9cc3db41778366 0x2484409881d105a 0x1b9431585631fb2 0x19ec12e827f03d6) (w 0x40c7d08101049e 0xa5c2f38c4f08da 0x160c0bb84c10dde 0x2ac00b81b30152)))) (q (q (q (w 0x34c0308387002a 0x332464540ab82f6 0xa5c80681778f16 0x2a405584cf0992) (w 0x5ec069837f070e 0x34e7e6882a8157 0x5e641c80091075 0x656459816d1185)) (q (w 0x5de05481770541 0x207422b8cb11025 0x231451788b88463 0x1bac11888a71076) (w 0xa8466e85e71e3a 0x207a12bc32d0152 0x95c0bb4273875e 0x5de0bd83870156))) (q (q (w 0x11fa12bc0e91039 0x18ac645427f8d02 0x9fc148897b0542 0x540548177201a) (w 0x18405580170366 0x403409a417782f6 0x16a40c68f7284ff 0x4d408083f504ba)) (q (w 0x11b46f185eb0b06 0xe1c030817704fe 0x5ec00b81b3002a 0x4cc674878a826b) (w 0x5de2f38583201a 0x9fe1fc83f71915 0xace50481e30d49 0x138a15bc33313a1)))))))) (q (q (q (q (q (q (q (w 0x25a215ec45909ea 0xc4c35a821707c6 0xb7e5b98b5f0632 0xb9e41f88351091) (w 0xbce33b86a11ee5 0x193a17ac5e705e9 0x15f4248835d0722 0xc962cb85910cde)) (q (w 0x15642ad84f11a99 0x116c72d43d79ba6 0x1c9c39686fb03ce 0x25b21f1c06b00de) (w 0x6f423c43f78dda 0x74e0e981a4837b 0x74c39e821d062d 0x210c32e86550b72))) (q (q (w 0x74e722861f0bca 0xfe682b823d1d95 0x1c042f2884303a6 0x36c41981e70e6a) (w 0x10a41fc41d381ce 0x179442181d30792 0x36c3808ed51836 0x390a0e9c83301ce)) (q (w 0x186c01489ab047a 0x1a542c78c9f1cb6 0xccc42186690cd6 0x2afa20fc28d1072) (w 0x29240d5845f8afa 0x195c32c88130b1e 0x26c44d586330666 0xa3441c841f0d9a)))) (q (q (q (w 0x39e400288370bca 0x198220fc3011092 0x125e1df84290c4a 0xcbc21783d908e5) (w 0x204c770849712d2 0x1a4c4d58243047a 0x210c33586950d1a 0x20fc14688391066)) (q (w 0x12862f58ff4892f 0xea2263c54116d5 0x1bc481743a981f6 0x138e2338786899f) (w 0x35ea273c6f110e9 0x152c48f44eb8a8e 0x10ce00a84328b43 0x34f22d1c5e318bd))) (q (q (w 0x181431245ad888a 0x67e261819e8b7b 0x16722dfc0f91021 0x176c402459d8702) (w 0x183e2238fdc8c0b 0x1faa0b4c67702d1 0xd7c61946258b06 0x1a8619988c08c9f)) (q (w 0x3772385c0d91375 0x3ec575478787c2 0xb262ef82c88fd7 0x415a178cfc305e1) (w 0x196c84a47f196b2 0x99e80982668cb7 0x3fb2402c5d520e1 0x2dbc4be481181d2))))) (q (q (q (q (w 0xb7e5ac82de9053 0x272051c5d50145 0x89e05b80af044e 0x1bf243ac5d911d1) (w 0x11d41f281211712 0x26da460c95908ae 0x23044858003080a 0x3a1458f40038dfa)) (q (w 0x230600485d101d2 0x230440980a9053d 0x320c0b6882d0d0a 0x3482460c00918d2) (w 0x11c475480dd0c2a 0x94248fc2cf065a 0x218a107c581041e 0x5b457b88750152))) (q (q (w 0x3ae46fd49358012 0xa49ac16d126a 0xf942c582b1021e 0x2d44138826d12b2) (w 0xb3c07489a51726 0x5b41c780091966 0x230449e8003926a 0x358c6ca458b8012)) (q (w 0x11cc07380db0a0e 0x101418f845712b2 0x20c2485c6fd1216 0x161c485832d1c6a) (w 0xe3c37e835d1a96 0x162c00188c1126a 0x37641b880089217 0xc46080091216)))) (q (q (q (w 0xcb467f4371821a 0x93c4718d0904fa 0x391c2ec818f057e 0x162c1b8884316a2) (w 0x5b400488c10006 0xb4c120400388ae 0x162e00a897a86e3 0x362c009800b0269)) (q (w 0xf3c1e585831a96 0x242e2f288a29183 0x174424488c120bd 0xf0c579868501a6) (w 0x3c7a49ac0090006 0x24f62c18d8b0016 0x417a4acc01102f5 0x2bcc1e18935127a))) (q (q (w 0x5b4237848901a6 0xc00485d10d0a 0x12246c5905e926b 0x2bcc2c180d30ba2) (w 0x24f600486850786 0x24f40d685391e61 0x34c1e1890b20ba 0x174422b868502da)) (q (w 0xe00189350012 0x242e34784d50d65 0x1d2249ac54507ed 0x7bc2c8442d885a) (w 0x4c08990ac8e93 0x3ef429d871c927b 0x8640af815b00d6 0xc0457481231656)))))) (q (q (q (q (q (w 0xba40a9415f9356 0x3400980828433 0x17a41a685aa8e3b 0x160c2f4894c92c3) (w 0x15143768574929b 0x266e2a28cde92fb 0x269e432880110b1 0x15ec4ddc44b1d29)) (q (w 0x59425d8abb19a2 0x1fec5728d10939b 0x3e451c8da31a8a 0x5b445684c11a06) (w 0x59437889cd117a 0x5b402588ac8ff7 0x15ec55d85ac939b 0x2c4c09249d182ca))) (q (q (w 0x16b404689ab0472 0x5944be88eb1d2a 0x22b4230848101aa 0x12622d6c9cd117a) (w 0x1094226889b0786 0x3542d6853f0ae6 0x11845808481065a 0x5944e688bd115a)) (q (w 0x57c082840e8933 0x49c226889b10f6 0x23ac29f8d0b0ae6 0x5940b688bd12fa) (w 0x16b622289ba82bf 0x235c196862707f5 0x18ec26c89bd08e6 0x1b3c368890f0d26)))) (q (q (q (w 0xf7435388e310f6 0x199a1fdc89b0602 0x395c3b48243087e 0x18f431d873f12d2) (w 0x2e3436786d10d26 0x27c2a988e310f6 0x37ac1c788eb0602 0x239c1fd8fa311ae)) (q (w 0x3a541ee808d0de2 0x15cc2bd851b0a86 0x25f4475815f0b5a 0x22f40b281390aa6) (w 0x4e41fd415f82da 0x16f433043fb811a 0xccc11e82431ce2 0x220421488cf0c76))) (q (q (w 0x3a410c8840887f 0x1364837421981aa 0x23ac1fd843f09ba 0x238c43d85e505de) (w 0x226c35381390aa6 0x8641ee83cb0972 0x12ec4738165011a 0x8660b688bd02be)) (q (w 0xafc1fdc87911d5 0x4947de873c887f 0x209434b80e90582 0x21e4595823d0486) (w 0x23ac471887b1356 0x150c2bb86ed0d2f 0x5942d682191d2a 0x22f40af84b91136))))) (q (q (q (q (w 0xbbc34b421982da 0x12e444d821907a6 0x57e0b688bd02be 0x86622285430ae5) (w 0x274437888e70932 0x57c45681650966 0x2dec3fd89288933 0x12c47386f10982)) (q (w 0x57c4568499117a 0x131c21f86c082bf 0x13046d18e950d36 0x22b44e688e70de2) (w 0x133a21fc8bd02da 0x110481684e70296 0x10fc2b381311d2a 0x239c26086f11a26))) (q (q (w 0x22f40b688ad139a 0xd646f98824887f 0x52c7c484cf18ea 0x1bc421f857b01f2) (w 0x22b44e688e70982 0x239c27388bd02da 0x22f40b689cd115a 0x216c14b8824887f)) (q (w 0x133e12389aa8933 0x1a5e4af85ad91d6 0x1da60af87a90296 0xafc12383010621) (w 0x25f474a88eb159e 0x57c3d487691b46 0x10fc25d86f11b9a 0x534064880a8ed3)))) (q (q (q (w 0x159e25d85671242 0x159c67e838b0231 0xfcc22386bd0cf2 0x12ec3788dcd07e2) (w 0x15141fd41198796 0x10fc37884bb0ae2 0x16842d643f3857e 0xfcc08c8e9507f7)) (q (w 0x1bc46e6815f0f52 0x1a5c3b4843f0976 0xe2a08cc15f0f52 0x15c467e84a9088e) (w 0x23aa1f9c6790796 0xbbc2d645679356 0x10fc0af87a90796 0x150c1fd85708b5b))) (q (q (w 0x1ea46e685ad1d2a 0x159a1fdc43f02be 0x1ea41fd82470dda 0x3a416e43fb82be) (w 0xbec17f8319024a 0x23ac56e8317061a 0x1a9c47186ed048e 0x21022b3c89b00e2)) (q (w 0x23ac074869912de 0x1c412389ab024a 0x12cc45685671136 0x239c1fd843f0972) (w 0x4e40af87a90232 0xd546e785aa8233 0x271c361415f8322 0x77c0f1824c87f7))))))) (q (q (q (q (q (q (w 0x10fe757882c849b 0x87610e82210b71 0x1fb22b3c105120d 0xf3c23645ad8712) (w 0x19f46958a97001a 0x118c65046978be6 0x1fee20c8aa28ed3 0x202e53f800311f1)) (q (w 0x16a43bb818d04a1 0x9462c1820f1916 0x169a46bc299124d 0x412a494c3451d86) (w 0xde41dd496f9c0a 0x1ffe73887fe92fb 0x26ba4ddc5d51705 0xccc23c8e5b07d2))) (q (q (w 0x287e58b8c1493a3 0x39f4291851d0792 0x188c71b8e4e9473 0x28fe1b189128c47) (w 0x27c2520c38b154d 0x1e5455e4a4b848e 0x2ccc6808049107e 0x37ec6e8874101aa)) (q (w 0x8f412182f9021a 0x20cc42189f11ade 0x297639d8b0494b7 0x1d044b487511701) (w 0x3d040de4a6387be 0xcc457f839e94d7 0x2a661af8ba8952f 0x121c24080370551)))) (q (q (q (w 0xaa668183a90fc6 0x2a9c1d4c35d1491 0x2a9e06a8f54954b 0x35e2557c52b12d1) (w 0x35b20cfc31b033e 0x2e846254ab385aa 0x2b1e6188708957f 0x148c567c4270ab5)) (q (w 0x246e48d829095cb 0x298a575cafb0625 0x1b3433083050606 0xb9c6fc833b0c46) (w 0x15f434686330c2e 0x21244bc883f15da 0xdec3fc85f11b3e 0x20cc421838f000a))) (q (q (w 0x6ac41d828d1072 0x30e2311c927108e 0x39c6fc8e8903ee 0x185c5068abd1582) (w 0x20cc421868d100e 0x249c423841f0666 0xc0424b86cc883f 0x107c41f8de30c66)) (q (w 0x20e43118f59106e 0x212c82c883b051a 0x39a220fc927108e 0x183e25c860f1556) (w 0x1c1220fc41f1025 0x594550462385fe 0x212441e80d515f6 0x20ec73c8da71bf6))))) (q (q (q (q (w 0x2a8615f8927108e 0x39e419286171091 0xc9649388471076 0x2af438080490f29) (w 0x5445758afb1d16 0x6341038205107e 0x17c44198843039e 0x4134091806703da)) (q (w 0x2bde41d80051092 0x3a2c57fc0690e01 0x8e412583170f32 0x324091904d15ee) (w 0x210c08281130182 0x2e40f681ab1066 0x2840218de68193 0x3540a8812702b6))) (q (q (w 0x413408f8207040a 0x19c11c81cf15d6 0x20ec0868123062e 0x21242f8838f1066) (w 0x2fe2050c2f7000a 0xa44050820786f6 0x107c05c825f0192 0x56a064c5f10356)) (q (w 0x43408f80a1017a 0xbdc10380911076 0x19fc03b829100ca 0x6ac1bf85f10a32) (w 0x3545814065883e 0x20ec0bc8dfb05ce 0x15f45768065022a 0x17c467c85190ebe)))) (q (q (q (w 0x1964938847000a 0x10d42018a6b1071 0xcb41a580690442 0x48c53386630cce) (w 0x47c06a803f062e 0x1442488331086 0xbdc319891a8123 0x24408283170cc6)) (q (w 0x3cdc41f8aed0c2e 0x1e6411c82010406 0x62c03e8d5b039e 0x7b406480650fc6) (w 0x1442485f10356 0x20ea032c927108e 0xdec28d80918926 0x191c81f8e0906ba))) (q (q (w 0x242050c41f0fba 0x25e428d84a706ba 0xa4408282f31c12 0x25ec0d585f11fae) (w 0x24620f87dd00ca 0x10ac121823d14c5 0x20f433186610b1e 0x15f441f860f0c2e)) (q (w 0x2a7c6cf87f906f6 0x7ac15180910c66 0xe3c41988430142 0x41417980051092) (w 0x6ac2f88fd70522 0x107c3ee806512f6 0x20e2050c01f0016 0x12841ae883b0dfa)))))) (q (q (q (q (q (w 0xa440828d4b0ff2 0x25ec0d585f11fae 0x32620f87dd00ca 0x3243f180cd1969) (w 0x3f5c14882f319f2 0x1944bd81ab0be2 0x73a064c41f0fba 0x68411c824719d6)) (q (w 0x2bb430b80a10cc6 0x24431980c9107e 0x1442485f10356 0x1960328927108e) (w 0x30c048c9e91079 0x2b441c87b91e4e 0x1d0401a81e71666 0x8e4121823d039e))) (q (q (w 0x212201ac8331086 0x198c41e861711ca 0x7ac15180351bda 0x1f7431986471a76) (w 0x1ac033811f0016 0x314c4bc40358246 0x248c3cc80351c12 0x25ec7eb8291020a)) (q (w 0x6ac20f87dd05e6 0xc5a01ac065106e 0x1c412380a502ae 0x1e64050c43b1246) (w 0x20dc0d580351ab6 0x10a4333403580ca 0x3a2c17e86430c36 0x210c50183170f0a)))) (q (q (q (w 0x107c36385b11066 0x2392052c065106e 0x20f430b884912ca 0x107c0528ded0cc6) (w 0x3132052c065106e 0x1f74108897b11ca 0x107c0e381cb124e 0x127c1cb8baa8193)) (q (w 0x32430a86610b2e 0xafc16187b90112 0x2ecc18981851092 0x1c1c39e8e8b0e4e) (w 0x42c0838a030df6 0x20dc05087991066 0x90c01a884300ca 0x20fc00f80a5047a))) (q (q (w 0x102c2068160819b 0x1cf474586430626 0x8f450180cd0f0a 0x20cc42180a50486) (w 0x7c20f86c70b62 0x1d4c04840a5907e 0x2e7406440918186 0x165c56086151092)) (q (w 0x127c00f81851d16 0x48c5958fbd07c6 0x20e44eb80891066 0x29401a811f0122) (w 0x20dc41f80a10f32 0x32c421841f00ca 0x20dc0488839093e 0xd641f841f00ca))))) (q (q (q (q (w 0xc6433381f71585 0x252065c2430c36 0x2ec11e815b1102 0x28c437d8317017a) (w 0x14845c340bb8e36 0x10dc2ae89a31856 0x186442488e5107a 0x1c9c0c285971582)) (q (w 0x47c41988430176 0x20fc09180cb00d6 0x27a4580883c8177 0xcb424f88390186) (w 0x29401a82870176 0x19441b80a1003e 0xffc1b94035883e 0x3b541cd839f0eb6))) (q (q (w 0x19bc62540a58236 0x49472d806f07c6 0x29608580a4819b 0x21246e580c91df1) (w 0x165c56086150cba 0x1e642c5808b062e 0xf8c625857d13ae 0xbdc18982bf0246)) (q (w 0x16c424480a50176 0x20cc24f80cd01ce 0xd472f80911072 0x20dc20f883f0142) (w 0x2ee493884700ca 0xf8c05d80cb0309 0x33407380a50246 0x20fc24485b11066)))) (q (q (q (w 0x397c0488839093e 0x19420f8837006a 0x24612f8290806b 0x3a2a052ce5f0fc6) (w 0x48c59583171f7a 0xa4433181050c3e 0x1e40e78fd70472 0x1f7405281911ab6)) (q (w 0x68c2f588331086 0x34543cc84831072 0x107c01a8de30c66 0x29603288370356) (w 0xc4c0b28aa70249 0x30840e784d100ce 0x6346ad824b0116 0xbdc2c582870dbe))) (q (q (w 0x1f740a387b9014a 0x20e432281a30bd6 0x249c68a87990906 0x107c01a8de30c66) (w 0x29603288370356 0x275405dc4a50521 0x1a644bd8fd71ee6 0x17ac05288491dfa)) (q (w 0x1f7401a85831a96 0x211a01ac1ab083e 0x73a052c9271eb2 0x3f5c3cc8f4b031a) (w 0x25d413c8d1504ba 0x17ac4608d8b0c66 0x5e43ee85831bc6 0x107c0d580a5006a))))))))) (q (q (q (q (q (q (q (q (w 0xc92064c065106e 0x25d40e7810d02fe 0x1e64125883b1b16 0x20dc064883f0142) (w 0x1940d580a5006a 0x5fc22981ce8197 0x92c065857d0b22 0x39e442486171076)) (q (w 0x1e640d580a5006a 0x20dc064883f0142 0x32e493884700ca 0x146c40683971ba1) (w 0x210c173833704ce 0x20fc30b8927108e 0x15f474c41579092 0xa4408281570cde))) (q (q (w 0x32c179897b1fae 0xd441d8e790fba 0x20dc20f81ab014a 0x324493884700ca) (w 0x217c2a9876a8197 0xb6c0b486331776 0xb5428d888106ba 0x2af4247849109aa)) (q (w 0x19a43378589142e 0x26c1c4416192f6 0x278c2dd8061046e 0x15f40b0416982d2) (w 0x414192816902ae 0x20ec00488330522 0x29401a8e791092 0x20fc05087990356)))) (q (q (q (w 0x211c03288370192 0x32c0e58843124e 0x55e20f87dd12f6 0x7ac04b8647046d) (w 0x19ec33f825d0ff6 0xd43ee897b02ae 0x2843cc81ab014a 0x72c20f8065106e)) (q (w 0x2ffc78c41578196 0x1be402e85410ad2 0x173c37486e30832 0x58649388471cf2) (w 0x10bc11e8dc512d1 0x18cc33086630852 0x5a60f688331086 0x2a7c72980590551))) (q (q (w 0x15942b08f190522 0x1be42b4867f0cfa 0x5e437486e302c2 0x299c065815702d2) (w 0x20fc30b80a10f32 0x211c73c88490192 0x29401a883b124e 0x107c03288370356)) (q (w 0x104420e80b080b3 0x18457d83890116 0x1a2c7d887fd157a 0x7340ab816900b2) (w 0x1e6453380cb0396 0x32441f86170142 0x249c4238e791092 0x6ac05280351076))))) (q (q (q (q (w 0xc4a02cc065106e 0x55c02c82f71542 0xd441b80a10f32 0x275201ac065014a) (w 0x1cea02cc1eb13c6 0x19672286610852 0x28625885c50dd1 0x146c2a289e11079)) (q (w 0xd601a8812814b 0x2ecc60b8aaf13c1 0x42c76a40c9964e 0x1d847de81250246) (w 0x322065cb2b0792 0x14ac4b58b73047a 0x13f459389e11b32 0x28d2064c8331086))) (q (q (w 0x358459883170cf2 0x2cec05782270472 0x594226807b0112 0x2bfc04941578972) (w 0x1e641b88ae91d16 0x20cc4218b2b02ae 0x5e405281470f72 0x249c23788471bb2)) (q (w 0x37c460f87e3003e 0x294064883d0972 0x211c01a8dd902f2 0x6f2049c92708de) (w 0xe441fc40a59d12 0x210c74480a503a6 0x249c42387b51066 0x10a41b0839c814b)))) (q (q (q (w 0x39c0858a03014a 0x32641981250246 0xd842dc8db50349 0x11d20a3c6370852) (w 0x51c4d78e89014a 0x1ac7de87070e6a 0x1ed459580c900de 0x20cc4218093106e)) (q (w 0x211c01a8dd91082 0x282c0654093924e 0x20f2052cb27085a 0x1441b80a5126a) (w 0x210c3ee80931092 0xd46ec81791066 0x24e493846f108e 0xb7424b85091379))) (q (q (w 0x14cc29d866b12d2 0x25c448e8bc9106e 0x90c11e8849000a 0x210c4d5887912b6) (w 0x37640bc88411066 0xc04493846f108e 0xd4049884b1362 0x21244fb883a8127)) (q (w 0x211c41c828d1cf2 0x21c2064c093124e 0x37ec1b68d4317e2 0x32e4898527021a) (w 0x16520a3c23d12d5 0x2dcc21585210862 0x20ec06185590aba 0x20cc4218bb30196)))))) (q (q (q (q (q (w 0x20dc00288491072 0xb7c2ae40059082 0x55e28282d50197 0x20f404980350009) (w 0x20ec06189e8800b 0x24c41c883d000a 0xe747de8e0482c3 0x1451f816082d3)) (q (w 0x1601a8841107a 0x20e406183211075 0x249c42385dd0126 0x41ea0b0c0351082) (w 0x1ad411e866918ee 0x14f20bcc3190d66 0x8f43a187790642 0x198c2178e4a8317))) (q (q (w 0x1aa463b818b0cce 0x5d20c5c6690d1e 0x224470e883b01aa 0xbf441988430e82) (w 0xfdc4248b7316be 0x32442580050a36 0x5843ee80931072 0x220c3d5883a82eb)) (q (w 0x1d3c3f841a186ba 0x5d418b823d0cb6 0x5e40c586af0c3a 0x2d7c2a988331086) (w 0x1f741fb884916e6 0x249c42388410bba 0x146c1c781a102c2 0x20e4064884b000a)))) (q (q (q (w 0x16e20b0c0350126 0xc5c0bac2150436 0xcb423f4179843a 0x328441f857f106a) (w 0x21240b08837097e 0x212c002851b07ee 0x1f7404988390192 0x249c42380351082)) (q (w 0x249c0be884682c3 0x5f625984a906ba 0x25604a80bd02b9 0x248c0358fbd07fa) (w 0x1c7c0be88370716 0x5e45b987f10e82 0x212408f81231766 0x12a408283f706ba))) (q (q (w 0x1d4c25985451336 0x210c3ee8f5f0186 0x20e401a88411066 0x14064884b0126) (w 0x2f6493884702c2 0x2104061c10d1589 0x43424940c9806a 0x12fc22983b482fb)) (q (w 0x32441b817d06ba 0x1405e81611076 0x211a0c5c0931072 0x20fc2bf892705ce) (w 0xcb45a4818a8343 0x32441b8ca10342 0x58400280931072 0x2f473c88491076))))) (q (q (q (q (w 0x249c42380351082 0x3268268dee817b 0xed419683490341 0x12441ae84631aa6) (w 0x4146b48837097e 0x1154230883b1cf2 0x211c01a8841017a 0x5860498839124e)) (q (w 0x32ec3dc8afb14b5 0x12fc23281610fc6 0x21240828d69106e 0x1154230883b1cf2) (w 0x249c4238841017a 0x3dfc01a80931072 0x1f41504161820a 0x1f8c03b82a08317))) (q (q (w 0x2f423289270316 0xa820c5c0931072 0xcb40d041a3924e 0x12441ae83b520a2) (w 0x1f8c6a981a3021a 0x20ec231846508aa 0x118473c80351082 0x12fc4938847017a)) (q (w 0x6860c580931072 0x2bac17b80cf0521 0x2c1a58cbb071a 0x1a0425f818b0342) (w 0x118473c8849006a 0x211c0498839017a 0x20da067c161124e 0x210422a80cf0ece)))) (q (q (q (w 0x2f4230883b006a 0x1600280931072 0x244c0868d430191 0x5e438240358a4e) (w 0x1600288308127 0x292472d835d1acd 0x3268118b96817b 0xa9a067ca671e81)) (q (w 0x26bc23b416187a6 0x68620e8e588317 0x1eb20d1c3db1795 0x2e346e9855b03e2) (w 0x21e46138b65162a 0x22ea0d2c301062e 0xf9450741bd8bbe 0x15042a38bd0838f))) (q (q (w 0x138c1e880168397 0x74e0158a5c839b 0x322100c69f0dc9 0x212064c37b0972) (w 0x3544cc80a7057e 0x1c61238071024a 0x7ec09d802707d5 0x21669c8886804f)) (q (w 0x2cb209dc0890161 0x1b241dc428d8a96 0xaa60f0817a854f 0x22d2173cab71529) (w 0x582190c8c51016 0x17cc34443258a92 0x3e4079817a866f 0xe3607c89328717))))))) (q (q (q (q (q (q (w 0x1a7c2a4812d12a9 0xf462a48d288723 0x2df21edc4010ab9 0x1ec75343eb97c2) (w 0x12401a8dc687f3 0x244c2ad8dd307fe 0x413409185271956 0x103664180088807)) (q (w 0x106608a811302f5 0x107600289d71be9 0x107e4638003116d 0x10d63e280030f85) (w 0x2060d98c6b0101 0x44c555840f1795 0x24c400b44538972 0x120e25c811509c6))) (q (q (w 0x25a2247c4bf12c5 0x25c11b44979d02 0x7e41384097835e 0x8de16b8e4f035f) (w 0x1f0a149c2930009 0x22a224fc4fd0a0a 0x12c2253c8b90012 0x374c5ab45659796)) (q (w 0x16264e688bc8ad3 0x122cad07f1171 0x1e2c0bf827b0a9e 0x361223ec0d508fa) (w 0xe40dc81030026 0x28bc42b84c51b02 0x11f442985e70b06 0xe8c1c445bb800a)))) (q (q (q (w 0x6d42d38c0f0836 0x40c0ed82090026 0x179c2c180390332 0xe8c7bd81028073) (w 0xe43c58d810076 0x11f42f385830b76 0x6d614c88148073 0x1201cc4890072)) (q (w 0x215c13d85bb945e 0x215425e84bb1b02 0x160c23e88530072 0x398c43240398bce) (w 0x160c77e886304f7 0x11f614c80050bce 0x118c65a82750901 0x215c7488a2f10a6))) (q (q (w 0x3c747e08c4f0da6 0x16a443183f508fa 0x77c0c68efd0f16 0x1466e85e70b06) (w 0xd3c31842758532 0x179c2c1878b0b52 0x1740a4879a88fb 0xeb41c489990a3e)) (q (w 0x18c41f883bd090e 0x214c16787e10b4a 0x1760028863145e 0x4cc23182bb09d9) (w 0x7140e18a9d00ba 0x28bc429847d0372 0x313c36a885710c6 0x25047e082f31ee6))))) (q (q (q (q (w 0x1f842f385831e3a 0x9d414c800519ba 0x118c6ce848080bb 0xa6400282cf02fe) (w 0x34d4099414990c6 0x14431868d0292 0x106c02e88650532 0x179c0dc85c9153a)) (q (w 0x405c09941498b06 0x380c0bd8f4f1a06 0x106c0a483af10aa 0x160c0dc8a9d0b92) (w 0x4ce25082990bce 0x28040bd80c50d05 0xebc42a8e0308c2 0x4cc2d4847d0d6e))) (q (q (w 0x33742f385830942 0x12a2062c2750532 0xdec0db84691822 0x380c1ab817b074a) (w 0x364a099c5e70b06 0xae423d8e91022e 0xdc58487bb02a2 0x321c099800d0076)) (q (w 0x41dc35d88571c06 0xcb41fa86310de2 0x179c2c1878b0b52 0x214c02e827519ba) (w 0x9ba01dc299018a 0x1435b8683049e 0x2c47d5879a8267 0x11a409985a70eee)))) (q (q (q (w 0x367c0bd885120c6 0x337437890771c06 0xa6406288531d46 0x70c0e2819102fe) (w 0x2a7450482350836 0xec0dc85c900ba 0x218a02ec5830bce 0xec0bf805d0a9e)) (q (w 0x1406288531d46 0x66423e403b8532 0xee01d881480bb 0x12dc42a81b5075d) (w 0xcb458440c58076 0x3c040dc87bb0f16 0x1f841c086490b96 0x214c2f38583190e))) (q (q (w 0x126c54e4133a0ee 0xabc15c818912fe 0x189c748847b08ce 0xec2c186c10d7a) (w 0x26643cd41498dc2 0x1b1405882bf0373 0x9fc4e18627038a 0x194c6a08e91046a)) (q (w 0x418c0a486990d36 0x160c64385530266 0x31483b85e70536 0x3160da803b0d0e) (w 0x4ce26184bd20ed 0x215c26084bb20ed 0x31601d8133018a 0x1e6c3dd816504a1)))))) (q (q (q (q (q (w 0x1416789991b92 0x218c2f382990072 0x130442984c5018a 0xe640a803b10ae) (w 0x218c0a4c2990b75 0x3164298039018a 0x21440dacda710a9 0xec06284c3096e)) (q (w 0x245201cc8150072 0x267c00d403b8582 0x70e1aa881c818b 0x7162f385831fbd) (w 0x145178297103a 0x28bc40e42518152 0xae60548275800a 0x205c13680d91231))) (q (q (w 0x93c15dc2cf0b0e 0x6cc64a80610522 0x2a1c0f6817b0082 0xa5c12882b900ba) (w 0x1b4c36b80a9000a 0x1bd42f38583190e 0x5ea128c55319ba 0xae62c18a87038a)) (q (w 0x94614b82511059 0x1a7c7e081770035 0x76c2c18a8703fe 0x5de054805d03be) (w 0x9e412782bb1059 0xe1450480ab079e 0x5dc0bd8041192a 0x132402e81db03da)))) (q (q (q (w 0x154c0548005052e 0x9442f38583190e 0x1a7c2358cb480bb 0x18ac14b81988157) (w 0x6c1a28c8b0f16 0x97c0548fc10156 0x5de3188d468157 0x8340a8849f1d51)) (q (w 0x156213cc6150b02 0x3f641028151093e 0x366c0bb82790b52 0x34434b80c7068a) (w 0x130c19085e70b06 0x2a4002829704a2 0x1fb41e5817681a3 0x1a0c35282b303be))) (q (q (w 0x160c64380a901a2 0x34614b825f0bce 0xf3c3f683a31365 0x5ec05580d107a6) (w 0x179c2c1805d0a32 0x66c258405d84a2 0xf2c32981010db6 0x11a456b86831e3e)) (q (w 0x1e3420c817b04be 0x321c02e84bd096e 0x17612885e70b06 0x25ec24a86870dc9) (w 0x160c7d0805913c6 0x27b441640ab8bce 0x8d405880d19932 0x321c05586531a82))))) (q (q (q (q (w 0x418c13f8251002a 0x160c2f385530796 0x6440188c8b0c56 0x1402e83530f16) (w 0x64406841018152 0xd4c05480050f16 0x272405840d180ba 0x172c0d88ae101a2)) (q (w 0x64401881010712 0x9fc1a990630f16 0x154c2f385830796 0x113a068c05d0016) (w 0x28bc0e14101882a 0x3444d98297105a 0x1402e85e70b06 0x3e8402c40d18152))) (q (q (w 0x12f413a83208337 0x17406884c31eee 0x333a02ec0a904a2 0x309c41740d1897a) (w 0x179c2c18c870c66 0x8145f441c3852e 0x25040558a590c52 0x160c14b8fdb0386)) (q (w 0x70e02e80150bce 0xe2102c2891b25 0xa5c40f41c38386 0x2a1c7ef817a846b) (w 0x194c0ed8d470d6e 0x27cc3c684610b3a 0x179c0548297096e 0xebc11a42518b06)))) (q (q (q (w 0x94211ac0a900ba 0x321c0e182350fca 0xe402e85e70b06 0x97c2348cb480bb) (w 0x179c2c1878d175a 0x8d652b8a368387 0x6641e5800b0b59 0x322c3c589b30412)) (q (w 0x2082128c5e70b06 0xb3c73542758976 0x5fc0028a7f103a 0x322c10481990fde) (w 0x373213cc78b0152 0x2084159c6f10976 0x8240cc86270022 0xe043c580a91916))) (q (q (w 0xa24257427984f2 0x172c0558cdd0daa 0x2ae2c185e70b8e 0x2ac3f682750409) (w 0x82413c85cb0b8e 0x542c18c8b0f16 0x76c0bb40ab8bce 0x446d5847b1412)) (q (w 0xa2454e8381094a 0x179c2c18cdd0506 0x9d476e84190152 0x179c2c1841906a6) (w 0x103c37a42058156 0xd4c008427988f6 0x1a9437888208577 0xfd43418d4703be)))))))) (q (q (q (q (w 0xaec0bd835708d2 0x33741408279201a 0x81405580a90f1a 0xe0462785c9172e) (w 0x9d42c185e70b8e 0x2c6c3698a0884f3 0x16a46a381c303b6 0x337405485e70b06)) (q (w 0x1fb40ed8a088387 0x20843788f1d02ee 0x33746c981c307ea 0x2ac102827904ea) (w 0x17405485e70b06 0x2b8c3db40ab8072 0x2cc0b28005103a 0x11b40068f1f0102))) (q (q (w 0x108415c868308aa 0x7fc64a828107a6 0x282431286531852 0x5dc0ed81df0406) (w 0x160c3788a7f0b02 0x70e66e80a90bce 0x81645c83af0de9 0x4920e1c3f50385)) (q (w 0x2cc0b28275883a 0x3c7c1dd808100ce 0x32541e584210572 0x18943298c2903fe) (w 0xf40ed81df1412 0x3e0c2d48d471fb2 0x160c10286f10386 0x20605485e719ba)))) (q (q (q (w 0x337404086ef1041 0xef40cd82508103 0x7141e783f108da 0x542f385831366) (w 0x8240cc8031001a 0x6663c580a91916 0x66e1d786f11171 0xbd453f89f7103d)) (q (w 0x33740cd81990102 0xa0434140818152 0x340ef846d0d4a 0xf2c1e9835702ee) (w 0x130426281e904a2 0x17240d985c70152 0x20441085830bce 0x66e20d81e88333))) (q (q (w 0x7fc23682811969 0x5dc78f81df001a 0x1fb40d883cb07a6 0x2a42f385830b96) (w 0x5da0d8c4c50982 0x28240ed8d4707ea 0x160c26282510362 0x66441080a90bce)) (w 0x1778102 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,1474612),(4,6980034645),(8,119860593524869),(10,163),(11,119860593524871),(13,119860593524883),(14,118207298977924),(19,1207024627612819469),(26,3911173667720398561356),(28,136904701681846),(29,5704736821),(37,139102516093015),(44,77077359874610465344946338),(46,136904701681761),(49,7342659925882862485639),(50,64636246868621444329842031900083429442),(56,720662257411366929),(64,616563963479783802673116282976),(66,16644776003),(67,663550369790238791518419738628),(72,855784545655636115),(73,117571947135697304458575916),(74,5476483349289087347988227017539590),(75,71938096854073946101915783),(80,5172633488774476053746941877870742),(81,20106723626711015559700079660293570564),(82,477434892520071234),(84,127008962437301),(85,1121523316177952936),(93,64987548226606215304986790),(94,549710362739991260783195004948),(95,436895898602676297),(97,56631157776457),(98,8338856175002692501651),(100,71939646596775861007605961),(101,37782510945688110338949180),(102,257522056684579659256925945876),(103,2535568627544910142167021437435948),(104,75264192600710592270467208),(105,136352864993385),(110,563000534983155748),(111,99516339626118),(117,46733808017437),(119,207993875794555023565875363844),(128,1076483470271283400),(136,584376917884737610024945615016),(140,1139537164662710374),(149,140204713017532),(150,1126021967331434643),(152,9445872500154973249752),(153,1139547609486663862),(154,5172586446448372684998147017162884),(157,62870636581019528467644549),(158,51131451678741),(160,67103316034376716025143304),(161,62870636581025026227159176),(163,37782842978067640652152879),(164,1121489224337203285),(171,4612122917074501124125),(175,8560320691625230762117),(176,1153061707776245979),(179,5152358512251447689838106418675892),(180,144297005506052078873583234401654205333522),(182,16979255381),(183,14966071369),(184,8301940153461960220805),(185,218259904036963),(186,468430990793383983),(187,5152356036371479817555845617877088),(188,57181517430831),(189,9798992004),(190,6308945990),(194,1315079681447600132),(195,1315106069726666756),(196,1040433780048076967),(197,262468980880201815603684622340),(202,1139547059529613432),(205,9187555032727920631942),(206,1026915284316102788),(207,616564265711225188385574781096),(208,126457260597391),(209,8043748803320638677191),(210,572015433302655042),(215,490925348289355796),(218,117659958779977),(219,9372022475663905243337),(220,12214992956),(221,139649050722388),(222,1026938370905677910),(224,3911029531088892821543),(227,68727664648261),(229,9408852910117939150934),(230,8302007728900404772999),(233,2150158272584468679683760567369749),(234,876630),(235,572010484829167636),(236,1806001728584532012),(238,563017579627978772),(240,8523368657784918950023),(242,572014334193483838),(243,1824004582758588422),(245,102266259734690),(256,1153061707239350462),(259,631419546256445735178121560214),(261,6198808639033460621341),(263,9298226465228086026388),(268,8302007728900203085969),(270,468430990793498671),(273,900812295524917382),(274,105015844151461),(275,62871743399174749788635270),(278,382843355278901268),(280,954862088324046916),(282,8523296574349472038921),(283,572025875709927444),(285,385041),(287,1126024165750923445),(288,4026900497),(290,56631627538517),(294,12550807720),(298,441403896880578610),(299,116559507267605),(305,837769598330101906),(307,32040260885476761086902276),(313,1139537713680515240),(314,116560313417736),(315,138552827437180),(317,139650191564853),(319,1121523316177870989),(326,9408956492909435781240),(327,5172633490890096238072543470485671),(329,12282306612),(339,38552297649236088443385209427043041416),(340,69823436044574056038678660),(341,1031441426146369683),(344,2028451431934945550567630908325894),(345,1139547610023682263),(346,139649252040791),(347,3984965149814021595209),(349,1031444175261311109),(350,563001636575420442),(353,1819512527667970077),(356,38388007003776739491463197),(360,222109872504892),(365,614090199095238393812951285943),(366,307041168527758110209454997532),(367,37782326469235226186367036),(371,572014334193680454),(374,2515281263158786803705049527107612),(375,9408979014756534509774),(376,77380661330745689411846300),(390,892973),(394,468430992873848879),(397,1121513419298119876),(400,138552828133500),(402,1153061707776221399),(403,896305396087570564),(404,950348591616016516),(405,563009333156831302),(411,1153058409174204617),(414,77078245444445487419154622),(415,11953940561512800755716),(416,11953940565911115702276),(419,2150175607069564678944540112306220),(427,954875284611965060),(428,1026932878649892996),(429,1026937276964839556),(434,1182081069770091215976833608105109136569597956),(439,12027664488512367419398),(440,8388976657),(441,12027736550504854511622),(449,972894630655205523),(453,117108525670534),(454,7969952822025367298181),(456,631415616657173125778357067908),(464,139654889537623),(468,896271856888840265),(469,70428415467721786926481545),(470,1121518367436087458),(471,139103724535895),(480,12839492374438441811996),(481,126457259958377),(482,544994385696727110),(484,15053020595190753755202),(486,923326993851793540),(488,1148538315999994006),(490,116004181540884),(491,2535563673064706745951360481869868),(492,495453139857178701),(493,53332690042959),(497,10810246937490305335305),(499,11953981098307493601284),(501,3911164660521278021652),(502,454914145067278348),(505,633901168695811224611904479437),(507,1148557008301703330),(508,60755754297988670658060421),(509,9335178530957926088861),(513,37782843009597785577275410),(515,486445939730014279),(516,572023680378134573),(518,1035920281392832597),(519,1013430327178879126),(523,7637744768020833730696),(524,118209782145156),(526,116560313417749),(527,1144031967324389497),(534,53332018831433),(537,8523427191384123474089),(538,963886878959804444),(540,3837359656632313847816),(543,756672915240050772),(552,3984965149812410785837),(553,68010010372119423368839315),(559,1071983716048068679),(566,981902380739747986),(573,1139534965237276850),(577,8302003219252859297927),(581,436896998181437463),(583,1013427027905683604),(587,20771378196846996932004104412875571244),(588,16711991398),(592,1040457422299537541),(593,2150158270771006149771421127090180),(595,1008923978503094368),(611,1148557008301678808),(613,1139537711398051893),(615,1040401),(620,2515281263158786803703400460992540),(622,52232909922324),(624,262470492037476332793527500846),(625,1013430327178879111),(627,1139547610023633044),(628,117661972979867),(629,9408961000907780808911),(649,558512880086581315),(652,8560329705973458854023),(655,98966516703367),(664,37782953708079374922121269),(678,77380587633862830416715990),(680,72241877799447149084442760),(690,549711271832923659125763883158),(691,10134134837),(692,20605184110272963916698432820180697116),(704,16913375373),(706,15436906723),(708,1139537163924217958),(709,140200551833772),(714,1139533865389334624),(720,9445881502405955821775),(721,4464566976134219612168),(734,37480722248663321169739820),(735,69218862224589580804358277),(736,619042261483807790925434208406),(737,76473007717344430653874309),(769,69825901084731),(770,572013784102264905),(772,414377898989232148),(773,42208039760636390337863859306329874630),(774,1031443076219117701),(776,554003234286264358),(777,572014334193680422),(784,68726255427661),(785,14352138904777051815980),(791,130307430383788),(792,138554371571884),(806,41542878105493658759592678039093420166),(807,436896997912944662),(808,131407076245678),(848,3837377681477190885412),(849,1017933926738911415),(853,3984965149811403816965),(863,1153060609606910014),(868,69823399142073764716929186),(869,1013431976379195412),(880,1139537714687090857),(893,1751936540138848260),(895,1769950938648330244),(896,1787965337157812228),(897,1237012),(898,1751958533056086060),(899,1823994134176776196),(900,1842008532686258180),(901,3557064723),(904,3252489),(905,3318025),(906,3350793),(908,3318029),(910,109962438271113),(912,3350799),(913,468430992672219143),(914,3318043),(916,3219749),(917,3252517),(919,3350821),(921,3252519),(923,3350823),(924,1769972931565568044),(925,14352044320389790793794),(926,1783483730447679532),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(930,12839492374438441771036),(931,69825498669085),(932,3984965149814423953453),(934,4161249325),(936,3318085),(937,1148541614467752086),(939,3252551),(940,3318087),(942,14942340130748496445506),(943,1040447525889581191),(944,14610298737421724516418),(945,3318109),(946,125908511531209),(948,1031448024424554697),(949,2150173130585465956269840052797468),(950,92368775725188),(953,136898996650116),(955,116561655931021),(957,574473397570477072627467960454),(959,3285357),(960,307042076661112988414421516332),(961,495453140394188877),(963,2515281262251981731508037960089628),(964,311994441502579288907440308268),(966,8560329705974398378119),(967,100065357119620),(968,68725651185693),(969,14942159966418610733060),(970,67625804152854),(974,37782953658532082641051652),(981,1013431976379195590),(986,68725181620297),(991,1008926177124515936),(998,9445872500154369122452),(999,207993875794555023565875388422),(1003,544992186539229222),(1005,544996034964398118),(1007,544992186538844167),(1010,9408979025202364735701),(1011,54429382639636),(1012,9187518998432538239112),(1013,564565040593572290088397963421),(1014,9371990951566763475142),(1016,217711691661358),(1017,21441953300487),(1018,15053034108739421585474),(1023,172881721430971722681350956225606820675628),(1024,69825901404230),(1025,9408979012556504359093),(1026,544992186539458567),(1027,4612154448319676489748),(1028,887277853048873020),(1029,138546787311701),(1031,5838905363),(1032,77380586976267456502857781),(1036,562996686692261908),(1044,38387232150447051724275748),(1050,563016480653590596),(1058,57181517684783),(1063,2150098844208105591415719610859524),(1071,563017031013433421),(1076,1117012568181407864),(1078,140754603188397),(1082,1135033558257049705),(1083,138553766772803),(1084,1040444),(1086,8523259933),(1087,54981420294173),(1088,468426593351049284),(1090,51683154124822),(1092,1116972980930379896),(1094,8781505959233355628593),(1096,14942340133497879494722),(1103,887266307572621385),(1112,468418345805676589),(1127,57180980633648),(1131,16711491636),(1132,563017030140862524),(1133,68727664713757),(1138,1148557008301646014),(1143,9335079439123485098071),(1145,4612172453921019101205),(1147,6198754584292724645958),(1151,463922444504809545),(1152,463924093772251215),(1153,126456051998825),(1154,67708074096648892068585638),(1155,5704687638),(1156,14966317181),(1157,68725852823612),(1158,563009333223923780),(1159,69825297276990),(1160,1031442526463230085),(1161,6510272582),(1162,46733271195701),(1163,9408812373322977894598),(1166,69827176489022),(1167,70126146709430938404036629),(1168,8043501078399339872396),(1169,4899127313),(1170,118761551470739),(1172,70126147164360480325681288),(1173,140754603188460),(1174,1787969188669866002),(1175,69827377725500),(1176,1013428127551529110),(1178,1148557008301645986),(1179,140204713124076),(1180,495453140528439366),(1181,9408979012004332454045),(1182,569519521387309359252769267859),(1183,1139535514053419196),(1184,1148557009912398040),(1185,544996034964226096),(1186,1153058409375506633),(1187,1769950940997263366),(1188,8560329705973257527465),(1189,563007134804353069),(1190,1040457422434017446),(1191,8523368657784919367830),(1192,69827377872990),(1193,572017632124526614),(1194,7933005284632488460420),(1195,972894631594926281),(1196,981897982155833478),(1197,69827377872958),(1198,1153061709319864508),(1199,140204712927420),(1200,8523427210626784854149),(1201,972894631259349140),(1203,69825297104947),(1204,262470492037476332793191841836),(1205,37782842978067640652152880),(1206,1153061709319749794),(1207,1010278759624158793230117781533),(1208,69825901346878),(1209,1024045),(1210,1044962122310688903),(1211,7969952819276588228755),(1212,8781695141206178586793),(1213,1148522920622260386),(1214,70125667467950870095790215),(1215,1139532766213980314),(1216,46733808001044),(1217,67623522172948),(1218,1040471),(1219,77077323008161509486805126),(1220,1040445326731427912),(1221,16711745608),(1222,68726255484988),(1223,68727664451629),(1224,8560320698775009263749),(1225,29140346839060),(1226,118761551200325),(1227,69827377725493),(1228,491537),(1229,9408852906269715611783),(1230,8560320698775009566884),(1232,45633759518740),(1233,6510329929),(1234,68725651447861),(1235,1144039661892329542),(1236,1237129),(1237,1040432),(1238,1153061709319880926),(1241,9298203974172413624516),(1242,1139514621721690274),(1243,262473514794756239832910438404),(1244,4612172464368527048740),(1245,544994935452770372),(1247,819740900598718549),(1248,9335097462319832735945),(1249,9335097462319832735908),(1250,1139534964633067667),(1251,1139514621251829917),(1252,13825794191),(1253,46732801359908),(1255,963856087936049173),(1256,2211045120614873819911350741155844),(1257,1026930678417760325),(1258,1126024165750956215),(1259,98966516178965),(1260,69827377856604),(1261,59244043621148172366184581),(1262,3556835333),(1263,15503581351),(1264,68725987065941),(1265,1148555905367113890),(1266,125356540403821),(1267,68723033915421),(1268,6510313545),(1269,14966071388),(1270,8389042224),(1271,3911007015839400648708),(1272,8389001245),(1274,8389115957),(1275,8523849815),(1276,16711590056),(1277,1237000),(1278,8389607469),(1279,109963377385566),(1280,136903627808916),(1281,218257487486980),(1282,6510329873),(1283,8302034751047790207121),(1285,6510207049),(1286,69827377799260),(1288,262470492037476332793191866412),(1289,69825498636368),(1290,140204713124028),(1292,14966071376),(1293,70126147164337935236169813),(1294,1026930674592751688),(1295,123315045764145496063582274),(1296,81919790981188),(1297,16912310364),(1298,900812292840235093),(1299,563009331076177940),(1300,810740300292784213),(1301,5839167558),(1302,113262516625542),(1303,68725986992181),(1304,213862125658156),(1305,468427692459999300),(1307,127007016149064),(1308,15053106172381041975362),(1309,4612172464368527114300),(1310,851279847053607069),(1311,56631359103049),(1312,569520428229275049360296050822),(1313,50583239688245),(1314,454914145604149301),(1315,42374233867021091497122782124558704840),(1317,8388845585),(1318,8523620425),(1319,515045322516465967765447049350),(1320,12819284141),(1321,14905541226990418739244),(1322,436895897662758932),(1323,92368641007625),(1326,2150158272584468679683760567369732),(1327,53332622876701),(1328,563003285574426677),(1330,1153061709319880894),(1331,8389492795),(1332,3556950035),(1334,563000534983155732),(1335,100616454447133),(1336,8389042193),(1337,68725986730013),(1338,1153058409174278345),(1339,15089760920264280948740),(1340,139649251450909),(1341,117659019255878),(1342,1564732),(1343,16913473660),(1344,117112082825237),(1345,68727664902197),(1346,16711483444),(1347,1126024165952250003),(1348,16711606324),(1349,69825901289545),(1350,495453140528291910),(1351,633902378358955601204949336086),(1352,100066027806741),(1353,57179504164881),(1355,4612154448319139618824),(1356,3837359664329499680776),(1357,1044962122512515238),(1361,631419243840446821342454792354),(1362,557139214337006793945374130249),(1364,972895730300788883),(1365,972895730301067411),(1366,614085362838499057492575682680),(1368,69825901404198),(1369,68726255525917),(1370,17047142463),(1372,9445746394416463552672),(1373,9445746396066469306528),(1374,68727664844860),(1375,722988418740655756689315233844),(1376,563007134804508708),(1379,15089828505598598201348),(1380,1035944471051493460),(1381,8560320698771720708229),(1382,57179504148497),(1383,53332622827593),(1384,9408852906269715513494),(1385,4058752127208035786790),(1386,70126220906302428157116551),(1387,70126220964835477874401430),(1388,572023680378134576),(1389,1148555358832025663),(1390,544994933439070225),(1391,17047027799),(1394,53332153065545),(1395,138550680191037),(1396,507921),(1399,125356540371049),(1400,1382790497985034689441634664727682702763139100),(1401,125357748330601),(1402,1026930678418055273),(1404,1026937271394050132),(1406,633901773896644841368937210066),(1408,123709488275652),(1412,53332018757661),(1413,468427692459982856),(1415,382843355748802580),(1416,1153061709319749822),(1419,15053020599039849799746),(1420,572013784035156041),(1422,6510313563),(1423,8560320682276428357652),(1424,50583642480660),(1427,6510305365),(1429,696339),(1432,9408812373322977894601),(1433,1823994134915096582),(1434,69825968529475),(1435,68725181653069),(1439,6510313549),(1440,1787969188669833220),(1441,8389484597),(1442,1117003217701371920),(1443,1463724857429893124),(1445,9371914363979785339006),(1446,9150490364358582894712),(1447,68725986992208),(1448,16912310332),(1449,4612154448320481894436),(1450,118761551708181),(1451,2515281262251981731506388558430236),(1453,118211795820692),(1454,968391031363379357),(1455,8389361723),(1456,69827176046639),(1459,9150431836806961201300),(1460,1040453574143418569),(1462,999917329072070806),(1464,468430990793400358),(1466,4612154448320146350157),(1467,123314344747336099095494722),(1469,1153060607123431581),(1473,486445941273698372),(1475,20605184100368234123130393486312914948),(1477,17046528094),(1478,8523595835),(1479,9298203974172413665476),(1480,51680335224854),(1481,68725584339004),(1482,77078208528447039115813047),(1483,8781695141208057897161),(1484,468430992873545735),(1485,118211795779732),(1488,468429891483254789),(1489,69827176439887),(1490,77380587534761644086501524),(1491,8523849787),(1494,108312969494662),(1495,37782769240639187515318308),(1496,491579),(1497,1024059),(1498,468427692459982865),(1499,4612172462718655832137),(1501,77078319285482020820205758),(1502,1040449725718405270),(1503,968391031027835037),(1504,743153319124181060),(1505,454892702778163205),(1506,393263),(1507,16912310325),(1508,69826370846779),(1509,8043748802220925706402),(1510,8302034751047320445073),(1511,8523218991),(1513,1148548762098712766),(1514,7969961829224622252167),(1515,999917329072046230),(1516,50583642480708),(1517,9335115446478148223133),(1518,56631157776391),(1519,70126220906306276918108296),(1521,8523620444),(1522,8412697195593711812805),(1523,122408425186410819356295234),(1525,563007134804607024),(1527,53332488593477),(1528,68725987065885),(1529,46732801130504),(1530,999917328870326343),(1533,1135007168165814357),(1534,4612154448320481894468),(1536,9371959419221404950654),(1537,636378257774015593834987724966),(1538,7859209291242790887558),(1539,8560262140434175893637),(1540,31435871780660139847598089),(1541,1148557009174143198),(1542,626461136084909589234153734276),(1543,70126220951332925597876358),(1545,8560262142083443769477),(1548,131407076245695),(1550,69827377815614),(1551,8191327264457543311495),(1553,7564011834922329342097),(1557,468427692862677060),(1560,5839069191),(1562,4612154448320548937801),(1563,14227832899),(1565,1067478469435760772),(1566,807168341448901064183173947460),(1567,807170154911494033511581073480),(1568,68725651497020),(1569,68726255222835),(1571,6510215247),(1572,1148538315999994054),(1574,1139547061006106812),(1575,9408961004756541432034),(1576,572023680042573869),(1577,122608969900183),(1579,572013783833829449),(1580,69827377815646),(1581,139654688219262),(1582,139654017433773),(1585,563007134804508725),(1586,68726255484981),(1587,1067410293070250052),(1588,125355600846953),(1590,896308694622478468),(1591,6510313559),(1592,6510313489),(1593,569517707998579934010404946054),(1594,1153060606586691772),(1595,56631426146377),(1596,69825901371454),(1597,8523669601),(1598,17614319707708280186160449214828871717),(1599,1035937876733272169),(1601,126455112474729),(1602,1139548160047677613),(1604,6510272592),(1606,972895731307823254),(1607,815243902068105350),(1608,1121515618656649288),(1609,959366237707739270),(1610,9187519006128649724039),(1611,97314161918056),(1612,11275468849),(1613,69825297277007),(1614,2150168177918503742550628840783876),(1616,1031448024021876937),(1617,123709488275604),(1618,756683909215363142),(1619,7969961830873688367239),(1620,59380540940324),(1621,68725987041367),(1622,68725986926665),(1625,5704802357),(1626,1126026915805282482),(1627,118761551708293),(1628,3557007382),(1629,972894630990553221),(1630,66526963638339),(1631,14227628085),(1632,9408884439714182586569),(1633,69825498636355),(1634,5839044627),(1635,77380661294731186580938902),(1637,1076480171736342663),(1638,8449581680390569533588),(1640,77379554463065167384281233),(1641,972895731106570390),(1642,56630687899667),(1643,1148557009912316094),(1644,1153058409308422345),(1645,68723033915428),(1647,999917878962176135),(1648,130307430326444),(1654,9445881521098660233422),(1655,75264118773201901591314632),(1656,968391031967555785),(1657,118211795853513),(1659,8597029514596345782420),(1660,1040457421494231175),(1661,563005485268770889),(1664,1031448024021803156),(1665,118761551274131),(1666,4058752127208774099017),(1667,8449581680389965119635),(1668,1040457421158686884),(1670,468422194901835797),(1673,9445872495206566863053),(1674,60480119447569),(1675,138554371571901),(1676,999919528296767623),(1677,109959686447171),(1678,900776556631875651),(1679,122604070223934),(1681,569519521424225367597751271558),(1682,9408852905719624179910),(1683,1148557008368713906),(1687,140204713017569),(1688,2150158270771006118243477641109550),(1689,9408979015306290380975),(1691,468430992873914404),(1693,16040190086),(1695,161631296610313),(1697,6308945939),(1698,1153058409375604949),(1700,10847153946333888954374),(1703,563003285440069692),(1705,1013429776953188487),(1706,77380661434355418943291554),(1708,6308946002),(1711,563000534513369133),(1712,16040902799),(1714,119989097659022580941733892),(1716,463918595878494230),(1717,468429893161033796),(1719,8389115933),(1721,64383048432322900221247622),(1723,1031442526463664276),(1726,1139548151658323985),(1727,1071983720276877513),(1728,70126147164364328548991125),(1732,1031441426750709908),(1733,574474002033391393988452622470),(1734,14905541226990418763829),(1736,1148538315932745878),(1738,170158797759864815615706548080821821030404),(1739,15906668685),(1740,6510256205),(1744,217710416330801),(1745,1153045214162182304),(1746,58830852202569),(1747,6510272585),(1748,9408884439712303276198),(1751,68726389776420),(1752,1148557009912447198),(1753,9408852905719624155286),(1754,57179973738535),(1755,123709488275589),(1757,68727664771117),(1758,999917878961578119),(1759,109962438246420),(1760,1040455223679312073),(1761,69826371084375),(1762,745559),(1764,68725181423645),(1766,9445872500154771898583),(1767,124808865546388),(1768,712712),(1769,6510329933),(1771,7859069666459330330756),(1773,12876304794493026664514),(1776,2039915),(1777,1071983720276615337),(1778,9224371956382669381779),(1779,21763099804354644795244548),(1780,3910970977696532979718),(1783,262474421489161483201370275844),(1784,999917878961954963),(1787,116558701961237),(1788,572024230133956687),(1789,712724),(1790,103915929854108),(1791,1148554809748234455),(1792,8560329705974398238855),(1795,1139547610426384585),(1796,77078245444448234050519202),(1798,262473816140686350512724017158),(1799,55528894341140),(1800,8707903660214080315556),(1802,37782953658532082238308398),(1803,59380607877137),(1805,15089756444153316786180),(1806,6375858196),(1808,5839167541),(1809,954875284611965077),(1810,4161241133),(1813,92367030509653),(1814,1450046),(1815,46733808074805),(1818,1040457421158785193),(1820,68723637919792),(1821,1842030525804879918),(1824,1319612968828518444),(1826,68726725238869),(1828,633902378470293661567990120605),(1829,33551491928950896100589612),(1831,69827377856572),(1832,262470492037476332793191866414),(1833,65289853518020263967645828),(1834,1026943868463816800),(1835,32946955232168386186657838),(1837,454910297112125460),(1838,68723436593188),(1840,454910296508039221),(1841,8523849781),(1842,69825297104943),(1843,69825297096763),(1846,262472608100405034161413668908),(1847,3837377684776531107913),(1848,8523726907),(1849,8523368657785120546951),(1850,1013427027637207188),(1851,486445391383535689),(1853,68726725271643),(1854,15053106172381042032706),(1855,1842020080779714564),(1857,60480119504941),(1859,13429788191944442880044),(1861,217710416355372),(1862,2028451434957481429006789376000004),(1863,76473782489586229948162196),(1864,119860593524918),(1865,77078356079854138502127764),(1867,140754468765915),(1869,37782916828106975730901013),(1870,1476534279),(1871,5838905373),(1872,119860593524904),(1873,100067638419477),(1874,10847153946333888954391),(1875,59243416400319521383055493),(1876,68726725247029),(1877,1819512527668027438),(1878,10847153946334090280966),(1881,67623992074276),(1882,9371990951566763212966),(1883,92369446740029),(1884,1135006070466060309),(1886,1008905279020638229),(1887,46734143561745),(1890,68726389776452),(1891,1139548160047554717),(1892,77380661434351570652512413),(1894,3837305613436785328133),(1895,38387305919408949462474773),(1898,1842018981268070406),(1899,3557138452),(1901,69827176153135),(1903,9371986446864738533545),(1905,1819524076835520565),(1907,69827176136751),(1908,69826236973103),(1909,1013428127752904905),(1910,10773348928149528936452),(1911,468425493705203782),(1912,77380661434362016550019234),(1913,32437338030094),(1914,623991905946860888497117528197),(1915,963886878959501365),(1917,6510329935),(1918,9335097462319832473769),(1919,9150598490336890331256),(1920,9445872502350774812829),(1922,262465051428462600009879175172),(1923,59380607877165),(1924,1017931177758515355),(1925,463924093772226582),(1926,66526292648009),(1927,563007134938996804),(1929,59380607868976),(1930,5839069201),(1931,1144050653183541335),(1934,1148554809748234456),(1935,623991905946996022877976330372),(1936,9335128966624020021405),(1937,1148557008704381135),(1938,9408956494009484279928),(1940,4612154448319676489788),(1941,68726724927508),(1942,47833654919175),(1945,262470492369526738817313333252),(1946,77077839584549018143350918),(1948,3136216737647807332357),(1949,38387305766266768036519942),(1950,2576140874392338474293128824471596),(1951,9298226469626132537492),(1952,2535563671855448907461402672087084),(1953,3726688205987186515988),(1955,9224371949235441213587),(1956,69825901322327),(1958,68312389455026564260602003),(1961,8523669598),(1963,32988905766917),(1965,495453140528324615),(1966,9445872513895646904477),(1968,9445881522748531531966),(1970,1153058409308496073),(1971,5704491030),(1972,4161183773),(1973,1121515616441466952),(1975,1117018059967373385),(1977,631419546256495266526410383522),(1978,1040457421158686853),(1979,1040457421494231173),(1980,8560329707621518287023),(1982,8781695141206782714022),(1984,631418941461512557183219908808),(1986,139104060399804),(1987,633902378470208070085325897885),(1988,9445872495206566756540),(1989,9445881522747927412910),(1990,62870489056614781230874760),(1991,1153060609606852813),(1992,307042076661112990063823175724),(1993,2150158270771006118239079124811820),(1996,860291444757594268),(1997,77380587431177754084917405),(1998,4685941421315644186672),(1999,222108462858293),(2000,9408884439714383716527),(2001,9335083938325132976273),(2004,8302016732800721682577),(2005,4899110929),(2006,9187523507530461675646),(2007,8523669591),(2009,74961813071883310419484692),(2010,495453137709432877),(2011,1013429776953188485),(2013,92369446412309),(2014,1787969188669833225),(2016,1148554809681158351),(2018,1819524075560075308),(2019,76472970724752899894952093),(2020,1026930677478531177),(2021,224857241894961),(2022,109962438058089),(2024,3984965150914137202761),(2025,1139547610493493461),(2029,139102583947432),(2031,8560320698775210991749),(2032,262472608100405034158728986628),(2034,222109872504885),(2036,76170886965429261538263241),(2040,468429893160837125),(2041,120411020501188),(2044,77078356093389128183595165),(2045,38387305779774816394461188),(2047,32989308690452),(2048,70125999545369695016329352),(2050,74961259836229473207877752),(2051,1153058409308397769),(2053,1153045214095073481),(2054,1031444175731146949),(2055,1121518367436087494),(2056,76171514145711771711250580),(2058,14315123807345938309124),(2060,3557007368),(2062,6510190621),(2063,1220695),(2066,9445746397715535356105),(2067,810733704968315012),(2069,9261292464478787043528),(2070,77380587534777040806486216),(2072,65894242622850078675615876),(2073,126457260343401),(2074,8486484173537817460935),(2076,53331481927709),(2077,100065692762245),(2078,9408884439714182652111),(2079,9408884439712303341743),(2080,468430992874070095),(2082,981899631222128785),(2083,7932987261437885997188),(2086,180229),(2087,802216581217963559589350285382),(2089,1842008535035191302),(2090,70126147164355526415679568),(2093,486445941138726917),(2094,1144024264971591785),(2095,109963377582185),(2096,1044961022799651021),(2100,65894242622850079749456006),(2101,8449590689239293116622),(2102,118761551454356),(2103,3911124121526622322708),(2105,1013428127954018461),(2106,67103352950414751847989380),(2107,139102583947446),(2110,2190757759855712394223207185858604),(2111,1139533859148005463),(2116,32040039515539578343227412),(2123,2211045119104011747347490360803356),(2125,1148557009174143191),(2132,119989687954832939647385604),(2133,50583239294995),(2141,9408956501156377116862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c78f83cf0269 0x313c7e0819b0026 0x131426085e70b06 0x66e2a082008333) (w 0x8c20d8c0111e3d 0x278c31585a7065a 0x1bbc26080150dca 0x53411a82748367)) (q (w 0x11b438e80c7015e 0x158c341809d09d2 0x9fc0d9855f0db6 0xa04142819b0362) (w 0x1bbc0cc85cb192a 0x3e8441084c1098a 0x160c0bb8fc1189e 0x17405580810bce))) (q (q (w 0x2ac40f80390152 0xe405480ab04e6 0x20611c89ec80bb 0xe601c829700b9) (w 0x216202ec1a71b51 0x2ae002803918ca 0x47c07280d9158d 0x21440a6c64f0792)) (q (w 0x214c25b84c310aa 0x2ac27e84f10a02 0x21744268299000a 0x2ae14b885710c6) (w 0x5de2f080e50d55 0x2aa0ccc10d10a9 0x33ec429419b821a 0x21640cd8855096e)))) (q (q (q (w 0xa5c42b88630072 0x214425e81988337 0x2ae14b80ab0336 0x3f920cdc299075d) (w 0xea442c41a797ce 0x69a0d8c4370072 0x156c199847909f6 0x1747ae41b3886e)) (q (w 0x6cc43286eb0d32 0x21342f780051d46 0xccc58487bb10ba 0x6c414c803910b2) (w 0x215425b885300bb 0x2ac09988510336 0x2ae14b801510ae 0x214c42a85e10011))) (q (q (w 0x154c26084bb1ed6 0xa5c01c88590156 0x218c0a488568157 0x1c0c4a74133852e) (w 0xdec751860b0cfa 0x4cc4a090770532 0xa5c05585ef0072 0x33ec431413388de)) (q (w 0x54099885100ba 0xa5c42b803910b2 0x6d450c83ac80bb 0x10dc02e8853002a) (w 0x1e6a099c29710ae 0x109421e83bb00fe 0x173462e8ce08293 0x7415f81ad1f0a))))) (q (q (q (q (w 0x3a445ad8aa910f2 0x3441dd834b0826 0x4145aa811d00ce 0xdec2308cf316d2) (w 0xebc4328855177a 0xa642f780391282 0x2144055805d10a6 0x3a4200ec2970266)) (q (w 0x2cc40df8c490fd2 0x1a24601837b08c2 0x52464440d18bde 0x66e80f84808293) (w 0xca47488c070371 0xddc0cd846508c6 0x34442a814906fe 0x7443186f5059e))) (q (q (w 0xa64002813310a2 0x215c02e88530d12 0xa5c05585ef002a 0x1767968e0c803b) (w 0x21940028e6310c5 0x1a2478e82990de2 0x7414b80ab0bde 0x2ae681817a803b)) (q (w 0x112c2bd40d19976 0x52600e88148267 0xb3c4d0419b852a 0x3a430b8a268363) (w 0x21e441741b5859e 0x3caa0dfc3ad0a8a 0x5943cb41c38c2e 0x4341f7857b1246)))) (q (q (q (w 0x13ac7b28be51036 0x71623184c10dde 0x7140f4ce63105d 0x28042408487103e) (w 0x207426081c301aa 0xe400e8823036a 0x207a0dac1491512 0x27c411e805d037e)) (q (w 0xb640708817104e 0x17b478e81e880bb 0x208c3db805d1036 0x7400a80390982) (w 0x1760cd8005036a 0x1743db8dc91039 0x740da819b000a 0x66e199881080bb))) (q (q (w 0x208c40e881b0bc2 0xe400286f11c0e 0xa5402e8a7f003a 0x2e540b341b58292) (w 0x207c14a8fd31c0e 0x29fc70381b511de 0x740a4803900ba 0x6d620c82a880bb)) (q (w 0xd920dfcd03196e 0x36408e41c59532 0x10dc2f081c50212 0x3194278861702ee) (w 0x3ef43278760823b 0x28e208dc0d90236 0x5dc08f81c59cfe 0x13c408e811b0c2e)))))) (q (q (q (q (q (w 0x132c4168c65195a 0x205c411881b103e 0x1400e8039104e 0x34208dc149052a) (w 0x205c1c78de70082 0x36407087b71332 0x28bc40e82cf01ca 0x28e473f8122823b)) (q (w 0x130c0e180e5023a 0x132c4168a2f103a 0x209c40b8823103e 0xa54002801d0072) (w 0x28e208dc11b0292 0xdec305411d8e12 0x253a0bbc5ed097a 0x6cc40d84bd0ace))) (q (q (w 0x1bac72441e9902e 0x19dc33e81e9105e 0x1bac76441ff802a 0x5dc0d9881a8403) (w 0x20740ff8201105e 0x5401c88171046 0x52414a8005003a 0x95c08d848903aa)) (q (w 0x52414a8005003a 0x206c25e8cd883ff 0x20743db84ff13d2 0x7fc08d801d0dd6) (w 0x19f40bb881a8403 0x207441781e90366 0x107410088171046 0x1400e803903fe)))) (q (q (q (w 0x12240ea8149052a 0x12dc0df41778236 0x29e43db41bf88c2 0x6fc14a8005003a) (w 0x6fe0a4811b02ee 0x32dc23f8c3b1255 0x11840df86eb200e 0x46c01c8177096e)) (q (w 0x3cc55987b682ef 0x12dc5008cb7036a 0x20b4517881d08c2 0x1400e80391046) (w 0x5240bb811b052a 0x46e30b89b88073 0x7402e80391041 0x215c14b8820803b))) (q (q (w 0x228c1d788948073 0x52614a8a2880bb 0x5de0b68a611015 0x396a0dfcb3712d1) (w 0x1eca0d8c0e90362 0x147444241e99332 0x118425b847e83ff 0x2d7c30e8a108403)) (q (w 0xeea102c2430d6a 0x8c61dc85cd1996 0x172211ac98f092d 0x6260c481eb0aa2) (w 0x3e32128c00d2075 0x40b42bd425780ce 0x9d6231848084e7 0x9e630b89951475))))) (q (q (q (q (w 0x207213fc97515a9 0x2d5a140c81b0666 0x25b2142c55b09aa 0x3edc60942958dd6) (w 0xaa64f0881c8533 0x111c2208d5320d1 0x4600890308573 0x8c216cceb71059)) (q (w 0x2562118c05300be 0x4ca179c01b002e 0x3344179413382ca 0xbd60b281331576) (w 0x421a9c44b140d 0x35c7de4011802e 0xd56648881e81af 0x27721b2c63b1c29))) (q (q (w 0x98406243779f7a 0x98651788a6818b 0x7821c2c44705e5 0x1cec80a41e1820a) (w 0x368c2a082f28713 0x2142099c1330aea 0x91442a43a3852e 0xa5c42d885310b2)) (q (w 0x35141d18a751bfe 0xe8a122c6ef003a 0x1b9a122c2450bf2 0x12ec37786e5148e) (w 0x372445b43a58a8a 0x13c10a8de88753 0x23cc136404f8cc6 0xf8472543af9476)))) (q (q (q (w 0x316a1f8c6630cce 0xcb458f4245848a 0x10864cb8a7e883b 0xeba098c6f10261) (w 0x9121d7c6171886 0x1a22122ca7f1cc6 0x17e4122846b8de2 0x91646b83a3098a)) (q (w 0x32841de84650571 0x25f21d1c3490ed2 0x32a2236c2f31aa6 0x208223ec61b0302) (w 0xb3c1d744959f5a 0x20941b18a2a875f 0x19342404497803a 0x31ec410449f8d36))) (q (q (w 0x20bc00e88250de2 0x10e2252c82d0dd6 0x20b221cc79714ae 0xafc30a86ad0d8a) (w 0x175c73084791fa2 0x15040b044c981d2 0x403410044e9803a 0x245c20d89ac89d7)) (q (w 0x34ec056454f8a96 0x1c245018a68815b 0x154629583c90ec2 0x100e6a1810d0805) (w 0x157e03780e50241 0x3a822b1cb330e81 0x31a422384410ed2 0x41ba223c82b01a6))))))) (q (q (q (q (q (q (w 0x3eec58484ff17de 0x1db22cec8270f6e 0x1f6420c856508d2 0x19bc7a189ca8b5b) (w 0xb0a2ddc0e90ce2 0x5d6189831702ea 0x2520d2c52d0349 0x3ef4501811f1722)) (q (w 0x1204ac06f00d6 0xcb40358bbf0aa2 0x413c1cc839d1742 0x17162378eef0aaa) (w 0x494091802b1405 0x1d2c2e280950736 0x1cec3b0896b0e42 0x11bc7778b570792))) (q (q (w 0x13544d1402b8272 0x209c40b8a0b0056 0x2561ae8439013e 0x3b5c17e82f90e85) (w 0x2afa2e2cf6901c2 0x2e6c411857d065a 0x1464980a9047e 0x1cbc34c88150b8a)) (q (w 0x282c0d283c9105e 0x1edc2798505105a 0x209c40b8461012a 0x2561c3835d1dde) (w 0x205c04a80a51039 0x2561ae8a7b104e 0xb7a11fc0e920dd 0x3e46eb42df9216)))) (q (q (q (w 0x25604a89e88b8b 0x10e404f802b13d1 0x209c052881d1416 0xd74489881f102e) (w 0x5d416184e08873 0x10e43db90390eba 0x25441281790a42 0x205c413835d1416)) (q (w 0x149c20140959346 0x1d0c50f896882eb 0x14ac2908c8302f2 0x20945d98827102e) (w 0x2c5c21e8a768873 0x209400e882a89c3 0xef47ef8c6c8bcf 0x11fc232867d0766))) (q (q (w 0x318c0c245ed8692 0x255c75045ef8b2e 0x182e23084b51662 0x182a307c51b12e1) (w 0xdba305c4b51892 0x41cc002462587fa 0x3ee07d80048c57 0x190e35382d9059e)) (q (w 0x19261e88cd31d41 0x1bcc31a801d1049 0x13f40a4464d905e 0x13f44fc8a288293) (w 0x33ba329c81d105a 0x196e00e881b02de 0xf2c32d83430401 0x130c4b1465b8ca6))))) (q (q (q (q (w 0xe742eb88228d0f 0x3ef42428555069e 0x1e543b084550d66 0x205c3278d690926) (w 0x33541b183dd104e 0x1d841bb8e7e8baf 0xf7441388170792 0x2404213848a86ef)) (q (w 0x335416785d706ee 0x7441286871036 0x2a1440f901f1956 0x31ba1bbc65b105a) (w 0x2074416848b89fa 0xdde32d881f06ee 0x28922ebc2cf14d9 0x3a842a584af1796))) (q (q (w 0x193e38187d907a2 0x13f43278be3105d 0x193e06a8377105a 0x1db232dc64310f1) (w 0x11840608115196e 0x1924327881d102a 0x2074230865b105e 0xdde1bb882d0c9e)) (q (w 0x192606a8dfb103d 0x12dc40a81491039 0x526416864906ee 0x3e021bbc61d0d69) (w 0x194a327c3d30a92 0x120a4c1491402 0x3e4c136425b84b6 0xc4c18c82171dae)))) (q (q (q (w 0x196e27885588ca7 0x209c2808def0925 0x36432d801d104a 0x434637811f01ca) (w 0x52440f8a850a4e 0x2d843324687905a 0x3e7418b46978c7a 0x23c402588ae8d4b)) (q (w 0x1abe0fc8ad88d53 0x3aca35bc0e11dad 0xc3418c8a8303de 0x10bc1cf41ef8596) (w 0x17dc41541c7838e 0xc4c0aa811e8da7 0x1209fc2d5027e 0x64c002415585ca))) (q (q (w 0x98e13282628327 0x3fa13ec27d0009 0x99408140ff84ca 0x3de07b80048207) (w 0x12078c0f10009 0x3f400240f581ea 0x96612c800481fb 0x12170c2e10009)) (q (w 0x65c002418f831e 0xa8613282a0832f 0xa7214dc2650535 0xba4002429d84ca) (w 0xba61328a2885cb 0x1236bca3d0009 0x2efc00246db936a 0x1b8e5b380048dbf)))))) (q (q (q (q (q (w 0x12372cc930009 0x323c00246e796ba 0x1c6e6b980048dfb 0x1238ecb7b0009) (w 0x9946fe471f980a 0x1d2e1328ebc8e43 0x123a7c26513ad 0x3a4c00247679c6a)) (q (w 0xbc613282f08ef3 0x3e62265c2650995 0x33dc002478584ca 0x1e663f580048f17) (w 0x123d6c265204d 0xe0c00247b9924a 0x1f761328e528707 0x59a3f1c8030009))) (q (q (w 0x99475c416784ca 0x1fae4ed80048fd3 0x123bdc77b0009 0x99408845c38b86) (w 0x37e06f80048223 0x1228fc2650a3d 0x99410740058152 0x67e132819e8153)) (q (w 0x2f0a02ec26500b9 0x8b2107c33b1302 0xca2132c0250046 0x258219dc4650ebe) (w 0x3ce4138475f8b06 0x37e411a47ef81da 0x22ea11ac68d1c8a 0x17642ef88bd1fd2)))) (q (q (q (w 0x2d8469847f98ba2 0x37e43318e7b054a 0x217c4a8895b1c9e 0xa3c2e647fb8d1a) (w 0x19144bc86770cfa 0xa3e1c0854b207a 0x239417782871261 0xe3c122801d1fb6)) (q (w 0x139c1228fda8ffb 0x15144b6480394fe 0xe3c3778a7f1006 0xbc436d4803802a) (w 0xed41ad859f12ba 0x261c0058dbd08da 0x11041e58dcd0a8a 0x12e449d82ef0836))) (q (q (w 0x426c11980150dda 0x24d40ca42f191ca 0x23e437687cd002a 0x1b4c4d9435b9006) (w 0xd2466690110cfa 0x123c25f835b0d4e 0xd2c19d84808db7 0x12fc2e883bd1056)) (q (w 0xb5446e84bf04f2 0x239c2e982788677 0x237425f80150676 0xd6c3e882d50db6) (w 0xd2e04f8b448677 0x1f441a58a4b0f5d 0x200e4cc87ae8697 0xb541a5833b089a))))) (q (q (q (q (w 0x200a19dc35b0fa2 0x123c79284bf179a 0x191465488e68697 0x173c3c585fa9007) (w 0x108c028805b08da 0x9f41bc817f1006 0x1a0433e82b9002e 0x1ee424080d104ea)) (q (w 0xcec1a582bf059e 0x123c79284bf002a 0xd6c36d88dd0c2e 0xbcc2a39024802f) (w 0x5c377848f09d2 0x16e2208384802f 0x1314274833b8ae2 0x388440e434b8dde))) (q (q (w 0x2a241a58545103e 0x20521a5c38f048a 0x5c1a5838f048a 0x25a419c8ec4848b) (w 0x25a21adc2210f12 0x185c7228f4116ea 0xe1625c8bde86f3 0x1106259846120d5)) (q (w 0x1c7c3bd867d1999 0xe0c1d983bd00ae 0x173e2928612898b 0x12040608cdf20e9) (w 0x1d4c2a284611b6e 0x6046d745fb8966 0xdde28083768303 0x4012309c4b51975)))) (q (q (q (w 0x12d459846db9976 0x191485d478b88c2 0x147c01783268f73 0x340423282b90766) (w 0x1da465083490746 0x32ec07983cc8573 0xf3643c88fa864f 0x6600c8cf308a5)) (q (w 0x200e23084b912ad 0x5ec23084b9196d 0x6425c846117aa 0x103c0d184ac8033) (w 0x12e477581cd022e 0x66401801908c2 0x304498840f0035 0x120400c88030972))) (q (q (w 0x384200cc4610972 0x7d43a4401b8b06 0x68e0b6880a8183 0x14f2207c1b71afd) (w 0x12c229ec73f0eea 0x1a82256c4ad0ac2 0x25a22b0c333175e 0x247c6a746a19746)) (q (w 0x1d2627e85d7059e 0x4623284630021 0xedc02a80530521 0x154030806280ab) (w 0x2184149882a80ab 0x18e29388c280c3 0x2d321dbc0f31a0d 0x10f4644446581f2)))))))) (q (q (q (q (q (q (q (w 0xaac2328dce8eeb 0x18345a644658692 0xaac5a64803876e 0x200c1d8899d0062) (w 0x345c371403188ca 0x1dd45a243b18b36 0x1dd63b288c288cb 0xbc5a6446588ca)) (q (w 0x234425f8349090e 0x19c80c480388ca 0x200c1c180310fa2 0x119446884bf0692) (w 0x16c36983bc8063 0xd2446884bf0ed2 0x371401a43838062 0x3e40af882a806b))) (q (q (w 0x14143e882ab02f6 0x26cc494837f18de 0xc41a485830bd2 0xe0c3b288c311f2) (w 0xda4546848c8063 0x4720afc5230c6e 0x221c08ecbdd209a 0x23e4086852711da)) (q (w 0x239c1c187651186 0x230c030880f0062 0x149c6e940318eca 0x184072811e86ff) (w 0x254a232c775021a 0x37ba246c5250c6a 0x149c4898d4306fe 0xe0c23288ed03fe)))) (q (q (q (w 0x230c01884cb11ce 0x230c08680610eca 0x1b6477840318eca 0x68c21f43838d32) (w 0x119600c8fcc887f 0x41407c8cb90f6d 0x2aac64686e50eda 0x21f43db46d3994e)) (q (w 0xe1c38f85c50db3 0x1b4c1ae82e7104a 0x119425987d9102a 0xb9c28d86ca85cf) (w 0x1c0c3a942e781aa 0x120406a82e7105e 0x812173c4b308c2 0xb644f886b30d1e))) (q (q (w 0x1edc4168817104e 0x11961738648840b 0x1114503854715bd 0x3942324c2e7103e) (w 0x35bc5d9850d042e 0x209c6e2820513e2 0x1edc1fe804b102e 0xb9c40f843f0c92)) (q (w 0x208c1a4881a840b 0x5fc1968ac1159a 0xafc32186e3090e 0x10fc342899913da) (w 0x207c10287971932 0x111c2f6420585ce 0x17443428fcd18d2 0x1e5a102c205088f))))) (q (q (q (q (w 0x12022f6c1651e2a 0x407c24786438022 0x1926173881f040a 0x407c24383ef0c85) (w 0xfbe173881f040a 0x37446188c630f9d 0x150480688231bf6 0x146c2bd8d430de6)) (q (w 0x2b343cb8a0702ca 0x205c2328487065a 0x814025868508de 0x192440d843f088e) (w 0x4e41f782e7103e 0x374406b8e8a840b 0x35bc06bc2431bf6 0x206c10287b713e2))) (q (q (w 0x10fc40b88270c92 0x35a102c2e7103e 0x12fc40d8817104e 0x10fc102831313e2) (w 0x1edc16c82e7103e 0x35e173881f0096 0x140c2811b1045 0x1cac66a80d9104a)) (q (w 0x90c3a0873d0e0e 0x413440a806b042e 0x4345d983190626 0x205c4138dfb1ba2) (w 0xb9c40f843f1036 0xfbe10284bf1f9a 0x3bc0028cd51049 0x434826881500d6)))) (q (q (q (w 0x1e6440b8dfb1ba2 0x17b41f782bf059e 0x206c23780d70272 0x207c21f8205097e) (w 0x2b9420140d785ce 0x208421f88270a46 0x124384420581ae 0x124c8268e1a85cf)) (q (w 0x374c27883c9021a 0x205c4138d430ab2 0x81406b8821087e 0x81606b88210a4e) (w 0xfbe06b8a731041 0x2a0c3598a0b0fe9 0x85c3a183d7059e 0x100c3458bba8807))) (q (q (w 0x205c41383d70a36 0xbdc41786a70d0a 0x27d41678319042e 0x208a201c82103de) (w 0x413466680b90146 0x209408285c50eda 0x2da43098b6d19be 0x12d42308817104e)) (q (w 0x39f221fc205103e 0x100c40d843f0a36 0x85c0f78bb30e86 0xfbc3db89f50632) (w 0x208440b8827059e 0x2e9c35043ef81ae 0xc6428084f103ea 0xb3c4978a831dce)))))) (q (q (q (q (q (w 0x20841f784038d1a 0xfbe413881701ae 0x206c1968fcd1769 0x35c41086e70dbe) (w 0x25221fc205103e 0xd64258800518fe 0xd6640d800b022a 0x1b8c0aa897b1775)) (q (w 0x15247a38359175a 0x1f641e983cf0d3e 0x118406b88210d0a 0x81440f86df01f6) (w 0x192c144888c86b3 0x12c418c897b0136 0x25415f81550dae 0xf47e48ea10dc6))) (q (q (w 0x1a143ec891106a2 0x3ec06b882108c2 0x81440f86df1036 0xf482384b0807b) (w 0x207c36f84610fb2 0x20847e68095040a 0xdca01ec81b01ae 0x85410d810b0fb6)) (q (w 0x252c3ab87430246 0x1d841e48823072a 0x4034278802b12d6 0x152c2ac8dd30ab6) (w 0x2ecc505803d0a36 0x207c36f83591f9a 0x20541f786a7040a 0x35c41081a5105e)))) (q (q (q (w 0x27c40d8827102e 0xac21f87968057 0x81440f86e707de 0x10045f8402b87de) (w 0x1acc347855d02ae 0x1edc16c803d8a0a 0x35c41088170056 0x15f4737402b8d4e)) (q (w 0xa2c4888d271046 0x18cc37488150832 0x22045ab83e90cc2 0x47c06a8485065a) (w 0x146c26a84b1020a 0x268c21b89e9012a 0x205c41386991f9a 0x208440d846108de))) (q (q (w 0xac416813901ae 0x69204fc205103e 0x35c4108817104e 0x27e04f8155905e) (w 0x3545c3889f0909 0x414037806b023e 0x13cc28d8bd70282 0x27a44d180950a06)) (q (w 0x205c4138fcd086e 0xac102881f08c2 0x208404f87b71036 0x694417409581ae) (w 0x2f2c2a4849e813f 0x255c3ec860b06fa 0x25425a802b105a 0x554102881f08c2))))) (q (q (q (q (w 0x25611c80b08057 0x35e0158a011055 0x35c2e286d90dc9 0x5562a784ea81af) (w 0x1bac32787e50bfa 0x118400e80d7105e 0x35e015882b096e 0x1bac5e583371d2d)) (q (w 0x12dc4ab87d90c16 0x55e230802b1056 0x55c102cc7b105d 0x35c0abc0191042) (w 0xac415801d104a 0x740ab882481af 0x20920abc02b1056 0x337c28d801d1ea6))) (q (q (w 0x20ac23084b701ae 0x13ac2fe42898056 0x20bc32787e50a96 0x35c66f81570512) (w 0x20ac25b8461003a 0xa1c40a40d78056 0x20bc24a8753074a 0x5244108019096e)) (q (w 0x526015882b01ae 0xac41587d90759 0x52406b882d1212 0x11141b188f681af) (w 0x16c750881b2066 0x4c42b884251a26 0x130400e88250de2 0x35c40f802b1056)))) (q (q (q (w 0x1edc65c8a848263 0x40cc1b18ca502ca 0x20ac00e88251036 0x35c40f810d0056) (w 0x1bbc0b0833a8293 0x20b40a489f7105e 0x35c40f801d0262 0x4c6015882b0982)) (q (w 0x15d437886ef0741 0x130406b881f0262 0x3f92098c02b1056 0x31ec41241498eba) (w 0x1a1c14a882f003a 0x2084015882b0fb2 0x67c54441318262 0xac41585f30692))) (q (q (w 0x3a7c40f4157902a 0x3cea0b0c7b701ae 0x11f42e786d11ce2 0x15320cfc5d30c6a) (w 0x67c41786990dd6 0x209c0b080d10082 0x7441280d7103e 0x208c26181310a36)) (q (w 0x154c015882b02ae 0xac41588151512 0x52c3908f8a82c3 0x3d4c417895f0706) (w 0x2a2474b805b0af6 0x58441086f109ce 0x1f642618157102a 0xac415801d104a))))))) (q (q (q (q (q (q (w 0x30a0abc1310a36 0x7441281310a36 0x55c40d802b1056 0x289a061c0d7103e) (w 0x17f430b824501aa 0xb3c6a28823003a 0x1a1c41088151512 0x30c416802b1056)) (q (w 0x20b406b881f056a 0x316441241578186 0x20b4098851b003a 0x20bc015882b0186) (w 0x403480f848682c3 0x55c0b085470a82 0x130409880d7103e 0x20ac06186871042))) (q (q (w 0x19344a840d78056 0x208406b86ef105e 0x20b4098851b0d0e 0xae015882b0186) (w 0x594061cc991355 0x4c61608ffe81af 0x90c33181fb0621 0x65c20c829e82af)) (q (w 0x241c06a82e50dc6 0x20743428105023e 0x1bf437141618056 0x97c693859b0542) (w 0x11a414f8685105e 0x65c3f5419f8d0a 0x1ec122ca03120e 0x205c00f834d0112)))) (q (q (q (w 0x1db2144c02b103a 0xf542b2419f833e 0x3a84039854b004a 0xdf476a8d91024a) (w 0x207440b87d90082 0xa2e38a881b0056 0xafc17280e90ca5 0x3134144819e856b)) (q (w 0x3e8c0b0828b056a 0x10ac4168b170ec2 0x27843cb881b09de 0x268c6cc85590ab6) (w 0x1edc206881f140a 0x205c413868514be 0x20bc2d8802b103a 0x3a82144c5531ea6))) (q (q (w 0x24dc2a585490c4e 0x20ac34382951fb6 0x20bc01587d90512 0x24d47ed42899ea6) (w 0x3a821acc02b0fb2 0x15c42d08ced07e6 0xdce2a284bb064a 0x1e5c52b843b0281)) (q (w 0x15dc46d87b702ca 0x12e440d85ff20c2 0x19dc33c868b07e6 0xd644168c8319da) (w 0x20ac2a2802b103a 0x1cf21d0c3cb06e6 0xb6410543a59406 0x16c41d0420b8f6e))))) (q (q (q (q (w 0xac105881c8743 0x1c43cb420b905a 0x10942d084450ada 0x248a1ead00b1036) (w 0x39c574837113de 0x15dc0b28dbf0f2e 0x151440b882707aa 0xac40e900b1036)) (q (w 0xe841928ea10416 0xe861ac882d0b62 0x10ec56e8027014d 0x1e5c40d8dbf14ae) (w 0x1bf40cb86e2804f 0x9c60f80a78eda 0x28c440a87171be2 0xdc44cc89ed057e))) (q (q (w 0xd4c3cb8c9915d2 0x1c21eac82b104e 0xe540bc40718876 0xaf4092896902f3) (w 0x53c0a9812701aa 0xaf615f82d3058a 0x90c32e80cf0d69 0x10a415e8319047a)) (q (w 0x25a47a08c40819f 0x205c41380ce857b 0x1c43cb808d07ba 0xac40e882d0416) (w 0xd64377882b1906 0x3d4c41782891042 0x77c12b40cf8b62 0x3540788137024a)))) (q (q (q (w 0xafc167814f02a6 0x1ba433c814081e3 0x2cc05b8d6100ce 0xc64189823905ee) (w 0x1e5c04680cf01e2 0x15bc2b5881b00e2 0x15141e783d50972 0x20ac641882d0416)) (q (w 0x20841ac83a10dde 0x16c47a9882f0512 0x16a417b8bd280e3 0x8e40fe82030622) (w 0x2bc05b8f8d1ac2 0x16bc05483b0815f 0x88c019802f0b56 0x19f4256402f8106))) (q (q (w 0x2c02980571e3e 0x106440a402f805e 0x934112833c8107 0x6842d980b50c66) (w 0x12b2067c5b106ba 0x19f42be80cf0106 0x16044d985af0cee 0x2bc041c7770112)) (q (w 0x15cc25c85ff005e 0x26643cb81650a8a 0x20ac641802b0416 0x16c41ac83a10dde) (w 0x11143278ea0815f 0x2bc067c56b089a 0xe842d889990f2e 0xac6418082815f)))))) (q (q (q (q (q (w 0x17fc06781651056 0x20e37785b10972 0x7f41018e230b5d 0x20c05b8f8d02a6) (w 0x15cc25c85ff005e 0x82c2a28165019e 0x16c41d086ef0056 0xbe1ac80af057e)) (q (w 0x345438b86390e09 0x3264413881b004e 0x37c405340278f2e 0x9c40a84b90906) (w 0xb4c16282cf005e 0x82c2a280af057e 0x1bbc4158c83105a 0xbe2d883590742))) (q (q (w 0x20847a9882f00e2 0x107471740718512 0x206a041c2cf01d2 0x20ac3778a7511fe) (w 0x1c440f84570006 0x3d4c41782891042 0xc4a038c02b103a 0x27f40c387271462)) (q (w 0xba407481dd04e2 0x205400282cf0fde 0x161c4138359105a 0xaf2053c02b103a) (w 0x2c841b240af922a 0x8d40578e670d5a 0x1ed411b863d0c76 0x492057c0e912a2)))) (q (q (q (w 0x19d412980cf9f7a 0x3c607484590d26 0x25a428a8c9b08e9 0x3a439e817301e2) (w 0xb2c5298763059a 0xbfc73240f1971a 0xcbc2178c3c829f 0x294c3ac80f1077e)) (q (w 0x53c5c680090596 0x209c00280af10f2 0xac40e8587102e 0x20bc40a8553104a) (w 0x7440d80d3014e 0x54a053c071104a 0x2082057c08901ee 0x205c41380a7014a))) (q (q (w 0x29e015881d1036 0x207a069c02b0551 0x7441580f18006 0x25fa07bc02b103a) (w 0x3a840f58467025e 0x313466086d50c52 0x160c4e0801d0dee 0x8bc3ec89c71e02)) (q (w 0x17a407b894d1afe 0x1edc0538071104a 0xac40e882114be 0x303c1a2845282a7) (w 0xa6413f83b30eda 0x1f646e084b900b6 0x5ce1bd85e90b06 0x208406981531059))))) (q (q (q (q (w 0x209405380f702e6 0x10a4330407180e2 0xcb40bf822c814f 0x34e07485a70b52) (w 0x42ea07bc01d053d 0x742a98ae905ee 0x1400e82a082a7 0x1d5461e40f781ee)) (q (w 0x6860fd887882e7 0xe64010845b2151 0x10bc23c8473073e 0x1d0c2de87f5065e) (w 0x209c70a81a10e7a 0xac40e85db102e 0x10bc20489688343 0x205c41381a10cc2))) (q (q (w 0x1c429986350bb6 0x3dc412882b0b0e 0x7d40238de88343 0x233c2dc839d0cc2) (w 0x209c0d084050852 0x209431a85db00e2 0x3ea42b841a181ee 0x20b41ee86f10566)) (q (w 0x7d42998e1512d2 0x345433286610f2e 0x12ec28d8817104e 0xb6443c41dd9042) (w 0x15cc2b881650de2 0x34540ee8797084a 0x20840d084bb0a76 0x176c038851b0a5a)))) (q (q (q (w 0x68607b88250c6a 0x77618186031049 0x18d434b8db50c21 0x256c3c08ee883eb) (w 0x18d42ed8817085e 0x14ec29981d1104a 0x3dc0ee81a1060a 0x6840fa858700e2)) (q (w 0x3dc41285db03ba 0x7463a683128343 0x12a42b883f32069 0xdc47a041dd8cf2) (w 0x209c5d3853b0476 0x146c5e68797102e 0x142c3db84fd1042 0x208425c802b103a))) (q (q (w 0x68440d807109fa 0xf220fec02b103a 0xc143a185330a76 0x18d442f8c1d054a) (w 0x1acc0fd8817104e 0x1c40fe89d90d1a 0x30fa0fec0f7104a 0x1b3439c86690eaa)) (q (w 0x85430842239792 0x3e44774421596c2 0xc040ab822303ea 0x7f4299853b0c6a) (w 0x1c42c38817104e 0x68407b88250912 0x55c07b8c8282af 0x12947318a8482af))))))))) (q (q (q (q (q (q (q (q (w 0x206c2448355066e 0x55e0ab882b0342 0xa542f986870929 0x20bc038851b0fb2) (w 0x250c56d83168343 0x7d621290451932 0x44631381110b85 0x20b437c83d50415)) (q (w 0xdd45e58ced0222 0x1f640fa834d0cfa 0x19e423381a11056 0x3dc4128157105e) (w 0xed2088c0710a36 0x7d408884af1352 0x20bc038851b069a 0x68441584670cf2))) (q (q (w 0x44607b882502ae 0x4441948c1f1029 0x1c428d87d908d2 0x1a146f8829e8223) (w 0xbc21c882083eb 0x23c3cb8241105a 0xfc75382bf05ca 0x3a403381970dc6)) (q (w 0x47c09187b701aa 0x55c41780711ece 0x2094015881d0d0a 0x12a41ae810501ee) (w 0x12ac0fa876d069a 0x1c428d811119be 0xfc0d0882a807f 0x13fc1ed403f82ae)))) (q (q (q (w 0xac40e87b70b3a 0x14ac1228760811f 0x35f43cb807b0112 0x13ec41686991906) (w 0x209c2ae8b4f09de 0x2074047882f102e 0x20ac0ab80f70056 0xfc25c8821097a)) (q (w 0x4461a6801f00e2 0x1e5c0cb86fd07f1 0x15546cc843d047e 0x2c1a681110802) (w 0xac40e808f104e 0x1c401f84b91042 0x584145819e8223 0x320c3618d7d0c4e))) (q (q (w 0x2ddc4168699056a 0x209c2ae8b4f09f6 0x23c1c7882f102e 0x55c07b802b103a) (w 0x44429084bd1056 0xfc25c882100e2 0x11c2ec85b68223 0x11cc091866f0092)) (q (w 0x39c76a89b71406 0x10c41e4876120de 0x209c29081110aaa 0xe3c0388587102e) (w 0xac40e84b91042 0x209401f84bd1056 0x14ac410411181ee 0x444038803f0972))))) (q (q (q (q (w 0x205c41380a4807f 0xac40e803f1036 0x10042ff90548223 0x102c2d9857d0d0a) (w 0x1c4440832d080a 0x206c07b88250bba 0x1bbc1b94161807e 0x20840ab882f01ee)) (q (w 0x59461141978222 0x17741058027005e 0x35426f8dbb16be 0x135426e890b057e) (w 0x12240b087b50a7a 0x20b40388817104e 0x20bc088882106b2 0x20940cb882b02ae))) (q (q (w 0x206c015881d01ee 0x20740788027807e 0x125c40d402f8056 0x207440f86ef14ea) (w 0xbc41586871042 0xbe01580271fb6 0x207c0178539105d 0x12c2013c071004e)) (q (w 0x233a017c4690226 0x1cec2138557047a 0x17440c387270e0a 0x1a443a480dd017e) (w 0x161c46c866b0d1e 0xfe2eb80ed059e 0x236401f866d1abd 0xf7c837403f859e)))) (q (q (q (w 0xb3c16f407188f2 0x288413e40bf8802 0x25cc7548c7c81bb 0x185c27e8bfd16a6) (w 0x3aa42988d4e81e3 0x1b1207bc4fd059e 0xd6c3314111894a 0xc5c1b88e451e26)) (q (w 0x20ac30b8c691766 0x1bbc3cb8c99105a 0x209c2b88bcd0dda 0x208c015881d102e) (w 0x151425c86c7004e 0x20b42e98bea82af 0x32646e084c7104a 0x55c212844d00b6))) (q (q (w 0x55e01388230972 0x233c11082a51cad 0xc5c18c86670cca 0x16143f141618ab6) (w 0x41408b837b120e 0x119c1e88d191892 0x110c82284491e8e 0x20b434c81611932)) (q (w 0x31a42ae84fd09de 0x20840138823102e 0x1094015881d02ae 0x36c420a8c18822f) (w 0x65e00e868719ae 0x25a45c380431de5 0x14ac826811f0246 0x25fc6c88127020a)))))) (q (q (q (q (q (w 0x90c2ad904508ce 0x20b40b0823d1932 0xe9c27e84ef09f6 0x20ac63481170aba) (w 0x208c40b8827032e 0x20740ab8821004e 0x109450c84250056 0x4ea08bc1571042)) (q (w 0xa0c3b687970756 0x1a0c5ea843d04be 0x8bc11489050cc2 0x8cc30a86331ac2) (w 0x271c49b829b1aaa 0x152c50a82e505d6 0x161437581170fb2 0x174434c8027003a))) (q (q (w 0xe3c24483551282 0xa540ab88210d0e 0x55c41087d90d0e 0x30fc32a8ca8824f) (w 0x3b54371875b02fe 0x1574837823f01aa 0x20146cc8817104e 0x20ac015881d0afe)) (q (w 0x3a920b0c0271046 0x3b543aa811f06de 0x13bc5bb873f0e6e 0x209c2bf880502c2) (w 0x12240138823102e 0x20744158d99071e 0x16b20b0c3fd0056 0xc2c0f586e30326)))) (q (q (q (w 0x25a471d82a301be 0x26411e8b270792 0xc4c18b87970136 0xbdc0a9842303a2) (w 0x58441287b90c8a 0x45c40b87d9104e 0x20ac0138c691b32 0x2084015881d024e)) (q (w 0xff41e983cb02ae 0x13bc11f409b86ea 0xff404d82e5056a 0x20746cc8817104e) (w 0x26e0ab88210056 0x3a44838ed713dd 0xafc17283130fde 0x13842a8855a81bf))) (q (q (w 0x4941f5804509de 0x3a42dd89071fe2 0x9c4118817104e 0xac40e8d99071e) (w 0x1984205873e82a7 0x1cc270870f0ab6 0xfac022905b09de 0x5866cc811f024a)) (q (w 0x4dc0f1824d149d 0x34005807b079e 0x544104819d0c5e 0x365c0b080d50dc6) (w 0x35f436187970c2a 0x209c34c809b01be 0x20741c78823102e 0x9c63481530056))))) (q (q (q (q (w 0x208408b81271056 0x2f04371400d82ae 0x18540b080d508e2 0x146c6be85590d86) (w 0x20b434c80df001a 0x20ac634815301e2 0x209c0ab8821024e 0x20740138823102e)) (q (w 0x27c006c38f0056 0x179a03dc827102e 0x9c4118c690ba6 0x24245e680c28137) (w 0x20bc03d88210972 0x1a9204fc82d001a 0x2f342b98c99084a 0x2bc2061c0d70a36))) (q (q (w 0x243c16e863b0d26 0x74436886cf1052 0x2e340a7830110f2 0x26c04f86a70186) (w 0x20bc03d88210972 0x208c40b8827001a 0x4e4015881d004e 0xb741348e5a801b)) (q (w 0x21e40e88829121e 0x2e3440b88270602 0x1784015881d029e 0x206c09c80271046) (w 0xde203dc6a7001a 0x27f45338ee91bf2 0x396a04fc6170d1a 0x19bc2dd81850052)))) (q (q (q (w 0x1ea061c58f0b2e 0x20b41408bd909aa 0x3440d85e1013e 0xac40e80271046) (w 0xc5a06bc827102e 0x37e72b82ff047a 0x37c7748e410185 0xd742d140df8bc2)) (q (w 0x30c2be83e30b8e 0x1cfc0b940c38b1e 0x209406186190caa 0x39c417d891d0c66) (w 0x205c41380df0d2a 0x1784015881d0912 0xbb206fc0271046 0xadc33380f1886e))) (q (q (w 0x45e2f0861b0486 0x45c06f888100f5 0x1804140813901ae 0x178404f882d0d0a) (w 0x9c411800d1036 0x209c40b802b103a 0x27e17286c280f7 0x3a42f08c2b13a1)) (q (w 0x239479086c481af 0x35a06fc6ed2136 0x178421b83990092 0x3b6076820e81af) (w 0x37c4108b0b01ae 0x185c4168699013e 0xa043ec88270c2a 0x206c2f0802b103a))))))) (q (q (q (q (q (q (w 0x20bc0138823001a 0x16ec2c7409f80f6 0xac40e8281013e 0x208c006881b0bc2) (w 0x18cc03240d7804e 0x27f42f780c30e4e 0x5943bc882d0f6a 0x205c4138acd0f2e)) (q (w 0x1ec41786850c02 0x3543348fd1104a 0x163c3378e5b0052 0x2074140809f0b2e) (w 0x3440d85e10056 0x19606b80271046 0x33ec41682e50dc5 0x35406b80651042))) (q (q (w 0x165c337817f1cb6 0x2074342809f0b1e 0x206c2f0802b0502 0x1960138823001a) (w 0xb942c786150221 0x1784140868719f6 0x7441188250afe 0x206c032882b004e)) (q (w 0x1ee015881d001a 0x11ac41686171ced 0x207403d88210976 0x209440d88230056) (w 0x34013801d0bfa 0x20b203dc0651056 0x207425d846b0362 0x17f4411802b1036)))) (q (q (q (w 0x20ac0068027003a 0x6ca04fc07b00ca 0x205c413882f01d2 0x9c411802b103a) (w 0x30c37584c88187 0x1ec04f88210d0e 0x194415801d104a 0x34140881b103a)) (q (w 0x3601388230056 0x1a2c3348c670d85 0x1ee0fd845080cb 0x27e1cf83ff0b45) (w 0xac40e80031c55 0x36006881f0187 0x142c506834b105d 0xac40e80271046))) (q (q (w 0x2a2206bc00d0f6e 0x20b43fe882f10fa 0x343db802b01ae 0x27ac14a40d7902a) (w 0x207427f86870fb2 0x343db88210056 0x208400e8825040a 0x3eec40e40d781ae)) (q (w 0x20b2088c00d0056 0x208425d846b1e1e 0xa042fe811114aa 0x9c411809b01ae) (w 0x343db802b103a 0x7441280c3103e 0x3ac07180cc81af 0x20740478a5e819b))))) (q (q (q (q (w 0x23e00687b70056 0x200431a84050ffd 0x15fc7a98c51108a 0x30c0138823104e) (w 0x35e06b882b0136 0x41422a894f1049 0x3eec08f847501ae 0xe3c006802b103a)) (q (w 0x207c04788210972 0xb644c640e38186 0x340138823105a 0x1bb4263833a81d7) (w 0x20bc2a280eb0223 0x23c41084b901c6 0x442071c0c3103e 0x47a075c4b90a8a))) (q (q (w 0xdec25781051f76 0x12e41c780d7104a 0x142c41680eb105e 0x343db802b103a) (w 0x207c047882101c6 0x3cf436840d78186 0x2e340a7830103a2 0x3ac41780d70a36)) (q (w 0x13dc2858509105a 0x207440b882701c6 0x207c00687b70056 0x23e04788210186) (w 0x23c40d82810199 0x20740138823102e 0x26c00687b70056 0x9e29f8868801b)))) (q (q (q (w 0x3e243608c752055 0x3e2c39086c08057 0x25ec7b0408f8d32 0xa4c006409b9aaa) (w 0x18d4308891c8187 0x38e0c6800c81af 0xd1a088c4b91799 0x3208bc3d71416)) (q (w 0x8417341278356 0x214a09bc39f0732 0x222c052414f97f6 0x128445a88a311e2) (w 0x53a0a9cf75069a 0xa720abc4a1000a 0x20400e81cf0356 0x3dd4019815302ae))) (q (q (w 0x622040c1910bd6 0x160c77e800f04b2 0x64468480330bd6 0x9f4170818882a7) (w 0x360477e800f02a6 0x12842c18f770bd6 0x54e0c88d090066 0x2c4432284e50575)) (q (w 0x26fc429415794ca 0x1a0c0ab8edf02e7 0x78c17182af055a 0x3c35d86b90312) (w 0x17ac2d48efd0942 0x20468480330b06 0x40f417941578322 0x4be0a8812f1e12)))))) (q (q (q (q (q (w 0x10cc6c5825d0175 0x160c4a481ab13aa 0x293443241518bd6 0x5440b98851025e) (w 0x2c00781890d3a 0x17ac6c089c31dfa 0xcc25085831eee 0x2040c88d09006e)) (q (w 0x5b4463408182ae 0x3cd42e5412f916e 0x27a442841578b92 0xcc0c4869d02a2) (w 0x160c77e8f771a12 0x644005800f0bd6 0x8fc45a400f8102 0x1564218842b017e))) (q (q (w 0x12845118c370aba 0x214a007c00f0102 0x2fe00784a1000a 0x14040890d10c5) (w 0x6c30a832d02a6 0x2fc00787670322 0x214c0018854801f 0x2061bd8d248037)) (q (w 0x215405fc2970019 0x54e46b800c82a3 0x320c4c43b1c2d 0x17d4006418d9bc6) (w 0x65e0d6800c8327 0x23720c7c18f0019 0x2bf435e419d8062 0x6862fc800c833f)))) (q (q (q (w 0x2f2a0d5c2a51791 0xdf42308cf3093e 0x6ce57381b8835b 0x213a0e8c2ff1db5) (w 0x11418986b7042e 0xb34092811f0632 0x179447341f581c2 0x12fc65d41fb8bb6)) (q (w 0x81625f8d0283fb 0x1e8c3d780030f41 0x6a60d4800c8413 0x82e3e2804b0869) (w 0x23f44708ec511d5 0x886025812e841f 0x33047b980c50f1d 0x160c3708cf91382))) (q (q (w 0x17444818aef102a 0x1ec16e40c58fc2 0x156452f816108e2 0x21446798853140a) (w 0x1a9c42e884d1346 0x185442c88e510ae 0x2854430862715de 0x18cc331407b857e)) (q (w 0x2bbc03d851b0dd2 0xbe417e86150c4e 0x218417b830f0d32 0x1ee55a82bf142a) (w 0x205482f800f0189 0x3ed2007c90315de 0x148437489690c66 0x10ac21885590a36))))) (q (q (q (q (w 0x12c83b40c58aba 0xafc095416190aa 0x15242a582f28257 0x18cc116c6e9044b) (w 0x58434c807b0cc6 0xbdc55a830f001e 0x2c5c623407b8c2a 0xb2c71d823592d2)) (q (w 0x8dc03d812a846f 0xc3c06284fb09de 0x217417c82fd109a 0x239442b800f0d32) (w 0x1ee55a82f702c2 0xc6412187430469 0xbf442684fb09de 0x214c03d885d05f2))) (q (q (w 0x2ad40b088e510ae 0x2c9c4b4412b85ee 0xc4c215843105f2 0x8d6121823d0aba) (w 0x214c42e884d0149 0x9161e78920847f 0x196a0e7c1cf0019 0x413464e424d9216)) (q (w 0x95e08685271b8a 0x144a140c9d11ced 0x68c35442838346 0x72e2a281ca8513) (w 0x13a2145c4c11fe5 0x174c82042938dde 0xa6e00e8cec852f 0x1e2214fc4691279)))) (q (q (q (w 0x745dd42a18c0e 0xaa600e82da854b 0x1dea063c0c71e99 0xc7452e42ad802a) (w 0x74e18e81d2855f 0x3ca2099c1650265 0x541d142b38bc2 0x85610d8214856b)) (q (w 0x3b3a15bc01d2175 0x1a3477342bd8a4a 0x27e2f1809e85b3 0x2a5a0b3c01902cd) (w 0x39c13242db8bc6 0xae625f82b884cb 0x3216ec57f1009 0x17ac006424b8496))) (q (q (w 0xb862fb800c85bf 0x32171c5f10019 0x92400641c98392 0x1fe03f800c8493) (w 0x3203cc0790019 0x1dc006407580ea 0x6460c8800c80ef 0x2c72006c07d0019)) (q (w 0x16c1d9407d89e2 0x63c2d542e78972 0x47c0838fbc85d3 0x49c2e542ed824a) (w 0xc163b988888607 0x95e0ba8a0b04ad 0x1574200890b0195 0x211438087f08623)))))))) (q (q (q (q (q (q (w 0x132c2c4431d85ba 0x19cc746432f8912 0x11dc1f2833e866f 0x1bec3a8845b2156) (w 0xcdc77687270e5a 0x49408f8265008a 0x1f7c0238bf28677 0x37a41608e0c867b)) (q (w 0x1f5c49c821f067a 0x24c393421f9c1e 0x1f9c1368eed03ee 0x94c77640938ce2) (w 0x35220fbc7290dfe 0x87c0fb87310126 0x494037806b0076 0x24e3f488f11116))) (q (q (w 0x7d210fc2651d99 0x7d607082cd1eae 0x3bd21a2c88b11e2 0x9a1a3c191069a) (w 0x2f5436d40278a86 0xd2e23084b50902 0x11841a880f90909 0x29e31b80a6869b)) (q (w 0x14605b80510165 0x160c1aac2df0b51 0xd6e025889286b3 0x38921b2c029030d) (w 0x38c5ed43718596 0x5ea1b9c6271386 0x6dc20a827f1826 0xdec6bf85e90b06)))) (q (q (q (w 0x1240268120836f 0x32ec1c88c48809b 0x3a46bb88a884ff 0x106442b437581aa) (w 0xe6601c88d08723 0xe8630b8a6706f1 0x32320aac46102a9 0x6444c843a398e6)) (q (w 0xa9a1d3c2df0b06 0x1efa153c2e306f6 0x1e2c2308c4912ae 0xeac1be871a8757) (w 0x1eb21d5c4610fee 0xd7440043b1996e 0x3e418243b3991a 0xe8a1daca011a06))) (q (q (w 0x15c64643a388c2 0xb1c7ff405380a6 0x9ae5b8826a80af 0x23fc163c1590625) (w 0xb7c54d43d19ad2 0x274c40843d3824e 0x1e405643d590b2 0x40c5d240ad8016)) (q (w 0x266c69143d7825a 0x1c7c24043db8a8a 0x97c07f906c87bf 0xfce2718a4087df) (w 0x38c045824b0421 0x18a407185a88423 0x97c2348d2687f3 0x215c11f885087ff))))) (q (q (q (q (w 0x10263838f9e847f 0x1d2c08f440d93de 0x32cc052441d9152 0x108c6be80728847) (w 0x99402281f70e1e 0x32cc48380e9024a 0x3bba0fbc5870d32 0x12bc5ab843386ba)) (q (w 0x27a4505851b0a42 0x224c43581f51346 0x99442283a4886b 0x49476b889b1132) (w 0x3a4483803b0846 0x1a9c21a8cb303ee 0x99420641f78786 0x47c0928ed70216))) (q (q (w 0x21cc454874b1656 0xe9634284d103ee 0x3e7c3fa8f071d15 0x3647de87070e12) (w 0x27a421b8a0b00d6 0x21ac091811f1346 0x108e1e189071126 0x41420c801f083a)) (q (w 0x1be424481d5074a 0x229a1d2c23f0d0a 0x10764378895014a 0xd8c28e8eef16ad) (w 0x224c4d189e903ea 0x10740b6828302be 0x369444e416d8d4e 0x5b62c4816d083b)))) (q (q (q (w 0x1be41e183a50b2a 0xe9611f80c30d0a 0x282c21ac75d1f3d 0x146c26a8cc705ee) (w 0x10b421b89a30aba 0x13f411a83188873 0x10e621c88a3059e 0x3dc44a803f1175)) (q (w 0x215201fc00909fa 0x108a07bc8530012 0x7dc0828419003e 0x32cc2b3843883ef) (w 0x2ecc17e81168847 0x21ac65689f503de 0x7dc2118893116a 0x9947458408822f))) (q (q (w 0x49476b8fbd0216 0x225c3a58b2b023e 0x75408b88731152 0x1a1426883a50912) (w 0xf0c0b64117847e 0x21bc01f88a682db 0x10dc6568168807f 0x22b41b189a319aa)) (q (w 0xfc004889310d6 0xf0c20e816d0642 0xfe1e18117094e 0x25ac08bcfcb0791) (w 0x8fc01f80c282d3 0x5b60f888b0807f 0x214a0fbc4d704a9 0x30c42b42558186)))))) (q (q (q (w 0xfdc7c781ca874b 0xf54211c6990dda 0x10e600188630dda 0x41423b84551b65) (w 0xd74092811f0726 0x108c04987e90727 0x10542bb443f8006 0x151437682ef2136)) (q (w 0xd840768280882b 0x24c3f488df06ce 0x39dc57487a68127 0x105417b861502ca) (w 0x10fc04988e501be 0xc0ea83c3002a 0x18a435f4093807e 0xbbc472809b05ee))) (q (q (w 0x26e00a86ed0d32 0x24e2140c3450fa5 0xc4c16687c90726 0x426c04d82f70c66) (w 0x24c3a7828111ca 0xfc00a83c30872 0x4640fa87ca8127 0xc0ea809311d2)) (q (w 0x4ca049ccb3007e 0x7d4105409b8dda 0xc8475f82090136 0x1a1404984cd117e) (w 0x24e659803f0006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8120885333),(2,127008962437172),(4,6980034645),(6,13490004101),(7,9408978988361275220065),(8,117112150016204),(10,163),(11,9408852904619508138104),(12,123709488275657),(13,117661972742265),(14,2040039),(19,9150598493086072537208),(21,77380587534777040806412476),(23,999917328065290387),(24,1117018615965098104),(26,477438191860375628),(28,16711942240),(29,5704736821),(30,563003284164935709),(31,9408875428665697566841),(37,139102516093015),(38,4764893191),(39,272379453551091412489751330855),(40,7674638256168252833927),(41,972895731307323527),(42,574467049787510335894369747079),(43,68723436593172),(44,77077359874610465344946338),(45,123709689569481),(46,8523359642333554999349),(48,16643981364),(49,1117010363385913439),(50,9334899245653924028484),(56,3911124121526823665684),(58,9731907719),(59,13490004103),(60,9731907717),(61,9334872222955372798013),(62,8389402715),(63,13490069641),(64,9408879932815282159817),(65,1044961016020639797),(66,16644776003),(67,663550369790238791518419738628),(71,77380661434351021366411317),(72,855784545655636115),(73,5172583965429694928750712707424309),(74,7674498634683864121393),(75,71938096854073946101915783),(77,9408979012007150985361),(79,36573732668494825799581704),(80,5172633488774476053746941877870742),(81,20106723626711015559700079660293570564),(82,477434892520071234),(83,486445941273518153),(84,9298226454232768348213),(85,972894628037574788),(86,8818336388738245034117),(87,6936696433976565342260),(93,64987548226606215304986790),(94,549710362739991260783195004948),(95,2039991),(96,468429893160804397),(97,1499188),(98,2843685326750890481839854529883386563984228398),(99,8338914728396796895379),(100,71939646596775861007605961),(101,37782510945688110338949180),(102,31435797935129352936636445),(103,1787969188669849618),(104,972894630990553222),(105,8707908163813706997813),(107,572014334193418278),(110,56826081301418733940015156),(111,77078356115907128467931293),(113,15369347237),(117,1148557008301646025),(118,55531041890309),(119,207993875794555023565875363844),(120,307041169708493862059672879132),(122,117107988783156),(123,117661972742248),(125,117108525670452),(126,117107988668468),(127,702643465285042229),(128,1076483470271283400),(129,954845044417790005),(136,8302034750497564631185),(139,32039854985043497655418929),(140,1139537164662710374),(141,563007134804443172),(142,2535563674878206250424884084785170),(147,15503646887),(149,9335007364481714724927),(150,1126021967331434643),(151,1144053407936053374),(152,3959857172),(153,9445881507353824829585),(154,5172586446448372684998147017162884),(155,1012666387158558897180176982034),(157,62870636581019528467644549),(158,51131451678741),(159,68725650989076),(160,67103316034376716025143304),(161,62870636581025026227159176),(163,37782842978067640652152879),(164,38387305887874955239505973),(166,2150175605558739445823429243478038),(167,1135023666544517213),(168,16711860310),(169,2039860),(170,5192928284428608773088873471992021),(171,631419546256495281921452195974),(175,468430992605634639),(176,139102583701625),(179,628950013702569298075940724789),(180,37782842978067640652152890),(182,57179973853229),(183,14966071369),(184,8301940153461960220805),(185,954863187030450269),(186,563008234047856712),(187,53332153114677),(188,3837386682628326154249),(189,9798992004),(190,6308945990),(192,563006585048571949),(194,1315079681447600132),(195,1315106069726666756),(196,59380607819793),(197,262468980880201815603684622340),(198,130857387729079),(199,15369281588),(200,15369281669),(201,16712016101),(202,1139547059529613432),(203,15503515783),(204,14362787863),(205,77380586976267456502898741),(206,1117009819066105956),(207,77380587633862829879763154),(208,16712016073),(209,8322211925),(210,69826102698050),(211,38387305919409498479935541),(212,12282290311),(213,69826370838587),(214,626464763231352861892042875042),(215,490925348289355796),(216,563005484463366197),(217,138550680191120),(218,69823436044574058253271172),(219,76775312972734082760384658),(220,12214992956),(221,139649050722388),(222,1026938370905677910),(223,20771337592412197324946041076980236332),(224,3911029531088892821543),(225,68726255165460),(226,37782843009597785174630404),(227,4612235514761699729416),(228,1450121),(229,1148541615004549206),(230,8302007728900404772999),(231,1044931881714614408),(232,8523825199),(233,262470492258846274375459053589),(234,876630),(235,572010484829167636),(236,1806001728584532012),(238,5192918373956085552021821074366664),(240,8523368657784918827031),(242,572014334193483838),(243,1824004582758588422),(244,139647641436220),(245,102266259734690),(247,8389042221),(250,58278545891357),(251,53882311630898),(253,136354877743177),(254,1013427027636887685),(255,53332421566486),(256,136903627808964),(258,1013427027636887699),(259,631419546256445735178121560214),(263,9372081023009688633412),(264,8707894630471280337041),(266,572014334193311791),(268,8302007728900203085969),(270,468430990793498671),(271,3837305613436785696773),(272,9372085517806377836631),(273,172881721430971722680908198335741566500908),(274,140202699579596),(275,62871743399174749788635270),(278,9408965508355027730622),(280,574474001738252496559116836999),(282,32040113302515872174669873),(283,2150175605558333572411213752999982),(285,385041),(287,123159531028662),(288,4026900497),(290,7563885732482891530380),(292,11879702673),(293,11879686289),(294,68725987041340),(296,12215050373),(298,14227767348),(299,4612163453320042217538),(300,12550823988),(301,12013690932),(304,7896161295394677637173),(305,837769598262722613),(306,46732801024005),(307,32040260885476761086902276),(309,31435871654544505531842596),(313,633901773084934052332917293216),(314,120411020501140),(315,138552827437180),(316,65289853238766847010840636),(317,139650191564853),(318,846774597487591476),(319,631415616694129672019758039197),(320,138548935098421),(321,68177841807427),(322,20605184110272661353157096541172285468),(324,68177841971287),(325,1121520016971964612),(326,9408956492909435781240),(327,9408884439713444389047),(329,140204444491995),(330,1148557009912316066),(331,56631627538511),(332,70125999554385140944257157),(333,9445881521099935301838),(334,16644489269),(335,69521425950597087592112275),(336,38085258954455229361668140),(338,77078319285472674971369662),(339,571993588077164205907767476360),(340,71939609689777462985670839),(341,1031441426146369683),(342,70126147164364874680680500),(343,262470492258846274375459053572),(344,2028451431934945550567630908325894),(345,563005484463366204),(346,70126147159862928817594504),(347,9408911461311812714686),(348,574473397533583595475165216821),(349,1031444175261311109),(350,4685950429614880497685),(353,1819512527667970077),(355,6375833623),(356,38388007003776739491463197),(360,222109872504892),(364,69827377463343),(365,4612231009512804917256),(366,66527366520839),(367,15638257893),(368,15638241481),(369,15638257865),(370,139100905775156),(371,70125999554384591188443332),(372,1044961022799544372),(374,218257957601300),(376,631425893080150267528134336694),(377,14631420108),(378,9445746394417134280849),(385,1044962122311188663),(386,80273342496888),(390,892973),(392,4612122919824219717692),(394,468430992873848879),(397,1121513419298119876),(398,2535600813381837659193619037437956),(400,138552828133500),(402,1153061707776221399),(403,534854479835249140576971563142),(404,950348591616016516),(405,563009333156831302),(407,1139477233024032821),(411,247613700187312731283102154756),(413,3689731660297085034516),(414,36573806527532011868184583),(415,11953940561512800755716),(416,11953940565911115702276),(418,138546787033117),(419,76170886956406664758100101),(421,74961333875435937769693304),(422,968391031631618181),(425,8302034751047588880529),(426,1062976521022226596),(427,954875284611965060),(428,129757876101284),(429,9334953287748799856712),(434,1315106069726666773),(439,12027664488512367419398),(440,4161183789),(441,626467786025566779577470304413),(442,69219268282666969377185813),(443,68725986926652),(444,20771337627079354275789099880530952236),(447,6510272589),(449,9408979010905961848994),(450,70126220946838673564442760),(452,2150183033198864486649485104529412),(453,117108525670534),(454,7969952822025367298181),(456,1008924524165496928),(460,15033368672),(464,2535563675180585238743786606411820),(465,69521204589672051367919750),(466,15033172020),(467,127008962683013),(468,9371900821843076358173),(469,631417127851404190306225881140),(470,1121518367436087458),(471,563007134804647989),(472,65289853518007069492551733),(473,65289927318490863066996837),(474,75263602232841537061961848),(475,8449581680389965193363),(480,12839492374438441811996),(481,126457259958377),(482,544994385696727110),(484,15053020595190753755202),(486,139654620708924),(488,463918595878494268),(489,127008962560183),(490,633901773084821443643219550261),(491,2854839792710243559221424436701336786038718517),(492,495453139857178701),(493,631418941572179510276503748808),(495,65289853518030709730623540),(497,10810246937490305335305),(499,11953981098307493601284),(501,3911164660521278021652),(502,454914145067278348),(503,65289853396422524272672821),(504,2190757759855823119718147621781548),(505,69521536649081426923864264),(507,1148557008301703330),(508,1139538264443338925),(509,9335178530957926088861),(511,9408979012556839903379),(513,4686036002956273795125),(515,486445939730014279),(516,32038969469257717953642500),(518,262463237560077302502405488644),(519,9371986446866886279369),(522,9408979014756534509728),(523,7637744768020833730696),(524,118209782145156),(526,109958344278113),(527,1144031967324389497),(528,1135044003818602549),(529,9408979014206778261590),(534,53332018831433),(537,896273506693128265),(538,32039854985043497655451701),(540,42373706403036042890902406528196321333),(544,8449622215536330580174),(559,1071983716048068679),(565,1139547610493493464),(566,574472188349523076264823423111),(573,1139534965237276850),(574,56631627259949),(581,68725987008597),(582,572013784035155990),(583,1013427027905683604),(588,16711991398),(593,2150158270771006149771421127090180),(610,4706086069875033751546278366691380),(611,1148557008301678808),(613,139103723774005),(615,1040401),(620,2515281263158786803703400460992540),(627,1139547610023633044),(652,8560329705973458854023),(655,85771907293237),(687,40135731363845),(688,37782769240634789804351524),(689,262463237744553761984366157830),(692,20605184110272963916698432820180697116),(706,15436906723),(708,1139537163924217958),(709,140200551833772),(714,1139533865389334624),(720,9445881502405955821775),(733,55531981676597),(735,69218862224589580804358277),(736,619042261483807790925434208406),(747,68725651185684),(765,1148541614467752098),(770,572013784102264905),(772,414377898989232148),(774,1031443076219117701),(775,122604070166590),(784,68726255427661),(785,14352138904777051815980),(786,12028209428465325760518),(789,1013428127953821748),(791,130307430383788),(792,138554371571884),(801,972894631326482580),(807,9408875425917187055816),(808,131407076245678),(813,68725987065947),(849,1017933926738911415),(850,572014333656694832),(853,3984965149811403816965),(855,4686017986905208365093),(868,69823399142073764716929186),(893,1751936540138848260),(896,1787965337157812228),(897,1237012),(898,1751958533056086060),(899,1823994134176776196),(901,3557064723),(904,3252489),(905,3318025),(908,3318029),(910,1153060607123234868),(911,7859209280796557885492),(913,468430992672219143),(914,3318043),(917,3252517),(919,3350821),(921,3252519),(924,1769972931565568044),(925,14352044320389790793794),(926,1783483730447679532),(928,1819512527466643500),(929,1842030525603495980),(930,12839492374438441771036),(931,69825498669085),(932,8560320643241886785589),(936,3318085),(937,1148541614467752086),(939,3252551),(940,3318087),(942,14942340130748496445506),(943,1040457421494190213),(944,14610298737421724516418),(945,3318109),(946,125908511531209),(948,1031448024424554697),(949,2150173130585465956269840052797468),(959,3285357),(961,495453140394188877),(962,860291444220592181),(963,2515281262251981731508037960089628),(965,1148536116775346377),(966,8560329705974398378119),(968,68725651185693),(969,14942159966418610733060),(970,67625804152854),(974,37782953658532082641051652),(981,1013431976379195590),(982,702644564997996597),(986,68725181620297),(998,9445872500154369122452),(1003,544992186539229222),(1006,65289853518007069492412469),(1011,54429382639636),(1014,9371990951566763475142),(1015,46733271146501),(1017,21441953300487),(1020,623986465190412861443297583190),(1021,38388006954238243437871170),(1024,69825901404230),(1027,4612154448319676489748),(1028,887277853048873020),(1032,77380586976267456502857781),(1036,562996686692261908),(1044,38387232150447051724275748),(1050,563016480653590596),(1058,57181517684783),(1063,2150098844208105591415719610859524),(1076,1117012568181407864),(1078,140754603188397),(1082,1135033558257049705),(1083,138553766772803),(1084,1040444),(1086,8523259933),(1087,54981420294173),(1088,468426593351049284),(1096,14942340133497879494722),(1138,1148557008301646014),(1153,126456051998825),(1155,5704687638),(1160,1031442526463230085),(1169,4899127313),(1173,140754603188460),(1174,1787969188669866002),(1175,69827377725500),(1178,1148557008301645986),(1179,140204713124076),(1183,1139535514053419196),(1184,1148557009912398040),(1186,1153058409375506633),(1187,1769950940997263366),(1189,563007134804353069),(1190,1040457422434017446),(1194,7933005284632488460420),(1199,140204712927420),(1201,972894631259349140),(1203,69825297104947),(1204,262470492037476332793191841836),(1205,37782842978067640652152880),(1206,1153061709319749794),(1207,1010278759624158793230117781533),(1209,1024045),(1211,7969952819276588228755),(1213,1148522920622260386),(1217,67623522172948),(1218,1040471),(1220,1040445326731427912),(1221,16711745608),(1225,29140346839060),(1227,69827377725493),(1228,491537),(1229,9408852906269715611783),(1230,8560320698775009566884),(1233,6510329929),(1234,68725651447861),(1235,1144039661892329542),(1237,1040432),(1245,544994935452770372),(1248,9335097462319832735945),(1250,1139534964633067667),(1251,1139514621251829917),(1252,13825794191),(1255,963856087936049173),(1257,1026930678417760325),(1263,15503581351),(1264,68725987065941),(1266,125356540403821),(1267,68723033915421),(1268,6510313545),(1270,8389042224),(1271,3911007015839400648708),(1272,8389001245),(1274,8389115957),(1275,8523849815),(1277,1237000),(1279,109963377385566),(1280,136903627808916),(1281,218257487486980),(1283,8302034751047790207121),(1285,6510207049),(1289,69825498636368),(1293,70126147164337935236169813),(1294,1026930674592751688),(1302,113262516625542),(1303,68725986992181),(1304,213862125658156),(1305,468427692459999300),(1307,127007016149064),(1308,15053106172381041975362),(1309,4612172464368527114300),(1311,56631359103049),(1313,50583239688245),(1314,454914145604149301),(1318,8523620425),(1319,515045322516465967765447049350),(1320,12819284141),(1327,53332622876701),(1331,8389492795),(1334,563000534983155732),(1335,100616454447133),(1336,8389042193),(1337,68725986730013),(1342,1564732),(1343,16913473660),(1344,117112082825237),(1345,68727664902197),(1347,1126024165952250003),(1349,69825901289545),(1351,633902378358955601204949336086),(1352,100066027806741),(1353,57179504164881),(1357,1044962122512515238),(1361,631419243840446821342454792354),(1362,557139214337006793945374130249),(1365,972895730301067411),(1366,614085362838499057492575682680),(1368,69825901404198),(1372,9445746394416463552672),(1374,68727664844860),(1380,1035944471051493460),(1381,8560320698771720708229),(1382,57179504148497),(1383,53332622827593),(1384,9408852906269715513494),(1385,4058752127208035786790),(1387,70126220964835477874401430),(1394,53332153065545),(1395,138550680191037),(1396,507921),(1399,125356540371049),(1401,125357748330601),(1402,1026930678418055273),(1404,1026937271394050132),(1408,123709488275652),(1415,382843355748802580),(1419,15053020599039849799746),(1420,572013784035156041),(1427,6510305365),(1429,696339),(1434,69825968529475),(1439,6510313549),(1440,1787969188669833220),(1441,8389484597),(1443,1463724857429893124),(1445,9371914363979785339006),(1447,68725986992208),(1448,16912310332),(1451,2515281262251981731506388558430236),(1453,118211795820692),(1460,1040453574143418569),(1467,123314344747336099095494722),(1473,486445941273698372),(1475,20605184100368234123130393486312914948),(1477,17046528094),(1479,9298203974172413665476),(1481,68725584339004),(1483,8781695141208057897161),(1484,468430992873545735),(1485,118211795779732),(1496,491579),(1497,1024059),(1499,4612172462718655832137),(1502,1040449725718405270),(1505,454892702778163205),(1506,393263),(1507,16912310325),(1509,8043748802220925706402),(1510,8302034751047320445073),(1511,8523218991),(1514,7969961829224622252167),(1515,999917329072046230),(1521,8523620444),(1523,122408425186410819356295234),(1530,999917328870326343),(1536,9371959419221404950654),(1540,31435871780660139847598089),(1541,1148557009174143198),(1542,626461136084909589234153734276),(1550,69827377815614),(1551,8191327264457543311495),(1560,5839069191),(1562,4612154448320548937801),(1565,1067478469435760772),(1566,807168341448901064183173947460),(1571,6510215247),(1574,1139547061006106812),(1576,572023680042573869),(1577,122608969900183),(1579,572013783833829449),(1585,563007134804508725),(1586,68726255484981),(1591,6510313559),(1592,6510313489),(1595,56631426146377),(1596,69825901371454),(1602,1139548160047677613),(1604,6510272592),(1611,97314161918056),(1617,123709488275604),(1621,68725987041367),(1622,68725986926665),(1625,5704802357),(1626,1126026915805282482),(1627,118761551708293),(1628,3557007382),(1629,972894630990553221),(1630,66526963638339),(1631,14227628085),(1632,9408884439714182586569),(1633,69825498636355),(1634,5839044627),(1641,972895731106570390),(1645,68723033915428),(1648,130307430326444),(1656,968391031967555785),(1657,118211795853513),(1664,1031448024021803156),(1665,118761551274131),(1666,4058752127208774099017),(1670,468422194901835797),(1675,138554371571901),(1677,109959686447171),(1678,900776556631875651),(1679,122604070223934),(1687,140204713017569),(1689,9408979015306290380975),(1691,468430992873914404),(1693,16040190086),(1695,161631296610313),(1700,10847153946333888954374),(1708,6308946002),(1712,16040902799),(1714,119989097659022580941733892),(1716,463918595878494230),(1717,468429893161033796),(1719,8389115933),(1726,1139548151658323985),(1727,1071983720276877513),(1728,70126147164364328548991125),(1732,1031441426750709908),(1734,14905541226990418763829),(1738,170158797759864815615706548080821821030404),(1739,15906668685),(1740,6510256205),(1744,217710416330801),(1747,6510272585),(1751,68726389776420),(1755,123709488275589),(1760,1040455223679312073),(1761,69826371084375),(1762,745559),(1767,124808865546388),(1768,712712),(1769,6510329933),(1773,12876304794493026664514),(1776,2039915),(1778,9224371956382669381779),(1779,21763099804354644795244548),(1780,3910970977696532979718),(1784,999917878961954963),(1787,116558701961237),(1788,572024230133956687),(1789,712724),(1791,1148554809748234455),(1792,8560329705974398238855),(1796,77078245444448234050519202),(1799,55528894341140),(1802,37782953658532082238308398),(1806,6375858196),(1808,5839167541),(1814,1450046),(1815,46733808074805),(1820,68723637919792),(1821,1842030525804879918),(1826,68726725238869),(1829,33551491928950896100589612),(1831,69827377856572),(1834,1026943868463816800),(1835,32946955232168386186657838),(1837,454910297112125460),(1838,68723436593188),(1841,8523849781),(1846,262472608100405034161413668908),(1847,3837377684776531107913),(1848,8523726907),(1849,8523368657785120546951),(1850,1013427027637207188),(1851,486445391383535689),(1853,68726725271643),(1855,1842020080779714564),(1857,60480119504941),(1859,13429788191944442880044),(1861,217710416355372),(1863,76473782489586229948162196),(1867,140754468765915),(1869,37782916828106975730901013),(1870,1476534279),(1876,68726725247029),(1877,1819512527668027438),(1878,10847153946334090280966),(1882,9371990951566763212966),(1887,46734143561745),(1891,1139548160047554717),(1899,3557138452),(1905,1819524076835520565),(1909,1013428127752904905),(1910,10773348928149528936452),(1911,468425493705203782),(1915,963886878959501365),(1917,6510329935),(1919,9150598490336890331256),(1922,262465051428462600009879175172),(1925,463924093772226582),(1926,66526292648009),(1927,563007134938996804),(1929,59380607868976),(1931,1144050653183541335),(1934,1148554809748234456),(1937,1148557008704381135),(1941,68726724927508),(1945,262470492369526738817313333252),(1951,9298226469626132537492),(1955,9224371949235441213587),(1956,69825901322327),(1961,8523669598),(1965,495453140528324615),(1972,4161183773),(1975,1117018059967373385),(1980,8560329707621518287023),(1982,8781695141206782714022),(1987,633902378470208070085325897885),(1991,1153060609606852813),(1997,77380587431177754084917405),(1999,222108462858293),(2000,9408884439714383716527),(2001,9335083938325132976273),(2005,4899110929),(2007,8523669591),(2009,74961813071883310419484692),(2010,495453137709432877),(2014,1787969188669833225),(2018,1819524075560075308),(2019,76472970724752899894952093),(2032,262472608100405034158728986628),(2034,222109872504885),(2044,77078356093389128183595165),(2045,38387305779774816394461188),(2048,70125999545369695016329352),(2054,1031444175731146949),(2055,1121518367436087494),(2062,6510190621),(2076,53331481927709),(2078,9408884439714182652111),(2079,9408884439712303341743),(2083,7932987261437885997188),(2086,180229),(2089,1842008535035191302),(2093,486445941138726917),(2094,1144024264971591785),(2095,109963377582185),(2107,139102583947446),(2110,2190757759855712394223207185858604),(2111,1139533859148005463),(2116,32040039515539578343227412),(2123,2211045119104011747347490360803356),(2125,1148557009174143191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a411e863f0cc9 0x61c393873b0e0a 0xec795827103f2 0x32cc15987b501d2) (w 0xb3c3f782cf1726 0x24e1e180931686 0x1f043cf81650829 0x239417b8f6915d2)) (q (w 0x82600188951146 0x392c105c36b0b65 0x7e43ce86710562 0x3cac13682710a0e) (w 0x3a401d89a51c5e 0x2e4c1d788670fde 0x82444d83c3059e 0x2392049c03f0126))) (q (q (w 0x30c431420994fa 0xac2159c2090563 0xace15982bf12be 0xacc177c0c301ed) (w 0xace049803f0786 0x2d4046809905e5 0x1114179405180a2 0x27ba028c0510896)) (q (w 0x49408f824300de 0x1cf204cc3130632 0x90c05ac9ef125a 0xc645d980e705fa) (w 0x2d4459580990626 0xd86061884d0d4e 0x494091810b03cd 0x35220f3cb2b1f7a)))) (q (q (q (w 0x79c18f80070646 0x30c42d41e78e66 0x3a2c0f38740863f 0x79c39e432385fa) (w 0xc8c18b823d0e82 0xb1416983c3063e 0x24c1b0800303aa 0x30c42841e78566)) (q (w 0x24e04981e70567 0x7bc06c80e50169 0x2d604c82f905fa 0x22d443588af1126) (w 0x1e820f3c3130412 0x105417b816515d2 0xb3445a87c311ca 0x24c12a81e7059e))) (q (q (w 0x31dc70a41e7807e 0x19ac337845d1506 0xd8c10e83d105f2 0x2a0c32b8d04843b) (w 0x874335866f1c72 0x3bda10ec8b507a2 0x87434284cd0136 0x21ac1e189990f42)) (q (w 0x26e44988ad114e 0xafc167895f1169 0x79c01f82550136 0x6bc795403f8126) (w 0x1eec57388188127 0x1a640868a8e8137 0x1404356907c835f 0x18cc74141e789e2))))) (q (q (q (q (w 0xc8e2158c46843b 0x8dc1b0c1170631 0x1d747cf82fd05f2 0x2c9c6598d990646) (w 0x379c11d873c846f 0x8ee595810b1406 0x3b5c01d8cb304ca 0xdae092811f01d2)) (q (w 0xf461c7839381d2 0xcfa20ac48903aa 0x141c0fc858d168e 0x3cac3f78271161e) (w 0x7e607482cf134a 0x1ca19fc415007d 0x9c408f80230216 0x1241354415824a))) (q (q (w 0x28c09181871a7e 0x36407287071406 0x1c443958733082a 0x85c17c8e8b0e82) (w 0xc644cc824304d7 0x176401f838f0626 0x1056457886b115a 0xdbc21fc7e71a91)) (q (w 0x27bc39987570046 0x10fa222c10b1d16 0x1cf4011836f0e66 0x3e7c11e8de70eb2) (w 0x42c222831715d2 0xb2c092811f020e 0x10fe2ec83230582 0x58c0ad85210251)))) (q (q (q (w 0x1c1c08581230086 0x5720b1cf9f0e4a 0xfc42aa815d89b6 0xb740218e870cce) (w 0x314380877d0246 0xbf47458a3113de 0x58c2ec82f7061e 0xb0421f80d901ca)) (q (w 0x1a9c34c84150596 0x7d4244803f071e 0x316457886b115a 0x7bc0b1c99904d5) (w 0x22d416789f513da 0x21ac457838f018a 0x22a401f88ad0bb2 0x3a7438040c5867e))) (q (q (w 0xc3e745826b13de 0x19c4725820b1c29 0x3cac42784f90a1a 0x37dc3c889e700ae) (w 0x8e412181710f86 0x7c1898319042e 0x22bc60f8df102f6 0x26643d084b910d6)) (q (w 0x82445a88530bb2 0xfc45680c50a8a 0x3ac45a4171867e 0xcfc01f8171059e) (w 0x22fc11b40c5818a 0x2445c800902e3 0x16540fc88d28413 0xc45f83d08417)))))) (q (q (q (q (q (w 0x7e4190433f807e 0xcfe062833e87a3 0xd2108c6290421 0xf866448c6f07c2) (w 0x22a445388af115a 0x3a2a20ac0c5067e 0x3c12120c3130482 0x37ec6e8904d01b2)) (q (w 0x22bc0d7836d021a 0x6be1c786ed10d6 0x413418980d9061d 0x4346fd81ef13da) (w 0x21ac457838f059e 0x22b445381af116a 0x1054062833f007e 0x31619f88ad0bb2))) (q (q (w 0xc4c18c812b0469 0x8bc116412b909a 0x3e8c10881eb0456 0x1a64170818f039e) (w 0xdbc6a441af80fe 0x2164115c57f05ba 0xb0c15187bb035e 0xc5c11c823d022e)) (q (w 0x1d5c09582bf00f6 0x1e6c3ae87610e6a 0x35f46cc8b270646 0x7541c7884d10ae) (w 0x157203dc6990012 0x5cc5488a5f2112 0x4ae00481d50f76 0x31401f80c300f5)))) (q (q (q (w 0x1ee06282b1002a 0xd1c13e825b02f5 0x3654170818f0082 0x36c073831d10b2) (w 0x1c415f807f01aa 0x31c420083110f36 0x53c5a789e11b32 0x7541c7884d10ae)) (q (w 0x1ec06186a70012 0x31418f80c5007e 0x1ee19c8d6a80e3 0x1c407b80c50185) (w 0xfc06182f080e3 0x13d435683f081b7 0x3c4c0df866681cf 0x19fc06e40f79c8a))) (q (q (w 0x3762d785a9065a 0x1854331863901ed 0xb1412380e701ba 0x6e43cd82bf05a6) (w 0xb840618111109a 0x2a4404d40dd831e 0x30c42d80dd0137 0xac400481d50a8a)) (q (w 0x39e5e681b881bb 0x392c2d9804f0b69 0x391453380e705a6 0x26c4f286210afe) (w 0x240ea885b10b2 0xac406e80c310ee 0x36c01f84b90a8a 0x31417780c500e2))))) (q (q (q (q (w 0xfc0618902807f 0x1404065403f818a 0xc6412680c112d2 0xfc0628254809f) (w 0xd66e98034807f 0x17242e583871a75 0x68c0b840719392 0x75411b409b8e92)) (q (w 0x1a0405d40c58912 0x160c1fc858b00b2 0x49c16f8a9b1f42 0x31404188d28177) (w 0xfc00a82df0176 0x1dbc7de809e8197 0x116c22c851509b2 0xccc72d807b08f2))) (q (q (w 0x225c46485bb075e 0x2bcc5378cb3018a 0x75401f81270196 0x1ee11f80e90912) (w 0x17443788bf0149 0x22e2062ca2f0346 0x1ec06288971e1a 0x20c21c407b807e)) (q (w 0x10e2062c2df20be 0x3145798859075e 0x31603d803f002a 0x1032065c0830641) (w 0x49408f8ed700d6 0x222c06dc0e91656 0xd742f28083043e 0x20e09382df1536)))) (q (q (q (w 0x2ec04181f91145 0x3140ea803f002a 0x2b41eb40838006 0x594045824b05e6) (w 0x1f243d38f871f36 0x34cc183897b0336 0x1a64472909b1e46 0x22e2a280150dda)) (q (w 0x32cc46f80ed01b5 0xb3c3f780da815b 0xc0ea808b015a 0x3a47d58a6f1966) (w 0xfc093808315e6 0x47a045c07b018a 0x383c056c1250476 0xec045889901da))) (q (q (w 0x7540418cb301d2 0x131c06540838006 0x4c0058135099a 0x2a6c2e481570c8a) (w 0x49c342858305be 0x1bb4408408b807e 0x22ec1d783330642 0x20c44a85e50116)) (q (w 0x1ee03d8003018a 0x27140bd81910ebd 0xfe417981eb08ce 0x65c2c182e31382) (w 0xa72041c94d13be 0x81c148408b8d0a 0x19fc0748703018b 0xb8c04581270606))))))) (q (q (q (q (q (q (w 0x32e01f807b06f6 0x82c01f82e30135 0x26e065807b071e 0x395451781a30379) (w 0x26e065809b0412 0xa6423482310651 0x37041bd808115a2 0x72c4b640818972)) (q (w 0x160c1e886ed1382 0xb8c0408003071e 0x2b2065c015007e 0x3b400188bf10de) (w 0x32c45d803b1c1e 0xb8c040838f01d2 0xc00a803f00f6 0xb8c040407b8136))) (q (q (w 0x1ec061823e8103 0x160c66080828137 0x109404a408385c6 0x365c330866300e2) (w 0x33043198c4d0c2a 0xb941718685172e 0x3f82038c08300fe 0x18542ad8b2b20b6)) (q (w 0x13bc2588c4d0a36 0x4941f58105008a 0x12240ea8685023e 0x313204ac857109a) (w 0x9f40bf85910c2a 0x19f42be809501aa 0x20c42c80710cfe 0x35f4095879b05ca)))) (q (q (q (w 0x30c42b800f1b32 0x1ec00a86850d32 0xac401f809b06f6 0x63c50d400f80f6) (w 0x39ec0a340718b06 0x10ac21889e10742 0x2bbc4f288590aba 0x215c0a7897300e2)) (q (w 0x30c35381d5109a 0xfc007809b05c6 0x582007c48900f6 0x3c03d83210186) (w 0x30c245885480e3 0xe94038800f00f6 0x24d4158400f80f6 0x1c600a807b001e))) (q (q (w 0x73c18582510141 0x77c101869f08ce 0xd5c01982bb03b6 0x16ac81e83f50c62) (w 0x1416f818f0b52 0x24d404085450b06 0x5401f807b001e 0xf8c04f873a800b)) (q (w 0x201c01481850e4e 0x141c51d82d30ac2 0x279442c8e45176e 0x75442689d310a2) (w 0x2040618af30006 0xfc007807b000a 0x30a002c071002a 0x16002801b00f6))))) (q (q (q (q (w 0xfc00a80bb10a5 0x117a007c005116a 0x1e0c7778e6f0c66 0x3ef42c6870a8053) (w 0x102c3b7839d0cc2 0x2d5c28b8881080a 0x29bc4d184d50052 0x22bc01f812713d2)) (q (w 0x10dc57c88ab10d6 0x214c00288a91126 0x4ea038c005001e 0x198433184250472) (w 0x274626807f0c2a 0x271c3d08419022a 0x18cc3e18d7d018a 0x40fc2e68a6f0cfe))) (q (q (w 0x1a14093828f0606 0x22d434c88a9002a 0xdec171800f15f2 0x214c002803f00e2) (w 0x140408b400f800a 0xc6417c84d50a56 0x10dc18989a30aba 0xbf4191804e80e3)) (q (w 0x2be42be831305f2 0xdec4a683031156 0x49c038889305c6 0x1443588af007e) (w 0x1a1400782cf053a 0xcba007c0051152 0x1400788a70b62 0x185c1b2404f807e)))) (q (q (q (w 0x1d0c5338e5d00ae 0x28e40f7823d0e5e 0x13c19082cf0632 0x21ac457800f114e) (w 0xf22007c0051152 0x134c3a1842f0852 0x1854179823d0cc2 0xb0406f8f9b062e)) (q (w 0x3da418981ed0f86 0xc1c4bd863315f2 0x2ec4498d3305ee 0x3ac2a288e52136) (w 0x1bb41978f23114e 0x22bc01f85b1002a 0x13e002800f10d6 0x1ee16780b50625))) (q (q (w 0x22bc00a80811126 0x22d401f800f10d6 0x336a007c005009e 0x73c248817f0ce6) (w 0x379c11c82e30092 0x36418c889300ce 0x37ec03d8dd1209a 0x266443588af021a)) (q (w 0x22d401f8127059e 0x1400788a7009e 0x214c061800510a6 0xfd468b4005800a) (w 0x16c0e58578801f 0xfe37684c71572 0x95a027c501167d 0x364204408186fe)))))) (q (q (q (q (q (w 0x414374811f05ee 0xd743308bd70c66 0x1bc0358eef07d2 0x20e00284610282) (w 0x15fc186877f1d0d 0x145c63b80a70ee2 0x146c26a808316ae 0x10dc4f481f51346)) (q (w 0x215c0ea885b10a2 0x2134244800508de 0x20e34c86a70786 0xf6204ac21d0dd1) (w 0x38743748b870c66 0x135434c86a705ee 0x10cc3b0409b8a36 0x27e0828a030962))) (q (q (w 0xab40e7805f17ad 0x169405c835d0b32 0x3bc7778ce10b3e 0x35409e8b871736) (w 0x1ba4528809f023e 0x313430a86610c66 0xc4c18b82bf0472 0x11bc3428a0b0136)) (q (w 0x75434c86a7109a 0x1ac03384d50912 0x268c28d814100de 0x215c21b800508c2) (w 0x215c428805f93d2 0x2f5a041c0830786 0x2861ae839513f6 0x1d603a807902f5)))) (q (q (q (w 0x79a053c84d00f5 0x218c0388bb302da 0x1074426885b0106 0x21441e1843713d2) (w 0x6b4254408390ae 0x542308cf3044a 0x1f40b440c5896a 0x218c19180cb9766)) (q (w 0x314426848903aa 0x1e2c19282f307ba 0x33cc17940db800a 0x1be406d885681bb) (w 0x20c0028685018a 0x10645fa8eee8107 0x11bc09c80f916ae 0x36e24481d508c2))) (q (q (w 0x27c7cf8793023d 0x504035806f0136 0x268c4f4843709aa 0xc8c0028461197a) (w 0x22647638e0881bf 0xfa433089bb0c66 0x157426a8b5707ca 0x1a64353846f0ab6)) (q (w 0x39e00287c110ce 0x3b5c189826b0631 0x4ea07bc1d5087e 0x1d420c8615192e) (w 0x192c01784b107f6 0x1a6400a84610836 0x8a405841158c66 0xbcc3288075011a))))) (q (q (q (q (w 0x2c66b08115053e 0xc5c44c82c10145 0x7b41758c850626 0x1a643748e0905ee) (w 0x75443381f50f82 0x8a40a1412b8912 0x4b4276865100ea 0x4ac6b080b1022a)) (q (w 0x109407b80d901ca 0x1e7c0fa87c101ce 0xc8c06f889b10ce 0x30c24481d508c2) (w 0x1a640028d7d002a 0x3aac42740e78786 0x42c083806f0e0e 0x45676b811f024a))) (q (q (w 0x3e7a073c0e70105 0x1c1c095c2431d16 0xfa406c86671f7a 0x27c1a28b57023e) (w 0x12240ea832300f6 0x27a44d184d5197a 0x10dc0a0806f00d6 0x14230846f013f)) (q (w 0x7bc0b1896a827b 0x1f4167804f13ea 0x226c43388a30646 0x30c24481d5027a) (w 0x39e1e1808301ce 0x1a0c2bf824f03ed 0x1e1c80685851132 0x219c07b80e11502)))) (q (q (q (w 0x11bc4d1842b1136 0x152c24481d508c2 0x146c2ac855b0a92 0x3de00286990d4e) (w 0x45609281790229 0x156c21e80f70185 0x5a207bc3c30a36 0x32c451413d9766)) (q (w 0x374c4d1842b10ce 0x39c07b851b0ab6 0x32e041848903aa 0x3b5c08f81070819) (w 0xbdc04a8e8a81cf 0x3647de87071f3e 0x504035806f01ce 0x1ba204ac00508c2))) (q (q (w 0x3e7c26982f70162 0x1ac7de87070ec2 0x3945cd832d0736 0x4543d280d501b2) (w 0x10ec21784290142 0x225c1e18095084a 0x30c0fa87c70d32 0x12240ea88cb10e6)) (q (w 0x1ec06140b1800a 0x754058811591a6 0x225c43980830912 0x1bc07340b18196) (w 0x50e08f81250216 0x1b54124809702f5 0x24ac1fd87a507fe 0xfd41a88acd0b0a)))))))) (q (q (q (q (q (q (q (w 0x50c540832d201a 0x30c1c181f50f8e 0x5400284610d32 0x894439848903aa) (w 0x2c408a85490a96 0x7540658873112e 0x20e1e184890106 0x1a1437c832501b9)) (q (w 0x1404180c50f16 0xf616a803c8107 0x302c5e380a710c5 0x11841ed87ab0836) (w 0x214400280830966 0x248c50387b0812f 0x9e43d340a78502 0x2c650380f90c1a))) (q (q (w 0xc4c65c87bd0169 0xb3c49180b1059e 0x2f1c08284b3014e 0x266405887c0814f) (w 0x29c45182cf1972 0x25c20c81050966 0x302c20887530786 0x11841ed87ab0836)) (q (w 0x25e04180050966 0x1eac04b871f1945 0x118404184b31336 0x1eea04bc015000a) (w 0x36425140a794e6 0x1f41918123009e 0x16fa058c55f023e 0x6404140b58322)))) (q (q (q (w 0x17ea04bc005012e 0x3cc5cd40cb802a 0xe1c519817b065a 0x118420c84b106ba) (w 0xe1c12f817a81bb 0x49c20c84b10522 0xadc14384b081e7 0xbca08ac6450702)) (q (w 0x30ec3168b9b1bca 0xc4c0bd82bf189a 0x12c417b897b070e 0x1184342841901e6) (w 0x25c05d869916d2 0x293a0a3c015000a 0x313467081db0496 0x37c3cf8227028a))) (q (q (w 0xcc179844f09da 0x3e45cd8351006e 0x2ec24481d516d2 0x2c34c8d7d012e) (w 0x14230808b028e 0x1f0201bc0150d0a 0x2da4537803701be 0x22c24481d5024e)) (q (w 0x3d1a01bc005012e 0xe1c1fd817b0c5a 0x3cc258830912f6 0x5434c84610832) (w 0x1d847de839a81bf 0x364214842f0142 0xbcc2698143012a 0x3e45cd832d06a2))))) (q (q (q (q (w 0x21cc53787c701be 0x2da434c8037112e 0x12240ea8097024e 0x228a01bc0050116) (w 0x11bc01b88d3013e 0x1404b8b6908c2 0x21dc0388a1c806f 0x3cc34583a71506)) (q (w 0x27d416782f7054a 0x75404b8b6908c2 0x22c35380050912 0x256439807a80e3) (w 0x25c5b48071112e 0x1c6002848903aa 0xda04fc2850ab9 0x25c2308071022a))) (q (q (w 0x106201bc08b000a 0xdc00287531b6e 0x97c2e040378116 0x1e342e4817b0dba) (w 0xe9c2c1841901e6 0x49c01b85d115e6 0x25c5b484610116 0x214402f8037800a)) (q (w 0x1404b8b6910ae 0x218c027813c80bf 0x27a44d184d50646 0x215c20e8851109a) (w 0x17c002809716d2 0x266c1ef87aa809f 0x17e00a84610966 0x96c0bd81971c01)))) (q (q (q (w 0x16ac806869f196a 0xe9c0c78583207a 0x17c02785d115e6 0x25c5b480370186) (w 0x2f2a01bc00508c2 0x32ec13f895512ee 0x2442027c015096a 0x268c42b405f81f2)) (q (w 0x1c601b85450a36 0xaa455186d510d9 0x1274148867f04ba 0x22e00a83830936) (w 0xe2c20c83ef0521 0x22c2408cb71ce6 0xe0c04181270176 0xdc2a2800508c2))) (q (q (w 0x234a04bc015071e 0x1514038809702de 0x30c0384097806e 0xda04bc09700e3) (w 0xdc2a2809502de 0x1c424481d5012e 0xc4c17e8e6c80e3 0x1f41678bb303de)) (q (w 0x2ec093808a80fb 0x214403e88a301ee 0x219c01b851b0ab6 0x22e00a8071113a) (w 0x49c82380910369 0x3dc1c1847f196e 0x156c428807d1146 0xdc002851b08c2)))))) (q (q (q (q (q (w 0x22c038889d10ce 0x2ef4041407d802a 0x121c06a811f020a 0xbcc1a184b50a8a) (w 0x1401b854b0a92 0x120419387ac8117 0x2ef41dc8231001a 0xd0c25a846106f6)) (q (w 0x22c03e4091802a 0x118467880710566 0x152c2a482f3000a 0xb8c048407d806e) (w 0x152c2a482f30106 0x1514038807d112e 0x12d41d58005006e 0x1514038807d112e))) (q (q (w 0x62a01bc005006e 0x1c62ad8427072e 0x32cc01b88f50149 0x14b45c5807080fb) (w 0x494037806b00fa 0x1c601b80e9085a 0x22bc01b81a5116d 0x692038c07110d6)) (q (w 0xdc452889d10ce 0x1d6461e407180e2 0x8f4176873c80fb 0x2fc443831706e2) (w 0x156a041c0e90262 0x10dc041890702b2 0x3e3c73b88588107 0x1a6442d8615044a)))) (q (q (q (w 0x7449b82950dd6 0x754041886110ca 0x23e2041c0150912 0x20e27e808314fe) (w 0x12240ea83230869 0xc62045c0bf110e 0x2c5c048c1171c76 0x2445bb40958856)) (q (w 0xbf404a855b0a56 0x13ec277808b05f2 0x2fc443848903aa 0x7463c885a8117) (w 0x22c041830110c2 0x68425e89408107 0x22c430885110ca 0x14a477d40838106))) (q (q (w 0x13ec27781d50292 0x22c2448083109a 0x22e33d86c28107 0xbca048c9a31141) (w 0x3e841b981eb0d46 0x542c1903d07f2 0x2861a58860812f 0x4e4353832316ad)) (q (w 0x296041888711da 0x2e6c488904717ad 0xefc77780db06ba 0x2e0c46e40bb802a) (w 0x1a9c05d40db91ce 0xa3406288a1110e 0x1f47cf40bb87ba 0x5aa03ec3bf086e))))) (q (q (q (q (w 0x80c005809d0276 0x2e6c747862f0066 0x191c07c89c707f6 0x1ba407986450202) (w 0x36c2d8807d05ee 0x23b42a984890176 0x2184146869908c2 0x2941ee83e507d2)) (q (w 0x22cc47d80c51142 0x7ea019c0150106 0xcc2e88f6f012e 0x23ec06288a110c2) (w 0x242019c0831166 0x135447d88b3018a 0x2282019c0830066 0x22cc0508033149a))) (q (q (w 0x2fc42940338106 0x20e041803300fb 0x24628d80bf13fd 0x98c0ef81e31f8d) (w 0xeec20982f308f6 0x2fc0d0837d0b0a 0x14c0488cf30eca 0xeb425b83b51a06)) (q (w 0x54019801d0106 0x156c163811e8067 0x1f440708437059a 0x21f447d80c51142) (w 0x2282029c8b30fa2 0x239c0fd85d3033a 0x1f4427f80528107 0x2fc0b940538066)))) (q (q (q (w 0x27605f87ba812f 0x25e019809700a5 0x1d941798585018d 0x3fc1d18cd319e6) (w 0x28623087ad0a3e 0x118425b8a01196e 0x14c00e8097014b 0xc8c1b040338066)) (q (w 0x221c47689f505f2 0x38c1aa4053859e 0x13c402940978b06 0x14e01988f90a02) (w 0x24600a80910759 0x25141a182250de9 0x80404880bb8342 0x24600a8553075a))) (q (q (w 0x27d429582f902d1 0x13f403e40c79346 0x29fc01980530122 0x2192019c0530066) (w 0x3e3c1124053817e 0x5434c82950dd6 0x118434c86eb033e 0xbe404a4091896e)) (q (w 0x256215843505fa 0x232206dc1191195 0x11ac01c40df82ce 0x3ce25b80e38326) (w 0x37c46a83910765 0x32dc04880f302ce 0x7406d8461096e 0x83a048c03300fa))))))) (q (q (q (q (q (q (w 0x14fc2a2900d1cc6 0x80419683990a86 0x5453f801d075a 0x16840ee829a81bf) (w 0xa4c2a2857100b6 0x398c45b80f38dde 0x7406f88a90976 0x246019809114fe)) (q (w 0xe206fc2eb0421 0x189c17940f78066 0x226475f87a681f3 0x1bc40cd898a81ff) (w 0x12ec23585d101fe 0x11ac17a81930342 0x24407b84bb0de2 0x12ec00e80f28123))) (q (q (w 0x3dc731805301e7 0x292048c09114fe 0xf52052c07d003a 0x2fc2e881930342) (w 0x12ec53f86f108d6 0x398c3ea40f78072 0xe407980f70a16 0x2460488033014a)) (q (w 0x36dc68181b510c1 0x234445984b308c2 0x3d4a052c0330122 0x12cc2308aad0a36) (w 0x32e06588fb1b6e 0x22cc05288e710c2 0x296048803311a2 0x15ca07bce6311f1)))) (q (q (q (w 0x8641f98eff0c1e 0x16c475f87af02ca 0x314c56b40ff9142 0x160c0458eb50fda) (w 0x3ecc093862705be 0x36343b1851508b2 0x9c18983dd057e 0xcc468851b0a86)) (q (w 0x1a9c36380e911da 0x24443088a10602 0x64456581ce8117 0x1e3475a83051ef2) (w 0x40609382df0b06 0x15cc17984251549 0x59410c816506a6 0x40446e8ebf0f5e))) (q (q (w 0x3fc473808b1be2 0x1b1c09c88a110c2 0xcc46880a50602 0x133c3d740ff8122) (w 0xc044688d1f0222 0x277c4e3893e822b 0x17341738b97004e 0xdec6e082e30192)) (q (w 0x454319863511ce 0x24401988d101fe 0x2241824027802a 0x1d40b2841700a2) (w 0x22605c80ce80a3 0x14405b808d05e5 0x2de03a81651dfe 0x134c07883d909b1))))) (q (q (q (q (w 0x1dc43a28089016e 0x90c11e81d90e7a 0x1ebc09889ab0472 0x239c0fd86351d7e) (w 0x3a409c888711da 0x12e445080a50d4e 0x24401988d1004e 0xbc71680508113)) (q (w 0x40a017c8690702 0x1d412282270016 0x2ca005c08d0796 0x89c14881c9145a) (w 0x2c009811304be 0x3bfc01783cb011a 0x30f2005c165024e 0x1ce43b887550e8a))) (q (q (w 0x3c4121823d03b2 0x23747b783331356 0x134c34d812d0202 0x1b1c44388ed0912) (w 0x22c2d888a10d4e 0x218407481310272 0x234401384b90112 0xbe04880a50066)) (q (w 0xbc0058ebf0f5d 0x224180808b10c2 0x234401384b91142 0x29423781390066) (w 0x2e04880f70122 0x228446e8f6f0335 0x122407584230dda 0x2344052800b11f6)))) (q (q (q (w 0x9e00a80910066 0x1bec017c10b023d 0xcd412981870e4e 0x38bc13682710c3e) (w 0x221c45081b11e56 0x1eba028c2cf01d2 0x23e4028811114e2 0x2c47d8545004e)) (q (w 0x24401988d1014a 0xb342a283cc8017 0x21f43e840278fa2 0x1202028c0910016) (w 0x541fb40758762 0x12cc03a87528113 0x23e428588b308c2 0x9c02888fb0112))) (q (q (w 0x2c3e8803311a2 0x1b24050400b8122 0x12d45ad847f196e 0xd02019c01508c2) (w 0x2ab44304051805a 0x14fc2a1844080eb 0x118402f80748113 0x2c4f440758966)) (q (w 0x23444f488a08117 0x4fc47c408d8016 0x2c43e88fb018a 0x1824459409181c2) (w 0x2c16680e10122 0x28663288dc8123 0x36642ae8b270129 0x1f441a588b3012b)))))) (q (q (q (q (q (w 0x2c430808d0122 0x236468888711da 0x1d2048c38101f1 0x540f540758112) (w 0x29600a8ff88113 0x162059c01512d9 0x5415c4059802a 0x2e600a84c4816f)) (q (w 0xa9a062c0150845 0x9c2554015802a 0x11842598db70fba 0x2c304808d1166) (w 0x9e3e882cd01c2 0x32604680751165 0x2cac035806f1ff5 0x221c47680e9024a))) (q (q (w 0x32645080270192 0x23ea067c4890189 0x32604680cf0192 0x21840da80cb11cd) (w 0x11842598db71a06 0x291445940cb811a 0x9c450800b0196 0x22ca064c0c911ba)) (q (w 0x1d404640cb934a 0x32447c80cb0142 0x1eba03ac00b004e 0x347c050cbcd15d2) (w 0x12e417188e70c6a 0x326013808d00ea 0x1732050c4b90141 0x18d4473837b024e)))) (q (q (q (w 0x3240508d1f0c66 0x3ac47d8301053a 0x9e013808d00ea 0x2c01385d711f1) (w 0x1d400c88b301d2 0x2c04a4027811a 0x12dc449889d10ce 0xe203ac08b004e)) (q (w 0x1d601380750976 0x702046c1930d11 0x11840cf40959ce2 0x1bac0aa40a18d32) (w 0x22c4c580268193 0x38c0b380388117 0x1bac06480a08197 0x28600e80cb0c9e))) (q (q (w 0x290a064c01d0931 0x284071885313a6 0x1d4045800b017e 0x2fc13d4075804e) (w 0x3cc1cc40a194fe 0x9c04580750142 0x21945f1885680eb 0x22e0058027017e)) (q (w 0x286196807f2001 0x14c0d0846b0841 0x9c25e800b0116 0x2ec23f400b80ea) (w 0x25046ff804f201e 0x13e23084bd0342 0x12f40d0894114fd 0x2fc02780a68117))))) (q (q (q (q (w 0x22c517807d0116 0x2c0d08dff0072 0x163a005c02700ea 0x2d5c013c3e907ca) (w 0x1d61b48800809f 0x135429a8ddb0a1d 0x2c641b18c571dde 0x68c47688871142)) (q (w 0xb347e2408b9186 0x3d24013804f0eba 0x1d42bf847d0346 0x20c045803111ba) (w 0x23e4265819511ce 0x2c46188ed110e 0x3c5c461402791f6 0x23ea013c0270016))) (q (q (w 0x230c26588e71f5e 0x9c4cb88f90016 0x2c031402791f6 0x74c35582ae809f) (w 0x47203ac6171e1e 0x2d5a041c11f01b2 0x4340a6408b83fe 0x23b444384f1014f)) (q (w 0x27a4656800b1186 0x230c26588f91142 0x74c51d40bb8016 0x101c24940cb8c2e) (w 0x32e30b80cb0856 0xb3c2ad865f0631 0xe3c476811f0196 0x22cc01888dd1956)))) (q (q (q (w 0x230c47c82cf145e 0x1404031810d0016 0x2c46184cb11f2 0x185c35a88e70176) (w 0x22cc05d803111ba 0x132c47c82cf145e 0x18e00588c311ce 0x22840058a3f1185)) (q (w 0x3ef482981248177 0x32e4785808a8197 0x221c0278dd30ab2 0x11bc00588c311da) (w 0x22e00588c3021a 0x23b4443804f0105 0x60c0e2800b1186 0xc446e808b1b5e))) (q (q (w 0x230c47688870176 0x5dc459404f8016 0x2c4618063009e 0xd8c3e688a0809f) (w 0x230c08f849301aa 0x2cc086851b0016 0x230c26586ed11ce 0x9c02788d10016)) (q (w 0x1c046d089ec80c7 0x47c61880e501b2 0x2c46188ed110e 0x228403188f9059e) (w 0x22e00588c3021a 0x5c46e80d50385 0x2344013808b0062 0x5e03188f9009e))))))))) (q (q (q (q (q (q (q (q (w 0x230c00b8e211165 0x425c35840178016 0x3df2013c68d125e 0x2fc00b40318c8a) (w 0x1a643758a8e809f 0x542031c5db06c6 0x25ba045c0170016 0x43c0848e7f0e02)) (q (w 0x27400b40b3a03a 0x2c0cc8cb8813b 0x6844a2404f809e 0x33e00588548177) (w 0x284a027c04f0139 0x2c644c5409d886e 0x18a071c0c90072 0x38c06488650332))) (q (q (w 0x2144005801702a2 0x5c53f8017017e 0x14c086848c80c7 0x38e26181a11282) (w 0x215a075c44305e5 0x2fc005815101c6 0x19f45c740e3802e 0x130c1a483bd0636)) (q (w 0x18c0718a7e81e3 0x1562031c0170192 0x2fc83b40e38ad2 0x5c0a881a3116a) (w 0x9ca031c0630016 0x2ec046802b0296 0x13c27384c10de2 0x1f4031801714fe)))) (q (q (q (w 0x2c00b81510346 0x86c4a582a08057 0x1dc0bd40638cce 0xedc0788077801a) (w 0x31a05dc4c30342 0x32b445f886f0a42 0x3c6015800b112a 0x32b4078865b018d)) (q (w 0xac43788bf112a 0x31e293800b8016 0x21ec47180a71135 0xddc0058017003a) (w 0xac16780c70cb6 0x22740868082814f 0x31c0538d1d1346 0x1d2005c02b0016))) (q (q (w 0xb3c1bb88590ba6 0x3cca03ac5230a3a 0x36bc0af80830306 0x1d432d88590ba6) (w 0x33c1bb885b1686 0xe3c05f80bb109a 0x13c00b801d0016 0xac167846f0d4e)) (q (w 0x702005c0170072 0x9a01cc2ff05f6 0x378462b85350a5e 0x9e2a981391a36) (w 0x1bbc04680bf10b1 0x30040f4405380a6 0x1d62c7832d0516 0x20e5038a930f65))))) (q (q (q (q (w 0x1d4041851b02f9 0x185c2bf85db06c6 0x22c064802700a6 0x1304027846f059e) (w 0x9e01580170016 0x4cc05f8a930f35 0xd8c2ed80270dde 0x2c260808b0192)) (q (w 0x5c4c58017009e 0x2ac40c08038804f 0x216443289a7183a 0x2ec78e885b10ba) (w 0x13c00e81a1017e 0x2c260802b0d4e 0x22e2005c027002e 0x1f400b401d84c2))) (q (q (w 0x2e0458e210016 0x30f200bc1f11f69 0x69c294875907ca 0x27a404e89a31fca) (w 0x10740058cbd086e 0x9e00585e5071e 0xa417983fd013d 0x17c1a688e11d2e)) (q (w 0x231c038846f01ba 0x223c47a88fd0996 0xe3c82e8127086e 0x2c4d1851b0faa) (w 0x1bdc4f48a6f00f6 0x23d44478865024e 0x2c342802711d6 0xd9c035839c804f)))) (q (q (q (w 0x107459a81a48057 0xe600585dd071e 0x199a027c221118d 0xfa438387010256) (w 0x282c073809f01b2 0x11840a0846f00de 0x223c1c7841d00e2 0x268c28d89e9086e)) (q (w 0x2c47e804f0016 0x10dc01581f500f6 0x177420e8039111e 0x9e005838f004e) (w 0x39406c8b410e79 0x50c1b882c1047a 0xe618088791356 0x9c46a8873119a))) (q (q (w 0x2c01b8160804f 0x4dc3ad404f90c6 0x27c1f28053987a 0x29bc0a1832301b2) (w 0x12c2c4812713d2 0x10dc65e846f006e 0x17941c7841d009e 0x2ca02fc00b000a)) (q (w 0x38465c812500de 0x237a037c00b197a 0x3bbc014835d07a6 0x27a4572806f013e) (w 0x2c21b8cbd0bca 0x17c47488c5024e 0xdc002846f009e 0x17941c7841d004e)))))) (q (q (q (q (q (w 0x32f403d40298016 0x2c2f2838f083a 0x162447440298052 0x1f4c02587c4809f) (w 0x1bc777809e80bf 0x32f42ee836302be 0x1be00589e9086e 0x364383809b1f3d)) (q (w 0x23140a1832301ca 0x11bc4d189e900de 0x10740138037000a 0x10dc0158cbd071e) (w 0x1be00580290bba 0x41c1e480cb0ec1 0x13c465680b10646 0xac1c7841d13d2))) (q (q (w 0x21bc00585dd086e 0x9c01b806f147e 0x1ea014c00b0052 0x16544698873119a) (w 0xa4013800b006e 0x328c06a8142804f 0xe445b4029804e 0xac07481428057)) (q (w 0x24406940298052 0xae2c182df07a6 0x29bc739838b0f79 0x32cc093886b1946) (w 0xa4426887b010a 0xa600580270d0a 0xa4463886f0071 0x1abc138402983aa)))) (q (q (q (w 0xe2037c00b1326 0xa400585e5166a 0x16cc0e085b48053 0x5e00b806e8073) (w 0x3540748ca3116d 0x1bc447814280df 0xa60138029118e 0xa200bc635002d)) (q (w 0x2944e7402983aa 0x22fc46288550286 0x1be005803710de 0xdc43788bf00f5) (w 0x1bc03ac00b00e3 0xa401b8027117a 0xafc04c406f8016 0x21bc45f88c512be))) (q (q (w 0x9c03a800b006e 0x31445d40758052 0xc6417c82430146 0x23144af82bf0626) (w 0x2c01b886f117e 0x39406c800b00e2 0x9c014806f00ea 0xcbc4c288fc8053)) (q (w 0x23f2037c00b0052 0x1c6244841f0096 0x9b40e881ab1bd1 0x2b4c7ad86710cd2) (w 0x1c431a8605002e 0xa42f2828900de 0x19541cf40178016 0x14441e38dc31f7a))))) (q (q (q (q (w 0x1d443b1873d00a2 0x17940048ee305b2 0x187c0058b43059e 0x2382028c61d0c2e) (w 0x144475806f86b2 0x185c129817f10fe 0x175c13682710c2a 0x15c2a982cf1e56)) (q (w 0x15e3378c0880a3 0x4344478d690242 0x9c00b80511516 0x5e00585e50052) (w 0x2c014898500e1 0x1d846b2839a80a3 0x179400481c70712 0x10a41ce40718016))) (q (q (w 0x2416d876b06be 0x3ef43b740758bca 0x3aa4347851100ea 0x318c30b8abd0662) (w 0xb3c00585e50012 0x1ecc0b280a900de 0x23ac3ea82cf1332 0x154c4c288f50376)) (q (w 0x38406a8009004e 0x343402886a701b2 0x2c2f28029002e 0x19bc604807080df) (w 0x5f46b487950a6e 0xd8c1e285e5021a 0x1daa038cdc50016 0xa5c61a8e9b0656)))) (q (q (q (w 0x1794004857f0c2e 0x1c40058363078a 0x3640288d0d00de 0x154c00b80e501c2) (w 0x2c2f28029004e 0x1466fd8028802f 0x59402c80a9012d 0x2a4c09a87b108c6)) (q (w 0x55c1ae86450026 0xb7c1e98fa1031a 0x17941c78583074e 0x4e093800b000a) (w 0xfb474581f30ccd 0x3e7c1e0842f0c32 0x414c383876f0792 0x99c0358fbd0a6e))) (q (q (w 0x237c6e2810d1ba2 0x242a988630026 0xa0c144804b0bca 0x17c06c80e501aa) (w 0x1224027800501c2 0xa402880270016 0x15c6b44013802e 0xa0c08680179ba2)) (q (w 0xa42f280130016 0xd6442c40138016 0x2d0c03d402790b6 0xa42f280511a1a) (w 0x6d2009c0130016 0x12cc2308db71a06 0x14642681a48053 0x15e42a803710c9))))))) (q (q (q (q (q (q (w 0x69202cc88b0349 0xdc45e406f90de 0xdc462407191d6 0xdc46a407591fa) (w 0x8545e7407b9172 0x22fc01b88f480fb 0x21bc01b888e8107 0x23683f88d28117)) (q (w 0x24a048c16110c5 0x2b3c3ae409385ae 0x25e81c874717ce 0x216c42a8d7f10b1) (w 0x35fc3d3409990a2 0x26e3cf87a30f52 0x27647480db0f95 0x1aac4b385331cad))) (q (q (w 0x10c091409f9786 0x22da051ca0302b6 0x29e46388a516b6 0xb8c6e0805b0709) (w 0x63445d88991192 0x27c50140a98132 0x49403380a90602 0x4c40fa809d023e)) (q (w 0x226204fc63b0c66 0x2a404d818d00fe 0xa444b40998132 0xa63e0889310a2) (w 0x280c36680231305 0x27c08f81250602 0x26e0d281310e7a 0x1a61238069010d)))) (q (q (q (w 0x21e05185330251 0xb04134873d1052 0x1a404c88790602 0x3f9438c87250e0e) (w 0x3640fa81a5013a 0x1b42034c09b01ca 0x18cc7388301010e 0x1d0439e87250e0e)) (q (w 0x36403486331ce2 0x1a60fa809b01ca 0x21e47080371175 0x73c1fc858b0375) (w 0x8e404382df0b06 0x93c14882f7062e 0x9413787e70b26 0x19c11b80e70046))) (q (q (w 0x47c092802f020a 0x26e0058057024e 0x160c75a83f90b15 0x21c148823305be) (w 0x1f9c2c9824f0132 0x8c036802504de 0x494017810501ce 0x26c02b8127023e)) (q (w 0x1a403a800b00e2 0xaac0bd406d8016 0x5742ac4099874e 0x22ec3c1875d0a42) (w 0x10409180430132 0x1cf415087071406 0x2ec2021c3230e82 0x29445c80430582))))) (q (q (q (q (w 0x1401b88950f8a 0x3a407280d9014e 0x49c537806d01aa 0x1a4038807500ae) (w 0x8f45e240438016 0x754009804300d3 0x1dc00a886a8087 0x21bc1bd8aab1966)) (q (w 0x213443d808510ce 0x272036c00b0d0a 0x4c03681f5034a 0x22ac1e988528137) (w 0x27e03681a4813b 0x7c77640a38026 0x4b4127872b181a 0x119c34d847b0e7a))) (q (q (w 0x262410983cf0a7e 0x3ad4074803b0056 0x28dc01483d30f1a 0x177c579858310a2) (w 0x7d43e080370ba2 0x228c036800b112e 0x395455581b68053 0xdc00c84b510ae)) (q (w 0x188c18b402b86f6 0xcdc77682470e4e 0x1c4c022826500e6 0x3a47f2811f024a) (w 0xac04e80458076 0xae005837b0bbe 0x3b401d80e90159 0x28c0158028813b)))) (q (q (q (w 0x4c03680430136 0x32dc5a5402983aa 0x22da015cbbd096a 0x21c33e802b013a) (w 0x174402b83d30606 0xdec041806d0086 0x1c40098037114a 0x262014c00b0052)) (q (w 0x27a015c5830a32 0x2660148013117e 0x81403b82b50379 0x11204dc5d1097e) (w 0x22ea022c8bf0b0e 0x26c4538045013a 0x22fc03681f50f8a 0x22e40058013112a))) (q (q (w 0x4c03680430132 0x2a1c0bd40458052 0x21c2c183a70a32 0x1434c85d10bbe) (w 0x23140228057118e 0x10c01488bd112a 0xa6009800b00da 0x38a015c2e30055)) (q (w 0x68c6e285270646 0x2c144828303ea 0x123c01886428087 0x23425f8dfb01aa) (w 0x23f404881270086 0x17419082e3130a 0xa4244832f009e 0x2d2a014c00b0026)))))) (q (q (q (q (q (w 0x2ef425a8015001a 0xb2c1218318801b 0x112407540158052 0xc62f480b68053) (w 0xca021c0330f75 0x1d5411540338272 0x13e14481d4808b 0xcc5ea80d10085)) (q (w 0x694426808510ce 0x4c027868508c2 0x32fc0d240338016 0x2c02780330087) (w 0xe345ea80aa8067 0x22da02ec461096a 0x7d43ea805d0726 0xcc04588a500ae))) (q (q (w 0x4c2448037009e 0x12c03740338016 0x13c01980430016 0xa2445f40438016) (w 0x162c0d4829080bb 0xafc1558c8502f6 0x9bc1388087049e 0x7c01180251a6e)) (q (w 0x494017810501ce 0x231c34c8895023e 0x15200fc00b0096 0x5ec34084630052) (w 0x37c05a8d890b16 0x1fc17083490556 0x251c39880448047 0xc8c01188bb05ba)))) (q (q (q (w 0x35f43d1801f01aa 0x12c4638699112a 0x24402f85d90016 0x7e005805d03ea) (w 0x7a011c005025d 0x10c011804b10de 0x54009800b0066 0x13419e87d6803f)) (q (w 0x35a012c00b01d2 0x19041b740298602 0xa2017c0391a92 0x75409880011bd2) (w 0x1c8c3f985b68003 0x19c41298707009a 0x1c1439380011dda 0x3b5c09881d50e82))) (q (q (w 0x1d043ac802e8003 0x2014c7390e62 0xdd4464402f8912 0xb2c1114033912e) (w 0x21e45648f530a76 0x3540198ca30602 0x12240ea85b1005e 0x48402387d6805f)) (q (w 0x383c0148b99009a 0x2c24481d50262 0xf9c2c840338afe 0x3aac13487511a6e) (w 0x39443c80438afe 0x12240ea802f0066 0xbe0098015003e 0x94014ce0f0051))))) (q (q (q (q (w 0x601d80010afe 0x75403e802f01d2 0x9600a80130912 0xbe25f82e10569) (w 0xa62bf81310051 0x1d5400886251d59 0x251c24089630e62 0xbc45d802901aa)) (q (w 0x7f403b817b0082 0x229c3e284bf1a06 0x165402e889510fa 0x4603e89850016) (w 0x6074807d0001 0x9402e80110006 0x4c00a801f0016 0x46074833a8007))) (q (q (w 0x5400585d90005 0x21bc00c886a8007 0xa0c4338cb310e6 0xd6c44a40258016) (w 0x7c01280028053 0x6445b40038026 0x9601b88a511aa 0x123c0a58785011d)) (q (w 0x83402d85710396 0x257c26386ed007e 0x12c25f88c71a5e 0x9401185950052) (w 0x20c1b540238016 0x8c074800b0346 0x4c00f80030b62 0x23c402c4003802a)))) (q (q (q (w 0x23c401a401f8006 0x228c00c82768047 0x7c00988b511a6 0x1754008401f8006) (w 0x68c478888b0002 0x4c00a801f0016 0x149c01140018006 0x54001800100ea)) (q (w 0x9046f340118016 0xb7442280430e02 0x19c06c802f11be 0x4346e88dfb209a) (w 0x4c451801111a6 0x21d40d188f11116 0x1d42d888fd000a 0x2c00a80030002))) (q (q (w 0x100c661806c8003 0xe00080131686 0x4644a80371149 0x563ea80370f89) (w 0x3601b800d116d 0x3cac126832303a5 0xddc30b85df1476 0x3400e802b010e)) (q (w 0x541678a2f00ae 0x4c03880830022 0x2c0008a730aa6 0x1445b40038006) (w 0x765a18174801b 0xe00080130006 0x22c00585d902c5 0x2d0c18c81ef1cc6)))))))) (q (q (q (q (w 0x400982cf13ea 0x4c00e800b0006 0x385454140038002 0x12424987950a6e) (w 0x28c43868073000e 0x27b40f78313047a 0x37ec0868dc50042 0x26645a18dd11766)) (q (w 0x1e0098001059e 0x21a00ece630001 0x340424387f91012 0x9400684bf091e) (w 0x2c009801d0022 0x416780030d4e 0x7e07480d5000e 0x2c00f8e6300f5))) (q (q (w 0x7e00380030002 0x29c451d80a10f45 0xb3c00586170bbe 0x21a00cc4bf0032) (w 0x417180190062 0x74008800300f6 0x86003800b0026 0x9b4011c6710071)) (q (w 0x143410b82f91c96 0x35bc18c809309f2 0x8403885d914da 0x20c00f8001059e) (w 0x2c003801d0116 0x141d440218272 0x74000800b0042 0xac00c80868043)))) (q (q (q (w 0x66005805705c6 0x3cac13686570045 0xc4c049823d05f2 0x6403885d90632) (w 0x660058083059e 0x24c3f789ef0625 0x1445b82cf023e 0x1ec01080150032)) (q (w 0x74041808b0022 0x4c0018007003e 0x3baa000c0010016 0x12e420781b708d2) (w 0x1e00082b08007 0x30a005c0c30121 0xb0c16840118002 0x1a943dd823d012e))) (q (q (w 0x10dc37b855b0e3a 0x4e000884d0aa6 0x3d41a781cd02f5 0x328c6db84b31602) (w 0x1184342801310ae 0x40258057006e 0x13c008885120be 0x400580070eca)) (w 0x2e0008152800f 0x1c008801390c2 0xf 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,53),(1,9371986446867557441737),(2,17114497145),(3,15369674876),(4,6980034645),(5,249),(6,116556689252436),(7,138554371514557),(8,183),(9,1491064),(11,3837386685926861193238),(13,117661972742265),(19,1062949578624254052),(27,17114521721),(28,272378849014390140124105392172),(30,68725986836509),(37,139102516093015),(40,100064081821793),(41,17282032963933346969631309928731942930),(43,100064014835798),(45,123709689569481),(48,16643981364),(49,20937876509668215012904160645433901114),(50,9334899245653924028484),(52,47),(59,13490077833),(60,9731907717),(63,13490069641),(64,563008234047856706),(68,12483674284),(72,117659959001209),(74,38387453533881288649703463),(80,8560302678878136180805),(87,6936696433976565342260),(92,574473397201542205999301558324),(94,549710362739991260783195004948),(96,468429893160804397),(102,31435797935129352936636445),(104,972894630990553222),(107,572014334193418278),(119,207993875794555023565875363844),(122,117107988783156),(125,117108525670452),(126,117107988668468),(141,563007134804443172),(189,9798992004),(194,1315079681447600132),(196,59380607819793),(199,15369281588),(204,14362787863),(210,69826102698050),(217,138550680191120),(231,1044931881714614408),(234,876630),(235,572010484829167636),(240,8523368657784918827031),(242,572014334193483838),(258,1013427027636887699),(273,172881721430971722680908198335741566500908),(300,12550823988),(307,32040260885476761086902276),(314,120411020501140),(318,846774597487591476),(350,4685950429614880497685),(356,38388007003776739491463197),(366,66527366520839),(367,15638257893),(368,15638241481),(369,15638257865),(370,139100905775156),(372,1044961022799544372),(394,468430992873848879),(427,954875284611965060),(428,129757876101284),(444,20771337627079354275789099880530952236),(450,70126220946838673564442760),(496,58281029279831),(508,1139538264443338925),(566,574472188349523076264823423111),(583,1013427027905683604),(689,262463237744553761984366157830),(789,1013428127953821748),(897,1237012),(898,1751958533056086060),(928,1819512527466643500),(948,1031448024424554697),(1021,38388006954238243437871170),(1050,563016480653590596),(1084,1040444),(1096,14942340133497879494722),(1153,126456051998825),(1189,563007134804353069),(1230,8560320698775009566884),(1237,1040432),(1257,1026930678417760325),(1263,15503581351),(1266,125356540403821),(1272,8389001245),(1275,8523849815),(1309,4612172464368527114300),(1331,8389492795),(1395,138550680191037),(1396,507921),(1399,125356540371049),(1402,1026930678418055273),(1429,696339),(1497,1024059),(1576,572023680042573869),(1617,123709488275604),(1634,5839044627),(1664,1031448024021803156),(1708,6308946002),(1719,8389115933),(1728,70126147164364328548991125),(1747,6510272585),(1760,1040455223679312073),(1767,124808865546388),(1768,712712),(1788,572024230133956687),(1789,712724),(1831,69827377856572),(1848,8523726907),(1850,1013427027637207188),(1951,9298226469626132537492),(1961,8523669598),(2086,180229),(2095,109963377582185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2715732 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x1da425f805b0171 0x56000834905c2 0xb7c1ac800f0b55 0x40c780070d4e) (w 0x407d8dce801f 0xd640078f3e8033 0x63c00386a70b06 0x3402007c00101f6)) (q (w 0x14200ec00101f6 0x15c00fc85710ba 0x6401e87ba8043 0x1c1a482e1133a) (w 0x66000818f109a 0x8400c8da710a1 0x2b9c43c401990ae 0x6442a862b0d4e))) (q (q (w 0x860008057000e 0x12244268199002d 0x5940c4879a802f 0x216c013800f0c2a) (w 0x161c00e8851002e 0x3562007c001031e 0x1d04335850d1122 0x185453386b10d6a)) (q (w 0x90c11e8017004e 0x213435389f115ce 0x161c00787bb10ba 0x544288007031e) (w 0x8400a905f0002 0x2ecc2b140078032 0x44003400f9bf6 0x1e005800100c2)))) (q (q (q (w 0x217443282bd03ad 0x69200ac00510a6 0x213400a805710ba 0x560058861000e) (w 0x3ea00cc00104f9 0x407a401d8002 0x8e00080fc8043 0x962012c0010309)) (q (w 0x417240278002 0xae00080ee8053 0x2ba017c0010c55 0x417440318002) (w 0x6000818e8067 0x22ca00dc01b0025 0x8f4111400d801a 0x26ac180853b0486))) (q (q (w 0x240c01ac6351ea6 0x21741c7800310b6 0x21842448057000a 0x1c00a88570016) (w 0x79404a80d68007 0x594018403b8c6a 0x277c04483f915ce 0xd5c0138079039e)) (q (w 0x16a46c083f50032 0x216c2c182df0066 0x8f415f879b0076 0x21e411c82470486) (w 0x215c42e89ab0602 0x1c82f8001002a 0x2c43080570006 0x44003801b0912))))) (q (q (q (q (w 0x84011817a8003 0x1e008801e8007 0x24200ac09110c1 0x216200cc48913ee) (w 0x177c01a401b8002 0x2ba43cd401f871e 0x16c1c2830100fe 0x7c42d8dc105c6)) (q (w 0x1a401c401f800e 0x18d42bf8c511ce2 0x47a010c5df03aa 0x12cc06a800303c2) (w 0xe0038ca308c2 0x2cac02987030179 0x26ac31d86590a36 0xa403286cd0d9e))) (q (q (w 0x177c42680cd0f76 0xc42989d30602 0x7c428802110b6 0x400d81d510c6) (w 0xde4429400390c2 0x18f416282d3005e 0x1fec7278df90f76 0x216457789e50592)) (q (w 0x1a34426800703aa 0x4443080030002 0xe00888550016 0xb438287270049) (w 0x4400c8002800f 0x15c001c0110026 0x4c24480148027 0x4c430401990c2)))) (q (q (q (w 0x8642e83e0803f 0x20d4428832d1ce9 0x17542bf801d002e 0x3a00bc02110ae) (w 0x27c418a82dd0182 0x217400b87bb15ce 0x21342ea8009001a 0x6c00c86a70afe)) (q (w 0x444308003003e 0x3600188648013 0x123c03b846d01a1 0x12fc00e820504ea) (w 0x3c0408856801f 0xb8c42e8005109a 0x6cc0508a3a801f 0x215c25f89e515de))) (q (q (w 0x3c3dd8ae7007a 0x216442d801505c6 0x12c01b884d0012 0x400680050026) (w 0xe540318660801f 0xac1338cc50a6e 0x37ec6e8904d00d6 0x21344f28a67021a)) (q (w 0x2174002801308de 0xdc00a800910b2 0x3c4288af5001a 0x28ea001c0010006) (w 0x279408d8a67000e 0xb546b7894b042e 0x5457a800313e2 0xdc007885d10b2)))))) (w 0x444308001001a 0x16 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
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
  intro h12 h15 h16 h20 h27 h28 h32 h44 h56 h58 h59 h64 h79 h92 h110 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4006,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1105 85),(R u37 Z1960 37),(R Z2699 u120 120)⟩,⟨⟨(R Z188 u76 76),Z4092,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u92 Z1369 92),(R (R Z2166 u110 110) u122 122),(R u121 Z2944 121)⟩,⟨(R Z507 u76 76),(R u32 (R u15 Z1563 15) 32),Z2343,Z3321⟩,⟨Z901,Z1808,Z2511,Z3816⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4025 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1144 21),(R u101 Z2000 101),Z2770⟩,⟨⟨Z359,Z4111,Z359,Z359⟩,(R (R u92 (R Z1446 u76 76) 92) u96 96),Z2207,(R u121 Z3144 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R u15 Z2386 15),Z3390⟩,⟨Z934,Z1845,Z2580,Z3907⟩⟩,⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u32 Z1196 32),Z2042,Z2823⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1501 32),Z2261,(R (R Z3207 u110 110) u122 122)⟩,⟨Z698,Z1737,Z2411,Z3524⟩,⟨(R u92 Z1024 92),(R u37 Z1875 37),Z2632,Z3949⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4062 u27 27),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1280 121),(R u121 Z2093 121),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u12 Z471 12),Z4147,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1533,(R u37 Z2291 37),(R Z3258 u123 123)⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1771,Z2467,Z3665⟩,⟨(R u85 Z1065 85),(R u37 Z1907 37),(R u56 Z2659 56),(R Z3986 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4012,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),(R u37 Z1971 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z284,Z4098,Z284,Z284⟩,(R u92 Z1375 92),Z2170,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u12 Z516 12),Z1597,Z2347,Z3327⟩,⟨Z920,Z1813,Z2551,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4029 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1159 85),(R u56 Z2017 56),Z2797⟩,⟨⟨Z384,Z4115,Z384,Z384⟩,(R u21 Z1455 21),(R Z2217 u123 123),Z3167⟩,⟨(R Z643 u5 5),(R u101 (R u65 Z1703 65) 101),Z2390,Z3489⟩,⟨Z970,Z1852,(R Z2589 u122 122),Z3911⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1214,Z2050,Z2851⟩,⟨⟨(R u65 Z443 65),Z4133,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1510,(R Z2271 u76 76),Z3231⟩,⟨Z708,Z1752,Z2420,Z3613⟩,⟨(R u92 Z1032 92),(R u37 (R Z1888 u5 5) 37),(R Z2642 u123 123),Z3953⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4080,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1305,(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨(R u12 Z475 12),Z4152,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1545,(R u101 Z2320 101),(R Z3263 u123 123)⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),Z1782,Z2471,Z3690⟩,⟨(R u85 Z1073 85),(R u37 Z1913 37),Z2676,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,(R u101 Z1985 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z300,Z4102,Z300,Z300⟩,(R Z1393 u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨(R u15 Z530 15),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2351,Z3353⟩,⟨Z925,Z1819,(R (R Z2563 u58 58) u178 178),Z3870⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4034 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1169 85),(R u56 Z2025 56),(R Z2803 u120 120)⟩,⟨⟨Z402,Z4119,Z402,Z402⟩,(R u85 Z1481 85),(R Z2222 u123 123),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z665 u69 69) u79 79),Z1724,(R u15 Z2395 15),Z3500⟩,⟨Z980,Z1864,Z2594,Z3916⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4053 u27 27),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1242 57),(R Z2060 u120 120),(R Z2855 u120 120)⟩,⟨⟨(R u65 Z450 65),Z4138,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1514 32),(R Z2275 u76 76),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z722 u110 110),Z1756,(R Z2434 u79 79),Z3639⟩,⟨(R u21 Z1044 21),(R u101 Z1894 101),Z2647,Z3958⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4084,(R u12 Z159 12),(R u12 Z159 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2135,(R u57 Z2927 57)⟩,⟨⟨Z491,Z4158,Z491,Z491⟩,(R Z1549 u96 96),Z2332,Z3302⟩,⟨(R u21 (R u1 Z842 1) 21),Z1788,(R Z2482 u110 110),Z3746⟩,⟨(R u21 Z1078 21),(R u101 Z1934 101),Z2683,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4021 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1132 21),(R u101 Z1995 101),(R u56 Z2765 56)⟩,⟨⟨Z333,Z4106,Z333,Z333⟩,(R u92 Z1435 92),Z2200,(R u121 Z3132 121)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2355,Z3378⟩,⟨Z930,(R (R Z1839 u44 44) u164 164),Z2573,Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,Z2029,(R u56 Z2813 56)⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,(R u85 Z1490 85),Z2254,Z3193⟩,⟨Z671,Z1729,(R u15 Z2401 15),Z3517⟩,⟨(R u92 Z1017 92),Z1868,(R (R Z2619 u59 59) u179 179),Z3944⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4057 u27 27),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1268 121),(R u57 Z2070 57),(R u56 Z2869 56)⟩,⟨⟨(R u12 Z462 12),Z4142,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1519,(R u37 Z2284 37),Z3247⟩,⟨(R u15 Z743 15),Z1761,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3649⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u56 Z2652 56),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z179,Z4088,Z179,Z179⟩,(R u92 Z1326 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨Z503,Z4165,Z503,Z503⟩,(R u32 (R u15 Z1556 15) 32),Z2339,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1798,Z2486,Z3757⟩,⟨(R u21 Z1083 21),(R u101 Z1941 101),Z2693,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4007,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1106 85),(R u37 Z1961 37),Z2700⟩,⟨⟨(R Z191 u76 76),Z4093,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u92 Z1370 92),(R Z2167 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R Z509 u76 76),(R u15 Z1569 15),Z2344,Z3322⟩,⟨Z903,Z1809,(R u121 Z2516 121),Z3817⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4026 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),Z2009,Z2771⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z4112,(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,Z1447,Z2209,(R u121 Z3150 121)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z2387,Z3417⟩,⟨Z936,Z1846,Z2583,Z3908⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4044,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u56 (R u32 Z1197 32) 56),Z2044,Z2832⟩,⟨⟨(R u65 Z437 65),Z4130,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1503 32),Z2263,(R (R Z3209 u110 110) u122 122)⟩,⟨Z699,Z1749,Z2413,Z3525⟩,⟨(R u92 Z1026 92),(R u37 Z1879 37),Z2636,Z3950⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4063 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1282,(R u121 Z2096 121),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u12 Z472 12),Z4148,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1536,(R Z2299 u173 173),(R Z3259 u123 123)⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1773,Z2468,Z3666⟩,⟨(R u85 Z1066 85),(R u37 Z1908 37),Z2661,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4013,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),(R u37 Z1972 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z287,Z4099,Z287,Z287⟩,Z1379,Z2183,Z3105⟩,⟨(R u15 (R u12 Z517 12) 15),(R (R Z1600 u79 79) u96 96),Z2348,Z3328⟩,⟨Z921,Z1814,Z2557,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4031 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1166 85),(R u56 Z2019 56),Z2798⟩,⟨⟨Z396,Z4116,Z396,Z396⟩,(R u21 Z1456 21),(R Z2219 u123 123),Z3168⟩,⟨Z650,(R u101 (R u65 Z1704 65) 101),(R u15 Z2391 15),Z3491⟩,⟨Z971,Z1854,(R Z2591 u122 122),Z3912⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1220,Z2052,Z2852⟩,⟨⟨(R u65 Z446 65),Z4134,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1511 32),(R Z2272 u76 76),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z709,Z1753,Z2425,Z3632⟩,⟨(R u92 Z1033 92),(R u101 Z1889 101),(R Z2644 u123 123),Z3954⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4081,(R u12 Z150 12),(R u12 Z150 12)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨⟨Z478,Z4153,Z478,Z478⟩,Z1546,(R u101 Z2322 101),Z3291⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z1784,Z2478,Z3742⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1915 37),Z2677,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4017 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R u101 Z1986 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u15 Z305 15),Z4103,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u92 Z1422 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z554,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2352,Z3357⟩,⟨Z926,Z1822,(R (R Z2565 u58 58) u178 178),Z3898⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),Z2026,Z2806⟩,⟨⟨Z403,Z4121,Z403,Z403⟩,(R u85 Z1482 85),Z2250,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z666 u69 69) u79 79),Z1726,(R u15 Z2398 15),Z3501⟩,⟨Z982,Z1865,(R (R Z2615 u59 59) u179 179),Z3917⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4054 u27 27),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1245 57),(R Z2061 u120 120),(R Z2856 u120 120)⟩,⟨⟨Z455,Z4139,Z455,Z455⟩,(R u32 Z1515 32),Z2276,Z3239⟩,⟨(R Z723 u110 110),Z1757,Z2435,Z3641⟩,⟨(R u21 Z1050 21),(R u101 Z1895 101),(R u56 Z2648 56),Z3959⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4085,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 Z1316 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨Z492,Z4159,Z492,Z492⟩,(R Z1550 u96 96),Z2333,(R (R Z3312 u96 96) u120 120)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1791,(R Z2483 u110 110),Z3747⟩,⟨(R u21 Z1079 21),(R u101 Z1935 101),Z2687,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4022 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u56 Z2766 56)⟩,⟨⟨Z336,Z4107,Z336,Z336⟩,(R (R u92 (R Z1441 u76 76) 92) u96 96),Z2201,(R u121 Z3137 121)⟩,⟨(R u12 Z567 12),Z1659,Z2382,Z3382⟩,⟨Z931,(R (R Z1842 u44 44) u164 164),Z2574,(R Z3902 u27 27)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1190 32),(R u56 Z2030 56),(R u56 Z2814 56)⟩,⟨⟨(R u1 Z408 1),Z4125,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1493 85),Z2255,Z3199⟩,⟨Z688,Z1732,(R u15 Z2402 15),Z3519⟩,⟨Z1018,Z1869,Z2626,(R Z3945 u27 27)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4058 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1271 121),(R u57 Z2074 57),(R u56 Z2872 56)⟩,⟨⟨(R u12 Z463 12),Z4143,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1520,(R u37 Z2285 37),Z3251⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1763,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3651⟩,⟨(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u56 Z2653 56),Z3983⟩⟩,⟨⟨⟨Z180,Z4089,Z180,Z180⟩,(R u92 Z1328 92),Z2152,(R u121 Z2941 121)⟩,⟨⟨Z504,Z4166,Z504,Z504⟩,(R u32 Z1557 32),Z2340,Z3317⟩,⟨(R u85 (R u65 Z873 65) 85),Z1799,(R Z2487 u110 110),Z3769⟩,⟨(R u21 Z1085 21),(R Z1957 u110 110),(R Z2695 u120 120),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z247,Z4094,Z247,Z247⟩,(R u92 Z1372 92),(R (R Z2168 u110 110) u122 122),Z3052⟩,⟨Z512,(R u15 Z1573 15),Z2345,Z3323⟩,⟨(R Z904 u20 20),Z1810,Z2537,Z3821⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4027 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),Z2011,Z2778⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4113,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,(R u21 Z1449 21),Z2211,Z3155⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2388,Z3447⟩,⟨(R (R Z957 u20 20) u27 27),Z1848,Z2586,Z3909⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4045,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u56 Z1198 56),Z2046,Z2849⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1504 32),Z2266,(R (R Z3210 u110 110) u122 122)⟩,⟨Z700,Z1750,Z2414,Z3559⟩,⟨(R u92 Z1029 92),(R u37 Z1880 37),Z2639,Z3951⟩⟩,⟨⟨⟨Z139,(R Z4064 u27 27),Z139,Z139⟩,Z1288,(R u121 Z2100 121),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u12 Z473 12),Z4149,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1543,(R u101 Z2313 101),(R Z3260 u123 123)⟩,⟨Z818,Z1774,Z2469,Z3668⟩,⟨(R u85 Z1068 85),(R u37 Z1910 37),(R u56 Z2664 56),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4014,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),(R u37 Z1974 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z288,Z4100,Z288,Z288⟩,Z1381,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R Z1603 u79 79) u96 96),Z2349,Z3351⟩,⟨Z922,Z1817,Z2560,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4032 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1167 85),Z2022,Z2799⟩,⟨⟨Z400,Z4117,Z400,Z400⟩,(R u85 Z1475 85),(R Z2220 u123 123),Z3178⟩,⟨Z651,Z1712,(R u15 Z2392 15),Z3495⟩,⟨Z972,Z1856,(R Z2592 u122 122),Z3913⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4051 u27 27),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1230 u96 96) u120 120),Z2055,(R Z2853 u120 120)⟩,⟨⟨(R u65 Z447 65),Z4135,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1512 32),(R Z2273 u76 76),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z719 u110 110),Z1754,(R Z2430 u79 79),Z3633⟩,⟨(R u92 Z1035 92),(R u101 Z1890 101),(R Z2645 u123 123),Z3955⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4082,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2112,(R u57 Z2925 57)⟩,⟨⟨Z479,Z4156,Z479,Z479⟩,(R Z1547 u96 96),(R Z2325 u110 110),Z3293⟩,⟨Z830,Z1785,Z2479,Z3743⟩,⟨Z1076,(R Z1931 u166 166),Z2681,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4018 u20 20) u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),(R u101 Z1987 101),Z2753⟩,⟨⟨(R Z323 u5 5),Z4104,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 Z1424 92),Z2197,(R u57 Z3118 57)⟩,⟨Z558,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2353,Z3359⟩,⟨Z927,Z1825,(R (R Z2566 u58 58) u178 178),Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),(R u56 Z2027 56),(R u56 Z2811 56)⟩,⟨⟨Z404,Z4122,Z404,Z404⟩,(R u85 Z1484 85),Z2251,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z668 u69 69) u79 79),Z1727,Z2399,Z3505⟩,⟨Z983,Z1866,(R (R Z2616 u59 59) u179 179),Z3942⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4055 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1256 u27 27),Z2064,(R u56 Z2862 56)⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,(R u32 Z1516 32),(R u37 Z2278 37),Z3245⟩,⟨(R u15 Z736 15),Z1758,Z2437,Z3644⟩,⟨(R u21 Z1052 21),(R u101 Z1896 101),Z2649,Z3960⟩⟩,⟨⟨⟨Z173,Z4086,Z173,Z173⟩,(R u92 Z1317 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z495,Z4160,Z495,Z495⟩,(R Z1552 u96 96),Z2335,(R (R Z3314 u96 96) u120 120)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1796,(R Z2484 u110 110),Z3752⟩,⟨(R u21 Z1080 21),(R u101 Z1937 101),Z2688,Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4023 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u56 Z2767 56)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4108,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R u92 (R Z1443 u76 76) 92) u96 96),Z2203,(R u121 Z3138 121)⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),(R u37 (R u1 Z1666 1) 37),Z2383,Z3385⟩,⟨Z932,(R (R Z1843 u44 44) u164 164),Z2577,Z3905⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4041,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u56 (R u32 Z1191 32) 56),(R u56 Z2031 56),(R u56 Z2815 56)⟩,⟨⟨(R u1 Z411 1),Z4126,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1496,Z2257,(R (R Z3205 u110 110) u122 122)⟩,⟨Z690,Z1734,Z2403,Z3521⟩,⟨(R u92 Z1020 92),Z1870,Z2627,Z3947⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4059 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1274 121),(R u57 Z2076 57),(R u56 Z2875 56)⟩,⟨⟨Z469,Z4145,Z469,Z469⟩,Z1525,(R u37 Z2287 37),Z3252⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1765,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3661⟩,⟨(R u85 Z1061 85),Z1905,Z2655,Z3984⟩⟩,⟨⟨⟨Z183,Z4090,Z183,Z183⟩,(R Z1339 u122 122),Z2158,(R u121 Z2942 121)⟩,⟨⟨Z505,Z4167,Z505,Z505⟩,(R u32 (R u15 Z1561 15) 32),Z2341,Z3318⟩,⟨(R u85 (R u65 Z875 65) 85),Z1800,Z2488,Z3810⟩,⟨(R u85 Z1103 85),Z1958,(R Z2696 u120 120),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4011,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z272 u5 5),Z4097,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u92 Z1373 92),(R (R Z2169 u110 110) u122 122),(R u92 Z3097 92)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1592,Z2346,Z3325⟩,⟨(R Z906 u20 20),Z1811,Z2541,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4028 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1158 85),Z2016,Z2796⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4114,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,(R u21 Z1452 21),Z2214,Z3158⟩,⟨Z618,(R u101 (R u65 Z1698 65) 101),(R u15 Z2389 15),Z3488⟩,⟨Z969,Z1849,(R Z2588 u122 122),Z3910⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4047,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u56 (R u32 Z1202 32) 56),Z2048,Z2850⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1507,Z2270,Z3211⟩,⟨Z703,Z1751,Z2416,Z3602⟩,⟨(R u92 Z1030 92),(R u37 Z1882 37),(R Z2641 u123 123),Z3952⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,Z1296,(R u121 Z2102 121),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u12 Z474 12),Z4151,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1544,(R u101 Z2316 101),(R Z3262 u123 123)⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1775,Z2470,Z3670⟩,⟨(R u85 Z1069 85),(R u37 Z1911 37),Z2675,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4015,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),(R Z1983 u167 167),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z291,Z4101,Z291,Z291⟩,Z1384,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨(R u12 Z521 12),(R u32 Z1608 32),Z2350,Z3352⟩,⟨Z924,Z1818,(R (R Z2562 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4033 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1168 85),(R u56 Z2023 56),(R Z2802 u120 120)⟩,⟨⟨Z401,Z4118,Z401,Z401⟩,(R u85 Z1478 85),(R Z2221 u123 123),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z654,Z1723,Z2394,Z3496⟩,⟨Z979,Z1859,(R Z2593 u122 122),Z3915⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4052 u27 27),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1235,(R Z2058 u120 120),(R Z2854 u120 120)⟩,⟨⟨(R u65 Z449 65),Z4136,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1513 32),(R Z2274 u76 76),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z721 u110 110),Z1755,(R Z2432 u79 79),Z3635⟩,⟨Z1038,(R u101 Z1891 101),(R Z2646 u123 123),Z3956⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4083,(R u12 Z156 12),(R u12 Z156 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2117,(R u57 Z2926 57)⟩,⟨⟨Z484,Z4157,Z484,Z484⟩,(R Z1548 u96 96),Z2330,Z3296⟩,⟨(R u21 (R u1 Z836 1) 21),Z1787,Z2480,Z3745⟩,⟨(R u21 Z1077 21),(R u101 Z1932 101),Z2682,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4020 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R u101 Z1988 101),(R u56 Z2764 56)⟩,⟨⟨Z332,Z4105,Z332,Z332⟩,(R u92 Z1429 92),Z2198,Z3129⟩,⟨(R (R Z559 u76 76) u79 79),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2354,Z3372⟩,⟨Z929,Z1831,(R (R Z2567 u58 58) u178 178),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,(R u56 Z2028 56),(R u56 Z2812 56)⟩,⟨⟨Z405,Z4123,Z405,Z405⟩,(R u85 Z1488 85),Z2252,Z3186⟩,⟨(R (R Z670 u69 69) u79 79),Z1728,(R u15 Z2400 15),Z3506⟩,⟨Z985,Z1867,(R (R Z2618 u59 59) u179 179),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4056 u27 27),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1265 121),(R u57 Z2067 57),(R u56 Z2863 56)⟩,⟨⟨(R u12 Z460 12),Z4141,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1518,(R u37 Z2281 37),Z3246⟩,⟨(R u15 Z741 15),Z1760,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u21 Z1057 21),(R u101 Z1898 101),Z2650,(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z177,Z4087,Z177,Z177⟩,(R u92 Z1325 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨⟨Z502,Z4161,Z502,Z502⟩,Z1553,Z2336,(R (R Z3315 u96 96) u120 120)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1797,(R Z2485 u110 110),Z3756⟩,⟨(R u21 Z1081 21),(R u101 Z1938 101),Z2689,Z4000⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4024 u20 20),Z35,Z35⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u56 Z2768 56)⟩,⟨⟨Z353,Z4109,Z353,Z353⟩,(R (R u92 (R Z1445 u76 76) 92) u96 96),Z2205,(R u121 Z3143 121)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2385,Z3388⟩,⟨Z933,(R (R Z1844 u44 44) u164 164),Z2579,Z3906⟩⟩,⟨⟨⟨Z87,Z4042,Z87,Z87⟩,(R u56 Z1192 56),Z2033,(R u56 Z2816 56)⟩,⟨⟨(R Z429 u137 137),Z4127,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1500,Z2260,(R Z3206 u122 122)⟩,⟨(R (R Z694 u16 16) u142 142),Z1735,Z2409,Z3522⟩,⟨(R u92 Z1023 92),(R u37 Z1873 37),Z2630,Z3948⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4060 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1277 121),(R u57 Z2080 57),(R u56 Z2878 56)⟩,⟨⟨(R u12 Z470 12),Z4146,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1532,(R u37 Z2290 37),Z3257⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1770,Z2466,Z3663⟩,⟨(R u85 Z1062 85),(R u37 Z1906 37),(R u56 Z2658 56),(R Z3985 u27 27)⟩⟩,⟨⟨⟨Z186,Z4091,Z186,Z186⟩,(R u92 Z1368 92),(R (R Z2164 u110 110) u122 122),(R u121 Z2943 121)⟩,⟨(R Z506 u76 76),(R u32 Z1562 32),Z2342,Z3319⟩,⟨Z883,Z1801,(R u57 Z2490 57),Z3814⟩,⟨(R u85 Z1104 85),(R u37 Z1959 37),(R Z2698 u120 120),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
