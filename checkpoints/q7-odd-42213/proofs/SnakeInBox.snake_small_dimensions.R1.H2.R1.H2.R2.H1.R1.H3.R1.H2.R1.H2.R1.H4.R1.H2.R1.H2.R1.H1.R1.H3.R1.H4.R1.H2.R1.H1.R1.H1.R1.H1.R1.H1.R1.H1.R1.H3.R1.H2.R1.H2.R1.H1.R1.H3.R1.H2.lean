import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2507005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044971) (lf 57349) (lf 57349)) (lf 855785096552530086) (lf 141302345490653) (lf 3375425)) (node (lf 1252047979033059334) (lf 5167947781) (lf 110016824881924623630630988) (lf 3244397)) (node (lf 1368103) (lf 7449731087) (lf 16712130791) (lf 14362591318)) (node (lf 15906218125) (lf 15101272279) (lf 3293443) (lf 12214501430))) (node (node (lf 4765048839) (lf 12685107355) (lf 1603340847750594628) (lf 3490121)) (node (lf 1810587) (lf 118211393151111) (lf 1957999) (lf 3391859)) (node (lf 6715398561535624495238) (lf 62128917192783) (lf 1153058410315055288) (lf 1597603)) (node (lf 16040452263) (lf 16846119067) (lf 3227927) (lf 15301640259))) (node (node (lf 11342520455) (lf 138551150198956) (lf 9076870068535266164902) (lf 3408215)) (node (lf 10805829777) (lf 1679555) (lf 1657386792661942320) (lf 3473789)) (node (lf 6789194545579406164104) (lf 123709085556881) (lf 1711436586065690684) (lf 16644333688)) (node (lf 97318524493969) (lf 139103322218701) (lf 3227943) (lf 1884244))) (node (node (lf 82209907429036952849072136) (lf 175926021685296) (lf 893035) (lf 3490145)) (node (lf 1859747) (lf 14027432133) (lf 1007667) (lf 9664364560)) (node (lf 1925307) (lf 1531274456545771588) (lf 210014103650366) (lf 138549740404776)) (node (lf 12550856883) (lf 123710025162911) (lf 3309875) (lf 15033262176)))) (node (node (node (node (lf 1335431) (lf 16912449643) (lf 1335431) (lf 1335431)) (lf 1107989974287311014) (lf 8302034753247350751392) (lf 3506497)) (node (lf 1777849) (lf 55531042086981) (lf 110016824868412175078228012) (lf 3244399)) (node (lf 30239724199943) (lf 16040730831) (lf 16577781943) (lf 1294443)) (node (lf 7449485359) (lf 1794139) (lf 3416479) (lf 15436529718))) (node (node (lf 11208351879) (lf 16845856923) (lf 1062977070778040516) (lf 3244363)) (node (lf 14832607373) (lf 1035941177349128326) (lf 13503521126143666798638) (lf 3408249)) (node (lf 22542605918217) (lf 7583965261) (lf 1024123) (lf 14362632278)) (node (lf 1450033) (lf 68725987057755) (lf 3293467) (lf 1925187))) (node (node (lf 13758734477) (lf 516151) (lf 128108608659625) (lf 3539287)) (node (lf 123705863954577) (lf 1794255) (lf 141303419363537) (lf 3383707)) (node (lf 8560118009301034123400) (lf 1728595) (lf 1153060609606910172) (lf 100066832859176)) (node (lf 132503030833321) (lf 1826911) (lf 3375401) (lf 16643981396))) (node (node (lf 7674638256168252850316) (lf 1597507) (lf 1941739) (lf 3195235)) (node (lf 29139809902597) (lf 15906480325) (lf 1666398938913718322) (lf 15436218384)) (node (lf 4094042157) (lf 52232641372183) (lf 141304224686305) (lf 688180)) (node (lf 169328817643570) (lf 1008928926708973774) (lf 3473717) (lf 138553498501216)))) (node (node (node (node (lf 4630585349) (lf 138555109113976) (lf 4630585349) (lf 4630585349)) (lf 16711622839) (lf 9445746396616225063072) (lf 3211591)) (node (lf 155037179789339) (lf 13691822274) (lf 139104396091597) (lf 3375473)) (node (lf 127005338443943) (lf 16040845519) (lf 3080313) (lf 16912728188)) (node (lf 4228243471) (lf 6376087635) (lf 3547567) (lf 136351656640566))) (node (node (lf 1122313) (lf 8389107771) (lf 1062977070777794724) (lf 3359055)) (node (lf 999887088878043278) (lf 180325276237892) (lf 131407143362735) (lf 3506553)) (node (lf 1333091880732508168) (lf 7584096337) (lf 1007675) (lf 15302156388)) (node (lf 7583703087) (lf 68725987057741) (lf 3293473) (lf 16107724912))) (node (node (lf 96217938927759) (lf 105015911309471) (lf 136905372803301) (lf 3293533)) (node (lf 15100813457) (lf 1053962173398220994) (lf 9445818464107210014928) (lf 3506559)) (node (lf 1433773) (lf 6107619411) (lf 1153060608667254972) (lf 117659019165736)) (node (lf 1080961229026328744) (lf 6510338135) (lf 3522857) (lf 15436791894))) (node (node (lf 3422740499) (lf 811075) (lf 1941613) (lf 3375461)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 2023603) (lf 138548129792016)) (node (lf 7315365933) (lf 1540282755446259734) (lf 141304157569248) (lf 1884212)) (node (lf 1499191) (lf 53332690051153) (lf 3408183) (lf 131956697071716)))) (node (node (node (lf 2617319431) (lf 4094124083) (lf 1876069) (lf 3375433)) (node (lf 120409073901723) (lf 5839052807) (lf 130307497500845) (lf 3482023)) (node (lf 100617059360903) (lf 1712209) (lf 141303956185305) (lf 1335348)) (node (lf 12819243183) (lf 14967087323) (lf 3522833) (lf 14362001475))) (node (node (lf 2751602697) (lf 8389107757) (lf 9076870068535266394310) (lf 3473749)) (node (lf 1318945) (lf 647245) (lf 62129856946225) (lf 3375485)) (node (lf 128104984289447) (lf 132506252353743) (lf 1135045110511911098) (lf 1925283)) (node (lf 7583703081) (lf 12839492372788973043788) (lf 3227941) (lf 16913031292))) (node (node (lf 113811198828687) (lf 4228358193) (lf 1117024664621465828) (lf 3375457)) (node (lf 811043) (lf 7315529805) (lf 9445818464106941382832) (lf 92368640737296)) (node (lf 1433763) (lf 51132995625029) (lf 7449862207) (lf 11275165736)) (node (lf 3557187603) (lf 12913153249393756520526) (lf 3309867) (lf 136353804124246))) (node (node (lf 47832446984211) (lf 1859779) (lf 68727060930637) (lf 3506533)) (node (lf 88255274414894044026257412) (lf 6375989319) (lf 1859795) (lf 12215107638)) (node (lf 12684992677) (lf 1108004270019068102) (lf 3195139) (lf 16643981364)) (node (lf 1396149973036711958) (lf 1585320401457348688) (lf 3522871) (lf 1925350))))) (node (node (node (node (node (lf 155653) (lf 16108052592) (lf 155653) (lf 155653)) (lf 9076653869361651925158) (lf 141302345490649) (lf 3408193)) (node (lf 1515681) (lf 6778691653) (lf 110016824881924623630630956) (lf 3309933)) (node (lf 30239724216359) (lf 100949364644900102929432590) (lf 16712130775) (lf 15033679968)) (node (lf 1433647) (lf 16711885015) (lf 3318163) (lf 117659958689846))) (node (node (lf 9597689991) (lf 16845873339) (lf 1603340847750594596) (lf 3539273)) (node (lf 12684845197) (lf 127007486173319) (lf 7584211023) (lf 3506547)) (node (lf 8486285992611741450374) (lf 53331750412305) (lf 1121531562716496056) (lf 688163)) (node (lf 12819226767) (lf 9224371956933029675162) (lf 3277079) (lf 15302418532))) (node (node (lf 11342585993) (lf 1564735) (lf 9076870067985174806694) (lf 3424599)) (node (lf 15100813471) (lf 1794253) (lf 1657386792527724592) (lf 3506557)) (node (lf 8560118009301034123428) (lf 132505178579089) (lf 1711436586065559612) (lf 16912449571)) (node (lf 132503030849705) (lf 15101305037) (lf 3260711) (lf 876628))) (node (node (lf 114908697043081) (lf 175926021685280) (lf 909419) (lf 3514795)) (node (lf 1351717) (lf 14832771277) (lf 811091) (lf 117657408552976)) (node (lf 1053944579064430754) (lf 186923151433796) (lf 1720442135247568958) (lf 12214255668)) (node (lf 102266796662946) (lf 123710025097375) (lf 3375413) (lf 15772418144)))) (node (node (node (node (lf 1597575) (lf 16913358972) (lf 1597575) (lf 1597575)) (lf 1107989974220161190) (lf 9445746397716005191840) (lf 3522881)) (node (lf 14564139169) (lf 46734412128261) (lf 139104396091621) (lf 3285391)) (node (lf 10846892702916925472774) (lf 14966972615) (lf 16577650871) (lf 1925278)) (node (lf 4228243495) (lf 6376104027) (lf 3449251) (lf 12214689846))) (node (node (lf 13355835527) (lf 9224227824150620029082) (lf 1062977070778040484) (lf 3260747)) (node (lf 990895282853200012) (lf 5436399685) (lf 132507192058063) (lf 3424633)) (node (lf 10920688686960707141640) (lf 62128917192781) (lf 8389615707) (lf 15033172003)) (node (lf 3288719401) (lf 68725718605909) (lf 3326235) (lf 1597547))) (node (node (lf 1216014781417381894) (lf 516143) (lf 136905372803303) (lf 3359067)) (node (lf 1319057) (lf 1925327) (lf 141303419363505) (lf 3408255)) (node (lf 385069) (lf 5839167571) (lf 1153060609606910140) (lf 11274838056)) (node (lf 132503030833297) (lf 53332690034775) (lf 3408169) (lf 16912449620))) (node (node (lf 7674638256168252850312) (lf 565315) (lf 1958123) (lf 3228003)) (node (lf 55528894308389) (lf 13758931085) (lf 2056439) (lf 15771762704)) (node (lf 7315267629) (lf 1540282755446358086) (lf 141303956250849) (lf 14362001460)) (node (lf 169328347856932) (lf 1008928926708908190) (lf 3506485) (lf 15436906596)))) (node (node (node (lf 4630814725) (lf 16711622825) (lf 1859683) (lf 3227975)) (node (lf 12550660251) (lf 15302435010) (lf 139104396091565) (lf 3408241)) (node (lf 100616656707719) (lf 14966972559) (lf 3080313) (lf 11274616867)) (node (lf 7449600047) (lf 8255168603) (lf 3383707) (lf 138550679928886))) (node (node (lf 22541129293831) (lf 68723570860085) (lf 135805726957799) (lf 3375445)) (node (lf 999903581619609754) (lf 180324605132808) (lf 1080995317913600174) (lf 3539321)) (node (lf 1333091880732491784) (lf 6510223377) (lf 16980599003) (lf 1884195)) (node (lf 3288703017) (lf 68725718556749) (lf 3326241) (lf 16643981379))) (node (node (lf 113810124972175) (lf 105015642808479) (lf 132506789388457) (lf 3342685)) (node (lf 303139) (lf 1679437) (lf 9445818464107210014896) (lf 3539327)) (node (lf 1417379) (lf 5839151123) (lf 8255299679) (lf 123156577386536)) (node (lf 1466419) (lf 6510338127) (lf 3162411) (lf 14362173526))) (node (node (lf 5570224147) (lf 1614019) (lf 68727060930661) (lf 3391845)) (node (lf 55528357404677) (lf 1695823) (lf 2056419) (lf 1335454)) (node (lf 11879686309) (lf 122610110881991) (lf 141303889133792) (lf 876596)) (node (lf 34638307680279) (lf 53332690051105) (lf 3424567) (lf 136354743648356)))) (node (node (node (lf 4764803079) (lf 8254890043) (lf 59930162520101) (lf 3408201)) (node (lf 119859250970779) (lf 47834057990151) (lf 139104127393965) (lf 3506545)) (node (lf 127005875364007) (lf 6510223439) (lf 141303956185273) (lf 12214255651)) (node (lf 16040468655) (lf 14967070931) (lf 3490067) (lf 14362894422))) (node (node (lf 9740061023700435124228) (lf 68723570810925) (lf 9076870068535266394278) (lf 3490133)) (node (lf 6509830161) (lf 745551) (lf 1657386792662171728) (lf 3391869)) (node (lf 128104984289445) (lf 123709085573265) (lf 2072701) (lf 16107044899)) (node (lf 62125695639569) (lf 139103322218715) (lf 3309861) (lf 14362001492))) (node (node (lf 927837190414786694) (lf 4228358177) (lf 1117024664621465768) (lf 3408225)) (node (lf 1351843) (lf 6241755205) (lf 9445818463007429755056) (lf 9664102416)) (node (lf 1532079) (lf 1531274456545771588) (lf 210014909087838) (lf 15771959336)) (node (lf 3959873587) (lf 123710025195735) (lf 3326251) (lf 138552827412566))) (node (node (lf 47832446984199) (lf 1613893) (lf 68727060930605) (lf 3539301)) (node (lf 125905692598437) (lf 7449731143) (lf 1859763) (lf 1294403)) (node (lf 11611185293) (lf 1108007568621101254) (lf 3227907) (lf 16912449588)) (node (lf 1396146124410372118) (lf 1585320401457348640) (lf 3359035) (lf 16108011632))))) (node (node (node (node (node (lf 155655) (lf 16643981419) (lf 155655) (lf 155655)) (lf 1107989974287311026) (lf 141302345441441) (lf 3440961)) (node (lf 1515657) (lf 5704818693) (lf 110016382146554406048989228) (lf 3342701)) (node (lf 25841275035655) (lf 14027448519) (lf 16712130743) (lf 15302115428)) (node (lf 3288719399) (lf 16711950553) (lf 3326211) (lf 123157516910646))) (node (node (lf 11208302727) (lf 12819325083) (lf 1603336999258325028) (lf 3162443)) (node (lf 14832328845) (lf 127008023044231) (lf 7584210991) (lf 3252619)) (node (lf 1384489) (lf 62127843434513) (lf 1153058409375531192) (lf 1335380)) (node (lf 16040583343) (lf 1810525) (lf 3293463) (lf 1884227))) (node (node (lf 11611021453) (lf 516155) (lf 132506789404901) (lf 3473751)) (node (lf 10805829777) (lf 1925325) (lf 141303419363565) (lf 3539325)) (node (lf 8560081976655523119240) (lf 132506252353681) (lf 14020088513050138345532) (lf 16912769148)) (node (lf 132503030849681) (lf 16980386013) (lf 3309863) (lf 1925204))) (node (node (lf 6493974569610265067656) (lf 175926021586976) (lf 876643) (lf 3539297)) (node (lf 29140078370853) (lf 15906513101) (lf 811059) (lf 123154966773776)) (node (lf 1417261) (lf 1761367) (lf 141304224751857) (lf 548916)) (node (lf 33538661834789) (lf 122610245099679) (lf 3391797) (lf 131956428636256)))) (node (node (node (node (lf 13020446854) (lf 136355548954736) (lf 13020446854) (lf 13020446854)) (lf 12416639145) (lf 9445746397716005126304) (lf 3547567)) (node (lf 14564139145) (lf 55531042021381) (lf 132507057823949) (lf 3309935)) (node (lf 10846928735012479320070) (lf 16040714439) (lf 2039929) (lf 16107421808)) (node (lf 3154436111) (lf 6241869907) (lf 3482023) (lf 15772074038))) (node (node (lf 13356032135) (lf 1548349) (lf 1044961022799544484) (lf 3293515)) (node (lf 122608365592731) (lf 4765294601) (lf 132507192058031) (lf 3449251)) (node (lf 1333091880732508196) (lf 53331750395921) (lf 8389615675) (lf 15033720928)) (node (lf 62125695688745) (lf 53332555767885) (lf 3178785) (lf 1925315))) (node (node (lf 87420906365063) (lf 4228341815) (lf 132506789404841) (lf 3178845)) (node (lf 1843361) (lf 1794243) (lf 132507057660081) (lf 3441023)) (node (lf 483373) (lf 6107603027) (lf 1153060609606779068) (lf 13087604776)) (node (lf 132503030800529) (lf 6510338139) (lf 3424553) (lf 123159664394326))) (node (node (lf 7674638256168252833928) (lf 581699) (lf 1925347) (lf 3309923)) (node (lf 55528088969221) (lf 15906611405) (lf 2023651) (lf 131951059927056)) (node (lf 4094009381) (lf 1540282755446358038) (lf 141304157634800) (lf 15033172020)) (node (lf 1387141674136125476) (lf 1004422578034032798) (lf 3522869) (lf 15301697636)))) (node (node (node (lf 1105927) (lf 136351858475176) (lf 13060772240729089523746) (lf 3293511)) (node (lf 14698143899) (lf 1630279) (lf 139104127590605) (lf 3441009)) (node (lf 127005875314855) (lf 16040714383) (lf 3080313) (lf 11275624488)) (node (lf 91277957943850287122137102) (lf 6376087579) (lf 3326217) (lf 688195))) (node (node (lf 2751537159) (lf 4094074925) (lf 131407277777095) (lf 3391829)) (node (lf 8191210140627843104910) (lf 180325276237832) (lf 1076488969238724782) (lf 3187075)) (node (lf 97318121824421) (lf 7583965201) (lf 16980598971) (lf 1884323)) (node (lf 7583703085) (lf 12839366271999406669900) (lf 3178789) (lf 16644595832))) (node (node (lf 96217938911367) (lf 105015844192430) (lf 136904835899561) (lf 3211615)) (node (lf 319523) (lf 5436448837) (lf 8892402629997261095088) (lf 10604380176)) (node (lf 1532077) (lf 14698602707) (lf 8255299647) (lf 125355600674856)) (node (lf 3691421747) (lf 6376087639) (lf 3195179) (lf 15772336214))) (node (node (lf 3422773267) (lf 1630403) (lf 62129722662989) (lf 3424613)) (node (lf 55528894275589) (lf 6376005711) (lf 2056403) (lf 11275583528)) (node (lf 12685025453) (lf 999917878962176198) (lf 3162371) (lf 1925172)) (node (lf 30239992635415) (lf 53332689952801) (lf 3473719) (lf 138553766936676)))) (node (node (node (lf 2617434119) (lf 94905178124558541550665754) (lf 55531981545509) (lf 3424585)) (node (lf 1269901) (lf 12027664488512300269574) (lf 8855504637150434525356) (lf 3539313)) (node (lf 127005338427527) (lf 7583965263) (lf 1153058410315186392) (lf 12215148598)) (node (lf 12819226791) (lf 14967070875) (lf 3162391) (lf 15033172035))) (node (node (lf 9731907719) (lf 16980091067) (lf 8781695141208057757862) (lf 3539285)) (node (lf 158336117121040) (lf 12175328519692063703106) (lf 1657386792662171696) (lf 3416479)) (node (lf 128105521225897) (lf 132505178595473) (lf 68726792364093) (lf 16107462768)) (node (lf 7583703057) (lf 15101305051) (lf 3326245) (lf 15033172052))) (node (node (lf 927837191354310790) (lf 4228259873) (lf 1117024664621449384) (lf 3440993)) (node (lf 1368227) (lf 7315497029) (lf 1007715) (lf 100065222246416)) (node (lf 1925295) (lf 186923151433810) (lf 210014909087806) (lf 131952670539816)) (node (lf 3691405331) (lf 123710025195679) (lf 3457327) (lf 125359358771296))) (node (node (lf 1252030384766599174) (lf 5704884293) (lf 68726792429645) (lf 3178861)) (node (lf 94569275629730) (lf 5302181903) (lf 1728691) (lf 1597598)) (node (lf 15906218149) (lf 1108007568553951430) (lf 3252619) (lf 12214362166)) (node (lf 1396149973036613654) (lf 1585320401457250336) (lf 3391803) (lf 16644882552))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644923512) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1107986675685277862) (lf 9445746397716005191888) (lf 3473729)) (node (lf 1777801) (lf 6778560517) (lf 110016824881924623630434348) (lf 3211631)) (node (lf 30239321546759) (lf 14966989007) (lf 16577781975) (lf 1884318)) (node (lf 4228259887) (lf 136354476007638) (lf 3350935) (lf 125356540198966))) (node (node (lf 13355786375) (lf 12550824091) (lf 1603340847750348836) (lf 3195211)) (node (lf 14832607387) (lf 963883583311200390) (lf 7449731119) (lf 3375481)) (node (lf 26940786663461) (lf 6510223437) (lf 2056315) (lf 14362001443)) (node (lf 16040452239) (lf 53332555817045) (lf 3326231) (lf 1884355))) (node (node (lf 13758505101) (lf 4228309039) (lf 136904835916005) (lf 3490135)) (node (lf 15100813471) (lf 1695939) (lf 132507192107217) (lf 3359103)) (node (lf 8560118005452542083208) (lf 1080987069898670284) (lf 1711436585126035516) (lf 11274715176)) (node (lf 97318390276241) (lf 16980353229) (lf 3326247) (lf 16107044948))) (node (node (lf 7674566190327676371080) (lf 175925887369248) (lf 1007723) (lf 3162467)) (node (lf 55528357437477) (lf 14832738501) (lf 679987) (lf 125353990062096)) (node (lf 3288703013) (lf 47834326425623) (lf 141304224751841) (lf 1597492)) (node (lf 1387141674136125476) (lf 122609976598687) (lf 3424565) (lf 136354475212896)))) (node (node (node (node (lf 2483101701) (lf 138554572243056) (lf 2483101701) (lf 2483101701)) (lf 136901614297257) (lf 9445746397715736690848) (lf 3178821)) (node (lf 118759605141640) (lf 97926681115943859833552900) (lf 132507057823917) (lf 3342703)) (node (lf 100617059377319) (lf 13893165199) (lf 3080313) (lf 16644292728)) (node (lf 7449468967) (lf 8255152219) (lf 3514795) (lf 131953610063926))) (node (node (lf 891803995215036551) (lf 4094124085) (lf 1062975421309026468) (lf 3342667)) (node (lf 855771900802187406) (lf 5436383241) (lf 132507191861423) (lf 3473785)) (node (lf 1333088032240467976) (lf 62127843418129) (lf 1007707) (lf 15301640227)) (node (lf 3288719377) (lf 68725987057749) (lf 3244321) (lf 16107044931))) (node (node (lf 96216999387271) (lf 4228309039) (lf 136904835915945) (lf 3277149)) (node (lf 15100813457) (lf 1925339) (lf 141303419314385) (lf 3473791)) (node (lf 10994736881380318609442) (lf 5704933395) (lf 1139548160517701820) (lf 11274977320)) (node (lf 797232803100295312) (lf 53332690001999) (lf 3457321) (lf 125358687682646))) (node (node (lf 1812127763) (lf 680003) (lf 2056427) (lf 3342691)) (node (lf 29140078338053) (lf 15906480269) (lf 2023635) (lf 136349106503696)) (node (lf 7315234853) (lf 1540278906820018198) (lf 141304157634784) (lf 15301640244)) (node (lf 169328817643556) (lf 1843297) (lf 3359031) (lf 15772450916)))) (node (node (node (lf 1543577607) (lf 4228358203) (lf 15504023779) (lf 3342663)) (node (lf 14698373275) (lf 5839118407) (lf 139104127590573) (lf 3457393)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 3080313) (lf 426019)) (node (lf 11879702695) (lf 104576584825608357357961242) (lf 3244303) (lf 1597524))) (node (node (lf 2751537157) (lf 8389107765) (lf 128108608413863) (lf 3424597)) (node (lf 999903581619609742) (lf 180325276221448) (lf 1974385) (lf 3219847)) (node (lf 101716705222823) (lf 62128917192721) (lf 16846119099) (lf 1335403)) (node (lf 3288670225) (lf 12839492374438441861196) (lf 3195173) (lf 16912449603))) (node (node (lf 113810124955783) (lf 105015844126878) (lf 136905372803241) (lf 3318163)) (node (lf 417827) (lf 6241787981) (lf 9445818464107209818288) (lf 10939924496)) (node (lf 1925293) (lf 119861130453186) (lf 8255168575) (lf 15436415016)) (node (lf 3959857203) (lf 6376054863) (lf 3244331) (lf 131955757547606))) (node (node (lf 10109185075051814371347) (lf 1728707) (lf 62129722662957) (lf 3457381)) (node (lf 88255274378863047984037892) (lf 7449747535) (lf 2056371) (lf 1294388)) (node (lf 15906250925) (lf 1108007568621101266) (lf 3187075) (lf 16107044916)) (node (lf 1396149973036711974) (lf 53332555735073) (lf 3506487) (lf 1884267)))) (node (node (node (lf 4764917767) (lf 12819341499) (lf 59930162274341) (lf 3457353)) (node (lf 1548443) (lf 127008023109831) (lf 9298240007368015970476) (lf 3359091)) (node (lf 127005875298439) (lf 5436465169) (lf 1153058410315186360) (lf 1335363)) (node (lf 11745419407) (lf 14698569883) (lf 3211543) (lf 15033983072))) (node (node (lf 92918464454791) (lf 16980091053) (lf 9076843046387410583718) (lf 3359063)) (node (lf 1319071) (lf 1695949) (lf 13577312605488510795824) (lf 3441021)) (node (lf 128104984289417) (lf 132506252353741) (lf 1711436586065690716) (lf 16643981347)) (node (lf 91882494582086001678942224) (lf 16980353243) (lf 3211559) (lf 15301640276))) (node (node (lf 18143082831881) (lf 4094042145) (lf 1925227) (lf 3473761)) (node (lf 1466531) (lf 7315628109) (lf 1007699) (lf 13087408144)) (node (lf 1532067) (lf 186922681647172) (lf 210014908956734) (lf 136350717116456)) (node (lf 92484965266054652776169490) (lf 123710025162959) (lf 3178801) (lf 15436873824))) (node (node (lf 1252047976952643590) (lf 6778626117) (lf 68726792429613) (lf 3195245)) (node (lf 125355869642914) (lf 7449862223) (lf 1126035161941164210) (lf 1294420)) (node (lf 15906349229) (lf 136904298930391) (lf 3260675) (lf 13087719478)) (node (lf 11437260579116744491030) (lf 1585320401323032608) (lf 3350935) (lf 16913318012))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x80610084f10411 0x157a104c6ad0cb9 0xd2c1b648138a52 0x14fc26f835a902b) (w 0x163435f8639102f 0x109c33a86770b16 0x157a2c6c4730506 0x1af4339481989be)) (q (w 0x2076364863e9037 0x1aea40fc6c90bdd 0x208e32d88218d7a 0x40c0fb48258a7e) (w 0x175c07b814f049e 0x15ec2bb857d0b6a 0x10ea413c0070aea 0x7e2278c4f109f6))) (q (q (w 0x17dc414c55f09c2 0x191c2c5858f0d9a 0xf74168482b8c86 0x139c1b6482d87c6) (w 0x20c60ea81f8905f 0x1b1a419c34b06b9 0x13bc1bd48358d92 0x2084349437586ea)) (q (w 0x170e34585c286f7 0x1ddc3bd848b0edd 0x1f2c24587be906f 0x13ac2a448398f8e) (w 0x20f6063808e9077 0x144c36386c90d4d 0x162c3558514907f 0x18ca421c65d1083)))) (q (q (q (w 0x1af430148458d92 0x212635b8626908f 0x212e36386c90cb1 0x1a7c274484d87fa) (w 0x31c387469f8b26 0x214635685e6909f 0x18d2429c4e30849 0x215e32d88558d7a)) (q (w 0xdaa42cc48b0851 0x198242dc5930c7e 0x217630486618cc6 0x211c2f2485f87fa) (w 0x2186294855a908f 0x7aa431c6ad0c6d 0x219631d858f0bd6 0x156a433c3e106ed))) (q (q (w 0x1452434c36b09be 0x21b62c4886b8d52 0xd2c437c35f0c6a 0x21ce294855c90e3) (w 0x1d1c43ac2130ef1 0x21e642f826690ef 0x14a443dc2490abd 0x21fe364860090fb)) (q (w 0x994420c8410c09 0x164c30082649103 0x2fc04748838d8e 0x221e2cf807c910b) (w 0x2ba444c81f0c01 0x2fc37b488b817e 0x7ac43685e4911b 0x3c447c1d510db))))) (q (q (q (q (w 0x6440c681f69123 0x21041248264831b 0x225605f80b09127 0x153a44bc1d503d5) (w 0x1a4244cc3a508e2 0x122c2a8489b8d92 0x160e2c185a4913b 0x18b22d2c84307f9)) (q (w 0x53c15e85d90cae 0x22860898206913f 0xbf617e830110d1 0xc060a785870bb5) (w 0x176e2f286bd0d51 0x802434c81906d5 0x139421248a38226 0x229e42f8264914b))) (q (q (w 0x1682454c0bf0de9 0x2fc38745a18d4a 0x1d1c10687629157 0x169e2c385a6915b) (w 0x5cc0b148af80fa 0x22ce35e85e49163 0x1ed63a087b50019 0x22d610682130f21)) (q (w 0xf1c45bc4910aa1 0x18ec33185ea9173 0x2196432835e9177 0x1a6431c48bd83aa) (w 0x10941af88bf8cee 0x21fe43f86c69183 0x99a441c8830ac1 0x198c31d48c3908e)))) (q (q (q (w 0x33405f8702918b 0x23262388550918f 0x1814465c6ad0d55 0x233e42a86a8919b) (w 0x157a468c3e106e9 0x13f410348d38a5e 0x13842af44ef89de 0x235e29983a291ab)) (q (w 0x81a46cc3e10de9 0x139c1af48db83a6 0x17662ec814e91bb 0x130444dc89b0d8d) (w 0x226c2ae48df8ac2 0xe6417382d091c3 0x238e20784110616 0x136a472c4a10ac1))) (q (q (w 0xdb2473c4930392 0x1bf400648e99032 0x142c10346fd8de6 0x23ae06e80df0e3a) (w 0x1afa444c88904c5 0x1ab435f485190a2 0x2146428854291db 0x3ac0dc88c303dd)) (q (w 0x180c12482629187 0x7540f485e50b12 0x23c6294854291df 0x1ae2479c5290a81) (w 0x9242a181f7103e 0x8443b148f58a52 0x23e6108878091ef 0x7da47dc3c910f5)))))) (q (q (q (q (q (w 0x22240fb48fd8492 0x1af42e548898492 0xe741f448ff8bca 0x2dc057830b073b) (w 0x214642881e69203 0x18fc481c3d106d5 0x139c0f449058b26 0xaf44248686920f)) (q (w 0x21a2485c4a91213 0x162c2c786cd0c8e 0xf440fb85f30bee 0x1ab4321490d8492) (w 0x24461b5890f8d9a 0x243427084e710f6 0x30405b490d87a2 0x2456356861c9227))) (q (q (w 0xff415a89178cba 0x1b3435685f29233 0x246e2af81f70be7 0x175c48ec6a50af5) (w 0x5f424f491f800e 0x18a2490c429085a 0x247615e8007123a 0x150a412c82507f1)) (q (w 0x150a491c5890d76 0x7540f348239046 0x18d435e861a924b 0x2541df83a2924f) (w 0x24ae24a842a9253 0x58a496c1d503ed 0x109211ec23d047e 0x89412a492f81d6)))) (q (q (q (w 0x1612112c0b70162 0x138c21045858b0e 0x18d4339835b0b0f 0x78427f46738b12) (w 0x191a29bc3550a6e 0x24c62fb86478cc6 0x58a499c0eb0259 0x96c409493583c2)) (q (w 0x1ae436683fb0a86 0x190c2c9858b0cb2 0x14a41a5836b0c7e 0x14a429f4593875e) (w 0x190e124892c8c7f 0x7aa366c53309fd 0x3ac213493781c6 0xfec42e82629273))) (q (q (w 0x24f61a5836a9277 0x24fe0f4884704c5 0x25060cb81370241 0x1502498c93103f5) (w 0x251611b894388f6 0x1502310c6630c41 0xcc426149478972 0x252e19b83fc9293)) (q (w 0xd8a4a6c5010a3d 0xa0c1ad494f8506 0x254e43186be92a3 0x18ec2a184df06b9) (w 0x17ac2c5858f0d7e 0x15ec003458f8bce 0x18dc1ae457b8afa 0x7a435f84e70b16))))) (q (q (q (q (w 0xd722bec58f0a86 0x15f22c5c1eb09ce 0x8dc2a145e7846e 0x179e29485e68c6f) (w 0x2ca4aac2830565 0xa0c3b749578126 0x256e180868e92b3 0x14fa4aec2830f0d)) (q (w 0x24d4102495f85ba 0x17324b0c0dd0236 0x16442e842098412 0x17462c885f88b9b) (w 0xad22fcc11102c5 0x16442f649638662 0x247e48f814e92cb 0x259e270858f03d1))) (q (q (w 0x53a4b4c3310561 0x254c1ae45d78bae 0x10824b6c53f12d7 0x18a415e496f89ba) (w 0xd6c26f85428c53 0x1aee2c486350d76 0x197c34bc6990d2d 0x25ce14182b092e3)) (q (w 0x24ca4bac81b0c35 0x23740f549778372 0x17962c485e50c6a 0x1a724bcc6210561) (w 0x164630584c30b22 0xd7a30fc6990c3d 0x125c215497b924e 0x25fe46a88fc92fb)))) (q (q (q (w 0x15d62bb8575000d 0x15de2c4863506b9 0x240a2c4c6990b9d 0x24c41b745cf8696) (w 0x164e1e885928c6b 0x25024c0c09505a1 0x9d4153494181ba 0x12a4122895a854f)) (q (w 0x256e2ad855f0326 0x4ba4c1c1d503f5 0xf241bb498581d6 0x262601682a6930f) (w 0x1a24c5c04500d1 0xf443a8498d8396 0x264627081e8931f 0x1940358047068d))) (q (q (w 0x21741ff49938196 0x2656065806a90bb 0x109a4cbc61912e5 0x324ccc6630cf2) (w 0x266e016827501ba 0x17be2f786c90b91 0x7b24cec56509b1 0x11cc29f41ed8b1e)) (q (w 0x267e05f80b68b1f 0x8a6114822709fd 0x195615e88490ca9 0x99a02dc19f00b5) (w 0x1b0c2c74849836e 0x156c44d84bc9343 0x147a4d1c4a5035a 0xf4443e49a58422))))))) (q (q (q (q (q (q (w 0x2cc1878980934f 0x260613a882d016e 0x10224d4c2e90855 0x173409649ab860a) (w 0x26be1088204935b 0x7ac4d8c4e50845 0x1ab42f686751367 0x17b636286bf0c1a)) (q (w 0xad2470c8e10979 0x14403549b5866a 0x112c2b5851e936f 0x55412b49b98a02) (w 0x105c21f425782a2 0xada4ddc501088e 0x23b433a4927924e 0x26fe13d842e937b))) (q (q (w 0x10ea4e0c30d0965 0x1ab434a49c3882e 0x271e34884c0938b 0x15124e4c025011d) (w 0xa2423e836112a6 0x1516356867486c3 0x1b1a33ac8bf0841 0x19141b546ad908a)) (q (w 0x1dd441686f68d8f 0x25641af482d8ece 0xf8420748458696 0xce41ef840e917f) (w 0x273623985409397 0x12844e7c2950885 0x266431d49d18202 0x1a6433b463b88e6)))) (q (q (q (w 0x140422385228cef 0x130c4e2861c9333 0x187601c8335056e 0x1aaa4e2c11b0405) (w 0x1aae287854311da 0x207435348ed8a52 0x274e1a5850f06da 0x8aa4eac3c50a99)) (q (w 0x20fc409422b8126 0x143c467835c93af 0x152a4ecc34b119f 0xd2c3e849db8916) (w 0x66445849dd8f82 0x277e013843e9163 0xdee29f837b0985 0x110a4f0c335056d))) (q (q (w 0xb9420849e38a0e 0x16162c2800693cb 0x10fa1bdc52906f5 0x279e20b84450a0e) (w 0xada4f4c177085d 0x47c10349eb8072 0x27be02880b693db 0x1bb24f8c6a70a1d)) (q (w 0x182a4f9c1b9036e 0x90c101460b8c1a 0x8040cf80b68407 0xd1403649f584a6) (w 0x18ee31d835e93ef 0x10e24fcc1f111d5 0x128422149fb882e 0x27fe279842e93fb))))) (q (q (q (q (w 0xa0c3fa4a018a92 0x16e014805a9407 0x14e2502c0df03c5 0x11ac25a453988de) (w 0xaa613a82a8896b 0xa421abc27706ad 0x9cc149429184e6 0x48606e81208527)) (q (w 0x12ca091c0dd0245 0x11a424e44b388d6 0x127e234849e893b 0x3fa07ec0db01f9) (w 0x89c0f140ff81b6 0x89e06d88b083c7 0x1202458c46b1381 0x1184244448188c2))) (q (q (w 0x121e23084868913 0x120a242c4610909 0x354086448388c2 0x42e06a810a821b) (w 0xa3a0efc0d703bd 0x9b414e428f84d6 0x12a623184a8853b 0x3da20ac4650829)) (q (w 0x34c07c40f781a6 0x26be28289ae81f3 0x2582471c27311c5 0x30c4c049618a12) (w 0xd861d983609303 0x187217ec3d705f9 0x34c413461d8376 0x16062c08006904f)))) (q (q (q (w 0x1a2bcc579000d 0x166c03b40078afe 0x15fe2e9814e80ef 0x6520a7c5d5029d) (w 0x17840ef41958bba 0x166e2fd821c83bf 0xaf210ec5fd0439 0x189c15e45d38c4a)) (q (w 0x177631582bc8bab 0xaf22f0c62d0579 0x18c418142bd8c5e 0xe5e32583968607) (w 0x10522fdc66b0829 0x19a420a45fd8cde 0x189e33684148c4b 0x13a220ac6670829))) (q (q (w 0x1a8c274462b8d42 0x166e364859a89d3 0xe5a181c6c90605 0x1af410e43978d92) (w 0x18ae35e862a843b 0x1da0cac6990329 0x18342cc40778cc6 0x167635a859c8b33)) (q (w 0x174a2bfc6b50afd 0x1ad420a45d38d6a 0x16de35b85b6882b 0x15e2306c6b70cfd) (w 0x1adc0a745798d6e 0x175635b85d4829f 0x16e2312c6b70c49 0x1a942e045b98d4a)))))) (q (q (q (q (q (w 0x184e35286128b83 0x1a2fdc6a50bf5 0x1a2c2ee40078d16 0x16a632b85a88bbb) (w 0x18522d8c6570b61 0x195c32846158cae 0x160632b85808c5b 0x16f22f0c6570bc1)) (q (w 0x17fc2d545bd8bfe 0x171e2ff85c68b57 0x16ca2cac5ff0b29 0x1eb400645b38bfe) (w 0xb1e163800c8bff 0x3213bc2770019 0x1eac006427384e6 0x9a6134800c8c5f))) (q (q (w 0x3213ac2750019 0xb04006427984f2 0xb36166800c8583 0x32318c74d0019) (w 0x1e5c006464b8f46 0x195e3dc800c8ca3 0x32331c7b10019 0x1dfc00646678f36)) (q (w 0x19ae3d3800c8cd3 0x32336c79f0019 0x1b7c006466f8ece 0x19fe39082d0801b) (w 0x19fa005c00b05a1 0x1ce42ff42d18e72 0x78e06f81e28bff 0x9a2317c7370c5d)))) (q (q (q (w 0x38413c42698e3e 0x17f606c85fc84f3 0x1052313c0d90c4d 0x364312441581b2) (w 0x17ee06c85fa8c4b 0x192a318c7150c61 0x1c94328464b8e62 0x195e3a286568ca3)) (q (w 0x199a331c73d0cc5 0x1c7433446678e52 0x19ae39a866a8cd3 0x19ba336c72d0cd9) (w 0x1b5c006466f8e32 0x19fe4b08200801b 0x26ca345c4e503d5 0x2104133469981d6))) (q (q (w 0x1a8e45281e68d43 0x75c48f46a581d6 0x7a407486b583b2 0x206c35246b783de) (w 0x2c3da46a59166 0x26c40f346bd900e 0x1b1435f89650a8a 0x1b2607584730a82)) (q (w 0x45436bc509087d 0x1c862e881f88dbf 0x1d36246833f09a1 0x127624e817f0a99) (w 0x75428885db03d1 0x144c46682628bb7 0x127624e85488ecf 0x20523bfc339080d))))) (q (q (q (q (w 0x45421d47979056 0x17a433b84228f37 0x3ac36481e709ba 0x1b2636484e108e6) (w 0x1923cfc4a10ab9 0x24720d1c1990346 0xada3d1c34f069a 0x173409947a78662)) (q (w 0x215446e81e88f57 0x259c2be47ad9166 0x1ec6080812c8afb 0x234a3dcc03100d9) (w 0xcac15e4841879a 0x13d41bc43218642 0xffc44c84c2919b 0x13042ac83fc9133))) (q (q (w 0x247e0dc8266923b 0x258623084630979 0x259e06a80d30259 0x14cc1f283551251) (w 0x199434e891c9253 0x17843418488923b 0x210442583fa9363 0x7e2425c3a7079a)) (q (w 0x162435749b383ba 0x281e42a835e9383 0xfea504c3a706b5 0x2322505c3a7079a) (w 0x19341dc4a0d874a 0x283e1c583b98ba6 0xddc29383c90abd 0xf9c1f286bc9423)))) (q (q (q (w 0x4cc20f84c29427 0x285e27081f6942b 0x128c29883ad113d 0x21042b0855f07f2) (w 0x286e08381fa9433 0x19250ec4710975 0xffa50fc04d008a 0x108c3974a218656)) (q (w 0x20a2511c0d301b2 0x19642e88829906a 0x11cc2104a258cca 0x9ac13887a10f6e) (w 0x119c2a08808944f 0x14a44e64a2988c2 0x28b6233853e9457 0x150a517c3e706e9))) (q (q (w 0x208431f4a318a5a 0x28d6239863e9467 0x157251bc55904c9 0xd6a51cc1870312) (w 0x158251dc26f04d6 0x157251ec1870312 0x121a51fc46708c6 0x290623085d30cfa)) (q (w 0x61c0c28a171471 0x290e2328422942f 0x151a516c4611459 0xa243394a4582d2) (w 0x8c45184a4788fa 0x292633b86ae9463 0x292e16d82df084d 0x156a526c2fb0569)))))))) (q (q (q (q (q (q (q (w 0x157a527c46708c6 0x294e1228a518a62 0x108252ac4e50841 0x104c2114a5785be) (w 0xff417b855a94b3 0x11845214a5b87a6 0x297612282629487 0x82a4b7c96f0a81)) (q (w 0x2c3254a5f8236 0x29160b58a4494c3 0x4ca531c24b04c9 0x157a4e0c5171382) (w 0x36c1394a658486 0x29a61e4837494cf 0x29ae16a82d90ce5 0x157a534c29514d1))) (q (q (w 0x14c42ae4a6d87a6 0x296052806894df 0x1212538c1010415 0x12a2539c5e10d06) (w 0x184c3144a758d1e 0x8c452e4a77853a 0x6ac0d985d894bb 0x12b408d843a94f3)) (q (w 0x1f54005866694f7 0xff448b82b694fb 0x2a06529889e94ff 0x153a541c34d06b5) (w 0x207c4144a858a6a 0x2a1e29986bc9053 0x20624dec9bd0841 0x214c1ad4a898486)))) (q (q (q (w 0x2a3608281309517 0x2a3e1e983cd0bc1 0x2a461e983cd0c51 0x25fa504c34d1411) (w 0xcb41ff497f906a 0x2a561998a7e9527 0x2a5e1be84f9087d 0x2a661d784730ce5)) (q (w 0x2a6e401800b0cc5 0x9d406f86cd05a1 0x9244144a9d84f2 0x10e40d081209053) (w 0x215c1b14a9f887e 0xfec42b835c9543 0x271612989c49547 0x12ca552c04d00c9))) (q (q (w 0xebc2c64aa78612 0xac417c83fc8b1b 0x28ec3ca4aa98636 0x2ab614a82b09557) (w 0x1502421c84307f5 0xc341544aaf846e 0xe0c2904435886a 0x19843584ab18a06)) (q (w 0x1c2d1807c9567 0x2ad619983fc800f 0x148255bc07b0215 0x14a44704ab98ace) (w 0x15a42a448e188e6 0xe142828ab89577 0x2afe2458548957b 0x219a560c50913d9))))) (q (q (q (q (w 0x944ef48678702 0x2b0e4fe856093bf 0x1b2a562c4710841 0x1692491c5291246) (w 0x159429045a58662 0x2b262778378958f 0x2b2e01e80c5011d 0x2b36260897107fd)) (q (w 0x227a567c4970a9d 0x157c17d84a50a62 0x207441a836b0ac2 0x1404225851e95a3) (w 0x10e44cd843a95a7 0x2b5e12989ae95ab 0x147a56cc4170855 0x105c2144adb88a2))) (q (q (w 0x47c4dd4add888e 0x2b6e2b28ada95bf 0x1404223841715a9 0x1404223851e95c3) (w 0x2b96251855a95c7 0x128c14b82fd0605 0x2b6a17ec835103a 0xd7a181c48b1076)) (q (w 0x161c1af4ae78cea 0x8e452282668b0f 0x2ba641f855c948b 0xe441ae4aeb8a52) (w 0x29242874aed8716 0x144c40f86a69493 0x13fa578c1f915df 0x7540f44af3882e)))) (q (q (q (w 0x2bde12481f895eb 0x18aa364c2370d91 0x187c1594af98a52 0x28ee1d78a3a95f7) (w 0x20ae1e882491055 0xcc43d7844b0f49 0x187c135826d0562 0x2bfe066840a95fb)) (q (w 0x9844a3c9470ab9 0x1a7c30186cb0d72 0x9bc0ea82370c56 0x2c06124852904e2) (w 0x1e84581c4a115c1 0x1e944b98b058ac2 0x7a2583c61f0da2 0x9b44b44b099176))) (q (q (w 0x33c2044b0b84d6 0x2c3e02c80b6961b 0x26aa588c1c500c9 0xc6415849ab87be) (w 0x4d421d4b13881a 0x2c562838378826b 0x2c5e138826b125d 0x5f407e4a499492)) (q (w 0x2c3e1f18b0e9633 0x7a2390c7210c91 0x26b433d4b1b92ca 0x9bc293869e935b) (w 0xcec2074b1d84e2 0x2c864b2867a963f 0x2c8e34f85e303d1 0x23c2592c5010a39)))))) (q (q (q (q (q (w 0x6dc1324b278d8a 0x2cae0ea862a9653 0x147258bcb170e95 0x2cbe2808b2d8896) (w 0x7aa598c4471649 0x18e41af4b3392ca 0x1bec1f0879d15fa 0xdd43ca826b04de)) (q (w 0x1bee1c18269054a 0x1e9259ac2a106e9 0xc4425946fb8df6 0x2cde21f8439023a) (w 0x140c1bf856b0a39 0x2cee1c183789673 0x2cf627c82a50a06 0xdfc1ba8b39166d))) (q (q (w 0x21f259fc503054a 0x15943db8a3b0d5a 0xdd41e4851d0f2a 0x122c21546ad8a06) (w 0x1ab61c186ac9477 0x1ab41c18b3706e9 0xa9459e8b3f0f3a 0x9a43be86fb0f4a)) (q (w 0x126407e46ad8a06 0x2bf43634499885a 0x1d92363c26f04da 0x2b8410987a1162e) (w 0x1b4412485610942 0x148c32086471036 0x240c1e886c70a02 0x1d9237dc26f04da)))) (q (q (q (w 0x15ac3db87af1602 0x1bee37d879d0ace 0x14743388447144d 0x9bc3db85290d3e) (w 0x2bf60ea850104e2 0x8b42a683a51555 0x259458e88c503ce 0x24bc33d86710cf2)) (q (w 0x111c3a587a101d6 0x9c4135851d089e 0x1d9457e81d50a02 0x2aac59687ae9557) (w 0x1ab43cc877d0df6 0xe143ce46fb8a02 0x9244978b049557 0x1b4410987650e96))) (q (q (w 0x1904323851f1036 0x9b41e885cf0d8e 0x1e64280827104d6 0x2bda363caab0f2a) (w 0x25d44974afd83aa 0x1ebc3a587a11616 0x9ac225844f088e 0x25a43d74b0184e2)) (q (w 0x159443e87b692d3 0x191c30f86d112d2 0x9b41e889030c8a 0x1b1c3cc826b04de) (w 0x2aac37d877d0d5a 0x2bc2356c7a50df6 0x9bc43746c789c2 0x13d41bb46fb84d6))))) (q (q (q (q (w 0x27942a8477d89d6 0x1bee37d879492d3 0x1ab635689e58f66 0x2cd2555c0cd0821) (w 0x60424f4af187be 0x2c1620b842c8303 0xd7a46bc3db11ad 0x9241304b099612)) (q (w 0x2c5e06383ec9617 0x10224a1c2391285 0x130258ec3c30186 0xe8a596c1bd066a) (w 0xd541bb4b3d877a 0x2d0e22785229683 0x13025a2c2131561 0x1a5c25f4b478372))) (q (q (w 0x191c1988b06897f 0x9b41b587950c8a 0x148a583c3d104de 0x140c22783830426) (w 0x213642685609693 0x2d2e1a1804700d9 0x10ea5a6c117028d 0x8442914b4f8242)) (q (w 0x2d4e080813096a3 0x2c662168b190851 0x8444f24b5589f2 0x2d664cc87a496af) (w 0x11c42614b5b93ca 0x2d6a5afc54f16bb 0x2c1a5abc6ad16ae 0x131433f87af0486)))) (q (q (q (w 0x1e6428f8ad502fa 0x111c56e842d0f3a 0x1ea410883850706 0x105c356850916ae) (w 0x15a444e4b0793ca 0x2d6e285820a96af 0x1e925b0ca650401 0xd7c3ca4b07960e)) (q (w 0x2414319826b04de 0x147a482c26f04da 0x29243a54b638aca 0x84410687650f66) (w 0xb41544a498d5a 0xddc1bc830b086e 0x2d9610284fd0a46 0x148c3b28b010f49))) (q (q (w 0x1e8452486ad0a16 0x1bec3d98383160e 0x1d9237dc9050f32 0x19dc36089cd046e) (w 0x15ac3d78529144e 0x141458387a10a42 0x1e7455e87b7070a 0x279435682110df6)) (q (w 0x1e8608a82068df7 0x142c01280271591 0x29260e981e8944f 0xf242044b01840a) (w 0x2d665ac8292960f 0x2d9e3ce83850df6 0x2d9a5b4c44b16c5 0xe0c5ac4905920a))))))) (q (q (q (q (q (q (w 0x279437d89050f32 0x241605c808e8df7 0x9ac108886f0f65 0x9bc3ca86ad0df6) (w 0x5ee0bd80fc8df7 0x19424f2c0fd0855 0x9da5acc7c50016 0x141c1ba8377054a)) (q (w 0x11441c18b5096cf 0xfcc48d4b6b8a16 0x924294888911ea 0x66e0cd84b29113) (w 0x10ec21e8507054d 0xb7c1c582bc9237 0x934127889e96db 0x2dc60bc80fc96df))) (q (q (w 0x15242798b738856 0x2dd62b2848b113a 0x1b525bbc4170dbd 0x8f45424b798176) (w 0xebc35d4a8582c6 0xeec1aa88d68d77 0x5fc10f816291af 0x7a20bfc54d0a92)) (q (w 0x4c00346b58d6a 0x7a40f781d503b2 0x2dee1c08374800f 0x3da5bbc44916ed) (w 0x16042dc807b1436 0x9025bec5d90bae 0xdba120c15102b6 0x174440e81fb0042)))) (q (q (q (w 0x2dfe03d86b30d4e 0x1cca5c0c4470e65 0x115c2b84b838a02 0x2e1e1418424970b) (w 0x1cbc5c4c0d901a6 0x2e3608d89c29717 0x2ac25c7c4710845 0x6e44b34b918ace)) (q (w 0x35c06a88fc9727 0x2e0e5c1851e972b 0x1cca498c93106d9 0x112c3994b97889e) (w 0x11c4116854e9733 0xffc26186a1074a 0x2e6e0de83370176 0xfe25cec2dd0561))) (q (q (w 0xba41484b9f874a 0x35c1a5862a9743 0xf442ad4ba381b2 0x1b2c43d4ba58a52) (w 0x2ea62428540974f 0x2e8a5d5c33307fd 0x144c3548ba38a52 0x2ebe18682a6975b)) (q (w 0x190c38d4bb18876 0x2eb65d687229767 0x1c8c5ca8ba30be1 0x34c06b81ec9747) (w 0xe1429241ed8e2e 0x14145c0851e976b 0x1cfc5d1871b0422 0x2e6428f4bb7975a))))) (q (q (q (q (w 0x2edc397858d0e76 0x34c29083850e56 0x1cfc28282110e46 0x16365d1871b175a) (w 0x14a434f86b91399 0x36406b856b0e76 0x7b61d781ec976f 0xd2c5db8bb98e56)) (q (w 0x2eb439f8717046e 0x2ee22c6c58d0e46 0x1c8c38b8237070a 0x148a5dbcbad0e7e) (w 0x16343978bb71702 0x2eb439f82110a0a 0x148a2c6cba30e36 0x23225d1c505041e))) (q (q (w 0x2ddc39748c9845a 0xeb45104bad8e66 0x34c06b886c9443 0xfe239fc73f0e2e) (w 0x111c5c5486d87a2 0x149c34f86710e66 0x1cea399c0d901ae 0x1cbc4ed8b939726)) (q (w 0x8b42a683a512a2 0x22cc42a858903ce 0x35c5ca85f10bea 0x190a5cac71701a6) (w 0x354293862b0be2 0x2e5438b80d901ae 0x3662c687430696 0x2e5639f82130e26)))) (q (q (q (w 0x3643898b971705 0x147a06cc73f172a 0x2e0e282820f172e 0x1c6c4d2c5051349) (w 0x288a5cac73f01b2 0x8b42a584711702 0x172c459881b03ce 0x1cec0dc873312ce)) (q (w 0x2e0c3898b951732 0x34c06b80d90e36 0x1d0c39f87170696 0x35c0f540d98b1a) (w 0x259a399c71701a6 0x6e439985e90b12 0xa0c5d6473b8e76 0x173c1af871b052a))) (q (q (w 0x207c40e88c50c86 0x35439985e30bd6 0x1cec38987170696 0x3642b385650e56) (w 0x3662c687430e7e 0x2d422c6c2111579 0x364391473b8a0a 0x288e183841081b3)) (q (w 0x2e3255ec52f0c55 0xb5c2614b518a12 0x7841154b8185be 0x1d0c11b81ec8457) (w 0x2ce439587170aca 0x2d1406c872708ae 0x1c9a0f6c0d90e4e 0x2e2a5a2c0d90706)))))) (q (q (q (q (q (w 0x19dc5a2851d08a2 0x36439385030bd2 0x24b412c8966968b 0x2e2433d85d10b9a) (w 0x844228871b0e5e 0x79c1c18ab10a3a 0x34c06b80d5168a 0x1c4c06c87270a06)) (q (w 0x2c9a069c71703da 0x1cac4b28237075e 0x15942b587330e86 0x34e391871701a6) (w 0x2e4a06bc91d04c9 0x34e2f4858901a6 0x1c5c06a8ba31765 0x11cc11b88f281ab))) (q (q (w 0x178c40f80d483db 0x2e2a06ac0d30e26 0x35238bc72308aa 0x1c5c06c87270706) (w 0x17a433b80d30e26 0x8b450640d38e66 0x366577892c81ab 0xa42389c175039d)) (q (w 0x15442148717878e 0x136a38dc9db09e6 0x25a2391c491067e 0x14e427f47278782) (w 0x8a611481e3012a 0x189a069c0d30e7d 0x9c42fd462784e2 0x17f613885fc8bf7)))) (q (q (q (w 0x189220ac2710829 0xbbc0c0427184e2 0xbbe2808ad48303 0x2bca312c5091389) (w 0x1594181472b8a02 0x1cbe28588a08607 0x291a399c46116d9 0x142c564473f8766)) (q (w 0x228623089b08e87 0x110217ec3d705f9 0x29aa21ec43d09da 0x11445ba444185ae) (w 0xbf618e82fc923b 0xaf24b3c0eb111d 0x24e24b4c3a7075a 0x206c352895101aa))) (q (q (w 0x35628a86a910aa 0x1a7a4d8c2ad0849 0x7cc2c289c58bfa 0xdb4409829900f2) (w 0x1ab440e883506d6 0xd72506c0d303e2 0xa0c1428a0d0c66 0x11cc2544a0d8696)) (q (w 0x13a4180868f0bfa 0x7cc10b824f02e2 0x293c29f8543052e 0xdac1b688130ab6) (w 0x231440e88350d86 0xd2c506835b0c66 0x3d40f541f381a6 0xa0c493835a89d3))))) (q (q (q (q (w 0x83c28f49278696 0x72c26d4a0d8a0a 0x22ec0f744db8926 0x291e25582ee9177) (w 0x1c6a535c45716c5 0xa4238dc5650916 0x115c5064ac985ce 0x7ac590842495ab)) (q (w 0x85c10c81f695df 0x29863f78a608433 0x51a579c5e10c4d 0xffa590c0410226) (w 0x7ea559c50f1566 0xd6a0fdc07903ba 0x208442a83b312be 0x2d160b380f892bf))) (q (q (w 0x2d8e19883330dd9 0x1094210816f090d 0x8dc4444b6d89c6 0x288c205488983aa) (w 0x2dd61e2854e9447 0xe461c6839107f1 0x2e0e0c2818f0981 0x2282572c4df15c9)) (q (w 0x2e2625d84c102d6 0x1fa5c5c2390a85 0x2e360fc81f7003a 0x227a5c9c02706e9) (w 0x109421182dd08ee 0xf542ad4b9581a6 0x1b1c2ae4b978a5e 0x10241d288ce9733)))) (q (q (q (w 0xf541eb889e919f 0x25e43584bad81a6 0x182c13049798a26 0xb5c1fd4bb38d8a) (w 0x159428e4bb787fa 0x19cc3544bb98a06 0x256e069895a9777 0x1ada50cc0d31431)) (q (w 0x34c2ba46b781a6 0x15e606985788aeb 0x16123d1c0d30f45 0x34c2bd458581a6) (w 0x160606985808af7 0xc022ecc0d30bb1 0x34c2eb430181a6 0x15fe069857e8baf))) (q (q (w 0x2a020a7c0d3029d 0x34c44f4a8181a6 0x29e60698a78913f 0x2dba568c0d315a1) (w 0x34c0034b6f81a6 0x1ad606986b4800f 0x23c2069c0d316f9 0x140c5634b7d846e)) (q (w 0x1040898148977b 0x113c22a87ea977f 0x2f0e28087889783 0x10825e2cba30a46) (w 0x1eea5e3c89f04fe 0x15943e34bc98706 0x159456a4bcb8f96 0x16042e2810a95ab))))))))) (q (q (q (q (q (q (q (q (w 0x12a42bd8688979b 0x1a2648182fb0532 0x2f3e22b844f0ff5 0x10ea5e8c4f1040d) (w 0x2f4e20b81150892 0x2f563e780eb0ea1 0x13525ebc3330de1 0x43c0b144b5896a)) (q (w 0x13ac27b8535040e 0x32c021808e97b3 0xf5c2b04bdb8dde 0x2f7e19888de97bb) (w 0x2a8a5f0c3310981 0x15821e5c3cb074e 0x1040474be387a2 0x19b25f3c7b517cb))) (q (q (w 0xaf25f4c7e30016 0xa5c1584beb8b0a 0x142c1bb4bed8636 0x2fc607581ea97df) (w 0x13dc2a44bf383aa 0x17e606e85f897eb 0xed62e9864d0769 0x128c2ad82f50975)) (q (w 0x1abc34b86a7106a 0x21be141886e97ef 0x2fe61eb829706d5 0x10fa443c579110d) (w 0x2fee2838117054a 0x24d25fec1890951 0x14141008205021e 0xb942044935841e)))) (q (q (q (w 0x9f45f54bff85da 0x1e8628487a09803 0x1542601c101139d 0x4542214c05878a) (w 0x259442a858a980f 0x152a2c5c6b30d52 0x10ea604c46908de 0x14245e94c0b8202)) (q (w 0x20d41e88812981b 0xa9a607c50f0d4e 0x10c43f74c11804e 0x2ab613d8aac9827) (w 0x225a3cdc5090f35 0x4ca60ac92d0252 0x4ec09a4c1781d6 0x10e209ac46d08d6))) (q (q (w 0x11ac09dc43b005a 0xa9c2214c1988da 0x307628a88069837 0x7ce29483d103e5) (w 0x227a60fcc091015 0x3ac0f7447b88f6 0x26b64d684229843 0x75409988ff03cd)) (q (w 0xf8438548ff81d6 0x3096284820a9847 0x14a441283af0f89 0xb141678a6108e6) (w 0xe460b48258596 0xb2c162844514c2 0x55c4f24c27859e 0x18aa614c46d08d2))))) (q (q (q (q (w 0x1e41b64c2b86a6 0x30be015899e985b 0xbba618c029133d 0xa9a619c46d08d6) (w 0xe94385840907c2 0x1dd411b80d10d56 0x7440e783450596 0x201c294815d02ae)) (q (w 0xb2c1b282a6986b 0x15a461a880a986f 0x30cc234834509a2 0x30640ab81cf03a2) (w 0x233a61ac46b02ba 0xf2405c87c50696 0x1f54124887d1102 0x30d428485070f1a))) (q (q (w 0x144c35388350352 0xd1426885691016 0x30cc403846b08d2 0x5740ab81cf03a2) (w 0xf2405c8224919f 0x21f401488810e16 0x14243c681210492 0x6a42368439087a)) (q (w 0x202c28986a7106a 0x11a41a284d10ad2 0x744619880708d6 0x30d60ae8157039e) (w 0xa9c61cc02b0449 0x57428485070e16 0xe043ea4c3b8596 0x101461d8c19186e)))) (q (q (q (w 0x134461a88cf0806 0x744234846b068a 0x100e0ae8157039e 0x11a413d82831825) (w 0xa4489870a880b 0x141c12a812107d2 0x11ac21c843d0a12 0x11b416782cb02c2)) (q (w 0x5740ab81cf0806 0x5740608c3882c3 0x40438588cf9236 0x11ac1b2890d07d2) (w 0x1f8c23682cf0596 0xa540ab81cf0806 0x73e0ae878d02c2 0x1f5428382a5169d))) (q (q (w 0x11b40ae846b039e 0x30a43f7416182c2 0x1734096877501d6 0x1d6c0d485170d66) (w 0x10ec0808c33100e 0x11ac23681610a12 0xa9439c827482c3 0x4b40758774839f)) (q (w 0x110c08f85fe8807 0x1424236846b039e 0x8b411b8c1e839f 0x2436443836e8e73) (w 0xd2c489c28306bd 0x1f543f787c51237 0x110c0808402969f 0x1aa442a8b4e8807)))))) (q (q (q (q (q (w 0x201c22281cf0a2a 0x55c0e881610896 0xa0c43841cf82ba 0x1f542838402969f) (w 0x6a4236846b169e 0x201c28886b30b9a 0x58422287ef0896 0x1d6c0ae815703a2)) (q (w 0x304e42a89128807 0x1fbc225886f100d 0x5740ab81d1088a 0x4a447e486f82c2) (w 0xa0c27384e3084a 0x100c14a82b310de 0x206c35985d10506 0x144435886210d52))) (q (q (w 0x112c40381cf0f1a 0x7440b084450fde 0x1f143ad815d02ae 0x5862278c1c82bb) (w 0x10ec08a88930f19 0x6a41e887d50a0e 0x11ac177880702ba 0x10144bc41cf88da)) (q (w 0x141c09a8439052a 0x73c1fa83d10faa 0x11b423582ef100e 0xa544b9413582ba) (w 0x1ac42218621039f 0xf443ea850f0a0e 0x200c198846d08d6 0x113409c88070fde)))) (q (q (q (w 0x1f1409a844f0892 0x202a09ac7e302ba 0x130c1d284730a92 0x1abc330869707f2) (w 0xcc42b9850f0d62 0x113440387ef1006 0x11a4237844f0892 0x4d43f1815d0352)) (q (w 0x11b4235879a8807 0xb2c467843c880b 0x220405d86eb0e16 0x201c202878d0492) (w 0x11b4235840305de 0x1e6e0ae87e30352 0x1acc35385d112fd 0x404467c51310df))) (q (q (w 0x1e3409a82490f36 0xbbc403815d080a 0x4d6236846b0806 0x8b411b8b751015) (w 0x11a4237840384c2 0x1acc3ba860b0352 0x1e6e12481350a26 0x4dc291837f054d)) (q (w 0x113c21d8c190872 0x11ac3cd88070a02 0x4d40ae846d0596 0x25fe27783768f37) (w 0x90c3ba860b0805 0x201c28782010d66 0x454202844f027a 0x11bc09a879b0f1a))))) (q (q (q (q (w 0x4d60ae81a908d2 0x100e09a83c916c1 0x137c201887b0f19 0x1a9c40e883506d6) (w 0x113c09e88070a1e 0x4d414a83c902ba 0x100e15287d5005a 0x1a9c40e883510d1)) (q (w 0x140440382490a26 0x100c202843b0f1a 0x11ac01682a50faa 0x4d41e4815d08da) (w 0x5b40a74403852a 0x42c5ca879b8b7e 0x128c25284dd0a5e 0x294c2b0887b003a))) (q (q (w 0x92443788291616 0x4940d487a908be 0x11243f781350792 0x1aa440d86b30c16) (w 0x200c0b086a7106a 0x233a0b0c15d089a 0x4d41e488698492 0x11ac236843b0202)) (q (w 0x148c40348cf8a0e 0x58421d8137119e 0x141c0ae846d08d6 0x99209bc13506e6) (w 0x143c359860b120a 0x4f440382010486 0x454202844f027e 0xa9c1b981370f1a)))) (q (q (q (w 0x5740d482cb0806 0x14246034137826a 0x10f209ec46d08d6 0x4f43c6846b02c2) (w 0x21a4403413f82ba 0x40409c84390a02 0x11ac09e878d027e 0x4d41e4815d08da)) (q (w 0x80209ac7f9026e 0x5c42114137841a 0x8d4180413982da 0x211c130413f845e) (w 0x79c07587ee82bb 0x14ac1d5853e82c3 0x10160d488808807 0x1fe2434c3af16f9))) (q (q (w 0x233e235846d05de 0x7ba5b0c5010ff1 0xcc44364b7d81c6 0x10844ba82b0980f) (w 0x1d6c22787f892eb 0x112c3fc4c1d919e 0x30ce4018c1f919e 0x16242e6860701ad)) (q (w 0x4044bb877481af 0x90c124878d0402 0xdd261acc33183a 0x24541c187c5039e) (w 0xf241e886050faa 0x1fbc61a88a704ca 0x30740dc833101ae 0x233c3fc84471866))))))) (q (q (q (q (q (q (w 0x11dc23a889e81af 0x229e56585fe839f 0xe9405487b9124d 0x146460485490f8a) (w 0x11a423787d5114e 0xb141a388cf026a 0xcc416583ef096e 0x2ec37580b91866)) (q (w 0x229a3dcc0d70e16 0x1c2c05d86eb0706 0x1ee440540d781ae 0x30cc19887ef104a) (w 0x35e06b87d507a2 0x35c3dcc4470ff1 0x254c4a840d7919e 0x1dd2453c53f104b))) (q (q (w 0xe1455c880b0d92 0x30cc06b87e30fde 0xca426140d7983a 0x1ee45b080d69813) (w 0x3ac0f340d7919e 0x1fe422381608f73 0x27320b0c6031166 0xac1544b619766)) (q (w 0x6e40b08260983b 0x1ce40ea8c1f1006 0x1e343ad87750492 0x35c28d82110426) (w 0x184c14e40d7919e 0xa0c1d58a8282c3 0x233e2bf867c8e73 0x307e07381b30265)))) (q (q (q (w 0xc9c15b82db07fd 0x30d61228a6e9867 0x30de17a84a30981 0x30ee2eb81070af5) (w 0x130a4a4c1b91291 0x6e41304c3d8372 0x14ac1c5853e987f 0x14b411985409883)) (q (w 0xec444f4c43913e 0x1fe414a813c988b 0x311e1168b74827b 0x8b42a84c4984c2) (w 0x5a444f4c4b874a 0x313e08a8200989b 0xff2628c1b504c1 0x193c1db4c538642))) (q (q (w 0x193e1eb85dd8bba 0xac262ac2df0975 0xb6c2ee4c5784fe 0x316e1d683fe98b3) (w 0x31762368469085d 0x12ea62fc14f0b7d 0x208423c853f05ae 0x318635786970d52)) (q (w 0x318e17a82f90561 0x129462fcc5f0215 0x319e061870a98cb 0x31a612582450bb1) (w 0x15ea635c05b016d 0x4b4098807b001e 0x2ff40c781fd03f6 0x18a42ea86870952))))) (q (q (q (q (w 0x17342e887a908be 0x31b61a5895e8d0f 0x17fa637c2850b09 0x1fe2638c08f1726) (w 0xd1437581b7184e 0x11ac2b484d309ae 0x10ea613c13508d2 0x24cc08087f90a12)) (q (w 0xa4462e87ef08ba 0x35c23682c508d6 0x31ce3ad86b30b9a 0x2bc63ac09f16e9) (w 0x142408f84430056 0x11b4234846b08de 0x90c38585ff0ff2 0x6e462487e31016))) (q (q (w 0x8343ad8c271006 0x1734305846908de 0x1f8c3ba85110d66 0x312640580d7100e) (w 0x4940dc80fd18e5 0x31ce25b877502ae 0x134c3ad844d0ff1 0x11a42358569184e)) (q (w 0x144435985cd026a 0x202c06b88070eea 0x10407f8140984f 0x142408f8c190892) (w 0x55c63987f90eb6 0x35c4038511026a 0x309c4018c490bfe 0x176c40341578fc6)))) (q (q (q (w 0x11a42378c4701ae 0x1e343f187751016 0x55e3f18c6702ae 0x1c2c1f08c2f16f5) (w 0x31942b04c198486 0xaf41d587c4984f 0x2eb4180855b0946 0x117c130824b048a)) (q (w 0x2eb2623c5290f52 0x12e42ad855d048a 0x117c4a18c470362 0x150447882df0f52) (w 0x30943fc4c478a52 0x98412181310202 0x144435985cd0c16 0x1ada624c0d7100e))) (q (q (w 0x117c632c1ef01ca 0x54130824b0f52 0x6cc51c86b698cf 0x117c2ff801518ce) (w 0x1acc4b2860b0f52 0x1a9c41a82370a52 0x35c40387750a22 0x31ce1068c678eb6)) (q (w 0x1fe2633cc6702ad 0x31de1218c4f989e 0x31e62ae8bfd04c1 0x2fe42f0868d18ee) (w 0x117c3e2834b0756 0x23c416f881d0f52 0x311c63985290a82 0x20843538835046e)))))) (q (q (q (q (q (w 0x1444359860b0d52 0x55c06b88070eea 0x6dc1304c4798ce 0x83460c86eb0eb6) (w 0x31c42ff856d068a 0x334611840b0812 0x182c62387d50702 0x23c41d2853b0d66)) (q (w 0x14443548821046e 0x35c40387e30eea 0x176c3c647e382ae 0x1dd40ab82370fc6) (w 0xaf20abc0d7100e 0x312c35047e385f6 0x19840ab846907f6 0x35c40385170d62))) (q (q (w 0x2b441958a189833 0x98425282350f8a 0x117c40c85611082 0x20d40ab83d10f52) (w 0x1bac02685fe8657 0x55c60c8c238176 0x128c6224c19816e 0x2e9447883a9128a)) (q (w 0x30644058529046e 0x15cc19582430496 0x1ea422f84b70372 0xb3c16583ef07d2) (w 0x2084359860b06ca 0x1dd435886610d52 0x145c353883514a6 0x55c1e880d7100e)))) (q (q (q (w 0x308c0ab432b8eb6 0x1f14505889e9833 0x55c3d4845f046a 0x227c297895a9847) (w 0xc6c61186a10366 0x2dc60c83fd176e 0x1ea422f82430496 0xb3c16583ef07d2)) (q (w 0x294c358866106ca 0x201c28b86a7106a 0xcac0ab83d101ae 0x26c2165c7750eb6) (w 0x4043f7898501d6 0x142421c8443088a 0x240c26e82950ff2 0x11b423588190abe))) (q (q (w 0x206c35985cd07a2 0x1a9c41a881d0d52 0x35c40381570a2e 0x200c3ad87750596) (w 0xa0415b42cb8656 0xbec3438689064e 0x210460a832b1206 0x1e408188190ac2)) (q (w 0x1e3441486430492 0x1d6c38580bf0596 0x25942e883d10f52 0x1a9c41a881d0d66) (w 0x55c28b86b10c42 0xa063ba80d7100e 0x240a165c20d189d 0xb2c1218819027a))))) (q (q (q (q (w 0x20d440e815707a2 0x3bc0f3413d8d4e 0x16fc0a78579046a 0x1ec2b0818f0216) (w 0x20a4321824900f2 0x294c3d4845f03aa 0x3be0ab83d1106a 0x494077813d0f19)) (q (w 0x1acc4b285d10502 0x35c40385170d4e 0xec454940ef8eea 0xa0603d857a827b) (w 0x17f431583910579 0x130c251855505be 0x3ac1988be107f2 0x55c3d4845f03ce))) (q (q (w 0x3a401a857a859f 0x82c6248101025a 0x175c16781d303b2 0x142c3d4845f0602) (w 0x1aa412180ef0faa 0x1ac433089650b9a 0x1acc0dc86af0d2e 0x145c353883514a6)) (q (w 0x92c06b88070eea 0x4b40e98a70859f 0xcae4b285cd03ce 0x6e419580e5059d) (w 0x90c07787d50a16 0x201c3ba85170d66 0x83458042cf81ae 0x1acc4b282cf0eb6)))) (q (q (q (w 0x3bc3ea850b0a2e 0x90c06b88070eea 0x11143fc42cf9006 0x3ac3f78c290723) (w 0x1d6c3ba82cf0d0f 0x6cc52d895a8d13 0x79c19584e104ba 0x1f54285845f0d12)) (q (w 0xb3c25b824301de 0x1a9c41a86b312ca 0x55c28b86b10cc2 0x1d6c06b88070eea) (w 0x79a165c2430596 0x20d44b288d50d0e 0x9840dc88030d4e 0xb2c28b86b30c16))) (q (q (w 0x1d6c06b88070eea 0x17fc0e9872e8597 0x145c359896503d2 0x35c40380ef0faa) (w 0xb2e3ba82cb041a 0x984496812703cd 0xb3e30585d112ca 0x35c40385db0ee9)) (q (w 0xb2e165878d0657 0x3ac141868b125d 0x1aa440d86b312ca 0x1a1e06b88070a2e) (w 0xfe419883911005 0x11bc614854f074a 0xe460ab822d08d2 0x202c1c886870fdd)))))))) (q (q (q (q (q (q (q (w 0x145c3588661046e 0x201c3ba82cb0f8a 0x24da1c8c75b01ae 0x44c397814103a6) (w 0x11a60208135041a 0x1a042eb8b83090d 0x1e8c210857b0636 0xd7c1d684e3069e)) (q (w 0x1fbc141894f09d2 0x24b444780e318ba 0x11a43c6824903aa 0xb142ff80150522) (w 0x3bc3ea87a908be 0x174411b822f046a 0x206c42a86b312ca 0x145c35786970d52))) (q (q (w 0x35c40381570f8a 0xe443ba82cb058b 0xe4614188528597 0x117e5ad84fd06f9) (w 0xf243858c31185e 0xb2c07787d50a16 0x2ca2237c2430bfe 0x27403246818176)) (q (w 0x17fc01e804d0162 0x2fc16583c9026a 0x11bc34086eb0e16 0x201c28b86b30c16) (w 0x4d60ab875b01ae 0x110a0abc34906b9 0x1fe42ff8507054a 0x1e34124892d0202)))) (q (q (q (w 0x1acc2e88775026a 0x1f54236846b0a2e 0x4d606b880701de 0x17fa165c3af11d9) (w 0x4d407787d508d2 0x201c28b86b312ca 0xb1419540d781ae 0x4d43ba80d70f1a)) (q (w 0xa2452b835a81af 0x4d61c7869e81df 0xf5c1b582fb10c1 0xaee15d83b6858b) (w 0x29ba195c8551235 0x6e463483d717fa 0x11fc2a0446994f2 0x4cc0c2810c88d7))) (q (q (w 0x84097446d825e 0x3e40a681de88df 0x153c293855a83bf 0x1a1e2968ba88bff) (w 0x432344c52d0a81 0x2d1407c81310296 0x12ec400468b88da 0x1a1e11886868dd7)) (q (w 0x1a2a385c2490ab9 0x15e42c085bf0b76 0x4bc5a281308e5f 0xaf414c85848eb7) (w 0x11842338aae8eeb 0x293c17d889e8f1b 0x21123d4c26d10c2 0x6cc23447c58832))))) (q (q (q (q (w 0x14a463682bc88d3 0x293a3eac3d507ae 0x1fe635387ef906a 0x200e11a80f103dd) (w 0x157c2b0838f0fc5 0x1ea23f1c58118d2 0x1ea643089d70326 0x1a2a235c23908d5)) (q (w 0x174c31485b50b82 0x1a7c0fa875a900f 0x16d42e3868a83eb 0x10f220ac4150bfa) (w 0xe3c40345b591ca 0x1cbc03884150d3e 0x16ec1c781f4882b 0x1a1c0a741f58bfa))) (q (q (w 0x6e423685bf0c1a 0x4cc09781850366 0xe3e16d80110026 0x1836142829717d5) (w 0xd2c14282970829 0x145435985cd0d4e 0xdac156801f05b6 0xd2c28a86a7103a)) (q (w 0x16040fa441593a6 0xd2c142860d0b0a 0xb6c00f8079055a 0xdac35985cd082a) (w 0xd2c28a86a7103a 0xd741af86fb13a6 0xd2c28a86a910aa 0x6e44b041f5969e)))) (q (q (q (w 0x1a1e3fc8514882b 0x16143f141f583ea 0x86e10d869e8e5f 0x8123f1c11f087d) (w 0x1fe6275852714ca 0x201e026803d005d 0x202e23384650d3d 0x214e072823503dd)) (q (w 0x7bc099825911a9 0x1cbc008801303d6 0x1cbe1af885305b6 0xbec472c52f0579) (w 0x221a497c5610abe 0x20741b5801f0df6 0x145435389d30696 0x964180892e9363))) (q (q (w 0xbec2ee42598356 0x295e2af85610a5e 0x1704156810d0261 0x96452b824b0bae) (w 0x234a538ca5304b3 0x394413860d049a 0x75403c889701d6 0x20d435989650ba2)) (q (w 0x1a9c40e836b003e 0xd741af82db13a6 0x145435488550696 0x76412c81e891a7) (w 0x234c52988530e5e 0x1acc4b285cd0df6 0x274c40e836b003e 0x1a9c41a8a4f0a76)))))) (q (q (q (q (q (w 0xd2c1ae835f05b6 0x96628a86a910aa 0xd7412c80030e5d 0x1acc4b285cd0df6) (w 0xdac00f86a910aa 0x293c4e9834b103a 0x7d428a86a7106a 0x225c07488d284b3)) (q (w 0x2a4e252856091a7 0x294206ac28301a9 0x3944134a51849a 0x29c2594c0eb03aa) (w 0x20741b5801f0b9a 0xd741af82db13a6 0x293c35488550696 0x25940f486a7106a))) (q (q (w 0x1ea2538c5150d66 0x7a453883ab0466 0x3a407289b103b2 0xdac35989650df6) (w 0xd741af82db103a 0x20d435488550696 0x1cba3d4c5150d4e 0x1ea4397c1eb03b2)) (q (w 0x25942e686fb149e 0xdac00f88350d66 0xd744e986a7103a 0x145435488550696) (w 0x118c43088088f53 0x1acc4b288d294e3 0x29c43d488d38a2a 0x1454353883504b2)))) (q (q (q (w 0xba12cc6fb03ea 0x85c2af47a9809a 0x63c2b04a718a62 0xab451e813118d2) (w 0xe9c52785e1113e 0x7a414b8a71075a 0x3a407289b103b2 0x1acc4b285cd0df6)) (q (w 0xd741af881d06d6 0x20d435488550696 0xd74397850f0d4e 0x1acc4b285cd0df6) (w 0x20d452786a910aa 0x1a9c40e836b003e 0x234c4e9834b0a1e 0x20d452786fb03ea))) (q (q (w 0x7d612c850f0d4e 0xedc32682970ba5 0xb7c244425985b6 0xecc1d586288e5f) (w 0xaee15c82ba91a7 0x28024d8c0e9112d 0x2d5c2b4822d16fa 0xa643064a018916)) (q (w 0x18b415d460d84fa 0x121c5208683079e 0x1a6457688531496 0xf3e075834b06ba) (w 0x4ba237c01b08dd 0x11bc1b7801d002e 0x20045008808825f 0xb6c2ee87e10fda))))) (q (q (q (q (w 0xd741af83a504f6 0x1acc4b286fb0696 0xf4428a86a910aa 0xf3c0fa83d707aa) (w 0x1acc4b281f50df6 0x1454354881b10aa 0x11be1f885dc879f 0x214c16d88a10986)) (q (w 0x10541ae835f15da 0x130a20ac1b9186e 0x2e042ee4a0185ba 0xaf2538cc370716) (w 0x1052500c3211402 0x25940fa86fb0696 0x1a5c35488550d66 0xf3e1e785150d5e))) (q (q (w 0xad220ac1e50d3d 0x7642c24b45806a 0x1a640f5828d0e66 0x1cce075835d06be) (w 0xa340ec82f91219 0xd2c1af81eb0e66 0x3ac09780eb0df6 0x7d41a583cf0e67)) (q (w 0x215435989650b9a 0x1a9c40e86a91036 0x1e42ba43cf8a2a 0xedc12c864d06de) (w 0xd7c57683d105b6 0x2074354885506ba 0x202c35989651362 0x14540ea8b7f0d4e)))) (q (q (q (w 0x155c4e2464d8696 0x19340fa490d83f2 0x12121e7c6fb079e 0x6ac33e82bd186e) (w 0x214c35b85750b0a 0x7a40ec81ef01d2 0xd453c8a8c8c9b 0x15fa4d8c5e1113e)) (q (w 0x1214098867d0356 0xdbc5a38017003a 0x26c417c82f505fe 0x13840eb85410c9a) (w 0x8dc42981e91452 0x5c15a464d8a76 0x27161b782f51363 0xd7457683b30c99))) (q (q (w 0x1acc4b285cd0df6 0x1a5c353881d1042 0x145435488550d5e 0xf3e0fa83cf0696) (w 0x17340fa834b0e66 0x206c42a86b312ca 0x1454353881d0d52 0x1cce2c285fc8c9b)) (q (w 0x25943268bf3079d 0x1a2a1e7c5150d66 0x1614038836f055a 0x17842e2846c8c9b) (w 0x193400980110df6 0x178415e85bb0b8a 0x1acc2e6881d0df6 0xd741af82db15da))))))) (q (q (q (q (q (q (w 0xd2c28a86a910aa 0x442e1846c8d17 0x1f444385a30026 0x1a2c17c836f00e2) (w 0x1acc2e6881d0df6 0x1454354885506be 0x16ec0ef40718696 0xbe417a8b4480fb)) (q (w 0x4097807d0bc2 0x2bb416d8071000a 0x2154310835d06be 0x1acc35486b10b9a) (w 0x207437d834b0a2a 0x1dca002c3cf03ea 0x144f84071879e 0x1bec327400580e2))) (q (q (w 0x2bb400286a71016 0xd741af82db03ea 0xd2c28a86a910aa 0x1c617c89c4800b) (w 0xd43ad801d06dd 0x1c42f085bb0532 0xf4400240718002 0x13cc214400583ea)) (q (w 0x4be2ab869e80fb 0x26ca0efc4450851 0x11a4099446d80f2 0x1a342c280130022) (w 0xf5c03885e1057a 0x1744124846d147e 0x20d440e86b30b9a 0x4635886210d4e)))) (q (q (q (w 0x31bc0ee812f08d9 0x42097c34b0c4e 0xd741af82db15da 0x145435488550696) (w 0x125c07e40118df6 0xf3c008800488d3 0x105c0ef400583ea 0x1dc441b87770023)) (q (w 0x35c0b141df8ede 0x155e06b88e282c7 0x8f22d1c0d70cfd 0x35c490423d81ae) (w 0x193e06b89808b87 0x2a113c0d7044d 0x35c0bf400b81ae 0x19fe06b8a8482ff))) (q (q (w 0x17e2345c0d71269 0x35c5ec45f981ae 0xb5e16b82b081af 0x3e210dc1db0435) (w 0xa641b740f982de 0x3e4096475b80f6 0x238e2fd88d281f3 0x1f542f08071025d)) (q (w 0xf5437d83cf0696 0xecc35481f507ae 0x207435985cd0ba2 0x143c35886210d4e) (w 0x1c4410838e825f 0x18841ae83b306be 0x1aa442a8aed0d62 0x1acc2e686a7103a))))) (q (q (q (q (w 0x1bec0fa83cf0a2a 0x2bcc34f438f8696 0x1f542de85c70c9a 0x1c41c783d70a52) (w 0x1acc2e686fb079e 0x1ac431086a7103a 0xecc0fa8aed06be 0x1aa442a834b06ba)) (q (w 0x1c61e787730a2a 0xd2c1ae812f06bd 0x1c428a86a910aa 0xa0c00283cf0ee6) (w 0x1aa442a834b06be 0x2c33540058a2a 0x4be005866e80e3 0x114c07d848f0855))) (q (q (w 0xe3e20f80f683eb 0x79a1e7c2370a8d 0x11dc261464d89c2 0x11245824921836a) (w 0x26060058656926b 0x26ce11782350bb1 0x152a4e2c64d0a85 0x32c36a49f1892e)) (q (w 0x8f42a84a3f817e 0x2a362398426950b 0x2c160e181c902c5 0x2d16129825102c5) (w 0x79a0bcc1790aa1 0x2f25a7c23501e2 0x2c3184b7d965a 0x2e06005866896ff)))) (q (q (q (w 0x1b7a5d4c28d17d5 0x42a5dbc7a109f6 0x6d45384bd9831e 0x1f5414584a906b6) (w 0x17542bc814f0d1e 0x8408585bf0b8e 0x7e40fe818f03b6 0x7f61a5836f1732)) (q (w 0x42a3eac2851801 0xa2c1af4a718b8e 0x42c2df85d50af2 0x21bc29782fb031e) (w 0x92443d80790ac2 0x20d43548855000a 0x20741a5836b003e 0xa2e4e9850f0d4e))) (q (q (w 0x7f25ccc26b18b1 0x20743548855000a 0x1abc34b86a7106a 0x1bec1eb83d507a2) (w 0x1acc2e8824908da 0x12942ae41fd8a1e 0x30065a2813697fb 0x305608b8449028d)) (q (w 0x21541a587d506bd 0x1744124846d0d52 0x7f403d850f0d66 0x2af62fe8abc83fb) (w 0x2d1407d8c150ee1 0x1c6433780411146 0x2ddc4588bd2982b 0x30544ac4bd38a12)))))) (q (q (q (q (q (w 0x1d8c0028747115a 0x1dc260ac8710dee 0x4ba60cc4a1181a 0x7f2611c3dd07c6) (w 0x305414583d507ae 0x12e413041fd8eca 0x15044a28c690aba 0x103260ac529046e)) (q (w 0x3da614c5690672 0x8dc0f7854102de 0x2d144ab8162985f 0x25944108c2e92af) (w 0x14a428786b30d52 0xa0c14281fd000a 0xaf42de83d10bba 0x9ac1eb83d505b6))) (q (q (w 0x28e41304c2f90e2 0x311661789d89863 0xe3a623c23711d9 0x15040f7816f0026) (w 0x129425e438f846e 0x234c2dc838e9893 0xbec1af85291042 0x20741b5883510c2)) (q (w 0xd741a586fb10aa 0x1aa4353896510aa 0x141a5850f0d66 0x1cd21c7cc4503fa) (w 0x2eda625c0df0f42 0x17f43154c4f889a 0x221c11a81d90602 0x964125852f000e)))) (q (q (q (w 0xb6c135834b14ae 0xa0c1428a53003e 0x114c245807c94af 0x295c354407d957e) (w 0xdac41a86b312ca 0xd2c28786a7103a 0x295e0fe8c4513a6 0x8d40ec80f703d5)) (q (w 0x25a400388870b7a 0x9ac0fe800514ae 0x274c00f86b312ca 0xdac5fc8283050a) (w 0xd2c28786a7103a 0x1e438838f188a 0x27620fecbe50cd1 0x5b407b4007800e))) (q (q (w 0x24b45ec8560871f 0x7c4356828a90e3 0x161455e4007800e 0xa2e14282830faa) (w 0x1f52003cc2f000d 0x1c1ae488787ae 0x143c35488550696 0x24b45ec8562800f)) (q (w 0x274e3b980068ac7 0x1fda4ecc1150fed 0x1e2c4ec81d3184a 0x119c354862b03aa) (w 0x1d644e984650696 0x15741218007000a 0x143c353883508c6 0x10fa002c00708ce))))) (q (q (q (q (w 0x10ea003c44f1762 0x25c426049d39162 0x27562b389d493b3 0x72452bcc110291) (w 0x694458830d02c6 0x80422784f10dbe 0x141410381e109f6 0x1c641b28771157b)) (q (w 0x1dc25d8c0050ef2 0x25325d8cbb1022a 0x2c0c3b84bd9889e 0x3ec4be4b038ab6) (w 0x2ec4107877897f3 0x20944784bb1800a 0x3116256843a985f 0x1af262cc3bd0d79))) (q (q (w 0x2eaa62ec33b0682 0xd142084bab8176 0x31b61f186bc98cf 0x30a2637c2890bb9) (w 0x20ac40a4c7187c6 0x29c44b44c7387a2 0x235425184a503fe 0xfc50f41ff8ac2)) (q (w 0x29c62b48abe943f 0x31de24584530855 0x2da63dc49702c5 0x20942a14c7d8332) (w 0x115c2b58524904b 0x7ce1d781f298ff 0x127a640c0410cad 0x320e216842b05d2)))) (q (q (q (w 0x19c2642c3851571 0x2c5c203485b90b6 0xafc16182e50822 0x1a7258bc49d0a92) (w 0x128421d4c878c16 0x2482645c55d1913 0x19c440d8ad10d26 0x215e42b8c068ce3)) (q (w 0x24ac148492192a2 0x323e51c8c48991b 0x2f12648c5f103f1 0x2d0a5e2c789089e) (w 0x2e842154b438a02 0x38c0a34c93885a 0x287e0e38a1e992b 0x11ea64bcc6915a1))) (q (q (w 0x1045a6447b88f2 0x113c31d866f01c6 0xe1463f87770ee2 0x143bc834b0eda) (w 0x1d8c0f989590ede 0x1dc231dc77b1762 0x32661c28b4d9332 0x1d8c64c81f30ed9)) (q (w 0x1de431d877b1762 0x19d41ad463b800a 0x231426e89a08ceb 0x2686239835b0cea) (w 0x1dc2643cc8704c9 0x1de431d856717b2 0xa640ff4c99800a 0x1ddc198824912e6)))))))))) (q (q (w 0x25443b8850114d6 0x174442a861f0da2 0x192432086450c8e 0x1ab4092834b102a) (w 0x1de431d8bb10ec6 0x1db41e8876f000a 0x13745ca41ff9932 0x21ec0a6814b01e6)) (q (w 0x2114319883515a2 0x1ec03c89690b0a 0xcc41d3867103fe 0x1db41d6824907a2) (w 0x1ab43b787631932 0x79c34b1762 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8120885333),(3,616568497025439369822693802118),(5,119860593524871),(6,9664774160),(8,1085497268072390852),(45,113260906021007),(56,126458468614348),(59,15827675737901775372307),(62,77380587593330983257538729),(82,66800826171964430826479758),(105,28317776298909169624835092882556359134184931999748),(106,633901769136772302178475221033),(107,76473819184913245789298850),(108,544969643463712806),(119,107606942186589563183054925),(121,37886730261695063629107779928546983988),(123,10773348923201055662084),(124,6004316232610755275095886044381188),(126,11544101029),(127,15302230181),(133,1324083581899038726),(134,1324087980348203014),(144,819750800968704134),(145,1035923583082487942),(151,119860593524788),(154,15237452008780970213426),(155,104465886945446),(156,1603336999258267693),(157,9076870068535266394247),(158,12987070831176427241489),(159,1842030525804879918),(167,1769972931565568044),(171,186931137445973),(174,169878707732528),(176,1787976336301154310),(177,102266259734690),(188,9445872506202152607909),(189,11275640973),(191,77380587633858430155210914),(192,138554573168781),(198,1396146124410445839),(202,128452426897000134244352014),(205,131957436039345),(209,7047444454062500708488),(231,2292182188181463838263381710028846),(239,882773704202551348),(241,12215279771),(246,1711436585461653557),(249,563003285574426679),(250,1085493419445690537),(253,1396163716931960851),(254,7969822202240863305782),(256,104465954168998),(257,9076626847213796245567),(260,2892073),(268,1396149423549374502),(269,15237452002731642806327),(270,126035017979635242799349786),(274,8191174119527472685198),(275,105015844151461),(276,76171403451734879827648667),(277,9224227824150620070047),(286,139100905914530),(288,16912982191),(299,12819210398),(300,2515281263158786803708347927797826),(308,1097795),(312,26374602851),(313,13221773446),(314,13355991174),(315,14161297542),(316,1859718),(320,119989097627488584571437060),(325,69288159426181319487995488216899796998),(327,11953940565911115702276),(328,1671365),(329,1867973),(334,1468220762757849094),(339,117661570228358),(340,126457663250566),(349,1567320846489067599),(350,15053020595190753755202),(352,13758644358),(354,14094852772111974023247),(355,13892862086),(357,563016480385048636),(358,14698168454),(359,130868507639794965915516969),(360,119860593524899),(363,1477231810236170308),(375,1121527164670107874),(382,227056735150159),(384,1842030525603495980),(385,9335174030110769250488),(400,123314603042287727034376258),(405,229254953099349),(427,14631485651),(432,37783433323421443952320572),(442,122060287959238),(445,4612194984565083340848),(455,10773348932546904498180),(456,1603336998386032676),(459,124826092304153396034289690),(462,1008928926440472731),(474,262472305979671137239970709570),(476,307041169708493863709275947074),(485,3579078225700204462112),(487,1711436585126035509),(513,1711436585126027349),(514,97314899738656),(522,124826092322162294972129317),(538,131407277514886),(542,1071984270166769830),(544,1878056575655616589),(559,74357129229051205573337254),(564,1139541013221933221),(565,1711436586065633325),(566,1396163717401862163),(567,2515281262856555348801392569057346),(573,2535581007852476998544656895000622),(576,13429788193594314358860),(577,13429788193594314358828),(578,13429734148748914294828),(579,13429788193594314162220),(580,13429788191944442740780),(588,71637415132865553073995944),(590,77380587633869427754893516),(591,1135039063399170220),(596,1648379043718479918),(601,131957436039342),(602,596758434119235748101247860910),(607,15680241429891399680048),(621,77380587593332631719485585),(628,1387164214124494853),(631,116010826260646),(632,1071984270166614182),(667,9076816018191838306487),(668,138555311210682),(674,3449189),(683,77379554463061318557016224),(689,63476925073652483754557197881218236422),(698,1751936540138848260),(699,229254349103186),(700,1769950938648330244),(701,1787965337157812228),(702,563000536660934709),(703,1751958533056086060),(704,1823994134176776196),(705,3318039),(706,1842008532686258180),(707,13135613063734913310788),(708,3481897),(709,1697907642758242340),(710,139104932864183),(711,14020088513050473963612),(712,1445717610041311280),(713,563003285574426694),(714,3350793),(716,3547409),(717,124826092160020613624643610),(718,3186967),(720,3252503),(721,1040435979876753580),(722,544997683829129248),(723,3350807),(724,3318043),(725,3350811),(728,3318049),(729,3350817),(730,115460976102887664130965566),(731,3219749),(732,3252517),(734,3350821),(736,3252519),(737,76171182117838041390874820),(739,3350823),(742,3547433),(743,1540284404713824326),(744,3547447),(745,14352044320389790793794),(746,14499618272979467206722),(747,1783483730447679532),(748,1819512527466643500),(749,66524480462901),(750,307041169819187842248950251586),(752,14942340130748496445506),(754,1878047778421514276),(755,68725651447861),(758,1715930838434488356),(759,2548009),(761,3137847),(764,1040433780048076967),(765,26643038307),(766,27381235811),(767,115461750888668854173417566),(773,3547457),(774,262470492369558261266127536146),(777,3252551),(778,3318087),(782,508966136084504593),(783,3481929),(784,3514697),(786,8523224525002509770911),(787,27112800355),(788,14610298737421724516418),(789,1878068121400131634),(790,3318109),(791,1097835),(792,11275386920),(794,26297162157928486757777430),(795,1711436586065559605),(797,9297987768395621900340),(799,208915598770268),(801,170427993727014),(803,3514711),(805,15301918820),(806,1387176309222187044),(807,1013422079700615327),(808,1097812),(810,12950091770787864870978),(811,16912531580),(816,3514721),(817,16107225200),(819,14362394710),(820,12214911030),(821,1884294),(822,15033483360),(823,1097780),(825,15385071001765033975876),(826,32644723813301223768604740),(827,3481957),(831,9335115471767049961634),(832,1441205211233591313),(835,8121049182),(836,1711436585125773371),(837,9187334333253415149730),(843,3481969),(844,13135468948546837192745),(847,1860053722890649650),(848,66524480405536),(849,107605761594952351419375652),(850,15385039458423552778281),(853,563017031751532604),(854,1491011),(858,6247244621162532862840330510188548),(859,6247244621162532862840330510475270),(861,15385147560759206117436),(862,1117012568181407864),(867,554009278781251606),(868,563012082606710825),(870,9335160511064878760114),(875,8560329705973257527462),(879,8560329705973257527465),(885,13577884562641187070032),(893,67),(894,1294470),(901,210014909087799),(905,851277648030400656),(907,16980353221),(909,9335174030110970650812),(912,1544768760739938326),(913,77380587593332632860598448),(915,77380587521266241387331744),(917,9224493560170953719986),(919,13429788191944442880044),(921,3689794707390111727620),(924,1531292599561445461),(925,136904768684215),(927,1878069770868924493),(929,7969961822626411634854),(934,77380144857964065217847501),(941,1540278906819895303),(947,66524614721568),(954,2150158273491163044394182490865668),(958,138003609223383),(959,77380144799411771899838671),(966,208915598762037),(971,3468379745758382317590),(973,10884056418588134064165),(975,210022760923198),(976,1040432681274720425),(977,262468981064678267941168398340),(979,1477242806694608904),(980,7305658338148032249991),(981,1950085029682249736),(982,1878047778421571637),(984,1333157302144147492),(986,16644096120),(988,11363649245956354228265),(994,1531279404482338868),(1002,262470492295739758674184388614),(1009,74357498236005667501957255),(1015,27716837470),(1020,14094442976987919564894),(1025,169331569106989),(1027,891803996355960967),(1029,227056332455986),(1033,210015110283326),(1034,1540282755446382614),(1035,114860497212369227316109380),(1036,210013029818430),(1037,3416421),(1038,3383639),(1039,3383607),(1040,3416445),(1041,1589839396126556220),(1042,37783433323425292444385340),(1043,3456759802112509794809503356636015011421011972),(1044,227055459819542),(1045,1544788004340949014),(1046,123710025072692),(1047,1540282755446104086),(1048,1396149973036736534),(1049,186923151450197),(1050,3383679),(1051,1067421288924741684),(1052,1067421288924741716),(1053,1153060609405583580),(1054,1013428675763495048),(1055,3137657),(1056,210013231210558),(1057,544988887534764064),(1058,1531349223470702644),(1059,2629941),(1060,1441184868859117585),(1061,436899197338763296),(1062,4058720597062372016160),(1063,136354542657656),(1064,37783433282875301464260644),(1065,169328347815977),(1066,3416405),(1067,1535789601850622039),(1068,9335137996365948010692),(1069,1607836749856915526),(1070,1445708812874547232),(1071,1445708813008764960),(1072,210015110414430),(1073,3449173),(1074,3136315825087020679204),(1075,1108009217821393055),(1076,1711436584387780661),(1077,3407993),(1078,1585320401323090000),(1079,1697908740726382630),(1080,7748648080278811046532806208716806),(1081,210015110414398),(1082,101716167950388),(1083,101712879058984),(1084,3579091732649117876256),(1085,210014908956727),(1086,210015110283319),(1087,3137857),(1088,66524614623264),(1089,495447640218402848),(1090,118759605133448),(1091,2150170653798582344832527269773318),(1092,563003283426680870),(1093,104464276209806),(1094,1318964),(1095,66524144902180),(1096,544965795038437381),(1097,66524144861216),(1098,122056462254222),(1099,169328482099236),(1100,61151627840759840220177419432091844640),(1101,3137905),(1102,9445872508951536042172),(1103,262470492037476332793191841836),(1104,307042076661112988414421516332),(1105,855785096552456327),(1106,1603336997244919844),(1107,37783433354955438108090450),(1108,11275608104),(1109,16644317304),(1110,101708449873960),(1111,1842001935952134150),(1112,131957435981998),(1113,3416373),(1114,101716167950390),(1115,9445872508950931939516),(1116,1153060609002676412),(1117,187470759501860),(1118,3136315825087154921508),(1119,77379554463065167451390111),(1120,3726683702387559399460),(1121,4169419057209629024288),(1122,3514709),(1123,1319008),(1124,1153060607592603709),(1125,3449209),(1126,1130538760897487046),(1127,1643872141999194156),(1128,1013428677844189343),(1129,119688268305299409180672066),(1130,210013029646387),(1131,1139534415481462938),(1132,1013432526134640680),(1133,1107986675685179443),(1134,186922681532467),(1135,4169459608299785142320),(1136,4612194985665198800944),(1137,309517050045359578635926356034),(1138,15053097165180512075842),(1139,77380587593332631719485609),(1140,14094852755069543628822),(1141,118209849352246),(1142,68727597662268),(1143,32989040255008),(1144,208915598639164),(1145,208915598770236),(1146,4612100382582146220070),(1147,136901613240372),(1148,136901613486134),(1149,210021687181367),(1150,170427993702438),(1151,30527590802285351592599560),(1152,67707742001203571661725838),(1153,1540284404713799750),(1154,118759604944929),(1155,169330361204789),(1156,13540387581146570522690),(1157,277332120402534598015944507438),(1158,8377645419075637552230083684876310),(1159,3137879),(1160,1724930340168548422),(1161,186923755413586),(1162,3449161),(1163,2892105),(1164,3579091732649788833800),(1165,186923755429973),(1166,9335174030110769250472),(1167,1441214007192395808),(1168,34155881083315910743859282),(1169,210564866080828),(1170,1387141674270367780),(1171,3726656681889508229128),(1172,139102919516319),(1173,9335097462319832735908),(1174,1396149973036736550),(1175,1010274528383776625181474701374),(1176,28412966863738020437475350),(1177,10920927384338698674214),(1178,1040457421158686884),(1179,169335864074290),(1180,13134568224770857803817),(1181,3579091739246321958944),(1182,1540282755446382662),(1183,279256165802983456),(1184,833265998501306502),(1185,1711436586065731629),(1186,14020088513050473570349),(1187,945901042579129439503023308849),(1188,1657386792527863849),(1189,12987016787982039646225),(1190,1153058409375654072),(1191,186923755470933),(1192,1531279404817883218),(1193,3121493),(1194,1477236208819552264),(1195,67102135280663800927486111),(1196,125350030385204),(1197,115456917283212510005674028),(1198,1026920776303419446),(1199,15385147574503101579341),(1200,202317723689008),(1201,1477242806694625288),(1202,3547445),(1203,544991083940454441),(1204,123314344747336099095494722),(1205,209463139803218),(1206,4612235516961729716306),(1207,114861087508179586625601596),(1208,3023201),(1209,1477236208819634246),(1210,3984951637365066612804),(1211,10920981453922841731110),(1212,66525822763076),(1213,180875367694404),(1214,9335097462319832473764),(1215,74357129233564150646890662),(1216,1135026966690889852),(1217,1396146124611698710),(1218,10920927384338228887560),(1219,1108004270019067999),(1220,117661570228391),(1221,7674638263316085088398),(1222,72845455256526777146785932),(1223,963862685744357416),(1224,169333045559349),(1225,72543814246061062355009672),(1226,936845489248256136),(1227,1855538577518755910),(1228,1121523316177961144),(1229,1630375),(1230,76473745654672370307825840),(1231,122058542669966),(1232,37783101282031965672456260),(1233,4501514520122959978537),(1234,140754200363191),(1235,1720443783642538039),(1236,8560320698774472663204),(1237,68010194893611054185111712),(1238,32644723813277031559643172),(1239,136901949841586),(1240,1477224662940442631),(1241,1819512527668027438),(1242,1477242804882251784),(1243,62870636662092569238446216),(1244,1121528813870391480),(1245,1121523316177813670),(1246,1715930838434857028),(1247,1062975421308764229),(1248,544961945942654984),(1249,9076870068535266418854),(1250,114859316620739711664037924),(1251,1855545176266244144),(1252,972878685790273671),(1253,77380144799408473029337248),(1254,14020088513050473963580),(1255,9076870067985174544455),(1256,9076838540031285583911),(1257,609139043437913678974176051366),(1258,1139548161390158012),(1259,68727597678654),(1260,1589832798251384880),(1261,9445872513900143747260),(1262,15436791891),(1263,9076843046387410083975),(1264,1477242804748034056),(1265,8781690634858913120422),(1266,8707908163813707710632),(1267,8892371100950437871782),(1268,8449626707038779580580),(1269,1477224662806372369),(1270,9076838516946374115463),(1271,8191210148874247463057),(1272,9445872513899338105005),(1273,131951059410985),(1274,8191183131675536392351),(1275,72846082459336082153635976),(1276,118209849516195),(1277,9076870068535266418886),(1278,9076838540037124833391),(1279,1130533264211607716),(1280,67798091991571342324599619614803509296),(1281,1135032458745126981),(1282,12483739827),(1283,229253879316548),(1284,1531277205727518788),(1285,1585320401255964704),(1286,1153058409375260841),(1287,307041169782294350802996265026),(1288,115461677146726358398419006),(1289,9150589481488032718968),(1290,7464659628802952667877398832029704),(1291,1720545485649223727),(1292,4259921469269469317458582917785848017274126380),(1293,11437229051169969717255),(1294,1657454962584436816),(1295,6383334645812132192391),(1296,12987016787981436035104),(1297,9445746396616225054880),(1298,1589822349669490710),(1299,7969961814929762754695),(1300,208924121587772),(1301,1711436585461653564),(1302,208915598762076),(1303,972895730905170079),(1304,208915598639163),(1305,229256563884124),(1306,1711436585461653596),(1307,1441212910029635616),(1308,210014908588079),(1309,9335137996365948010660),(1310,210013029539887),(1311,1318928),(1312,307042983687519092713074475052),(1313,195720251220004),(1314,14020966716625668907040),(1315,9187564043776405815503),(1316,169336803655733),(1317,1603336998922854436),(1318,1477241706042220552),(1319,25636462686),(1320,210013029621815),(1321,25636356155),(1322,1603340847750348851),(1323,574468863360720706075104714918),(1324,1603406269162233892),(1325,14094897806459651350560),(1326,175930249535520),(1327,9076838520244908998831),(1328,1026940575633997924),(1329,175925082054688),(1330,210019539697758),(1331,13221798022),(1332,118761684983879),(1333,9335174032860353331369),(1334,1720442134375030846),(1335,210014103388219),(1336,9335178533710396661980),(1337,2271899778577775274351287710793772),(1338,1837530228068040750),(1339,262470492332633250670230126598),(1340,1819512527466668073),(1341,74357830281905344559374511),(1342,981902380337037398),(1343,3579091732649654616072),(1344,7748142940296344128765738736795692),(1345,1531274456948449348),(1346,9445872506202152616098),(1347,9335183041156771053688),(1348,210019539468371),(1349,107606942186586264648056868),(1350,13134644792563807584292),(1351,14942340134597927993410),(1352,14610298741271156064322),(1353,1720437186371239983),(1354,3579091726050168807432),(1355,74357498236003469619675302),(1356,126035128889805808591347780),(1357,1080983771162443888),(1358,76473634834578745536864390),(1359,609136625549358428175966994566),(1360,194069977014340),(1361,3579091739247865643040),(1362,53198639737299335484866695),(1363,131957436063918),(1364,12987985061900917964832),(1365,1153045214430691536),(1366,180333263233104),(1367,1711436586065690677),(1368,140754200223928),(1369,544988887400448032),(1370,1585320401456857105),(1371,88859257722867340760375319),(1372,9335174032859279851704),(1373,9335178533710866424028),(1374,616563962926237348230384107682),(1375,9445872513900143747292),(1376,1040432681274720391),(1377,945860547475350514149565907006),(1378,1603411766250586180),(1379,9335174032860353593528),(1380,1810629),(1381,972878685253279879),(1382,34156213124709237045723168),(1383,9335178527112722612397),(1384,562165247648998981496703378317034425663532),(1385,1153058409979633848),(1386,1139547611097129129),(1387,1121496924476006559),(1388,1062977070912282788),(1389,9335174032860353700024),(1390,1121526065091354820),(1391,9187519006128649724039),(1392,136905171460325),(1393,1153058409308528824),(1394,1720437186371412047),(1395,3984951637365402255428),(1396,67078330368062),(1397,68727597809726),(1398,186923352809557),(1399,3726683693039764258852),(1400,1013428677844263047),(1401,32040224014508261408079938),(1402,169328817659957),(1403,170427993702422),(1404,1878069770667573298),(1405,233650919079944),(1406,170427993726998),(1407,1153045214564942040),(1408,93096364764195808103333941),(1409,14094433994523582119988),(1410,1085469776657326242),(1411,8302025743848535490655),(1412,3136315825087490465842),(1413,175925887426608),(1414,8302034753247350751377),(1415,8301967182757513920671),(1416,72844237712862870622011528),(1417,812166045325699549844598210628),(1418,1040450275608510662),(1419,5192923331761425220963724154306774),(1420,1044961022799544488),(1421,238048294379570),(1422,8302034751047790600351),(1423,77379554490087314904318097),(1424,8560118013149324804231),(1425,4501446951832616607794),(1426,1153058409375654104),(1427,237502900961340),(1428,421967748591690496340153399992239440052228),(1429,15385134050509878386741),(1430,202317723713553),(1431,1153058409979633880),(1432,1153058409308528856),(1433,238047824592932),(1434,999917878962151559),(1435,609139043437913678975786860679),(1436,1121528813937500375),(1437,1121531561575596230),(1438,9224385468831423414426),(1439,75264192600716641195188359),(1440,1108007568822436055),(1441,1121523315305283753),(1442,860288145685758111),(1443,1657386792661942313),(1444,136904701567145),(1445,8892253978219376681096),(1446,1121522215793655860),(1447,1387164214124494893),(1448,8781695141208258961583),(1449,1333157302144147464),(1450,1044961021792911528),(1451,9335137994716412084412),(1452,119860593524820),(1453,968378385771675814),(1454,1657454962584191024),(1455,911200342696493439755529879600),(1456,37783433377473434231472176),(1457,131951059804241),(1458,616568496471987494822373417127),(1459,1040453574210543778),(1460,9335174032860353716408),(1461,1121528813736091831),(1462,901327947572999531092253442116),(1463,262470492037476332793527459884),(1464,12684951717),(1465,8707908163813707849896),(1466,1139548160517742780),(1467,1040457421293019305),(1468,86871083065377),(1469,123709958054086),(1470,13578100737072702423073),(1471,981897982156013608),(1472,981897982156128310),(1473,1657386790648406055),(1474,9482761497897642754217),(1475,1603336999258464292),(1476,61147003104704680988997221355635703874),(1477,1711436586065559597),(1478,93702007797182400056147986),(1479,1603411766250586148),(1480,1139547610023649464),(1481,999917878961578119),(1482,484580867991042345405566264820243863289892),(1483,210014103625815),(1484,37480611550193828399530053),(1485,911230263721344437425042890769),(1486,1477240606530576454),(1487,1585388571379613776),(1488,1941701),(1489,1121523865061089449),(1490,1720443784515035223),(1491,228706606628919),(1492,17614319690375003757757909580850020358),(1493,193520556802065),(1494,262472003526792244406432153644),(1495,131406002446470),(1496,824251646380515380),(1497,209461126332464),(1498,1153058409375604920),(1499,8560329690579155214505),(1500,9335174030110970544343),(1501,13909331475868269846596),(1502,9335174030109896794296),(1503,8560118013149794607239),(1504,136904835407972),(1505,136905775038518),(1506,9187451427394153685046),(1507,484580037223544979833145699940831188074540),(1508,136903760986196),(1509,1157562001754292308),(1510,19948973304261589440970756),(1511,136904835407984),(1512,74357719601440899483492518),(1513,8855477612800871088297),(1514,8412679160296561352741),(1515,1134986279256858705),(1516,1153058409308160169),(1517,9150557939245861765136),(1518,1720435536634175550),(1519,4169459609949992108080),(1520,1657386792662081584),(1521,1720435537305329726),(1522,972878685924491399),(1523,9150557939245862092920),(1524,1008926177124515936),(1525,262470492037476332790507159556),(1526,1477234009930588228),(1527,999917878962176183),(1528,1387164214124494889),(1529,1387164214258737193),(1530,1153060608667254963),(1531,1697924137312157775),(1532,9335097462319832473769),(1533,8560329705974398263431),(1534,1720442135448633391),(1535,8744770122914773704864),(1536,6752283043033477562527),(1537,9076870067985173766183),(1538,1153060608667295932),(1539,1585329197751697495),(1540,1657386792527700016),(1541,9076870068535266394151),(1542,1071983720276615337),(1543,563016480385065022),(1544,117661570228361),(1545,229254953082962),(1546,1000371018179327175831755505717),(1547,10920927384338698674184),(1548,1031424931324092468),(1549,609138438938087858917432672390),(1550,126457663250575),(1551,1333121018059104264),(1552,1387164214594281513),(1553,1013432525396369460),(1554,1040435979809603750),(1555,63472928973486645942833753342314078214),(1556,76473450434700800018735264),(1557,15385134050510213890067),(1558,12617996332616565317651),(1559,4612140932572992127036),(1560,14094753691269226528815),(1561,12987985061900783452168),(1562,25636487227),(1563,1657386791655301168),(1564,67102725612504056029503623),(1565,17613609726801645310645872814238875652),(1566,1657386792527724585),(1567,1441214007326769193),(1568,1711436585126060123),(1569,517249969098023311461261407400700556984364),(1570,74357830281905344559308966),(1571,68727597662261),(1572,1657386792527462447),(1573,101167352062115),(1574,2150158270771006118243477641109550),(1575,8892371083905927143593),(1576,1441214007326769197),(1577,8276094662233603991441755060322336),(1578,13577312605487504162893),(1579,1477236208484065350),(1580,9150598491985956929656),(1581,12986944723789992796192),(1582,9150598490336890331256),(1583,32038674249289998237229062),(1584,13909408048608216727629),(1585,180326282944580),(1586,762603103169254499858438758406),(1587,77380144799410672119316625),(1588,222108462866476),(1589,67102983902946036691493008),(1590,74961702855362755492569208),(1591,20605184120177088693891282883716882498),(1592,76473450434699699634307231),(1593,436896998315450390),(1594,1139548160517742747),(1595,9335137994716478775460),(1596,945896818532990976498954911804),(1597,9335119980315284979874),(1598,8191151602079091646606),(1599,9187564039927108141225),(1600,138549807620220),(1601,76171182117838041390612644),(1602,1139547611433017528),(1603,202864056467488),(1604,9076843046387410321519),(1605,945860547512266535688284880958),(1606,9335097462319832670372),(1607,14094969864054763257903),(1608,1873531533537984534),(1609,127558718603428),(1610,8560118005452541853733),(1611,562213598459352236807121318993449236054060),(1612,8301863588415306113076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507005,get4 s2507005 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507005 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53617e861917d9 0x1ddc0a680f31241 0xd2c3b8850114d6 0x1db400287790c76) (w 0x3ce4ac876f1932 0x2b6c2768ac90851 0x14ec3bb88370606 0x2e220ffc4550832)) (q (w 0xeb41d38ae10942 0x1a5c32c8c070ee2 0x143bc8645103a 0xc0e0a683310832) (w 0x2f7c06281bd0db5 0xc4418a8249044a 0x1bdc08884a10966 0xa543b889bb15c2))) (q (q (w 0x7fc25b87630b9e 0x19c61e880050ef2 0x2b8456e84a11439 0xc0c34b827b0ee2) (w 0x14ec35686710c8a 0x143bc81ff0662 0x1db431d8bb101e6 0x1443a40f39932)) (q (w 0x63c2ae40f381e6 0xc0e5c18bcc83ff 0x177231dc2910b85 0xe1463f464584fa) (w 0x20de1e18c588ce3 0x4ba33ac2830ce9 0x17e46224875877a 0xf0409745f982c6)))) (q (q (q (w 0x11343fe4a1d8776 0x1ed25d8c00514d7 0x1d0460081c9177e 0x281c2f84c59822a) (w 0x31fe0ea824903f2 0xd2c3878c590f22 0xc345828a569933 0x1e8462781e109e2)) (q (w 0x3d445e4a57822a 0x24f2627c8d30af6 0xf5c14b887d121e 0x1e403d8c4f121f) (w 0x326452b8791189f 0xd9414188250ffa 0x2ec43a087b30696 0x3cc11b80050a52))) (q (q (w 0x31fa5d8c0050fe6 0xa0c45a8c7f8696 0xa0c1a58c4e9933 0x30c61258c30989f) (w 0x7bc40180f50d6a 0x180c365863d12ca 0x326462788b49937 0x8dc3d9834b104a)) (q (w 0x1eb464d4c998a52 0x32640794c9b86be 0x143f98bb1000a 0x1afc431891a9763) (w 0x20445d8856c9933 0x2f943314bb1800a 0xe14463c3ef118e 0x32760d88c4897cb))))) (q (q (q (q (w 0x2eb444f829b06d5 0x7a40eb8c9d0d6a 0x17b440183ab01ea 0x207434b857d06c2) (w 0x1b1435c86c112ca 0xd2c5f28473139a 0x14a437d80f3046e 0xd86109856b0537)) (q (w 0x3341c28c81011d 0x2f96250843c8bdb 0x18ca640c1151579 0x10561af88c1082a) (w 0x84c5d883610bd9 0x10432543619762 0x20f61c28705107a 0x20f264fc4b9155d))) (q (q (w 0xd865d883610426 0x228c59080fb1689 0x114c38787410f6a 0x83400283610ada) (w 0x2bce579862a907b 0x17c413e83d707aa 0xd2c0fc8c7f0f2e 0x2ec6124852903aa)) (q (w 0xd7c47883ab0fa9 0x243c58d863d0d8a 0xd2c5d8807b00f2 0x106463fc1d5046e) (w 0x3cc3c887b31943 0x14408883d000a 0x454003483d86c2 0x2e8a651c505082e)))) (q (q (q (w 0x1a2a5d1c455070a 0x3340fe468b968a 0xe1410986ad18fe 0xd845d1841901e6) (w 0x84c2f641fd907a 0x7f641e81fd06c3 0x15ba2f6c1150ff9 0x30bc3c3483d83fa)) (q (w 0xebc11b834b03e6 0x1cb464087de9747 0x23c2617c21306ca 0xebc11b834b12d6) (w 0x32960798c2f12d7 0x18ac0f3841b0a81 0x209220dc8b31042 0x17c40fc8c4f989e))) (q (q (w 0x75429482490836 0x8dc1a587850fba 0x25ac0794ca78df6 0x3cc6528ca71953) (w 0x1ffa652c83d03fa 0x32ae3a283651902 0x32b641e8213194a 0x20742c2892f0b9d)) (q (w 0x231431980f50da2 0xd2c1d6835f117a 0x1e412483d10f6e 0xa0c0798c7300f6) (w 0x63c1938a808b9f 0x15844208bed07f2 0x187c32d88fd169e 0x21542e88965106a)))))) (q (q (q (q (q (w 0x254431e86330c72 0x1edc1a582830b9e 0x9241e880f303aa 0x1e4c3fa81fd0fd2) (w 0x20f22e7cca5195a 0x3cc4b581fd185e 0x1e1465080f2994b 0x329435685cf03fa)) (q (w 0x32961d785e69943 0x32ac650cca91941 0x281a654c83d041e 0x158456e86cb04f6) (w 0x203c1e88249098a 0x12dc57084a10696 0x1e4c41e85cf0ae2 0x32840fe87e91952))) (q (q (w 0x227a0fecca10ffe 0x26822e7c3b30756 0x233c242483d8506 0x26866408706919f) (w 0x9445828a6b0291 0x1d043da88a30226 0x1ed2535c70f041a 0x2732535ca6b0082)) (q (w 0x273629482371932 0x94c582cbd30ff9 0x1fcc10687b51146 0x1c3c535880d139a) (w 0x228e07980051022 0x2ec40fc841b0be1 0x75429482370696 0x313c63f441b8492)))) (q (q (q (w 0x106c29482370696 0x20443d988a30f22 0x82a20dc00501e6 0xcfc20848a384a6) (w 0x19c61098670939b 0x11545064a6b8836 0x149414d8bc09763 0x106c0fe8213070a)) (q (w 0xa6e20d836114d6 0x1f7a1b0c20f17b1 0x7f41b080f312d6 0x3ca1b0c29b0836) (w 0x3ca535c419194e 0x29ae53584191746 0x2e8e3568c7f0f09 0x2e8a627c4550a3d))) (q (q (w 0xa6c53580f312d6 0x2f643ff429b86c2 0xa6c20d81fd0426 0x36c06e814283fb) (w 0x1e28080068287 0x5dc0be80870281 0x13dc11f8b7517ce 0x1d040638c010f42)) (q (w 0x106422c870f022a 0x140fe87e70ad2 0x13c445886de8537 0x30043d0815109f6) (w 0x143a085ed0ffa 0x106e14a8be486c3 0x15a414d83610e1d 0xa6e00281fd0fce))))) (q (q (q (q (w 0x143fe844d0ae5 0x15ca1b0c29b07de 0xfbc00287fd18b2 0xa6c1b080050e1e) (w 0x16b45be82648537 0x2f342ba81b1094a 0x1a5c321846d0eb6 0x18e430585d1103a)) (q (w 0xd7c07a863d0c66 0x924141834b117a 0x1f9c2b4880d06c3 0x1ecc0fe80f3024a) (w 0x2ec54a4459800a 0x2fc0478bdb0062 0x16b61e880050e1e 0x16b24b5c97b0f4d))) (q (q (w 0x11641f783870506 0x141b2829b0f22 0x2f4c0d282008537 0x11663fe8115181a) (w 0x11642298c590ff9 0x1438780050b5b 0x209c00782b294d7 0x8d411785d10c3e)) (q (w 0xd7c584863d0c72 0x11b254ac1d5117a 0x543ea85e3103e 0x38c3da88bd03d6) (w 0x7543d9834b1926 0x2df612483d707aa 0x20d45d1c5bf10e1 0xa142f18579103e)))) (q (q (q (w 0x9240ea88bd03d6 0x2f6c0718c9297b7 0x1e5c03d807917cb 0x1ff420b844916fa) (w 0x1fcc3d981250696 0x1e4400280f30492 0x1414d87f314d6 0x2ec0de82648537)) (q (w 0x16462c8826094d7 0x22d407987b306c1 0xa6c0928569101a 0x2df600287e703fa) (w 0x19161af864506b9 0x7f429d834b10aa 0x2a52600c3d507ae 0x11b43ad83690faa))) (q (q (w 0x30042f8864103f2 0x7541a583d707aa 0x2e0a3adc24901e6 0x21c45e686cf0d2e) (w 0x15e42df82490c86 0x105c2248be490e3 0x1ec03c8be58ffa 0x3cc1a5875b0f2e)) (q (w 0x22d409282490f66 0x145be87f30536 0x20d42bc8ba296fb 0x18f431980f50ba2) (w 0xa0c5d1c35f117a 0x141a587b3024a 0x1e403d83d10492 0x9ec45e4c0198e6))))))) (q (q (q (q (q (q (w 0x105c63b842901c6 0x1fcc24584530ffa 0xfbc0fe85731802 0x3cc14d88b516fa) (w 0xff214dc0050696 0x19640fc81e904b6 0x192440e85d112ca 0x3da324c1d5102a)) (q (w 0x2df60f481eb046a 0x21541af8c6f06b9 0xa261448ba89803 0xd7c1ae825906dd) (w 0x17c42fb88550c8e 0x9660ea834b03f2 0x2ea60e381c102c5 0x29aa390c7211029))) (q (q (w 0x217e19b80bb10be 0x1ec124834b1745 0x314a5d1cc7300f2 0x8d412d83010796) (w 0x105464d4c538696 0x76414484e509c2 0x175c23a8c9c882b 0x13a42c2857b057a)) (q (w 0x18f411a822f12ca 0xa26144835f1612 0xdbc14a8b770ff9 0x2054609864086df) (w 0x1a4c1444c138696 0x5fa144c4151802 0x1e8409b84f7078a 0x1c3c4fa87fd022a)))) (q (q (q (w 0xa6c10683c90e82 0x14427800503fa 0x324209bc0050fce 0xf5c1ea82491802) (w 0x4dc3c881d50696 0x1ecc0fe853b01e6 0xf145894137800a 0x1f9c1af86390c3e)) (q (w 0xda406682831627 0x7f41a587e7026e 0xf441e480050536 0x2b0a600cc13026f) (w 0x90c28487a109f6 0x17b414a82010ffa 0x18cc40e883506d6 0x8341a5828306be))) (q (q (w 0x13742b145ed800a 0x15442df847115ce 0x8b42e888350af2 0x2c2431e863301ea) (w 0x9240ea835f117a 0x1f9c3d983c50506 0x17b43c8807b00f2 0x7f407981250696)) (q (w 0x300400281370536 0xd941c38be68ac7 0x21c22f6c00507de 0xc842518bdd0be6) (w 0x3cc09283a712d2 0x2e8a561c5850492 0x49445a8bdd8506 0x2f9e00287b301e6))))) (q (q (q (q (w 0x145f388ab0bd9 0x96209bc1370ac6 0x2c1212cc3d50492 0xd7413d83a500fa) (w 0x1c3c42a89f506be 0x141a5836f0c82 0x1445a87910792 0x4dc3f9829b109e)) (q (w 0x3cc12c81fd000a 0x1f9c0fe87b30a76 0xcfc543407d800a 0x10345828c7114e2) (w 0x2da1b7c0050fe6 0x239c2688b45062a 0x2c14229848b0672 0xdbc1dd83c10d7a))) (q (q (w 0x1fcc3a0870f13ea 0x22d442780050792 0x221a1b7c0050f22 0x2df42f588c515da) (w 0x2c4c14285810b76 0x1ec03c870f018e 0x1f41b4836f03aa 0x3cc092834b0792)) (q (w 0x7f409b829b0f66 0x31da03ec0050fce 0x35a14dca7109e6 0x122c55d829b01f6) (w 0x143a08459078a 0x143f38791116a 0x754124872081af 0x4941a58be48537)))) (q (q (q (w 0x3cc00287f30f66 0xa6c03c807b06df 0x4dc3f9807d01ae 0x1f600281fd01e6) (w 0x16b43c840d787a2 0x4dc3f9870f116a 0x4dc1b74459800a 0x31cc03c807b01ae)) (q (w 0x58a03ec45900fa 0x82c27d81e1188a 0x30ba06bc509168a 0x4de0fe807d0ace) (w 0x1f9403d82890eb5 0xf5c12c80790aca 0x1e7409b878507aa 0x7f429d807d0ace))) (q (q (w 0x323212cc34b01e6 0x38c3ee8935082e 0x1f7c5ed83611782 0x1f943ce81250696) (w 0x1e5c03c807b0aca 0x4dc3c285670492 0x1f42b380f304b2 0x9661e8813783fa)) (q (w 0x2682144c0bb1295 0x32021b7c3650de6 0x5cc5904459841e 0x1040478519177e) (w 0x116434580bf0cd6 0x1f410783651896 0xdbe03e820f06de 0xcdc0de89d90511)))))) (q (q (q (q (q (w 0x26ec151819a8ac7 0x51c0b980ff15c2 0x21c33481170292 0x84c3c48bc5089e) (w 0x7f403e856506de 0xdbc12c829a86df 0x45c64a45ad81e6 0x146409287fb17b6)) (q (w 0x2fc3318041011e 0x7f42b2834b0e1a 0x1e403d86fb04b2 0x84c079836f0b5a) (w 0x1744413451980fa 0x18f411a822f001e 0xd7c5d18b0912d6 0x146409b8bdb03aa))) (q (q (w 0x16b403d825900f2 0x49407986fb06de 0x15dc2f845ed8696 0x1c8614288711586) (w 0x4941a583310bda 0x1ec37d8259026e 0x3cc1b785ad00f2 0x22c457041378a32)) (q (w 0x71c0e080ff04b3 0x45c0a48147005e 0x25a41fc436f809a 0x187c32d858517da) (w 0x25ac31c8855001e 0x1ec1a5835f117a 0x1466198864900f2 0x14942d6c3850fbd)))) (q (q (q (w 0x2f3c2f6c21317b2 0x1e242c687de8c93 0x209e1c2840e8eb7 0x1f41098bd90eb5) (w 0x1e22427c13703fa 0x84c5ec8bcf141a 0xd2c503864090e3 0x192403e48878506)) (q (w 0x2b543d74649826e 0xa0c39948b58d5a 0x22f65848b23050a 0x21c603e813710e1) (w 0x31da473c3d117b9 0x1fac1098c4f09da 0x26861098bd89297 0x26843fd494b9296))) (q (q (w 0x239c5ed80e31296 0x21c4639807b00f2 0x4dc07981250696 0xf440fe807d116a) (w 0x59464b41fd8c92 0xeb41d3868b0bc2 0x215432d8c070e0e 0xa0c1af814d0c66)) (q (w 0x1cd43c48bb10fd6 0x1f437d821317b2 0x7f442783d1026e 0x2f042f6414d8696) (w 0x4dc03e812506c2 0x7f407981f10d5a 0x1e43904137829a 0xcc4639851900f6))))) (q (q (q (q (w 0x4941a5813707a2 0x7c435680f303fa 0x25c41fe4137829a 0x1e6c085414d8976) (w 0x17b61d6835c83fb 0x2192324c0e91651 0x1f72345c0eb0506 0x240a390c7df15c6)) (q (w 0x178c297881d0c1a 0xd2c0f48b09117a 0x174410d86488f37 0x3a4399863d0c66) (w 0x18f44b281e903d6 0x824099421b83aa 0x41c14c86348413 0x40414a86348533))) (q (q (w 0xa9a399c43b0872 0xc54112484f8056 0x26ea438c4b10622 0x6840d281a71202) (w 0xe44f048b58966 0x252e19989ea91cf 0x215e1a5885706b9 0x25c622584510fd5)) (q (w 0x24824b1c03912c5 0x21c445a49218696 0x26865d78a9e916b 0x125c4be8a670851) (w 0x111c258831112ae 0x6844dd44b1882e 0x12c625884b3054e 0x2b7c10082531161)))) (q (q (q (w 0x2302258c4b1023e 0x278634589d989ca 0x2782506c3c10521 0x1f524f0c0eb0506) (w 0x232434c4a7184d6 0xa0c573469983de 0x1532543c7ed1193 0x80c46a4abb8a66)) (q (w 0x41c498420383a6 0x129444f493180f6 0x10a4234842c9587 0x2b9e32d83f888d3) (w 0x58a582c9d3087d 0xbbc25684ab05a2 0x124c27985330a6a 0x124c0b14b098922))) (q (q (w 0x26de0e289b69627 0x58a594c50917a1 0x27543ef422b8456 0x2ebe5648adc9747) (w 0x13ac2768b7313b5 0x276e22885650916 0x2dce4f281730855 0x2efe29983bf0a9d)) (q (w 0x25c220dc1010835 0x26945e0c34b13c2 0x269422587710aca 0x20d443d4bc58aca) (w 0x2f461a589e0979f 0xe941a5821b1065 0x24c43f68b090a9a 0x15941a583d103aa)))))))) (q (q (q (q (q (q (q (w 0x2982584cc7300f2 0x152c5df84f3148e 0x1e1c45c87eb1612 0x2f04356856517a2) (w 0x31cc03c879a948f 0xf443cdc1d51262 0x1e6c3c34b098696 0x291c1168bd10fda)) (q (w 0x1e6e356834b07a2 0x23f425081010879 0x240c46a8561052a 0x18cc2e8881d106a) (w 0x291e12483d10c7a 0xc64238829512e9 0x112c52388449783 0x2f143cd87630ee2))) (q (q (w 0x2c943f5479b8696 0x2f443ee838512e2 0x2c925e2c79b0aca 0x1dc45edc44b070a) (w 0x1e6c5e2876d17bb 0x114438d479b8aca 0x1ba40288b108e37 0xf44124893b0176)) (q (w 0x1e24383823d0152 0x22c11683a50e6a 0x147c28e89a5011a 0x16b438d856508a2) (w 0x1474245891d175e 0x2a62b289db08a2 0x1e6a2d6cb45016d 0x112c3ab40a98152)))) (q (q (q (w 0xd7a3cdc565134a 0x1d241a58283148e 0x1e6e3ab844b0f36 0x1e6c3a98bdb0ead) (w 0xc1c058479b8aca 0x2dfc257805909a2 0x29c1e383bf047a 0x2b6c28e808b0dea)) (q (w 0x114448e89db0e36 0x1c543cd87550916 0xd7a054c5650152 0x12be141834b118a) (w 0x12842ff8a070d95 0xa4417083c709aa 0x10a45b9823f04f6 0xd2c222841713ca))) (q (q (w 0x1f9c3fe83d10916 0x1de43af8bd10fe6 0xf1444e44d18152 0x13562b48bd10fe6) (w 0x13cc4f284450ff9 0x122c1e2823f157e 0x13542b48bd10fe6 0x2a43bc875f09a2)) (q (w 0x13462228ad88153 0x135628282110a41 0xff228ecb450b45 0x84404743238646) (w 0x1e6e2c089b28e37 0x40c4bb85ef1259 0x180c1304247848e 0x14d463d45ef8d4a))))) (q (q (q (q (w 0x125c5a2822a9277 0xf1c2a4422b8a9e 0x1a5c61e49db892a 0x7544984a0788e2) (w 0x1cbc25f4a478eb6 0x2a8c33e83210cbe 0x15fc1808c530796 0x14ec1a5824b04b6)) (q (w 0x8bc11a86fb07a2 0x12fe45a8ae08797 0xc0425189691545 0xd2c11a83cb04b6) (w 0x92c12286fb07a2 0x12f416c88a08797 0x17c132472f968e 0x654300812b0096))) (q (q (w 0x190c2fa881f0b12 0x26cc2cb84a50206 0x9240dc85810af6 0x140414a8a9e8097) (w 0x41c3ef8635082e 0x1e143a9801500f6 0x4ae195865a80bf 0x1272195c1d7113d)) (q (w 0xe14555459785ca 0x153449d85508c6b 0x165c2a4493b847a 0x26bc4b28a488b2f) (w 0x2c24121869d0f0e 0x11c41168591187a 0xe9419885490a9a 0x215c0dc87ed0df6)))) (q (q (q (w 0x1542551c34b13c2 0x1fe411e86cf140e 0x189627b82110c4a 0x237c03c84a30fa9) (w 0x92463985191262 0x2a8c312878703aa 0x6e41d283a70e0a 0x1cc43f888570662)) (q (w 0xf441a589e10fda 0x92437c46258df6 0x1c3419881b911be 0x2694250808b097e) (w 0x2cc42238ae1129a 0x189631283d106ca 0x259417e8853113d 0x1a7434882450fab))) (q (q (w 0x11c41168c3d0b22 0x281e0dc85490a9a 0x26cc03c82850b01 0x2c2463985191262) (w 0x13dc56b878903aa 0x24ec0c18707140e 0xeb41d387f70e6a 0x1fec42b8331074a)) (q (w 0x27841e887eb0df6 0xa2a28cc6250696 0xa9c54a85f105e6 0xa5401680790c86) (w 0x10ec21c87330202 0x75402f8703116a 0x1c844d2808b0f0a 0x14045988447082e)))))) (q (q (q (q (q (w 0x1f843ce834b06ca 0x214c397405f8fba 0x18f431c89650d2e 0xf5432286258372) (w 0x17c3ef472187ae 0x17e1a589e10a32 0x8f40b1849b0aa1 0x146608d88a28937)) (q (w 0x22f2397c29108d1 0x298403c8727045a 0x149c29987971262 0x2c5c1e481d50492) (w 0x2cc42058a230f0e 0xe142c680cd0df6 0xd2c4f08365078a 0x5e44be473380be))) (q (q (w 0x27843f54179892e 0xaac1af48a38696 0x1a5c462836b187a 0x178c2f485eb103a) (w 0x1524116847118ca 0x1fdc3d2834b1746 0x182c2ac82608557 0x18960dc863d0c4a)) (q (w 0xd7c43d828b0d95 0xaac251821b0a4e 0x1e5c0c188df00f2 0x1d6c49d81d50492) (w 0x6e452387f70e6a 0x102c18c83c90ff6 0xe1406686350df6 0xd2c4f083c51146)))) (q (q (q (w 0x17e02f873307de 0xa5c18e82fd132d 0x1cce1ca80908557 0x10544b284e90075) (w 0x205400b863d0b2a 0x25ac1af828912d2 0xa0c09582ab110e 0x215c1d383d10696)) (q (w 0x22c25f86f48077 0x2cc4223894d134a 0xd943a9803b0eaa 0x22e3ae874b0eb2) (w 0x2cc43a483610ea9 0x22c1f783850b1a 0x1d5c02f875d0e96 0x2fc258405f80be))) (q (q (w 0x2fc045c4bf0422 0x4ae570873d06ca 0x96c5f6891714b5 0x2d3c0f3855f12b6) (w 0x19e421284e509ba 0xa0c25786d10bd6 0x1c3409587f101d6 0x20043f283d10ff6)) (q (w 0x1f52095c05f0ace 0x1a7434882450496 0xf440dc8be111be 0x31a42c842898662) (w 0x14740b282ab9142 0x26cc58487870422 0xa2425284a30bc2 0x14ec3f687310e0a))))) (q (q (q (q (w 0xeb41d383310372 0xd2c4f086fb10ae 0xa243f7869086c3 0xa261e881b917c2) (w 0xa242508ae106c1 0x1bec42b83ad074e 0xaae2f082aa86c3 0x17a410085890f61)) (q (w 0x5940728853168a 0x1c1c3c482110556 0x26cc58483610e6a 0x118c25284a30bc2) (w 0x215c1d683a70512 0x6e429d86fb0662 0x1912144c34b13c2 0x215441a82fd172e))) (q (q (w 0xaae1a586930d22 0xd7c01887ab0c79 0x11413d80e300da 0x10ac4f28b730196) (w 0xc6423886e515ba 0xaac5a384bd165a 0x1e740dc853b0696 0xd8620b84470fc2)) (q (w 0x214c13e8b97113d 0x25943d6883505fa 0x1a4c34882450496 0x6e426088df0d3a) (w 0xa241b087dc882b 0xb1a1b0c34b13c2 0xb4153802d0e5a 0xd8425084390876)))) (q (q (q (w 0xd942808447082e 0x27842b382890fba 0x7844d743618696 0x1f7a257cb4502c6) (w 0xa262b3828906c2 0xc7417e84a3138d 0x17c144812a86c3 0x1bd4454808a8257)) (q (w 0x22e570871506ca 0x1d5a144c1b11365 0x1d6401d87550116 0x17c2b387530e96) (w 0x286201dc12b0eba 0x30f4252847718d2 0x20d434b865b17c2 0x18cc31c88550bc2))) (q (q (w 0x24843e283ad074e 0x6e41b087650ee6 0x12c202fc33107a2 0x924062876311ee) (w 0x158c5ef86db0dee 0x17c3b78ae10942 0xf440dc871906ca 0x287202fc7770ee2)) (q (w 0x308c205840f0676 0x1bdc130822d0e4e 0x163406887630492 0x187c47386db070a) (w 0x1f1431e86390c16 0x22e2b381b90506 0x22c3b783851661 0x17c3b685670eee))))))) (q (q (q (q (q (q (w 0xec3b8803b0e8e 0x3940f3403b8152 0x2d1452f867e80bf 0x5740f7408b8a12) (w 0x14ec1a587208257 0x12fe12d83fa8963 0xeb41d38ac317bd 0xd841e888570796)) (q (w 0x12f21e5c22f046a 0x193c22184a10556 0x11c424a82530236 0xf1429d8b750456) (w 0x82a155c509082e 0x1ed4055811f015a 0x1af424a808b0092 0x14241e2874107c6))) (q (q (w 0x142428c40498186 0x1ed404489ec8117 0xa5448845198a12 0x2a9c12184430abe) (w 0x146408f84090416 0x14cc024808b0f6a 0x30c15584f70a4e 0x1f9c1e2822d0e82)) (q (w 0x2a440681b90796 0x1fcc20b88050f66 0xd2c3bc875f13c2 0xd5a024c5090076) (w 0x124387439f873e 0x27ac05e40498076 0x16c413e832904ca 0x26cc5d6860b0c3e)))) (q (q (q (w 0x12942ac863d0c72 0x14ec1ea84b10c8a 0xf2c117823506c2 0x12c60dc834b13c2) (w 0x1914145852f174d 0x1e5c03c821b06be 0x1e440ea82491262 0xf2c1b0853b0092)) (q (w 0x12c40dc834b13c2 0x1de43af80a9101a 0x1ff401d88050f66 0x13dc04540498076) (w 0x1e4449d84a5140e 0xe941d683a70e1e 0x215c5848573082a 0x20141f783d10662))) (q (q (w 0x27843f987410f66 0x2e5a145c80d0696 0xdac322829513fa 0x17ac40e8835118a) (w 0x22c0e981e90bc6 0xd2c155823d0236 0x142420b83610a76 0x22cc46a81e88557)) (q (w 0x9843008603106a 0x82c08f87b48797 0x90c38782ab09ee 0x1d043d988050796) (w 0x27843f9880d0372 0xa2c3f385090696 0x2a43bc875f0092 0x189432242ab8076))))) (q (q (q (q (w 0x201429d82ab07aa 0xd841a589e10f66 0x124145880d0372 0x2a401d87790ebe) (w 0xaae01a81308517 0x754124815d03d1 0x1e4414587fc882b 0x6e43bc8049082a)) (q (w 0x2a401d880d0ebe 0x2a601e87b48093 0x306a145c07b0531 0x16602c8055034e) (w 0x1c8a0d3c20d1641 0x142453d42998ad2 0x9be13787a28963 0x25fa28cc507152d))) (q (q (w 0x14ec0ef45638a16 0x16461f08b6683bf 0x11ea2cac26d0c19 0x11840e7447b88c2) (w 0x1660cf8058839f 0x295a306c4f70ff1 0x9b44974625889a 0x19e6527895a84db)) (q (w 0x2e52135c26b1401 0x30450f47219486 0x16461c085908e47 0x8aa136ca4f04d9) (w 0x2584135422b847a 0x1d6e2808b6884d7 0x1e5e194803717d5 0x15342a885351625)))) (q (q (q (w 0x1f8409b479d847a 0x11842328a868f47 0x11561a58455026e 0x1fdc651800908b1) (w 0x11943c588c90fda 0xd2c1b2813708c2 0xf443658a4e8f57 0x11943b987e11656)) (q (w 0x1eac1a5813708ce 0x84c5da44658076 0xec22a84650ace 0x14cc1dd8b168077) (w 0x13ac27b820a88ab 0x1eae1ee8c6c88cb 0xec402807d0091 0x2d144f789568077))) (q (q (w 0x1f61948bac8093 0x1e5e15887970565 0x172a3d8c15b0cfd 0x217453547c58d4a) (w 0x89219bc0bb066e 0x73c21047d598fa 0x1fe634b85f48fdf 0xc0242bc565165d)) (q (w 0x2642443c1b50362 0x106c2b048a384b6 0x20741e8890310de 0xa4220dc6a7106a) (w 0x1401d486f85c2 0x13b427d82048077 0x22a65b884d089db 0x158204cc0990745)))))) (q (q (q (q (q (w 0x13ec250820b0486 0x240c14a843f087a 0xf44284881d106a 0x22d6279854c8747) (w 0x7a245ec1a517a5 0x3ac59948c9845e 0x22cc40d869891bf 0x3d435a469981d6)) (q (w 0x2982401c80303de 0x6408649118e4e 0x62c0a785bf0033 0x230c132822f046a) (w 0x22a45ab410d8372 0x37410348c38916 0xa24132491781be 0x1472144cc6904c6))) (q (q (w 0x236a48bc509122e 0x3ac4bb81eb0202 0x2da46dc9650b9a 0x24be1f1892180a6) (w 0x14c05b830700d5 0xe42d880bc929b 0x9945fe81311366 0x81c121810104c2)) (q (w 0x153c27b8527040a 0x6e4284851d092e 0x83c6258abc8a3b 0x6640b1495b822a) (w 0x25ae19484ba92c3 0x31a24bfc08b0479 0x13c41054991836a 0x20642ad82430942)))) (q (q (q (w 0x14241e883a309be 0x3840bf43a3906a 0xb745d644f189e6 0x23545fe84250846) (w 0x79627084e503ca 0x108e13c82750dbd 0x79236fc8bd1819 0x7960f781eb03ae)) (q (w 0x99a401c9b31005 0x25aa45ec2631322 0x25ae5cb82bd08ea 0x3d427482871149) (w 0x26460ec8076914b 0x161435a84a512d5 0x7a40f781d901e2 0x22f40a589b281e3))) (q (q (w 0x1ccc1b642898512 0x8bc1a981d900ee 0xbf435880f10b02 0x207441a86af0d2e) (w 0x206c45285a90d4e 0x143c35989650d52 0x17841948c5681e3 0x2d7a1b4c36907aa)) (q (w 0x7a21b6c22d04be 0x273c1b546b583ae 0x1cce2b088190942 0x26ea452c44d0eed) (w 0x59c13348bd93a6 0x10524cbc23503de 0x309a4d2c235036a 0x206420d49af94a6))))) (q (q (q (q (w 0x106e1e886a7106a 0x271e57e8ab70c85 0x13ac27985271915 0x514608843c939f) (w 0x103461484cd098e 0x30920a2c0ff089a 0x149c41a8a6509ee 0x13360db8132898f)) (q (w 0xadc15a827f0ee9 0x3ac07280d284ff 0x20ac2f988e881a7 0x17ce1e8824915fa) (w 0x7c435681d501a5 0x1dd62508b2c81a7 0x17062eb85c1138d 0x24b2415c3531859))) (q (q (w 0x21e2474c24f0206 0x2b4243cc3310372 0xca42af88190a5e 0x271e41a836d04b6) (w 0x274e0dc81bd0db1 0xa8c2218315005d 0x27b6026806693c3 0x20ac486818b0601)) (q (w 0xd4c03c81fb08da 0x17440ea89670c92 0x2bd40b686a7103a 0x223c28986b312ca) (w 0x62e03d8a1a82db 0x1acc2e881d502da 0x834312416d8a26 0x1acc4b28c2083f7)))) (q (q (q (w 0xc0453a46258a26 0x259e1098b42921b 0xda40a089c70809 0x7ac40180e301e2) (w 0x540208471193a 0x13dc32882430a9e 0x1bec3d0820103a6 0x188435989650f86)) (q (w 0x8b435786970d62 0x454106803b046a 0x1efc28986a705fa 0x83408a82010dbe) (w 0x792078c03b0f8e 0x24cc099810d04b6 0x6e411a86fb01d6 0x2d641698bac821b))) (q (q (w 0x149c29984c717fa 0x79641a803b0f86 0xdb44e3818300f9 0x1f0c44081e50456) (w 0xba03ec03b0e4a 0x8ac24a80590c9e 0x1f412184650a9e 0x8b401d872506ca)) (q (w 0x47c284841713c2 0x21437f803b0f8e 0x1abc34b86fb0ca2 0x1efc0dc8235045e) (w 0xf14078874f021a 0x1a9c41a81f10f8e 0x17344b286a91036 0x1f0c28986b30c16))))))))) (q (q (q (q (q (q (q (q (w 0x147437f407d8076 0x1f0c08687bf00fa 0x25942e6860b0e4a 0x7c4354881b0d66) (w 0x8b428986a7106a 0x1ef41e280f10e9e 0xec3e4803b0f8e 0x83452487a080fb)) (q (w 0x214c00a86b681e3 0x1d3c3e186fb0ca2 0x984125803b01e2 0x1f4078874f0372) (w 0x1acc4b2860b0f8e 0xec3e487690a26 0x227434c87be80fb 0x15a401d822d078a))) (q (q (w 0x230c506842881e3 0x20e43df8417088a 0x7ec3a780f10c4a 0x14ec1b2807d096e) (w 0x144c35487bd0e4a 0x1f601d87c90ed2 0x2cb44b585b30179 0xda44d98289094a)) (q (w 0x1f0c3df83d70df6 0x1a9c41a86b30c16 0x1abc34b86b10c42 0x1702086c7c70a26) (w 0x273c2a78471193a 0x1d3c4d7810d0892 0x1a5c35388350f86 0x8b432181010d5e)))) (q (q (q (w 0x1ef41e28235045e 0x92457e807b0bb6 0x1f1c28986b30ba2 0x1f0c37d816d0076) (w 0x43601d85db045e 0x2d6424983dd0289 0x31c42a888b90e9e 0x4342b480f1113a)) (q (w 0x4042ed822d078a 0x1f43c086430dfe 0x144c35986a90ba2 0x1f243de876906ca) (w 0x11c44df407d8076 0x1ef4066807c81e3 0x288c5ac407d8076 0x4361168727078a))) (q (q (w 0x4320a2c15d0f71 0x11540dc8145019a 0x1f1c0ea82490f7e 0x215c47c8b310e9e) (w 0xe1455c856712ce 0x1da43de807d0a02 0x1ee203ec03b06ca 0x122c454410d83aa)) (q (w 0x2bc1ce80b682bb 0x2fc20b6c051129a 0x14145e141e58bc6 0x12742998a9a83f7) (w 0xe76184843886d3 0x522202cb6f03f1 0xafc1484455839a 0x206c52c446988d2))))) (q (q (q (q (w 0x131e0d58264893b 0x131a266c0390999 0x7140b144c78496 0x16ce27a854a8a3b) (w 0x1e9a2e0c4711291 0x12a2312c037050e 0x2064254c55b0326 0x105c22d464f89be)) (q (w 0x11c4071842f0862 0x27ac261813304f6 0x5b20ddc1bb0072 0x1e41404699838a) (w 0x118423186ea8503 0xb9417084288dd7 0x2322454c3471007 0x262421d48c983ae))) (q (q (w 0x92c13048f98872 0x12e01b804a929b 0x6fe0df857f0bbd 0xccc01c820907f9) (w 0x1e9a104c0bb036e 0x162419881b9142a 0x1d222efc6970c3e 0x27445f0496b8492)) (q (w 0x186c34989330562 0x79a499c3310b96 0x16fc07a814f045e 0x1ec5a7810b179a) (w 0x2594496846d03f2 0x2a6207ac1d50ba2 0xcc4375414f8506 0xe0c39d46eb9002)))) (q (q (q (w 0x2bbc27388c09313 0x1dca460c0eb0506 0xb431749af955e 0x13f41e4837d0402) (w 0x1a1e343850b040a 0x119c343824315d1 0xa4317468788c6 0x13f40448376937f)) (q (w 0x2fc05b89bf16b6 0x15741e482430e12 0x144c3538835149e 0x142c23184670d0e) (w 0xf242b046878f16 0x158e10085630486 0xf243fb843706e9 0xde2384c4630ac2))) (q (q (w 0x90c10284fd1336 0x1a4441a85630e12 0x2ef43f0873b0dd6 0x84428584630b1a) (w 0x142c5b247098706 0x26ba4cdc3830422 0x11842b086cb1042 0x266c121846308ce)) (q (w 0x1fda4cdc7091012 0xf241ba873b086e 0x1e324cdc3831336 0x1dcc2b186cb1042) (w 0xe0c38488091336 0x20122b1c4630422 0x158e3c585630d0e 0xdf2343c4ab13f5)))))) (q (q (q (q (q (w 0x241c1ae47098692 0x241e2b187d28f1b 0x2aba081c1031875 0x15ac407499b88e2) (w 0x327c2ae49af8fd2 0x178c4b288350d8a 0x14a40ea81e9082a 0xb7616e8484937f)) (q (w 0x4824e3c0bf0e35 0x273e21d8439005a 0x2746074828510c9 0x1dba4f5c3bb15fd) (w 0x9524f7c9590b0e 0xec3b549fb834a 0xec32849fd8ed2 0x281e1f086fc9403))) (q (q (w 0x2d62506c50b06f1 0x2c7a50aca7d0076 0xf6c4f54a1b87be 0x233627588cc93d7) (w 0xdd41bc839b07d5 0xf4c25185608737 0x291e2b98550943f 0x284202fc23b00bd)) (q (w 0xaf2508c4eb09ea 0x20fc50b4a498752 0x295e2b58b2e907f 0x1c9c27a8a9d06f1) (w 0xf1406689d51446 0x159c1bf8503045a 0x84c31886c90cae 0x17ba4eac6630c96)))) (q (q (q (w 0x194412481b90506 0x84c334863113aa 0x17be32586630422 0x2756124852916c1) (w 0x1e0c52cc03b0f01 0x6ee19a81ba94bf 0x122618086850911 0x1414103811f0ca1)) (q (w 0x111c2164a658422 0x237e46f86d294eb 0x216a53dc74f03a6 0x14c42218721052a) (w 0x206425084a509ba 0x287c5f1855f1082 0x1e545e483d114f6 0x113c3a780eb09f6))) (q (q (w 0x24123cac44b0f8e 0x8b42ef88990062 0x4ac2f486650d3a 0x1e540dc8bf111b6) (w 0x299427b81d30a0a 0x194408f82010486 0x113c3a780eb0422 0x16343de83310ed2)) (q (w 0x258a095c44b0f8e 0x1b243e545df922a 0x113c3e3874f0256 0x1d3a095c7690896) (w 0x256c3de83a303ca 0x148c1c183851792 0x74c3b485050256 0x844328811f14ca))))) (q (q (q (q (w 0xe8c2f181ea8257 0xe145e480e30f7a 0x1efc22389991926 0x844328811f0256) (w 0x299427d81d30ed2 0x14142b8851e8257 0x69459441e58422 0xe8e0a8811b0b46)) (q (w 0x982095c12b0f81 0x266c218451f846e 0x7bc0f480e309c2 0xb8425a4431846e) (w 0x69c21144b5857e 0x108e01d87bc834f 0x23042d1c4e31225 0x216e2288b188f2b))) (q (q (w 0x1e7c26e8b870ca1 0x1aa4353881b106a 0x90c13c843b0a22 0x37c06e85090416) (w 0x236e1de82d09133 0x241607080dd13c5 0x1b2439884471905 0x38406d81530a76)) (q (w 0x2c6c36941538e7a 0x9240ea879f12b7 0x23aa4b1c2370a52 0x23ae00486690422) (w 0x37439a89630875 0x19bc475850301c2 0x54c31849638012 0x2439a844b089e)))) (q (q (q (w 0x19aa4b1c9630e32 0x2fc24cdc0091332 0x1c9414189331166 0x113c31881b913c7) (w 0x1cf44cd864b0e6a 0x2e4456385230e5a 0x7541c1850301c2 0x266e47580090cde)) (q (w 0x17bc39a89e30e59 0x75428180e10832 0x1cf40dc88eb0cde 0x17be00482130c62) (w 0x56406e82591375 0x17bc39880090cd6 0x96442b866a84b3 0xe0c4b187451336))) (q (q (w 0x12ac15342598012 0x1404225843f0876 0x96407080dd0e6a 0x1a2f7c0090e82) (w 0x1e07080dd0012 0x1d1245ec4471179 0x1c31881531402 0x1ca433785ef0e6a)) (q (w 0x1e004874104b2 0x19a20a9c48b09a1 0x25940758899112e 0x1c6400485110d66) (w 0x22c40a9864b0c62 0x141c21d843f02b2 0x3740708a010cce 0x27e212cc00901b6))))))) (q (q (q (q (q (q (w 0x318c23745ef841a 0xa0c4a880ef12f2 0xe4c26e84df0e4a 0x20d431085610f3e) (w 0x1a9c35888551036 0x19a412485110d52 0x54c32582590bde 0x1c7c0ac80db1162)) (q (w 0x128421f82950e6e 0x280433385070876 0x37407080090e8a 0x966124866881df) (w 0x37c237c2430416 0x141c3cfc0090e83 0xf0c46d489981ba 0x10ec2508aea91b7))) (q (q (w 0x226406e80e10a0e 0x1c92077c73501de 0x3bc44cc729000a 0x23ae002865081df) (w 0xb5a4b1c2370e31 0xb7c1da42d785b6 0x266e0048650876b 0x1cd428380dd0e81)) (q (w 0x1cc23a0c0091132 0xc644378973085e 0x130c07882b093c7 0x18c439e81b90662) (w 0x36c0048449088a 0x5a454040f181c2 0xfc43b38881098e 0x18c45b6895107ee)))) (q (q (q (w 0x198c2f0844d0d06 0xac4198831b0882 0x2104078864b0506 0x182c39b871f0012) (w 0x1aa440d88550d66 0x1ac431086a7106a 0x3c628986af0d2e 0xf045ff89e30811)) (q (w 0xf840638b4105a2 0x1d14078872d0702 0xa5428380e101b6 0x144c3588621053e) (w 0x15b443785568e7b 0x38406d8445085e 0xf6632a83d881c3 0x2ffc070864b0e72))) (q (q (w 0x2d041a482d112be 0x1cb41c08867018e 0x141c39b871f0012 0x21541b286f3053e) (w 0x9ba070c3c90a76 0x258c4784557806a 0x275c17f80e1075e 0x208439e852915d6)) (q (w 0x143437985130d52 0x226439a89051336 0x2baa070c74101de 0x2406f846f88de) (w 0x195621984a101ba 0xe041ba8009140d 0x184416985d48e73 0x7c18a829d05a2))))) (q (q (q (q (w 0x19a412a86c7133e 0x1cdc38f815f02b2 0x17b42ea41598012 0x1cdc38f829d0c22) (w 0x1cc44f3866282bf 0x8409889850372 0x18c4337815f0036 0xdf41aa81590bde)) (q (w 0xf4c39286f301e2 0x15742b0884109be 0x1acc2e6836501ba 0x1ce439686a910aa) (w 0x195428b86a7106a 0x3bc21a87350866 0x8600480e10942 0x82078c0dd0f3d))) (q (q (w 0x20d407885610792 0x10cc25085170d4e 0x8607080ef0e6a 0x1ca4500846f0e89) (w 0x38425084330042 0x2406e80df01de 0x208447940098e6a 0x1a010c50f0d52)) (q (w 0x8dc16540078012 0x3761a78b8c8013 0xaa206fc34f06b9 0x321c5f040e1860a) (w 0xebc0a78ae681df 0x2a841fc40f18662 0x57e1268a6e82b3 0x95613e8479102d)))) (q (q (q (w 0xaa628b8a330d51 0x102a165c5011179 0x11c460242d185c6 0x9244a38b0a85c7) (w 0xe0446844338a52 0x1c13a86fd086b 0x19bc4d9826088df 0xeb450c85e1036a)) (q (w 0x287c2b083f9094a 0x182c41a86611082 0x145435986a70d62 0xe0c32887b50662) (w 0x18bc1be83790792 0x2fa413b827504d2 0x1c16682c1058e 0x1956283866a8bdf))) (q (q (w 0x962237c46f0bde 0x25fc2a842598a16 0x195c33585ef97ea 0x130c1d283af08e2) (w 0x1abc330869707f2 0x15cc19885150d62 0x2fa41c186510f6a 0xdf41bc83c907c2)) (q (w 0x12dc12486690dfa 0xb041638275059a 0x96412e800704ee 0xeac2a1425988de) (w 0x9561d9825488df 0xe0c5f485a50f69 0xb1c16082590702 0xde212cc007059a)))))) (q (q (q (q (q (w 0x1c13b86c784ea 0x96632a83c904b2 0x195413b827506f9 0x12ca12cc00704b2) (w 0x68621f84390342 0xfe221fc4df1225 0xa0420246f3875e 0x10161d583b311a6)) (q (w 0x101414b8c631279 0x108407680e709ca 0x207430f8677151a 0x18f431986390ba2) (w 0xe1426a40ed8506 0x1b2409b8630880b 0x29f401d86570c5e 0xb3416082c704b2))) (q (q (w 0x170a272c66f000e 0x19ac2728a61088e 0xec1398279096e 0xb04163825914fa) (w 0x27a2272c007059a 0x1394328471f82e6 0x10e408a845c89cb 0x23ac53e47258886)) (q (w 0xb3416082c704b2 0x139627287b5000e 0x1cd661b84a310c1 0x1cde6348a930bb1) (w 0x14fc26f84dd0ce9 0x1ce601e86668ceb 0x271239ec0bb1091 0x2a2a3a0c8b31042)))) (q (q (q (w 0x1a1a3cfc8551036 0xf945a04687853e 0x21260dc80ee902f 0x2176199885d0e79) (w 0x12ca437c1b90a3d 0x29a41fc489982a2 0x5ac35048bd8562 0x105c36b48d182e2)) (q (w 0x40e11981028daf 0x2d02147c2d5051d 0x15ac20342d587b6 0x105c53a44078672) (w 0x5b40cb87a891d7 0x17620b6c04d1202 0x20b2482c4c7151e 0x251e2058411067e))) (q (q (w 0x251c19f833910e9 0x20b243ac385018e 0x251c43a88270786 0x25b2416c0c7070a) (w 0x1dc4223876f08e6 0xec3bd85290696 0xe14292882d0eee 0x21d63b48ab10ed6)) (q (w 0xcec4ac861d0db5 0xef4611812f104e 0x20b43bb80c70786 0x1da4286887510ee) (w 0x18d418c837a928f 0x6e43b78473128e 0x20b43bb850d10ee 0xcec097482d90ea))))) (q (q (q (q (w 0x2cc43b848758682 0x13f44334947870a 0x1ddc59f825892bf 0x1dc422384170ad6) (w 0x15ac31d4259928e 0x159c3b88447082e 0x5441654963928e 0xba415389e5005a)) (q (w 0xb2e15f8417088e 0x684165849915b9 0x251c2b58963057e 0x111c1c289670a02) (w 0x96612c8771082e 0xb2e3bb856b17b9 0x1dc224cc82d0ded 0x96424c482d8896))) (q (q (w 0x1dea200c401074a 0x10061b2840113fa 0x1dac1ef83c3025d 0x1da21ccc3990802) (w 0xf6c01c876b124e 0xcfc1a2812f0db6 0x1d1c2088a230632 0x1dbc1c286710ad6)) (q (w 0xe66066839904b2 0x163c35c883511f5 0x1dbc29483990eee 0x20cc3b5440184b2) (w 0x23c3b4866f144e 0x218c200876311ee 0xe643bb858f0d7e 0x9643b78385019a)))) (q (q (q (w 0x18743a343998a52 0xf402086db12b2 0x33404787690cde 0x100647b8259070a) (w 0x126612c876f08e6 0x128c11882390b9d 0x9240dc88e113aa 0x1da423985291346)) (q (w 0x1dbc1e483990932 0xe663b2877304b2 0x1dac24cc3e10ded 0xe643a3877301e6) (w 0x27f2165c2cb0ed2 0xb2e165877b0932 0xe66165838515fd 0x1dbc23981bd06f5))) (q (q (w 0x96436d83190eee 0xb2c1d280cd104e 0xef443a437b8732 0xb2c066882706f6) (w 0x19ba1bdc77b0732 0xdec50e89fd166a 0x2f7416583850732 0x1c645b3877086f7)) (q (w 0x1d1c07684008733 0xd2c42280f3114e 0x11cc3b987650ed2 0x1dec1cc876b0a52) (w 0xdec2b587770ace 0xe1412c876f0596 0x494286887681db 0x1dec1b289fc81e7)))))))) (q (q (q (q (q (q (w 0xe8c4588b2884b3 0xff45108a908597 0xe6613d81de86f7 0x9643b58b490ee1) (w 0x25442ab87a68803 0x1dbc312877312b2 0x196c42a867308ea 0x25643b78331117a)) (q (w 0xfe41a489868aaf 0x187c42a865f12a2 0x2b843b785570c36 0x1dac28184a10946) (w 0xcc4200874704b2 0x18761e48b668aaf 0x2d1c34d866107f2 0x1c641c187690aae))) (q (q (w 0x1ddc19882590ed6 0x9922abc4010e8e 0x1d8c124856107e6 0x189622383830e76) (w 0xcc41bd8aa902c1 0xdee124876282c3 0x5841f98bdf0e36 0x1b6c01880350196)) (q (w 0x25644b988e70f4e 0xe0c31287690ede 0x182c41a89150cc2 0x1a7434886950d36) (w 0x1dac3b98765168e 0x1d1c0dc833104b2 0xd414e41618802 0x189619889730f4e)))) (q (q (q (w 0x11dc63488191225 0x215441a869b187a 0x189430d86190c42 0x25642f085d50c22) (w 0xfcc3b483a7075a 0x1d1c12c87730eca 0x19c63b783310802 0x182c32f8a3707f9)) (q (w 0x1892311c6230c3e 0x2564312c5d50c22 0x1dcc3b283a7075a 0x19c431187690ede) (w 0x58425084a315c2 0x6e419882590aae 0x58620087470eee 0x1dac0b0838310ad))) (q (q (w 0x5863b8877b04b2 0x206c12ccb6d1225 0x3b43b6440190aa 0x30720b0c1610aaf) (w 0x20d45814623861e 0x3c41fc876f0cb2 0xcc40b08529075e 0xebc41183f881e3)) (q (w 0x19ce19884ba8ce3 0x26f2078c0f10ed1 0x11cc4a8858f09c6 0x25022c7c76f12b2) (w 0x1a6e21c843b005a 0x269a114c39f0451 0x145c353839f906a 0x1a1e28386869047))))) (q (q (q (q (w 0x1da2413c50b06f9 0xe043b58845800a 0x21de4a8839890eb 0x229e28183831681) (w 0x58428289a70ec5 0x239e06080b491c3 0x4ba47dc3e50ded 0x1bda493c3e507ce)) (q (w 0x11143434941886a 0x14c412583008d0f 0xac417d85610ab6 0x121c1e9831b0d0a) (w 0x12dc3b987651482 0xeb41b144878a76 0x2e1c210816f090e 0x188435388351036))) (q (q (w 0x1aa442a8a090d62 0x14ec0b087790a1e 0x12a6254855e890f 0xc6c2ad82fb0561) (w 0x168c243494787a6 0x143c354885512b2 0x14ec0b087790ede 0x168e01e89ec890f)) (q (w 0xac415b801b0539 0x126060804892c7 0x25b61e9831b07f1 0x25fe20b844917f5) (w 0x27b24c2c2a51629 0x5a41324987804e 0x266e124868082d3 0x2fe24cfc1a50965)))) (q (q (q (w 0xa424d1c4170892 0x11cc2c349bd85d6 0x161e40d88550506 0x17824e2c2130ec1) (w 0x150c1eb8c6905be 0x2e5c430855d0a82 0x178c4b288350d8a 0x5d44b049e38a52)) (q (w 0x138402f4175843e 0x404644421f9286 0x2ba4b0c131097a 0x784049820b00b6) (w 0x10c109845493cf 0x7542f481ea88ab 0x198e272866293d3 0x1f8e28482a50fc5))) (q (q (w 0x267a366c3550d99 0xec3a849f98622 0x21d43bc4a018e9e 0x1de4002876a90eb) (w 0xec3ec4a078ed2 0x2eec28b4a338f92 0xe2c4854a378506 0x15740c484b905fe)) (q (w 0x1acc30582610abe 0x14ec51486a7106a 0x23c42948aaf05be 0x6263548821046e) (w 0x227a113c1e1044d 0x98c2a3818705b2 0x12e65228a3104ce 0xfa615f82c307d1)))))) (q (q (q (q (w 0x151e2458ac90021 0x2422522c56b1661 0x23b42a08c7905be 0x14a42a1838b0a52) (w 0x1aa441086b30c16 0xbfc28886a7106a 0xf62484caeb13ae 0x1304532cc370652)) (q (w 0x1d943b9856117c2 0x1a9c41a852f06ca 0x29a628a86af0d2e 0x1c6424c887516cd) (w 0x2e7c2a64a6f8a1a 0x29bc3b685730662 0x29a42a98261045a 0x182c29384b70a1a))) (q (q (w 0x145435886610d66 0x29a63b885290ef6 0x1442a7822102c5 0x2dc0598a1d02ca) (w 0xf84064892f1142 0x1db42388329063a 0x12f426086f70db6 0x90c2aa8b2d17c2)) (q (w 0x149c3b2871914d2 0x145435786970a5e 0x12ea064c5290ef6 0x88615c831d0912) (w 0x9f41948c5506b5 0x1d1c60c8221113e 0x3240dc81b50362 0x137c29885290a5e)))) (q (q (q (w 0x1aa442a87650ee6 0x1da428a86af0d2e 0x5ac2a040c98ede 0xac2110c23904c2) (w 0xbf417b8485050e 0x2e7215cc4630bc2 0x208416b863f05b2 0x143c35886210d52)) (q (w 0xbdc4d8857a85fb 0xd441a9889f0572 0x1a14430837106d6 0x176418085d7175a) (w 0x218215cc835103a 0xdc640983298326 0x9d22aac8bb06bd 0xf9445348bb81b6))) (q (w 0x115622b8454925f 0x126a43ac0ed10e9 0x1184244449b878e 0x2436231890c8913) (w 0x25ac2e90969 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(3,163),(4,563016480385048629),(5,119860593524871),(6,9664774160),(8,1085497268072390852),(12,1324087980348203017),(16,68727597793340),(29,16979255381),(36,8191178622027722645649),(37,1260136396401866434387356802673916730325147654),(44,74357461319992923332534415),(45,113260906021007),(47,11363757328498919055401),(56,126458468614348),(59,15827675737901775372307),(62,139103723847767),(69,1040432131183337631),(76,75566055071195379099197599),(82,66800826171964430826479758),(84,136349173751928),(100,64986514866626578040520756),(105,421967749017621098016838501415330152333316),(106,633901769136772302178475221033),(107,596757225156310956348273868959),(108,544969643463712806),(110,767606847874621819445362221106),(111,186923151433747),(112,126457864577158),(118,16711950388),(119,4169459609947844509728),(120,1121458436132552756),(121,136901614182452),(122,71946615457366743205456400407167615016),(123,10773348923201055662084),(124,6004316232610755275095886044381188),(126,11544101029),(127,15302230181),(129,170158797070203461017491916287379673071620),(133,1324083581899038726),(134,11363649245956488470569),(144,819750800968704134),(145,1035923583082487942),(149,16711606356),(151,119860593524788),(154,15237452008780970213426),(155,92915846799445),(156,1603336999258267693),(157,9076870068535266394247),(158,12987070831176427241489),(159,1842030525804879918),(161,1044936280432255139),(162,30527664611779644701933609),(166,34156213174251582665654304),(167,15385147569556373119061),(169,1139543212379906212),(171,186931137445973),(172,3579091739247865626692),(174,9335137995816191893672),(175,210014103363639),(176,16711122996),(177,102266259734690),(180,1441185969713029152),(182,4543789646985221830505886540431495),(186,105016045478050),(188,77380587552798587014054061),(189,11275640973),(191,77380587633858430155210914),(192,138554573168781),(196,1697925783425105973),(197,11437373169107428777991),(198,1396146124410445839),(202,128452426897000134244352014),(205,131957436039345),(208,74357793388417197140459718),(209,7047444454062500708488),(211,8560329682331811217570),(221,61151141169391593414703981282243977233),(223,277330607474187983474303238160),(231,279807395833728110513388732462),(239,1139518465381269556),(241,12215279771),(242,9298280541413795692727),(246,1711436585461653557),(249,563003285574426679),(250,1085493419445690537),(253,16712130614),(254,262461726587279241499545739270),(255,1720442132025958439),(256,104465954168998),(257,115461492400044299174789171),(260,436900843653201937),(268,1396149423549374502),(269,56660493503362819431185814079968264198),(270,126035017979635242799349786),(271,114859316620751256066301993),(272,14020966716627682312237),(274,8191174119527472685198),(275,860288146155643045),(276,76171403451737078850904219),(277,626473226191728011716364353695),(286,139100905914530),(288,16912982191),(291,4169419054460850004009),(298,14021056788619625930829),(299,12819210398),(300,7383678611800449189304976770957380),(308,1097795),(309,1010270297401675909507230244912),(310,15054263590886797008958),(311,32039670540121858879045636),(312,26374602851),(313,13221773446),(314,13355991174),(315,14161297542),(316,1859718),(319,446468079719961639672241948649216935002116),(320,14647106643980540108804),(324,14906410425567597207584),(325,3210102794234831904775),(327,11953940565911451246596),(328,1671365),(329,1867973),(332,9335137996365679403184),(333,3468379745757912539158),(334,1468220762757849094),(339,117661570228358),(340,68727597793372),(341,1333091880732508167),(348,4605550354733372429246883586282656626857328684),(349,1567320846489067599),(350,15053020595190753755202),(352,13758644358),(354,14094852772111974023247),(355,13892862086),(357,72544109506568879393398950),(358,14698168454),(359,130868507639794965915516969),(360,77379554490087315038904480),(362,1108009218089877719),(363,180326148710470),(366,13429734148748914237484),(369,1153060607928795245),(375,1121527164670107874),(382,68727597539398),(384,1842030525603495980),(385,7464206532773644754630455609835524),(400,123314603042287727034376258),(401,12986944728737727643665),(404,1720443783441014831),(405,2150158270771006118239079124811820),(411,508960090381336593),(427,14631485651),(432,62128246087728),(436,633901773527669423099382169712),(438,911200342696493398521629089825),(439,41377089721584383428694949362614206599),(440,210015110283311),(442,122060287959238),(445,12214329396),(455,10773348932546904498180),(456,1603336998386032676),(459,124826092304153396034289690),(460,1139472285087342644),(461,74357203020540446961615006),(462,74357498236005668240351430),(463,1860055372091023415),(465,1044962119492493487),(474,269902968640626434002379194434),(476,307041169708493863709275947074),(485,423372453860253744),(487,1711436585126035509),(492,262472306053458114634320543810),(500,123160269340877),(512,1032552009588889069490044239940),(513,1711436585126027349),(514,140754200305847),(515,75264524615086170844102863),(522,32989040255024),(525,113949818828313847023517751),(529,139103254085719),(536,114859317102700197466578997),(537,115466436739913713262755895),(538,123709488152735),(542,1071984270166769830),(543,186925231939669),(544,1878056575655616589),(554,1121528809709158545),(556,9187518997881305768098),(559,74357129229051205573337254),(562,138001461469350),(564,9335097462319832752296),(565,1711436586065633325),(566,1396163717401862163),(567,14020088513048997437500),(573,309519165997544756919495245870),(576,13429788193594314358860),(577,13429788193594314358828),(578,13429734148748914294828),(579,9335137994158065229876),(580,37480722248663321169739820),(588,123710025162804),(589,9445872489157440684194),(590,1878125846431834148),(591,1135039063399170220),(596,14094960856855441293390),(599,9187302803108221173919),(600,8892375605650314944687),(601,131957436039342),(602,72846340956972236466946222),(604,517282369375221532652647489094577857986592),(607,12986944728738600312893),(611,175925014896672),(614,162730472669201),(616,1085497268072390820),(618,140754200232119),(621,77380587593332631719485585),(626,1097841),(628,1387164214124494853),(630,124807321944247),(631,116010826260646),(632,9445872501254350430382),(652,8560329703775375245478),(654,8892168410377017901201),(655,1441220604396478512),(667,9076816018191838306487),(668,138555311210682),(674,3449189),(675,1139543212379906269),(682,3136315825087490465828),(683,16710893620),(689,14429282358),(698,1751936540138848260),(699,229254349103186),(700,1769950938648330244),(701,1787965337157812228),(702,563000536660934709),(703,1751958533056086060),(704,1823994134176776196),(705,3318039),(706,1842008532686258180),(707,1878069771674361941),(708,3481897),(709,1697907642758242340),(710,139104932864183),(711,841868140098012140504871510068),(712,1040455223410442399),(713,563003285574426694),(714,32039855025580842439712786),(715,77380587633869427754893521),(716,3547409),(717,124826092160020613624643610),(718,3186967),(720,3252503),(721,7674566198024459092103),(722,544997683829129248),(723,3350807),(724,3318043),(725,3350811),(726,67102135271651103980380302),(728,3318049),(729,1153060608667181244),(730,115460976102887664130965566),(731,3219749),(732,3252517),(734,3350821),(736,1657454962584330281),(737,76171182117838041390874820),(739,3350823),(742,3547433),(743,2535563671855448907461402672087084),(744,3547447),(745,14352044320389790793794),(746,14499618272979467206722),(747,1783483730447679532),(748,1819512527466643500),(749,66524480462901),(750,307041169819187842248950251586),(751,15532667470152347230225),(752,14942340130748496445506),(754,1878047778421514276),(755,68725651447861),(758,1531277205324841037),(759,633901773380108981307044020383),(761,436896996302168086),(764,4990069519723467428909853051265186),(765,26643038307),(766,27381235811),(767,115461750888668854173417566),(773,3547457),(774,1720513058714345566),(777,3252551),(778,3318087),(782,1040450275608117343),(783,3481929),(784,3514697),(785,15436669071),(786,29962043701683733848924315666457269752557503791145),(787,27112800355),(788,14610298737421724516418),(789,1878068121400131634),(790,3318109),(791,1097835),(792,11275386920),(794,1153058408905801936),(795,1711436586065559605),(797,9298240004618901536972),(799,208915598770268),(801,170427993727014),(802,6896326306411387118470766994767938),(803,3514711),(804,51509734935509093791522631834990166022),(805,15301918820),(806,1387176309222187044),(807,14094960851356675104846),(808,1097812),(810,16577650822),(811,16912531580),(816,3514721),(817,1966214),(819,14362394710),(820,12214911030),(821,1884294),(822,15033483360),(823,1097780),(824,37783433305411993446514748),(825,1657386792662171745),(826,14020088505353087189077),(827,3481957),(828,14093861973047596662828),(831,9335115471767049961634),(832,1441205211233591313),(835,1085494519158989007),(836,1711436585125773371),(837,3726625153941189836841),(843,3481969),(844,4888615376302194322883019235532936),(845,609138438975003871658649239729),(847,1860053722890649650),(848,66524480405536),(849,107605761594952351419375652),(850,15385039458423552778281),(853,563017031751532604),(854,1491011),(858,169328817692725),(859,6247244621162532862840330510475270),(861,15385147560759206117436),(862,1117012568181407864),(867,9076770979996205596806),(868,563012082606710825),(870,9335160511064878801074),(875,8560329707622524969126),(879,8855477612801408032937),(885,202326246514785),(889,12987070831177568526416),(893,67),(894,1294470),(900,1108007568553853011),(901,210014909087799),(905,851277648030400656),(907,16980353221),(909,1121515066753286280),(911,1031448572636569773),(912,59152937974807478921969944492704645156),(913,779215654939140231),(914,5030646720749273539747878333366455),(915,77380587521266241387331744),(917,9224493560170953719986),(919,9335097462319832727720),(921,7748727293939270622022410609287230),(922,14094969865704030462000),(923,122115601602514899060604972),(924,117657476079702),(925,136904768684215),(926,1441205211099373585),(927,1878069770868924493),(928,15385147558008749203492),(929,7969961822626411634854),(934,77380144857964065217847501),(941,1139547611097522360),(947,66524614721568),(954,202326179454993),(958,138003609223383),(959,77380144799411771899838671),(966,12545173129390964834357),(970,1531279404347858985),(971,446469242895869996771437017549746372493318),(973,262463237855265752722788368388),(974,9445872508950931685538),(975,15385039471619370156068),(976,1040432681274720425),(977,1008899231706701909),(979,1477242806694608904),(980,7305658338148032249991),(981,9150598493085333971064),(982,1878047778421571637),(984,9335115471767922376866),(986,16644096120),(988,11363649245956354228265),(994,10957820880733260390441),(1002,8191174121176740126862),(1009,8560329705974398378119),(1015,59152937974807478921969945592753242158),(1020,3023159),(1025,1044961022799651021),(1027,891803996355960967),(1029,227056332455986),(1033,210015110283326),(1034,1540282755446382614),(1035,1108005919353659551),(1036,210013029818430),(1037,3416421),(1038,3383639),(1039,3383607),(1040,3416445),(1041,563016480385065015),(1042,37783433323425292444385340),(1043,999917328870719671),(1044,227055459819542),(1045,1540282755446136851),(1046,136905372803124),(1047,1540282755446104086),(1048,1396149973036736534),(1049,186923151450197),(1050,3383679),(1051,1117016417478754424),(1052,1067421288924741716),(1053,1153060609405583580),(1054,4612194980716792684626),(1055,1396182408629723183),(1056,210013231210558),(1057,544988887534764064),(1058,8120885300),(1059,2629941),(1060,4169459609947844452384),(1061,436899197338763296),(1062,4058720597062372016160),(1063,117661570228367),(1064,37783433282875301464260644),(1065,169328347815977),(1066,3416405),(1067,1139547611097522392),(1068,9335137996365948010692),(1069,9187564042126802583720),(1070,3579082714453471658001),(1071,508960090515554321),(1072,210015110414430),(1073,3449173),(1074,3136315825087020679204),(1075,1108009217821393055),(1076,1711436584387780661),(1077,3407993),(1078,1585320401323090000),(1079,11806479219254102499369),(1080,8818584112558756855967),(1081,210015110414398),(1082,15101272116),(1083,841875695404634262638109958196),(1084,4169401061503286976544),(1085,210014908956727),(1086,210015110283319),(1087,3137857),(1088,66524614623264),(1089,495447640218402848),(1090,118759605133448),(1091,1842034377115516977),(1092,563003283426680870),(1093,104464276209806),(1094,1318964),(1095,66524144902180),(1096,544965795038437381),(1097,66524144861216),(1098,122056462254222),(1099,169328482099236),(1100,131957436039341),(1101,3137905),(1102,9445872508951536042172),(1103,262470492037476332793191841836),(1104,307042076661112988414421516332),(1105,1387176309423513633),(1106,1049465718112649268),(1107,136904097620183),(1108,72544109497576526230200526),(1109,16644317304),(1110,101708449873960),(1111,1842001935952134150),(1112,131957435981998),(1113,3416373),(1114,1153060608063275196),(1115,9445872508950931939516),(1116,1153060609002676412),(1117,13356015750),(1118,871608927544077880216208932932),(1119,77379554463065167451390111),(1120,454917444138868777),(1121,76473450461726246409306280),(1122,3514709),(1123,8855450584056348352624),(1124,20670013493),(1125,3449209),(1126,138003206561990),(1127,277331515939669825596911108140),(1128,66527768715296),(1129,119688268305299409180672066),(1130,210013029646387),(1131,1139534415481462938),(1132,1013432526134640680),(1133,123709890871459),(1134,186922681532467),(1135,1724934186177282089),(1136,14094434004417508991028),(1137,309517050045359578635926356034),(1138,15053097165180512075842),(1139,8191210140077751672974),(1140,1396146124611772457),(1141,1121523316177797284),(1142,68727597662268),(1143,32989040255008),(1144,208915598639164),(1145,208915598770236),(1146,4612100382582146220070),(1147,136901613240372),(1148,74357719601440902302318798),(1149,122610245099572),(1150,170427993702438),(1151,30527590802285351592599560),(1152,67707742001203571661725838),(1153,1540284404713799750),(1154,53171270007003704406999210261228101664),(1155,7181353014),(1156,37783396479484436232519740),(1157,277332120402534598015944507438),(1158,4132570614954423861292),(1159,562997787882020919),(1160,42540427879315699840779119747816226916),(1161,186923755413586),(1162,3449161),(1163,1040432681274671263),(1164,3579091732649788833800),(1165,186923755429973),(1166,9335174030110769250472),(1167,1441214007192395808),(1168,8191286718314249969809),(1169,210564866080828),(1170,1387141674270367780),(1171,1004420928095117364),(1172,139102919516319),(1173,9335097462319832735908),(1174,1396149973036736550),(1175,136903896260767),(1176,28412966863738020437499911),(1177,566270737003108190863321081952349697998889),(1178,1040457421158686884),(1179,169335864074290),(1180,13134568224770857803817),(1181,9445872502353861918882),(1182,1540282755446382662),(1183,279256165802983456),(1184,123709488152628),(1185,1711436586065731629),(1186,14020088513050473570349),(1187,14094789720068594458692),(1188,1657386792527863849),(1189,1477234008655208465),(1190,175925887369263),(1191,186923755470933),(1192,1531279404817883218),(1193,3121493),(1194,1477236208819552264),(1195,67102135280663800927486111),(1196,125350030385204),(1197,210560503685170),(1198,1026920776303419446),(1199,1108009217821139103),(1200,500944830533512696605728723771656488951816),(1201,12102532333116357984324),(1202,3547445),(1203,136904701575337),(1204,123314344747336099095494722),(1205,100066832932904),(1206,193520556802127),(1207,114861087508179586625601596),(1208,136905372803172),(1209,1477236208819634246),(1210,3984951637365066612804),(1211,10920981453922841731110),(1212,66525822763076),(1213,180875367694404),(1214,9335097462319832473764),(1215,1040457422433755271),(1216,1135026966690889852),(1217,1396146124611698710),(1218,1040450275608510599),(1219,62871485144765414771884167),(1220,136904768676023),(1221,7674638263316085088398),(1222,72845455256526777146785932),(1223,963862685744357416),(1224,15827675739551042813971),(1225,72543814246061062355009672),(1226,936845489248256136),(1227,1441321209106374688),(1228,1121523316177961144),(1229,1441205210763829265),(1230,76473745654672370307825840),(1231,131957436039359),(1232,4990064567963310287404147288637574),(1233,1139537714687090857),(1234,62126098391085),(1235,1720443783642538039),(1236,8560320698774472663204),(1237,68010194893611054185111712),(1238,32644723813277031559643172),(1239,9482761497890326970464),(1241,1819512527668027438),(1242,1477242804882251784),(1243,72845455265533977341075592),(1244,1121528813870391480),(1245,1121523316177813670),(1246,1613965),(1247,4612194959274168213557),(1248,544961945942654984),(1249,9076870068535266418854),(1250,1135044007711178792),(1251,1121515066753278088),(1252,972878685790273671),(1253,77380144799408473029337248),(1254,77380144799410672119685280),(1255,609138438975003871658447847592),(1256,3136315816840482070533),(1257,92368641335345),(1258,4612194980714644955184),(1259,68727597678654),(1260,3726625153942196477988),(1261,1153060609606852813),(1262,15436791891),(1263,9076843046387410083975),(1264,74357461319989074437668999),(1265,765084727268989092659156451372),(1266,8707908163813707710632),(1267,609128766018722270408867045520),(1268,233100156510244),(1269,9445872500154771898583),(1270,62870046294216368882516103),(1271,13135613129706080739380),(1272,9445872513899338105005),(1273,131951059410985),(1274,8191183131675536392351),(1275,72846082459336082153635976),(1276,131957436178623),(1277,131404458836150),(1278,16980295732),(1279,1130533264211607716),(1280,139102583586856),(1281,1135032458745126981),(1282,12483739827),(1283,16644751412),(1284,1531277205727518788),(1285,1585320401255964704),(1286,972895731106496695),(1287,307041169782294350802996265026),(1288,1720513060862091326),(1289,9150589481488032718968),(1290,1139530566855147724),(1291,1720545485649223727),(1292,4259921469269469317458582917785848017274126380),(1293,77379554463065167384281233),(1295,1720437186572705854),(1296,12987016787981436035104),(1297,9445746396616225054880),(1298,1589822349669490710),(1299,7969961814929762754695),(1300,208924121587772),(1301,1711436585461653564),(1302,208915598762076),(1303,972895730905170079),(1304,208915598639163),(1305,139104865665144),(1306,1711436585461653596),(1307,544994935318478933),(1308,210014908588079),(1309,9335137996365948010660),(1310,210013029539887),(1311,1318928),(1312,307042983687519092713074475052),(1313,195720251220004),(1314,9187564043226515775704),(1315,76473708756679523212951740),(1316,1010196854899879905402200621122),(1317,1603336998922854436),(1318,1477241706042220552),(1319,25636462686),(1320,210013029621815),(1321,25636356155),(1322,1603340847750348851),(1323,1121528813870391512),(1324,139100435439670),(1325,14094897806459651350560),(1326,175930249535520),(1327,139102583701558),(1328,1026940575633997924),(1329,175925082054688),(1330,61146779980863648845791145446812958768),(1331,13221798022),(1333,1441214009675595793),(1334,1720442134375030846),(1336,32039855016569794759639046),(1337,2271899778577775274351287710793772),(1339,262470492332633250670230126598),(1340,1819512527466668073),(1342,981902380337037398),(1343,3579091732649654616072),(1344,7748142940296344128765738736795692),(1345,1531274456948449348),(1346,9445872506202152616098),(1348,210019539468371),(1350,13134644792563807584292),(1351,14942340134597927993410),(1352,14610298741271156064322),(1353,1720437186371239983),(1357,1080983771162443888),(1359,609136625549358428175966994566),(1362,53198639737299335484866695),(1364,12987985061900917964832),(1366,180333263233104),(1367,1711436586065690677),(1369,544988887400448032),(1370,1585320401456857105),(1373,1153060607593504956),(1375,9445872513900143747292),(1376,1040432681274720391),(1378,1603411766250586180),(1379,9335174032860353593528),(1381,972878685253279879),(1382,34156213124709237045723168),(1383,9335178527112722612397),(1385,1153058409979633848),(1386,1139547611097129129),(1387,1121496924476006559),(1390,1121526065091354820),(1391,9187519006128649724039),(1392,136905171460325),(1393,1153058409308528824),(1394,1720437186371412047),(1397,68727597809726),(1398,186923352809557),(1400,1013428677844263047),(1401,69288483996733900173676919912969814066),(1402,169328817659957),(1403,170427993702422),(1404,1878069770667573298),(1405,233650919079944),(1406,170427993726998),(1407,1153045214564942040),(1408,93096364764195808103333941),(1410,74357793388417197140197542),(1411,8302025743848535490655),(1413,175925887426608),(1414,8302034753247350751377),(1415,8301967182757513920671),(1421,238048294379570),(1422,8302034751047790600351),(1425,4501446951832616607794),(1426,1153058409375654104),(1427,237502900961340),(1428,8781695141205239062694),(1429,15385134050509878386741),(1430,202317723713553),(1432,1153058409308528856),(1433,238047824592932),(1434,999917878962151559),(1435,609139043437913678975786860679),(1436,1121528813937500375),(1437,1121531561575596230),(1438,9224385468831423414426),(1439,75264192600716641195188359),(1440,1108007568822436055),(1441,1121523315305283753),(1442,860288145685758111),(1443,1657386792661942313),(1444,136904701567145),(1445,8892253978219376681096),(1446,1121522215793655860),(1447,1387164214124494893),(1448,8781695141208258961583),(1449,1333157302144147464),(1450,1044961021792911528),(1451,9335137994716412084412),(1452,119860593524820),(1453,968378385771675814),(1454,1657454962584191024),(1457,131951059804241),(1459,1040453574210543778),(1461,1121528813736091831),(1463,262470492037476332793527459884),(1464,12684951717),(1465,8707908163813707751592),(1466,1139548160517742780),(1467,1040457421293019305),(1468,86871083065377),(1469,123709958054086),(1470,93098061459254595981475844),(1471,981897982156013608),(1472,981897982156128310),(1473,1657386790648406055),(1474,9482761497897642754217),(1475,1603336999258464292),(1476,61147003104704680988997221355635703874),(1477,1711436586065559597),(1478,93702007797182400056147986),(1479,1603411766250586148),(1481,999917878961578119),(1484,37480611550193828399530053),(1485,911230263721344437425042890769),(1488,1941701),(1490,1720443784515035223),(1492,837766848812695697),(1493,193520556802065),(1494,262472003526792244406432153644),(1496,1153058409173934249),(1497,209461126332464),(1499,8560329690579155214505),(1500,9335174030110970544343),(1502,9335174030109896794296),(1503,139104060399804),(1504,8744698052668633661508),(1507,484580037223544979833145699940831188074540),(1508,136903760986196),(1509,1157562001754292308),(1510,19948973304261589440970756),(1511,227057339187255),(1512,454911396824916009),(1514,8412679160296561352741),(1515,1134986279256858705),(1516,1153058409308160169),(1519,4169459609949992108080),(1520,1657386792662081584),(1526,1477234009930588228),(1527,999917878962176183),(1528,1387164214124494889),(1529,1387164214258737193),(1530,1153060608667254963),(1531,1697924137312157775),(1534,1720442135448633391),(1535,8744770122914773704864),(1537,9076870067985173766183),(1538,1153060608667295932),(1539,1585329197751697495),(1540,1657386792527700016),(1541,9076870068535266394151),(1542,1071983720276615337),(1543,563016480385065022),(1544,117661570228361),(1546,1000371018179327175831755505717),(1547,10920927384338698674184),(1551,1333121018059104264),(1552,1387164214594281513),(1557,15385134050510213890067),(1560,1720550987703746607),(1561,12987985061900783452168),(1562,25636487227),(1564,67102725612504056029503623),(1566,1657386792527724585),(1567,1441214007326769193),(1568,1711436585126060123),(1569,517249969098023311461261407400700556984364),(1570,74357830281905344559308966),(1571,68727597662261),(1572,1657386792527462447),(1574,2150158270771006118243477641109550),(1576,1441214007326769197),(1581,12986944723789992796192),(1582,9150598490336890331256),(1583,32038674249289998237229062),(1584,13909408048608216727629),(1585,180326282944580),(1587,77380144799410672119316625),(1588,222108462866476),(1589,67102983902946036691493008),(1592,76473450434699699634307231),(1594,1139548160517742747),(1602,1139547611433017528),(1604,9076843046387410321519),(1607,14094969864054763257903),(1609,127558718603428),(1614,202317723697199),(1618,68725986992181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507005 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c923cfc2830f3d 0x2ec42e47258a12 0x12e651684b890bb 0x17620ddc1250375) (w 0x202c57949b197fa 0xaf41ea84a89017 0x2492347c8e50d1e 0x259411d88f302de)) (q (w 0x239635488210d66 0x19a250ec3af0d55 0x283613a8277141a 0x28b6295838b0a85) (w 0x1f3c534c03b0f7d 0x29d62b58c6694df 0x2bfa53dc32718b5 0xb4445f4a87877a))) (q (q (w 0xec3e042d187c2 0x2a561f087069517 0x2a5e19d83df0811 0x2a54545ca8b0fa1) (w 0x1c41828434952b 0x1c1c06189290812 0x1c254cca8b078a 0x2a2c54c83df07b6)) (q (w 0x22543be8c7480e3 0x2ffc21a80e10056 0x1c1c0618a8b163a 0x2a2a038c071152a) (w 0x2182038c0710702 0x144a070c2f705ea 0x7d40b142f791ca 0x239611b86a083eb)))) (q (q (q (w 0x7d627d81e103e9 0x4da54ac1370f95 0x202454a4a999012 0x1ffa54ac7db0ec2) (w 0x1d8454a837f1686 0x23fc3fa4a95938a 0x26cc08082951376 0x2074474864306d6)) (q (w 0x6dc01c8809103e 0x26bc14a89b4953b 0x2cc420b8a450342 0x186460b87f5088e) (w 0xe40db8a9d0b92 0xe141e48a9507de 0x5841a5871107c6 0x29d440749af8a02))) (q (q (w 0x180405e83c30512 0x26d637883ef1012 0x207441a826d06d5 0x9243ff89af136a) (w 0x260416980c7070a 0x160438883dd07c6 0xf2449880790b0a 0x27443db82810b5e)) (q (w 0x2a541a5816103aa 0x1f2c1e481610536 0x102406387108503 0xf541eb86448537) (w 0xd2c3db8809102a 0x170c172829a87ab 0x20cc13d83a515ba 0x105c522844706be))))) (q (q (q (q (w 0x202403c87ff0436 0x1dec0ea828b0f6e 0x86e3fa8a950696 0x17dc42a864707a9) (w 0xfbc10d8afd0be2 0x754345877b0502 0x1f2c54a834b0ef6 0x10ec250870a8437)) (q (w 0x86e1c2821a8503 0xb4445f83051301 0x31c1c28435125e 0x86c20287928517) (w 0xa2e388828b0fb6 0x1caa10dc21b0fb5 0x13e44c2429b8a72 0x146c32b87ff167e))) (q (q (w 0xa2c0668385011e 0x10d401386568517 0x86e10d828b0e22 0x1fd450180eb10c9) (w 0x74c1a587ff15be 0x9c51382070fb6 0x8440478505004a 0x86c3c980cd0cae)) (q (w 0x1f2c0b08a95070a 0xa2e4ec88648437 0x2042168c0951679 0xf5e10d83d5800a) (w 0x22c402c81a51201 0x101615f863a80b3 0x16229cc4170342 0x2b8420b8539017e)))) (q (q (q (w 0xf542808365088e 0x21922c2c3d70e22 0x1fd4075834b1406 0x1d843ff84b70b0a) (w 0x2a7a2c2c77b03aa 0xf4441545af854e 0x1fa40f585e3103a 0x1fa22e1c1d507ae)) (q (w 0x24f22fbc3d707a2 0x23141ae83a70b2a 0x7ac2f185eb103a 0x1fa41a5880910ca) (w 0x170c2fb81d507ae 0x2e8447545958ef6 0x38c07587f509a2 0x161440787ff0b2a))) (q (q (w 0x13463b083d50ef6 0x16161ea844b0ffd 0x1922cac16107a9 0xa40e58045004a) (w 0x81c56b8b450246 0x141427d841709da 0x277c25a40298422 0x10ac4fa806d14ce)) (q (w 0xba41f482e116e6 0xa442d89bd0522 0xa2a014c2110a0a 0xba63fa8a0301d6) (w 0x2ec37887110052 0xd2c1b287450172 0x1e4c1ea83d70fd2 0xfa63b0859509a2)))))) (q (q (q (q (q (w 0x38c13d88eb0ffd 0x2f5c01c820914fe 0xf541eb87e90de2 0xa438844b58ec2) (w 0x12d41b287450196 0x13443c9859505d2 0xfa41a583d50ec2 0x16141eb87e907a2)) (q (w 0x24cc2098b8685d3 0x3ac31c88550cee 0x2f443fa43e98506 0x214c45044b58ec2) (w 0x12d422387fe89db 0xf5225ac3d50b2a 0xf5c268879303ca 0x79654c84b505d2))) (q (q (w 0xd741a6834f14e1 0xb7c13743d586c6 0xf5e14183631226 0x2e3225ac0c30e01) (w 0xd3c15e8b6f0b4e 0xdc2282c4e7069a 0x2ecc344458587a2 0x307a2cac231048a)) (q (w 0x1a5c54684c3055e 0x1afc36085cd0a8a 0x11cc4a180e70d8a 0xbec31240e78a52) (w 0x1da414189731412 0x1a5c61e8b4708ea 0x1ac435788550c42 0x1dcc19885170d52)))) (q (q (q (w 0x1dec4fe83650eca 0xf5a2e1c1610ef2 0x27f22fbc037006a 0x27ba312c77b1282) (w 0xac44aa831d0bee 0x206c3108625052a 0x145c35486b110aa 0x1de420c87730506)) (q (w 0x1da42e1876d02c2 0x31242e787688b87 0x2fdc4108697146a 0x165428a86a90d5e) (w 0x1d943b9852901ce 0x39e0dc85c308e6 0x130c349814f0aad 0x155a0a7c5c308e6))) (q (q (w 0x1da40dc814f0662 0x1da2073c0e70ef2 0x72c28e414f875e 0x163c4a98a348a3b) (w 0x229a2abc76f0a52 0x53c0b045c391f6 0x148a0a7c0ed0eda 0x58429d8521170a)) (q (w 0x3ce07980ed0a06 0x1b2c42a815706f1 0x140c0b0887d0ed2 0x27220abc3c9029e) (w 0x6742258123111a 0x13f426a82050ae2 0x8444c4874306f2 0x3cc28180ed0a76))))) (q (q (q (q (w 0x55e0ab876302c2 0x253a26ac0e70eed 0x1db41fd865b10aa 0x1da41e4814f01da) (w 0x261c38c82748a43 0xfac36d8343008e 0x2e42e180bb025e 0x1db407387770a42)) (q (w 0xc2c079874701da 0x14141ae415782ae 0x249c5c5896d05a6 0x174442a88210cc2) (w 0x1b4c36586d10dee 0x1ddc5b5876310fa 0x1db43b2877301e2 0xf240a7836501da))) (q (q (w 0x1dbc0b087690a52 0x111c3b8415782ae 0x1d1c3bb80e70ede 0x24121f5c82d01e6) (w 0xc9c23f852187ea 0xac4518867510fa 0x182c41a861f0d86 0x18f43198639118a)) (q (w 0x1dcc3b7895912a2 0x3cc3a3814f0eca 0x170e0b080ed0eda 0x2d54175c2eb00cd) (w 0x32c150802b0016 0xc418c86db04ea 0x1c6415982b11296 0x18e430f82950e8e)))) (q (q (q (w 0x1db4079814f06b6 0x170c1f58b4101da 0xddc1a48375052a 0x53e3b481570a06) (w 0x170c0a7827b16a9 0xd2414a852311ee 0x3cc281837706ea 0x3ce3b483eb02ae)) (q (w 0x1d8c01889c70ded 0x3b43b6816103e6 0x53e3b480f30ed6 0x55e60889df153d) (w 0x1da21f5c5711661 0x584076876d03e6 0x170e47b80f30ed6 0x148c3d3882d0eed))) (q (q (w 0x18e441a861f11c2 0xd2c4ac89510c66 0x53c0b08769075e 0x1db4079876b0b86) (w 0x170c5a6876f01da 0x1b2c42a883281e7 0x1bdc48b81650cf2 0x1d8c47b82970ee2)) (q (w 0xf440f9859301e2 0x1db40b083af0a52 0xe0c3b5876901da 0x234447940ed81e6) (w 0x3ce022898c81e3 0x53e07688450ef1 0x19ba2c9cc35113d 0x105c2e1c4450fc6))))))) (q (q (q (q (q (q (w 0xa7c1ef8b7a8bef 0x1c6424c8b668c4b 0x1daa24cc76d0702 0x126624c814f829e) (w 0x251c45e85210cf1 0x39c3b2877312b2 0xebc3b7873f0ede 0x15fa290c4990a52)) (q (w 0xf2433e89d70496 0x4bc1698b67090a 0x1dcc38c87770d0e 0x18ee20c80ed0ef2) (w 0x26c225fc4bf13ad 0x11e425f8a8f18d2 0x281c40b85210c76 0x182c28487650ee6))) (q (q (w 0x188435388350d66 0x28c450e86b10cc2 0x1aa4410863f1716 0x1da41d786f70a26) (w 0x126429480ed0ef2 0xd3443b8a088a43 0x64c19883271216 0x1dcc2ad855f07f2)) (q (w 0x1aa442a87690eca 0x19844b686a7106a 0x144c38c861d0d62 0x14843bd89fd0932) (w 0x8aa30ec0ed0ef2 0x18ee27a84fd0116 0x1c6431d89850d8d 0x135231dc50913fa)))) (q (q (q (w 0x1bda26ac76f090e 0x1dda31dc77b0c76 0xe942a3861d0192 0x1064076877913fa) (w 0x1dec24c876909aa 0x1dec26a863b0a42 0x148624c87690a42 0x2d1c2d285591101)) (q (w 0x1abc34b81b90662 0x242c2c9461d8a26 0x9ec07e8aa902ca 0x18743bb81df02a6) (w 0x1dcc2638a7b1416 0x182c3b481250eca 0x188435388350d66 0x1de428986b10cc2))) (q (q (w 0x1dda0efc41901da 0x164e20b89fd0b86 0x184408085b701f1 0xd414a829d0886) (w 0xcc43d382b1006e 0xe5c03a862a806f 0x9c42bc8a8f12d2 0x16fc2e285c70baa)) (q (w 0x4b401a801904de 0xa1421780e30266 0x11c401b827b04fa 0x30f425184a1094a) (w 0x3240dc8331168e 0x135420c84170b26 0x1d943b989fd0076 0x1aa43b4850903e2))))) (q (q (q (q (w 0x188435985cd0d4e 0x144c35786970d62 0x6607687790932 0xcc45a384a508f5) (w 0x1d42fb877680eb 0xe1c4b684bf079a 0x1ac433083ef0eca 0x28c450e86af0d2e)) (q (w 0x144c35488210c7e 0x3b43bc8769075e 0x1dec29084990a52 0x253c3b740758032) (w 0x643bd83af00ea 0x126428986a910aa 0x6607687790ed2 0x303459485571149))) (q (q (w 0xebc121855d0942 0x1a9c41a87690402 0x7c445685290a1e 0x1de400c8747022a) (w 0xe8c0fa407581da 0x1da438c844d090e 0x1d1c0f888ad0f42 0x27e41be40c98032)) (q (w 0x1dbc4b982950e4a 0x3243bb86df0662 0x145427d86b10c42 0x1da43d0820109de) (w 0x142403a877b13fa 0x7c445680ed0ef2 0x1d600c8747022a 0x22b43a182a50cdd)))) (q (q (q (w 0x643a3811503e2 0x53c03a876d10ea 0x2ec55a40198ee2 0x32625c83fe80eb) (w 0xec41fc82d90a7d 0x29cc282895081f3 0x9c613e8362829f 0x1acc2e88765029e)) (q (w 0x924536884110aa 0x150c29f81710ee6 0x1da41d786a91042 0x144c35388350a52) (w 0x3b43bc80190ec6 0x27f44d384d0829f 0x1a9c41a87690ed6 0x3b43bc87630a26))) (q (q (w 0x12dc0a7429d8032 0x270a0a7c29d06ca 0x12843b88507088a 0x137c47e870b0202) (w 0xb6600c876309ce 0xb641cbc39906b5 0x174425b84870832 0x1da435488550d66)) (q (w 0x1de428986a7106a 0x77c3b842d981da 0x5742a741df8ef6 0xfcc43d85270ee2) (w 0xb6424583a503be 0x1a9c41a8769090e 0xa7400c87630a26 0x1d1c07687790ef6)))))) (q (q (q (q (q (w 0x227a0a7c76d029e 0x9f41f988a11462 0x12940b880371432 0x30f428384170942) (w 0x994198877117c2 0x9245858a1f1082 0x1d8c3b287730372 0x1dbc3b48005140e)) (q (w 0x1acc2e6860b01ce 0x1a9c41a86a91042 0x1a5c35886610c42 0x53c3bb85170d5e) (w 0x1de400c87470eda 0x139c06e403781da 0x134c226877081bb 0x2eac2b786db039a))) (q (q (w 0x1ac4330876d006e 0x3b431f84710a76 0x144c25086a91042 0x862073c0ed0ef2) (w 0x141c20b84491816 0x1dc42c784a508f6 0x2bac25080e70eee 0x1d9429486ab0c7e)) (q (w 0x1acc2e88769006e 0x25b4354882110aa 0x20d442086b10cc2 0x1d8c3b685130d4e) (w 0x39e07687790032 0x105c21c8aad0851 0x53e25087710a0e 0x2e242ae84df0bd9)))) (q (q (q (w 0x1da43b28419029e 0x5763bb83311082 0x11d44a884770a09 0x1d8c3b287730ede) (w 0x17443b483650032 0x25b435488550d66 0x144c35886610eee 0x1dc20efc0ed0ef2)) (q (w 0x77c0ae82198892 0x20d43548855006e 0x1abc34b86210d4e 0x144c358866112da) (w 0x39c3b680ed0ef2 0x121c3bd41df88e2 0x19f42ce80dc853b 0x5c458542d98906))) (q (q (w 0x182c1b282d902d6 0x77c14e8419096e 0x174400c876301ce 0x3b43bc85130d66) (w 0x120216cc76d0ed2 0xb642f685d30cfa 0x77c25b829d0832 0x21543b487650ee6)) (q (w 0x1ac4330896d0d52 0x144c35388351082 0x39c07687790eda 0x1da44a8839683bf) (w 0xf5214ec4b70ef6 0x139c0fb81f9003a 0x17443b48773053a 0x25b435488550d66))))) (q (q (q (q (w 0x1db428986b10cc2 0x3b43bc80190ec6 0x74c366429d81ce 0xa7c080812f03ee) (w 0x57421c843b092a 0x1dbc28384170892 0x12ec51b84a10ee2 0x77c14e87770662)) (q (w 0x643b180e70ef6 0x1acc2e88769006e 0x1a9c41a86a910aa 0x25b435786970c42) (w 0x1de428986b10cc2 0xdea073c76d01da 0x17e2073c0e70032 0x141c20b89a30f62))) (q (q (w 0x1db41d7877b0ee2 0xdc07383a50ed2 0xebc3bd84870e32 0x5763b680e70ed2) (w 0xebc3bd848b090d 0x574229848683bf 0x1da41d7877b03be 0x5763b6803701ce)) (q (w 0x9240efca1f14ed 0x25644b987a70036 0xd943b287730ede 0x1a9c41a83a7075a) (w 0x1da428786b10c42 0x1de400c876301ce 0x5743bb833101da 0x86601b82190eda)))) (q (q (q (w 0x12240a7816b17c1 0x1a5c358862108e2 0x3b43bc850f0d5e 0x93420c87770662) (w 0xa7600c8763049e 0x10e424a829f025d 0xa7425d84a1029e 0x1ac431086f71252)) (q (w 0x141c3bd87770662 0x1abc34b8771082e 0x4be07687790a1e 0xac413d88bb1269) (w 0x2e242508439052a 0x25fc20b812f143e 0x1d9420c87710a0e 0x1a9c41a83a7075a))) (q (q (w 0x1abc34b86b10c42 0x39c3b483af0a1e 0xcc40768779006e 0x8643b6815d0eee) (w 0x1d943b981de806f 0x1e9c00d82490eee 0xdc3b7895912e6 0x18840ae87770662)) (q (w 0x143c35386b1106a 0x1da407383ad074e 0x1de400c876306ca 0x1d8a01bc76d01da) (w 0x3b43bc80191046 0xdc3b589fd0ef6 0xa5438440198eda 0x1aa442a89731226)))))))) (q (q (q (q (q (q (q (w 0x1dc201bc6b10c42 0x1bdc00c87190b22 0x1de43b480050ed6 0x78c366401981da) (w 0x1a5c4a440e791ae 0x2102076c0eb13d2 0x2f8425181cf11be 0x9240ea8145045e)) (q (w 0x27a434b81b9048e 0x3b607680eb0f32 0x14c40ed824d0439 0x53e00287be825f) (w 0x192a0aec0bb04c5 0x222c049816302da 0x5b602280c10e62 0x1cc45a289a70f0d))) (q (q (w 0xf741f18a6083b7 0xf9c1f28a6083bf 0x9c031831683c7 0xbc182806a804f) (w 0x192a013c199004e 0x78c0ef816d007a 0x1343254063808e 0x76c2bb86ca82db)) (q (w 0xebc022816d00c6 0x1f741a5803b0fea 0x78c3e787bf03be 0x5b405b4063808e) (w 0x9a0ccc0630182 0x2d140b189fb033a 0x56c11240278e62 0x9e3988b45004e)))) (q (q (q (w 0x9c53080950161 0x66403180470182 0x9e0b6864b008a 0xf2419882370ce1) (w 0xd042d140638a52 0x9c06080630fba 0xc1c1a340638c96 0x12dc03181df0b46)) (q (w 0x25632580270182 0x24c3e781db015d 0xd0c28e81cb03c6 0x1cc401e85a300ca) (w 0x192c02680270182 0x6661a285a282db 0x2543f8816d0fba 0x25632580270182))) (q (q (w 0x192c01380c10331 0x1f741d7863682db 0x301a0b6c52902da 0x78c3ee87cf075e) (w 0x5b43f8806303be 0x1b2c36888210cc2 0x65c5424063812a 0xdcc1c1802f0ae6)) (q (w 0x65c11e854e812b 0x1faa0b6c02f119a 0x264c04a816d054a 0xf9c0268731007a) (w 0x192c0f184b7078e 0x1f3c0f182e507c2 0x168c03187f50076 0x25632580c1004e))))) (q (q (q (q (w 0x1fc41a1849105e1 0x78c1e38293012a 0x18c3fa803b0f9e 0x3042d14063804e) (w 0x5b64c28662812b 0x6663ed81e50f95 0x2dba0edc3dd05a1 0x14a417b89d701f2)) (q (w 0x1ac433086a91042 0x285c0ca41df8a26 0x78e01d87c6832b 0x426084824f1259) (w 0x2ce0598313015d 0x1f0210cc1d91855 0x69a10ec7d1000a 0x5bc0f741a7889a))) (q (q (w 0x1bfa0b7c23b11e6 0x93638082258076 0x1e120a7c14f0f9d 0xebc0ac4293870a) (w 0x1e1448e83330f26 0x1b741e484b31672 0x20c042806d16ce 0xa4415f82e705c2)) (q (w 0x5f44e7842904f6 0x5ec07e815102e6 0x111c20b85011926 0x2662041c7810e3a) (w 0x278c0f741598426 0x2794215816501c6 0x128411b83eb098a 0x1ab4223841705de)))) (q (q (q (w 0x1e0c0ac8b310f16 0x14e214ec7930032 0x105c28089cf1162 0xb46598856b088e) (w 0x2ffc1f682290155 0x127c15f82c305da 0x54412089e50302 0xa742b580cd05a2)) (q (w 0x2cc422384170a02 0x26640ac808302b2 0x5640418a5e8303 0x2792041c1811332) (w 0x24720acc4b302a2 0xe0c52f41818a8e 0x1a6c26c42298106 0x47420282a68483))) (q (q (w 0x105c4e7843b0872 0xa4e1498082853b 0x8dc2a183af0f01 0x12845d286cb1042) (w 0x64223841705de 0x8a43c985290526 0xa4e1c187828453 0x662041c0830452)) (q (w 0x1e82114c73b0706 0x111c11441f583ea 0x132c0a181f4854f 0x111c258820f1762) (w 0x248c5d24143882e 0x105c22382ef0942 0x7d61d78019046e 0x1b8c51f80290e01)))))) (q (q (q (q (q (w 0x7d41c1875110ba 0x50c003812b075e 0x105c22382ef07de 0x1cec00c82a7046e) (w 0x15c45714029888e 0xa41f782110287 0x7d624f89e48053 0x2dda153c309068d)) (q (w 0x111c10781150596 0xe8c23484b28597 0x105c17782110596 0xb2e0418029088e) (w 0xb2c0c0cad50301 0x27aa014c0830052 0x2622165c56706fe 0x2aba168c083088e))) (q (q (w 0x111c39d42d989c2 0xbc610d87e885db 0xbb410883850285 0xec3e641438106) (w 0xbb40a183850256 0x50e041802905a2 0x36c1c284af0e05 0x12c456e88eb091e)) (q (w 0xd7a06dc417088e 0x1ef41a586bf10c6 0xb4606d838504f6 0x11c421580e30aa9) (w 0x1f341a582d1155e 0x1ef42948237088e 0x36c13d8385082e 0x2dac00c818105e2)))) (q (q (q (w 0x20c22381430e76 0x83c10040298052 0x22c45db4083822a 0x20c227820f034a) (w 0x113c10781151652 0x1e0409b87828107 0x20e041878b0706 0x36e1d7834b1079)) (q (w 0x259a09bca8f0511 0xd0420840838106 0x286c5c083c10287 0x8b4171418181a2) (w 0x172c40d86a51272 0x60436e80390266 0x60607583830596 0x1e140d2c3e90f29))) (q (q (w 0x140428d895d0302 0x1b243c981b90f02 0x23dc04187490f1e 0x1e020c0c0290f0e) (w 0x1d240dc8787034a 0x2c942b387850a02 0x1d2436487930706 0x604014878711ee)) (q (w 0x6063c1878f0106 0xec0f286c911ed 0xa43c387810302 0x60604187490f1e) (w 0x1b0c2ca846b0b9d 0x23140dc8c9d058a 0x20f432086930d96 0x1ab42c3891b0a52))))) (q (q (q (q (w 0x794239834b0f16 0x1d2401487870076 0x1be2107c78f0106 0x1e0c168c0070b22) (w 0x92c0e742e3841e 0x20d440c8ae5048a 0xa544b989750c32 0xd341bb83790792)) (q (w 0xbb619886ad09c6 0xcc44b9829506f1 0x23a176c2ed12f6 0x252c01886dd0196) (w 0xbb41a4897b0f4e 0xe0c4ae82e30f0a 0x1d24280820f0f06 0xa43c3878f0106))) (q (q (w 0x7a20c0c7810302 0x1afc4b2854514aa 0x11cc51582830d8a 0x19dc361896e841f) (w 0x83a171c639118a 0x83e0c0812b046e 0x6211cc2390601 0x2b04272420f841e)) (q (w 0x2c8a17bc21105db 0xbdc0e9857d11c6 0x8dc3f6852906c2 0x289c32542f78696) (w 0xc1610880cd011e 0x6e418282f70f9d 0x83c3aa812b0032 0x1bec04181810052)))) (q (q (q (w 0xb8c489420f870a 0x7a2171c4730506 0xd2c17142d985b2 0x83c2c6821a85c7) (w 0x1644386420f8302 0xd2c145421b800e 0x3ac141821b0fae 0x1f1c3ae87f10032)) (q (w 0x83e0418029041e 0x8cc1b883010d1d 0x137423f847d0a86 0x19dc3618b871272) (w 0x1b2c31c88c517da 0xa0c3cf89510c36 0x3ac40087af07a2 0x203c3e383af0696))) (q (q (w 0x1d743f287f103c6 0xa4041820f0032 0xde408f827685ef 0x198a182c0070e86) (w 0x14041c18305054a 0xbdc3eb83058302 0x60217bc1810422 0x13f417643078422)) (q (w 0xc12176c38302da 0x9140a24305860e 0x602183c1d7045e 0xebc2be43138256) (w 0xec65287f4862f 0x6e40d243478f9e 0xc142808313068e 0xa2a0d2c02905ee))))))) (q (q (q (q (q (q (w 0x1d3a145c8c109c6 0x1d44500876101b6 0x20c01481a50eaa 0x69600c830505ee) (w 0x643ee86c90ea5 0xec17687cc860b 0xbdc3de83050fd2 0x83c01480830302)) (q (w 0x20e0c08211034a 0x20c3c2844b1311 0xa0c11b85548303 0x3ac01d82e90696) (w 0x6043e687bd024a 0x60601487dd0106 0x1d4c3968b4908b1 0x60600c87850302))) (q (q (w 0x604041838514ad 0x69611b80188303 0x150c35f886306c5 0xa0c1d78529046e) (w 0x1e1c0c087810032 0x29643c940298052 0x1e4c42b82930052 0xa2a014c0830052)) (q (w 0x2b4a107c28301d6 0xa2e04180290422 0xa4e1df83c716b1 0xa5e33c82970571) (w 0xae6255829f0879 0x1594014844b0451 0x7ba041c0830516 0x8a607586d312ca)))) (q (q (q (w 0x60401483170255 0xa600c8083046e 0x3d2041c0c30169 0xa0205ac261030a) (w 0x23d435c8101106a 0x1f1a07ac52911e2 0x8dc0148249137e 0xa065a487ba8303)) (q (w 0x1154305815d0dc1 0x22244d381010da6 0x92411b856b0f7a 0x2f6401482810302) (w 0x9fa0aec0190426 0x240c21082ad050e 0x21045288819039e 0x24543df84131056))) (q (q (w 0xbbc40d881d106a 0x196c32c865d15c2 0xff425084a50946 0x1f0c0f886ad109a) (w 0xf4401482490662 0x10c1b786508303 0x60405d86ff0dc2 0x259c3e387bd1792)) (q (w 0x5743e5875b190a 0x576109844f0a02 0x231a0c0c9451885 0x9fe10983851372) (w 0x57413f87a30f99 0xa412489be84ff 0x9fc140c019046e 0x1f341c2896684ff))))) (q (q (q (q (w 0x57413f82f10076 0xebc2f3801884ff 0xa2e13f815d050f 0x199a156c1d51665) (w 0x19944b683d5002a 0x51c07182ad0c7a 0xba601d80430fa6 0x1b8c17481170ccd)) (q (w 0x113c00c87d7066e 0x84c3ad80290492 0xa2c0cc827f0076 0xdbc33342e982ba) (w 0x84c3ad844f0086 0x244c5be42ed8e02 0x2e3406e800305df 0x22cc42a85bb0b42))) (q (q (w 0x180c5478a91103e 0x1b8c535885f0c02 0x1f5c3e9812505da 0x7c4356801903aa) (w 0x84c3ad80290492 0xeb414581990076 0x57613f815d05d2 0x146213fc2ad0da5)) (q (w 0x1582145c6430202 0x9fe5b383c904fe 0x1fba0aecb4902b9 0x137429784a50946) (w 0x1ab443d856114a2 0x206c300883503e2 0x92401442e98c06 0x1574250829c85db)))) (q (q (q (w 0x111c59888350706 0x275461f87dd0c02 0x12dc0dc8571034a 0x1d4c17681f10a02) (w 0x14a429d802902ba 0xb3e0ea82ce853b 0x52c0d581450909 0xbfc2f0890b0d06)) (q (w 0x21f42ae838b05be 0x1b4c478814b8a82 0x640ea82cf0d8a 0x1f8417681f10d5a) (w 0x14a4014815d0ea6 0x1f320d2c1a5053a 0xa7642b838300fa 0x105c215847112c1))) (q (q (w 0x7ac3ee80e30252 0x640ea864317e2 0x25942e685d10a02 0x1b4c0dc86cf0d2e) (w 0x2fcc00c42f78052 0xbdc22387dd060b 0x1d4c01486d312ca 0xa9427c8b3685ef)) (q (w 0xc4e5b3866d130a 0x4e444f81cf1811 0x137429784a50946 0x1ab4528855f0ac2) (w 0xe0c5b3431783e2 0x4e609c8bc6868f 0x4e433d89650609 0x14bc25284a3039e)))))) (q (q (q (q (q (w 0x29442af856109ba 0x111c3ee83470792 0xa43f081f10d5a 0xe0c14e83128273) (w 0x108c3e681390a02 0x1d4c14e87e505ee 0x40464485608273 0xd1c00c83c90c86)) (q (w 0x105c22384230f9a 0x180441a881f0a02 0xa743f281b904c2 0xbde01487530272) (w 0xbdc3ee810d0031 0x4e413086031166 0xa743f281b90052 0x5740d282f10ea6))) (q (q (w 0x1c9a086c2ed000e 0x27ca09cc22d019a 0x4e420881450682 0x288c1b441398782) (w 0x1f5c1ef8b66834b 0xeec54d87c70076 0x1fc40ea8139034a 0x98209cc75d019a)) (q (w 0xd04174822d13a6 0x102c5bf83c90e4e 0xb2c1e286351446 0x1d543a78a010506) (w 0x24420d2c567070a 0x2594167822d17e6 0x149c299887b0da6 0x102c20883c90b2e)))) (q (q (q (w 0x3340d283c51446 0x58459888570272 0xa41c2853b0ace 0x23c4514814a8273) (w 0x14a416786c50da6 0x8dc0ea81f10d5a 0x242c1ca859a8297 0xa20d2c2ff121a)) (q (w 0x43409c82f10296 0xa760ae800705da 0xe1414e8a570eb9 0xa7600c815d021a) (w 0xa7400c8237137d 0x43409c82f10052 0x4360ae800705da 0x7c4356823b0205))) (q (q (w 0x4e608383d48207 0x52a0f9c1f30f7d 0xa44475429d8492 0x79c1cf85e28597) (w 0xa400c81d5046e 0xba616580e3021a 0xa6a17bc15d01f9 0xbdc0aa8a0506ae)) (q (w 0xa6e161802903e2 0xba414d89a911d5 0xa6e22384170a76 0xa6c08681f30051) (w 0xb2c45482ea83e7 0x38c438804d11d6 0x1cf449280b90dc6 0x1a743058965123e))))) (q (q (q (q (w 0x14044d08be113be 0x105c01483ef03e2 0x1f3c57084a1088e 0x6e400c8237021a) (w 0x5740f987510fae 0xa7214dc1f30e02 0xa6c29d8029096e 0x5740f987510032)) (q (w 0x1d4429d814a83e7 0x6401484b702ba 0x1b2400c429b85da 0x5743a8829b0fae) (w 0x36c086429b83e6 0x1b243a781f30536 0x36e00c81f302ba 0x1b4c3ac860b0169))) (q (q (w 0x1ab44d388890296 0xa411b853b03e2 0xa6c0f9810d02ba 0x2d600c82ed01b6) (w 0x1d74124814b0031 0x14ec0ae80290502 0x7ce29d829c81b7 0x11c140c0950581)) (q (w 0x24bc5bf829b8686 0x40437a86d90572 0x14ec00388890296 0x2ec22584b7016a) (w 0x6411b810d04c6 0xa40ae80db05da 0xb4c0c781a4853b 0x2dfc409855d169e)))) (q (q (q (w 0xae449788351166 0x1d6437a86010c06 0x22240a5829d0202 0x640ea82370a52) (w 0xa40ae81f10d5a 0x12dc05a810d0a76 0x2d606d82ed0896 0x105c07a83af0e9d)) (q (w 0x75411b814b0eaa 0xa40ae85010032 0x112c25b810d0a76 0x2d605a80db05da) (w 0x4044dd88710e09 0x20d42ae84e103ee 0x1a7434880b90ba2 0x9240f88be11092))) (q (q (w 0xa408681b9061a 0xe0c51740db8942 0x274c441898f01eb 0x92443880b9018a) (w 0xa40f884a1021a 0x36c37a815d061a 0x26544f940db82ba 0x3d43eb414b8352)) (q (w 0x21c405c888307a2 0x2a7c012814b0e1a 0x1fc420b84471376 0xc3418480db0eba) (w 0x140425084ab062a 0xa4124815d03e2 0xe0c5374025821a 0xa7c517870481b7))))))))) (q (q (q (q (q (q (q (q (w 0x1fd406d8a690f9e 0x9605a802515c2 0x3742a98b2b02c1 0x19842d3862707fa) (w 0x182415e85e1103e 0x212c25186010c06 0x7c4356884904ca 0x298416987ed0492)) (q (w 0x1fc40dc8331004a 0xa43aa80db10ae 0x2d43fa8a69021a 0x18c5b340dd82ba) (w 0x37405d86e70032 0x29a43e780070e0a 0x43405a87f501b6 0x215c0ac40638f7e))) (q (q (w 0x3764cd86e081b7 0x36e223841701b5 0xb9c4f2891d1131 0x66450a849515ba) (w 0x105c01280b502ba 0x3d60318ae1088e 0x9fa06dc49501b5 0x15c4262842b01c6)) (q (w 0x1c1f7815d01b6 0x128420b80290492 0xe0c598810d15c2 0x260206dc4470032) (w 0x111c07a80db0e5e 0x5740128063082e 0x24bc3824025816a 0x2d43fa8a6f004a)))) (q (q (q (w 0x1f5c2ef86e280c7 0x220c13283d10c0a 0x2e402c8b7881b7 0xac4ca814b01b6) (w 0x6840cd82a7052a 0x28041488add0916 0x14042d781570332 0x2d40ae83ef03e2)) (q (w 0xb0c16480290492 0x12842238417004a 0x166086806315c2 0x1b34259815b1409) (w 0x94164850110ae 0xa40f88ae1082e 0x36e03180590706 0x13142158a6715b9))) (q (q (w 0x2cc44c280db0ae2 0x2b8402c838306aa 0x940318417088e 0x1f2a012c10d07de) (w 0x1d840128019041e 0x1d3a02cc0b502ba 0x283c1fe40638506 0x23a4420889e81b7)) (q (w 0x30f423a8249143e 0x207c41a869d1486 0x173411a822f1036 0x305c47f85cb0b92) (w 0x7c435681b901d6 0x9408683310052 0x1f1c107801881eb 0x215c012815d0eba))))) (q (q (q (q (w 0x1374390414b80b2 0x19dc4208a1f10f6 0xf242f185e9106a 0x3ac183824717e2) (w 0x92400c8b6703aa 0xa400381f10d5a 0x52c0dc8025021a 0x190c5c18a1882af)) (q (w 0x174441a86970cb6 0x18f4319863910aa 0xf244c2834906be 0x645b38631134a) (w 0x1d3c031833112d6 0x7c435681570eb2 0x94003815d0052 0x1eea0a5c10d0296))) (q (q (w 0xc5c20a4157841e 0x264c3ea83c90492 0x1b8402687a90546 0xec1128039017e) (w 0x290c080803102ae 0x19dc34b89770266 0x178c2f488350b12 0x198c0ea80eb17e2)) (q (w 0xfbc0f881b90032 0x52c014810d1402 0x16442b802502ba 0x5640f187d682b3) (w 0x1660a5805910ae 0x620a5c6931879 0x664500802502ae 0x57405a80590706)))) (q (q (q (w 0x10f408089ac82af 0x11c418584130352 0x152c0588241133a 0x14d404984ab00a6) (w 0x8f43ce81630526 0x1d6c26d808d136e 0xcc43e38bcb0896 0x4340f885010632)) (q (w 0x6645008029000e 0x940ae80b50706 0x904238849c82b3 0x21b4255854b0cb6) (w 0x58c1d282930a6a 0xec26d89b70f3a 0xa4c55d8b5882b7 0x22e4046815b067a))) (q (q (w 0x1f1c5e5844b0eb6 0x1c01481f10a02 0x66401d810d004a 0x3d2046c0b50706) (w 0x8b404683610096 0x1f0c0f886ad028a 0x1b840ac807b00f2 0x9241e88209017e)) (q (w 0xa408685f303aa 0x940ae8a0101d6 0x2d41c181990076 0x134c26e8b8e8097) (w 0x8a4256867b10f6 0x112c116823d059e 0x6e43e38bcb011a 0x1b840ac804b0352)))))) (q (q (q (q (q (w 0x1c0758209017e 0xf44014803b0492 0xe0c0cc8a01021a 0x64012815d016a) (w 0xe0c0cc8157044a 0x198a012c0b500b2 0x33c0a140298016 0x16613e8bac8097)) (q (w 0xf6203cc4a31099 0x128c23d407b85fe 0x2d61e983f8811b 0x3d61df83c70051) (w 0x190a086c22f127d 0x60c582414398be 0x1f3a0a2c10118be 0x10c20abc70507c2))) (q (q (w 0x56641087ad04f6 0x12a0adc0250ead 0xf9404c415d8786 0x1744496409986aa) (w 0xfe41e68b8882c3 0xcc432e869512da 0x69600287508337 0x1bd205ac0e10169)) (q (w 0x6943a740e183b6 0x3c60788c688413 0x2732112c4350de9 0x8a64e58b7f0782) (w 0x2dfa120c3df080d 0xcac0f4424787ce 0x98c1338187132e 0x27c0ba80ae830f)))) (q (q (q (w 0x129451c84c082eb 0x2abc0b3864c84ff 0xa4e11a88d104ce 0xa3614688dd09d1) (w 0x1f2414ec0250f81 0x100c64781808547 0x2084294847317ee 0x1a5c35388350d52)) (q (w 0x204a153c73f0d5e 0xae6294855d00f6 0x1a5c35388350e69 0x3a444742c98d5e) (w 0x12dc28681ba8597 0x1ac431086b30b9a 0xb9e28786af0d2e 0xba60988c030569))) (q (q (w 0x20842018bf70301 0x3132175c5290d52 0x12f462082171472 0x1aa4410802117ee) (w 0x218457586af0d2e 0x144463086a7106a 0xec3e842ed8a52 0x8c411c42f78546)) (q (w 0x22cc41082d88473 0xbfe0038a0c85b3 0x8ec096816b11e5 0xec0f2412d81ca) (w 0x142c4af8b5a83cb 0xc1638f898a8477 0x1e32183c739011d 0x317a185c8b310aa))))) (q (q (q (q (w 0x25944648b1b046a 0x2abc16f8484861b 0x1f6a189c2370a86 0xc561168237180a) (w 0x1f6418bc0250fa1 0x63c0c980d88657 0xd0e0d684c10327 0x24ea1a3c8a10985)) (q (w 0x208407843578ae6 0x1acc30582630d52 0x20d414b40f18a26 0xea41fd42978a52) (w 0xca44204369879a 0x1a0c539857f151e 0x14f4242896d0cfa 0x91e1f282468653))) (q (q (w 0x19fa1b7c3a90bc1 0x56c3af43718396 0x85c0b8832886e7 0x28741d782a901f2) (w 0x2a4a10bc5291026 0x15a420643298496 0x1446c875086ef 0xe0438a8b670e9e)) (q (w 0x1d7c3a780050ea2 0x18c21bdc757004a 0x26f41488803012a 0x1d400886f50db2) (w 0x1d4c10b87610916 0x208441a866106f6 0x144c35486a70d62 0x105c20c874b0eb2)))) (q (q (q (w 0x12dc3a780250ebe 0x1bca10bc757088a 0x15b4025437b8662 0x141c01282d516fe) (w 0x3441c08a970a76 0x1ac4330837b0ea6 0x8243a7875d0a1e 0x1d5c012875f042e)) (q (w 0xf84635823a8097 0x189428f82430dea 0x33443e87490032 0x182c104804b13a6) (w 0x1d4c35388350d66 0x143c358866106f6 0x943af82170eba 0x202a025c74f0eae))) (q (q (w 0x153c2ff85270946 0x59c492437b906a 0xca400e830c872b 0x20d42e8882911fa) (w 0x1acc353875903aa 0x1d7c10b875d0a1e 0xe5e00c8757004a 0xdec44f822d18a1)) (q (w 0x158446a88190946 0x200a1bdc8350652 0x31c11d8409086e 0x105c12186f507c2) (w 0xe0416a862516fe 0x14bc1bd423b8a0e 0x8921bdc8350abe 0xb4c24a837b0476))))))) (q (q (q (q (q (q (w 0x189416a8b7f14a6 0x10643a587590702 0x1acc30585070d52 0x1d7428786a7106a) (w 0xe5c3a4804b0ec2 0x943af82170412 0x15cc5fa42258eae 0x94523823d0116)) (q (w 0x125412380488477 0x1b6437a823b092e 0x1c54112875300ea 0x1d8428786b10cc2) (w 0x8241cb87490096 0x1d5c012875f042e 0x1d84143874e8097 0x5ac5f084808413))) (q (q (w 0xb4c2e988a10cfa 0x106423884290522 0x18841b2896282d7 0x1754308827b0d62) (w 0x122c214829105a6 0xf340b586730eba 0x1a5c3ac874b0a76 0x943af85130d5e)) (q (w 0x12c1e98209082e 0x31a40b280fc842f 0xfc41ad84df0aba 0xa441698a8f042e) (w 0x122c0a9842904f6 0x1a5c0b586730eba 0x1a9c3578855106a 0x144c1e683d30d52)))) (q (q (q (w 0x1d7c025874b0eb2 0x824250853b0e9e 0x10aa0b5c025082e 0x4ec10bc42914ce) (w 0x896283816b082e 0x15645a881f70e91 0x26433981d302c6 0x2dfc3ae86cd0a66)) (q (w 0x11c424b84950916 0x1abc2e88697044a 0x40428986f50d66 0x5ac21c843b053e) (w 0x105c02587150412 0x266012875f0a0e 0x2dfc36681d311f9 0x5ae2838417092a))) (q (q (w 0xbf4176840300f5 0x1d2c3ac816b0ec2 0x174423883650096 0x143c35488210d66) (w 0x943af874f0eba 0xbaa03dc1010e92 0x143c17e82ed094a 0x58c29b8b7e82d7)) (q (w 0x105c38a8497092a 0x5ac3b041f78a0e 0x1ec00c8b5103ee 0x1d7c3a587590eba) (w 0x10ec04c874f004a 0x105c21c829f052a 0x58a03dc4710a0e 0x141c20b8b510a6e))))) (q (q (q (q (w 0x38627b80e082d7 0x13fc1d080830de9 0x4840ce819f01c2 0x12345bf835502d6) (w 0xf2438a807b091e 0x4ec04c87530096 0x105c21d8439053e 0x105c09d82170a0e)) (q (w 0x5440fa407b8a0e 0xc2440184c90966 0xe0406684090816 0x105c02583c90a76) (w 0x20e03d80990ea6 0x54425d847113c9 0x2a5c20484b30632 0xe0459686d901a2))) (q (q (w 0x1abc34b88c30eba 0xf2404187610a26 0x943af84170096 0x1ec25080990ea6) (w 0xf241c08b6680f7 0x1b62041c04b0e2a 0x46c02484651736 0x1bd449d815104a6)) (q (w 0x1d4c2b980090ec2 0x12c1e487150106 0x1ac433084450eba 0x1ec28b86af0d2e) (w 0x64012875f0e9e 0x174457e80188107 0x943af85170d66 0x15ca04cc0830e92)))) (q (q (q (w 0x24ec238852716ea 0x8b40c18c9d17fa 0x75400e8b1b061a 0x1d8404c80190c86) (w 0x11143ae87150eb2 0x1a9c41a86b30ba2 0x1ec28b86af0d2e 0x25ac3a480250ebe)) (q (w 0xe0420540998106 0x1bd454787530186 0x15b45fe82310bb2 0x95429484331286) (w 0x1d644b580990a76 0x1d7402583c90e96 0x2154359860b088a 0x1a9c41a86a91042))) (q (q (w 0x1d7c3a7807b0a2e 0x12e0418749004a 0xb5203dc3811619 0x1d9a041c50306fe) (w 0x12c3ab409982d2 0x12e1b9874f034a 0x1bd421a829f0ead 0x12c1e183bd16fe)) (q (w 0x1d3c00283728187 0x344061875081a3 0x38600a83d48187 0x486496801d1061) (w 0xe940ad8c470ebd 0xdca09dc0190096 0x5a632e88cb0a1e 0x15cc11e84970b65)))))) (q (q (q (q (q (w 0x1d2408d8957104e 0x15642218101125a 0x141c138819b0942 0x21543ab8417053e) (w 0x1acc35488cb0ba2 0x1bd40ad875f0a1e 0xfe41ff83c90172 0x1c5425b833102d2)) (q (w 0x1d4c1d284190e96 0x1d3c0f287510186 0x12c1df83c716fe 0x1d5a061c13b0ec2) (w 0x2dfc061875d0d0e 0x1d8402583bf078e 0x1d3c09d81e50ea2 0x30e1c18bb88097))) (q (q (w 0x1d02025c04b0031 0x8dc1e786bb083e 0x1d8209dc821075e 0x1d541d283c5146a) (w 0x2b94489415b8096 0x1aa442a806318c6 0x1ac431086a7106a 0x1d3c02587550a2e)) (q (w 0x2a0c1c5855a82d3 0x13040d881cf0a5e 0xf5a0b5cc350976 0x104c5c38421001e) (w 0x12843ab85070872 0xac400d829502d6 0x1d3c3a58759056e 0x1ea007c04b0eaa)))) (q (q (q (w 0x1d4c36c815b11b2 0x3c18c8331066a 0x143422e806302d2 0x208440d8855096e) (w 0x188435388350d52 0x145c35786970d62 0x3e1b9804b0eaa 0x149c26e8ac50a9d)) (q (w 0x174c33e825880f7 0xeb403d894702b7 0x8b4504853b074a 0x1ee40d885506c6) (w 0x109452084dd128d 0x1eb43544169884e 0x1ec00c874f0a2e 0x1a9c35888350c42))) (q (q (w 0x1d2c3ac85170d52 0x3c025875500c6 0x5ae1b982090e9e 0x3341c089eb0451) (w 0x1eb20cdc7610ad2 0x1d54031874f046e 0x1d7c28b86a90096 0x66c00c8757004a)) (q (w 0x5ac3a9800f0eba 0x3c0688750801f 0x12e1e088b6801f 0xbda031c31f04dd) (w 0x1eea068ca33004a 0x4845e6416b8506 0x18b439b87d68337 0x17741db856918c6))))) (q (q (q (q (w 0x108423882df062a 0x244c1b184e3069a 0x5ac0f4822f0f76 0x14ec1f781f10d5a) (w 0x20d4354881b10aa 0x2d3c35886210d4e 0x75428a86b312ca 0x1f4c068814f0032)) (q (w 0x2a2c1f7807c81a3 0x1f454540d181a2 0x20d40ff892c82d7 0x26a0cec24f103e) (w 0x5540558065009a 0x11c16180fd02e6 0x4641298b5a82e7 0x7d6295846e834b))) (q (q (w 0xa8a0fbc2490311 0x82640881ff875e 0x143c14217804a 0x88416e42258f02) (w 0x19f4489835f155e 0x174c46286030d8a 0xecc2f588b312ca 0x179c57a89bf0756)) (q (w 0xd2c11b8529121e 0x1b8401d86e28443 0x8c606887828453 0x147438981970415) (w 0xcfc3a684d708a6 0x12843808c7114fa 0x14d42af855b0486 0x20ec5fa85270a66)))) (q (q (q (w 0x20d42458729157e 0x1f642b485130d4e 0x31c43804197862e 0x1a9c5e787828477) (w 0xddc1e48513032e 0x14cc11d8a7d067e 0x15a41e28abf0a4e 0x65e25a83170fb2)) (q (w 0x65e0cb83c516ad 0x81a11dc86b0655 0x8f45ea820d021e 0x154441d8bf50d46) (w 0xf143e78729062a 0x3c07181a6848f 0x11c449c84271516 0x15a43948019048e))) (q (q (w 0x1e0c11d881b1166 0x1f3c3dd828301a2 0x31449040d1832e 0x1acc30580c8832f) (w 0x1ac433086a91042 0x8e451c8a628193 0xda42f082bd01e2 0x182c29480bb027a)) (q (w 0x198435388350d66 0x2782078c5130d62 0x2d4282413d89f2 0x20d435985d10df6) (w 0x58a05ac5130d4e 0x10400741a78346 0x51e0a3800e8083 0xc7414783670f2d)))))))) (q (q (q (q (w 0x40c1a1860f1306 0x3a407580d30aea 0x1abc34b86b10c42 0x145435985d10316) (w 0x8cc1a8835303aa 0x259437d85db112e 0x2be2081c5150d66 0x3ac0ea85d70bf6)) (q (w 0x9140d983008317 0x131c09f826304ce 0x8e61258bfc8367 0x12a11dc0050ccd) (w 0x5dc523404b8ad2 0x68c03281630a3a 0x2741c0809f0126 0x1345658895016e))) (q (q (w 0x32c10a8669007a 0x2740d142478e3a 0xac01e8895016e 0xe0c1ba82751872) (w 0x91e38e82470196 0x8f4160803d0345 0x11c06580ad0156 0x68e4ff854e815b)) (q (w 0x5d40b9820f0f0e 0x134032871d0032 0x32c4f682e105ca 0x2ea4007803d008e) (w 0x13403280af0126 0x11c0658781007a 0x24a41f38b81015a 0x2e0438e82c10e3a)))) (q (q (q (w 0x69a056c92907ce 0x2dc3918093013a 0x297c0568247112a 0x13401e80cb0e3a) (w 0xefc5c0409d8cd2 0x27437c40ad878e 0x92450840ad815a 0x122c353854f106a)) (q (w 0x83c3da864b0a2a 0x194401d8667177a 0xf400c8085010e 0xf520b9c043001e) (w 0x13437f41758242 0x124c5df404d8ca2 0x1474032804f02c6 0x7141b84065812e))) (q (q (w 0x1940058b4b0922 0x19600380ab007a 0x71428e809300b9 0x2274267872e80bb) (w 0x3c00c820f0c96 0xbfa04bc2790ca2 0x1b20b9c173010e 0x25c0b9806700ba)) (w 0x19416082cd142a 0x2ec0070156 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(3,163),(4,563016480385048629),(5,119860593524871),(6,9664774160),(7,1376296),(8,1085497268072390852),(12,52),(16,68727597793340),(18,2040039),(19,1026908135946821732),(20,131956026753228),(27,113950335296680386370379856),(29,16979255381),(32,9195020328),(36,8191178622027722645649),(37,1139543211977056444),(38,9731956820),(44,2150170652891814121086016708526124),(45,113260906021007),(46,5132046383321329154683228558336140),(47,11363757328498919055401),(49,262468981064691778736762175492),(56,16980426977),(58,193520556818449),(59,15827675737901775372307),(60,34155733495845924578508832),(61,4650225379853769673124253018744855279419539517),(62,139103723847767),(65,136904298946775),(69,1040432131183337631),(70,309519166071417308204323258414),(74,936836143399403655),(76,1441218405373157408),(78,9335043393281284251702),(82,66800826171964430826479758),(84,136349173751928),(86,1139523967637397558),(89,932349587209052314),(90,3925101316231573753995033846462589787185799212),(97,1139547611097530583),(100,7646777934906346826828010406510624),(104,1139543211977130070),(105,421967749017621098016838501415330152333316),(106,633901769136772302178475221033),(107,596757225156310956348273868959),(108,544969643463712806),(109,479138177808791629217784604360470814015520),(110,11806564778852405927977),(111,186923151433747),(112,12544394014352481099854),(115,76473634906646785942020278),(118,529872492695226070266886397993),(119,4169459609947844509728),(120,37783396452457891471310865),(121,8892267487368991350926),(122,139104328851662),(123,10773348923201055662084),(124,114860939934234693262360653),(126,11544101029),(127,15302230181),(129,20771641885507840989070829562202857513),(132,1396146124611772423),(133,1324083581899038726),(134,279255616047169568),(144,1396149973036736519),(145,1035923583082487942),(149,16711606356),(150,114858873898860501151326246),(151,1878034033922203674),(154,15237452008780970213426),(155,6490650879657526347626970867998752),(156,841831266642862133020062982183),(157,15385147562959034818613),(158,74357461252435080027111559),(159,1842030525804879918),(161,6287809437951800097018229568110598),(162,334877730596168020177704891170579147972614),(163,8560118003803140194344),(165,1873559574641508393),(166,34156213174251582665654304),(167,125358687854692),(169,1139543212379906212),(171,1026944425064693846),(172,1032535088612438118953403252789),(173,3969995449962769222519290085336676866697232450),(174,1153045214162165905),(175,210014103363639),(176,1950092727203307558),(177,102266259734690),(180,34897321570391716329118067815625898659154170839076),(181,139102582997079),(182,1080990918659203282),(183,1711537191580508205),(186,6896786820105853683458592022650933),(188,77380587552798587014054061),(189,11275640973),(191,77380587633858430155210914),(192,4237311749177297981555786200275051154778791982),(195,53175367076025051668119190957935992864),(196,1697925783425105973),(197,567611759361697954052396599461301404901413),(198,1396146124410445839),(201,544996581498593327),(202,8620969961437783543790998489710606),(203,999912929481711761),(204,16913186940),(205,51508923629220520642239418732013305860),(206,1860053720004730927),(208,74357793388417197140459718),(209,76473265985273360310304932),(210,7932924208295196221575),(217,15090877862452845158432),(221,7464738912279247243005853398540305),(223,277330607474187983474303238160),(231,279807395833728110513388732462),(237,1126023616599310495),(239,20771641868173960614262808679629119541),(241,139104327958615),(242,8322211925),(246,1711436585461653557),(249,563011529763889193),(250,1711436583985127484),(251,1697925783425048629),(253,16712130614),(254,262461726587279241499545739270),(255,68727530594397),(256,104465954168998),(257,115461492400044299174789171),(260,1135043453593067613),(263,55531041890345),(267,1135034107744231517),(268,15385134050510213914643),(269,1080990919263182960),(270,15436791929),(271,114859316620751256066301993),(272,309517049565681167479744159797),(274,117659958976566),(275,860288146155643045),(276,139102583390224),(277,626473226191728011716364353695),(280,9335079445721494503510),(284,210014909112367),(285,117656737751125),(286,139100905914530),(288,75264524615085071064031439),(294,16980295838),(298,14021056788619625930829),(299,12819210398),(308,1097795),(309,1010270297401675909507230244912),(310,15054263590886797008958),(312,186923151433805),(313,13221773446),(314,13355991174),(315,14161297542),(316,1859718),(319,14094969864054763028527),(320,7674768861657897771148),(323,8389402709),(324,14906410425567597207584),(325,767592950577869098311467065397),(326,12545173134338767101957),(328,1671365),(329,940931155286215545139826630688),(331,37728668505976285461783165655521140341883298758700),(332,9335137996365679403184),(333,1085480221011075217),(334,2039892),(337,983124),(339,8458698249295469048068189337436213),(340,68727597793372),(341,1333091880732508167),(342,238047958835236),(348,7748189985644835847037650700091454),(349,1567320846489067599),(350,15053020595190753755202),(352,13758644358),(354,14094852772111974023247),(355,13892862086),(356,1697925786579361840),(357,544965795038699525),(358,14698168454),(359,15975159623998408925225),(360,1040455223410606134),(362,1108009218089877719),(363,180326148710470),(364,1878069771338481717),(369,4612194980716457140284),(371,1031390842704961553),(372,54504352029562670621589363097424175112),(375,6896781924560488886076173533380612),(376,138555176222816),(384,1842030525603495980),(385,7464206532773644754630455609835524),(386,567044849976240727760802291854),(387,7969957311328591945814),(389,1878051627853119541),(393,940944446718709459339522252844),(395,16711860310),(400,123314603042287727034376258),(401,12986944728737727643665),(404,210014304976943),(405,14362280022),(411,508960090381336593),(419,500916249433715984838396036813523138248748),(427,626472622134687128963108946082),(432,62128246087728),(438,911200342696493398521629089825),(439,1002769214664167623752805875778),(455,10773348932546904498180),(456,1603336998386032676),(458,11363464595622852960301),(461,74357203020540446961615006),(462,74357498236005668240351430),(465,1044962119492493487),(474,269902968640626434002379194434),(476,307041169708493863709275947074),(485,423372453860253744),(490,12544263402266236141574),(512,1032552009588889069490044239940),(522,32989040255024),(525,113949818828313847023517751),(538,123709488152735),(542,1071984270166769830),(543,186925231939669),(544,1878056575655616589),(559,74357129229051205573337254),(562,138001461469350),(566,1396163717401862163),(573,309519165997544756919495245870),(580,37480722248663321169739820),(589,9445872489157440684194),(596,14094960856855441293390),(600,8892375605650314944687),(601,131957436039342),(611,175925014896672),(614,162730472669201),(626,1097841),(630,51177793126411268944397662761855131689),(631,116010826260646),(632,9445872501254350430382),(652,8560329703775375245478),(654,1085469776657268881),(655,1441220604396478512),(675,1139543212379906269),(689,14429282358),(700,1769950938648330244),(701,1787965337157812228),(704,1823994134176776196),(705,3318039),(706,1720443783642538031),(708,3481897),(709,1697907642758242340),(712,1040455223410442399),(716,3547409),(722,544997683829129248),(723,3350807),(724,3318043),(725,3350811),(726,67102135271651103980380302),(728,3318049),(730,115460976102887664130965566),(732,3252517),(734,3350821),(736,1657454962584330281),(739,3350823),(742,3547433),(744,3547447),(746,14499618272979467206722),(747,1783483730447679532),(748,1819512527466643500),(749,66524480462901),(752,14942340130748496445506),(754,1878047778421514276),(755,68725651447861),(759,633901773380108981307044020383),(765,26643038307),(766,27381235811),(773,3547457),(774,1720513058714345566),(777,3252551),(778,3318087),(783,3481929),(784,3514697),(785,15436669071),(788,14610298737421724516418),(789,1878068121400131634),(791,1097835),(794,1153058408905801936),(801,170427993727014),(804,51509734935509093791522631834990166022),(805,15301918820),(807,14094960851356675104846),(808,1097812),(810,16577650822),(811,16912531580),(816,3514721),(817,1966214),(821,1884294),(822,15033483360),(825,1657386792662171745),(828,14093861973047596662828),(831,9335115471767049961634),(832,1441205211233591313),(835,1085494519158989007),(843,3481969),(844,4888615376302194322883019235532936),(847,1860053722890649650),(848,66524480405536),(850,15385039458423552778281),(854,1491011),(858,169328817692725),(859,6247244621162532862840330510475270),(862,1117012568181407864),(868,563012082606710825),(875,8560329707622524969126),(885,202326246514785),(893,67),(894,1294470),(901,210014909087799),(907,16980353221),(909,1121515066753286280),(914,614090803816416130059610931383),(915,77380587521266241387331744),(921,7748727293939270622022410609287230),(924,117657476079702),(926,1441205211099373585),(947,66524614721568),(954,202326179454993),(958,138003609223383),(959,77380144799411771899838671),(973,262463237855265752722788368388),(974,9445872508950931685538),(975,1878056576125411364),(979,1477242806694608904),(980,7305658338148032249991),(981,9150598493085333971064),(982,1878047778421571637),(986,16644096120),(988,11363649245956354228265),(994,10957820880733260390441),(1002,8191174121176740126862),(1009,8560329705974398378119),(1020,3023159),(1025,1044961022799651021),(1027,891803996355960967),(1029,69294386217542644066902457359866019890),(1035,1108005919353659551),(1036,210013029818430),(1037,3416421),(1038,3383639),(1040,3416445),(1042,37783433323425292444385340),(1043,999917328870719671),(1045,1540282755446136851),(1047,1540282755446104086),(1050,3383679),(1051,1117016417478754424),(1052,1067421288924741716),(1055,1396182408629723183),(1056,210013231210558),(1057,544988887534764064),(1059,2629941),(1062,4058720597062372016160),(1063,117661570228367),(1064,37783433282875301464260644),(1065,169328347815977),(1066,3416405),(1068,9335137996365948010692),(1072,210015110414430),(1073,3449173),(1075,1108009217821393055),(1076,1711436584387780661),(1079,11806479219254102499369),(1081,210015110414398),(1084,4169401061503286976544),(1085,210014908956727),(1087,3137857),(1088,66524614623264),(1089,495447640218402848),(1090,118759605133448),(1091,1842034377115516977),(1095,66524144902180),(1096,544965795038437381),(1097,66524144861216),(1099,169328482099236),(1101,3137905),(1102,9445872508951536042172),(1103,262470492037476332793191841836),(1104,307042076661112988414421516332),(1105,1387176309423513633),(1109,16644317304),(1111,1842001935952134150),(1113,3416373),(1114,1153060608063275196),(1124,20670013493),(1127,277331515939669825596911108140),(1129,119688268305299409180672066),(1130,210013029646387),(1133,123709890871459),(1138,563016477431955488),(1139,8191210140077751672974),(1140,1396146124611772457),(1142,68727597662268),(1143,32989040255008),(1144,208915598639164),(1145,208915598770236),(1148,74357719601440902302318798),(1150,170427993702438),(1152,67707742001203571661725838),(1153,1540284404713799750),(1155,7181353014),(1156,37783396479484436232519740),(1157,277332120402534598015944507438),(1158,4132570614954423861292),(1161,186923755413586),(1163,1040432681274671263),(1164,3579091732649788833800),(1167,1441214007192395808),(1172,139102919516319),(1173,9335097462319832735908),(1174,1396149973036736550),(1175,136903896260767),(1179,169335864074290),(1181,9445872502353861918882),(1189,1477234008655208465),(1190,175925887369263),(1191,186923755470933),(1195,67102135280663800927486111),(1197,210560503685170),(1199,1108009217821139103),(1201,12102532333116357984324),(1202,3547445),(1204,123314344747336099095494722),(1206,193520556802127),(1208,136905372803172),(1212,66525822763076),(1214,9335097462319832473764),(1218,1040450275608510599),(1224,15827675739551042813971),(1227,1441321209106374688),(1231,131957436039359),(1234,62126098391085),(1235,1720443783642538039),(1237,68010194893611054185111712),(1241,1819512527668027438),(1248,544961945942654984),(1250,1135044007711178792),(1261,1153060609606852813),(1262,15436791891),(1267,609128766018722270408867045520),(1269,9445872500154771898583),(1270,62870046294216368882516103),(1272,9445872513899338105005),(1273,131951059410985),(1275,72846082459336082153635976),(1284,1531277205727518788),(1285,1585320401255964704),(1289,9150589481488032718968),(1290,1139530566855147724),(1291,1720545485649223727),(1294,4612235524108890841148),(1295,1720437186572705854),(1296,12987016787981436035104),(1298,1589822349669490710),(1299,7969961814929762754695),(1302,1711436584253612092),(1305,139104865665144),(1308,210014908588079),(1309,9335137996365948010660),(1310,210013029539887),(1311,1318928),(1315,76473708756679523212951740),(1316,1010196854899879905402200621122),(1317,1603336998922854436),(1318,1477241706042220552),(1319,25636462686),(1320,210013029621815),(1321,25636356155),(1325,14094897806459651350560),(1326,175930249535520),(1327,139102583701558),(1330,61146779980863648845791145446812958768),(1336,32039855016569794759639046),(1340,1819512527466668073),(1341,1585320400853245984),(1344,7748142940296344128765738736795692),(1347,1153045214564933848),(1348,210019539468371),(1349,16980426966),(1351,14942340134597927993410),(1352,14610298741271156064322),(1362,53198639737299335484866695),(1364,12987985061900917964832),(1369,544988887400448032),(1375,9445872513900143747292),(1376,1040432681274720391),(1379,9335174032860353593528),(1382,34156213124709237045723168),(1383,9335178527112722612397),(1398,186923352809557),(1400,1013428677844263047),(1402,169328817659957),(1403,170427993702422),(1405,233650919079944),(1406,170427993726998),(1408,93096364764195808103333941),(1410,74357793388417197140197542),(1411,8302025743848535490655),(1413,175925887426608),(1415,8301967182757513920671),(1425,4501446951832616607794),(1427,237502900961340),(1429,15385134050509878386741),(1434,999917878962151559),(1437,1121531561575596230),(1442,860288145685758111),(1443,1657386792661942313),(1445,8892253978219376681096),(1449,1333157302144147464),(1454,1657454962584191024),(1457,131951059804241),(1461,1121528813736091831),(1464,12684951717),(1466,1139548160517742780),(1470,93098061459254595981475844),(1473,1657386790648406055),(1476,61147003104704680988997221355635703874),(1478,93702007797182400056147986),(1481,999917878961578119),(1484,37480611550193828399530053),(1490,1720443784515035223),(1493,193520556802065),(1494,262472003526792244406432153644),(1500,9335174030110970544343),(1503,139104060399804),(1504,8744698052668633661508),(1519,4169459609949992108080),(1520,1657386792662081584),(1527,999917878962176183),(1528,1387164214124494889),(1529,1387164214258737193),(1530,1153060608667254963),(1535,8744770122914773704864),(1543,563016480385065022),(1546,1000371018179327175831755505717),(1547,10920927384338698674184),(1552,1387164214594281513),(1560,1720550987703746607),(1561,12987985061900783452168),(1566,1657386792527724585),(1570,74357830281905344559308966),(1572,1657386792527462447),(1576,1441214007326769197),(1582,9150598490336890331256),(1583,32038674249289998237229062),(1588,222108462866476),(1618,68725986992181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507005 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ca032c45310b1 0x294c14b4097800e 0xe942c54173906a 0x133451f800d00ba) (w 0x5ec28a86b30b9a 0x10bc00780e316e2 0x9e433180650916 0xb1c32b8651012e)) (q (w 0x1ec3d6400d800e 0x1ac4354862f0c42 0x34325828309ca 0x1454353883504d2) (w 0x56a006c6570ca2 0x188440d8a7b1552 0x215450486b10cc2 0x17628b82830d52))) (q (q (w 0x19b41c0865506f1 0x285413b8275001a 0xb1c1608657059a 0x9d459d400d800e) (w 0x3435e850304ee 0xb0432b82cd142a 0x3600c8007058e 0x2cd2032c1e50f85)) (q (w 0x236c13a407b87ce 0x56e23088ce812f 0x242a0bdc0250e49 0x129404641a788c6) (w 0x7160658306811b 0x279a123c23705b1 0x14a4618425984a2 0x34e07480d284d3)))) (q (q (q (w 0x3a074c213001d 0x71c007421388ae 0x7260e4800e838f 0x3a137c453001d) (w 0x113400742738892 0x7360e6800e84f3 0x3a0e1c1c3001d 0x10c00741c18382)) (q (w 0xfe01f800e8087 0x3a106c20d001d 0x444007410f821e 0x45e08b800e8223) (w 0x3a08ac115001d 0x44c00740fb81f6 0x5060a0800e8227 0x48a007c149001d))) (q (q (w 0x49407e4123824a 0x52609281d081fb 0x8520e8c12508b5 0x12dc0dd4125824a) (w 0x1944143800c8377 0x3421a866c801b 0x3f2006c6fd04ea 0x856214842d02fa)) (q (w 0x1944003800d0475 0x1ed4012866a8477 0x28e40df423b8476 0x208451680c8837f) (w 0x19841ff82f50d52 0x203a064c8430d62 0xd940b54275968e 0x33e06789f682d7))))) (q (q (q (q (w 0xa1e285820d040d 0x239a147c1ad1891 0xf4c4b4429780a2 0x227a15bc3ff07fa) (w 0xec41e983f104fe 0x70c0b142c38a52 0x83c3e441c98392 0x20342e08a46858f)) (q (w 0x8dc57a42cd8fce 0xb76020823a85b3 0x902170c00b0475 0x44c100424186fe) (w 0x1b4011806885d7 0x1a601087da8047 0x81c12184fb0e65 0x207428481150402))) (q (q (w 0x8d462842ed906a 0x23c513823a85eb 0xbf61ce840885ef 0x72217fc623016d) (w 0x834143800f03c2 0xa9409e839a860f 0x3a09ec507130a 0x3e1008207044e)) (q (w 0x886124822103c9 0x1ef2113c0250fbd 0xc2611387e7000a 0x225a0b9cbad02e5) (w 0x8cc35a40138026 0xc5601f8aa4861b 0x352007c00f028d 0x311206ac0eb0722)))) (q (q (q (w 0xa4218ec2790222 0x13cc0e484290532 0x1c44e8abf0446 0x1dfa111c26f0916) (w 0x2f0426c429987be 0x70c21e841309a6 0x9e408884ad063a 0x125c07d842a8223)) (q (w 0xc7616e808e8387 0xfc0a0431f841a 0xc243e643438226 0xd4e44382bc8613) (w 0x145c11b83af0191 0x2b605686dc8193 0x23a09ac38d0269 0x1ffa1b3c043041a))) (q (q (w 0x14c170436980e2 0x4c44887a686e3 0xc340ad824686e7 0x105c3f1823a848f) (w 0xcfc170437584e6 0xdcc198830286ef 0x1acc4b281f10d5a 0x1abc34b86b10c42)) (q (w 0x71c03643038a26 0x1ea21bcc0c1008a 0xfe1528117007e 0x287218ac3150ca1) (w 0x1a7a119c2330a5a 0x1ada0eec1dd069e 0xecc0ad437b8002 0x29c21c6c5430a82)))))) (q (q (q (q (q (w 0x75402f4391806a 0xe6611b8c20872f 0xb3a1cdc23710a1 0x36c559439d846e) (w 0x36e28b86b10cc2 0x4da1cfc0cb1695 0xede37f83a19442 0xedc49483a10f95)) (q (w 0x1984359860b0b4a 0x24a438643a18d62 0x1a5c37583a1101e 0x16921d0c5170d5e) (w 0x6d412288ed0586 0x1f0c3e388350d2e 0x1a9c35786a10ece 0xe8428b82370192))) (q (q (w 0xdf2064c6fb0712 0x142c150811309de 0x182c1d681368543 0x1abc34b86eb0d66) (w 0x16941988ab30a1e 0x110a161c6fb0f82 0x13bc27d837d0622 0x141c1068115050e)) (q (w 0x9cc3c34311853e 0x12842a98b2b0872 0x2e242fd834909f2 0xeb4548803706fa) (w 0x1aa42838331075e 0x1abc34b838b0792 0x171c08580d8806f 0x19cc30b84a50ab2)))) (q (q (q (w 0x30cc16f89630036 0xb6e19882db05ae 0x202c13f84730301 0xd2416d83b90a52) (w 0xdc3c081d506fa 0x188433086970dd6 0xf241c58821106a 0x1aa435386b10d5e)) (q (w 0xc4428785a51566 0xd941618507053e 0xde19882f30df6 0x176c4898285071d) (w 0x9da0c0c963111e 0xd240c08b63007e 0xd941e4870d06fa 0x16ec31086a910aa))) (q (q (w 0x29ec31486130bc2 0x145435886611416 0xa7c283880105e6 0x9fe00383110f1e) (w 0x4041f382730a31 0x174321870d0fe2 0x145435985d11002 0x1e3c13f81df053e)) (q (w 0x198450587fb0622 0x1f1c40085150d62 0xb8417986fb006e 0x1bac09b40378192) (w 0x1acc357860b0d2e 0xdc169850f0b4a 0xdd43c7405d8df6 0xd6414181810fe2))))) (q (q (q (q (w 0xd9455987fb12c6 0xf4c31086a910aa 0x184c2dc85150d62 0xb4c40086fb1522) (w 0x124449878e8193 0x11c03683790352 0x32418c8b630086 0x1c1e4870d017e)) (q (w 0x2ac049870c8193 0x7040e3823d02c6 0x11c065806d101e 0x2d8c1d283af0086) (w 0x3241fe83fb0632 0x1f1c28a86b10cc2 0xde003803700ba 0x9e408a82dd060d))) (q (q (w 0x2df427081be80bb 0xa141418881035e 0x258c634822f1366 0x25943058997030e) (w 0x282c35388350d66 0x1ac4310866114f6 0x2a3c2dc86130a1e 0x1bec25b83651522)) (q (w 0x143c358866114f6 0x1c2c2b1406d87a6 0x1b4049c46708c6 0x1b628786a7106a) (w 0x253c4cb80f70b15 0x215435989650c16 0x9240ba40c98d52 0x42dc80c881ef)))) (q (q (q (w 0x198453d8a9107aa 0x1b41f883d30d62 0x143c35488550df6 0x143c35388350126) (w 0x28f44404001806e 0x1a9c41a8a8118d2 0x12a2036c5e10a1e 0x99c0b381e709c2)) (q (w 0x2594305806d046a 0x1a3435388350d66 0x282c1fe831b0bc2 0x143c358866114f6) (w 0xc1c13780fe80db 0x4527806c8127 0x20d437d8037096e 0x6fa000c50f0d4e))) (q (q (w 0x23941498a5d01e2 0xa8432840c98a52 0x8bc62f40f1841a 0x220404c8263142e) (w 0x3c43c086430492 0xb5c61982e10036 0x182c37d83b905a6 0x1a9c41a86b30ba2)) (q (w 0x143c35886610c42 0xf341e983c90f86 0x6e37f87cb1252 0x2661cf837100d5) (w 0xc643708043039a 0x24a400d8ab31756 0x1bec25b80c90f96 0x208435989650c16))))))) (q (q (q (q (q (q (w 0x198435388350d52 0xf4c3e1850f0d62 0x1aa00dc6ff017e 0x73402180cb009a) (w 0xff418c83330dc2 0x1ac433080010036 0x262000c0370a1e 0x10c0e6801b8182)) (q (w 0x6c19e82e0806f 0x1542026c1cd1696 0x1ae116825f16ba 0x1c1c08a820303d1) (w 0x1be4035850b041a 0x1acc4b2870d0e22 0x1abc34b86a7106a 0x1ae1f983f7074a))) (q (q (w 0x2663c9809d0db9 0x834175825302fd 0x1c006409d800e 0x834306809d001b) (w 0x14342b9806b0132 0x1a9c41a83f307de 0x2ec00483a50a2a 0x3401f87fe813b)) (q (w 0x2ec035809d0de2 0x14342b985150012 0x7f42ed406b87de 0x92400e85610326) (w 0x75457b82ad0c86 0x24a04eca530ba2 0xbac089834304ae 0x10c0e6820d001a)))) (q (q (q (w 0x24e00386d50df2 0x32610682eb0475 0x502065c1130019 0x72406582dd126e) (w 0x324121825111aa 0x1ac0498099041a 0xe941f98a4f013a 0x1a9c41a86b312ca)) (q (w 0x1c00480bb0a2a 0x36070800c80d7 0x119c231870b120d 0x1ac4b6800c8127) (w 0x1ac433086a910aa 0x145435388350126 0x1582006c00106ca 0x15e2035c24f0326))) (q (q (w 0x2e342cf83630026 0x37c0ea86fb0242 0x1140e383148027 0x2ec37f86e1168a) (w 0x27606480070172 0x8bc097806f0605 0x2bdc321801d0d52 0x75428786b30ba2)) (q (w 0xcc417a8b8318be 0x1f2c494804d0f8e 0x1b8400e82d90086 0x2bdc32182490dfe) (w 0x182c3e180b90176 0x1a5c35989650ba2 0x1be28781d50d5e 0x18542fe841d12c5))))) (q (q (q (q (w 0x17142e3862b03d6 0x14c4181810b00e6 0x188435989650d52 0x1a5c5c181d50d62) (w 0x1e02039c50f0d5e 0x34000809d00de 0x156c45185608003 0x8d45a28b00801b)) (q (w 0x19fa037c00702ca 0xf9c024409d8386 0x3860bc80fc8197 0x3841e382910429) (w 0xf9c0cb86ec81e3 0x9ec5a280291296 0x3c4216897d1256 0x1c3c7870d1252))) (q (q (w 0x10a438b80e081e3 0xcc461e84710856 0x1a5c358862101e2 0x428b81d10d5e) (w 0x3861f7850d0ae6 0x13c45a280a713e1 0x188c05b80b104a6 0x24a401483e7104e)) (q (w 0x13e43c7870d017e 0x3c600384f313b6 0x29c1f38253052d 0x15242a58029047a) (w 0x1ba43c484711252 0xcc40dd8c3d0e0e 0x1ac431086b30b9a 0x276c28b86af0d2e)))) (q (q (q (w 0x1c1f7850d0ae6 0x407084f301e2 0x29e1f7850d0ae6 0xa4449580e30bc9) (w 0xa2070c21504f6 0x125424b89290196 0x29c3ff4029800e 0x15cc06a40a78012)) (q (w 0x206c1f7850d0fd6 0x1ffa065c5170d52 0x405380cb0012 0x2d1c25184ec814f) (w 0xe9c1d68419187a 0xba2065c53b0662 0xf5425080350372 0xfe413883cd1712))) (q (q (w 0xcc420b841912da 0x1a5c4b280ca81e3 0x3c428b86b30d5e 0x198435488550df6) (w 0x14ec2838365120e 0x1acc2e686af0d2e 0x428b86b10c42 0xeb427640cb814e)) (q (w 0x30f425180f1074e 0x1aa442a896504ea 0x1a5c19884190cc2 0x188435985cd0d5e) (w 0x32c00485170d62 0xd9448380010df6 0x1bb2065c0a70a0e 0x1534014822d0e7a)))))) (q (q (q (q (q (w 0x22c129846517ea 0x3fe003893b0236 0x42e27a823f0a95 0x1bb41be80290092) (w 0x3d45d583e7053e 0x14342b980ff074a 0x1984359860b07de 0x1c3400385070d62)) (q (w 0x203a07fc0010a2e 0x32c3c780ff0012 0x83c3c340cb814e 0x46e00385ee81ff) (w 0xf342ac82f51141 0x46c1d2827107f2 0x2d1c38284710946 0x14342b980d5187a))) (q (q (w 0x2154359860b07de 0x1ac433086a91036 0xcc428b86af0d2e 0x32c37d80ff0a76) (w 0x1fd2053c001014e 0x40538009041e 0x5c40b440a78196 0x292c2138a090d4a)) (q (w 0x4ec07582830f3e 0x215437d80a70fe2 0x1a9c41a86a91036 0x428b86b10c42) (w 0x64444f40a78196 0x8d415a8aed05f2 0x1d453d8061045e 0x1cf434080390666)))) (q (q (q (w 0x16b2030c0bb036e 0xcf402980f307ce 0x292065c0070182 0xcf402980b10faa) (w 0x1b7404c80ad07ce 0x18437c8a3f0f26 0x1acc2cc860b0012 0x198431086a910aa)) (q (w 0xd9448385170d62 0x18605380010df6 0x94c091802d104d 0x183410282070792) (w 0xb628584f509ee 0xf4c1f981b312d1 0xfd40d982bc8133 0x117a052c3cd064e))) (q (q (w 0x94c05b819f0c46 0xe4415a40ad8a16 0xa6c17040ff8562 0xb02091c0cb1252) (w 0x1c20b84450fc6 0x4bc1488010825f 0x20403b412f8916 0x63c27082ab14e2)) (q (w 0x12a43278963113e 0x18440488853001a 0x16ac2d3868d14f2 0x17344b485e10baa) (w 0xe9c358862112ca 0x1a9c41a8a53075a 0x182c04c806d07ee 0x1de48385170d66))))) (q (q (q (q (w 0x15ec04080911321 0xd6401a85830b52 0xad42ec85d7050a 0x3417d84a70562) (w 0x1dc483862110a6 0x2640368a5307ee 0x1acc4b2860b074e 0x241c35886a7106a)) (q (w 0x5413b400d8a2e 0xdf41a4835b14e2 0xf3405280ff052a 0x1de003850b0792) (w 0x24a4013828105c1 0x1c09787050196 0x27040728a80804f 0xf541558035020a))) (q (q (w 0x1acc2e685e114f2 0x20d452986a910aa 0x270201ac5170d4e 0x19e412e82af01ca) (w 0xd429788411412 0x1dc03683f9064e 0x1bec00680df12da 0x1aa442a86b30c16)) (q (w 0x198431086a7106a 0x241c00085170d62 0x18405384b706ca 0xd60038122801b) (w 0x220413683f70569 0xb3c0948127027e 0x9243218099055a 0x182c37d86eb11d2)))) (q (q (q (w 0x1a9c41a86b30ba2 0x1abc34b86b10c42 0x2932030c3ad0a2e 0x4a403681a707ee) (w 0x190c04c82ad0ac2 0x12dc47480930492 0x182c37d836500c2 0x1a9c41a86b30ba2)) (q (w 0x428b86b10c42 0x1861d683a7001a 0xd94049896d01ed 0x1aa442a86b30ba2) (w 0x1ac433086a7106a 0x3600680610a2e 0x92416781210f35 0x1acc04985d111d2))) (q (q (w 0x3052030c6a7106a 0x128c08d87cb06de 0x2d1c3e0847105be 0x1f1c2b98331187a) (w 0xe943e183ef0a1a 0x252c01a86e080db 0x20e43e581a304f6 0x8b411b80e30f7e)) (q (w 0x25940f481eb17e2 0x1bfc35886210d66 0x12dc00680010a2e 0x296c61980da80ef) (w 0x1b8405d80390666 0x1a9c41a853b006a 0x1bfc35886610c42 0xc4a040c5170f86)))))))) (q (q (q (q (q (q (q (w 0x2043e582371842 0x208412583010d0a 0x343e186fb0d52 0x1acc4b28853096e) (w 0x1f2a048c0010a2e 0xfcc3b382370102 0x13840eb809111aa 0x1bfc03683a500ee)) (q (w 0x20d43578697001a 0x182c35488210d4e 0x437d85170d66 0x17c3dc815a80db) (w 0x12940d68be080bf 0x34036878080ef 0x2060eb810c80db 0x22cc44f806f0e0d))) (q (q (w 0xa240778603094a 0x532037c5e106a6 0x31a444f8a8f0946 0x58c2a7816508e2) (w 0x13dc0f0810f047a 0x91412182050402 0x1e2048c0070496 0x204037407987a6)) (q (w 0xcc41d683a700f2 0x7bc20f848880df 0x6d40d884bb0f5a 0x2f7c4b2869704be) (w 0x128c36986cb0d9e 0x4fa053c331143e 0xd4c5ef83cb094a 0xeb41d380a712d2)))) (q (q (q (w 0xe0c1b340cb87e6 0x2e405d80250dd2 0x241c285806f01b7 0x9437d836503e2) (w 0x1bc06d809080df 0x142c1d683a7074a 0xcc41b281f1120e 0xa843da406f8df6)) (q (w 0x94424d8a130d7a 0x15cc49480c904a6 0x1c1f7806f0e1e 0xb7438d406f841a) (w 0x20343868383017e 0x3a418e406f80de 0x227c25280ee8123 0x226c04940c986a6))) (q (q (w 0x221437c40db8dd6 0x3961c180e905ba 0x1e404089a50191 0x32619883ad074e) (w 0x32c528822f12b5 0x324065c3f303aa 0x396072879081df 0x2212077c6ad01de)) (q (w 0x92407240f785ba 0x14ec1b280db01de 0x2214386406f80de 0x20341c180e905ba) (w 0x924064406f80de 0x306060804c8193 0x582061c2130185 0x158444186d3030a))))) (q (q (q (q (w 0x36e12483d3094e 0x24642e880170285 0xadc17d8665144a 0x227c547831b109a) (w 0x924040813f1366 0xbba040c8ef046a 0x99430188b310aa 0xb7402686ef035e)) (q (w 0x2fc03f8003069e 0x105c04e400383aa 0x1fe00382790916 0x17d2001c0030e1d) (w 0x42400b801f15f6 0xc494870e802f 0xa0c1248365002e 0x7e420085f08007))) (q (q (w 0x12dc29d82830006 0x1fca001c24903aa 0x1a0c3fe800300fe 0x25a42f085bd0b4e) (w 0x2014040818301b6 0xeb403780c30f66 0x132001c3a5074e 0x1bbc38780431252)) (q (w 0xc00bc0b90176 0x30c3c8806f0186 0x1c02e400380de 0x30c00187fd0087) (w 0xdc377400380de 0xa8a01bc3190666 0x13610480038006 0x1c444e2838301ed)))) (q (q (q (w 0xe001804d03fe 0x8b432f86970599 0xcc41f7887907fa 0x214c1a3404d901a) (w 0x180c30388b30d2e 0x201404c83d30372 0x20341d683a70f66 0x1ea408e835680bb)) (q (w 0x1bbc3da82a5007a 0x1c3c02e804d0176 0xe94198820f0fe6 0x7fc408800307de) (w 0x1ff4003880d0f92 0x21ec0138790809b 0x26403a85270dde 0x1b2c401823f159e))) (q (q (w 0xa4407e86030cb6 0x44071827b0bca 0x105c0a984450916 0xc1d2820f0fe6) (w 0x7fc40887b3100a 0x9e3fe804d0f92 0x1361c1821105ed 0x1e2406482490195)) (q (w 0xa8c38380bf009a 0x1fec3d281ff0fee 0x28ea02ec027004a 0x25c455f84f301fa) (w 0x1e740a8820f0fd6 0x1ffc02e85650546 0x940ff8003074a 0x132001c007004e)))))) (q (q (q (q (q (w 0x1c43ef4027817e 0xdda02ec003004a 0x9042b586350106 0x1c6001822680df) (w 0x20619d834105c1 0x2044f984150f11 0x941f0892f0812 0x334026837f046e)) (q (w 0xe94012870700de 0x1c4001805d05e2 0x1be066809080bb 0x176038837f00ba) (w 0xd5416a84eb03b5 0x8f404580ac80e3 0x13d427e856d0a9e 0x147a041c00717de))) (q (q (w 0x2dd440882d9108e 0x1df40588243013e 0x16443c8862305fe 0x2ffc40681bd0106) (w 0x317417086ef067e 0x102c20489ab00e2 0x3341c083e1086a 0x1f9c3878083800e)) (q (w 0xe02e83a50006 0x1f0202ec20d05ed 0xba2045c7ff075e 0x4f2048c5890c3e) (w 0x1063da8041022e 0x93c0c68b830329 0x27600381628133 0x5fa056c0070479)))) (q (q (q (w 0x1c5a240b9800e 0x32600389568187 0x24ea065c00701ad 0x1c11540d7800e) (w 0x126003804881b7 0xb02072c0070a39 0x1fe403b4007800e 0xe0457840ef91d2)) (q (w 0x12cc45a844281ef 0x15c02a80f5015a 0x1ed41528117005e 0x1ff43878507010e) (w 0x3294408402f8ae6 0xbe3f387c9005e 0x92419b803f0ddd 0x1743c887b50082))) (q (q (w 0x1ff4001802f1156 0x317a017c7e7101a 0x2bf447e8a17003a 0x182c2e8883504ca) (w 0xdc1ff86650cb2 0x23bc4948235045e 0x9246528811002e 0x1e440ea88050006)) (q (w 0x1f9c3e487fd0086 0x24b200bc70f005e 0x196c2e888550272 0xcc403c83ff0cca) (w 0x227c54780a6803b 0x8bc4d9834d04fa 0x214c185835d06c6 0x258a017c8551166))))) (q (q (q (q (w 0x18544b6884104d6 0x186c32d86930d96 0x105401789b3027e 0xc12480ef003a) (w 0x1f9c19888050f66 0x14ec3e4880d0372 0x42c024403786ca 0x3d414f83e706fa)) (q (w 0xa628380290236 0x2b3432f84a10121 0xcc401c80bb1756 0x15cc014403f8372) (w 0xfc37780370f22 0x203416387f3082e 0xc3fe85070fce 0xdc2f38810806f))) (q (q (w 0x5c38780030f92 0x9ec31e8362806f 0x1e440718011055a 0x1fcc09781530916) (w 0x1f2401b87fd0006 0x4410780168023 0xc2f340118f92 0x4600888110f92)) (q (w 0xbf200bc29f106d 0xde283829f07be 0x1ff404180170869 0x1c1a008c0110e1e) (w 0x3a41c18025110a 0x52a00bc01105ba 0xbc169822f0912 0x2c1078415134a)))) (q (q (q (w 0x74497823b00f6 0x3bc1248ca50e0e 0xe0c01287f70f82 0x760dc83310df6) (w 0x943c480270e0d 0x7601287df003a 0x92411b839d164d 0x4400b802506d2)) (q (w 0x31c02640278006 0x9c01287890e0e 0xc0088017003a 0x7601287fa802f) (w 0x148a00bc011002e 0xe0c28180e90426 0x1fac10787c0804f 0xbe0138451004a))) (q (q (w 0x1e2401fc1f30ffd 0x12dc012802f1772 0xe6a017c0270706 0x14a4075882509ce) (w 0x943ff87eb046e 0x8445b58ac70256 0x9c1c18503005e 0xe0018011002e)) (q (w 0x1502008c253161d 0x5e29488f1076a 0x9e480830f109d 0x1b4c017c96505b1) (w 0x8341764041934e 0x45416e800e809b 0x3e106850904f2 0x47c3d440558ffa))))))) (q (q (q (q (q (q (w 0x9c544836a80af 0x9e41a881d052a 0x28cc0f282170bcd 0x17600187d90f92) (w 0x1ff203cc2530d31 0x8843e4405d80ba 0xc3ec88050f66 0x9cc3fe40838f22)) (q (w 0x1fca043c0fb028e 0x804061808705c6 0x8dc10687b50226 0x20c00187d903ca) (w 0x20343e4870f05ba 0x2c8a02ac08300aa 0x234c043c1d30bf6 0x1ed404485e71582))) (q (q (w 0x8dc1a588050f66 0x1ff400187d903ca 0x9540fa85e0814f 0x1b0431c86cf182a) (w 0x242063c2370c0e 0x1ff428484170eea 0x1a5c0dc8039066a 0x1b241b080a68123)) (q (w 0x79429480830372 0x1f643e48055101a 0x317420740e98006 0x1bbc0ae87ab150e) (w 0xd843f980c70122 0x3a42b681b90d92 0x20143d980cd0e1e 0x2034041805d0fce)))) (q (q (q (w 0x1f240f2803b00aa 0x33a048c0030fb2 0x12405480450396 0x14a420c80a6808b) (w 0xc0418a331022 0xa0c3e240a785e6 0x29c20440a9982e 0x33404887c90672)) (q (w 0x21ca053c05d0fce 0x1b5a067c26110fe 0x90c05b884f00b6 0x29c47c84a1019e) (w 0x2a43f98445082e 0x1ff428482370f92 0x1bbc38781b70072 0xc0668a331022))) (q (q (w 0x1743f380550122 0x20841c6405b8106 0x218412582450d96 0x2742508165019e) (w 0x111420b84b111f2 0x9643e480a90fe6 0x8dc25b83c907c6 0xe43fe85090a52)) (q (w 0x2044377870f036e 0x24400180cd1466 0x20c02e87e700aa 0xd6c12280588073) (w 0x59413482610cf2 0x324305883510c6 0x1b1435c86bf0696 0x23c43e482f30022))))) (q (q (q (q (w 0xe402d83a5106e 0x1ecc37781b70e1e 0x8dc25b8055100a 0x28cc40885290fb2) (w 0x1f9c0488003019a 0x1ed2008c08300ba 0x1143d58047012a 0x441a280830e1e)) (q (w 0x46048805d0fce 0x1f2a01cc8a1051d 0xc5c0f280251516 0x1f02022c0030022) (w 0x9429d808b0bce 0xc2402ac0450022 0xe1403740598006 0x81a02dc01100b2))) (q (q (w 0x179c08088d3010e 0x8442c480310262 0x1e240fd80c70e36 0xe14066822106c2) (w 0x8dc3fb87c113ba 0x16c36481b900b2 0x14a437d8011004a 0x74001832b008a)) (q (w 0x9a435b401d8022 0x16614e8010808b 0x12dc0088025007d 0x32940f2403f803a) (w 0xcac01d803e80bb 0xee001805900b6 0xfe11b88b302b1 0x844292820f12e1)))) (q (q (q (w 0x742b580250f12 0xe1401d805900b6 0xc02a83090022 0x7540c980988007) (w 0x1a9c41a86b30ba2 0xc28986af0d2e 0x760908c5e8023 0x1f1a012c39314c9)) (q (w 0x227a01dc003001a 0x9403540398072 0x174441f82390022 0x1a5c35388350d66) (w 0x96001850f0d5e 0x9462f822f0bb5 0x23f412482f50242 0x1acc2e8860b03aa))) (q (q (w 0x62a012c0030a1e 0x1aa444b830d0206 0x17444748965072e 0x15600185150d66) (w 0xc3de80010f75 0x15a42a3822280b3 0xc00687c080b7 0x1be1b487de80d7)) (q (w 0x20e001800d0f95 0x1e4a043c1f70a25 0xe54585408b94be 0xb7c0b94091846a) (w 0x23cc4768269048a 0x36204cc8351212 0x145c35985d10336 0xc84261409d8006)))))) (q (q (q (q (q (w 0x7432140a7839e 0xcb4559401d8492 0x227c54783228153 0xf242da40b79366) (w 0x924321828b0202 0x1a9c41a86b30ba2 0x19603287d2818f 0x5ba064c3b11491)) (q (w 0x1aa441086b312ca 0x36615386a8819f 0x91a022c2370089 0x1acc4b286a9019e) (w 0xa6402582e0819f 0x15a44f583c5015a 0x1acc4b283988097 0x3be00180e98a22))) (q (q (w 0x3d61ba800f0fad 0x34618480d10fb5 0x3ee00186fb010d 0xb842b0833f160d) (w 0xb5406680970942 0xa9432181010876 0x1a9c06385d1106a 0x1e4c12485130d66)) (q (w 0xc20b868700b6 0x57a02dc3810a0e 0x4040a2843b0942 0x25e04886430242) (w 0x182c2e88965106a 0x144c12486b30d4e 0x105c02d88010f1e 0x1e0a02dc5070006)))) (q (q (q (w 0x3c3e84087810e 0x1bec00180870fae 0xb42043c7d701a2 0x3f602186fb03ee) (w 0x15a414181110095 0xe043c387930f02 0xb82025c0430a0e 0xa7c15282d5000e)) (q (w 0xe0407e804b018e 0xc28882790a0e 0x454277816c8097 0x86a07fc381041a) (w 0x1c1a025c0870096 0x142c121820512be 0x40c0c4806e8207 0xc28886fb041a))) (q (q (w 0x1e2416c806e8207 0x144435989650206 0x21c025806f8006 0xd7c03186e48097) (w 0x1f8438189290182 0xa3401884410242 0x16414182b312f2 0x7dc06387e9052a)) (q (w 0x174413c86fb0492 0x1aa442a86b312ca 0x1e1428786b10c42 0x1f7400187df0086) (w 0x10e043804b0fca 0xb740be81770281 0x81c11f84f70a9e 0x454284820d122e))))) (q (q (q (q (w 0x7b43ed83c50e02 0x1f3c28886a91042 0x1f6c11883090006 0x1444354882103da) (w 0x1f443e780030612 0x244c3c0404b8086 0x1be428388670692 0x144435488550f0e)) (q (w 0x10c25b80ff0006 0x92031c04b00de 0x20d404980c18df6 0x18c00185110d4e) (w 0xa9433640638086 0x80427d899f02f6 0x83408a8311050e 0x943c240c7896e))) (q (q (w 0x12c02186fb018e 0x10e03187df0fc2 0xc28880fd0435 0x10c13980f500b6) (w 0x1bc043404b810e 0x454100404b8096 0x6243c18243041a 0x16e3e886fb03ee)) (q (w 0x142408a83a31609 0x18e20b8273041a 0x18c3c187d30181 0x10c02584b70fa2) (w 0x1aa4139803e810f 0xb841528006807f 0x3341e280370342 0x1e0401f879301ce)))) (q (q (q (w 0x3fc28382730702 0x92404b4037882e 0x259441a8093006e 0x1acc353860b0ba2) (w 0x141c13980030a22 0x12c25b8087082e 0xde043806f0086 0x1f94622854700fd)) (q (w 0x190c3f480250202 0x9cc3f086fb05b2 0x1acc4b285d1082e 0x141c1ba87850a1e) (w 0xdc02183090fbe 0x3c11240258006 0x9400283650f8e 0x1f40cc40378006))) (q (q (w 0x941b280fb007f 0x7b401f4037806e 0xd9428886a91042 0xdc3df8003004a) (w 0xde0018025000a 0xc112800f00c5 0x1f40c48198807f 0xfc37d82490a26)) (q (w 0x941b28003006e 0x941b28003043a 0x144c020805a806f 0x1f3a01fc003006e) (w 0x740a9819d087e 0x16415688c901c6 0x19412480910836 0x1a9c13c803f0332))))))))) (q (q (q (q (q (q (q (w 0x1acc4b285d10c16 0xfbc28986a910aa 0x27200ec003006e 0xf4423683730652) (w 0x174401b86fb03c6 0x1a9c41a86b312ca 0xc28986b10c42 0x4444f40418492)) (q (w 0xcc450f8073075a 0x10402c87d70026 0x2bf447e81211082 0x66403282490122) (w 0x75437d801d007e 0x1acc4b285d10c16 0x1a9c41a86a910aa 0xc01b83ef0a26))) (q (q (w 0x4600180370002 0x208402688690f01 0xf4400886a90d4e 0x760018513006e) (w 0xc00e805b0a25 0x2eac0628228803b 0x13dc05c83a5063e 0x80410381510ae6)) (q (w 0x9343308917001e 0x45428485130d62 0x740cc808b041a 0xfbc008850d070e) (w 0xdc0008003006e 0xb64112400f8006 0xc28986b312ca 0x3c02e87c08023)))) (q (q (q (w 0x3e00787d1006e 0xd9401280030002 0x3743c04001801e 0xaec09a8b98801f) (w 0xd3c06f85fd06be 0x194c165806117e6 0xb64167813f0f7a 0x1f840ea88e90492)) (q (w 0x1a9c1b286fb0f0a 0x215435989650ba2 0xc00085110d52 0x8ec1528806803b) (w 0x3c32181010dfe 0x74006806b0f02 0x1444359860b0ba2 0x2da007c0030002))) (q (q (w 0x46c3e0401d846a 0xd44f6857305ca 0xb840418047078e 0x5403d803d008a) (w 0x2eac32886e110a6 0x1bfc40b80bf00da 0x142c37d850d001a 0xd9400781f1120e)) (q (w 0x20d435989650c16 0x144435886610d4e 0x1c0c012c0030002 0xf54179800a806f) (w 0x40d5894c807f 0x10e4c287de8083 0x13d427e81a501b5 0x1f743f483c70086))))) (q (q (q (q (w 0x1ec107804505c2 0x1bec33687bd002a 0x182c1b281f1120e 0x142c40b86a7106a) (w 0x1444359896510a6 0x9401b80030002 0x2941fd4025801e 0x1acc30586fb1566)) (q (w 0x145c358866112da 0x29a01bc0030002 0xa403b87bf0602 0xd42b9803b0f82) (w 0x97c12d80831082 0x1a9c41a850d046e 0x1bec37f86af0d2e 0xdc5d586e112da))) (q (q (w 0x241c358866100da 0x23241b2800f03e2 0x1acc4b2800d10a6 0xde00180010a2e) (w 0xd42b9802900d5 0x23c407580830f7e 0x2594286803703de 0x1b8437f86a91042)) (q (w 0x7c4359806d1756 0x145c3588661001e 0x36001800d0002 0xe941e383bf007d) (w 0x10435b4029802a 0xd600088530df6 0x80427b811901b5 0x4bc0164037840a)))) (q (q (q (w 0x94c06b80db0ae6 0x1fa40148703006e 0x83c00a87dd008a 0x1ef4044866d10a6) (w 0x259442a8835001a 0x1acc35486a70c16 0x142c48380250a2e 0x1bec286800f03e2)) (q (w 0x3600183650002 0x1024170833f0ad9 0xc28689ab0816 0x3e1f084350702) (w 0x55c36a81bb0e19 0x15a44f9813301d6 0xf6c00587110e4e 0x23c018803d1726))) (q (q (w 0x3341c0850d024a 0x1ac431085cd01ee 0xd411686af0d2e 0x1bec1b28093008a) (w 0x182c429823b002a 0x1acc4b286a7106a 0x3400180010a22 0x83c1738704804b)) (q (w 0x15a437f86d50e1a 0x142c16a800b0e4e 0x8b406680f70702 0x1a9c41a8093006a) (w 0x182c11d801506ca 0x428886b312ca 0x5540a440298006 0x8c055804f0136)))))) (q (q (q (q (q (w 0xa4040804700ce 0xf0c38887270ad2 0xbdc16a80850016 0xd411680250a16) (w 0x20d44298093008a 0x1acc353860b12ca 0xc00086fb0a22 0x54066838106ca)) (q (w 0x5611d800d01ee 0x2ffc04f8b75001d 0x1df400580b10786 0x10d41f080710056) (w 0x33411d80f7002a 0x1aca005c00d0702 0x22bc064400d805e 0x20bc48182c5003e))) (q (q (w 0x23402f84e703b2 0x8407c82450752 0x303c5d283d111da 0x437d85850a52) (w 0x208435989650006 0x1a9c41a881d0d52 0x3e11b86b10cc2 0xab454580e302a5)) (q (w 0x5600581990016 0x540a780eb0559 0x428886b30fae 0x560058003044a) (w 0x206448682fb1205 0x2441248a510ac2 0x182c474801507a2 0x207435989650ba2)))) (q (q (q (w 0x428886a7106a 0xc0058309044a 0x2c2888225001a 0x3443eb400d8006) (w 0x2a2c03e80158016 0x2c00683ef0332 0x340058010801b 0x8bc1d68038801b)) (q (w 0xb3c4208a1f0026 0x1bec048824901da 0x1acc4b285d10c16 0x1a9c41a86a910aa) (w 0x428886af0d2e 0x1f4c184800d044a 0x4600580030f76 0x17f423c80b51655))) (q (q (w 0x8cc06c83010552 0x441cb8529075e 0x1bec3e987bb11d2 0x1acc4b285d10d52) (w 0x428886b10cc2 0x2c184800d044a 0x34c44b40118006 0x23a41e88a511056)) (q (w 0xc2400880050f86 0x207435989650ba2 0x428886a7106a 0x46001800b044a) (w 0xdb419783250071 0x77405e85270a5e 0x225c5f986490bfa 0x4fc4d983c50b62))))) (q (q (q (q (w 0x41c1678265045e 0x190c12481b90332 0x1f4c3dd82d90122 0x259430586a70df6) (w 0xfbc00686af0d2e 0x1744112801111d2 0x400585110d66 0x5ac0cc40138006)) (q (w 0x1f0c02a800b07de 0x340088013000a 0x2c0018001044a 0x1b8c39c8078801b) (w 0x411680ad0e7a 0x4605f800b0612 0x2a2009c00b0f75 0x131c117801d075a))) (q (q (w 0x1bec05d873d1416 0xc00583090002 0x394267801a803b 0x214279853501c2) (w 0x45df889d0a9e 0x284059401b8916 0x14c19e80f30186 0x2efc00d83c7142a)) (q (w 0x8a41c381c50022 0x143412680bf003a 0x122c001800b0fa6 0x6e107814e8023) (w 0x1acc305800d0022 0x144435886610d52 0x1f6c00980030002 0xe9408d40118016)))) (q (q (q (w 0x2a2c238850901e2 0x173437d8331187a 0x1a5c31086a910aa 0x14342b987d70d5e) (w 0x1acc12686b10cc2 0xc2400180010a22 0x1f6c00987d30022 0x53a00ec00d0016)) (q (w 0x14342b9801d01aa 0x1444354881b0fb6 0x4400180130002 0xb9c00040118016) (w 0xf7450a401d8006 0xc005821c803f 0x125400f80488043 0x254003401f892e))) (q (q (w 0x2efc0408a15008e 0x122003c00b003e 0xcec0298291060a 0x105c00382bf07c6) (w 0x1e00680cd0042 0x20405180950475 0x12402883dd015e 0x1c11f80ad0186)) (q (w 0x34126801d0452 0x1f6c06683ef002a 0x2c00d80110016 0x1e00080030026) (w 0x2c00180090f75 0x260058309000e 0x182c13480ef019d 0x8dc47683b30d66))))))) (q (q (q (q (w 0x144435388350f76 0x2c00180070002 0x6e4164847a8023 0x9a415c82450022) (w 0x1acc353860b106a 0x23b428883ab0766 0xfbc11b87bb00d2 0xc00086fb0012)) (q (w 0x1c29d800b0fa6 0x2c0078308800f 0x15a004c00d03e2 0x2c5458651007a) (w 0x340018007000a 0x2fc03a80270452 0x2c18483d1049a 0x144435886610d4e))) (q (q (w 0xc00380050f96 0x2c03e821c801f 0xc00380050f96 0x1442007c00f07de) (w 0x1c00287c30012 0x32a004c00f0006 0x11140b2812d0202 0x2c37d821d0132)) (q (w 0x208435985cd0c16 0x1f0c35886210d52 0x1a9c00786ff046e 0x1f1c00680010a22) (w 0x460018007000a 0x3c00180e90001 0x82c0198b528027 0x1a7c10c81d30b02)))) (q (q (w 0x14242eb83510bf6 0x90c1228017017a 0xb241bd85b1043a 0x305410f886f123e) (w 0x4c3df80110372 0x8dc134800907de 0x2c37d800f0a52 0x25942e6860b001a)) (w 0x20d435488210d66 0x1f0c00085110d4e 0x640018007000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h51 h52 h58 h59 h63 h64 h74 h75 h76 h78 h96 h100 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u78 (R u76 (R u74 Z486 74) 76) 78)
  have u66 := (R u78 (R u76 (R u74 Z496 74) 76) 78)
  have u90 := (R u78 (R u76 (R u74 Z497 74) 76) 78)
  have u106 := (R u78 (R u76 (R u74 Z498 74) 76) 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2507005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4154,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1388 u75 75),Z2464,Z3614⟩,⟨(R (R Z537 u12 12) u15 15),(R u36 Z1725 36),Z2774,Z3813⟩,⟨Z936,(R u37 Z1974 37),(R u121 Z3027 121),(R Z3971 u15 15)⟩,⟨(R u85 Z1112 85),(R u76 Z2256 76),Z3325,(R Z4054 u106 106)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1481 85),(R (R Z2562 u52 52) u58 58),Z3658⟩,⟨(R u78 (R u74 Z704 74) 78),Z1809,Z2806,Z3835⟩,⟨Z983,Z2019,(R Z3101 u122 122),Z3992⟩,⟨(R u85 Z1168 85),(R u101 Z2322 101),Z3425,Z4087⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1548 u90 90) u96 96),Z2645,Z3718⟩,⟨(R u78 Z805 78),(R u101 Z1890 101),(R (R Z2884 u52 52) u64 64),Z3877⟩,⟨Z1036,Z2052,(R (R Z3180 u58 58) u64 64),Z4012⟩,⟨Z1214,Z2369,Z3501,(R (R Z4117 u51 51) u106 106)⟩⟩,⟨⟨Z378,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u37 (R u21 Z2710 21) 37),Z3762⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),(R u57 Z2925 57),(R Z3907 u106 106)⟩,⟨(R u85 Z1073 85),(R (R Z2142 u10 10) u58 58),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4032⟩,⟨(R u121 Z1274 121),Z2415,Z3560,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4158,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1392 u75 75),Z2483,Z3618⟩,⟨(R u76 (R u74 Z607 74) 76),Z1729,Z2778,Z3821⟩,⟨Z953,(R u101 Z1987 101),(R u121 Z3040 121),(R Z3975 u15 15)⟩,⟨(R u21 Z1133 21),Z2276,Z3331,(R Z4058 u51 51)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1493 85),(R Z2588 u122 122),Z3665⟩,⟨(R u78 Z717 78),(R Z1814 u100 100),(R Z2829 u51 51),Z3859⟩,⟨Z992,(R u36 Z2023 36),(R u63 (R u57 Z3106 57) 63),Z3998⟩,⟨Z1182,Z2332,Z3447,Z4092⟩⟩,⟨⟨(R u78 Z293 78),(R u63 (R u32 Z1560 32) 63),Z2677,Z3724⟩,⟨Z812,(R u101 Z1895 101),Z2893,Z3881⟩,⟨Z1040,Z2064,(R Z3205 u122 122),Z4018⟩,⟨Z1221,Z2382,Z3508,(R Z4121 u106 106)⟩⟩,⟨⟨Z403,Z1659,(R u101 (R u85 Z2736 85) 101),Z3767⟩,⟨Z897,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3911 u51 51)⟩,⟨(R u21 Z1078 21),Z2188,Z3304,(R (R Z4039 u90 90) u106 106)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),(R Z2429 u127 127),Z3568,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4165,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u76 Z1430 76),Z2487,Z3644⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z1760 u66 66) u100 100) u106 106),Z2793,Z3826⟩,⟨Z969,(R u101 Z1998 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3979 u15 15)⟩,⟨(R u21 Z1143 21),(R u37 Z2287 37),Z3339,Z4062⟩⟩,⟨⟨Z141,(R u32 Z1504 32),(R Z2593 u122 122),Z3680⟩,⟨(R Z772 u75 75),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2851,Z3863⟩,⟨(R (R Z1014 u28 28) u52 52),(R u36 Z2028 36),(R u63 (R u57 Z3118 57) 63),Z4002⟩,⟨(R u32 Z1191 32),Z2343,Z3473,Z4096⟩⟩,⟨⟨Z334,Z1591,Z2684,Z3747⟩,⟨(R u76 Z821 76),(R u101 (R Z1904 u69 69) 101),Z2906,Z3885⟩,⟨(R u85 Z1060 85),(R u57 Z2076 57),(R Z3210 u122 122),Z4024⟩,⟨(R Z1230 u96 96),(R u63 Z2388 63),Z3515,(R Z4126 u51 51)⟩⟩,⟨⟨(R u1 Z420 1),(R u37 (R u1 Z1678 1) 37),Z2753,Z3775⟩,⟨Z901,Z1957,(R u121 Z2938 121),Z3916⟩,⟨(R u21 Z1085 21),(R (R Z2195 u44 44) u59 59),(R (R Z3314 u96 96) u127 127),(R (R Z4043 u51 51) u90 90)⟩,⟨Z1341,Z2437,Z3574,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u21 Z1452 21),Z2541,Z3652⟩,⟨Z660,(R u36 Z1774 36),Z2798,Z3830⟩,⟨Z979,Z2011,Z3095,(R Z3984 u90 90)⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),Z3399,Z4083⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1515 32),Z2641,Z3712⟩,⟨Z777,(R u37 Z1873 37),Z2863,Z3873⟩,⟨Z1022,Z2045,(R Z3155 u127 127),Z4008⟩,⟨(R u32 Z1200 32),(R Z2354 u14 14),Z3491,Z4100⟩⟩,⟨⟨Z346,(R u32 Z1608 32),(R Z2694 u100 100),Z3758⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1908 37),Z2910,Z3900⟩,⟨(R u85 Z1065 85),Z2122,(R u63 Z3231 63),Z4028⟩,⟨(R u57 Z1245 57),(R Z2404 u15 15),Z3524,Z4130⟩⟩,⟨⟨Z528,(R u101 (R u65 Z1704 65) 101),Z2767,Z3782⟩,⟨Z908,(R u37 Z1969 37),(R u121 Z2942 121),(R Z3965 u15 15)⟩,⟨(R u85 Z1107 85),(R Z2220 u75 75),Z3319,(R Z4047 u90 90)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3579,(R Z4149 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4155,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1389,Z2467,Z3615⟩,⟨(R u76 (R u74 Z603 74) 76),(R u36 Z1726 36),Z2775,Z3816⟩,⟨Z941,Z1983,(R u121 Z3028 121),(R Z3972 u15 15)⟩,⟨Z1129,(R u76 Z2259 76),Z3326,Z4055⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1482 85),(R (R Z2563 u52 52) u58 58),Z3660⟩,⟨(R u78 Z705 78),Z1810,(R u63 Z2814 63),Z3840⟩,⟨Z985,Z2020,(R Z3102 u122 122),(R Z3995 u106 106)⟩,⟨(R u85 Z1169 85),Z2325,Z3427,Z4088⟩⟩,⟨⟨(R u76 Z184 76),Z1553,Z2646,Z3719⟩,⟨(R u78 Z807 78),(R u101 Z1891 101),(R (R Z2885 u52 52) u64 64),Z3878⟩,⟨Z1037,Z2053,(R (R Z3181 u58 58) u64 64),Z4013⟩,⟨Z1215,(R u78 Z2370 78),Z3503,(R Z4118 u106 106)⟩⟩,⟨⟨Z392,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u37 (R u21 Z2716 21) 37),Z3763⟩,⟨Z883,(R u101 Z1933 101),(R u57 Z2926 57),Z3908⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u63 (R Z3237 u59 59) 63),(R Z4034 u90 90)⟩,⟨(R (R Z1282 u73 73) u90 90),Z2417,Z3563,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4159,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1393 u75 75),Z2484,Z3619⟩,⟨(R u76 Z610 76),Z1730,Z2790,Z3823⟩,⟨(R Z959 u51 51),(R u101 Z1995 101),(R u121 Z3041 121),(R Z3976 u15 15)⟩,⟨(R u21 Z1140 21),(R u37 Z2278 37),Z3333,Z4059⟩⟩,⟨⟨(R u65 Z127 65),Z1496,(R Z2589 u122 122),Z3666⟩,⟨(R u78 Z721 78),(R u36 Z1819 36),Z2838,Z3860⟩,⟨(R Z1010 u28 28),Z2025,(R u57 Z3111 57),Z3999⟩,⟨(R u32 Z1187 32),Z2335,Z3449,Z4093⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u63 (R u32 Z1562 32) 63),Z2678,Z3733⟩,⟨(R u78 (R u76 Z814 76) 78),(R u101 Z1896 101),Z2894,Z3882⟩,⟨(R u21 Z1044 21),(R u57 Z2067 57),(R Z3206 u122 122),Z4020⟩,⟨Z1224,Z2383,Z3509,(R Z4122 u106 106)⟩⟩,⟨⟨Z404,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3769⟩,⟨Z898,(R u101 Z1938 101),(R u121 Z2935 121),Z3913⟩,⟨(R u21 Z1080 21),(R (R Z2191 u44 44) u59 59),Z3307,(R Z4040 u90 90)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z2432 u127 127),Z3569,(R Z4141 u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u76 Z1440 76),Z2488,Z3645⟩,⟨(R u78 Z647 78),(R (R (R Z1762 u66 66) u100 100) u106 106),Z2794,Z3827⟩,⟨Z970,(R u101 Z1999 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3981⟩,⟨(R u21 Z1144 21),(R u37 Z2290 37),Z3341,Z4063⟩⟩,⟨⟨Z147,Z1507,Z2625,Z3707⟩,⟨(R Z773 u75 75),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2856 u127 127),Z3864⟩,⟨(R (R Z1015 u28 28) u52 52),(R u36 Z2029 36),(R u121 Z3137 121),(R Z4003 u51 51)⟩,⟨(R u32 Z1193 32),Z2346,Z3475,Z4097⟩⟩,⟨⟨Z335,Z1596,Z2686,Z3749⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,Z2907,Z3886⟩,⟨(R u85 Z1061 85),(R u57 Z2080 57),(R u63 Z3225 63),Z4025⟩,⟨Z1235,(R u63 Z2390 63),Z3517,Z4127⟩⟩,⟨⟨(R u1 Z421 1),(R u101 (R u65 Z1692 65) 101),Z2764,Z3776⟩,⟨Z902,Z1958,(R u121 Z2939 121),(R Z3962 u15 15)⟩,⟨(R u85 Z1103 85),Z2201,(R (R Z3315 u96 96) u127 127),(R Z4044 u90 90)⟩,⟨Z1353,Z2439,Z3575,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u21 Z1456 21),Z2548,Z3653⟩,⟨(R (R Z670 u69 69) u73 73),Z1783,Z2799,Z3831⟩,⟨Z980,(R u36 Z2016 36),Z3096,Z3985⟩,⟨(R u85 Z1159 85),(R u101 Z2313 101),Z3408,Z4084⟩⟩,⟨⟨(R Z162 u12 12),Z1518,Z2642,Z3713⟩,⟨(R u32 Z797 32),(R u37 Z1879 37),(R (R Z2880 u52 52) u64 64),Z3874⟩,⟨Z1028,Z2046,Z3158,Z4009⟩,⟨Z1201,Z2358,Z3495,(R Z4114 u106 106)⟩⟩,⟨⟨(R Z349 u69 69),(R u32 Z1609 32),(R Z2698 u100 100),Z3759⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1910 37),Z2911,(R Z3901 u90 90)⟩,⟨(R u85 Z1066 85),(R (R Z2138 u44 44) u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4029⟩,⟨(R u57 Z1248 57),Z2409,Z3525,Z4131⟩⟩,⟨⟨Z532,Z1712,Z2768,Z3783⟩,⟨Z922,(R u37 Z1970 37),(R u121 Z2943 121),(R Z3967 u15 15)⟩,⟨(R u85 Z1108 85),(R Z2221 u75 75),Z3321,(R Z4048 u90 90)⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R Z2458 u44 44) u64 64),Z3589,(R Z4150 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4156,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1390 u75 75),Z2480,Z3616⟩,⟨(R u76 (R u74 Z605 74) 76),(R u36 Z1727 36),Z2776,Z3817⟩,⟨Z942,(R u101 Z1985 101),(R u121 Z3029 121),(R Z3973 u15 15)⟩,⟨(R u21 Z1130 21),(R u76 Z2268 76),Z3327,Z4056⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1487 85),(R (R Z2565 u52 52) u58 58),Z3661⟩,⟨(R u78 Z706 78),Z1811,(R u63 Z2815 63),Z3854⟩,⟨Z989,Z2021,(R Z3104 u122 122),(R Z3996 u106 106)⟩,⟨(R u85 Z1170 85),Z2329,Z3428,(R Z4089 u51 51)⟩⟩,⟨⟨(R u78 Z287 78),(R u63 (R u32 Z1557 32) 63),Z2674,Z3721⟩,⟨(R u76 Z808 76),(R u101 Z1892 101),Z2887,Z3879⟩,⟨Z1038,Z2057,(R Z3183 u58 58),Z4014⟩,⟨Z1218,(R u78 Z2371 78),Z3505,(R Z4119 u106 106)⟩⟩,⟨⟨Z400,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u37 (R u21 Z2719 21) 37),Z3764⟩,⟨Z894,(R u101 Z1934 101),(R u57 Z2927 57),Z3909⟩,⟨Z1076,Z2170,Z3301,(R Z4036 u90 90)⟩,⟨Z1293,Z2421,Z3564,Z4137⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z4162,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R u76 Z1428 76),Z2485,Z3620⟩,⟨(R u76 Z611 76),Z1732,Z2791,Z3824⟩,⟨(R Z962 u51 51),(R u101 Z1996 101),Z3052,(R Z3977 u15 15)⟩,⟨(R u21 Z1141 21),(R u37 Z2281 37),Z3335,Z4060⟩⟩,⟨⟨(R u65 Z130 65),Z1500,(R Z2591 u122 122),Z3668⟩,⟨Z766,(R u36 Z1822 36),Z2839,Z3861⟩,⟨(R (R Z1011 u28 28) u52 52),Z2026,(R u57 Z3112 57),Z4000⟩,⟨Z1189,Z2340,Z3469,Z4094⟩⟩,⟨⟨Z331,(R u63 Z1566 63),Z2680,Z3742⟩,⟨(R u78 (R u76 Z816 76) 78),(R u101 Z1898 101),Z2901,Z3883⟩,⟨(R u21 Z1046 21),(R u57 Z2070 57),(R Z3207 u122 122),Z4021⟩,⟨Z1227,(R u63 Z2385 63),Z3510,Z4124⟩⟩,⟨⟨Z405,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3773⟩,⟨Z899,(R u101 Z1939 101),(R u121 Z2936 121),Z3914⟩,⟨(R u21 Z1081 21),(R (R Z2193 u44 44) u59 59),(R (R Z3312 u96 96) u127 127),(R Z4041 u90 90)⟩,⟨(R (R Z1313 u10 10) u58 58),(R Z2434 u127 127),Z3570,Z4142⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1442 u90 90) u96 96),(R Z2511 u51 51),Z3649⟩,⟨(R u78 Z648 78),Z1765,Z2796,Z3828⟩,⟨Z971,(R u101 Z2000 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3982⟩,⟨Z1154,(R u37 Z2291 37),Z3359,(R Z4081 u106 106)⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1511 32),Z2626,Z3708⟩,⟨Z774,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2858 u127 127),Z3866⟩,⟨Z1016,(R u36 Z2030 36),(R u121 Z3138 121),(R Z4004 u51 51)⟩,⟨(R u32 Z1197 32),(R Z2351 u14 14),Z3488,Z4098⟩⟩,⟨⟨Z343,(R (R Z1601 u96 96) u127 127),Z2688,Z3752⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1906 37),Z2908,(R Z3897 u15 15)⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),(R u63 Z3226 63),Z4026⟩,⟨(R u57 Z1239 57),(R u63 Z2394 63),Z3519,Z4128⟩⟩,⟨⟨(R u1 Z423 1),(R u101 (R u65 Z1698 65) 101),Z2765,Z3778⟩,⟨Z903,(R u37 Z1960 37),(R u121 Z2940 121),(R Z3963 u15 15)⟩,⟨(R u85 Z1104 85),(R Z2218 u75 75),Z3317,(R Z4045 u90 90)⟩,⟨Z1355,Z2444,Z3577,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1470,Z2551,Z3654⟩,⟨(R u78 (R u74 Z702 74) 78),(R Z1791 u51 51),Z2802,Z3832⟩,⟨Z981,(R u36 Z2017 36),(R Z3099 u122 122),Z3986⟩,⟨(R u85 Z1166 85),(R u101 Z2317 101),Z3422,Z4085⟩⟩,⟨⟨(R u76 Z172 76),(R u78 Z1536 78),Z2643,Z3715⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u37 (R Z1888 u5 5) 37),(R (R Z2881 u52 52) u64 64),Z3875⟩,⟨Z1033,Z2047,Z3178,Z4010⟩,⟨(R u32 Z1202 32),(R u78 Z2359 78),Z3496,(R Z4115 u106 106)⟩⟩,⟨⟨(R Z352 u69 69),(R u32 Z1614 32),(R Z2699 u100 100),Z3760⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1911 37),(R u57 Z2923 57),Z3902⟩,⟨(R u85 Z1068 85),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4030⟩,⟨(R u57 Z1251 57),Z2412,Z3540,Z4133⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u36 Z1723 36),Z2770,Z3810⟩,⟨(R (R Z930 u66 66) u90 90),(R u37 Z1971 37),(R u121 Z2944 121),(R Z3968 u15 15)⟩,⟨(R u85 Z1109 85),(R Z2222 u75 75),Z3322,Z4051⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3591,(R Z4151 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4157,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1391 u75 75),Z2482,Z3617⟩,⟨(R u76 (R u74 Z606 74) 76),(R u36 Z1728 36),Z2777,Z3820⟩,⟨Z944,(R u101 Z1986 101),(R u121 Z3039 121),(R (R Z3974 u15 15) u51 51)⟩,⟨(R u21 Z1131 21),(R (R Z2270 u100 100) u106 106),Z3328,Z4057⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1490 85),(R (R Z2567 u52 52) u58 58),Z3663⟩,⟨(R u78 Z707 78),(R Z1813 u100 100),(R u63 Z2826 63),Z3858⟩,⟨Z990,(R u36 Z2022 36),Z3105,Z3997⟩,⟨(R u85 Z1171 85),Z2330,Z3430,(R Z4090 u51 51)⟩⟩,⟨⟨(R u78 Z288 78),(R u32 Z1558 32),Z2675,Z3722⟩,⟨(R u76 Z810 76),(R u101 Z1894 101),Z2888,Z3880⟩,⟨Z1039,(R Z2058 u100 100),(R (R Z3184 u58 58) u64 64),(R Z4017 u90 90)⟩,⟨Z1220,(R u78 Z2375 78),Z3506,(R Z4120 u106 106)⟩⟩,⟨⟨Z401,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u37 (R u21 Z2720 21) 37),Z3765⟩,⟨Z896,(R u101 Z1936 101),(R u57 Z2928 57),Z3910⟩,⟨(R u21 Z1077 21),Z2185,Z3302,(R Z4037 u90 90)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2426,Z3566,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4163,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1429,Z2486,Z3632⟩,⟨(R u76 (R Z616 u75 75) 76),Z1737,Z2792,Z3825⟩,⟨Z967,(R u101 Z1997 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3978 u15 15)⟩,⟨(R u21 Z1142 21),(R u37 Z2284 37),Z3337,Z4061⟩⟩,⟨⟨(R Z139 u75 75),(R u32 Z1501 32),(R Z2592 u122 122),Z3670⟩,⟨(R Z771 u75 75),(R u36 Z1831 36),Z2842,Z3862⟩,⟨(R (R Z1013 u28 28) u52 52),Z2027,(R u63 (R u57 Z3117 57) 63),Z4001⟩,⟨(R u32 Z1190 32),Z2341,Z3471,Z4095⟩⟩,⟨⟨Z332,(R u63 Z1571 63),Z2682,Z3746⟩,⟨(R u78 Z818 78),(R u101 Z1901 101),Z2902,Z3884⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2074 57),(R Z3209 u122 122),(R Z4023 u106 106)⟩,⟨(R Z1229 u96 96),Z2387,Z3512,Z4125⟩⟩,⟨⟨(R u1 Z417 1),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101),Z3774⟩,⟨Z900,(R u101 Z1941 101),(R u121 Z2937 121),Z3915⟩,⟨(R u21 Z1083 21),(R (R Z2194 u44 44) u59 59),(R (R Z3313 u96 96) u127 127),(R Z4042 u90 90)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),Z2435,Z3572,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u21 Z1449 21),(R u121 Z2516 121),Z3651⟩,⟨(R u78 Z654 78),(R u36 Z1770 36),Z2797,Z3829⟩,⟨Z972,Z2009,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z3983 u90 90)⟩,⟨(R u85 Z1156 85),Z2299,Z3385,(R Z4082 u106 106)⟩⟩,⟨⟨(R u36 Z157 36),(R u32 Z1513 32),Z2630,Z3710⟩,⟨(R Z775 u75 75),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2859,Z3868⟩,⟨Z1020,Z2031,(R u121 Z3150 121),Z4007⟩,⟨(R u32 Z1199 32),(R Z2353 u14 14),Z3489,Z4099⟩⟩,⟨⟨Z344,(R (R Z1603 u96 96) u127 127),Z2691,Z3756⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1907 37),Z2909,Z3899⟩,⟨(R u85 Z1064 85),(R (R Z2112 u73 73) u106 106),(R u63 Z3227 63),(R Z4027 u51 51)⟩,⟨(R u57 Z1242 57),(R u63 Z2399 63),Z3521,Z4129⟩⟩,⟨⟨(R Z429 u10 10),(R u101 (R u65 Z1703 65) 101),Z2766,Z3780⟩,⟨Z906,(R u37 Z1961 37),(R u121 Z2941 121),(R (R Z3964 u15 15) u90 90)⟩,⟨(R u85 Z1106 85),(R Z2219 u75 75),Z3318,(R Z4046 u90 90)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2450,Z3578,(R Z4148 u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u85 Z1475 85),Z2560,Z3656⟩,⟨(R u78 (R u74 Z703 74) 78),Z1808,Z2803,Z3833⟩,⟨Z982,(R u36 Z2018 36),(R Z3100 u122 122),Z3991⟩,⟨(R u85 Z1167 85),(R u101 Z2320 101),Z3424,Z4086⟩⟩,⟨⟨Z173,(R u78 Z1546 78),Z2644,Z3716⟩,⟨(R u78 (R u76 Z804 76) 78),(R u101 Z1889 101),(R Z2883 u64 64),Z3876⟩,⟨Z1034,Z2051,(R (R Z3179 u58 58) u64 64),Z4011⟩,⟨Z1205,(R u78 Z2365 78),Z3500,(R Z4116 u106 106)⟩⟩,⟨⟨Z358,(R u32 Z1620 32),Z2700,Z3761⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1913 37),(R u57 Z2924 57),Z3905⟩,⟨(R u85 Z1069 85),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4031⟩,⟨Z1256,Z2413,Z3545,(R Z4134 u51 51)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R u36 Z1724 36),Z2771,Z3811⟩,⟨(R (R Z934 u66 66) u90 90),(R u37 Z1972 37),(R (R u121 Z2945 121) u122 122),(R (R Z3970 u15 15) u106 106)⟩,⟨(R u85 Z1111 85),Z2255,Z3323,Z4052⟩,⟨(R Z1367 u59 59),(R (R Z2461 u44 44) u64 64),Z3613,(R Z4152 u51 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
