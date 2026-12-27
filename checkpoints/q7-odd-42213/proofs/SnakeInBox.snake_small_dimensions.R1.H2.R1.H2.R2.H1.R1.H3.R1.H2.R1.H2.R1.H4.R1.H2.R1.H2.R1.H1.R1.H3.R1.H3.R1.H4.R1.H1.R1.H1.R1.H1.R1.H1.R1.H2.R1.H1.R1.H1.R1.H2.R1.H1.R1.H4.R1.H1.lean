import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2733144 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10201096216) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 1477224663142154248) (lf 2056419)) (node (node (lf 110510650499207) (lf 11275165736) (lf 110510650499207) (lf 110510650499207)) (lf 11879686285) (lf 123709085556937) (lf 3326211)) (node (node (lf 29139004497941) (lf 138552827412566) (lf 29139004497941) (lf 29139004497941)) (lf 846776247694688404) (lf 69825364418639) (lf 3522869)) (node (lf 1269787) (lf 12819325111) (lf 16711999657) (lf 3457381))) (node (node (node (lf 2483101701) (lf 10469531676) (lf 2483101701) (lf 2483101701)) (lf 30239724216359) (lf 1679437) (lf 16980599003)) (node (node (lf 42333143965709) (lf 138550545711156) (lf 42333143965709) (lf 42333143965709)) (lf 11879702695) (lf 1728659) (lf 3227925)) (node (node (lf 12147957909) (lf 15772467302) (lf 12147957909) (lf 12147957909)) (lf 828762948696850582) (lf 14967038159) (lf 3506497)) (node (lf 1279072873654468620) (lf 581699) (lf 1958123) (lf 3309935))) (node (node (node (lf 1105927) (lf 12214255651) (lf 1105927) (lf 1105927)) (lf 8486322024707362447522) (lf 5436465223) (lf 139105000063164)) (node (node (lf 13892722831) (lf 14362001475) (lf 13892722831) (lf 13892722831)) (lf 11879702697) (lf 1540282755446259734) (lf 3326235)) (node (lf 10256777044238822162438) (lf 1116994424494424216) (lf 1153045214564843680) (lf 3195211)) (node (lf 999887088542466190) (lf 15369609413) (lf 69826438291535) (lf 3506557))) (node (node (node (lf 13745036271623) (lf 1925283) (lf 13745036271623) (lf 13745036271623)) (lf 1433773) (lf 8781650092566125265038) (lf 17249067257)) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (lf 12550856883) (lf 68725987057755) (lf 3457321)) (node (lf 1253401) (lf 139100905971869) (lf 61029808365607) (lf 3178845)) (node (lf 1335331) (lf 127008023060679) (lf 1958065) (lf 109960827043856)))) (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 88255274414894044026257412) (lf 745549) (lf 1728691)) (node (node (lf 92918464454789) (lf 139649252048936) (lf 92918464454789) (lf 92918464454789)) (lf 12684992653) (lf 14027432081) (lf 3457285)) (node (node (lf 10182836931262867980292) (lf 15033262176) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 34638307581975) (lf 140202833862875) (lf 3473719)) (node (lf 10537361555) (lf 140200551833775) (lf 16711983305) (lf 3408231))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 56627600613383) (lf 5436448781) (lf 16846119099)) (node (node (lf 112709673787525) (lf 109963377180726) (lf 112709673787525) (lf 112709673787525)) (lf 16040452263) (lf 14161584277) (lf 3211543)) (node (node (lf 12147925125) (lf 2031723) (lf 12147925125) (lf 12147925125)) (lf 101717107974297) (lf 1843297) (lf 3227973)) (node (lf 103914654638229) (lf 1630403) (lf 68726792429645) (lf 3391859))) (node (node (node (lf 2617434119) (lf 13422362659) (lf 2617434119) (lf 2617434119)) (lf 26940786663461) (lf 7449731143) (lf 1720444884832075870)) (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 11879686289) (lf 118211594469526) (lf 3522845)) (node (lf 12282175639) (lf 12685107379) (lf 1876069) (lf 3342667)) (node (lf 999903581216882830) (lf 1630279) (lf 17114718439) (lf 3408255))) (node (node (node (lf 13745036271621) (lf 16912769148) (lf 13745036271621) (lf 13745036271621)) (lf 1925295) (lf 53331750395977) (lf 141304224751841)) (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (lf 169328347856932) (lf 53332555702301) (lf 3195179)) (node (lf 153933305790472) (lf 1135011022429913244) (lf 1612345298024710182) (lf 3293535)) (node (lf 811043) (lf 118211393151111) (lf 1941713) (lf 126453501706256)))) (node (node (node (node (lf 1335431) (lf 15771828248) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 1679555) (lf 2056315)) (node (node (lf 92919001391241) (lf 109963242962996) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 15101206673) (lf 3383707)) (node (node (lf 99516339626131) (lf 139653010145376) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036613654) (lf 15101321431) (lf 3391803)) (node (lf 12550627475) (lf 21475344432) (lf 16711753897) (lf 3539303))) (node (node (node (lf 11074084997) (lf 15771861020) (lf 11074084997) (lf 11074084997)) (lf 88859811084653856798556166) (lf 7315496973) (lf 1711436586065690716)) (node (node (lf 112710479093893) (lf 126456051843126) (lf 112710479093893) (lf 112710479093893)) (lf 1450033) (lf 14094467220) (lf 3326231)) (node (node (lf 47830433718291) (lf 17046683755) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297241) (lf 1585320401457348688) (lf 3227975)) (node (lf 12819112091) (lf 55530505183301) (lf 13429788191944845393964) (lf 3449251))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (lf 1333088032240467976) (lf 14966989007) (lf 1153061709118554334)) (node (node (lf 10035389090457605750792) (lf 1925187) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3691421747) (lf 6376104027) (lf 3326245)) (node (lf 118209782161559) (lf 12550824091) (lf 1603340847750594596) (lf 3342675)) (node (lf 10805780625) (lf 47833655336967) (lf 17114718383) (lf 3539327))) (node (node (node (lf 22541666230281) (lf 100066832859176) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 12396576851988690042896) (lf 3162371)) (node (node (lf 12013756563) (lf 138551887888456) (lf 12013756563) (lf 12013756563)) (lf 169328347742228) (lf 12839492372788972978204) (lf 3326251)) (node (lf 101715631349909) (lf 4228341815) (lf 16040911047) (lf 3440993)) (node (lf 1859747) (lf 8486430125394151096454) (lf 1153052362329948336) (lf 138548129792016)))) (node (node (node (node (lf 873787397950718084) (lf 10940022812) (lf 873787397950718084) (lf 873787397950718084)) (lf 6641602578041397330052) (lf 1925327) (lf 8523833435)) (node (node (lf 7379454317793297612932) (lf 126455917625396) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4228243495) (lf 6107586579) (lf 3293455)) (node (node (lf 99516339658901) (lf 16644866148) (lf 99516339658901) (lf 99516339658901)) (lf 105015642841255) (lf 140202699612375) (lf 3375425)) (node (lf 1286173) (lf 21475344432) (lf 909419) (lf 3342701))) (node (node (node (lf 11074183301) (lf 11274616867) (lf 11074183301) (lf 11074183301)) (lf 127005875314855) (lf 15906480325) (lf 208915598770268)) (node (node (lf 1216014783430647814) (lf 138550679928886) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3288702993) (lf 52232641372183) (lf 3473689)) (node (node (lf 47832446984211) (lf 139654889193596) (lf 47832446984211) (lf 47832446984211)) (lf 136901614182553) (lf 140752589668560) (lf 3457353)) (node (lf 14966841505) (lf 11953940561512599404548) (lf 16980484301) (lf 3391869))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 16040714439) (lf 1148555359906676926)) (node (node (lf 7674638247921714299016) (lf 2031811) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691405331) (lf 16846151899) (lf 3326247)) (node (lf 12282159239) (lf 139100906021045) (lf 15369543845) (lf 3473751)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 9372022478413690945710) (lf 92368640737296))) (node (node (node (lf 79791760605864921497911300) (lf 117659019165736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315234853) (lf 114912858284177) (lf 3252619)) (node (node (lf 15944596496403) (lf 126458199326806) (lf 15944596496403) (lf 15944596496403)) (lf 103915996881045) (lf 53332690001999) (lf 3391797)) (node (lf 828750302635278484) (lf 8523341871) (lf 16711999717) (lf 3539297)) (node (lf 55528357437477) (lf 44535120453641) (lf 811091) (lf 10939990040))))) (node (node (node (node (node (lf 155655) (lf 13087473688) (lf 155655) (lf 155655)) (lf 55528894275589) (lf 1477224663142137864) (lf 2056403)) (node (node (lf 92919001325703) (lf 15771959336) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 14027432137) (lf 3350935)) (node (node (lf 29138736029701) (lf 139652339056726) (lf 29138736029701) (lf 29138736029701)) (lf 846777897163456660) (lf 12913153249393756520526) (lf 3359031)) (node (lf 1270046982634954770) (lf 140200551866551) (lf 2040037) (lf 3506533))) (node (node (node (lf 4630585349) (lf 13087506460) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 5436448837) (lf 16980598971)) (node (node (lf 9887797121270329483268) (lf 139650057355316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819243183) (lf 14698602707) (lf 3277077)) (node (node (lf 99516339626117) (lf 16644882534) (lf 99516339626117) (lf 99516339626117)) (lf 855785096552431766) (lf 17114587351) (lf 3522881)) (node (lf 1279072873654419468) (lf 680003) (lf 1925347) (lf 3342703))) (node (node (node (lf 1543577607) (lf 12215148598) (lf 1543577607) (lf 1543577607)) (lf 8486285992611741450374) (lf 6376005711) (lf 140754468831420)) (node (node (lf 11745222791) (lf 14362894422) (lf 11745222791) (lf 11745222791)) (lf 11879702673) (lf 12617996332616565440534) (lf 3391773)) (node (lf 10268893331) (lf 4228341787) (lf 140752589553824) (lf 3244363)) (node (lf 999903581619568790) (lf 13758931077) (lf 69826438291503) (lf 3539325))) (node (node (node (lf 22541666164743) (lf 2031651) (lf 22541666164743) (lf 22541666164743)) (lf 1417379) (lf 1712209) (lf 141304358969569)) (node (node (lf 1543675923) (lf 117661166649416) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 53332555816989) (lf 3506473)) (node (lf 13745439023113) (lf 139100905906333) (lf 61029808136231) (lf 3277149)) (node (lf 303139) (lf 118210990497927) (lf 17248936145) (lf 117657408552976)))) (node (node (node (node (lf 1335429) (lf 125354526933016) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 745551) (lf 137454121795762)) (node (node (lf 110510650499205) (lf 100067638165556) (lf 110510650499205) (lf 110510650499205)) (lf 15906349229) (lf 15101206729) (lf 3482023)) (node (node (lf 86321931657363) (lf 15772418144) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973036711974) (lf 15101321435) (lf 3506487)) (node (lf 12550643867) (lf 17114325175) (lf 2040009) (lf 3424615))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 6241755205) (lf 9372081034554964132026)) (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 12819226767) (lf 1720516) (lf 3227927)) (node (node (lf 6641530511650192507012) (lf 2031851) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614297269) (lf 53332690051153) (lf 3260741)) (node (lf 720662262378037388) (lf 1728707) (lf 68726792429613) (lf 3506547))) (node (node (node (lf 4764917767) (lf 13423108168) (lf 4764917767) (lf 4764917767)) (lf 26940786647049) (lf 7449862223) (lf 1720444884832075838)) (node (node (lf 44533509398537) (lf 15302418532) (lf 44533509398537) (lf 44533509398537)) (lf 11879653521) (lf 122060220711062) (lf 3178789)) (node (lf 14429659287) (lf 12685107355) (lf 55531981545509) (lf 3391821)) (node (lf 10805813401) (lf 47834058006599) (lf 16040911055) (lf 3441023))) (node (node (node (lf 22541666164741) (lf 17046683683) (lf 22541666164741) (lf 22541666164741)) (lf 1532067) (lf 44535388905489) (lf 17249050849)) (node (node (lf 10403094675) (lf 13422649416) (lf 10403094675) (lf 10403094675)) (lf 169328347856916) (lf 68725987057693) (lf 3244331)) (node (lf 153933305774088) (lf 1135011022429847708) (lf 1612349146650951718) (lf 3318163)) (node (lf 1351843) (lf 127008023044231) (lf 1941681) (lf 9664552976)))) (node (node (node (node (lf 1597575) (lf 16644243480) (lf 1597575) (lf 1597575)) (lf 99517413499013) (lf 1794253) (lf 8523849851)) (node (node (lf 110511187435657) (lf 117659824472116) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 1728595) (lf 3178761)) (node (node (lf 10537312403) (lf 126459138850916) (lf 10537312403) (lf 10537312403)) (lf 105015777091763) (lf 140202833862863) (lf 3522875)) (node (lf 14698111123) (lf 21475344432) (lf 1117019166727536808) (lf 3178861))) (node (node (node (lf 13221568645) (lf 16644276252) (lf 13221568645) (lf 13221568645)) (lf 88859811120685952352403462) (lf 100344827939109294114897932) (lf 208915598884972)) (node (node (lf 112711552835717) (lf 12214689846) (lf 112711552835717) (lf 112711552835717)) (lf 3288719401) (lf 1605780) (lf 3375385)) (node (node (lf 30238247673863) (lf 17047576702) (lf 30238247673863) (lf 30238247673863)) (lf 101716973658265) (lf 193520556818512) (lf 3375433)) (node (lf 14966595739) (lf 42336097181701) (lf 16980484325) (lf 3187075))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (lf 1333091880732508168) (lf 16040730831) (lf 1153061709118554302)) (node (node (lf 10035389090457605734408) (lf 1597547) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3959857203) (lf 6376087635) (lf 3211559)) (node (lf 12282159251) (lf 16845856923) (lf 1603336999258325028) (lf 3359063)) (node (lf 15100813465) (lf 56629748359175) (lf 16040714415) (lf 83572547584016))) (node (node (node (lf 40133852274697) (lf 11274838056) (lf 40133852274697) (lf 40133852274697)) (lf 3288703013) (lf 12396644407632502292496) (lf 3187075)) (node (node (lf 14161240211) (lf 139651399532616) (lf 14161240211) (lf 14161240211)) (lf 103916265447589) (lf 1826911) (lf 3178801)) (node (lf 101715094446217) (lf 8523341883) (lf 131407143297191) (lf 3473761)) (node (lf 1351717) (lf 1646665) (lf 1007715) (lf 139647641436176)))) (node (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (lf 8412490009117514285188) (lf 1794243) (lf 8523833403)) (node (node (lf 7379454317793767399558) (lf 12080472116) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 7449468967) (lf 12470404365078690807826) (lf 3457297)) (node (node (lf 10537345173) (lf 138553766936676) (lf 10537345173) (lf 10537345173)) (lf 105015642742935) (lf 14967070935) (lf 3408193)) (node (lf 51129237069845) (lf 2621488) (lf 876643) (lf 3211631))) (node (node (node (lf 13221666949) (lf 11275624488) (lf 13221666949) (lf 13221666949)) (lf 100617059360903) (lf 13758931085) (lf 140754468946156)) (node (node (lf 9731956871) (lf 139650191573046) (lf 9731956871) (lf 9731956871)) (lf 3288670225) (lf 1540282755446358086) (lf 3490073)) (node (lf 47832446984199) (lf 833265998702641304) (lf 123709957996704) (lf 3490121)) (node (lf 10403111055) (lf 13758963909) (lf 16980484269) (lf 3416479))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 483373) (lf 13893165199) (lf 141304359002361)) (node (node (lf 7674638256168252850316) (lf 16912449603) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282405043) (lf 14967070875) (lf 3375401)) (node (lf 14429642887) (lf 139100906021021) (lf 130307497435301) (lf 3490135)) (node (lf 123705863938193) (lf 98531217821735768159698950) (lf 1958125) (lf 98965710602256))) (node (node (node (lf 79791760605869319544422404) (lf 123156577386536) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 7315234829) (lf 15101206735) (lf 3260675)) (node (node (lf 29138736029715) (lf 14362173526) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571364) (lf 69825498701911) (lf 3424565)) (node (lf 828746454143238280) (lf 69823216705591) (lf 2040039) (lf 3375461)) (node (lf 29139809902597) (lf 1477224663142154308) (lf 811059) (lf 92369177608216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88253503491431971867082756) (lf 936859236700815496) (lf 2056371)) (node (node (lf 110511187370119) (lf 16644374568) (lf 110511187370119) (lf 110511187370119)) (lf 11611185293) (lf 114912724066449) (lf 3416479)) (node (node (lf 29139004465157) (lf 125359358771296) (lf 29139004465157) (lf 29139004465157)) (lf 1499191) (lf 12913288357382577635406) (lf 3408183)) (node (lf 1270064574820999186) (lf 17114325179) (lf 1876169) (lf 3539301))) (node (node (node (lf 2483134469) (lf 109961632350236) (lf 2483134469) (lf 2483134469)) (lf 30239321546759) (lf 6241787981) (lf 17114816731)) (node (node (lf 86321394720901) (lf 12214362166) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 14430134419) (lf 3293461)) (node (node (lf 10537312389) (lf 138553901154406) (lf 10537312389) (lf 10537312389)) (lf 855784546461073558) (lf 17114587343) (lf 3547567)) (node (lf 88521223397525) (lf 811075) (lf 2056427) (lf 3482023))) (node (node (node (lf 2617319431) (lf 1335363) (lf 2617319431) (lf 2617319431)) (lf 8486322021408760414342) (lf 7449747535) (lf 2089087)) (node (node (lf 13892706439) (lf 15033172035) (lf 13892706439) (lf 13892706439)) (lf 97318390276241) (lf 122060220809414) (lf 3440925)) (node (lf 100615582834835) (lf 11585104751532957909018) (lf 6913040483) (lf 3260747)) (node (lf 999903581619568782) (lf 15369543813) (lf 13503516619794991923246) (lf 3359103))) (node (node (node (lf 40133852209159) (lf 2031779) (lf 40133852209159) (lf 40133852209159)) (lf 1532077) (lf 53331750412361) (lf 17249067233)) (node (node (lf 3422724115) (lf 123158724870216) (lf 3422724115) (lf 3422724115)) (lf 6863008549520194945170) (lf 68725718605853) (lf 3522857)) (node (lf 1261021641035644936) (lf 851282596235411612) (lf 1612349146651181126) (lf 3342685)) (node (lf 319523) (lf 127007083520135) (lf 17248936113) (lf 123154966773776)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 95119098552453) (lf 12175328519692063703106) (lf 17249018041)) (node (node (lf 92919001325701) (lf 12080144436) (lf 92919001325701) (lf 92919001325701)) (lf 15906218125) (lf 123709085524113) (lf 3514795)) (node (node (lf 99516071190675) (lf 16644833376) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973036711958) (lf 123710025162959) (lf 3522871)) (node (lf 14698127515) (lf 17114325167) (lf 2039977) (lf 3457383))) (node (node (node (lf 78582687194285503361908741) (lf 126454307012636) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540137479) (lf 7315497029) (lf 2072701)) (node (node (lf 112710479126669) (lf 123157516910646) (lf 112710479126669) (lf 112710479126669)) (lf 16040583343) (lf 1720468) (lf 3277079)) (node (node (lf 1237015) (lf 16912449643) (lf 1237015) (lf 1237015)) (lf 101717107875993) (lf 1585320401457348688) (lf 3293509)) (node (lf 846764701413228692) (lf 1859779) (lf 68726792233005) (lf 3539315))) (node (node (node (lf 10134560903) (lf 14362001443) (lf 10134560903) (lf 10134560903)) (lf 10920688686960707141640) (lf 7449731087) (lf 1720444884831944766)) (node (node (lf 10035244958226898321416) (lf 15435874371) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 797232803100295312) (lf 999917328870719638) (lf 3227941)) (node (lf 100615582834823) (lf 16845873339) (lf 59930162274341) (lf 3178833)) (node (lf 10805813393) (lf 56630151028807) (lf 16040911023) (lf 3473791))) (node (node (node (lf 40133852209157) (lf 17046986878) (lf 40133852209157) (lf 40133852209157)) (lf 1925307) (lf 53331750395921) (lf 17249018081)) (node (node (lf 12013707411) (lf 15772221512) (lf 12013707411) (lf 12013707411)) (lf 1387137825643986964) (lf 68725718491165) (lf 3260715)) (node (lf 88520954929289) (lf 1135011022027194524) (lf 15504007367) (lf 3375457)) (node (lf 1368227) (lf 8486466157489772093634) (lf 2105553) (lf 15771762704)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 125906229502117) (lf 1925325) (lf 8389615707)) (node (node (lf 110512261177481) (lf 123157382692916) (lf 110512261177481) (lf 110512261177481)) (lf 4228259887) (lf 6107619411) (lf 3293453)) (node (node (lf 12147925139) (lf 15301697636) (lf 12147925139) (lf 12147925139)) (lf 105015777091735) (lf 15101321423) (lf 3277119)) (node (lf 14698373275) (lf 2621502) (lf 1925227) (lf 3244397))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (lf 100617059377319) (lf 14027432133) (lf 208915598884956)) (node (node (lf 918828892453707908) (lf 15772074038) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719377) (lf 1761367) (lf 3408153)) (node (node (lf 47830433718279) (lf 16913465468) (lf 47830433718279) (lf 47830433718279)) (lf 136901614280873) (lf 193520556802128) (lf 3408201)) (node (lf 12819112087) (lf 55530236715013) (lf 15906676941) (lf 3219847))) (node (node (node (lf 13355835527) (lf 15301640227) (lf 13355835527) (lf 13355835527)) (lf 1333091880732491784) (lf 14027448463) (lf 1153061709118423230)) (node (node (lf 6493974569610265067656) (lf 1925315) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3557187603) (lf 6376087579) (lf 3227943)) (node (lf 14429642899) (lf 9224227824150620029082) (lf 1603340847750348836) (lf 3408215)) (node (lf 15100813457) (lf 56630687948871) (lf 140203773452463) (lf 85771570872336))) (node (node (node (lf 40134926016521) (lf 13087604776) (lf 40134926016521) (lf 40134926016521)) (lf 3288702989) (lf 123709085573321) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447573) (lf 53332690034775) (lf 3211569)) (node (lf 6789122479188201341064) (lf 4228309039) (lf 1071983720075411622) (lf 3490145)) (node (lf 29140078370853) (lf 44535120453701) (lf 1007699) (lf 85772107743256)))) (node (node (node (node (lf 872488965) (lf 98966515908636) (lf 872488965) (lf 872488965)) (lf 8412526037914533249156) (lf 1925339) (lf 8255135803)) (node (node (lf 7379454317793767399556) (lf 15772057652) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 4228243471) (lf 1761491) (lf 3522833)) (node (node (lf 99516071190661) (lf 139653278580836) (lf 99516071190661) (lf 99516071190661)) (lf 855785096552530086) (lf 17114587355) (lf 3440961)) (node (lf 1279038238836817932) (lf 1597507) (lf 1007723) (lf 3244399))) (node (node (node (lf 13221798021) (lf 12080021539) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 1062963875027648652) (lf 1153060609606910140)) (node (node (lf 96216999387271) (lf 13422362691) (lf 96216999387271) (lf 96216999387271)) (lf 11215841098488869093392) (lf 1540282755446358038) (lf 3522841)) (node (lf 10256632912558071889926) (lf 1116994424628740264) (lf 140752589668512) (lf 3539273)) (node (lf 14966546583) (lf 15369576645) (lf 15906480301) (lf 3441021))) (node (node (node (lf 7305658333200028598407) (lf 1925155) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876591) (lf 16040845519) (lf 17249067261)) (node (node (lf 7674638256168252850312) (lf 16913031292) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550840499) (lf 14698569883) (lf 3408169)) (node (lf 14429905047) (lf 103915996946589) (lf 1062975421309026468) (lf 3539287)) (node (lf 123705863905425) (lf 118211393167559) (lf 2105583) (lf 100065222246416))) (node (node (node (lf 84122371432583) (lf 125355600674856) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 123709085573265) (lf 3293443)) (node (node (lf 29139004465171) (lf 15772336214) (lf 29139004465171) (lf 29139004465171)) (lf 846777897163571348) (lf 69825498701903) (lf 3473717)) (node (lf 828750302635278472) (lf 69823216672815) (lf 1892553) (lf 3391845)) (node (lf 55528894308389) (lf 12101424440460528091144) (lf 679987) (lf 98966247473176))))) (node (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 88255274378863047984037892) (lf 647245) (lf 1859795)) (node (node (lf 84122371432581) (lf 138549740404776) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 15101206733) (lf 3449251)) (node (node (lf 10182728842672787832836) (lf 126458870415456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 30239992635415) (lf 123710025195735) (lf 3424567)) (node (lf 1270064576834265106) (lf 12819292335) (lf 1876137) (lf 3359079))) (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 7315529805) (lf 17114816699)) (node (node (lf 95117487743109) (lf 13087719478) (lf 95117487743109) (lf 95117487743109)) (lf 11745419407) (lf 14698569875) (lf 3326229)) (node (node (lf 12147990677) (lf 139653412798566) (lf 12147990677) (lf 12147990677)) (lf 101717107974313) (lf 9371954918371161194702) (lf 3178821)) (node (lf 103914386186381) (lf 1614019) (lf 1941613) (lf 3359091))) (node (node (node (lf 4764803079) (lf 1597603) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 6375989319) (lf 69826438225983)) (node (node (lf 13892968591) (lf 15033983072) (lf 13892968591) (lf 13892968591)) (lf 11879686313) (lf 122060220809366) (lf 3490077)) (node (lf 10268893319) (lf 12819341499) (lf 8634112179769926238370) (lf 3293515)) (node (lf 999903581619536014) (lf 8412634141899923931268) (lf 13503584176538449985582) (lf 3383707))) (node (node (node (lf 40134925950983) (lf 16912449571) (lf 40134925950983) (lf 40134925950983)) (lf 1532079) (lf 53331750412305) (lf 17249050873)) (node (node (lf 1812127763) (lf 125357748158536) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 68725987057741) (lf 3162411)) (node (lf 153933305790484) (lf 1135011022429913260) (lf 1612349146651181094) (lf 3211615)) (node (lf 417827) (lf 127008023109831) (lf 2105581) (lf 125353990062096)))) (node (node (node (node (lf 1204359) (lf 10201423896) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 1695949) (lf 17181909176)) (node (node (lf 110511187370117) (lf 13087703092) (lf 110511187370117) (lf 110511187370117)) (lf 8707709976289488437388) (lf 14027399313) (lf 3547567)) (node (node (lf 10268876947) (lf 138553498501216) (lf 10268876947) (lf 10268876947)) (lf 1396146124410372118) (lf 140202833862871) (lf 3359035)) (node (lf 120407060603027) (lf 1144019321196298414) (lf 1646761) (lf 3506535))) (node (node (node (lf 9463472261) (lf 10469859356) (lf 9463472261) (lf 9463472261)) (lf 88858040197222780681601030) (lf 7315628109) (lf 68727732019293)) (node (node (lf 112711552868493) (lf 125356540198966) (lf 112711552868493) (lf 112711552868493)) (lf 8781505959783715618958) (lf 14094467220) (lf 3293463)) (node (node (lf 30238247673875) (lf 16913358972) (lf 30238247673875) (lf 30238247673875)) (lf 136901614297257) (lf 193520556818524) (lf 3342661)) (node (lf 846764701413179532) (lf 1613893) (lf 13429720636300764741676) (lf 3252619))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (lf 1333091880732508196) (lf 14027448519) (lf 1720444884026638398)) (node (node (lf 10035389090457605750796) (lf 15436636262) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1466419) (lf 1794139) (lf 3309861)) (node (lf 118207768879239) (lf 12819325083) (lf 1603340847750594628) (lf 3211601)) (node (lf 15100813469) (lf 56630687899719) (lf 17114718415) (lf 3506559))) (node (node (node (lf 40134925950981) (lf 98967321215016) (lf 40134925950981) (lf 40134925950981)) (lf 1053944579064430754) (lf 53331750363153) (lf 1157564759124410592)) (node (node (lf 14161191059) (lf 16644636744) (lf 14161191059) (lf 14161191059)) (lf 1387137825643986964) (lf 12839366271999406604316) (lf 3309867)) (node (lf 101715094462601) (lf 1564735) (lf 15504007335) (lf 3408225)) (node (lf 1466531) (lf 7896134315035445444742) (lf 2105521) (lf 16644177936)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 1794255) (lf 8389615675)) (node (node (lf 110512261243017) (lf 125356405981236) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 5839151123) (lf 3211535)) (node (node (lf 86321931657349) (lf 15772450916) (lf 86321931657349) (lf 86321931657349)) (lf 101717107859607) (lf 17114603743) (lf 3350935)) (node (lf 981886983818403986) (lf 21475344432) (lf 893035) (lf 3309933))) (node (node (node (lf 13221601413) (lf 139648446742556) (lf 13221601413) (lf 13221601413)) (lf 100616656707719) (lf 15906513101) (lf 1711436586065690716)) (node (node (lf 1171471) (lf 16644489270) (lf 1171471) (lf 1171471)) (lf 3288703017) (lf 52232641470487) (lf 3424537)) (node (node (lf 47832447000599) (lf 17047683198) (lf 47832447000599) (lf 47832447000599)) (lf 136901614280857) (lf 123710025113761) (lf 3424585)) (node (lf 14966595735) (lf 11953832472922519257092) (lf 15906676909) (lf 3375485))) (node (node (node (lf 11208417415) (lf 15302156388) (lf 11208417415) (lf 11208417415)) (lf 6789194545579406164104) (lf 14966972615) (lf 1153061708313116862)) (node (node (lf 7674566190327676371080) (lf 2031683) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959873587) (lf 104576584825608357357961242) (lf 3309863)) (node (lf 118209782145171) (lf 103916399665309) (lf 15906676901) (lf 3424599)) (node (lf 88521223381137) (lf 56630687883271) (lf 140203773255855) (lf 9663963152))) (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 14027448521) (lf 3227907)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 69825498701915) (lf 3375413)) (node (lf 720660063086346376) (lf 8523341879) (lf 1892581) (lf 3514795)) (node (lf 24741763391493) (lf 40136939708425) (lf 1007667) (lf 10200834072)))) (node (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 1053962173398220994) (lf 17114833147)) (node (node (lf 1155085) (lf 16644472884) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 1794259) (lf 3178773)) (node (node (lf 10268876933) (lf 15435915366) (lf 10268876933) (lf 10268876933)) (lf 855785096552530070) (lf 140202699579599) (lf 3473729)) (node (lf 1279072873654468628) (lf 565315) (lf 1941739) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 12080930868) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298439) (lf 1695823) (lf 140754468946108)) (node (node (lf 11745239183) (lf 13423370312) (lf 11745239183) (lf 11745239183)) (lf 97318524493969) (lf 1540278906820018198) (lf 3293467)) (node (lf 10256777027746147745798) (lf 1116994424628641944) (lf 1153045214564843680) (lf 3162443)) (node (lf 855771900466610318) (lf 13490495621) (lf 1957999) (lf 3473789))) (node (node (node (lf 1122313) (lf 1335403) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 14966972559) (lf 141304359002337)) (node (node (lf 7674638256168252833928) (lf 17046683715) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 1126021967331868826) (lf 3424553)) (node (lf 118209782145159) (lf 139100905971885) (lf 1892455) (lf 3359067)) (node (lf 1008894837687255184) (lf 113812943986823) (lf 1958097) (lf 9664225296))) (node (node (node (lf 92918464454791) (lf 126455112319016) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 14027448465) (lf 3318163)) (node (node (lf 15944596496389) (lf 16644751446) (lf 15944596496389) (lf 15944596496389)) (lf 828761849185206420) (lf 69825364451415) (lf 3506485)) (node (lf 828750302635262088) (lf 11732696719070832541742) (lf 1892521) (lf 3424613)) (node (lf 55528088969221) (lf 1477220814650114056) (lf 1666398938913718322) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ea49dc3cf0975 0x1dc249ec3d509f2 0x250635b893f8f62 0xb6c18f49438a5e) (w 0x48c1078302928b 0x2526309864c928f 0x1df24a5c5f50c99 0x1d4c260477d8f76)) (q (w 0x5a44a6c6b30d22 0x254628f84c4929f 0x1ccc4a9c7c70ea5 0xf3c1ff84c112ab) (w 0x15a42fd830e92af 0x1a2c346878d0e16 0x89c26087590eb6 0x1f1c381468b879e))) (q (q (w 0x1ee24adc6b312b3 0x257e3b7895d8f76 0x16a4273852f0c62 0x18c035800492c3) (w 0x2596301865092c7 0x12b42d9803b078d 0x127c310863b0956 0x12f44a986b292cf)) (q (w 0x19342fb830c92d3 0x1a343e5870b12d7 0x25b63ab875b0d0e 0x25be28a850b083d) (w 0x12b24b8c5fd0979 0x25d631d89738c06 0x131a4bbc61f0c75 0x1f1c3e249798296)))) (q (q (q (w 0x132a4bec7b712f7 0x12ba4bfc50d07ba 0xbaa4c0c129077e 0x26162fe89838202) (w 0x261e17182e1032d 0x5f24c4c65b12ed 0x15142b2498b83a6 0x263e3dd86c2931b)) (q (w 0x1b124c8c1210959 0x1c6a362c6fb0f62 0x1b0e36189938f76 0x18fa4cac7b50e81) (w 0x1f1c3b649978c3e 0x14cc4cdc7c51333 0x1a443d385fe933b 0xccc19b88848f4f))) (q (q (w 0x26861c6826e933f 0x131a37dc7b10df5 0x1d624d1c49d0a46 0xc8a4d2c78d0f4a) (w 0xe2c18f49a78716 0x1d4e4cc87529353 0x1ddc3ba49998976 0x1be24d5c7210eeb)) (q (w 0x26be1c889ad9326 0x131a4d8c3e10991 0x17d432449b38a22 0x26de34687ce936b) (w 0x227a4dcc3bb0955 0x267e4cf886f0672 0x26a24ddc61f0c79 0xf8c26549bd85b6))))) (q (q (q (q (w 0x19324e0c523137f 0x1f1c38c49c386ee 0x271e32f8996938b 0x4f24e4c7c70f6d) (w 0x256438c49cb8d52 0x273e0e581be939b 0x12ca4e8c1211039 0x72c0e049d38776)) (q (w 0x275e381830a93ab 0x21ba4ecc48b0a85 0x48444f49db8242 0x19fe33f86ae93bb) (w 0x228a357c68d0d8d 0x1dac3a346c78242 0x277e12f840d0dde 0x278608a82df05f9))) (q (q (w 0x624f1c1150031 0x1a0c37849e587c6 0x127425646f184be 0x27a64a584ba93cf) (w 0x18fa4f5c5fb0aa5 0x148c4bc49ed86c2 0x27be0e5817692f3 0x2742355c7af0d55)) (q (w 0x1a0c35849d18236 0x27c63dd86f88d63 0x236643288d90031 0x1bfa4f9c5b90c85) (w 0xf8c26449f58eee 0xe0e1c1826e93ef 0xe6a4e2c9c50f89 0xea44f249f9935a)))) (q (q (q (w 0x27ee0e9853c93cb 0x1e1a4fec1d902ed 0x28063bd89ff8f8e 0xc82501c6190c99) (w 0x188426f4a058c12 0x1bbe377825e940f 0x28260e985170a81 0x63e253818f09bd)) (q (w 0x68a253c94b0979 0xc844214a0b89d6 0xe52506c1ed03de 0x1c0c1874a0f939a) (w 0x1bec3de4a118d22 0x284e29188f28df7 0x18d250ac7b10f79 0x28661788a178df6))) (q (q (w 0x18d24f1c12913c5 0x28763098a1b89d6 0x131a50fc09302ed 0xcac3ff4a21893a) (w 0xcdc4454a238ffa 0xc2a511ca230662 0x1c641ca4a2586ee 0xddc507830a944f)) (q (w 0x264e4c987b89453 0x1eec36e4a2b872a 0x3dc0bd4a2d8df2 0x1b7c3d8871c945f) (w 0x149a519c39b1463 0x6fc22b8a3589b6 0x285c1744a37838e 0xec07480189473)))))) (q (q (q (q (q (w 0x136425584ad098e 0x26543cd4a3b893a 0xde451ec5c5081a 0x1f2c3ad89e8947f) (w 0x1c1c38586870d1a 0x1a1e1bb84fb0616 0x1f2c346c7b10ead 0x17f44e184bb0eaf)) (q (w 0x1a1e27d86870bee 0x1dc439bc7b10e6d 0x14cc520c40113d3 0x291630f86509487) (w 0x1c1e3e587b10e0d 0x1f4a523c64d0616 0x1ebc33b4a4980ea 0x9ba525c0050dd6))) (q (q (w 0x1ec436f4a4d86be 0xd661ac8a4c949f 0x18d2526c6050cb1 0x18d2528c6850f72) (w 0x295629a8a5392be 0x154252bc2d105d1 0xb6c17f4a598be6 0x297627d84ba94b7)) (q (w 0xc2a52fc18d09bd 0xd8c1374a6185a2 0x7f42a9435b86b6 0x29964cd864c94c7) (w 0x3d2340c6830d01 0xa0c137468385be 0x251417f82fd0702 0x1ddc3ad4a6785b6)))) (q (q (q (w 0x93a535c70b14d3 0xb841374a6d83fa 0x29c61bb8a6094df 0x18d2539c6210c15) (w 0x257c29a4a758c26 0x29e63db863494ef 0x14bc53dc9ab0729 0x26664cc852e94fb)) (q (w 0xe5253fca2b0c69 0x2a0617589ad935a 0x14ba529ca530a5d 0x189c1374a838ea6) (w 0x2a1e4c98632950b 0x29ac1874a898736 0x4dc16884c114d7 0x2a363bb873a9517))) (q (q (w 0x94c2008a8f8dc6 0x1af634786bc9523 0x12549c12d02d1 0x275a54ac6790cee) (w 0x1ad40b549d78d22 0x250e4a1816a952f 0x5a254cc18b0385 0x1dc1ff4a9b80e2)) (q (w 0x2a7e37887a2953b 0x2092550c42d0c61 0xc7a551c81b00ee 0x29be0f6823d14de) (w 0x1b7a552c2db05f5 0x1a3c37246df927e 0x1c36347870c8dcb 0x97a347c68f0e01))))) (q (q (q (q (w 0xcac52d47019496 0x292e4f48534927f 0xc2a375c6eb04bd 0x17cc2a74aa78bf6) (w 0x1d0e3a1840c9553 0xd5e1ae835704dd 0x24e2555c9930c71 0x297a556c6610cce)) (q (w 0x1ad2557c6250a3a 0x1cd2558c6f90f76 0x73406f4ab38efa 0x2ade3be86dc956b) (w 0x26255cc03905f9 0xa0c17e4abb8062 0x1ce63d28738957b 0x3c41724abf8d72))) (q (q (w 0xb9655f816a81e3 0x1f1451285f71385 0x1db434887038e06 0xcac55247c58a66) (w 0x2b0e38e83989583 0x2b1603b80730fb1 0x5ac563c9410a69 0x2b2e19589449593)) (q (w 0x2894566c5f70c99 0x256e4ad8168959f 0x19c633986710009 0x1b82339c71b0735) (w 0x2b4635c86e18f4a 0x2a12535ca6b097d 0x147432c4a858b4a 0x4cc0b44ad38c4a)))) (q (q (q (w 0x19dc4b1800515ab 0x1ec435b46778cf2 0x194a35bc71d0cf3 0xdcc54f49638c3e) (w 0x1924326829f0b8a 0x5ac55882ec953f 0x2b66036816a95af 0x289a56dc0f70959)) (q (w 0x1a461bb87030d22 0x5a2381c5fd097d 0x5a256ec39b0d6e 0xddc53f4adf80ee) (w 0xe2c32c4ae18c26 0x2b96081816a95c7 0x2982573c1fd04a1 0x17dc31a4ae9941e))) (q (q (w 0x1ee4576c2eb15d7 0x1dbc342c6850df2 0x1aec4fa82ea8df3 0x13043a985328f73) (w 0x2bbe55f816893eb 0x12ca578c2c901b5 0x1dc5734af3878a 0x21e427d888895eb)) (q (w 0x1284171860a95ef 0x13ec3098a5295f3 0x2bf60c480f495f7 0xe1432c4aff8226) (w 0x2b8433088a29603 0x1bfc5764b0389d6 0x26ac29a4aed8f82 0x2c1e04380d6960b))))))) (q (q (q (q (q (q (w 0x12b2584c7c70db5 0x6340d64b0b8942 0x26b64d682e8961b 0x2c3e1a983510c15) (w 0x1d9e20689950ecd 0x29458349958a0a 0x2c461a58366960f 0xe6a580c6271601)) (q (w 0xa0c1b54b138576 0xda4132836c962b 0xe644e6831086d3 0x2736288853a86db) (w 0x12ca58bc5111441 0x19b44884b19875e 0x26f619589bc9637 0xc7a58ec49d095d))) (q (q (w 0x154258fc3310292 0x1dc1294b218bf6 0x12fc2fc85649647 0x2c9e05f80dc964b) (w 0x1e2c3d887cb0c91 0x2cae3d887ca9653 0x1dfa4dbc9b71291 0x2cb63198a15942a)) (q (w 0x2b02597c50d0989 0x131255cc2db1572 0x1322598c4a30a0e 0x55c46c4b33893a) (w 0x1dc03887e0966b 0x2ce628b8654966f 0xbea4e4c9c90f0d 0x2cee13282dd0436)))) (q (q (q (w 0xc824e4c9c90ac9 0xffa59ec05900b6 0xa140d74b3f9566 0x17042e189de9683) (w 0x2d162fc85689687 0xffa4f1c3a913c5 0xc417f4b4792aa 0xbfa5a4c11d02fe)) (q (w 0x1ec43bf4b4b8242 0x18dc50a85508eff 0x23b231bc5ab03f2 0x2cac3c54b4d8b16) (w 0x223c44e896e9657 0x1e363d2878c92df 0x1e1a5a7c47b0a81 0xf242ba47879612))) (q (q (w 0x87c09683209613 0x1e063d2878096a3 0x12ca5a9c033095d 0xd1c58a4b558066) (w 0xbf258ac2ff05fa 0x2fc1574b578242 0x2d6e11e831c96b3 0xd525aec3c90ad1)) (q (w 0xebc2a943558316 0x2d862d9863c96bf 0x1cee3bb873b0801 0x125b1c121095d) (w 0x141c26546818d02 0x2d9e28784ca96cb 0x71a5b4c0750805 0x2ec06e4b6b817e))))) (q (q (q (q (w 0xe0e1c4838296db 0xbfa5b7c26706d5 0xaa418e4b71842e 0x187c1c4865316e7) (w 0x2514152832096eb 0x15142b34b7785b6 0x2af655e82fe96f3 0x2512391c7250e45)) (q (w 0x124406f49458706 0x2df601a81ae96f7 0x2dfe1e785450ad1 0x1fba533cb7714cd) (w 0x2dd41ac4b778576 0xef410d4b8185b6 0x1d6a5c1c2ff095e 0x15c18e475b936e))) (q (q (w 0x2e16595864e936f 0x5e23c5c7b10f15 0x184c32547b18292 0x19542e88a84970f) (w 0x5244d44b898cae 0x26845c44b8b85b6 0x2e36300855c9343 0xe1432a4b8f8c76)) (q (w 0x86a5c8ca8504de 0x2e4e0f58035050a 0x902122c1ed0489 0x1694315424183da) (w 0x17662d085d88c57 0xfc21f6c3a907d9 0xeb42a343f18752 0xfbe1d483ee8a8f)))) (q (q (q (w 0x90a1e3c3a7078d 0x7ac10d424383da 0x8660f582188437 0x3c210ec1eb0439) (w 0xca45c540f186a2 0x16c62cb85b09717 0x8ba2d7c5970b5d 0x794119422f83ca)) (q (w 0x8c60f282308467 0xee224dc3a30935 0xe841ed43b9873e 0xf661d083d887b7) (w 0x171a102c1e30409 0xe7c1db45c78b32 0x17162cc85c4876f 0x822103c1e3040d))) (q (q (w 0x56c4e0420983c6 0x2ae61958ab89383 0x183a583c1d7160d 0x9ac59d4b958cd2) (w 0x259e20d89669677 0x2d0a20dc41b1475 0x19f40024a3b8b32 0x19d633a80048cfb)) (q (w 0xb2002c67b0009 0x1b9c12f402d8d12 0x1a26374825e8cf7 0xd1212fc6ed04bd) (w 0x1c441a246e78e1e 0xd1638983448dd3 0x1032376c73f0819 0x1d14206470f8e82)))))) (q (q (q (q (q (w 0x1c4e3a3840c8e23 0x10ca206c7490819 0x1d4424d44338e96 0x135e3af84d68937) (w 0x17fa39fc7a90bfd 0x1eac2ff47418f5a 0x1b9e3e386e68bff 0x1ba226bc7c709ad)) (q (w 0x1eec21946e98f76 0x1cfe3dd873e8867 0xb234dc7a50d35 0x1ddc35d402d8f4a) (w 0x1b2639286c88d77 0xd1234ec7250d39 0x1ecc33d43458e4a 0x1bb63d986ec8cf7))) (q (q (w 0x1a2233ac7b50ce9 0x1ed438746898f6a 0x1a863d786a08e1f 0x1b52366c7af0d99) (w 0x1ebc39446d58f5e 0x1ca63d787308e4b 0x12395c79f0e55 0x1e7c12f40058f3e)) (q (w 0x1c463cf871084bf 0x1a6234ac76b0d29 0x1dac35246998ed6 0x1afe3b586be8d4b) (w 0x1da2396c76b0e59 0x1dac33e47318ed6 0x1c4e3b587128cfb 0x1b02368c7170da1)))) (q (q (q (w 0x1c5c36c46c18e2e 0x1a9e38b86a68db3 0x6238bc8d50031 0xe9c00c43ab8756) (w 0x1d164698018874f 0x621cec39d0031 0xeb400c43a98752 0x10462088018875b)) (q (w 0x623a3c8750031 0x22fc00c47499196 0x1d4646e80188e97 0x623afc8e10031) (w 0x229c00c47699186 0x1dde46780188ed7 0x623cfc8030031 0x223c00c47a5918e))) (q (q (w 0x6641180188f53 0x107a00bc017083d 0x3420f47ab908e 0x4e009841e801b) (w 0x1c5a20fc8610f55 0x7c42a3471790c2 0x3c60f780f08a8f 0xe723a2c85f0e89)) (q (w 0x7c41d6439d908a 0x1d1e41d8746875b 0x1d2a3a4c8570e91 0x21a43a8474b9096) (w 0x1d7e436875e8ea3 0x1daa3b4c84f0ed1 0x216c3bb476b9086 0x1e7e3fc879e8eef))))) (q (q (q (q (w 0x1ea23d2c8530f49 0x206400c47a9907e 0x1eae53783228033 0xba23d6c41312cd) (w 0xeaa3d7c1fd13d6 0x12b425984a1077e 0xb5416987008f67 0xbc417581fb0f6b)) (q (w 0x2af4018821a8f77 0x1df43d747c785fe 0x5c46c47af93e2 0x200e495800d0026) (w 0x20660a68145074d 0x208e0a6814511b1 0xc32423cb2105d1 0x21d63e888618e1a))) (q (q (w 0xbf2447c28b0c7d 0x18143138abd06d6 0x22fe1c1831e914f 0x230e087811f0e8d) (w 0x165c13b842d13bd 0x2262463c5510aa6 0x2a52465c891079e 0x12f4260849707a2)) (q (w 0x2842358432919f 0x10ce2d484ed0762 0x144c469c47b0a71 0x237625083a691ab) (w 0x1542470c4b31322 0xba24b3c6fd0f02 0xebc2584a6f93f2 0x2d0e09684c89643)))) (q (q (q (w 0xb745cbc03905f5 0x2e4c0d74b3b9676 0x100a5cdc3031733 0x8a43804a4b9496) (w 0x187c32a4b9d8446 0xb7459d82fc973f 0x2e860978a949677 0x612501c4f71405)) (q (w 0x180c264418581ce 0x2e9607f816a9747 0xd525d3c22716f1 0xc241294ba985ba) (w 0xb5c3804bab82d2 0x2eb6128830b03fe 0x2ebe0f281e3049d 0x188428d84a314bd))) (q (q (w 0x12940aa80f49763 0x446088818905be 0x2eae37286bd1755 0x2ece0a080050d59) (w 0x4cc3404bb58092 0x1ac0318680976f 0x266e4cd852e9773 0x1a0416b812f0619)) (q (w 0x7e411282210de2 0x2eee12a825303fe 0x4bc5dec2d90619 0x2efc5dc8bba977f) (w 0x2eee27b852e9773 0x94c183854b0e7d 0x200a183c16904aa 0x17f41864bc18a32)))))))) (q (q (q (q (q (q (q (w 0x3dc0f983009787 0x2f1e311863e978b 0x4cc5e4c0050d45 0x9545df80270212) (w 0x1c345d5816b02d2 0x2eea5d5c6e50d7a 0x10ec05a4bbb89c6 0x3e407f8bb49797)) (q (w 0x1af40b5816904a6 0xf41e34bb58dca 0x2f3e09384ac979b 0x148c2624bd1893a) (w 0x4bc07c816697a7 0x2f5e391839a97ab 0xe725ecc2270ad1 0x10325edc1150252))) (q (q (w 0x1b945dc4bdd9772 0x4b44b54bdf8e1a 0x2f8626284c909e6 0x2f8e24e8bcf1065) (w 0x12b24a8c3dd12a1 0x146c4014be58252 0x5742638be78a42 0x19f25f4c49d1372)) (q (w 0x8941874beb81f2 0x29404580de97db 0x2db60408b6c97df 0x12c25d0c1331741) (w 0x56c4df4bf181ee 0xefc08a88d9137f 0x2fce24e84ab095a 0x2f540b480ff176d)))) (q (q (q (w 0x25ec4b54bb782d6 0x1674319892c92d7 0xdc1e34bf58b2e 0x49c0d784b10876) (w 0x2fe62ce863097ef 0x2fee31a86151329 0x18d24fbc15b13ed 0x2db446c4bfd8c2e)) (q (w 0x13ac5f14bff97de 0x5540ad88d89803 0x2cd60af8b349807 0x301614a82970c95) (w 0xcfa603c0f702d5 0x3026181830105b6 0x18c0b4804904a1 0x1322605c6e50d7a))) (q (q (w 0x7cc1284c0d82ba 0x15560148554981f 0x11c43a6c6ed0e99 0xf861f084c49823) (w 0x304e1db86810e5d 0x2d6260ac39f0052 0x19745224b59870e 0x30661c58b9e982f)) (q (w 0x103260dc15d1441 0x166c2a846b18d62 0x307e2fd8568983b 0x2fe2610c1ff04a1) (w 0x78c1284bf98b2e 0x16ac31c4c2383ca 0x108c5548630984b 0x2f240844c278b52))))) (q (q (q (q (w 0x30a602585689793 0xa5e14b829316f1 0x111c615c44b0ac9 0x5a40718680985b) (w 0x30be12581ff02d6 0xc2a614c0491851 0x15142a74c3186de 0x15560ff85549867)) (q (w 0x13c261ac4650e85 0x1c4454a876301f2 0x5741924c378e86 0xc04302863e9873) (w 0x16742cc86489877 0xdcc30d864c987b 0x3106217854e987f 0x2c72621c5451851))) (q (q (w 0x169c31d4c45875e 0x312603b8400988f 0x13f429984450c91 0x30762cb8c1c9897) (w 0xe52626c5ab0c65 0x2aa43194c4f86e6 0x314629188ba9553 0x2f22629c4650801)) (q (w 0xf41d34c5581c6 0x316603b816a98af 0x5aa62dc46f0805 0x1af40318c0b178a) (w 0x2b560318ad4978b 0x18e262ec02704a1 0x172432c4c5f84ee 0x7fc035825498c3)))) (q (q (q (w 0x26c624e89b098c7 0x5a40b5804918a9 0x952632cbaf04a6 0x312a633c16b15a2) (w 0x49c2584c698be6 0x2e646044c6b893a 0x30261b7864c9733 0x171262bc1eb18ad)) (q (w 0x13f43264c6d8f3a 0x31c630d864a98df 0x31ce1af85bb1375 0x36a63acb3b04dd) (w 0x118263bc0c108fe 0x30423f85cb07ce 0x19744cb45cb8a42 0x4b410f832498f3))) (q (q (w 0x31f600b83a898f7 0x31fe38987970b5d 0x1032640c7a30b89 0x38c62a86811776) (w 0x32162e883589907 0x321e15982b70ddd 0x1da2644c65d18e5 0x23f400b800d0026)) (q (w 0x32360e687ee9917 0x27a629989e90805 0x1932647c723189d 0x23fa648c71912f6) (w 0x7345ff4c939802 0x13cc60d88fe97ff 0x14143988c86992b 0x1b241ca81a10686)))))) (q (q (q (q (q (w 0x10a431c87c30e46 0x141622184090b52 0xdfa398cc95116d 0x1dc549437f8e2a) (w 0x15f42b788ef064a 0xdbc24e860b0a8e 0x24ac52983950c22 0x1af439188b705b6)) (q (w 0x1cc447f852f0ef2 0x2ff44c98c4e8adf 0xe6451882528e2b 0x1b945da8c648e63) (w 0x292c3bc83b50d7a 0x15ba5dac0770a6a 0x3fc0cf456f9926 0x185435f867d030e))) (q (q (w 0x2f545fe8635190e 0x1af4364895d15aa 0xd125eac7790ede 0x1a243e1837105ae) (w 0x185426a874f0c6a 0x110c282899508e2 0x2f444198bd50a6a 0x23fc46b892910c6)) (q (w 0xd1615b82b30576 0x11c65e88bd51065 0x235c49488630a6a 0x1bac6108a9489ab) (w 0x5a41b8812f0612 0x1af4372839515aa 0x141631a87c30e46 0x110c23489950c2a)))) (q (q (q (w 0xadc1a2807709aa 0x235c49488630566 0x246447f856f1802 0x13565eb8778868b) (w 0x1df44ae8c2717f5 0x14d4221839b0e36 0x300446b892909aa 0x135429a474f91fe)) (q (w 0x8841ba873097f7 0x24641a2874e9843 0x24a44318470868b 0x1354600852f11ae) (w 0x23fc1a28c010a5e 0x155401643458ade 0x108c21481ff00d6 0x2efc56a8535152a))) (q (q (w 0x1c3435e877f0eea 0x1f0c3de87bf0f82 0x1bac4ef85a90c62 0x1032016c2b3056e) (w 0x293c3188bb90b52 0x1c6c38e895912ba 0x13dc01683990e32 0x1c541bb861309fa)) (q (w 0xb44cd89c2805b 0x15bc1a286131802 0x246446b892910c6 0x180432c402d91fe) (w 0x11c659a84c6868b 0xb7c08a8abd1705 0x57c26444d59302 0x454256455587c6))))) (q (q (q (q (w 0x120c1dd84048adf 0x132428c804d1006 0xf8c24e8951098a 0x31cc1c186548e2b) (w 0xe523a7c61f0cba 0x323c39e477f8e46 0xf24274840113be 0x12745e884cd1066)) (q (w 0xadc46b892910c6 0x1efe47780770566 0xf244cdc49d0999 0x1efc5eb873d0802) (w 0x13cc47780770a56 0x14d23dfc4f709fa 0x3dc6224a419482 0x19e439b816b07fe))) (q (q (w 0x277c1b983950e3a 0x13341e48a4108d2 0x235c4948863093a 0x2e0e15b82b300ee) (w 0x5ac12980491905 0x1c7433c8a4f02d2 0x1de41ff83b50736 0x2f5c1e484690e7a)) (q (w 0x12745c184cd176a 0x13f427b815d0f7e 0xb9c279874f126e 0x24ac494886310ca) (w 0x2464016893511ae 0x23fc45b88ef00ee 0x258c64289968e9f 0x219432e8c730706)))) (q (q (q (w 0x2e0e49a87bf9256 0x186c5dacc910729 0x30064ef83731773 0x3196192821f04a1) (w 0x3004641c4e317c5 0x2c72642c42508ca 0x1de41d786bd180e 0x3214603c53313d2)) (q (w 0xadc46b892910c6 0x1dc5c189370566 0x12461b4b8391de 0x5a40b58c6304a6) (w 0xe6c38e8679149e 0x24a44318c8300ee 0x1094232891911ae 0x2e0c5eb87790a66))) (q (q (w 0x30fc4ef4b8391de 0x152c2b48922986f 0x12c1ac83ff047a 0x2ecc10f8c0b178a) (w 0x218c432836f064a 0x22dc16d88d71256 0x5a40b580e3025a 0x3fc1ca80770d7a)) (q (w 0x1af40b589ff0e46 0x1dc439b8be300ee 0x2e0c29787790eda 0x24d447f88b70e9e) (w 0x152e4778919005a 0x18ea3a7c35918e9 0x146428f88030b72 0x31cc3a785d1148a))))))) (q (q (q (q (q (q (w 0x24ac432861f0cba 0x1c741ca474f926a 0x2ede5db8b838cf2 0xb925e2c4e9081a) (w 0x2f145f142e581ee 0x1dc46b892910c6 0x2f1627b84fd06ee 0x1af43a18bbf0ced)) (q (w 0x1de41da83b10e1a 0x19de03b85351496 0x1dc4318bb717c5 0x11a446b8929081a) (w 0x13f427b8bc50cee 0x246446b892910c6 0xacc6004bb786ee 0x24a44318c83056e))) (q (q (w 0x91c3a7893711ae 0x25645278bdc978b 0x1f4438c871d1406 0x11945e28bd70732) (w 0x24a44318c07084a 0xddc03b891911ae 0xcfc3a78937176e 0x29f41238161060a)) (q (w 0x1d3c49b8377176e 0x23bc2a58305067e 0xb447f824702c2 0x152e35b816a805b) (w 0x2fca3a7c6230c81 0xb424e89b917ce 0x2e145d3402d91fe 0x300c5f384ca970b)))) (q (q (q (w 0x25ae4ac896a976f 0x100a5e2c78704a5 0x12aa5eec6b90e72 0xed41ff4be38c06) (w 0x154c55b825097e7 0xf6c600c545044e 0x2b541ed4c0b87fe 0x1af44ff8ba70e52)) (q (w 0x1de43b686470e86 0x292c29a86770762 0x13dc27e80771482 0x256e4ad83108cef) (w 0x15145d384490ad1 0x12741f04c3f844e 0x11dc241880287c3 0x18ac1a68ab888ef))) (q (q (w 0x57c0ab841b0752 0x198426384c50c16 0xb6c307849d0cce 0x15ec2a3841b8656) (w 0x1dc476884b0907 0x18ac1a68b3a98e7 0x15ec2a3860b09b2 0x183c24e86670cc2)) (q (w 0xb6c1958c73069b 0x2cee03b88ed048e 0x1d2a515ca2b14e9 0x131402c856f17ca) (w 0x31ce03b849d098e 0x31d627184e91821 0x27fc4bd8b5d17c1 0x14bc3bc876d0e1a))))) (q (q (q (q (w 0x2e143e285c118ea 0x15ec4748545044e 0x91c24e8bcf1546 0x23ac45e837700e2) (w 0x13cc29188f300ee 0xb459d88a918e6 0x120a551c07711ce 0x120e16d832b069a)) (q (w 0x91c42588ed1152 0x120c2d1841a91db 0x2a9455c821a8837 0x152c1cc44838656) (w 0x2d7656882509677 0x9bc1ac85bb0c79 0x2834123841a970b 0xffa20dc32b02ba))) (q (q (w 0x4a439c84af075e 0xf240b483a90d72 0x131c262812d02b6 0x210c5f0c49d0ade) (w 0xb455188ed0836 0x1b84607893e8837 0x16942d1860a91db 0xcac16d849d069a)) (q (w 0x13ac529434d848e 0xf1a639c81f181f 0x31cc45c4c75801a 0x320e45c8613179e) (w 0xbd43b589f30025 0x199c30784ad0252 0x146c2908c511906 0x22d4279849d0ade)))) (q (q (q (w 0xd36016841b069a 0x89c474885b17c1 0x173c32b836f0622 0x1314330857b07e2) (w 0x5a4359895902b6 0x106e24e84c7025a 0x3146479886d17c1 0x312c2a9839f118d)) (q (w 0x17ec16b82210492 0x280c1cc81e70bee 0x31441bb830d0622 0x25ec4ac86b50efa) (w 0x19e43b8871d0d66 0x1274263812d02d2 0x215c5f088e698a3 0x1e4220dc41b18a2))) (q (q (w 0xe345c44be18e1a 0x29fa628c35d06ae 0x2a1c1ca4a7f89d6 0x13f427b8712950f) (w 0x2b5461782509907 0x2f7e35e86e517be 0x1d0a610c2b31841 0xc1a617c4fd09ee)) (q (w 0xb5c35e86e5190e 0x291c3e887c90bfa 0x11943a186191406 0x2e8433e8c2f0f8a) (w 0x4cc09783b50762 0x2eb2183c37712b6 0x2eac38686e5056e 0x19dc20184e90e7a)))))) (q (q (q (q (q (w 0x4cc0978c2108d2 0x19de183837712b6 0x2f7c0ff873d1815 0x30bc20687291742) (w 0x4cc27e84f70cee 0x19de183837712b6 0x1df42a981f91759 0x1f242fd870d0dca)) (q (w 0x1f163268a470fa2 0x19dc3e285f71451 0x256c0978133060e 0x1f42183cc2106ee) (w 0x106c01646778efe 0x1b6a20dc34d1546 0x2adc2a947c593ae 0x2eae24e84aa956f))) (q (q (w 0xf241ff4bad875e 0x56c35c84c90e72 0x3dc094841102d6 0x146c29084ad18ea) (w 0x284c291886d1266 0xddc24e8bab0ade 0x2a7417284ac8823 0x148c26488f30792)) (q (w 0x25ec56742e5893a 0x3dc4f34a1392b2 0x284c359816b159f 0x10444ad812d05ca) (w 0x2d0a509cbad09e6 0xebc2084b438792 0x2f943af44119756 0x12742b782e502b6)))) (q (q (q (w 0xb962918bab075e 0x193a5d6c57b11d1 0x1af42e28bdf8fa2 0x1ca4096879d02d2) (w 0xf6e1e483db0992 0xf6c54e877f0e79 0x2eb41d789e908ca 0x13cc016849d1756)) (q (w 0x1044110822505ca 0x2a72172ca13044e 0xb921edc7390792 0xb9620d834d1546) (w 0x15a21a6c9ab0a5d 0x10462a28227178a 0x26ea20dc15d1351 0x2b440b449bb8cb6))) (q (q (w 0x14d2551c2531427 0x13ac2974ad188da 0x16943288932975b 0x7bc0f582fa978b) (w 0x2f162d08bc49817 0x5ac4a0c9410a65 0x32461f584c8990b 0x6609381290031)) (q (w 0x31f61ee83e318f9 0x324e309837714fd 0xc3264ac2c301b5 0x260264bc71912b2) (w 0x2aac1cd4981893a 0x264e4c9839a9557 0x32661ee85210989 0x132426d83bb18f9))))) (q (q (q (q (w 0x55407a84af1442 0x260424e82df022a 0x326c4fb876a9937 0x210c45a849d1302) (w 0x6608a80189937 0x25ac5134c9d93ce 0x4b40aa875f06ee 0x327e26284c909e6)) (q (w 0x32863af8c930ea1 0x2604650811513cd 0x327624e89f7193a 0xea40f78a73083d) (w 0x32744dc856f075a 0x260464c89f7193e 0xddc4b543ad893a 0x29ce33c8ac292d7))) (q (q (w 0xeb22a3c5a30a8d 0x2b0e64d83ad8cc2 0x326e01682e50656 0x132450684d50751) (w 0x91c56189f702ba 0xb44c0849d1936 0x4542574ac385ca 0x327611387309937)) (q (w 0xb9401683ad1585 0x2b0e5cb82fc875b 0xb96016858b05c9 0x19225cbc4a50755) (w 0x2b40d74c9f8c26 0x308431b85049943 0x1de45ea8bd68a0b 0x119423489948c6f)))) (q (q (q (w 0x185431b852f0a6a 0x141603b84eb0a0a 0x25da31bc4e11329 0x4a44764bd58b72) (w 0x87c0b487690d72 0xc74096815902a6 0xb6c195838b1352 0xb417288e300ee)) (q (w 0xb0c05f80da91db 0x1f8c1ab81cd1843 0x17441c686529947 0x12cc1d78c00994b) (w 0x12b4304830103e6 0xc02653c12718a2 0x27a40f9846f1946 0xebc21d84351802))) (q (q (w 0x322c25686090966 0x329c27985250a3a 0x238c42788fd024e 0x22ac282882711ee) (w 0x2304426890111da 0x1984322807711f6 0x15ec47c854511c6 0x141617288f7005a)) (q (w 0x120e1958b810905 0xe144dd85db0ca5 0x187c6528b8506b2 0x198442788fd0a0a) (w 0x2d6a282c02d05ca 0xd5c17e48ed870e 0x1af454949bb824e 0x29d41b787c31596))))))))) (q (q (q (q (q (q (q (q (w 0x2a4e30984eb14fe 0xc740b4821f16b9 0x24fc1c3812d03e6 0x209c09389bb14ce) (w 0x1dc42788fd1526 0xb6c282890311c6 0xb417288ab0656 0x2d6e333860e9527)) (q (w 0x22ac1958a931202 0xc1a549c2e5005a 0x15ec47c8a93044e 0x2304426802d05ce) (w 0x23dc471807711f6 0xb9617285051206 0x2b02183c0bb01a9 0x2e04241863d050e))) (q (q (w 0xa1e195865b0c3e 0x120e5c986090601 0xb6172858b0059 0x30aa172c07318b5) (w 0x16a42a74505879a 0x10e41e3463d8762 0x2b0661685329527 0x1e5a5aec5c70ac9)) (q (w 0x8ac1854b818e5a 0x8b41874c2b86ea 0x1bbc375867d1742 0x11142208564985b) (w 0x171a560cac118b7 0xbc06d4ca38f36 0xae41cd4ca781ba 0x32ae28c84c49953)))) (q (q (q (w 0x15c62b8845907e1 0x86a656c7930b5d 0x1ab409e4caf877a 0x32ce23785329963) (w 0x36c06e802f0169 0x32d639f87c8805f 0x1d1a65bc6630c1d 0x18ea65cc143028e)) (q (w 0x16cc31d4cbb8cd6 0xcc3048b62997b 0x52c4d94cbf9692 0x330e1e78a429983) (w 0x5ea4afc95f0a61 0x12f2662c321009e 0x1d4c25e4cc78bea 0x6e419147538a5e))) (q (q (w 0x127426484c700b6 0x332e0a884c69993 0x29463098a510f91 0x294a666c4eb1292) (w 0x21c0bf4ccf8bea 0x54450284c899a3 0x335604283aa99a7 0x335e26483c91485)) (q (w 0x1324263845707e1 0x5f266dc4a519b3 0x337603e81d1028e 0x337e01e85590435) (w 0x33860bc804d02fd 0x338e52985f50ea5 0x18e2657c3bf195d 0x2af410d4a7794ee))))) (q (q (q (q (w 0x37a673c2ff19cb 0x127c2584ce98156 0x2d165a2893a99d7 0x5d2676c387163d) (w 0x2dca677c117010e 0x5643a34b73855a 0x32bc2594cf182a6 0x4a408a8746995f)) (q (w 0xb6c4db8aca99e7 0x33d61e784c0936f 0xc8a67bc0570485 0x29942974cf9843e) (w 0x4c409a868099f7 0x33f63a1840d119e 0x33fe26089a50ac9 0x1304680c9a50ad1))) (q (q (w 0xc7c18e812d043e 0x34161d784aa9a07 0x2c92657ccaf05fd 0x90a592c95313fe) (w 0x2cac3254d078542 0x342e0af8b329a13 0x6aa686c5450aa1 0x1d4a0dbc1b7037a)) (q (w 0x138427a8d0f892a 0x317e62f839a9a23 0x344e0f281e70615 0x1f7a68ac137097d) (w 0x12b268bc16900e6 0x21ca68cc4ab0076 0x346e19a816900ee 0xe7268ecbdb0959)))) (q (q (q (w 0x34642568d1f81d6 0xddc4b644dd89ba 0x196c46f8d2189f6 0xe841d18d15026e) (w 0x23345ec88729a47 0xe941d0857b0b1a 0x174432b4d258f1a 0x347e08f8d1e9a4f)) (q (w 0x14e2694c5651199 0xefc2594d2b8916 0x75429d4d2d824a 0x34c6248853e9a5f) (w 0x1e9c5134d338cd6 0x199446f861306ee 0xb441d283a30a72 0x34de06381c69a6b))) (q (q (w 0x31d269cc5c90ca1 0x12744bc4d3b878a 0xb443d38a7892f3 0x195a53cc3a50746) (w 0xe7269ec5cf0a26 0x11ec69fc017001a 0x28263328a089a83 0x298a6a1c46f1495)) (q (w 0x5ea6a2c3a5073e 0xe845ec4d47812e 0x121c6a04d49874a 0x85c16f839c9a83) (w 0x12c210bc30305fa 0x145469b4d4b878a 0x353628b86569a6f 0x353e2e785250cad)))))) (q (q (q (q (q (w 0x354607581250739 0x34a2430c8610eb9 0x258c3c685bf0baa 0xd6c68a838d0eb2) (w 0x35444f3863f1182 0xe8c46888450742 0x34a630f865b074a 0x196c0cb834b0c7d)) (q (w 0x34a66948d538c3e 0x4dc52e84fb12d9 0x34626aac3a30742 0x35544608d57893a) (w 0x34a446f8377073a 0x145421b8d3a9a53 0x14f42a187b30966 0xd2c0cb81cf1aa2))) (q (q (w 0x3464301863f0c76 0xe7446888450cd2 0x12fc3d787548f67 0xce4096888d10e6) (w 0xe840bf8177066e 0x23240e5839f0746 0x12cc46083c50066 0x355608f89e71a77)) (q (w 0x4b4439833902f5 0x25643be830d14c6 0xb441ca87190e36 0x315c4648301111a) (w 0xe941cf83c50066 0xddc259839d023e 0x65c6a9834b11be 0x34a4400811f1aaa)))) (q (q (q (w 0x1ece1ce87b3118a 0x2292694c61f1949 0x1ece46b84dd0f66 0x21ca6a9c66913d9) (w 0x48c10b8947075a 0x2314691860d1182 0x18141b089ed1aa6 0x85c4a38b9a875b)) (q (w 0xeb440083370396 0xd440cb83610246 0x137445287b301e2 0x1e12078c39d11ae) (w 0x115c26442178d1e 0x74450f4351898e 0x115e19b82fc875b 0x1b1617586c5033d))) (q (q (w 0x1ece07580f30959 0x1e9e3d386f705d5 0x9524a3c65b173d 0x1ecc0784a1f8dba) (w 0xb4408086c481e3 0x2e6e69287588f67 0x23041d083a31a2a 0x22345ed89e71a47)) (q (w 0x236c27581810f66 0x1f7a3d9c821118a 0x23c04388bd1a86 0x5da5edc39f00be) (w 0x198432a81bd0366 0x29e430988df17b6 0xd2c1a78457111a 0x182407983ab032e))))) (q (q (q (q (w 0x200468f84ad0c06 0x211441084eb0f66 0x34ea079c8c511b6 0x235c1ce8d51093a) (w 0x154a0d9cd51095a 0x12b20dec6fd0f02 0x137407880f31aa2 0x348a1a5c8d7114a)) (q (w 0x6cc400834b093a 0x137446b80f101e6 0x1df46a241b3914a 0x3cc0c481b28697) (w 0x3c446b84dd114a 0x6ce64b839481e7 0x115e46888451341 0x15923d9c2bb0731))) (q (q (w 0x23446a049a18b7e 0xd4c1a7865494f3 0x2f6e30989c286a7 0x34d2660c49d1981) (w 0x347e19b888d14f2 0x2f6a691c73907fd 0x145c46f8613196a 0xb441d283a309e6)) (q (w 0x32d619b888d1a3e 0x183a68fcb2b0ac9 0x3cc65a8d258cda 0x137446b80f111b6) (w 0x2a3454e40f1914a 0x21cc6a480f38f1e 0xe842c5858d117a 0x15ec46644dd873e)))) (q (q (q (w 0x192a26ec4dd196b 0x13744004d3586ee 0x3c645288d701e2 0x2304261c1370985) (w 0x2f6c3e5868d0a22 0x137646d83a30742 0x130e1d183a10985 0x17fa69dc5111181)) (q (w 0x184c1d283a305a2 0x35062c688728bff 0x12446a1c1d50a81 0xe8420882bb0fbe) (w 0x12742624d519192 0x131402c84c69aa7 0x35666a48cb49aab 0x1dc1ff873313fe))) (q (q (w 0x12744fb88bd1ab7 0x3c4452839f0742 0x160c2a34d5d9a82 0x12b408d8197161e) (w 0x355426484db07d6 0x3574400814f093a 0x3552587c0f1001e 0x1442644d5d893a)) (q (w 0x358602b84c89abf 0xba22ffc5ff1119 0x73c29e4d638d1e 0x359e27985389acb) (w 0xf1a6b4c5150a71 0x4a6b5c5b30b72 0x150c26d8451090e 0x1cc0b44d6d8a7a))))))) (q (q (q (q (q (q (w 0x345e0ea8d169adf 0x345c2a1846307f5 0x1d743ac86bd0e72 0xe8c1d081371a2a) (w 0x74c6b64d17873e 0x19b44688d171002 0x289268bc8c1118a 0x22f26b6c7910e1a)) (q (w 0x2c3c68b8d718b16 0x345268bc8a501e2 0x115a6b9c3a30742 0x35c06e83530502) (w 0x237c3ef80bb03a2 0x11bc02f84f31002 0x24ec6b98a5d08c6 0x2a3453483fb07fe))) (q (q (w 0xe8c1d08d490f1e 0xce43074457873e 0x21cc5cd8d731002 0x3c42c588bd08ae) (w 0x23344528b0f1182 0x2f6a078cd170af6 0x198446f845789f6 0x236c52e87571737)) (q (w 0xe84330866711be 0xb4417547578746 0x35d607b82ea9ae7 0x230468b875701e1) (w 0x26e2078c8a5161e 0xfa42664757893a 0x2c3e08d84ac87d3 0x180c6aa4d17893a)))) (q (q (q (w 0x26fe28889be9aef 0x29e2078c0f111ad 0x143c29c4a798026 0x34fe0098d3e9af3) (w 0x29e623d88d114f1 0x14ea69fc8d11a7d 0x189426f4d7b8a2a 0x142c69f4d7d8a12)) (q (w 0x18ea6c0c5151aff 0x10d421b84ab0c06 0x34fc24f8a06886f 0x19b429c4a07886e) (w 0x19b40e985429a7f 0x130c09b88609b07 0x237c1bb8d3b05a2 0x13cc45288010a2e))) (q (q (w 0x235c3368d830a72 0x22f468d860e90c3 0x59c07b84b30776 0x130c09b875d0d7a) (w 0x13cc69d8d831002 0x19a426e88de8987 0x200427984c30cc6 0x19b446b44c39b06)) (q (w 0x218444684c30a72 0xc32261c8d7114a 0x218616884dd86ee 0x22f268dc5171a85) (w 0x162c2c18d5100ee 0xcd419b88731002 0x35245008a629a77 0x160c2c688c910e6))))) (q (q (q (q (w 0xe7c6c08d3b111a 0x130c2bd88cd074a 0x235c30788a511ae 0x237a261c8d70cda) (w 0x127c6be8d1d0bfe 0xe7c1d083fd151a 0x118c03b80f1114a 0x128c6aa45ff8986)) (q (w 0x34544aa83fc9a3b 0x1dc2ff8d1d1182 0x22941cf83a30742 0x27ea2ffc4c308c6) (w 0xe7269dc8d70cda 0x34ec4004d43821e 0x130c24588bd0bfe 0x281a2ffc4c314f2))) (q (q (w 0x130c0788a79082e 0x235c2ff88db0cd2 0x3c42288d7e81e3 0x163446b40f18986) (w 0x3c4503c8730bff 0x183a078c4c3090e 0x254c25d44c3866e 0x34ee5eb873c94f3)) (q (w 0x2f7a6a4c9ff0ad1 0x26743274bdf8e1a 0x350e08f8d429aa3 0x1df453184c31119) (w 0xe944528d590f12 0x160c464858d10e6 0x52c5104d7d873e 0x2e6c27988c11aff)))) (q (q (q (w 0x198446d88df17b6 0x1e343e68d7d0cce 0x22942c688731ab2 0x1a1a078c0f1118a) (w 0x2b406f4b9b844e 0xe846ad4d598912 0x3c440088a5073e 0x3c66a0858b117a)) (q (w 0x235a452c65d1a51 0x91c2c940f181e2 0x356e1f884c49a53 0x2eaa6bec12113cd) (w 0xdbc19243bd877a 0x360e25184c69b03 0x28826c2c11f02f5 0xcc446b4d8782a2))) (q (q (w 0x33126c5c0f11b13 0x33240be4cc5829a 0x33260a68d0b00a2 0x18ea6c6c38b0649) (w 0x363e30f85b30cba 0x340a6c8c6610c1d 0x184c1b7873f059e 0x183c33388db1292)) (q (w 0x29743aa8a690f9e 0xe846c888df09f6 0x32d407883a50746 0x32d60788d8911ae) (w 0x13c26581b902f9 0xc640a88243167a 0x33246a14319854a 0x362c078849d095e)))))) (q (q (q (q (q (w 0x231265accb51182 0x3c41988cb51a4a 0x23246a28d40996b 0x340e32f89769993) (w 0x5e265accb511ad 0xec0bd4d4183a6 0x28bc1784d898066 0x1cd41ff868f00be)) (q (w 0x33243d788bd0f0a 0xe840fe88d70b16 0x281c6c58549073e 0xf42ff821a940f) (w 0xb6c0908b4b157a 0x32d40788a07111a 0x235a503cd8b0a92 0x281e50388c90b06))) (q (q (w 0x1f7a517c33116b5 0x2a341ff81d100ea 0x17fc4398d450f06 0x235c49f817f111a) (w 0xefc46488bd1b16 0x315c6a183c50066 0x281c0a681451032 0x3c41cf88450742)) (q (w 0x29346c64145996a 0x15a42b2821f0b7e 0x17fe1c28ba8829b 0xb0c1378a8506ae) (w 0xfac5cb48458592 0x1c02503c4cb098e 0x30ac187837101c6 0x134420647018616)))) (q (q (q (w 0xa6c1174a4d885e 0xbfa117c5650ad2 0x2e5e16d832b024e 0x1d3e137835b0e9d) (w 0x1a0e25081150d05 0x4a1a7c34f032d 0x258a5d4c4750902 0x25c41864cb58706)) (q (w 0x33264a98959026e 0xa2c6a1c34704dd 0xbaa6a2c63f0c76 0x128c65547b58f6a) (w 0x362e0a389ee9957 0x81a1a7c34f0381 0x19f4366813b17da 0x18e26c9c6ef0dd6))) (q (q (w 0x25744f882e904f2 0xddc27d84a69b2b 0x36660e881749b2f 0x366e42e81e114cd) (w 0xf3c5bf89a50981 0x3dc0968d9a9b3b 0x1b8c35d816b02d2 0x163441c807704a2)) (q (w 0x1b8e19581e303ca 0x1b8c6cdc58b1091 0x367e33b89488dc7 0xbf409086e30fed) (w 0x78442e838706b2 0x1fda0f0c32b05b6 0x78456586e30292 0x21765c1816683c3))))) (q (q (q (q (w 0x21426d0c32b0c1d 0x2cea6d1c60f0cda 0x15a259dc0710576 0x36960f481e5079e) (w 0x369e3718b8b0fed 0x154c24983af16c5 0x78c0f3877d0e7e 0xc645654da983d2)) (q (w 0x21341e4815119a6 0x36a43c48da50ad2 0x160c2c588551092 0xcac0f481e50b1a) (w 0x219c30986e30fee 0x369c435885903c2 0xc8a0f0c8630af6 0x2d7c2584319870e))) (q (q (w 0x2d7e2d385508dc7 0x5aa4dac9b50979 0x182417f4da780e2 0x36b65ca88629b57) (w 0x21ac6d7c51713f5 0x79436d8959144a 0x12442a14db183ce 0x1f5c6dac1dd1b67)) (q (w 0x19ac6d88baf0576 0x21046d683331072 0x162c43147d783c2 0x251c1b78d12975f) (w 0x79c512886b0a2e 0x94436d895910c6 0x7945d7884900ee 0x21043eb87f703c6)))) (q (q (q (w 0xcd45ca47d783c2 0x1f5e43187d71072 0x366a5d7c3350c1d 0x366e1288d1380ee) (w 0x4dc18787090dc2 0x20e40f181e703ca 0x36b60f08841175e 0x162c42c8da51091)) (q (w 0x130c3fb4db18af6 0xb26d6cdad1b6f 0xcdc3fb8db98b06 0x2ebc41c8dad0c1e) (w 0x258a3ebc7d710a2 0x1f5c4314baf8b92 0x1f5c33388628faf 0x21ac1e48b668faf))) (q (q (w 0xc3c5128569025a 0x79c0f2895913fe 0x1b6c6cd4b6783d2 0x7942bd885916ce) (w 0x20e40f0884103c6 0x2d9e19b87f7066a 0x2d9c42884b51b71 0xcd441c83370fee)) (q (w 0x1fda6cdcd9116cf 0x20e442a802d1b52 0x184c25a858d0b06 0x1c143eb886710d6) (w 0x21046cd886b144a 0x368c0f281e703c2 0x289443547d796ce 0x21040f381e5196e)))))))) (q (q (q (q (q (q (q (w 0x1e346d8486783c2 0x1f5c42688670e12 0x1b846898c2290cf 0x1fdc09b830f0e12) (w 0x219c19a83371072 0x78442081e703ca 0x36da3fbc7d7109a 0x21ac1878661026e)) (q (w 0xf3c3c886870e1a 0x7942bd88591b4a 0x21240f0884103ce 0x21343fb88510b16) (w 0x13ec32441e18fae 0x13ac29a46878c26 0x1fde2d786328faf 0x290a0f0c1e110c5))) (q (q (w 0x11bc29a484188de 0x135625084d4909b 0x2a2a428c3311729 0xba2433c4fb079e) (w 0x12c2435c70513e2 0x3dc58c4a8b8c06 0x308e04b817696cf 0x1cfa65bc4510a85)) (q (w 0x10942784d138c32 0x11042fa8a5c9b37 0xb841aa4da39896 0x154c1fb856886ab) (w 0x27fc370878104a2 0x78c0f286f70dfa 0x212442c82e903d2 0x160c2c5857b10aa)))) (q (q (q (w 0x78441e81e303ce 0x7842c6883883c3 0x78e2dd864283c3 0x20020f0c1e110c5) (w 0xcac4db4145828a 0x79e32e8bae83cb 0x29320f4c66511a9 0x187c45348018b2e)) (q (w 0x135600a84d49073 0x238241ec00f19b5 0x2af465748498242 0x26c003809c90ab) (w 0x276250856e8137 0x309a2b7c65b132d 0x2543f74859884a 0x15145314095910a))) (q (q (w 0x78407f8bea90c7 0x49c4b989ec914f 0x2cdc524880491ab 0x265e1688d6291c3) (w 0xa5c14f87c5049d 0x19f214bcba7044e 0xc3c0148c2901c6 0x1df44ac82ed0aa6)) (q (w 0xb4436e86db13e2 0x7f42a2830501e2 0xeda3e2c1e1044e 0x154401183f7085a) (w 0x9444cb87850aa6 0x15a4377872d0f8a 0xb4414b8545044e 0x7845d3859903fa))))) (q (q (q (q (w 0x187424c8740852f 0x1d0c39283b68933 0x304a3a0c42d0c3b 0x9dc14b87410932) (w 0x154c2a883f7085a 0xc1407889970f0a 0x93c5d38599187e 0x89c2b48251008e)) (q (w 0xbb21fbc1e10a8a 0x18c12844998406 0x199469847418452 0x265e2a3860a8f8b) (w 0x12fa4dbc4390c85 0xf3c4f6c4970262 0x6f60de82ec9493 0x1592526caa70acd))) (q (q (w 0x2ebe2a28aa7879e 0x190a5f5c61f0c15 0x12f2609c5bb06be 0xf3c25f4c278262) (w 0x2dfc5f0830e987f 0x7240e58196995f 0xb641874cdb838e 0x9cc10442d98272)) (q (w 0x334608e8cd08413 0x33960908ce51695 0x200a698c12d1b39 0x19626d2c5250a3a) (w 0x16fc1574da98baa 0x32de65b853c9b5b 0x14fa6d8c65b1489 0x325c1c94db7890e)))) (q (q (q (w 0xaac1448d42992f 0x70c4ea81ab035a 0xc2c024813e8557 0x13fc324413f861a) (w 0x14044ef49d58c32 0x30626a1c1e109fe 0x181c258465f8cbe 0x14cc212852e9b77)) (q (w 0x2a7e0f08a9e9b7b 0x1eea51dc1e11475 0x7845ce47bb83c2 0x231e0f088c6973b) (w 0x12338c1e10ce1 0x78433a400583c2 0x1a060f086808ceb 0x19f254ac1e11529))) (q (q (w 0x784377467d83c2 0x1bc60f086f08ddf 0x19ea375c1e10dd5 0x784344467b83c2) (w 0x97e0f0825e8d13 0x2eca467c1e1119d 0x78461b4bb383c2 0x277e0f089de986f)) (q (w 0x3052643c1e1190d 0x7845e44c1583c2 0x31560f08c549793 0x30b25d0c1e11741) (w 0x78467e4c2d83c2 0x1c060f0870099fb 0x364a3dac1e10f69 0x11944ef41e183c2)))))) (q (q (q (q (q (w 0x42c08b88d89b27 0x36fe38887628217 0x19f43774d9b9b36 0x171454a879c9b83) (w 0x24ec52e844907a2 0x304415c89de8f3b 0x23dc0fe88789b87 0x23c423787f09b8b)) (q (w 0x154421685b09b8f 0x37260fe854510c6 0x1e603c86710d25 0x372e103867d0d9d) (w 0x5c00680130f49 0x1a042064dcd9216 0xe6c1b88c869b9f 0x55c2634dd1872a))) (q (q (w 0x7f417644a5894a 0x3756302863a9ba7 0xa2e146828b035d 0x13ba146cb3f0a9d) (w 0x132a3b0c6ed0ec2 0x9c6e54b3f87e2 0x272a6e5c2e905d6 0x99c1b249cb8cea)) (q (w 0x97c1bf4dd784c2 0x13e427a874284bf 0x4741948b7086ff 0x2dc61c18658823b) (w 0x37661df811f0965 0x2c226edc1290961 0x4dc1864b09843e 0x7f412a4ddd85a2)))) (q (q (q (w 0x5f4074817e9bbf 0x378e1138a609bc3 0x379609c813b1b9d 0x37840be814f0e2d) (w 0x357424e8d5a8e2f 0x379e2fd8aa69bc3 0x1c5e0bf811f0e2d 0x7f436e89f114ad)) (q (w 0xc7467b831e9bd3 0x22d40ae832299ef 0x37a66f4824e9bd7 0x3452516ca2d04a9) (w 0x1cfa6f6c30f0bfa 0x4e425e4def892e 0x37ce03a82529be3 0x3c02c805519b5))) (q (q (w 0x37d60a8817c99b7 0xee01d80eb0751 0x3ae27d8d210981 0x37de16d83291695) (w 0x37e616d832919c9 0x8126fdc57b1255 0x252c49d4205804e 0xdaa6fec95312f6)) (q (w 0x46617d82ff0232 0xbee11381fd1bd1 0x37a616982d51739 0x330a6ffc0770e61) (w 0xf3c5a24e0189f6 0x2d1429188fc968b 0x248427988b5044e 0xe2c4ff89531bf6))))) (q (q (q (q (w 0xdbc15883990e32 0x16842d286530ca2 0x380c5a6892a9c07 0x220c2c6892a9c07) (w 0x2ce2701c5ef1c06 0xdbc6a64e058716 0x307e60f830a9c0f 0x952704c5170ca1)) (q (w 0x382e0fe8a339466 0xcac408889d00ee 0x220c30782b10662 0x160c48b8b4d0bde) (w 0x227426188109c1b 0x89c1bb82fb1bfe 0x24841588e0d116a 0x2d342f788831bf6))) (q (q (w 0x380c4998583122e 0xddc6f542fb8b1a 0x1dc12a4deb86de 0xbee17d892a9bf7) (w 0x90c120805b1a15 0x358602d8d608483 0x2d164a989ff1689 0x183a6ffc05b07e1)) (q (w 0x283c6ee4e038662 0x16842d28e089c1b 0x25c443a864e9c13 0x13ec09b83771a42) (w 0x38464a98c3e9c1f 0x384e117867d0dad 0x3ac4b88563148d 0xddc70784fb1a42)))) (q (q (q (w 0x138451d4e0f826e 0x385e30484ac9c2b 0x2a9a39dc73b0f1d 0x1a343c5893b0bf2) (w 0x386627d86870f96 0x386e2a78ab307f5 0x2a7270ec58d1105 0x7fc1da85531566)) (q (w 0x294c2708743152a 0x253c4b081350262 0x1656468859500ee 0x12cc1e381491b11) (w 0x105427588310236 0x22d42ca88110b16 0x13ec70c85c11736 0x19844998613079e))) (q (q (w 0x19b44858667125e 0x15ec49085450c1e 0x38745a68583122e 0x19b448584fb14a6) (w 0x24bc33089330c26 0x26b220ac60f0cce 0x9043058deb059e 0xb444e81fd093a)) (q (w 0x91c2d182690b4a 0x1984499857b1c3a 0x245c307866d1216 0x165620a88fd0b06) (w 0xfc459e838f19b5 0x52c26384cb0c12 0x1064136826909e6 0xc8c45a426d883a))))))) (q (q (q (q (q (q (w 0x15a438b82270372 0x1e2c1e483f100a2 0x19340a587cb0992 0x12741208de11bd6) (w 0x23f42ca881104da 0x24cc4978613082a 0x151430786610cce 0x160c2c58921122e)) (q (w 0x91c20c82690af6 0xd341cd42699c3a 0xd360fe8a6e84db 0x38221c7c54b0735) (w 0x25c443a44158cc6 0x4dc20ecbdb12da 0x29ec29944cb86ee 0xdbc5e284f30b2b))) (q (q (w 0xbec2cf85f108c6 0x9a430689330ca6 0x242a2d1c5a10b4a 0x105649985a3082a) (w 0x7f4168886b1bc5 0x16960fe82e88b47 0x378424e84f319ad 0x23f4016833b02ba)) (q (w 0x118c2c584191c02 0x9a430685a10be2 0x204403b82fb0b3e 0x220c2bd89210b06) (w 0x106620a8b4d0b1a 0x227238bc3771939 0x1c5c45a832b1c16 0x242c24887ed0576)))) (q (q (q (w 0x248448b80770832 0x15ec2c185f11106 0x167c2d08b4d0b1a 0x1054134860d05f6) (w 0x1541f842fb9022 0x378c0fe886a8833 0x15ec2c18921122e 0x10541bb83391106)) (q (w 0x22d419b889d05a2 0x9a613482fb0662 0x280a17dc0fb1859 0x3ec6e7441586de) (w 0x168616982e88b3f 0x19223f6c2d70615 0x3152408c4fd0b82 0x13fc25d48318052))) (q (q (w 0x1e4a435c3cf092a 0x2e742b448758cf6 0x227633e8c869107 0x22d60fc82b704a9) (w 0x2bfa239c74d08e5 0x1d3625082e302a6 0x11a4201842b0a69 0xec4620853491a3)) (q (w 0x19d437a48fd88d2 0x242e15e806d00ca 0x100a48bc37318e1 0x89454a440380ee) (w 0x125c54a49218dd6 0x4c409a8680925f 0x25b630b86329267 0x2a5257fc15d162d))))) (q (q (q (q (w 0xec41fd4b1787a2 0x11c0228dec969b 0xdcc3774047826e 0x9a44954bc586f2) (w 0x24ae03e8d8a84d3 0x159a3e3c7c702e9 0x89c5a245678be6 0x31c621386389883)) (q (w 0x2a52568c4e715a1 0xdc43754c9d8276 0x19c434f810699af 0x298412482e88d3f) (w 0x1c8c386868f0726 0x4fc00286ac99b7 0x4fe28b865e800b 0x12fa32fc13b0d01))) (q (q (w 0x1ab6499868107ae 0x140425d8449193d 0x1f1628b87c49b13 0x145c1c586650cad) (w 0xa4c1194deb8b92 0x1fda6f6c25104aa 0x94a3c9c7930c2e 0xbc2104c2510412)) (q (w 0x80417847f783fa 0x382604287509c03 0x95262ec01f18b9 0x37b270ec01f004e) (w 0x7d417846d38da6 0x388613b82549c3f 0x8ca711c0bb00b9 0xf2c1e7840d0db2)))) (q (q (q (w 0x2e614e80b88467 0x2ef214ec2270ad5 0x89c1ec46d98272 0x9be134826e87b3) (w 0x299a3d5c2690f55 0x9a41ad4a6784d2 0xd5e134835686b7 0xd621c1c2690705)) (q (w 0x9a45c8435984d2 0x251613489449723 0x3245fc269117d 0x9a4009400d84d2) (w 0x5e13480168027 0x31425c2c2691709 0x9a463a4bbd84d2 0x26ee13489ba98a3))) (q (q (w 0x31f2143c269050d 0x9a46a24c7584d2 0x32d61348cb498fb 0x2ea2422c2691089) (w 0x9a43a74ba984d2 0xaae13482aa8e9f 0x272a134c26916e1 0x1d425b8c14501c6)) (q (w 0x33e41284d458286 0x389e00687a89c4b 0x1bba714c1590645 0x5c3b54e2b86ea) (w 0x17345ac4e2d801a 0x1d42717c23d0586 0x2ea40068e31802e 0x1dda240c48108ea)))))) (q (q (q (q (q (w 0x2ea600680170026 0x389e00b80131c4d 0x1952719c0430801 0x5241c589a90c0a) (w 0x3400b87469c6b 0x38e66528b909c6f 0x38e271dc38d1a4d 0x9ba71ec61f1912)) (q (w 0xd3c0e34e3f871a 0x8ba1a7c147018a 0x17dc174422f9852 0x340098e309c83) (w 0x390672086349c63 0xbfa71ec65d1c79 0x154a721c1ef03d6 0xe346d44e458a8a))) (q (q (w 0x72c0e887d49b53 0x391e0e5881a8fab 0x6ec1ad82bf01a9 0x6ee05281ab035e) (w 0x5a2724c0bf01a9 0x62c1374e4b80c2 0x6bc0d680ab1c9b 0x1b2c1034e4f86b6)) (q (w 0xe1c1c0826e9ca3 0x395610082e89ca7 0x38b271bc0131c6d 0xa641184e2d8026) (w 0x1e92118c2d90db2 0xba214cc15302b2 0x2a641374e5784f2 0x30141c94e599ca6)))) (q (q (q (w 0xf3c5a384ba980b 0x35060a48d40968f 0x396e0ac815311b1 0x397661f89a516fd) (w 0x25124d2c9a5187d 0xb5c6a149459046 0x50c0a388d89cbf 0x9bc54285fe9cc3)) (q (w 0x34566808d148bff 0x36ca731c13702cd 0x14544014e658cd6 0x32f63358cbc9ccf) (w 0x262a734c1430ed5 0x2d1a4c5c083028e 0x2a541bf4b4789e6 0x19f43cb85b09cd7))) (q (q (w 0x39be2d58d429cdb 0x1962539ca7302d1 0x2f740b445d78bae 0x39c639c840097bb) (w 0x1c343c68de70619 0x16fc61f875d0eb2 0x379e4a38db106de 0x3512602c3791809)) (q (w 0xf5467f4d45828e 0x51c7344e738a02 0x39d655881669cd3 0xea25bccd0916f1) (w 0x12e42b44b3d967a 0x21d643a85ae8973 0x200a54cc3851531 0x25f422b4d0988f6))))) (q (q (q (q (w 0xe1c192497d94ea 0x39e624385429cef 0x359273dc54b0729 0x6340d54e7d8a2e) (w 0x3a061c58b1e9cff 0x3a0e1eb83d51b9d 0x372742c02107fd 0x344c3e44e878182)) (q (w 0x8b41eb8a6a9a27 0xdc41ba8dc09d13 0x38ae1b88e2a9b83 0x17562ea838d12c5) (w 0x13cc27d8c19126d 0x39a408b81ba9d17 0x241a0ddc0911086 0x38b2428c8b110a2))) (q (q (w 0x18fa716c51d0a4a 0x73406a4e8d86b6 0x3a464ff83f69d1f 0x952744c13b1d11) (w 0x1541f746df8dbe 0x2da62378b6887df 0x3a4e2bd85831225 0x3a4274ac583115d)) (q (w 0x15443c2877b0dca 0x3a46168854503fa 0x187c329845d173d 0x3a5e1548322973f) (w 0x22423ddce1f0f75 0x30c1374e998b16 0x21604288d89d37 0x71c0df850b130d)))) (q (q (q (w 0x34009874a9d3b 0x2ac41784e9f802e 0x3a8e2dd826e9d43 0x23ba752c38504dd) (w 0x2c9a753c57b0afa 0x23c0424b278586 0x3aa656682ec810b 0xd6c1b185d11969)) (q (w 0x3aae4e28acc86c7 0x32d2756cda51831 0x394c67c45db8bb6 0x16ec2ed424f849e) (w 0xb5416988828bb7 0x19241b98a3a9107 0x25ec6044cb58c9a 0x38fe1c28e3e9813))) (q (q (w 0x2032757c3cf1735 0x394c0e3485190a2 0x169c4b382e89d63 0x1eae72987aa92cf) (w 0x5f2759c4670a65 0x3ad6198817d8292 0x1ec275bc07118cd 0x18c0b447b18662)) (q (w 0x3aee03b8c849d73 0x2ea275ec5d506b5 0x3af431f4ba98a3a 0x3afe16989de9d7b) (w 0xe3a760c23d1ced 0x7d4174438f80ee 0x3aae7558a809d87 0x2f2a762c07d11b1)))))))))) (q (q (q (q (q (q (w 0xb6c08e4bcb806e 0x39a60a48e68823b 0x27323e2c1d50f89 0x5144e549cd839e) (w 0x17fe1ab85fe9397 0x176a1b1c65d06c5 0x390c53345db8bce 0xd3e007834e8bcf)) (q (w 0xaaa721c3a11d05 0xc11842ab8396 0xfde0fe83f68463 0x6ea119c3d10465) (w 0x30f454f41bb839a 0x3a0e70b82fc953f 0xd3a763c361024e 0xe84119434f882e))) (q (q (w 0x6ee0a481ba8467 0x196c5ba838b19ed 0x183a5bac2db0656 0x38b471c4cf7955a) (w 0xe161c28b849c5b 0x3a8a5c2c2db163d 0xd6c31f86430c46 0x3b26039816a9d47)) (q (w 0xfda765c57b1131 0x396a766c9ff0dc2 0x18141924ecf814a 0x399e2858e669da3) (w 0x2212769ce3b1d45 0x2dac72c4c5998b2 0x2f842b44b6b9ca6 0x16c63cc85b09dab)))) (q (q (q (w 0x79a76bc5171c79 0x197430f85d5070a 0x175650886b2870b 0x70a508c04111b1) (w 0x27c47544ed9831a 0x3aa638c871b12f6 0x29aa755ceab0729 0x345609b8d150bf6)) (q (w 0x1b72539c07114e5 0x2a6c6464edb8f5e 0x12f43ae86bd035e 0x174420f8b90991b) (w 0x2e4632d8a450b9e 0x15be45283590add 0xe36292838d0bad 0xb6c08e8abd1289))) (q (q (w 0x5da2ebc8650652 0x11f429f4945810e 0xb6c0a487c688fb 0x121c73347c78652) (w 0x74c2a18edd8a7a 0x73c733853e9dbf 0x1c343c68c1e8a7f 0x5a260fc75d0eb2)) (q (w 0x25644a98679008e 0x30aa023c7190e3a 0x2f7e1bb85c317be 0x1d7a23ac4751af5) (w 0x210c1c24d7b82b2 0xd645e3826e870b 0x3b864f882f0978f 0x7f4750cea102d5))))) (q (q (q (q (w 0x28fa772c0771dc7 0x30f44a586491896 0x17d43bc87d11b7a 0x7f47704a3f8746) (w 0x221448c86b51dc3 0xb0c5ac4c5998b2 0x1dc0fe8ad69dcf 0x3ba6335890c95af)) (q (w 0x15ec7538c59113d 0x31642bd881298b3 0x25a64b4816698b3 0xbb2754cea90731) (w 0xbb616a81311cea 0x19f45e289f91c3d 0x18c27d82ed1d52 0x4c44b449f980d6))) (q (q (w 0x128457e4969892e 0x25364a6816695fb 0x380417882030f69 0x3aa65e28eaa9ceb) (w 0xe52775c1fd18cd 0x15dc62c4eed978a 0x3bbe0898b0a98b3 0xf940ac80811c45)) (q (w 0xe425943e5847e 0x187c44789769de3 0xd6c2dd8640911f 0x7b419049778f56) (w 0x368c2994ef383de 0xe841d18a5c9b47 0x1eae77987aa9deb 0x145477bc0c1038d)))) (q (q (q (w 0x261e4c381be9df3 0x3040e3845101b9 0x3bf624a8a3e9df7 0x3162151c2a304dd) (w 0x3bf425e4c598afe 0x25c41754efd89f6 0x1ad435989f112a6 0x26e44014eff82ce)) (q (w 0x152a780c6030c42 0x1ae22a5c39500be 0xed44f54e719ce2 0x3c0e101849913d7) (w 0x154a21ac435078d 0x180c65d4f058046 0xe62783c5b91372 0xb4c1754f09856a))) (q (q (w 0x3c3608987a89e17 0xe6a787c11311b1 0x35ca788c2f104e6 0x3c4e73186b513e2) (w 0x11441578e4d0389 0x1a3c6e9445388a6 0x34ce0ea8d329c9b 0x952423c1fd108d)) (q (w 0x5c1d34f158576 0xf141e0841f0026 0x5c1d584b09e2f 0x107c009800d18a2) (w 0x7b411e8ea298a3 0x3a8c70b88ec83db 0xd0445b88651066 0x316408080f70afe)))))) (q (q (q (q (q (w 0xe841d184ba9e33 0x233c2248c6c9e37 0x253a467c4c1136a 0x37b2636c06507a2) (w 0x3ba478c4f1d83fa 0x280c1bc879c9dd3 0x119467e849513aa 0x396c01b8c8c8f3b)) (q (w 0x23b44bb835b025a 0x180c304849310ca 0x20cc44284b3095a 0x22dc27d810101ee) (w 0x13ec3ce49778afe 0x15fc1a089768f3b 0x1b4a4bbcc591dd2 0x2c644f446d38cea))) (q (q (w 0x33f609a8eb8991b 0x252a75cc13518d9 0x233c4da84bd053e 0x25de4bb889e919f) (w 0x18844dac49f14bd 0x3c66684853e9dd3 0x22142bb85a51231 0x218438289f10afe)) (q (w 0x25dc44f813705a2 0x7f40fa81e092ef 0x3c7e509825483c3 0x1dd4468879d0a65) (w 0x3c8627d8c3d151a 0x129a4bbc57b12ed 0xddc4308d210e0e 0x25ec46744a789f6)))) (q (q (q (w 0xebc54e470792a6 0x3c8e3598168919f 0xdcc6434f258e0e 0x3c5a793c39b072a) (w 0xb440f04f29893e 0x3af20f0c30501e2 0xd8c4f94ebd8c3e 0x20cc32e8ebc93e7)) (q (w 0x4044bb8865126e 0x5a262cc57b18b2 0x14946d849419282 0x79c6528c7c9b63) (w 0x228c30f883f0cba 0x12f24bbc97718b2 0x51434f4c59892a 0x329624b8df08d3f))) (q (q (w 0x30d26f8c1cd1c9d 0x30d66de85331776 0x12f24bbc9771025 0x393e34f8b71092e) (w 0x3a724bbc57b12ed 0x2ec06b4e9d8176 0x2fb609d8bec9d7b 0x3cae1d583a70955)) (q (w 0x4c0068017083e 0x32dc3d684871e5b 0x3cbe33589d90a86 0x3cce4bb8f3183a6) (w 0x3b843d780f71641 0x1ebc5b382f09643 0x32063788c8096cf 0x243279ac1050cf9))))) (q (q (w 0xf1c2554f339e66 0x3cce2bd8f329e6f 0x16924d7c9af0b49 0xb5460a4f3985a2) (w 0x127c2554f3b85e2 0x3cfe26f88029e7b 0x1ee608087b902cd 0x1eea7a0c2d1026e)) (w 0x1dc0b586b513e2 0xf438202 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,51509329287318229683920247373133037572),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,99515802632220),(22,8412530502476195242009),(23,515044718053547161499015979150),(29,7342691439533838475398),(35,11843201538727361036295),(60,178283314408939000453610389508),(66,1117003218775326857),(74,1117003217700716560),(77,900812294652559497),(78,1482899),(92,1216014784571498502),(117,4685909891719534927894),(120,1491011),(121,13245091046183726817305),(133,1116979029519540358),(136,118209647976595),(140,623978001639660807331530440857),(142,1031424932129742981),(159,140204712927415),(162,548888),(166,7261734054629727131314445433454662),(190,828762947488784520),(194,1270064574820999191),(199,1126021967331434643),(217,34088551858198),(219,1004389038701052044),(221,76470793797271473399930934),(222,30528992813381748808515604),(240,421967749017621098016838501415330152333316),(241,140754468438189),(242,1121500773102297223),(243,140204712976574),(244,17114603727),(246,9445872503450890461341),(258,10773132750418941878293),(259,10773348923201055662084),(260,732948758531360015135107252228),(267,2924853),(268,810742502202318980),(269,1026915284316102788),(270,1026919682362613892),(279,886453927976544622506294968343),(280,93702598165064096694992915),(281,2150158273491089243907087965470759),(288,1035946123473518759),(289,1035923583082487942),(290,1035927981128999046),(295,6004048859930054122425796314603556),(303,38085074311363111413989420),(308,77078245444448234050519202),(310,53332622934064),(311,102266259734690),(323,631425893781140035533712720034),(325,1067448230181314708),(326,32644723813290777401393160),(331,886396201694690895436865437737),(332,1008906931979452512),(334,13208364209364596613161),(337,860289795288826018),(341,67101360440841615252308116),(364,1396163716931960851),(370,12101501001654058819601),(374,3209972179398599802899),(381,28317776302989068642130713966038496449290116964356),(387,6493974569610130817159),(396,828762948495523990),(418,1148548762098712766),(421,1878056574447427625),(422,454892702778392617),(423,8191286701821307068551),(424,118211594543254),(425,1153061707239088283),(426,9224227824150620070045),(427,851279847053607069),(428,1139514621721690274),(429,1139514621251829917),(433,9408978992213727133853),(436,138551150149788),(438,279253416688271382),(447,119687567288493311217205314),(449,1148522920622260386),(450,9408979015303404363830),(454,140204511453359),(455,328789163828781076),(462,80273342496835),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,905307647808536721),(475,1459208065542299652),(476,1459221259950268420),(478,15369691337),(483,1026932878649892996),(492,807160482324201356930176049158),(493,15680628719115703754777),(496,127008492937417),(498,1040442027123286151),(500,8191322758109539254407),(502,1035945575865450695),(503,963883583378350223),(504,1035941177416278150),(507,7261835529744121302002566739337220),(513,12101424440460393652249),(518,15053020595190753755202),(520,31133566412661804285370376),(522,1720480069539602523),(524,1035941177416278159),(525,1148536114828992690),(526,38388006882169101574660118),(527,119860593524899),(537,126035128835749417312296977),(538,1026935627428962436),(539,140754468610253),(553,34730280319139297086324912641604296846),(555,14093884498192760496183),(568,9150584977888808198276),(569,262472305868950137102397882384),(570,123708951306400),(571,136354073288905),(574,9445746397715132317841),(576,9298172442926567202940),(577,68916557090809215412502669),(588,11363649242107861958661),(589,1837518131762454546),(594,122060220588179),(595,4685909891718528278550),(604,108202661326193491427246103),(609,140754199945369),(613,4686035996358532849689),(618,905324692319305875),(619,124826092304153396034289690),(622,1396185707164614678),(642,13208332681420103868489),(671,9445849982155896750237),(675,15436906723),(677,75320707457044),(682,968389382095954055),(691,1612356293946564646),(695,1148557009911980194),(696,131405062922374),(714,53332622835774),(719,17614096554156082120614521895129235460),(720,169328750534692),(721,3800484176835083935785),(722,1387164214124494889),(727,1639370194458083372),(728,1837536825003573292),(738,1648378493358686254),(739,1648386740299874350),(741,127008023109777),(746,1265541735216627734),(747,77078171616918101954863252),(748,1144045712428351662),(749,1148557009106690210),(755,828762948898046100),(767,9408654724793481052317),(782,262470492037476336092465086468),(789,1144052860663316666),(795,20937876497285489741964483696322510914),(798,13134644785966536564809),(815,123615875086332472095555588),(824,1751936540138848260),(825,3407920),(826,1769950938648330244),(827,3137598),(828,3449113),(829,1751958533056086060),(830,1823994134176776196),(831,3318039),(832,1842008532686258180),(833,99516138307731),(834,1878069770264682516),(835,14093884498193632993367),(836,1769972931565568044),(837,31133308234815862091358230),(838,3449175),(839,3547445),(840,69825297047590),(842,3318029),(844,3318031),(845,3481873),(846,3547409),(847,1033125766064871882756),(848,3252501),(850,3318037),(851,3350805),(853,3252503),(854,8296352310013454361379438493581316),(855,3514653),(856,10293760624173689438274),(859,2629913),(861,3514649),(862,3547417),(863,3318043),(864,3350811),(865,2629917),(866,3394439627832545198100),(867,1143998427991883828),(868,3547421),(870,3252517),(872,3350821),(873,49183504813245866964854251157456994308),(874,3252519),(876,1396163717401862163),(879,1589797059492610056),(880,3481897),(881,13135027617773587808292),(882,3547433),(883,15237560078127449128986),(884,15385134030717125541914),(885,1783483730447679532),(886,14352044320389790793794),(887,1819512527466643500),(888,1842030525603495980),(892,1589839394112970772),(893,3121461),(896,421967749342159458715783104809592705564676),(897,1540278906014556182),(899,8376949633909195151592244694401028),(902,3547447),(903,14499618272979467206722),(904,14794766178158820032578),(905,14942340130748496445506),(906,1148554258851373191),(907,4685936895723636596744),(913,3547457),(914,3252549),(916,3252551),(917,3285317),(918,3318085),(920,279249567927812104),(923,3449161),(924,3481929),(925,1616836251590639624),(927,1878068121400131634),(928,10920936384940078211079),(929,14610298737421724516418),(930,80273342496875),(931,756685010740740136),(932,1026900988382969956),(933,900800198816596040),(934,12282208403),(935,9335115446478148223133),(936,1134987379439861884),(937,3579091739247999860758),(939,14430085321),(941,1544804499565822014),(943,1143994578694602878),(944,262472305979671133941301526556),(947,12950091770787864870978),(948,963850593599782998),(949,819735405523927094),(954,3514721),(955,1035908187637710950),(958,3416421),(959,3547198),(960,3481957),(963,2941225),(965,3449191),(966,3481959),(969,117279824591119983309185068),(974,34897165191585312543060225168235924368208699736068),(975,684627416702812184),(978,1008886589873487968),(979,4501446951832146821140),(980,810728206269186100),(981,1040432681274671254),(982,140754468692168),(983,1878056574514536489),(984,1121496923267866772),(985,175926021529617),(986,6247244621162274576897000062631940),(988,238718269987692566),(989,762603103169222970812420751366),(991,1148557009844887733),(994,17114603665),(995,68915524041608742923608212),(1002,88520953921552),(1003,1585335794821365789),(1014,1396149973305188390),(1019,1387164214124421140),(1024,15053034108739421585474),(1025,136354073264332),(1032,14093884496543895789647),(1036,7268841412844082880644),(1041,1116993323170717828),(1048,20856405592772658254225414),(1052,9408969982265559056532),(1054,1035946125218201747),(1056,3579091728801498013704),(1058,9408654726442077364369),(1059,13135468948546837192745),(1060,815240603264663684),(1062,1585320401322975249),(1064,76473745605057998487994392),(1066,7416419879480424988820),(1068,14021128846212858519629),(1070,34086538362900),(1072,1396185707164639254),(1073,13134545706772720951337),(1075,2576121064631516120094526006411289),(1077,12618144960200965808201),(1082,32947139744644019507281964),(1089,487301963791058876397327453678848872620036),(1095,140754603188397),(1102,262463237744567271133242507268),(1106,17114833071),(1107,14942159953224739758086),(1114,1333121018059104264),(1119,77075810226508334890238102),(1121,756688860038086696),(1123,59152694578462176571797440854736879652),(1125,8486403092793753395252),(1127,12101951361616930218009),(1128,12987985061900783788040),(1129,140752589668559),(1130,140754468380829),(1132,136349240836228),(1134,950367834143244420),(1136,900803498021822473),(1142,1040432681274720431),(1150,107607384908447333017559113),(1157,12130544221903226470881691335905116169),(1163,210015244632123),(1168,17613609726801645310645872814238875652),(1173,707149264069992583),(1175,14647106653327127003140),(1177,15089828501747556081668),(1181,12618036868861838114889),(1182,12618036870511105556559),(1183,1121496924677243028),(1184,3579091732646768853000),(1185,3579091739243838603272),(1186,5903647236803349586053),(1187,1148557009912316094),(1188,1720444885033271358),(1189,1720444882952806462),(1190,3468379737509561810964),(1191,3468379737509561810952),(1192,1148536116574019785),(1193,3383639),(1194,2810185),(1195,31133308234815862963617800),(1196,3383607),(1197,2287643984011888607240),(1198,3416445),(1199,1715924790651093072),(1200,4612235513113774637133),(1201,1153061709319880894),(1202,1153061708313116883),(1203,8744211608380318826532),(1204,423386195406520339),(1205,1860056471401062422),(1206,208915598770235),(1207,1013432525396541492),(1208,1540282755446104086),(1209,2056340),(1210,140754468831380),(1211,1139537711398584407),(1212,17114521753),(1213,3383679),(1214,4686035998008136097847),(1215,1013428127551529110),(1216,118210990350469),(1217,1387137825643929625),(1218,1387154318519672857),(1219,539799287857172058024212349070),(1220,140204713124076),(1221,1013411082570768519),(1222,1612349146651205702),(1223,3416349),(1224,14094344345),(1225,3121200),(1226,311992929939422362203222278210),(1227,1126026365982359730),(1228,3579091739247999860806),(1229,122060220711062),(1230,210562987049040),(1231,101715093651496),(1232,1612420065151172678),(1233,17114521750),(1234,13245226163519336554518),(1235,1148519072331514006),(1236,1148519072331612310),(1237,2892097),(1238,34088417640484),(1239,3726521555206640369705),(1240,127008023060630),(1241,123709488251030),(1242,137453853434013),(1243,1153060606586691772),(1244,14094541001),(1245,6789217068525882196125),(1246,1148554806459539606),(1247,123709488177287),(1248,140202162593927),(1249,1720444884831944759),(1250,3137857),(1251,140204712927420),(1252,1715931938080702534),(1253,1992356458997280194564),(1254,123709488234653),(1255,7010469897823791005838),(1256,84122639171612),(1257,13758963860),(1258,1720444884026613847),(1259,1860020734655873062),(1260,140752589496480),(1261,756688860037414952),(1262,136349710721076),(1263,262470492037476332793191841836),(1264,103366442524819),(1265,896315842521899142),(1266,7933005284632488460420),(1267,1761428),(1268,3579091732649990455304),(1269,13134536684179162431493),(1270,1540278906014343187),(1271,707149264204234888),(1272,3416373),(1273,77380661434337277001351325),(1274,3579091736498750930966),(1275,118211594494087),(1276,1416241615948923229347754459284454619088060425),(1277,140752589668505),(1278,8301741982433502462088),(1279,3383655),(1280,2941285),(1281,1720444883154198590),(1282,950360688727212182),(1283,8523395679379461947524),(1284,140202833739929),(1285,10478313637148706897932),(1286,101166009729078),(1287,2547774),(1288,136349240819719),(1289,163279154626568),(1290,3121509),(1291,169882936098908),(1292,4612235508163019046932),(1293,1711436586065600541),(1294,1711437685778554909),(1295,1873523836016951304),(1296,14899929238),(1297,1121498015665127448),(1298,1396185707164614694),(1299,3375166),(1300,69822679760934),(1301,69827377725502),(1302,1391638675888308232),(1303,139104932520089),(1304,2629929),(1305,26391030824968),(1306,9371954918370892693659),(1307,628941247698974383220416757902),(1308,4612235508163019161636),(1309,314470321470415540720478142508),(1310,274854729019115366590001463342),(1311,130568674450795167709085779),(1312,3579082725450735730696),(1313,3579091732649990471688),(1314,1153061709319880926),(1315,38387896201690914952200230),(1316,12618036865012607426579),(1317,3579082725450735714312),(1318,108210298332287599078989862),(1319,3449129),(1320,210565000568924),(1321,563017030140936284),(1322,563017030140919888),(1323,169328482099236),(1324,1603349094557589540),(1325,828762948898160788),(1326,12618144956902162448454),(1327,1126021967331868829),(1328,1396149973036736550),(1329,13134536697924198768681),(1330,1589840495638200382),(1331,6789226077373598974100),(1332,3514711),(1333,26297162157928486757777430),(1334,10920927384338698674214),(1335,29140413972516),(1336,1396185707164639270),(1337,2287612460463764455441),(1338,208915733127260),(1339,563009333559525456),(1340,1860038328989663302),(1341,2891838),(1342,53332622934078),(1343,563017030140674077),(1344,34088417640468),(1345,188572754493532),(1346,1148555905367113890),(1347,68727664902206),(1348,68727664902192),(1349,16845930644),(1350,3514697),(1351,2695465),(1352,24181209932205710035435528),(1353,1067478469435760772),(1354,1787965337157812228),(1355,228700096462856),(1356,9408839379524223475862),(1357,1261030437330010129),(1358,12101392913613734617113),(1359,115457101795687044351639596),(1360,14020088513049064480837),(1361,1771072099553237975048),(1362,846777897297813668),(1363,13208364209366475923529),(1364,14021128846213328445508),(1365,68726725247024),(1366,141303955308668),(1367,140202431103133),(1368,2531609),(1369,2924873),(1370,7674638254518985392264),(1371,1337624621243465764),(1372,1121499673590669445),(1373,7379454324941129851014),(1374,828761849185280148),(1375,2695449),(1376,13209454080476299665487),(1377,846777897163571333),(1378,756683907134595081),(1379,154487894016080),(1380,3579082725447514095624),(1381,1121500773102297238),(1382,1720444882952634419),(1383,1761301),(1384,1585335794821341201),(1385,140203706245310),(1386,1261038134985170951),(1387,30528070408622419048865812),(1388,1261048029516038149),(1389,1720341),(1390,26389956968456),(1391,1261048030589820950),(1392,69827377725495),(1393,1148555359906676919),(1394,1261037034399662085),(1395,10920927384338228887560),(1396,34088551882790),(1397,208915598639155),(1398,1927609366165757972),(1399,180871340670984),(1400,7674624745369370738828),(1401,15369142405),(1402,89464237222577360865640473),(1403,9371909852130196578344),(1404,137454121574547),(1405,572025878663102551),(1406,801727055402270867),(1407,15101255863),(1408,140203706269883),(1409,636376442466347341783140565021),(1410,176478126571600),(1411,7674552683927042113669),(1412,1071983720074371111),(1413,1212563),(1414,986391683225854100),(1415,14094147737),(1416,1135011022027194523),(1417,21475172369),(1418,76169374120719644240347284),(1419,119989097659022580941733892),(1420,1212485),(1421,1157564758922084448),(1422,14430011540),(1423,1121500773102272665),(1424,1878116500112842793),(1425,10920801280799883444249),(1426,15237506057473788264470),(1427,936844940499099784),(1428,1616862093402554462),(1429,3137895),(1430,196271215165548),(1431,1013428127752904902),(1432,123709756727494),(1433,14430027926),(1434,1117010917370028164),(1435,900799093062967305),(1436,1153061709118447806),(1437,279245718563225617),(1438,60150848751903525773131908),(1439,69521425950597087591841926),(1440,6936754985170774499476),(1441,118211593429015),(1442,15237474527328594370598),(1443,67401414864653013114978312),(1444,6789217068524942598277),(1445,828761849185206425),(1446,12101519019901463371846),(1447,1153045214564835488),(1448,828762948695810071),(1449,115458654150789),(1450,9933234309),(1451,846777897163571353),(1452,8781474434586324025489),(1453,16980582584),(1454,906280312266797301755026128942),(1455,1603411766250586148),(1456,1153060609606852796),(1457,115461875736729),(1458,1013430327111630998),(1459,15385971721687890468900),(1460,12101501001654058950673),(1461,549700692145365843807141281937),(1462,7674750854956036792455),(1463,1135011021691650204),(1464,1992356458997481521156),(1465,1076461478293684399),(1466,77078356174456670255489192),(1467,136349105922089),(1468,38387896273771052065603622),(1469,8301827554674377588872),(1470,6936718953624775065733),(1471,13208332683068834390054),(1472,2990405),(1473,2302014),(1474,1121500773102297241),(1475,1720444885033402430),(1476,9445881505702812680354),(1477,140200014946457),(1478,1130533264211607716),(1479,9445872506202756776100),(1480,77078356174452274557976748),(1481,125355601207437),(1482,139104932864184),(1483,1121496924677243037),(1484,5030602139189720398479235254255764),(1485,38387195238940657773371433),(1486,2150190453584585897409895756611588),(1487,1153061709319626942),(1488,14647012062339038109700),(1489,138003139313814),(1490,1261023840260128773),(1491,13208364209366676987945),(1492,9408875428115539132518),(1493,1761476),(1494,1585335794821480477),(1495,13208364209366677250121),(1496,139102919516317),(1497,25994340335139282386731012),(1498,69827176415294),(1499,1117010918779699332),(1500,69825297104955),(1501,1585336894333083677),(1502,77380661294716892325626013),(1503,1396149973036507155),(1504,9408956492909435797708),(1505,1396161518378606614),(1506,1819524075560099884),(1507,9445872475962495828130),(1508,19949194611137382822494212),(1509,108313439338637),(1510,1026932878649893029),(1511,14094344349),(1512,14429888669),(1513,140202162667718),(1514,140754603188429),(1515,3547184),(1516,13208332681418425950249),(1517,1720444885033271351),(1518,2951807851951399550984),(1519,4685936917164583174191),(1520,2941239),(1521,2056388),(1522,14094344325),(1523,136354408882380),(1524,136353871896759),(1525,1148557008368713906),(1526,11437373169107428777991),(1527,62871559003799854209179781),(1528,14094467093),(1529,12101519016052702380037),(1530,25503432811),(1531,68916520251368112685056157),(1532,208915598762076),(1533,53332488618032),(1534,208915598639163),(1535,74961075566961964667256977),(1536,31133566403654604560826376),(1537,136353871487108),(1538,1720550988039798831),(1539,64983341896018968130560008),(1540,1860091657988292702),(1541,103366442524835),(1542,118211594469559),(1543,563017030140936221),(1544,262470492148165809933201719312),(1545,140754468380845),(1546,2804229396311583113222),(1547,140204713033950),(1548,1153061709319749815),(1549,14899929271),(1550,195720251220004),(1551,12654930343813439741990),(1552,936844940499099788),(1553,7416352313939464470676),(1554,1711436584656273453),(1555,12617996332616565071891),(1556,1612345298024325127),(1557,1396172513025081391),(1558,3456759802610970293228846808983953707041439748),(1559,119688342092277903713206338),(1560,1396220891536703526),(1561,1603340847884836932),(1562,8032705751221024315005589015511069),(1563,63473212927221098099327446318045315116),(1564,968378385771675814),(1565,9445872479811256221844),(1566,210015244607582),(1567,12618036865013211799574),(1568,124825391327875845084078121),(1569,1612345298225651719),(1570,14429618245),(1571,140754468946029),(1572,12101424440460527869977),(1573,14094897809210108289103),(1574,1711436586065633325),(1575,21475876923),(1576,8412697195593711812756),(1577,12101501004952929615880),(1578,19949194611138482535448580),(1579,108312969494662),(1580,1540282755714834454),(1581,1612345298024800335),(1582,1333088032240345093),(1583,1711543788650594349),(1584,1148555359436914878),(1585,10920927381589449711621),(1586,732917933985686871803571765256),(1587,1771072098453726330888),(1588,14094897809208564785231),(1589,118210654806173),(1590,3468379739158829252615),(1591,14093884496543492988990),(1592,1711436584052203597),(1593,55011880739633654970171446),(1594,65894390187793823386845316),(1595,932341890627543180),(1596,17114833084),(1597,855784546460033047),(1598,9445872513896787853474),(1599,269902968788186869195566759980),(1600,33551602663459632861003820),(1601,122408425186410819356295234),(1602,3579091732646768836616),(1603,1819512527466668073),(1604,140204712566957),(1605,981902380337037398),(1606,5460673146664298029064),(1607,29059178555),(1608,1040449725516660871),(1609,572025878662799389),(1610,7674633752568625479820),(1611,279253416822571030),(1612,118211594543305),(1613,115461875736723),(1614,119989097627488584571437060),(1615,1720444885033402462),(1616,7564011834922329342097),(1617,1765480330611507246),(1618,1540282755446136851),(1619,7674638256168252850309),(1620,21475205137),(1621,140202431144134),(1622,1747456585514975276),(1623,255046176679795867854066466838),(1624,14757638466543202484230),(1625,1585320401457192977),(1626,7748194942240954539450896461873196),(1627,140752589545632),(1628,756688860172288040),(1629,139105000063201),(1630,139105000005857),(1631,6789217058628868055173),(1632,15101255833),(1633,31133418946813199999639560),(1634,6789226075723727536263),(1635,1540298698834763798),(1636,15237433991081979469849),(1637,999917328870596761),(1638,4686035998008270110749),(1639,563003286044246099),(1640,6789217058628868120709),(1641,7932991765588678590617),(1642,63778253305456582278062212),(1643,14610298722576773791788),(1644,8486470663288422318214),(1645,15975159621249495613481),(1646,101165338599559),(1647,108313439436965),(1648,828750302635262087),(1649,4612122919274464075798),(1650,68915560935102388437721220),(1651,68915560935102388437680260),(1652,62870636653085369849487496),(1653,14698446996),(1654,1121496924476006553),(1655,55616491367525793297211525),(1656,824251100920053800),(1657,815243901531111464),(1658,12618036868861838041110),(1659,136901546721404),(1660,855785096552300583),(1661,4686022487209388245054),(1662,1261055727171215367),(1663,33249260510085932839911446),(1664,1544791303614152742),(1665,140204713017569),(1666,1720389),(1667,1035925232349929606),(1668,1117016417277452492),(1669,118210789040263),(1670,1603340847884836900),(1671,3579091739248268337174),(1672,563003285842878486),(1673,14130777971496369930290),(1674,31133049957879182753316889),(1675,14429692057),(1676,1720453),(1677,1153061707440586897),(1678,122060489285767),(1679,1724939137335443526),(1680,12655038445049581330454),(1681,1914069978505052168),(1682,16711950520),(1683,1153061707239112879),(1684,1117019166727536681),(1685,140752589668553),(1686,13490167941),(1687,123709957996689),(1688,45640750174646680762785830),(1689,139103322226833),(1690,1720444884832075831),(1691,8301967182757513920662),(1692,1153061709118496990),(1693,2695216),(1694,1153061707440578750),(1695,136904298971344),(1696,1013411083510292628),(1697,2576128491667288936085707345477676),(1698,1134991228871409788),(1699,7416419872881677353108),(1700,1860043277530087462),(1701,125908175454341),(1702,1153061708313141438),(1703,140754602811582),(1704,4685968444013859700798),(1705,14899929286),(1706,122060220809351),(1707,1761413),(1708,7563957791726800871560),(1709,69521425950599287018160262),(1710,14899929223),(1711,968389378673025159),(1712,118211594215559),(1713,238047824592932),(1714,140752589668509),(1715,140752589553759),(1716,140752589553871),(1717,1139541011276013700),(1718,1616862088905768998),(1719,1261048029516054545),(1720,16710697027),(1721,169328482099220),(1722,169334790332466),(1723,138003609215111),(1724,1153061707440644304),(1725,9371770231199187894398),(1726,14429888665),(1727,14899929241),(1728,824256599484973119),(1729,122060489285782),(1730,828746454143139973),(1731,122060220588185),(1732,115465033918169381509677135),(1733,707149264069918855),(1734,1148518522240155798),(1735,17114833125),(1736,17114800312),(1737,17614238560735380151456110419145769004),(1738,15385147558008279416877),(1739,115465033918153988346667030),(1740,6789090952341408063624),(1741,2515281262251981717995589676318748),(1742,31133566520765789206003734),(1743,69827377741886),(1744,140754199961781),(1745,945892588104301574292937302095),(1746,140204377366732),(1747,1261030437329993745),(1748,1148555359436914863),(1749,950360688592978068),(1750,7010555477762455486575),(1751,140754602959001),(1752,1148557009912447183),(1753,140752589160593),(1754,140752589103249),(1755,1153045214564819104),(1756,9187293753571996409881),(1757,15235317908),(1758,193520556818509),(1759,12876304794493026664514),(1760,262463237929061735117369688068),(1761,17614096561584327188257083268694155310),(1762,8412679160296561352741),(1763,9298059812248247607377),(1764,901327947572958998693593579561),(1765,6247229765881803170348101124898822),(1766,1008926177124515936),(1767,262470492037476332790507159556),(1768,1819630178432114729),(1769,11363649242107862130708),(1770,140754468831411),(1771,103915929854108),(1772,13490135173),(1773,115461875736709),(1774,11437373172956055117849),(1775,10920927384338698674184),(1776,1035949974515990728),(1777,11437445230550093045801),(1778,2150158273491163044391432973639684),(1779,42374274431835156068955234956596404246),(1780,2150190453584401461496005454520324),(1781,140203236532407),(1782,732949363068065805943653335046),(1783,15385134050510213890067),(1784,9334836216703174738065),(1785,10920801280799883444241),(1786,7932928714642595979400),(1787,100617461989529),(1788,8412539555860442194052),(1789,10920801280799883427865),(1790,124826276812127629019258942),(1791,1035941177416278183),(1792,1387164214124453908),(1793,140754199961753),(1794,1153061709118447799),(1795,1153061708313141311),(1796,76169742915970285777748092),(1797,454892702644117512),(1798,391847256133115929),(1799,38387896242242555199545369),(1800,15237474523479968129046),(1801,59485042142221567771490256506192969732),(1802,21104030009139818081447655068085469228),(1803,1466516),(1804,38388006954235494054682697),(1805,32644723813294625893433412),(1806,1333091880732368901),(1807,1387137825308483604),(1808,10920963408737201324040),(1809,7305658333200229924999),(1810,732917934022602877949127720968),(1811,981897982156111924),(1812,855785096552431751),(1813,1819512527802261548),(1814,633902378359406004604100689974),(1815,127005875363985),(1816,1135026966690889852),(1817,12101424440460527722503),(1818,9445881505702410117273),(1819,981897982156013608),(1820,9445881521098122952866),(1821,140754602934447),(1822,1148557008100040866),(1823,140200551743650),(1824,14020912673430140526628),(1825,262474421489161483201370275844),(1826,1603338098971279396),(1827,756693258352263196),(1828,6494042131851214160008),(1829,1261021641035620359),(1830,15975335260535250034708),(1831,6936816843472385887573771271847940),(1832,14315123785353289572356),(1833,105015642783906),(1834,1387164214124494893),(1835,1387168612171005997),(1836,549700692219197857197966205078),(1837,136351724003460),(1838,31133566489237843035340822),(1839,21103644603738430964414112925221240876),(1840,136349710737540),(1841,1261055728110739476),(1842,139103321718929),(1843,136354543165644),(1844,84122774044726),(1845,2150175607069896720337864199553028),(1846,307042075775561167789715668996),(1847,172884213794315999365151217887529065201710),(1848,1265555480655740936),(1849,38387453520385335926317078),(1850,762603104460553606615871422470),(1851,824256600089084054),(1852,140752589529248),(1853,34086538346504),(1854,140754602959005),(1855,986376289861664908),(1856,1148554806459515033),(1857,103366442524820),(1858,12101392913613734584325),(1859,7674777876553801015432),(1860,3800421137435417001991),(1861,77380587624830883626475607),(1862,9445872513895646904477),(1863,6493961058811382956168),(1864,32644797613767974375989252),(1865,16710942820),(1866,136901412290614),(1867,8818399452329718177942),(1868,136901277843508),(1869,837764099563708551),(1870,4564012633351515192301978322608263),(1871,981897982156275784),(1872,238710573137821704),(1873,1153060604506030237),(1874,1148522920018280610),(1875,1892424),(1876,122106193731505509976342548),(1877,572008833883742228),(1878,9445881522749135487159),(1879,38387195238940657974698025),(1880,67102135271651103980306574),(1881,1585320401457242129),(1882,1121496923267866760),(1883,1771072098453726330897),(1884,423386198627786759),(1885,29319919473868719998050324),(1886,7674566190327542120583),(1887,2150158270771006118239079124811820),(1888,1040432131183337622),(1889,1387137825644060713),(1890,9150274191577006022788),(1891,139100570427549),(1892,1261048029516038161),(1893,136901278089268),(1894,8621046651157975999391358970568708),(1895,9150409305613543809165),(1896,1130507972356915350),(1897,9445881522747390312605),(1898,1400676115538296870),(1899,1148557008301367458),(1900,8191340761509778399382),(1901,1337624619230076969),(1902,1153057859149897888),(1903,140754133196953),(1904,1878056573507805204),(1905,3726481016211246317576),(1906,3726571094801937276948),(1907,1071957328373530769),(1908,139103120875677),(1909,30527332516336523653840904),(1910,1819630179841818668),(1911,1286291),(1912,13154689157),(1913,101167352012950),(1914,1540300898059345987),(1915,8191286718314249896081),(1916,8301967182756507205777),(1917,62568921720526574835605640),(1918,130576606663339602480914454),(1919,3468379728163712974868),(1920,1139548711078707401),(1921,107605761594955099728412677),(1922,13134536697922050924549),(1923,139103322087625),(1924,175926021578769),(1925,169328750534676),(1926,6641535013599545688116),(1927,1116979029250982020),(1928,1441321209106374676),(1929,391843407707971604),(1930,1333088032106094600),(1931,125908712800453),(1932,9445849982156567838877),(1933,188022797295683),(1934,6004321182255329134789480037810182),(1935,1771072098453726347272),(1936,4784029853368546783843065386127100009842278404),(1937,226501073223688),(1938,21103563471624136168481175649539653636),(1939,1819630179841818665),(1940,125908243038405),(1941,89070240841860),(1942,14631420108),(1943,16980385952),(1944,16980385945),(1945,1139537711398125655),(1946,122406174444905658178486278),(1947,1026936177453236356),(1948,1387164214258737193),(1949,762594036447008851421124919302),(1950,1794244),(1951,75567014310889463180001434),(1952,391843407708004377),(1953,2150116177182044316159863297351686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733144,get4 s2733144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ea7a2c1011dfd 0x11a45a64f478bf2 0x124c2fc86e2969b 0x6fc51a81c68dc7) (w 0x2a6a51ac0bf1df6 0x1cc4774f49826e 0x369471e4f4b8fde 0x182a71ec86517aa)) (q (w 0x7c420f8f4d893e 0xd243054f4f83de 0x16ec13f85f08693 0x3d4e37b8dd29ea3) (w 0x4c13783ab0691 0x151c20f8017001a 0x251c0f38d4f0a3a 0x2e421a4c8a50c3e))) (q (q (w 0x31f47a784170a4a 0x363c447863f0692 0xd264528bd50c3e 0x36c2447c58b0e95) (w 0x2a4c2554b918b9e 0x374a6d8c63b1a32 0x1e14372868f18ba 0xb440fe8e911a1a)) (q (w 0x17f452e4e91844e 0x1a3c4a985a51e9f 0x34c27aac7850ef6 0x34c618e831f043e) (w 0x319a738ce7102d5 0x7f40808f430566 0x1dc1e7894f026a 0xb3c4b38dd498cf)))) (q (q (q (w 0x1e1c5734967864a 0xe1c4b34f4396fe 0x319c09688371d46 0x21b42a281fd129e) (w 0x87c1e788df1262 0x3a82633c0771e86 0x4dc6574f578202 0x22ec40b88f305a2)) (q (w 0x2474433880a9eb3 0xbea433c8af11ce 0x37740b38e5506e2 0x1b438686bd0d1e) (w 0xb44260894f0eba 0x100217dc3cf026e 0xb443dc4aef95de 0xc3c2fc8ed48f73))) (q (q (w 0x17f46f34a6b94d6 0x89c3458a6b09e6 0xd2440b4ddd879e 0x3d3471b4de78986) (w 0x171c186843f059e 0x1c344b187a106de 0x1d742df829b114e 0x130467f894d1b3a)) (q (w 0x3c409b861f18da 0x157c2a383cf060a 0x38e24a6c87d0a8a 0x25324b1c83b09e6) (w 0x377440d89630b06 0x23546448bd50c3e 0x15ba4a6cde7026e 0x25362c5894d1096))))) (q (q (q (q (w 0x15bc4b1c57b10b5 0x38b24a6c94d0adf 0x187c2af8b751086 0xe144584b759912) (w 0x25345ba8963050e 0x29aa1c2cbd50b06 0x394a4a6cd150bfa 0x121c71b4b759826)) (q (w 0x27642a18cb70f5a 0x17ec5af8cba93b3 0x1df459085a50c06 0x85c1784b5f83fa) (w 0x117622e85f0842f 0x2d7a636c5091a71 0x89c5bf4b5f93e2 0x37762928e3a9a2b))) (q (q (w 0x17ec16b8249118d 0x92628084ff0722 0x16e442a8bcd05fd 0x12b44ba84b30c12) (w 0xc34124831090ab 0x1df44ac8cc90e42 0x59c35a86b30d76 0x154a124c377026e)) (q (w 0x2dfa5e6c1ff076a 0x254c4ff84c116a2 0x16e46284b51879e 0x3cda716c7ad12ea) (w 0x4dc4a64e399a32 0x253271dc227129b 0x30fa4a6c227079e 0x3a40954ed58926)))) (q (q (q (w 0x3d360fe8f569e6f 0x2f8a7adc6031c71 0x4a4321863f1526 0x3cc419d4f5d85ea) (w 0x340a7afcb95060a 0x85c68645db8bb6 0x218a681c1fd0b4e 0x12ac37e83af0f02)) (q (w 0x32ec3018e751ec3 0x1cc06c87d89ec7 0xa34019803708be 0x17ac1d78a930a72) (w 0x25d4259847b0b4e 0x38da146c8771c5a 0x1eb42dc85e91ad2 0x9fc2ec85f08bd3))) (q (q (w 0x38e41b2840f086e 0x6a430186231bae 0xa342f486431976 0x276443b85db079e) (w 0x2e72146c5451076 0xb5415d87df0fd6 0x22d412a825105a6 0x36434788e105d2)) (q (w 0xcc01b845f0f0a 0x2a4c29c8d0d0036 0x12cc23d85a70bd6 0x1b740fe8e2d12ea) (w 0x3d84178436596be 0x3dc6818cbb0c06 0xcec14681fd06ca 0xa362bd8b9502c2)))))) (q (q (q (q (q (w 0xaec0e78e650fd1 0x3d3436e882d04aa 0x21fc03b81fd16be 0xa362bd828d11d2) (w 0x11ec1d78b470a71 0x12b471684b30926 0x17a623d8d688bb7 0x124c49d45eb9c5a)) (q (w 0xebc29c84ab09e6 0x1ce462483ff08c6 0x5ac35986b912a6 0x202c03b85db01ee) (w 0x239c74983cf1e62 0x107c1d549d990fa 0x1e443478f38883f 0x31262fe8c3e968f))) (q (q (w 0x3a925e3cc13178d 0x21fa6b4cd4f1bba 0x14945d44ddd8b4a 0x38b6234870e9753) (w 0xba71cc713190d 0x3742732c2610586 0x36f423284e30e26 0x14d2752c5330a5e)) (q (w 0xe627b0c46909d2 0x3d9e1ba8f658566 0x1f1e09081d10f8d 0x335278ac0751e29) (w 0x376425681770942 0x18ec07b8a8a9ed3 0x3040174f6b9dc2 0x51c0a183a69edb)))) (q (q (q (w 0x3dbe6ec8f690966 0x3dc641b8c19103d 0x3dba7b9c5451581 0x46c7b44f6f8236) (w 0xde47b24f698396 0x36c144802e9ecb 0x14bc1b78a64805f 0x2e3c17c84b081b7)) (q (w 0x2e3e161826e94cb 0x1a7a7bac0f705e1 0x2f8c31f4f77994a 0x302e605883e97c7) (w 0x2c844238603188d 0x52453348478efa 0x3b52590c1210652 0x2db43a34c47825a))) (q (q (w 0x6ba5b6c1cd17de 0x13c2241cbf70906 0x3cec3d74dbf9b7e 0x5d276ac1fd0b4a) (w 0x1ac4994f3b80fa 0x3c6c652865e9ef3 0x2e960358ba48cbf 0x368a7bdc06b15c9)) (q (w 0x39926d1c97b12a6 0xd845cc4e65817e 0x1a3452e4b99824e 0x14cc62584410f96) (w 0xadc1cd4f7d89f6 0x3e0605283c69eff 0x3e0e324829f0b89 0x1c9a4a5c5f51296))))) (q (q (q (q (w 0x34141ff4f858ce2 0x341649d83cf0926 0x11e624284791c6d 0xf3c2fc822f0981) (w 0x72c7b7422f9276 0x3dbe1618a34890b 0x1d0a7c3c0270d3d 0x17d424a86d51022)) (q (w 0x27fc4a9893b045e 0x5ea117c97b187a 0x327240cc4b31032 0x2ebc48f4c9d8272) (w 0xa6c6514f898b32 0x3e245d78b7f0e1e 0xfec01183b89947 0x1c941bf4f898802))) (q (q (w 0x3ec3404f8b9f12 0x19747694f8d8206 0x2b941018f049da7 0x35ee0a98d7a9e0b) (w 0x272a7c7c3cf1539 0x7345cc4f91892e 0x233e1e788ce9733 0x2dc2703c5bf1c0d)) (q (w 0x127c5574e1d9c3a 0x3e4e3638816955f 0x30fa7cac1590649 0x4a43cf4bc39786) (w 0x2fce0368bf29f2f 0x13027ccc1030cf9 0x309a7cdc13507ae 0x29247094c27892e)))) (q (q (q (w 0xc242b54e13879e 0x2a9a7cec9ff164a 0x2b6433e4aa79656 0x8fc7ca4ad9914e) (w 0x3e7e071869e9657 0x34522adc55b0601 0x248c44f8b47968e 0x3e864778919110a)) (q (w 0x2d1c4828eaf1239 0x3e961bb85a29f47 0x239c43b889111e6 0x197449b4fa791d2) (w 0x23bc44289231d5e 0x3ab27d4c667121a 0xf3c7aa4ead97aa 0x13046218f909f57))) (q (q (w 0x3dac3aa87891276 0x33e45a24f6b879e 0x3e46333834899f3 0x344c5014fad8b26) (w 0x10fc6f24d13892a 0x30cc71b82030762 0x22042d385b90aa2 0x35d44ba4faf8a8a)) (q (w 0x1bdc3bd8d131f5e 0x15141bb84a71bfa 0x21fc57b887d1112 0x344e16884b510f6) (w 0x25ec3c08a591385 0x169c6ee86f70dfa 0x1f426bac1fd05a2 0x18ec30889c31ac6))))))) (q (q (q (q (q (q (w 0x249c0fe84fb1aea 0x35d61688fa31226 0x89c68a8be114e1 0x35d448389051222) (w 0x344e0b081451a26 0x21bc4658b9b1145 0x1eb46898899112a 0x3e9c7d685930cce)) (q (w 0x169c7b54d139f5a 0x218c6868bcd075e 0x22ec686c4fb1f56 0x22a42a281fd1f22) (w 0x22b4458888b10e2 0x380c0b08d131d2a 0x21ba689c5930cce 0x22643fe8891129a))) (q (q (w 0x37761a48fa09aeb 0x2bdc4448bdf05f5 0x21fc440887d0ff6 0xb4418280f1096a) (w 0x3abc7ac886685f7 0x129a433c305044e 0x249c4068bdf826e 0x202217dc2fb10ce)) (q (w 0xbec483887b129a 0x3ea46898ddd1f4e 0x384a17dcd131aea 0x1b43b6895313fe) (w 0xf3c521853300ca 0xd2475688b690cf 0x19ec3794d7585f6 0xdcc1bc86f3857a)))) (q (q (q (w 0x15441ca839b0402 0x16c26eec63b0b4e 0x30cc0b38e011266 0x12ac25683af01ee) (w 0x377430185451e0a 0x1c6435986f70ef6 0x219c234846f045e 0x1fec57b88890a8a)) (q (w 0x21fc440887d10e6 0x3432117c4b50c5a 0x202c40b854503fa 0x1d7437288b48b63) (w 0x12547aa8a5d1b92 0x119423487950e86 0x40c1148a43152a 0x3b947a184fb01f6))) (q (q (w 0x3c445788b31176 0x289a3cac077079e 0xdbc4b34d0d9bfa 0x253c0968c671a1a) (w 0x87c0fe8545079e 0x2bba633c0771e86 0x1d0c4b38469025a 0x24c47518a95070e)) (q (w 0x13d47b8886d11be 0x319c27984fb09f2 0x3ec081821f0452 0x7f47728f4d1e86) (w 0x319e03b83cf0a8a 0x37f41dc873307fd 0x24cc33e8bc50e5e 0x1dc1e781fb03ea))))) (q (q (q (q (w 0x18fa6eec131026a 0x2640d3823b1da2 0x2c9c6538c21037e 0x3a8c1c380bf0586) (w 0x3d5c4158e13839a 0x11bc09687e71bba 0x290c4a7846308d2 0x215c48a891d09f6)) (q (w 0x1dc3ca8c671192 0x16c631683cf0b62 0x1e5636e89f1108d 0x4d433e86d71e3a) (w 0x1dc07d81031e4a 0x249c4068ee509f6 0x8bc2d888cd1226 0x254c3718c3e845f))) (q (q (w 0x5a435a86b30efa 0x259c0968299024a 0x15144298ea3070e 0x20a47a1821f03fa) (w 0x22b440480771e9a 0x8bc483890510f6 0x8be17d8d131aea 0x12b22d8c6671025)) (q (w 0x253c10f812d140a 0x3b9427d8f4301ee 0x22dc49b834100ee 0x199c32e8919110a) (w 0xbec68985b1079e 0x199c49145b1845e 0x24322d8c22f0b62 0x8be11785b10cce)))) (q (q (q (w 0xadc35a877d1b91 0x9422d8cadd02d2 0x4b44b3821f0f2a 0x1a043cc83870b62) (w 0x22f431680fb0206 0x3a8c77181fd0a8a 0x16c64258f4d104a 0x54c0ac80a50e95)) (q (w 0x73405f8a3501aa 0x209475182c3070e 0x3aa236bc84b0202 0x27e417682b70cfa) (w 0x17c03588e10dae 0x22f447584b50b62 0x23cc27d880503fa 0xf5c4a745b191ca))) (q (q (w 0x16c436bc13500c6 0x23bc1a488f309f6 0xbec45488e5100a 0x344c473887711d2) (w 0x8bc4778667045e 0x12542718998845f 0xd2607f8933081a 0xdcc45a8bbb1475)) (q (w 0x37f43708779175e 0x1acc35c86bd13fe 0x20742d8c34902d6 0x11bc09687db1c26) (w 0x253c231846508d2 0x3e4445184fb1486 0x20fc44d889f0cce 0x22444378077111a)))))) (q (q (q (q (q (w 0x2254465888b0ffa 0xbec1178899112e 0x1d450f422f9a26 0x1fbc0fe8b5f0576) (w 0x88c7b142fb9232 0x3dc5bf8d030452 0x203c5af83650f12 0x19ac79887fb1016)) (q (w 0x21f21b2c22f028a 0x1b8e3358885051a 0x176c5af80f7152d 0x1e5603b866b13b2) (w 0x3a8c15885bf16b1 0x20cc10f8255175e 0x3d0c17d86dd0f12 0x22dc0fe8b5f1e9a))) (q (q (w 0x25343ca88651232 0x8bc33586e300ee 0xa3442842fb86ca 0x248c48986691ebe) (w 0xbee117852905f6 0x19a4798828d1009 0x8bc17d88ef11ce 0x121c6b38d04851b)) (q (w 0x1ae471389530e72 0x3dc0b585e90d66 0x1eb451180770bb6 0x21bc3348b951ebe) (w 0xa3444f88991122 0x130c3fd422f845e 0xdbc513428d910a 0xb6c17dcd3116a2)))) (q (q (q (w 0x2e6c45b832906cb 0x204c71e893709f6 0xa341e7890d1232 0x2dd469845db845e) (w 0x2e6c51187ff05b6 0x202c3fc8de709f6 0xa342ed84c31012 0xa3611783cf05ce)) (q (w 0x254c4bd8bcd0f39 0x5ac35a86b30efa 0x11a44a781310692 0x3a2c49b8a4308ca) (w 0x1dc71d88b70f7e 0x246444288330a8a 0xf3c48688d71252 0x176e146822f11aa))) (q (q (w 0x3aa371c3851111 0xcac1b240eb826e 0x1b8c27d80eb10e2 0x3ae1e7887b10fa) (w 0x38ec1c28da11175 0x16c440f4365879e 0x253c71d80f11166 0x13ec521846908ca)) (q (w 0xd946d08077079e 0x22b21b2c22f11aa 0xf3c71d83651b42 0x8bc2ed828d01d6) (w 0xd946d088ae86cb 0xa342ed80eb1c76 0xbea075c3cf045e 0xa3616d89190652))))) (q (q (q (q (w 0x1ae44a987391a09 0x20cc1a4816b0d66 0x11a423787ef1732 0x1dc4a78a4308ca) (w 0x2e6c45b828d1026 0x24a4442893709f6 0x199c32e890d11ae 0x3ae07583cf045e)) (q (w 0x1acc690897b1b2d 0x4dc2b78169124e 0xa3649184c3101a 0x3fc533812d1e49) (w 0x119461b42fb81ee 0x22d47b28bbb06cb 0x25ec37087210ef2 0x1ae435d86bd08d2))) (q (q (w 0xbec0b58c850d66 0xcac143892709f6 0x247c466828d1162 0x20b4483891310b6) (w 0x130c406807711aa 0x3ac117887f1246 0x3ae07589230cce 0x331a143c6450709)) (q (w 0x13ec09b8e0f1a42 0xbee1b989de851b 0x23cc1468da11151 0x23bc2618805050e) (w 0x3ac474822f11ca 0x3ae07588ef0cce 0x164c5ca8f5d0bd5 0x3ac33580eb045e)))) (q (q (q (w 0x1d436f853281d7 0x34e45ea8da4845f 0xddc4d642878c3e 0x1a3c423438585a2) (w 0x164e3bc876f0adf 0xf441fa8edb1bd9 0x15bc3aa45b183fa 0x358c51f456f8eba)) (q (w 0xfe42d845db8bfa 0x1b542b785db14ba 0x164c5dd8533186a 0x24a446b84fb03fa) (w 0x11bc77387ee8adf 0x3a8c2e685930a66 0x157c2b7883303da 0xe1445b84fb10ca))) (q (q (w 0x23bc48c889f03fa 0x22140758287126e 0xa1e1bb8a7a83db 0x297461b83f91169) (w 0x11944a9897b149e 0x1c6438e8723147e 0x3a945dd85331b7a 0x13ec5e38291050e)) (q (w 0x20cc432892911ae 0x219459043f991aa 0x1af44a98efc8adf 0x2f1a2c9c1690d66) (w 0x1dc2c9812d1d82 0x22dc16d856f1026 0x157c71e893707f2 0x7b4442891910ca)))))))) (q (q (q (q (q (q (q (w 0x7b648688ef01d6 0x8ba1fcce2f1be1 0xbc2117c2bb08de 0x1bc033870716e2) (w 0x1a3c3b681fd09f6 0x186454f45b18ef2 0x2b9c1d883cb0466 0xadc2d889e91486)) (q (w 0x1c8c27d8f6517ae 0x1db44bd87790dca 0xfe608d83f88467 0x8ce27d82330a65) (w 0x16c654f8619186d 0x2f5c4bd8f65056e 0x17363bc876d0e46 0x8bc3f7886507f1))) (q (q (w 0x23bc48c84fb03fa 0x26b21fcc2e712ee 0xadc6438bc505a6 0x1ebc1fa8a5c8bd7) (w 0xe6c5eb871b0eba 0x2eec2ed87130bd6 0x11a42e683f91066 0x157c182823308ca)) (q (w 0x25dc0b0892911ae 0x246427d81fd05ce 0xe1445b423391de 0x246407581fd0466) (w 0x1d46464233910a 0x120c0e687ef08de 0x23bc442812706c2 0x3d942d8438589f6)))) (q (q (q (w 0xf2c1fcc72312f6 0x16c63bc876d0762 0x14cc4f48a4303f2 0x13ec2378075045e) (w 0x27a42d88a428b9b 0x1db22d8c4fb0a66 0x22da1fcc77907f2 0x254c383865f0f8e)) (q (w 0x10345e283950e32 0x11a41fc8bbb0e26 0x7fc0fc85b108ca 0x22142e687ef09f6) (w 0x7e646b89291232 0x14cc5dd82b306c9 0x1dd412a88b51ec2 0x1c74390897b149e))) (q (q (w 0x1c4c77643658e32 0x119423483f91776 0xfe67bf84fb0b62 0x24a446b81f906ca) (w 0x7e627d88851232 0x21941bb8b21116d 0x327461a45b1926e 0x1c6439087070eea)) (q (w 0x16c42b788b7072a 0x235c2af81f900de 0x24dc27d88851252 0x25ec0ff8f2083f3) (w 0x1c64390836512a6 0x4c41fc807709f6 0x7e440980770b26 0x3ac2af83851066))))) (q (q (q (q (w 0x2464477892911ae 0x8cc44f8937110a 0x24340f6865d126e 0x7e62bd80ea83db) (w 0xa1c29941ed83da 0x22241bb88708467 0xd963ea817e850f 0x5e21c2c7af0ce5)) (q (w 0x34cc5bb43f98662 0x3c9439084f30736 0x396c0b4801b0d76 0x157c16d8ec1025a) (w 0x21522b7c07711ae 0x22dc19f824901ee 0x221448c88d70ade 0x204c4328bc70522))) (q (q (w 0x3b7c4bb8e3d126e 0x7b40fc80eb11de 0x24a2075c1ed0cd6 0x30720f6c91f0af6) (w 0x16742cb81fd165a 0x15be6ff83228493 0x24c22c9c08f1b09 0x39322d8c9291b22)) (q (w 0x30741678785159e 0x24542a381fd17d6 0xcac44d832f1102 0x1734124892c8b9b) (w 0x226c24e8583122a 0x24a4197832b1102 0x23ec498855f0b62 0x18ca2d8c1ed1166)))) (q (q (q (w 0x17c22cec59d0b2e 0x4b453345cd96e6 0x197e24e8c0c8bb7 0x30f2339c4f31835) (w 0x1b7e2cd85991a3e 0x19cc36f857b123d 0x197e494865f0792 0x7f44c68a011839)) (q (w 0x197c2d846738b32 0x288a2d8c8b311f6 0x1b7e19b81611606 0x228436f866d1129) (w 0x248236fc337103a 0x139434f46e38442 0x1a7e0a28a950e86 0x243a3cac66d1051))) (q (q (w 0x7d4371479d8cda 0x1c644d68a290dce 0x3f4168819b072a 0x2a043098ae1020a) (w 0x19b448486611222 0x5840a287950f3a 0x21ea0cdc6df05a2 0x66e19c819b0cda)) (q (w 0x1c3434781e105d1 0x198458d41e185a2 0x22b20cdc19b06ee 0x66e198819b0cda) (w 0x16ba051c4310145 0x110c7a34431885a 0x14841f846df98b6 0x2e8418746e78992)))))) (q (q (q (q (q (w 0xb4407d81030dc6 0xdf41158b788f2b 0x14e424587ac8457 0x1efe021816a86fb) (w 0x1f1e0f781f10c15 0x12b2423c05b0649 0x214624e8d570256 0x1dc573829304a9)) (q (w 0x15b42a3429383fa 0x215622c85f08adb 0xdf22bac6070ae9 0x55c1d3437d8a0e) (w 0x7c0b3492182be 0xadc519496782d2 0x2b440228dce93b3 0xc4427c896702d2))) (q (q (w 0x332433c8775177e 0x1c6438e872112b2 0x11609b8d11072a 0x27e662f8bfd0dd5) (w 0x12aa500ce2b192d 0x3ddc7274a1f9e2e 0x28d60c8836a9467 0x304251fc4e10819)) (q (w 0xeac2624a67856a 0x134c6514b038752 0x254c4ff863d187e 0x1ad435984430efa) (w 0x157c4a7816915de 0x179a269c3cf0a8a 0x5a40b5812d01ee 0x254c4c28c3e9637)))) (q (q (q (w 0x59c35a86b313e2 0x7f44d64b5f8202 0x98c08c4b7385a2 0x46613581eb03de) (w 0x543b583311419 0x1dac0a880110016 0x2836008800b002a 0x16343a48fa50e8d)) (q (w 0x4400580150b06 0xcdc08c4b7592c6 0x21b43168b75107e 0x2d2a08cca0d12f2) (w 0x2dd60f581ef066e 0x160c3bb85a30e91 0x2d6c19c87470af6 0x4644348b750f52))) (q (q (w 0x25e44368a0d06ee 0x466008800b002a 0x168e6f18be11a29 0xddc2d1858d1075) (w 0xcc47348ef2941b 0x4400580150ed6 0x28342c5884a96ef 0x464427886d16ee)) (q (w 0x2c0088b750f52 0x1bc0f0484b802a 0xdd41b887910272 0x168c68a8caf1e86) (w 0xb44113858b0e96 0xce419887470ed6 0x213c42f884b1b22 0x445ba87a90232))))) (q (q (q (q (w 0x21944b180150016 0xb441138a288233 0x4642c188569097 0x1fe63fc811990ca) (w 0x140a3b0c42f0ec1 0x1b9c6c345038ece 0x2d82373c49d02a2 0x15723b3c61f0cba)) (q (w 0x7c60f881eb0b66 0xcf2281c5c10a05 0x277a42bc1791846 0x1bec50e485f88d2) (w 0x173c1f884cc92c7 0x283632a86570c06 0x2f125b0c44f07e1 0x49c1b54b759906))) (q (q (w 0x18aa5bbcc0b05fe 0x9ac6f087c7082e 0x3b3437e4b79893a 0x18aa5ccc2d10dee) (w 0x1f1c1358b790a0e 0x98c5bb47c7893a 0x20fc13581eb03de 0x7be28b853883d7)) (q (w 0x3632131c6631cf9 0x5745b5426b82ba 0x2de616881b296ef 0x2e6e1d583a917a5) (w 0x277a5e9c50f0989 0x2f5e27384e109f2 0x6627580190961 0xa2c2ae82831681)))) (q (q (q (w 0x12dc09b88668517 0x74c1a744b78bf2 0x14346aa434f8a2a 0x2d062838d548bf3) (w 0x5aa5f0c5f5097d 0x12ba418c1691062 0x1f43b44beb823e 0x3ec33a4c0b810e)) (q (w 0x257457585a48ceb 0x25747204aeb93e2 0x17cc31a4c0d93e2 0xa541b88bd69837) (w 0xe6c1ca85350a66 0xcdc70b8b5697af 0x308e66f84b2983b 0x1b1c2c68c1d0506))) (q (q (w 0x13b44ef46c79146 0x316e6bd8320983b 0x1acc27a89ff1945 0x5a44a7846508d2) (w 0x319e1e7855f15de 0x24da646c58d126d 0x176c45d4c978af6 0x23cc03b894d18ce)) (q (w 0x21b42c1858b123a 0x1274481891111be 0x222466f8817095e 0xa0c17982f91a4a) (w 0xa0e49b8c97124e 0x253a179c61114fd 0x14d217cc4f90796 0x25022edc46909ce))))))) (q (q (q (q (q (q (w 0x337c257486d80ee 0x240c016849d042a 0x253447949419112 0x15ec2c58c67924e) (w 0xcac45d8889195f 0x23ca4a0c2f71282 0x250440b4cc78b16 0x249a4a0c8a30d8e)) (q (w 0x17dc50d4cdf8af6 0x337c113830f19ee 0x1ad4359895d12b2 0x3dc0938167106e) (w 0x228c49b81371d06 0x14c06c4a1b9112 0x2cec62d87f3009e 0x160c2f685ef1726))) (q (q (w 0x1d7c07b81e506de 0xb6c55c8da105fa 0x205c6dc8a1b1176 0xa0c4a089e11112) (w 0x24dc45186c7191a 0x127465789028507 0xcac17b88bb095a 0xa0c48888891a4a)) (q (w 0x228c3638817191a 0x160c10e4283926e 0xbf601e8ef085ef 0xbde49b82e705ee) (w 0x1b1e060847f01ad 0x5a23afcc0d0edd 0x250609b8a571562 0x2c4a50dc51b1b05)))) (q (q (q (w 0x29aa55cc46f160a 0x38aa535c227079e 0x15140de4b058572 0x13e423289f49677) (w 0x8b42ea81689727 0xe425745d580ca 0xbda01cc49d007a 0xa0e49b82830b1a)) (q (w 0xbde032804902d1 0x284e03b8a1315cd 0xbc2597c3e7165d 0x128464d4c5b8202) (w 0x326e25084ae991b 0x1bd409a8e4b0579 0xa5437786890cfa 0x97a344c39b072a))) (q (q (w 0x32be1cd8395052a 0x6ba66fc1890355 0xee2588c1ab1622 0x7f459d4cf78846) (w 0x340e2838d829677 0x3c5a689c47b1a7d 0xefc5f54d1f8a36 0x2fae08d84b2877f)) (q (w 0x2a02690c27305e1 0x192a69fc2d10202 0x25ec34f8bdb0896 0x1c6401380fd0092) (w 0x26b454081b309da 0xb445148ae1072a 0x1a7e1bb8d3f0c26 0x2e54294879d0c1d))))) (q (q (q (q (w 0x12b401988dc9a7f 0x7645f58ce102fe 0x23760e9817e8067 0x182455e8c231695) (w 0xf740064b4b895a 0x274425643dd98ea 0xf042594c2389d6 0x39e44b7853c98eb)) (q (w 0x2f6a6b1c66d03a6 0x5845118a5194a2 0x1df44ae8aa89acf 0xcec2c88db09553) (w 0x228432d860f0c3e 0x35d64bc8583093a 0xc54305856d0991 0x183c30f8d750626))) (q (q (w 0x160c24e88a10cb6 0x389c3ab8db08627 0xc4c4a38b9f0a32 0x196c30f849d0b06) (w 0xe2c44543139142 0x162c2c681f88adb 0x160c18988931142 0xc4e3ba878283f3)) (q (w 0x16344a3c58301d5 0x2e7e4508e9907e6 0x3b226bac4f31afd 0x2c0a563c46f158e) (w 0x281e503815b02aa 0x131409683c915dd 0x290a262c49d1442 0x1314279886d1686)))) (q (q (q (w 0x2c0e003812a898b 0xd4441e83f1095a 0x224a5a1c49d0992 0x12b26bdcb9f1aae) (w 0x2d0c6bd8d7f9e6e 0xfcc0b0849d0af6 0x2d0e5cf88931d32 0x224c5a1814b0ff9)) (q (w 0x89c3484d7b973e 0x22645ad8a231b0b 0x346408787a907d6 0x35d46bd84c913ce) (w 0x228c2c6886f093a 0x22845a187fd03f2 0x1ff20fccb9f1126 0x1e2c52643eb9a2e))) (q (q (w 0x57419d4a4d8e1a 0xf6c35c4b438296 0xebc490816b1746 0x12ac68c8db101ee) (w 0x1dc19d849d13ce 0x21bc1f9883f02c2 0x199c2c18e990b1a 0x22845cf889316b6)) (q (w 0x2e7c44981f907d6 0x1514079856883f3 0xf6e2c6886e81e7 0x2a221f5c583112d) (w 0x14446b2483f8c26 0x2a262c6833a9243 0x15ec0958f371079 0x358c24e89e71a32)))))) (q (q (q (q (q (w 0x24861f9883d9242 0x180c6bb857117a5 0x1f4452687ca973f 0x6644e84a4d8c96) (w 0x131c26c860a9747 0xfc2076c0e901da 0x1332263ccab1a3a 0x19454a44d982ba)) (q (w 0x52c6c1460b80da 0x15b609b856c9a3b 0x1dc67e88310805 0x35d649e89de9063) (w 0x3782392c7251f11 0x123468d4d778a0e 0x33560478cd49a37 0x305e2e7851f182d))) (q (q (w 0x3af26bdcf830c99 0x19745ea4d8380fa 0x2dde0e68b769b2f 0x36c627e84650a59) (w 0xc822f6c5ed01bd 0x1d0a6dcc2e302ae 0x13ec2e0893b125e 0x2d4e08f8b52925f)) (q (w 0x228a5aac11f16a9 0xaec2084dc992f2 0x27f608d89fc8823 0x27be40e89d113dd) (w 0x222c3db8c090645 0x162c6ff8a5114ea 0x359c0fc86130af6 0x13cc44a8c231b92)))) (q (q (q (w 0x28846b184c906a2 0x12740a5889f03f2 0x24864908e989813 0x183c510858d1685) (w 0x14bc2708cb49687 0x25ec3708779116a 0x258435986b90d7a 0x2b6c0b54c238c26)) (q (w 0x225c03b8c231acf 0x160c448889910de 0x22342c5857b0b1a 0x248444a81f9093a) (w 0x2d0c2798c090ffa 0x7346af8ebc9243 0xf1c3d4843b02b6 0x34644f384ab0226))) (q (q (w 0x14cc3ed881d08c6 0x7e424e8cb3175a 0x2d0e44a889109e6 0x163443780771acd) (w 0x22445a187790d7a 0x1ff4490866d093a 0x3c32490c58b1812 0x346479b4b43824a)) (q (w 0x357451089e71686 0x2486604849d1242 0x357451080e90751 0x160c49043a99aa6) (w 0x2d0e14d86ee9243 0x1d0a581c00f1605 0xec26f4c239742 0x248444f403b8956))))) (q (q (q (q (w 0x24866178c3489bf 0x10f26afc3c51639 0x228a6e4cf170b6a 0x29126eec4df0a46) (w 0x187c32a8c7d055a 0x34641d489e6855b 0x19741564a45893a 0xfa60ad83e898fb)) (q (w 0x2a226f3c60b0e85 0x15c43068657062a 0x354c6ae8a211b22 0x137c4518c09113e) (w 0x137e1bb87b2862b 0x20522b8c613181d 0x1c4a19cc8870672 0x18d42808bc5085e))) (q (q (w 0x275464f864b0c66 0x1bdc347897b0f86 0x40c33a460d8c26 0x110622086de8ceb) (w 0xa8a36fc4fb1b45 0x33da151c34704fe 0x9e42a684311702 0x157c65143478056)) (q (w 0x1254621892e8863 0x154c49d84c1076a 0x1df4346878b0c7a 0x151427d87c90f96) (w 0x3a122a6ce19079e 0x12424a892f076a 0x24ec5d784c10c7a 0x13ec1e7854d16fe)))) (q (q (q (w 0x1cdc34687c90efa 0x15362a287cb0f16 0x154e1e180a90879 0x37ea3fbca2d0fed) (w 0xd7c180492f9462 0xacc12f49d5842a 0x2a263318da0945b 0x16925c0c1151f2d)) (q (w 0x109c4ef4c0993e2 0xe6c1ca8639052a 0x5aa651cc5f17fa 0x104c2934d5d8202) (w 0x33f454a4da3881e 0x51c79d4e0f974a 0x14cc2708d929c27 0x18ca6c9cdbd0a5e))) (q (q (w 0xfea1c9c39304ee 0x1c4c22285af076a 0x38cc54a4e278b32 0x125c4ef8e27088a) (w 0x327c26084bb092a 0x1bc43758d430f32 0x389e4bd89530dde 0xa7e4a4829f193d)) (q (w 0x3472051c27b0145 0x4845c0427b8a36 0x34760ea8ef89703 0x3202251c4a31681) (w 0xb441fb4b418b32 0x32062e08e7287ef 0x2e4a5b5c1cd16d5 0xaec75b4b938796))))))))) (q (q (q (q (q (q (q (q (w 0x29ce15d8a729c5f 0x3a72176c0fb05d9 0x29943214e3382b2 0x10962128d9a94cb) (w 0x114a12ec25d14cd 0x49c241445388aa 0x120e09985d488ab 0x370a2eac9f11da9)) (q (w 0x2fe44fc425d84ba 0xe8e1d184b693f3 0x31b225bcbf91945 0x28ea533c6650c4a) (w 0x1e4e2cc86ed0f26 0x10325fcc3831711 0x2dba2cec9330b3a 0x134431a4b6f84c2))) (q (q (w 0x19b46d94c6d8c2a 0x366e13985509947 0x370e448866d0985 0x190a71ec50f1aa9) (w 0x19dc69a4e418cd6 0x144429e4e4b86ee 0x32562488c949c9b 0x33de2008cf707fd)) (q (w 0x393e28e81cb1db1 0x7e2734c3c3007d 0x142c29e4e738986 0x32dc2438e309cfb) (w 0x6ca65bc1d31cfa 0x21a45224e83825a 0x3a0c5104e858a1e 0xcd4450851105a2)))) (q (q (q (w 0x22e4742893906ee 0x3a0e4438d3f065e 0x4dc19a8b791141 0x22e474189010672) (w 0xddc4438d3f065e 0x221c69f832f1172 0x2d7c13188349d17 0x16444788581124a)) (q (w 0xcd44508e8b1272 0x3a0c4808339026e 0x221c69f832f1172 0xce62bd8924865f) (w 0x16061bb832f0b46 0x2fac0cd8cb70a85 0x22842c0891b0782 0x14547188d3f066e))) (q (q (w 0x24e429481d30a16 0x332479145818a2e 0x160440a813700ee 0x13cc28b893906ee) (w 0x253419c4581865e 0x66c4fd4339902a 0x14f20cdc5810a52 0x16040cd81d90cda)) (q (w 0x66e69f832f0672 0x22e219cc1d31c99 0x23c469f83310336 0x39f419c89010902) (w 0x1e740e9854303a6 0x4b44d943398a52 0x16062c588f08903 0x162c492894d11e1))))) (q (q (q (q (w 0x24e474289010af6 0x1aec56d81648b23 0x249411383110e16 0x240424e84810af6) (w 0xcbc03b83770336 0xcbc2c88339102a 0x5962c08339102a 0xfda0cdc0711545)) (q (w 0x1c144f88dd30206 0xfde384878d0dc2 0x18144d44481861e 0x2acc7c745919c0a) (w 0x12cc48083af14c6 0x2494450854513ce 0x14a43ce857b1b42 0x22e419c8815065e))) (q (q (w 0x3dc48d88f102ca 0x368477588a08b47 0x246c19c881500ee 0x59445c88f1065e) (w 0x76c6d945a38b46 0xaec7a687f1106a 0x1e746d085a31142 0x205419788f100ee)) (q (w 0x59445c891b0672 0x3e1467b41658a52 0xce619585e6865f 0x5962c5858302c9) (w 0x1acc35e87790dbd 0x23e0478e088b47 0x39ca385c2bb0e61 0x19523cec2e7155a)))) (q (q (q (w 0x10c241ac6250a3a 0x22864a989ff127a 0x35124fdc58d1269 0x5e40bf8ab3997e) (w 0x26443048ce4996f 0xcdc49a45798af2 0x339624f89909993 0x74c46e8ab302f1)) (q (w 0x2376664890f0242 0x2ace6648121196d 0x5ec6a384d5011d 0x1a6405c408f8242) (w 0x1a743d98dd101a2 0x14cc1e887790e46 0x1d45c982bb13ea 0x135427d8aac89ab))) (q (q (w 0x1fc449688f11b8e 0x74446e84c31bb2 0x52445c8d45025a 0x52c48089fb110e) (w 0x36aa26ac9351566 0x2ace0908b530062 0x15e44928eaf0f39 0x23c47889351566)) (q (w 0x221c26a88dd02f6 0x23e664812113f6 0x21a40478b211171 0x23c4f38900811f) (w 0x1c8c3d9408f8242 0x15e60e88e1289ab 0x250a3cec2db0641 0x3de40b547b380ee)))))) (q (q (q (q (q (w 0x162c44f48dd82ce 0x2aaa4fdc8911287 0x28225a9c2b70b56 0x13ec14f4cb78916) (w 0x34fe3088ae29993 0x34aa658c7111961 0x2c6454e4d458cca 0x1c741c7873701ee)) (q (w 0x7543ed8b130576 0x25be73c896e9633 0x16fc2e48baf1131 0x314e1e58c529a8f) (w 0x36ce445894d1d95 0x3a626e3c4fb0995 0xb5c0d94db39b66 0x11e09b80469ba7))) (q (q (w 0x25644a987030619 0x38261e184b28e07 0x25ba5c7c2c9171d 0x358c3fe866d1632) (w 0x15ec465858d10de 0x2c643fe496f87e6 0x232c2c6886f1ac6 0x25bc29e83f30af6)) (q (w 0x177c29c496f8cda 0x2c660e785428bbf 0x20f24b7c96f1d31 0x162c4b788930cda) (w 0x1f4439184de907b 0x250c6ee831489bf 0x135626a8778862b 0xe6c07c8ad9190d)))) (q (q (q (w 0x1cdc418816b17fa 0x1dc439186bd12ba 0xfd429a87790ede 0x7e4446889b07a2) (w 0xfd603b883d112a 0xd240988e0f06fd 0x33f40b58adf18aa 0x20f444a888d1136)) (q (w 0x2e745bf434980ee 0x254c4ff8bfd1492 0xd2435a86b312ba 0x225c44c8b53076a) (w 0x11a423285830af6 0x223444d83f51482 0x22540fc83151126 0x3b2a1a4c077107a))) (q (q (w 0x254c200852b1a0a 0x5ac35c87390d66 0x225418a889300ee 0x15ec46543f5907a) (w 0x12cc07b83f307ea 0xc5444983af0692 0x30da1a4c3db1d32 0x25ec7b28c4d1b12)) (q (w 0x1db4391895d12a6 0xfd630987790ede 0x30dc4ef8c8f0fa1 0xadc4c98c4c9063) (w 0x25be4e28f649287 0x1c4c5e288311292 0x2bec27083f51efa 0x13ec4b0888d1136))))) (q (q (q (q (w 0x20f444a86131286 0x271466443f583f2 0x1dd436f49939eca 0x359a4e2c7190e42) (w 0x313c3758a9500d6 0x20c42d18cfd138a 0x124c24a84971326 0x13ec4b0894307ea)) (q (w 0x224c446889b0c26 0x225418a858d10de 0x194a1fac1f9107a 0x15b44ff8ed11a8e) (w 0x134c399821f025a 0x232c03b8a9d01e6 0x15ec2c589fb1132 0x22341fa88a30cc2))) (q (q (w 0x21bc4498db30692 0x3ce0fc83150b1a 0xfaa0fbc1f713b1 0x19dc22b40f381e6) (w 0x4b44f7434986ee 0x2a541bf868b175a 0x1df43ba82d90c7a 0x1e443c4878f0e1a)) (q (w 0x223444d82271a2a 0x17c07987fd03f2 0x20f444a83151126 0x162c448806700de) (w 0x27441b243f58a8a 0x228c30984fb181e 0x222c5118e030cc2 0x15ec44b889907ea)))) (q (q (q (w 0x1ff40fc80750b06 0x162c448805f01e6 0x20f444a83151126 0x13ac5fd436587b6) (w 0x17f44d28bd887b7 0x115a1faca6b0bf6 0x2dfc1f544df89be 0xc54449873313fe)) (q (w 0x288c2bd8899044e 0xfae07987fd133e 0x12bc0bb8a69188d 0x225c68a89d10f1e) (w 0xebc3ed81d70b06 0xfac20083ff08de 0x22542bd88991196 0xd9418a8893107a))) (q (q (w 0x3cc51187fd133e 0x12be74c83f3103a 0x21c03e8c9b0f51 0xffc23783af0fb6) (w 0x15ec1f588cb0802 0x3a641f984af02e6 0xc54449883d112a 0x5ce07987fd06ca)) (q (w 0x12be0a481cb07f1 0x22642a684571116 0x7e4446889b0af6 0xc544498e99103a) (w 0x1ff44e8883d112a 0x3644451456d81e6 0x160c44b81730ada 0x198457d88a282e7))))))) (q (q (q (q (q (q (w 0x13ac18a88930c1e 0x20f444a81f902e6 0x1a2e1bb83948adb 0x257412883470c71) (w 0x34543c887890dca 0x10041ff8583112e 0x15ec44c88cb044e 0x288c2c5889107d6)) (q (w 0x5cc275856d133e 0x224c07987fd06ca 0x7e441e8895062a 0x11941e58a4281e7) (w 0x26620fcc83102e7 0x2bba18ac4f5092a 0x182c75c83478a56 0x10c21b2c9330d02))) (q (q (w 0x285461943cb93fe 0x32d42d58c4d07d7 0x153630984fb0a9a 0x19622b6c0ab15e1) (w 0x14ca2b9c4cd0ae6 0x45c4a247a988ca 0xe4c27f8792822f 0x1e4e2e086131292)) (q (w 0x1f6e27584b70a69 0x1ff65fe8c5f195d 0x207626089671c85 0x139c29684270c61) (w 0x14b61ba867a884f 0x14ea318c4e70e1d 0x227a33dc517039e 0x116c20c40f381e6)))) (q (q (q (w 0x144e2898b4e8833 0x4a418c42b1541 0x18722fcc4a30bf2 0xdec374483d8052) (w 0x30821bdc61b05ae 0x2fc0e681c5034e 0x7163358538834f 0x335a374c3290bcd)) (q (w 0x1a9408386d906ea 0x9c10386cf0d9a 0x12242dc843c8d4b 0x1a7634e873c8d9b) (w 0x324228fc51f1781 0x20e407946cf829e 0x5b60b68cbe8db3 0x218a437c4c301e5))) (q (q (w 0x89c240488b875e 0xb441fb8de28903 0x260c5588d5c87ef 0x22465d08c2e911b) (w 0x2d02449ca171d85 0x162c40248959476 0x22664b18c5a912f 0x297a240c2d10901)) (q (w 0x63c4f2489b8a16 0x28ca0c7c6250a32 0x341c724489f804e 0xdfc75948a38486) (w 0x117c0df48cb881a 0xb546f7445f8386 0x13c026832292c7 0x27be59080f2934b))))) (q (q (q (q (w 0x2f611d80bd055d 0x205213cc27905e1 0x36f46df49fb811e 0x297e2738e149467) (w 0xba22cfc1030b3d 0x1f2c347868d1e9e 0x14ba54ec6870fa2 0x17dc319475f8ebe)) (q (w 0x2bc60b2890e9543 0x130237dc6fb0c65 0x2c5c1b24a839506 0x383a1b2c10301f6) (w 0x34ec5b44b17984e 0x2d060908b4a9643 0xbaa019c11b0065 0x27c45b34aa19542))) (q (q (w 0x303c5e44b6783fa 0x1d4c4b381670bea 0x254c61387790d7a 0x21725b4c52f0eda) (w 0x13840fc4bc181ee 0x184c57d899312c2 0xd9446e41f989f6 0x13842328743081a)) (q (w 0x39ac29785331b7a 0x1dbc67e88d115ca 0x1dc5b386b50e6a 0x231a1b2c1fd05da) (w 0x314c1498dfb0bf6 0x293c2d085a509c2 0x27c43be8aeb0e6e 0x1dc0fe871b0e3a)))) (q (q (q (w 0x182c5c98742918f 0x13124c9c0fb02c6 0xb407944c580ee 0x2f262c588a8805b) (w 0x2fee6c988d11905 0x1dc4ec8f271eca 0xa4c1ca825f188f 0x1ce439087790b42)) (q (w 0x1aec35e89f10dc2 0x1dc4ec86b50d72 0x323e4f885a08527 0x2b72648c4fb1b3d) (w 0x6f264dc0710576 0x277a657c2d103fa 0xdfc5d643438686 0x1f41d54cbf9ec2))) (q (q (w 0x12b2664c177022e 0x316266bc3371b56 0x38ac0d94c5989ea 0x341e704800c9a0b) (w 0x1aec4ae872118bd 0xdc46e94d3b8d6a 0x4ec1e884c09a8f 0x2a040138c9c9ac7)) (q (w 0xc1407889ad0366 0x4ec44f4d6785a2 0x1a3443082e905d6 0x1f443e5870d0d1e) (w 0x19f2430c457199a 0x3954715813b004e 0xc3c16c82e905d6 0x3c4386868f14c2)))))) (q (q (q (q (q (w 0x362a6c4c2d1060a 0xb4466d4db38236 0xacc4d785ae99b7 0x1c4c51e879704b2) (w 0x192c268842f0896 0x29d45fa863317b6 0x184c66d87c30fa2 0x966168830501e2)) (q (w 0x1e5e07983371681 0x12b22bac04f0ae9 0x7446c149af893e 0x17962f280de947b) (w 0x3ca12cc37704b1 0x48407946838d06 0x296652c86328243 0x9625a0ce2b0619))) (q (q (w 0x196c15642598c5a 0x36006841e8cb7 0x107e30484a90ab5 0x2f9409482fd1b55) (w 0x35c14080b485fb 0x25ac35940b581ba 0x12a64b284ac8503 0x322adc12701e5)) (q (w 0x138c687400d8026 0x2ac424c496589ea 0x1266081806d15ca 0x89609982251425) (w 0x2a545f2c3b10e85 0x360e1bb8a809a1f 0x37026e9c4f31441 0x2dcc11280fb13b2)))) (q (q (q (w 0x3c403b8ad703fa 0x8961688499060a 0x1a3c3c087c314b1 0x5a252cc2e90dfa) (w 0x395c3194ad78c16 0x35cc3ca86ea96e7 0xb4418280f11d86 0x19545cf86568f2b)) (q (w 0x3ca5cfc50f0cc6 0x144447b4335866a 0x37761bb8b789b83 0x14b26c1c2d11b05) (w 0x228c18e452d86e2 0x33c47298abb014a 0x24fc2f38abd02b2 0x73416d857b1076))) (q (q (w 0x188401d84ac9147 0x2aee5c78ca68077 0x294c2798a4515ed 0x378e44486131076) (w 0x9126f7cd190e8d 0x80c0de424580ae 0x37ee78b8baa837b 0x3dc4ed8e630ff5)) (q (w 0x6600c80f29c27 0x3bda561cac301e5 0x142429e4e158a4a 0x39e42a1847b1c6e) (w 0xf0c73f8c508a13 0x7340528b1d1abe 0x12de63684b698a3 0x195a5e8cbd101e5))))) (q (q (q (q (w 0x74c28445df8bbe 0x71624381c48a13 0x3782636cc2b0dd5 0x103c2bd858b0a46) (w 0x31341e0887c9c63 0x29d43248a5f1756 0x21fc43987c30fa2 0x3aac1b986130af6)) (q (w 0x21c40ae8a2109e6 0x127425680f71b06 0x161431589969caf 0xc941208dff04ce) (w 0x395c34782eb059e 0x28842798eab06de 0x360c438815d1666 0x2224209840f0af6))) (q (q (w 0x12b407b88871c62 0x2b2c1434241893a 0x56c2758cfb06de 0x13cc0938cf31036) (w 0x103c24e8de1095a 0x38c444486130af6 0x32343a3462b81e6 0x12741dd898113ee)) (q (w 0x221c12080f30c56 0x10c00e80788483 0x67c0b3816b01ce 0x1e635e86c91416) (w 0x21c409689bd15ed 0x1dd47318167175a 0x21e438e87210cf2 0x1de427c8bac8c57)))) (q (q (q (w 0x259435e8d3b13be 0x21c409b83711c26 0xe6c1b7829503ca 0x206c275862b072a) (w 0x276c0938cf30ff6 0x21e4440887301ee 0x211455a46c981e6 0xa34444894f00be)) (q (w 0x15ec43f883b026e 0x228a4cbc81b01e6 0x265c43888a38656 0xf3c65987d9015a) (w 0x206c23189d310ee 0x15ec43f8bad0a66 0x58421086c901e6 0xce4438499790f2))) (q (q (w 0x207219cc12d026e 0x1db435e8953184e 0x344444089970ef2 0x3cc21086c90672) (w 0x207643c857b10fe 0x19524cbc58b10ed 0x20e41ca836f0cc2 0x134c0e68ac49073)) (q (w 0x160c5de887d08aa 0x20e44e988770cc2 0xce443984fb1076 0x13cc57b857b10fe) (w 0x221c21086c9103a 0x1156120887901e6 0x38ac33082711711 0xcac438839506de)))))))) (q (q (q (q (q (q (w 0x2bdc27c871308aa 0xce4688881d09e6 0x21e441d888110e6 0x108412086c901e6) (w 0x267c5a54455910e 0x3cc22a881d8ff6 0x221c21082410d92 0x1b2440e80f288ab)) (q (w 0x207644384210482 0x21dc5c98a491bcd 0xce4688816913a6 0x1c744a98679103a) (w 0x3cc36484550e32 0x1084443888110e6 0x15ec43f824110f2 0x18d4305834688ab))) (q (q (w 0x2e4c2608be10e86 0xf3c210888110e6 0xac69143479492 0x40c5728ea10d72) (w 0x10343a189330c16 0x2076210888110e6 0x207449e84650745 0x21dc52483cf068e)) (q (w 0xd1e2bd887f13a6 0x2b9218ac4e10629 0x10343a189330c16 0x20e627c87a88747) (w 0x20e43a183a315ad 0x1f0c3e086bd0eea 0x22044398a49068e 0x21dc1e783150842)))) (q (q (q (w 0xd1e2bd887f13a6 0xe8e0b3899302d1 0x20e41d181311039 0x1d744a986bd0eda) (w 0x21dc1e78315068e 0x1084440887313a6 0x2a521a3c57b10fe 0x4d4098837f003a)) (q (w 0x59c0b58bad1416 0x2bb435a876f0d5e 0x7627581010d0a 0x1a43ec847916d9) (w 0x21cc3058a9510ee 0x2b40e68ebc8747 0x14cc23180cb0fb2 0x21cc15883a306fe))) (q (q (w 0x10420984211102 0x167223cc05f0262 0x13842fe8021127a 0x257434282eb05e2) (w 0x1c6438d895313e2 0x348416986ea8b3b 0xe8c3bc868f05d6 0xe6c158829508f2)) (q (w 0x15ec43f859d072a 0x108400e881b0826 0x4c402088731102 0xb4c14a8d748747) (w 0x13841ca839b0bfa 0x254c39082eb1e22 0x1acc35d89f10d0a 0xe8c0b544798d6a))))) (q (q (q (q (w 0x44c3a3847902ce 0x206c1a380f7024a 0x21fc4408873003a 0xd0a1a3c4210af6) (w 0xa5427a84f904ea 0xe6c5d68a0b033e 0x1c6c3b786af072a 0x9d6275868515da)) (q (w 0x1d1a1a1c6611c05 0x341c77783a39b16 0x21cc13a881b0236 0x104c210840f1102) (w 0xe8a40ec3470ff6 0x1284209840f1a0e 0xe8e3fd80f7095a 0x1a4c4cc83cf00f5))) (q (q (w 0x1ee54a867106fe 0x1c8c4ae876d0fb5 0x13e43ae875512a6 0x10c18a8999097e) (w 0x13ac07e807b07ae 0x12b424983a31036 0x17c40e80f7003e 0x21fc210888110e6)) (q (w 0x3a2200fc3470af6 0x2a54740887105a2 0x2204439899906fe 0x2bec444857b10fe) (w 0x185427a8c0e80f7 0x3f4082807b1c86 0x15ec43f888109d6 0xffc450873280f7)))) (q (q (q (w 0xf3c43e83150a9a 0x12cc43b83af0782 0x3dc256849313a6 0x21fc210888110e6) (w 0xf2a1d1c01f0af6 0xffc4f4873309f2 0x1f6418a854d08de 0xf0403e83cf10fa)) (q (w 0x12cc3a38877075e 0x46c68389d31dde 0xe8c13a881d1036 0x103c4408873003e) (w 0x15ec43f84130842 0x115443c83470ff6 0x68a00fc241110e 0x1dbc35785350852))) (q (q (w 0x13ac13a868515da 0x21cc4ed811b1036 0x90607b88871102 0xd1e1a8851b1c6d) (w 0x12744618d55029e 0x90600f824110f2 0xd1e24e83471441 0x33cc4388ddd01e5)) (q (w 0xd1c096815b02ba 0x20ec2918a44868f 0xd1e00f83471112 0x20d21d1cacb01e5) (w 0x18ac1ca836f0cc2 0x3dc557881b01e6 0x2b4403c87c28797 0x1c6c3b787db1ec2)))))) (q (q (q (q (q (w 0x74342840700f3 0x2abc40d84eb0796 0x21e44408873099e 0x102403c43cb81ee) (w 0x76275801d0d0a 0x1e60e481a5038d 0xdbc1c58e0d10e1 0x44c3a380c500f2)) (q (w 0x21cc00e881b024a 0x149421f80f71102 0x65c3308352834b 0x18ac1ca836f0392) (w 0x33cc08a881b018a 0x14940d280f3024e 0x3dc43c83cb1c6e 0x14d421486c8834b))) (q (q (w 0x21cc275801d0346 0x263c07b88791102 0x7635e87790d6a 0x1ad423c84e70d09) (w 0x101c00e881a86a7 0xd4c07986c9024e 0x15ec43f888110e6 0x36a00ec0f710f2)) (q (w 0x3cc3648acb09ce 0x1bec78840db8c26 0x8454e412784ee 0x277c52f867d07aa) (w 0x16741cd8127178a 0xdcc1bc84e109ce 0x184c06d8c9115f6 0x694438888915ee)))) (q (q (q (w 0x4b409b81350262 0x21e400e816702d6 0x15ec43f888110e6 0x9043fd834701ee) (w 0x251200ec01f110e 0x2af45fc402183a2 0x36e330832b05b6 0x6966a788351c6d)) (q (w 0x90620b8519098d 0x3cc1a3c6610985 0x101e2908e368797 0x2222204c01d13cd) (w 0x1494444441395f6 0xb7e16f80f2882f 0x21dc1e78ccf1331 0x339a22ac57b10fe))) (q (q (w 0x12cc30484c38ab2 0x267c66b82fd1322 0x130c6d544c781e6 0x12b430484b305fa) (w 0x21c414684168987 0x127c71b84c30656 0x1fec2bd887f095a 0x253a20bc0f3098e)) (q (w 0x5aa2a6ceff1326 0x49c1cd447988f2 0x24cc08184790b3a 0x138427389df081a) (w 0x184c648837306f2 0x21cc29288891bc6 0x10fc2bd887f1102 0x1046968746824f))))) (q (q (q (q (w 0x10342a6868110ee 0x40c273881b1c86 0x3bfc3a980fb0202 0x220443981271a22) (w 0x10fc279857b10fe 0x185c2a28962824f 0xba413989df040e 0x1a9c368810705aa)) (q (w 0xcc46624207881a 0x1d1c52b88710a9b 0x21cc103801b004e 0x1fec2bd887f1102) (w 0x3c4475f82ea840f 0xe6c14a82070ab3 0x1d54391868f072a 0x12f427584e70eba))) (q (q (w 0x22044398d110ea6 0xe6c14a8558840f 0x3da443b4559872a 0x156437b89531276) (w 0x21fc41d888110e6 0x124c27988790af6 0xcc440c459d895a 0x21dc4388d2d19aa)) (q (w 0x254c4f8893b1ae6 0x21fc41d87190e36 0x12b425084930af6 0x18542708a528c57) (w 0x206c315859c8d27 0x21e4440887304ea 0x36f213ac4f30d26 0x13cc13a84e70df2)))) (q (q (q (w 0x26641e7899684eb 0x16762bd887f09ce 0x21c46b38525050d 0x41c00d87470a9a) (w 0x10343a1807b0d4e 0x1a4c13a80e30b3a 0x22044398207025a 0x1fec21f860909e6)) (q (w 0x12b424984a1024e 0x12b424f8e3710f2 0x7400f8887082e 0x2da203dc40910f2) (w 0x21c2071ca8307ae 0x195c1b7838b1ace 0x10fc3a186610b9e 0x22044398aaf1c6e))) (q (q (w 0x13ac40d84e709c2 0x24ec2fe8b72824f 0x1c6c4a989f112ba 0x329c67842078e32) (w 0x734060847f16d6 0xe6c15882b90fb2 0x1c4c5e28271040e 0x20ec4408873087e)) (w 0x13ac40d84e709c2 0x15ec43f8d0d0c26 0x40f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,51509329287318229683920247373133037572),(6,981900731069595794),(9,119860593524871),(11,119860593524883),(12,63475837256996001871011892),(14,9298280501825806016552),(15,9298280522168046198824),(16,689133216293068933),(22,8412152194057900466201),(23,515044718533180521813973803150),(25,1013411082101039257),(28,14429757573),(29,76472749431397802812129414),(34,2535563673064448460006931931799569),(35,1445703312832929799),(60,8191210138977971642510),(61,9298280532063650848808),(66,1117003218775326857),(71,138550613057660),(74,1117003217700716560),(77,900812294652559497),(78,1482899),(81,1207024624592855044),(90,515044717463179285298995593348),(92,1216014784571498502),(94,71938096854073946101915783),(109,77078208478881051982446740),(113,20771276762517267408893128017310851094),(117,1139536063473451095),(118,8338914727846705537171),(120,1491011),(121,1474612),(133,1116979029519540358),(136,118209647976595),(139,5903665252851260727429),(140,1335449),(142,1031424932129742981),(144,10268876852),(147,347129390983926100565382046576753139687464),(159,140204712927415),(162,548888),(166,7261734054629727131314445433454662),(178,138555177050236),(182,6789217054780443140229),(185,3579091736498683846664),(190,828762947488784520),(194,1270064574820999191),(199,631415616657173125778357067908),(205,1771072099553237975057),(210,9445881495807207997480),(211,67103057689934427164221585),(217,34088551858198),(219,1004389038701052044),(221,76470793797271473399930934),(222,30528992813381748808384517),(226,139103322226893),(240,71946615422695656987404639681611186180),(241,140754468438189),(242,1121500773102297223),(243,140204712976574),(244,17114603727),(245,138550814466100),(246,876646),(247,140754602959056),(248,139103590449315),(251,24741763153925),(252,172884213733456389944582322237235974709256),(258,10773132750418941878293),(259,186344201383636360170811157201816293469820229767307304),(260,732948758531360015135107252228),(267,196266382622740),(268,810742502202318980),(269,1026915284316102788),(270,1026919682362613892),(274,32040260790883575384055833),(277,38387896273771052065546287),(279,3579091728799552012305),(280,93702598165064096694992915),(281,572010485298888759),(288,1148544363515273416),(289,1035923583082487942),(290,1035927981128999063),(292,563008784071827497),(295,6004048859930054122425796314603556),(300,4686036000754431860777),(302,2150158271677774314972788484948017),(303,38085074311363111413989420),(305,140204444491933),(308,77078245444448234050519202),(309,1148536114761842854),(310,53332622934064),(311,102266259734690),(316,1387168612170965012),(317,14698602649),(320,1265581320588156950),(321,17047003262),(323,1144014372185038888),(325,69219341984059482428383380),(326,4685936918815998140441),(329,3133424859191332728320037192084254459007631385),(331,886396201694690895436865437737),(332,1008906931979452512),(334,13208364209364596613161),(335,1720444885033271343),(337,105016045478050),(341,67101360440841615252308116),(342,1153061709319749794),(364,1396163716931960851),(367,12013690932),(370,12101501001654058819601),(374,391842307055493139),(377,1130472232456798237),(379,1261048030455603207),(380,29319661214948087363190792),(381,2576128490155799620174094440710188),(382,12349513861),(387,6493974569610130817159),(393,2924897),(394,563003285842878534),(396,828762948495523990),(407,6652877960071084024494451570294788),(410,136901614182452),(412,616548849656229528212619862039),(417,140204444147865),(418,1148548762098712766),(419,140204444131481),(420,572025878663061559),(421,1878056574447427625),(422,454892702778392617),(423,1013423726082072711),(424,118211594543254),(425,5699666615676275420161756730138644),(426,9224227824150620070045),(427,851279847053607069),(428,1139514621721690274),(429,1139514621251829917),(433,9408978992213727133853),(434,20771337619650505188021661898327269401),(436,138551150149788),(438,279253416688271382),(445,1878070867561734170),(446,1153060607929049303),(447,119687567288493311217205314),(449,1148522920622260386),(450,454900949316927529),(454,140204511453359),(455,328789163828781076),(457,14020966716627682312237),(462,80273342496835),(465,1121500773102043188),(467,887298196832829572),(468,999917325649092740),(469,950348591616016516),(470,905307647808536721),(475,1459208065542299652),(476,1459221259950268420),(478,15369691337),(479,115462211051653),(483,1026932878649892996),(485,140204443902004),(492,807160482324201356930176049158),(493,563003285104361501),(494,8043748802220925706402),(496,127008492937417),(498,1040442027123286151),(500,999917328870793351),(501,1715930838569099332),(502,1035945575865450695),(503,963883583378350223),(504,1035941177416278150),(506,31133049917346786107006998),(507,31133566376633007601950745),(508,9187302795410364612756),(513,12101424440460393652249),(515,8228229759804418359336),(516,9298280527665604337704),(518,15053020595190753755202),(520,31133566412661803815411720),(521,76772988214541004913172520),(522,1720480069539602523),(524,126457260597391),(525,1148536114828992690),(526,38388006882169101574660118),(527,8744788131264694026421),(530,307041169708493862060008423452),(531,114860939934234693262360653),(536,59485508650031222213458178638443257922),(537,126035128835749417312296977),(538,1026935627428962436),(539,140754468610253),(544,13209409044479287631951),(553,4239536171769933726358021562695837),(554,5050815218104476634406525021642792),(555,14093884498192760496183),(558,9445795937860856701104),(559,932349587209011350),(568,9150584977888808198276),(569,262472305868950137102397882384),(570,123708951306400),(571,136354073288905),(572,170158797820741757707687475583432677031944),(574,9445746397715132317841),(576,31133566345106709893292054),(577,3800358072196891090951),(578,110511791513753),(588,3726571094802541256709),(589,1837518131762454546),(593,123709756727431),(594,122060220588179),(595,4685909891718528278550),(596,1153061708313116820),(599,1121496923066540180),(603,940931148534572090232270340162),(604,108202661326193491427246103),(609,101167217836180),(610,64987510873690425371467801),(611,9187235237567327010856),(613,4686035996358532849689),(617,20937876489859058136833828505528745992),(618,194067963387921),(619,124826092304153396034289690),(620,999917328870719671),(622,1396185707164614678),(623,38388006895679899986894865),(641,21103746043025966528323443807335579714),(642,13208332681420103868489),(644,9445881507350603571240),(649,1153061707440578720),(655,1148554259388358860),(662,1751958533391704108),(671,9445849982155896750237),(675,15436906723),(677,75320707457044),(678,9187302805305969246343),(681,1062963875027230853),(682,968389382095954055),(684,6491133676272589314955955927425044),(685,10537312308),(691,1612356293946564646),(694,7674624745370176069774),(695,569514685130579030131716055190),(696,572025878663118877),(697,5172633488774476053746941877870742),(698,8781690626611434561671),(700,828746454008995975),(704,138555176222792),(712,9445881507351677558934),(713,905324690440110213),(714,53332622835774),(719,2150158270771006118239077379776518),(720,169328750534692),(721,1265581320789745743),(722,1387164214124494889),(727,1639370194458083372),(728,7181353014),(738,1648378493358686254),(739,1648386740299874350),(741,127008023109777),(742,633896634412146261481529671855),(746,126034243279441138448408582),(747,77078171616918101954863252),(748,1144045712428351662),(749,1585335794821341257),(751,1153061707440701630),(754,77682302390743850795761800),(755,828762948898046100),(756,17181712591),(757,122106193731482969719513124),(758,9482419175391788892296),(764,1013428127752880263),(767,9408654724793481052317),(773,14647043593583743614985),(774,765085332285319247030309634092),(782,262470492037476336092465086468),(792,973058653721318497156032217154),(795,20937876497285489741964483696322510914),(798,13134644785966536564809),(813,1148557009912316066),(815,118209781948523),(824,1751936540138848260),(825,3948067158065498464297),(826,14499438108649850052614),(827,3137598),(828,3449113),(829,140202833739933),(830,1823994134176776196),(831,3318039),(832,1842008532686258180),(833,84672462872628),(834,1878069770264682516),(835,14093884498193632993367),(836,435607954788804544791999896000321412022276),(837,21475876919),(838,3449175),(839,3547445),(840,69825297047590),(841,68725987065947),(842,3318029),(844,3318031),(845,3481873),(846,2695441),(847,4686036002953455116317),(848,3252501),(850,421967749281364223386256700565464404918293),(853,3252503),(854,8296352310013454361379438493581316),(855,3514653),(856,10293760624173689438274),(859,2629913),(861,3514649),(862,3547417),(863,3318043),(864,3350811),(865,2629917),(866,3394439627832545198100),(867,932333093527847048),(870,1139523418821107852),(871,1040449725516685447),(873,49183504813245866964854251157456994308),(874,3252519),(875,3800452665380647936007),(876,9408969982263881269300),(879,15238595941778422685775),(880,3481897),(881,2150098843603716459575852614696964),(882,3547433),(883,8486470657789723353222),(884,824258247879999636),(885,1783483730447679532),(886,14352044320389790793794),(887,1819512527466643500),(888,1842030525603495980),(889,32038674262801896899411984),(892,1589839394112970772),(896,421967749342159458715783104809592705564676),(897,15237402456538739040278),(899,8376949633909195151592244694401028),(901,279245719435616264),(902,3547447),(903,14499618272979467206722),(904,14794766178158820032578),(905,14942340130748496445506),(906,1148554258851373191),(907,4685936895723636596744),(913,3547457),(914,119997989111268247358480454),(916,3252551),(917,3285317),(918,3318085),(920,279249567927812104),(923,3449161),(924,3481929),(925,1616836251590639624),(927,1878068121400131634),(928,10920936384940078211079),(929,14610298737421724516418),(930,80273342496875),(932,1026900988382969956),(933,900800198816596040),(934,12282208403),(935,9335115446478148223133),(936,1134987379439861884),(939,14430085321),(941,1544804499565822014),(943,4612122919274463797284),(944,269902968640626434001976442908),(947,140204712960188),(948,963850593599782998),(949,819735405523927094),(954,3514721),(955,1035908187637710950),(958,3416421),(959,3547198),(960,3481957),(963,2941225),(965,3449191),(966,3481959),(969,4259959615288764853432646511094318712591237182),(970,6288309580234891915500328847745049),(971,136900473200692),(974,828762948898177174),(975,684627416702812184),(978,1008886589873487968),(979,4501446951832146821140),(980,1585320401457242185),(981,1040432681274671254),(982,140754468692168),(983,1878056574514536489),(984,1121496923267866772),(985,29319919527911915526496276),(986,6247244621162274576897000062631940),(988,247727118509875222),(989,762603103169222970812420751366),(991,1261021641102753799),(994,17114603665),(995,76776087740493725991239843),(1002,88520953921552),(1003,1585335794821365789),(1005,7708187255893969360900892949757981),(1014,1396149973305188390),(1019,30527332516336524392038408),(1020,1335320),(1022,114859759347119225349832758),(1024,15053034108739421585474),(1025,136354073264332),(1032,14093884496543895789647),(1041,1116993323170717828),(1048,1711436586065436741),(1050,140754602909886),(1052,1585320400987480137),(1054,262470492037476336092465086485),(1055,69827377856560),(1056,3579091728801498013704),(1058,9408654726442077364369),(1059,7342659925882862485639),(1060,815240603264663684),(1061,572013781216305193),(1062,1585320401322975249),(1064,968372886401384594),(1066,9445795929614452318384),(1067,614079014723409830200397185172),(1068,14021128846212858519629),(1070,34086538362900),(1071,17614238560735380225243086713983975468),(1072,21104029974474776529288369846882811928),(1073,13134545706772720951337),(1075,140212620182001502745039476981979731525657),(1077,12618144960200965808201),(1078,29319919473868719998050326),(1079,140754199715892),(1082,32947139744644019507281964),(1089,487301963791058876397327453678848872620036),(1093,13134969046239419998249),(1094,238718269987692552),(1095,1121476580557750344),(1096,21103644608692608973194863281422131204),(1097,37783433282871452972195881),(1098,2576140869556192473976843096408108),(1099,136899398795288),(1100,38388006895661207014055961),(1101,1126023616599310493),(1102,262463237744567271133242507268),(1103,846779399837861169223054827526),(1105,41376278303867001348815684265441370152),(1106,17114833071),(1107,14942159953224739758086),(1114,1333121018059104264),(1119,77075810226508334890238102),(1123,53337808882163413455902989872970145817),(1125,67798660490775583349783266487892983825),(1127,99139185689483229163495449),(1128,12987985061900783788040),(1129,140752589668559),(1130,140754468380829),(1132,136349240836228),(1134,123622995624126564679229460),(1136,900803498021822473),(1142,1040432681274720431),(1150,107607384908447333017559113),(1157,12130544221903226470881691335905116169),(1163,210015244632123),(1168,8032705751221024314995693410861085),(1173,707149264069992583),(1175,11843138484485361008665),(1177,15089828501747556081668),(1181,12618036868861838114889),(1183,1121496924677243028),(1184,3209981195944441618440),(1185,563017030408970281),(1187,1139547608345542743),(1188,1720444885033271358),(1189,115465919361872275654205518),(1190,3800421132487614603289),(1191,3468379737509561810952),(1192,1148536116574019785),(1193,3383639),(1194,2810185),(1195,31133308234815862963617800),(1196,3383607),(1197,2287643984011888607240),(1198,3416445),(1199,1715924790651093072),(1200,4612235513113774637133),(1202,436899197472710678),(1203,153933305790469),(1204,423386195406520339),(1205,1860056471401062422),(1206,208915598770235),(1207,210564999929897),(1208,1540282755446104086),(1209,2056340),(1210,140754468831380),(1211,1139537711398584407),(1212,17114521753),(1213,3383679),(1214,4686035998008136097847),(1215,1013428127551529110),(1216,118210990350469),(1217,1387137825643929625),(1218,1387154318519672857),(1219,539799287857172058024212349070),(1220,140204713124076),(1221,1013411082570768519),(1222,1612349146651205702),(1223,3416349),(1224,14094344345),(1226,311992929939422362203222278210),(1228,3579091739247999860806),(1229,122060220711062),(1230,210562987049040),(1231,101715093651496),(1232,1612420065151172678),(1233,17114521750),(1234,855785096552194183),(1235,1148519072331514006),(1236,1148519072331612310),(1237,2892097),(1238,34088417640484),(1239,1794196),(1240,127008023060630),(1241,123709488251030),(1242,137453853434013),(1243,1153060606586691772),(1244,14094541001),(1245,6789217068525882196125),(1247,123709488177287),(1248,140202162593927),(1249,1720444884831944759),(1250,1445725305884565583),(1251,140204712927420),(1252,1715931938080702534),(1253,1992356458997280194564),(1254,123709488234653),(1255,7010469897823791005838),(1256,84122639171612),(1257,13758963860),(1258,9335083925129450070164),(1259,1860020734655873062),(1260,24741763383304),(1262,136349710721076),(1263,262470492037476332793191841836),(1264,103366442524819),(1265,896315842521899142),(1266,7933005284632488460420),(1267,1761428),(1269,13134536684179162431493),(1270,1540278906014343187),(1271,100616186830900),(1272,3416373),(1273,77380661434337277001351325),(1274,3579091736498750930966),(1276,14611532850166615474222),(1277,138550612819992),(1278,1013396238090027144),(1279,3383655),(1280,122105418738546643587923990),(1281,1720444883154198590),(1282,950360688727212182),(1283,1040453574143000708),(1284,140202833739929),(1285,10478313637148706897932),(1286,5192928277476289123064483268444294),(1287,2547774),(1288,136349240819719),(1289,30528070408617471045214230),(1290,3121509),(1291,169882936098908),(1292,4612235508163019046932),(1293,14698602646),(1294,1711437685778554909),(1295,125908712833230),(1296,14899929238),(1297,1121498015665127448),(1298,1396185707164614694),(1299,3375166),(1300,69822679760934),(1301,69827377725502),(1302,311992928758686608703602655273),(1303,139104932520089),(1304,2629929),(1305,58488547095799759462933123253595029532),(1306,9298010288047657279635),(1307,628941247698974383220416757902),(1308,4612235508163019161636),(1309,314470321470415540720478142508),(1310,936832844864520327),(1311,1010196854899879905402200621122),(1312,3579082725450735730696),(1313,3579091732649990471688),(1314,14899929250),(1315,38387896201690914952200230),(1316,12618036865012607426579),(1317,3579082725450735714312),(1318,38387896273771049448300582),(1319,3449129),(1320,572025878461775927),(1321,563017030140936284),(1322,563017030140919888),(1323,169328482099236),(1324,4612172462716038299684),(1325,828762948898160788),(1326,12618144956902162448454),(1327,2576175538225075449395465035399212),(1328,1396149973036736550),(1329,13134536697924198768681),(1330,77380587570812984449597621),(1331,140203236532443),(1332,3514711),(1333,31133049917338539434254358),(1334,10920927384338698674214),(1335,29140413972516),(1336,1396185707164639270),(1337,279245718563242001),(1338,208915733127260),(1339,563009333559525456),(1340,1860038328989663302),(1341,2891838),(1342,53332622934078),(1343,563017030140674077),(1344,34088417640468),(1346,1148555905367113890),(1347,68727664902206),(1348,1148554809278128309),(1349,16845930644),(1350,3514697),(1351,2695465),(1352,24181209932205710035435528),(1353,1067478469435760772),(1354,1787965337157812228),(1355,228700096462856),(1356,9408839379524223475862),(1357,1261030437330010129),(1359,115457101795687044351639596),(1360,14020912673431214268436),(1361,1771072099553237975048),(1362,846777897297813668),(1363,14130701413051953504329),(1364,1878069771338817604),(1365,68726725247024),(1366,141303955308668),(1367,17114554525),(1368,2531609),(1369,828761847507263621),(1371,1337624621243465764),(1372,436899746289098769),(1373,62871005538427247334113413),(1374,828761849185280148),(1375,2695449),(1376,13209454080476299665487),(1377,846777896961876020),(1378,756683907134595081),(1379,3579082721599223398417),(1380,3579082725447514095624),(1382,1720444882952634419),(1383,1761301),(1384,1585335794821341201),(1385,140203706245310),(1386,1261038134985170951),(1388,1002816059322052934992117514246),(1389,1720341),(1390,26389956968456),(1391,1261048030589820950),(1392,69827377725495),(1393,1148555359906676919),(1394,1261037034399662085),(1395,10920927384338228887560),(1396,34088551882790),(1397,15385147562958699012137),(1398,1927609366165757972),(1399,2951807853050911178760),(1400,138555176222816),(1401,15369142405),(1402,89464237222577360865640473),(1403,9371909852130196578344),(1404,137454121574547),(1405,572025878663102551),(1406,801727055402270867),(1407,15101255863),(1408,140203706269883),(1409,810733705035423879),(1410,14905446627756126642193),(1411,7674552683927042113669),(1412,1071983720074371111),(1413,1212563),(1414,986391683225854100),(1415,14094147737),(1416,76168968238295280820322444),(1417,21475172369),(1418,76169374120719644240347284),(1419,8052963448264860111174443603304473),(1420,140752589553821),(1421,10331005444226245926920),(1422,14430011540),(1423,1121500773102272665),(1424,3578997150459067965457),(1425,10920801280799883444249),(1426,15237506057473788264470),(1427,936844940499099784),(1428,1616862093402554462),(1429,1040435979809603719),(1430,196271215165548),(1431,1040455223410835663),(1432,123709756727494),(1433,14430027926),(1434,1117010917370028164),(1435,900799093062967305),(1436,1153061709118447806),(1437,31133566403653505653219348),(1438,60150848751903525773131908),(1439,69521425950597087591841926),(1440,122112945239815046994165782),(1441,14905469169393964777511),(1442,15237474527328594370598),(1443,31133566489232894025179177),(1444,6789217068524942598277),(1446,12101519029247312207942),(1447,1153045214564835488),(1448,8377090783557520657217196267331657),(1449,563005484932898857),(1450,10268778629),(1451,846777897163571353),(1452,8781474434586324025489),(1453,16980582584),(1454,906280312266797301755026128942),(1455,31133049917337438513209366),(1456,1035942826683719814),(1457,115461875736729),(1458,1013430327111630998),(1459,229254952820777),(1461,67102135271651103778979985),(1463,138551150108828),(1464,1992356458997481521156),(1466,314468810091802611547632033836),(1467,67103315912816914985099409),(1468,34088551882774),(1469,8301827554674377588872),(1470,6936718953624775065733),(1471,13208332683068834390054),(1472,99515802632216),(1473,2302014),(1474,1121500773102297241),(1475,1720444885033402430),(1476,9445881505702812680354),(1477,140200014946457),(1478,1130533264211607716),(1479,102266460979345),(1480,140204713124047),(1481,436896997912944662),(1482,139104932864184),(1483,1121496924677243037),(1484,93393320049403090404974596),(1485,9408807840581996822660),(1486,2150190453584585897409895756611588),(1487,9408960997608574746814),(1488,14647012062339038109700),(1489,86321931657268),(1490,1261030437598470149),(1491,13208364209366676987945),(1492,1148544363783618662),(1493,1761476),(1494,1585335794821480477),(1495,13208364209366677250121),(1496,139102919516317),(1497,25994340335139282386731012),(1498,69827176415294),(1499,1117010918779699332),(1500,69825297104955),(1501,1585336894333083677),(1502,77380661294716892325626013),(1503,1396149973036507155),(1504,81917777223702),(1505,846844682422641374280125177878),(1506,1819524075560099884),(1507,1153060604975890594),(1508,136901412061238),(1509,108313439338637),(1510,13134536697924534214661),(1511,14094344349),(1512,14429691956),(1513,1148541614467727558),(1514,140754603188429),(1515,58492522495126516876928237622786449452),(1516,13208332681418425950249),(1517,1720444885033271351),(1518,2951807851951399550984),(1519,4685909891718528278553),(1520,1540298698364862486),(1521,140754468503740),(1522,980480551374888635134881865794),(1523,136354408882380),(1524,136353871896759),(1525,13154623641),(1526,11437373169107428777991),(1527,62871559003799854209179781),(1528,14094467093),(1529,12101519016052702519301),(1530,25503432811),(1531,68916520251368112685056157),(1532,9445881505702342918306),(1533,36998185572564990936971705281908684104896126222344),(1534,208915598639163),(1535,74961075566961964667256977),(1536,31133566403654604560826376),(1537,136353871487108),(1538,1720550988039798831),(1539,64983341896018968130560008),(1540,1878056573507878953),(1541,7895895594564756512854),(1542,1878069770264682532),(1543,563017030140936221),(1544,262470492148165809933201719312),(1545,140754468380845),(1546,2804229396311583113222),(1547,140204712845519),(1548,1153061709319749815),(1549,208915598696540),(1550,20771337599841348607198328976205774877),(1551,12654930343813439741990),(1552,936844940499099788),(1553,2150158270771006118240176891420676),(1554,1711436584656273453),(1555,1540282755445891091),(1556,1612345298024325127),(1557,1396172513025081391),(1558,3456759802610970293228846808983953707041439748),(1559,119688342092277903713206338),(1560,1396220891536703526),(1561,1603340847884836932),(1562,8032705751221024315005589015511069),(1563,63473212927221098099327446318045315116),(1564,968378385771675814),(1565,9445872479811256221844),(1566,210015244607582),(1567,12618036865013211799574),(1568,124825391327875845084078121),(1569,1612345298225651719),(1570,14429618245),(1571,32156693779074956911474270014088737384130859532313),(1572,12618036865012607639574),(1573,14094897809210108289103),(1574,1711436586065633325),(1575,21475876923),(1576,64987363763650933545902213),(1577,12101501009351378804744),(1578,19949194611138482535448580),(1579,108312969494662),(1580,1540284404982276118),(1581,1387137824704405529),(1582,1333088032240345093),(1583,1711543788650594349),(1584,1148555359436914878),(1585,10920927381589449711621),(1586,732917933985686871803571765256),(1587,628943060570866151695617171481),(1588,14094897809208564785231),(1589,118210654806173),(1590,980542206776214957758718820396),(1591,14093884496543492988990),(1592,1711436584052203597),(1593,55011880739633654970171446),(1594,15369609364),(1595,932341890627543180),(1596,17114833084),(1597,855784546460033047),(1598,140204712902818),(1599,269902968788186869195566759980),(1600,4685936919365754150934),(1601,122408425186410819356295234),(1602,3579091732646768836616),(1603,1819512527466668073),(1604,140204712566957),(1605,981902380337037398),(1607,229252134248484),(1608,572025878663061566),(1609,572025878662799389),(1610,8301823051074750234764),(1611,17047543934),(1612,118211594543305),(1613,22541666271249),(1614,14647106643980540108804),(1615,1720444885033402462),(1616,7564011834922329342097),(1617,136904298463377),(1618,1540282755446136851),(1619,7674638256168252850309),(1620,21475205137),(1621,140202431144134),(1622,1747456585514975276),(1623,30528992813382848521510932),(1624,17614096554156082120619024945135108102),(1625,1585320401457192977),(1626,7748194942240954539450896461873196),(1627,140202833682585),(1628,756688860172288040),(1629,139105000063201),(1630,139105000005857),(1631,8032705750616561405194426137460765),(1632,15101255833),(1633,31133418946813199999639560),(1635,139654687866952),(1636,4279989567306056674019465418129553),(1637,999917328870596761),(1638,4686035998008270110749),(1640,6789217058628868120709),(1641,7932991765588678590617),(1644,8486470663288422318214),(1645,1950092727203307561),(1646,101165338599559),(1647,720662261975376012),(1648,828750302635262087),(1649,4612122919274464075798),(1650,14698324121),(1652,62870636653085369849487496),(1653,14698446996),(1654,1121496924476006553),(1655,55616491367525793297211525),(1656,824251100920053800),(1658,12618036868861838041110),(1659,99143871148959455724503044),(1660,8377105639140408215795171444056137),(1662,1261055727171215367),(1663,33249260510085932839911446),(1664,1544791303614152742),(1665,123709756727446),(1666,14905446623357744545814),(1667,119860593066117),(1668,1117016417277452492),(1669,118210789040263),(1670,4685936917166730846270),(1671,17614319690372887953074616392818409476),(1672,563003285842878486),(1673,136904298971343),(1674,108202661339699891323461673),(1675,14429692057),(1676,1720453),(1677,1153061707440529553),(1678,1013423728363749521),(1679,1031446924644434117),(1682,16711950520),(1683,1153061707239112879),(1684,1117019166727536681),(1685,140752589668553),(1686,13490167941),(1687,123709957996689),(1688,3854113441943198152676959230550089),(1689,139103322226833),(1690,1720444884832075831),(1691,8301967182757513920662),(1692,1153061709118496990),(1693,154489773064237),(1694,1153061707440578750),(1695,1148548761762848891),(1696,1013411083510292628),(1697,2576128491667288936085707345477676),(1698,140202833854665),(1699,3959873558),(1700,1860043277530087462),(1701,125908175454341),(1702,1153061708313141438),(1703,140754602811582),(1704,4685968444013859700798),(1705,14899929286),(1706,122060220809351),(1707,1761413),(1708,7563957791726800871560),(1709,69521425950599287018160262),(1710,1261037034668236808),(1711,125908510998661),(1712,118211594215559),(1713,12617996332615961337863),(1714,140752589668509),(1715,1787976884983095349),(1716,1153061706232332450),(1717,1139541011276013700),(1718,1616862088905768998),(1719,1261048029516054545),(1720,16710697027),(1721,169328482099220),(1723,8486515704233505439944),(1724,1153061707440644304),(1725,115465919361883271307444302),(1726,14429888665),(1727,7748443244663047118980),(1728,824256599484973119),(1729,69822679785492),(1730,572013783833567273),(1731,122060220588185),(1732,130870131137938629398536230),(1734,1148518522240155798),(1735,17114833125),(1736,17114800312),(1737,58488567378209363114513462012817031212),(1738,15385147558008279416877),(1739,17114833101),(1740,6789090952341408063624),(1741,13134568224772871036973),(1742,31133566520765789206003734),(1743,69827377741886),(1744,140754199961781),(1745,1144037465621446861),(1746,140204377366732),(1747,1261030437329993745),(1748,1148555359436914863),(1749,950360688592978068),(1750,7010555477762455486575),(1751,140754602959001),(1752,12987079838376689000521),(1753,86321931550855),(1754,140752589103249),(1755,1153045214564819104),(1756,968375087236694163),(1757,15235317908),(1758,193520556818509),(1759,307041169708493860410606764060),(1760,1026944425064693846),(1761,9187491968584946090036),(1762,8412679160296561352741),(1763,4686035998007800291353),(1764,8449590684840776802444),(1765,6247229765881803170348101124898822),(1766,1008926177124515936),(1767,262470492037476332790507159556),(1768,1819630178432114729),(1769,14429634655),(1770,140754468831411),(1771,103915929854108),(1772,13490135173),(1773,115461875736709),(1774,69822679785494),(1775,10920927384338698674184),(1778,2150158273491163044391432973639684),(1780,2150190453584401461496005454520324),(1781,140203236532407),(1782,732949363068065805943653335046),(1783,945848290523529256),(1784,9334836216703174738065),(1785,10920801280799883444241),(1786,7932928714642595979400),(1787,100617461989529),(1788,8412539555860442194052),(1789,125908712874190),(1790,124826276812127629019258942),(1791,1035941177416278183),(1792,1387164214124453908),(1793,140754199961753),(1794,1153061709118447799),(1795,1153061707439792191),(1796,13758529669),(1797,454892702644117512),(1798,391847256133115929),(1799,983009019209995691254937231378),(1800,15237474523479968129046),(1802,9408771827179080302737),(1803,1466516),(1804,38388006954235494054682697),(1805,32644723813294625893433412),(1806,732876825526582012090662428678),(1807,1387137825308483604),(1808,10920963408737201324040),(1809,7305658333200229924999),(1810,732917934022602877949127720968),(1811,309073252423276170384538187657179788771233073170071596),(1812,855785096552431751),(1813,1819512527802261548),(1814,973052910991602402545413726274),(1815,184667377609375761),(1817,557130448407167381872800047239),(1818,9445881505702410117273),(1819,981897982156013608),(1820,262470492037476332793191866409),(1821,3800421130838347161625),(1822,1148541614467727495),(1823,140200551743650),(1824,139104060448956),(1825,262474421489161483201370275844),(1826,1603338098971279396),(1827,756693258352263196),(1828,6494042131851214160008),(1829,69827176546359),(1830,140752589611168),(1831,9408825870374407446678),(1832,14315123785353289572356),(1833,105015642783906),(1834,1387164214124494893),(1836,549700692219197857197966205078),(1837,136351724003460),(1838,31133566489237843035340822),(1839,21103644603738430964414112925221240876),(1840,136349710737540),(1841,1261055728110739476),(1842,7674764365205163180177),(1843,136354543165644),(1844,7563903741933061734533),(1846,307042075775561167789715668996),(1847,172884213794315999365151217887529065201710),(1848,2951807853050911162376),(1850,762603104460553606615871422470),(1851,824256600089084054),(1852,140752589529248),(1853,34086538346504),(1854,140752589643936),(1855,986376289861664908),(1859,7674777876553801015432),(1862,9445872513895646904477),(1863,6493961058811382956168),(1864,3984960646211910934569),(1865,16710942820),(1866,136901412290614),(1867,8818399452329718177942),(1869,837764099563708551),(1871,981897982156275784),(1872,238710573137821704),(1873,1153060604506030237),(1875,1892424),(1877,572008833883742228),(1878,1153061709319962807),(1879,38387195238940657974698025),(1880,67102135271651103980306574),(1881,1585320401457242129),(1882,1121496923267866760),(1884,423386198627786759),(1885,29319919473868719998050324),(1886,7674566190327542120583),(1889,1387137825644060713),(1890,9150274191577006022788),(1891,139100570427549),(1892,1261048029516038161),(1895,9150409305613543809165),(1896,1130507972356915350),(1897,1148557008099885213),(1899,1148557008301367458),(1902,1153057859149897888),(1904,1878056573507805204),(1906,3726571094801937276948),(1908,139103120875677),(1910,1819630179841818668),(1911,1286291),(1914,1540300898059345987),(1915,8191286718314249896081),(1917,62568921720526574835605640),(1919,3468379728163712974868),(1920,1139548711078707401),(1921,107605761594955099728412677),(1923,139103322087625),(1924,175926021578769),(1925,169328750534676),(1927,1116979029250982020),(1928,1441321209106374676),(1929,391843407707971604),(1930,1333105624627838993),(1931,125908712800453),(1932,9445849982156567838877),(1933,188022797295683),(1935,1771072098453726347272),(1939,1819630179841818665),(1940,125908243038405),(1941,89070240841860),(1942,14631420108),(1943,16980385952),(1944,16980385945),(1945,1139537711398125655),(1946,122406174444905658178486278),(1947,6641530511650326749316),(1948,1387164214258737193),(1950,1794244),(1951,75567014310889463180001434),(1952,391843407708004377),(1953,255046176679795866753950859272),(1954,3468379728163981434902),(1956,10330568524684251570193),(1957,1117002668414541833),(1958,3726481016211514793992),(1960,9445872507300859060397),(1961,15200572009439448866836),(1963,238710573406298120),(1965,138004011778248),(1968,1585320400316342301),(1970,175930383654953),(1971,175925551816745),(1974,515045625780947561594479673489),(1975,5152286701149666038394332898271368),(1977,13209454080476500992079),(1978,169334790332452),(1981,1261037035473543173),(1983,21475205161),(1984,68916298890444174362026125),(1987,1365185175439622160390),(1988,99143871148963304418385990),(1989,446468079699696563647250176208109058965570),(1990,15089733919008555704326),(1991,99135717629532080812924953),(1993,1143996227424518168),(1994,855784546461073543),(1996,122406174444903459155230726),(1997,12618036868861837647879),(1998,124825649622825273462874167),(1999,1033125767164584837124),(2002,4685936921012873895977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81c13ac9af1c6d 0x222457b8d0d050e 0x15ec43f8877024e 0x228c562412790f2) (w 0x2bdc265894f10e2 0x21fc43b83cf1112 0x81e3fd88790af6 0x118c0e688451d0d)) (q (w 0x253c4fa805f158a 0x91220bc3cf1076 0x294055845319e2 0xac470a80d501ba) (w 0x1c8c1ca839b06de 0x17c3058a490eba 0x15ec43f883b10e6 0x21dc1e78aef0182))) (q (q (w 0x2bba06ac57b10fe 0x21fc43b83cf158a 0x91620488790af6 0x14ac12281cd01a9) (w 0x81c5578e37082e 0x1fec19c8b930e86 0x21dc09380f3098e 0x15ec43f888110e6)) (q (w 0x102443c807b003e 0x206c27384e1003a 0x3562c5888709d6 0x49e2d4846d14ed) (w 0x32e2103c58b08a9 0x267c0bf81791566 0x16a4352424581e6 0x1a14606863918be)))) (q (q (q (w 0x1dbc391870d12ba 0x21dc23485350ef2 0x21c40b088810b16 0x105e72382450f62) (w 0xdbc229c6611a9d 0x105c1bf8d6708ab 0x2204439820715ee 0x9143d8887110f2)) (q (w 0x3832103c1991c8e 0x1fec57d888908aa 0x7400f8275040e 0x221c06a840910f2) (w 0x21c41c58452848b 0x9d457d8889048a 0x221c00e80d5003e 0x31da122c40910f2))) (q (q (w 0x1f6413e8285039a 0x21c430280450602 0x19445de836f1c7e 0x173c330845301b6) (w 0x11641d888110e6 0xce40228af701c5 0x81c3fd824501e6 0x21fc00f887304ea)) (q (w 0x102443c807b0af6 0x11606a8887003a 0x114c328836f05e5 0x338c57b85cf0cc2) (w 0x1c0c38c40e390f2 0xdbc1e78207872a 0x162c32a887110ee 0x20ec312866101b6))))) (q (q (q (q (w 0x38dc209857b10fe 0x36e43c833901c6 0x367c1b78b85050d 0x1fec1a3888915ee) (w 0x31b206dc0f301b6 0x17dc30b8d6712b2 0x29fc43882710e32 0xdbc1c58e3f072a)) (q (w 0x20ec4408661034a 0x36c209857b10fe 0x354022881b10f2 0x7c00e840900f6) (w 0x17dc540401d910e 0x16e4720401f94fe 0x1ee08f8e08808b 0x39d206ac66503dd))) (q (q (w 0x3b2475c86b513e2 0x2bfc0ea88790fb2 0x21dc43e8eab06f2 0x14e42c5858309e6) (w 0x2204439866d0a86 0x20d206ac0d51112 0x40478840db8716 0x6961ae80f281c7)) (q (w 0x3ca0f7c21301e5 0xcdc079420b8416 0x91617f80f28427 0x3ca13ac32b01e5) (w 0xc0c079427d8602 0x4ae173812a85e7 0x3ca091c12301e5 0x454079410d821a)))) (q (q (q (w 0xbd617a80f2822b 0x3ca094c12901e5 0x83c07942ff8666 0xc0619380f2841f) (w 0x3ca181c32901e5 0xb7407942db85b6 0x84610880f285bb 0xd0210ac21501e5)) (q (w 0xb9c19d432785ce 0xcae173833c8653 0x87210cc2e70431 0xb9c1b4421d85ce) (w 0xcde17383668667 0x3ca19cc36101e5 0x2644079433b86be 0xd0655280f2867b))) (q (q (w 0x3ca1a3c5e701e5 0x24fc079435786ae 0xd7e5c580f286bb 0x3ca1b0cb6301e5) (w 0x2c540794367957a 0xd661ac80f286d3 0x3ca209cb4901e5 0x4440794417979e)) (q (w 0x115642480f28223 0x3ca236cc8901e5 0x27407944c797ee 0x167661d80f2813b) (w 0x3ca2f3c9bb01e5 0x260407941e583ca 0x1a9e52d80f28c57 0x3ca364cd7d01e5)))))) (q (q (q (q (q (w 0x211407946d1972e 0x1d1e60980f28df7 0x3ca3a9ccd101e5 0x278c079481991aa) (w 0x21166ed80f2903b 0x3ca424cdf901e5 0xb9c6eb411d823a 0x17fe2ff80f29143)) (q (w 0x3ca451cec701e5 0x175c07948c39dae 0x23561738f328baf 0x3ca49eca6501e5) (w 0x2c6c079493f978e 0x258e6d080f2928b 0x3cda4bbc2e712ed 0xb9c428498185ce))) (q (q (w 0x215e173885690a3 0x2c424c8cb5701e5 0x2784079499385ce 0x26ee1738d7e932f) (w 0x3ca4deca8901e5 0x2e0407949d593aa 0xb9e1738b0293b7 0x3ca4f0cce501e5)) (q (w 0x23c079479d8f3a 0x278e63580f2811f 0x3ca4f4cdab01e5 0x27ec07949f79bee) (w 0x1ba637480f293f7 0x3ca0b6c16d01e5 0xbf4079441f883e 0x3ce26180f285fb)))) (q (q (q (w 0x1002261c48901bd 0x3572200c2531612 0x257c50e4a5b80e6 0x34b4787495f89d6) (w 0x299608f8af2943b 0x1c744a98679162d 0x1d0c7938a838e32 0x13a427184fb0e26)) (q (w 0x2a5445389689513 0xdcc5e286eb19fa 0xe547bf8f65174a 0x13ec54489c50b46) (w 0x2eec6de8c369513 0x1af42d1897b0ef2 0x2a767b28f7f0d66 0x248a552c0f912d1))) (q (q (w 0x30441b78f7303ce 0x3ac1f98b13072a 0x235c4948d8f1232 0x14cc6de84e3048e) (w 0x24dc5d689350a5e 0x1af454e89ff0ef2 0x24a45418e0f0d66 0x303a0f3caa511ae)) (q (w 0x257455045f58bea 0x199459c4a8393e2 0x2a0c38d839506de 0x184c49b86110202) (w 0x1f0c31c84eb121a 0x260e2fb89830d1e 0x236254ecd191301 0x2d940094aa18b16))))) (q (q (q (q (w 0x5a559c3e312fe 0x1d5c074897f1a06 0x26fc3158aa0802f 0x3a468c812a81d3) (w 0x2aca00bc49d002e 0x1fe425583a7029e 0x12740b08dd9021e 0x122c4e640e98eae)) (q (w 0x127425680e9002e 0x3a615d8716802f 0x36da0a7c4e50a05 0x17ec5ec4503839e) (w 0x366a185c9ff0616 0x1464328462b84ee 0x1e045e646518c4a 0x31fa38bc6fd1732))) (q (q (w 0x18cc40884e709c2 0x2eaa4bfc6130c6a 0x5c7208d571ad6 0x2a860fa8e20937f) (w 0xddc0d985f71c95 0x1dbc6278c469567 0x2d9c471871b0e6a 0x1d045478cf6956b)) (q (w 0x1dc396867d07a6 0x3c9c2f5892e8e5b 0x3a8408180fb0e5a 0x25744bf45eb80ee) (w 0x1cb638c871b12f6 0x18d4319842f0b5d 0x24be6418d928b5f 0x1f0439b877517f5)))) (q (q (q (w 0x1bc43cc85af0f7a 0x1cb47b28f27189e 0x184c03b85eb03ea 0x3ad40878c0a8b5f) (w 0x2c4c3f181d107f2 0x160c47b8b670e36 0x162c55a43f98292 0x201c46088fb03fa)) (q (w 0xfe642588ab07f2 0xfe42f5c58311ed 0x277a1fcc8ff10f2 0x15ec47f472d9896) (w 0xfe61fc879991f2 0x218a3decb9914ad 0x1e04011c2510046 0x3ce437e8b990dc2))) (q (q (w 0x380c45547c1844e 0x21e46e2866d0f82 0x163447b857b11f2 0x16343cb47c191fe) (w 0x159a3cbc8ff0f82 0x159e52685f71ada 0x1f0611383771499 0x1e5e47f85830f2d)) (q (w 0x39424bfc58d11fd 0x199c4374a4d8a5a 0x2ad62c588e2951f 0x11bc55a4abd91fe) (w 0xe6c39087750a62 0x7443f182bb11fe 0x209c275897f10f2 0x2ad63cb88f50396))))))) (q (q (q (q (q (q (w 0x25fc42783f913dd 0x38d2427c79711ea 0xcc442789030cc2 0x213e55a84f311fe) (w 0x13ac5708d911205 0x209c42788ab11fe 0x2ad63cb88f50396 0xc3c38085f31851)) (q (w 0x30340fd86351b2a 0x2ad410982d10d0a 0x1c6c4ac89ff12ba 0x22ac113839b0e32) (w 0x230447d84eb109e 0x23d447f857b11f2 0xaec0e588270f2e 0x25fc43c81d10fc6))) (q (q (w 0x16246f988e2861f 0xd3438e88f7149e 0x89c16882bb1626 0x84c455857b11f2) (w 0x7443f188ff0662 0x24045ad897f10f2 0x23fa187c8ff061e 0x1c5c79c4589945e)) (q (w 0x2af42c188f70a8a 0x21e447f857b11f2 0x16262c488ab12fe 0xa5a380c34311fd) (w 0x25644ff8a6106e2 0x3a4479c85ab0dee 0x23dc38088ab044e 0x21e447f857b11f2)))) (q (q (q (w 0x162448083f91206 0x160c4bf879711ea 0x3dfc17d429791fe 0x240217dc3951eca) (w 0xfe647f8297151e 0x23d427589d101e5 0x23fc109897f0f2e 0x28a41e5890281e7)) (q (w 0xb3c16d88ab044e 0x23e44bf8879052e 0xf2a2c4c8ff0af6 0x2122380c8ff052e) (w 0xa5c109830f0826 0x23fc2c188ff12fe 0x2b84455430f8b12 0x3cc3808903061e))) (q (q (w 0x2112079c29707f2 0xb7c57e4297878a 0xfe62758684861f 0x36250849f0019) (w 0xe6a02cc059108d 0x26a445b425d84ba 0x383c07c88dc8827 0x3e32380c6790b13)) (q (w 0x294a38bc8dd19fa 0x211e270861509ea 0x212627086150c69 0xbc2427c9850975) (w 0x263c4f8819d004a 0x67673c8e36804b 0x6724c7c6651a79 0x7bc13e419d9cfa))))) (q (q (q (q (w 0x85413e49d1834a 0x1bec0528c7694c3 0x101e28d8406956b 0x37ba55ec58b1109) (w 0x1274264815b02aa 0x153c16a8e6c8993 0x1dec1758e011e06 0xdbc02c454f8dee)) (q (w 0x25ec4e1864d10e2 0x18ec17a86110a9e 0x199c5ad8dd50c86 0x3c5c21c887d0a8a) (w 0x12ac02080f7075e 0x22241f88421095a 0x148c28d8521080e 0x127443f887309e6))) (q (q (w 0x15ec26488770c5a 0x20ec5228abd110a 0x2e7c0da853c880f 0x6d628786631346) (w 0x21ec288883b1489 0x101e44284070812 0x3dc1fe8abf1d91 0xf3c25584ad075e)) (q (w 0x1fec3ec8ac5001a 0x754231848710ee 0x14f429c8d2b03a6 0x21e42bd887f1a26) (w 0x1026442866d080e 0x101c43c858b128d 0x102443d801d0993 0x13244424409910a)))) (q (q (q (w 0xba434f889e8993 0x8b4347868d1ae6 0x252452387d10f96 0x220444482870c26) (w 0x1024279840710f2 0x221c442857b10fe 0x142443882d10992 0x21ec0b08e0310de)) (q (w 0xa1e44284c9003a 0x102427984cb1111 0x1fec203887910e2 0x145c2648887050e) (w 0x132400e887b0812 0x40406a42e9910a 0x67429b81cf1036 0x1fec17489630a2a))) (q (q (w 0x7443d8409050e 0x21ec33688850992 0x7644284c9003a 0x31fc43a844b122d) (w 0x316062805c81ab 0xe6a0cec443096d 0x145423e40cb8196 0x23bc67a88fe850f)) (q (w 0x101e283880285d3 0x204a204c3351729 0x102431f8603067a 0x7cc5e0859c8887) (w 0xc3618685fb0aa2 0x1e1223ec377141d 0x11f418683770efe 0x4dc48c893706ee)))))) (q (q (q (q (q (w 0x190c4e385a711fe 0xc3633584430812 0x102443288c3126d 0x204a221c39506ee) (w 0x2194461447d8812 0x2f0c28085c4896f 0x24dc1bb896b1566 0x21941ac8291096e)) (q (w 0x254c4ac81370812 0x19e473188a70f42 0x110c38c871d008e 0x20ca023c30501e2) (w 0x11c23e44438812 0x11e18683390886 0x11e023840911fd 0xbf404e898b0755))) (q (q (w 0x5843fc82ff067a 0x2d7c4194047808e 0x204c2438b19026e 0x248c2f48f311006) (w 0x14a433587ad11aa 0x11c4bf858d07e6 0x18fc4db8f5a808f 0x17a464542ff97c6)) (q (w 0x1eb425989750872 0x2e5417f832905ea 0xc1407588ff0cd2 0x1e5a186c04707e6) (w 0x11c1f9830d01d6 0xc362dc85f0808f 0x1026048809301d5 0x110e7bd867d1e4d)))) (q (q (q (w 0x74044807f11b1 0x12de0928c5088fb 0x1c9206ac0d51969 0x39da264c74308e6) (w 0x1c2a284c15f0476 0x4cc338454f80ea 0x11c471459d825e 0x328a2f4c5830b16)) (q (w 0x377c15d87e303aa 0x2e5413a8b670dba 0x162c47b88e300ee 0x22ac2c6801d0b06) (w 0x17a607988070bd2 0x2ecc3a087871851 0x23e42a288c1060a 0x3ec08188f70af6))) (q (q (w 0x162c47180771d42 0x160c01682471b8a 0x17a447a80f3100e 0x12e0258bb28c7f) (w 0x40c3de863f1155 0x162c47180771d42 0x23d401682471b8a 0x201c2c188f70bd2)) (q (w 0x18fe2bd88f901e6 0xadc35a8de91811 0x18fc5098f1f15be 0x230447d8ea10206) (w 0x371447b857b11f2 0x1dc1238583005a 0x17a447a858b11c6 0x3a822f4c0f3100e))))) (q (q (q (q (w 0x110a31fc10300d6 0x1c8c35e86e50e82 0x1b45d089208cc7 0x1dd40b581671ec2) (w 0x163400e46698d76 0x3bda2f4c5e90ce3 0x84400e470b83a2 0x43416f82448423)) (q (w 0xdb6110836c821b 0x17fa392c47f1005 0x1dfe59386fb19d2 0x723c3c5851209) (w 0x89c54840838106 0xbbe56d82ee8f2f 0x18e23dec1fd0fed 0x16dc2f847d989d6))) (q (q (w 0x148428d8dcc8fef 0x1d5c01d83dc8ff7 0x1bc201dc3e3093a 0xe541cd8373056e) (w 0x9c7cf43dd9eca 0x7cc7298e249037 0x20ee16d86a706ce 0x3af2027c04f1d79)) (q (w 0x2dac4d28e67015a 0x219405d856d1ca6 0xb2414748718922 0x32540568e6690e7) (w 0x6fa0d3c1a7017e 0x1f46d948778176 0xf140dd80ea90f3 0x3bbc2598cc90ed6)))) (q (q (q (w 0x22ac242811b161e 0x345c43c81d71086 0x103c1f88bd28377 0x160c1e387c7093a) (w 0x15ec46c47c78af6 0x743a5894d10b6 0x162c432485b874e 0xe9c3b4885b10f3)) (q (w 0x21ee2c188d890b7 0x236243ec6651af1 0x5c1d3862d0f8e 0xbd45ad88d88f8f) (w 0x39e40d4811910a2 0x21a433582ff13ce 0x5c43d83c70f8e 0x16344324119874e))) (q (q (w 0x1fe42c6885a8f8f 0x1dac46c8119074e 0x3e3c5b3873490a3 0x1fe43bb8963003a) (w 0x21942bd866d0b1a 0x1d2c3a483af10a2 0x4643b483bb0782 0x21e41d34119874e)) (q (w 0x46608c83c710a3 0x4641d3858310c9 0xb547cc8c868233 0x1684177838505e2) (w 0x1e14372868f0e82 0x74016886303fa 0xebc1ce87450b1a 0x1ddc3a481190f4a)))))))) (q (q (q (q (q (q (q (w 0x1da4432849d0af6 0x4661d387f9074e 0x7aa177c7f9074d 0x210c3be886304ea) (w 0x1ddc7c7894d0e6a 0x1d241d383af0af6 0x3ac46c82ef0232 0x46412388510e96)) (q (w 0x160c1d388650ce2 0xbbe5d5811991b2 0x7c43b4887901d5 0x1f1c3a882ef0232) (w 0x14d427b8dbe81d7 0x11bc65988fd1582 0x12aa0f8c54514b6 0x3ae08c80eb0756))) (q (q (w 0x1fea1c2c58f0039 0x75c08b43a78a22 0x16360eb8cee822f 0x341a2c7c6650a25) (w 0x5bc0b64751824a 0x5be0ea828682db 0x21d2143c00b1575 0x75471947c78b2e)) (q (w 0x8ae2e1822a8ff7 0x31fa076c0ef01d9 0xe7c30e40ef8b2e 0x18761cf883c8b2f) (w 0x920b9c4f902e5 0x4940db4025820a 0x210e3098c04907b 0x31fa428c00b1569)))) (q (q (q (w 0xb44500485b84ee 0x21a615d8b2090cb 0x72162c2c50039 0x83400e42c7858e) (w 0x82e105801c841b 0x722c3c5870039 0xb2c00e457f8afe 0xb06160801c8597)) (q (w 0x7215fc2bf0039 0x25c00e40918122 0x236046801c812f 0x72044c0890039) (w 0x83c00e407f80fe 0xcb6196801c841f 0x72180c3010039 0x8e400e4235846a))) (q (q (w 0x8de11b801c8473 0x7219ac3350039 0x91c121401d84ae 0x86e123821a8487) (w 0x87210cc2470431 0x91c04d421d848e 0x95e12382cc8137 0x262166c247067d)) (q (w 0x91c1934099848e 0xca61238328864f 0x266a123c2470655 0x2fc4178432b8a46) (w 0x21d6033889c867f 0x21e616d83031321 0x1fe60b087f91e55 0x162c3a580771d41))))) (q (q (q (q (w 0x19c42c1874903fa 0x1e7c08c8b1d01ee 0x21fe46c887b8ff2 0x37a45ce86170f4d) (w 0x1cd43aa89ed17e6 0xadc1e78f430a8a 0x1d2403b8b670f7a 0x162c2c186710e96)) (q (w 0x15ec25587770926 0x21fc3b48745073a 0x3dc3fc879f01d6 0x1d1646c81190966) (w 0x29da3d3cca91dd9 0x38ac23484e70b5a 0x110a3dec67d081a 0x21fe38d86b519fa))) (q (q (w 0x27e415e84e71195 0x19d454a86810dea 0x212473a810301f6 0x223a15ec395052a) (w 0x1fe43cf8671129a 0x10c237ac57b0eee 0x11a44ff8b5109f6 0x644a28a410d66)) (q (w 0x7ac18a81730756 0x3ac3168119073a 0x1d2469287a505b6 0x15ec3bb83cf0b06) (w 0x9d42c5874b00ee 0x1d1437a876b0ce2 0x6646c87f90f3e 0x6600c82ef0ed1)))) (q (q (q (w 0x29416581db16f5 0xb1404480de81d7 0x8dc00c41eb814e 0xe7616584c285df) (w 0xeae40987b91065 0x130e302812313a1 0x9ba37ac5c11319 0x29b23a4c2c70582)) (q (w 0x334a3a5cae710ea 0x5ec08583e3046e 0x42e196809702a2 0x28721f1c50d080d) (w 0x101e24e84ad0aaa 0x90a3b5c65d13e5 0xac19747778176 0x292459182550452))) (q (q (w 0x1dc1e7868d149e 0x86212ac7371f1e 0x157421e8285006a 0x22c467a88a88433) (w 0x27a4258432f9156 0x121c2da82188abb 0x2ccc1a8856e8433 0xddc1fb456f893a)) (q (w 0x34b40c78caa87ef 0x51c0a18018831f 0x15842b1814c8287 0x53609283a8828f) (w 0xf1448284810ce1 0x5540ae8b9b115a 0x148c6aa814d163a 0x15ec404890710a6)))))) (q (q (q (q (q (w 0x105c4d1812d093a 0x21920a6c49d121a 0x15ba0aac713193a 0x306c5ec43a982a2) (w 0x1bdc34789ff0f86 0x17ec61886588ac3 0x27fc14e8bd90b7e 0x2cca14ec22712b2)) (q (w 0x4dc240456f93ca 0x2cf468580188903 0x4a401c835c8b6b 0x2d6c19486708073) (w 0x3a8c6ea85088f3f 0x12b41e3843905ce 0x160c24e80070956 0x49400c44398cce))) (q (q (w 0x3362284c9e71dde 0x14459947a5893a 0x1ee62bd849d19b2 0x36e418f82a50485) (w 0x9ba152c2e302ae 0xe0c1708323046a 0xb8c1774865917e 0x62177c9a9134e)) (q (w 0x71c0c4818b1d36 0xd0c45648758386 0x19c42c588e5168e 0xd0e1e5857b120e) (w 0xd0c440c5831209 0x221642989ee8687 0x74402f80e90fc9 0x29aa074c17902f6)))) (q (q (q (w 0x484074812d1892 0x22b41138377183e 0xf3c3388213110a 0x15ec483858b11ca) (w 0x33da074c3431222 0x1cbc1cc8a570496 0x1c646b98c5d0d02 0x4e44f886e10e72)) (q (w 0x1c1438489590276 0xddc1688a7114d6 0xf3c4628227168e 0x2202125c57b120e) (w 0x1c2633880e90b4a 0x3d0c020806f16e1 0xc8410f82431cba 0x15ec483814919da))) (q (q (w 0x3a412588ad0662 0x162c47283431222 0x17f416781610ce2 0x22b23f2c583120a) (w 0x2444074824b145e 0x19c42c588e50686 0xadc1148e1c9103 0x27fc306856b164a)) (q (w 0x15ae37e86e10dee 0x10bc2b585c105f5 0x243c3098a750c66 0x1c6c3e1886b1102) (w 0x1bdc4f8868f12a6 0x242446287e50e12 0x92c2bd8907079e 0x23941a1891101d2))))) (q (q (q (q (w 0x15ae0b086710b16 0x1f34325842f0f25 0x1c8c4ae8a830d0a 0x1e443c4878d06de) (w 0x7ec5ce8569163e 0x17ec16a82d303fa 0x387c17582f1059e 0x241c1e78909118a)) (q (w 0x239412588ad0af6 0x184c2b586710b16 0x15ae07483431222 0x9c40fa82b7049d) (w 0x93c6278e26849f 0x29d43198149085e 0x1ce438d87c31086 0x27c4347897b0dc2))) (q (q (w 0x184c2b586f70dfa 0xf3c4848853118a 0x22b4198857b120e 0xd0c48880e90496) (w 0x93e338858b11ca 0x22b41278a2f121d 0xd0c48880e90496 0x3a6338858b11ca)) (q (w 0x2432125c2110d4d 0x111c25e40e981d2 0x17bc329424f897e 0x38ac3f643438bc2) (w 0x1f1a223c2b7190e 0x17cc319456b885e 0xc1e03f83068bc3 0x18361bc85c3170d)))) (q (q (q (w 0xe00180fb0f69 0x62325c71b0885 0x1542353c0bb1a5a 0x16ac59685ab0402) (w 0x1c2627d8f9a8aa3 0x1332227c44f10a9 0x3c5c58e445d88ba 0x1176227845c8f27)) (q (w 0x17c23dac50d11a5 0x95e2ec8f5104ae 0x1d220f1c1e317f1 0x356a3f2c5f11a52) (w 0x161a3f6c50f1c7a 0x12ac09086070432 0x22e210ccf1718ea 0x3cb2303c925129a))) (q (q (w 0x2fc3bb485388f6 0x39f428a8f2c8eef 0x1d12440ce7910ab 0xd02442c083011a) (w 0x57c3ce48878416 0x221a3cec301046e 0x23d219dc3010676 0x3564796488781d2)) (q (w 0x223e1968df49113 0x3cb244fc5b91e59 0x20d6332898f106a 0x6245fc0c11e59) (w 0x2e00a800b0022 0x78a008c2371da1 0x1dac1b18f2d0a32 0x2a0a00ac65d182e))))))) (q (q (q (q (q (q (w 0x3cb20f1cf0b0f8e 0x1dae0e88e4f1c2a 0xa8e18d82a30039 0x3cb218dc8871011) (w 0x305c32e8bd50ca2 0x2ac16280de8ca3 0x3a5c13442c5839a 0x90a134c2610712)) (q (w 0x18242b948c3854e 0x106c0ae8605134e 0x48c5be827c8ae7 0x232e0d28a608247) (w 0x16740b186cb0411 0x6dc6d4416398ba 0x14e02988c2836f 0x20aa104c2d11d85))) (q (q (w 0xd622cec91b002a 0x17463b386510ba2 0x277c3e385e11581 0x1a3c38687948bc3) (w 0x62328c37506e2 0x5243b547678102 0x214404388888ed7 0x214627c8eb28f2b)) (q (w 0xea2444c0731215 0x1e417348c3865a 0x6ac0c4874491a7 0x3564056807f0112) (w 0x2b418341898596 0x6ae25b8f2d0032 0x1d166ff80570999 0xe720d5c1cd0355)))) (q (q (q (w 0x3bc4b648fd815a 0x194466d425b84b6 0x9a42b982428ca3 0x106c4d3860500b6) (w 0x16e1c5815d09b2 0xc8a134c11f0ff1 0xcb40a888c30472 0x15ce0eb8d588837)) (q (w 0x7346ac88bf01b9 0x24445fc2cb0ff3 0x242e23f8f2c9187 0x245e1658d590ff2) (w 0x6ee45c81bb0fb9 0x251e1678d811599 0x3042b685211d61 0x2c0e6815d08fe))) (q (q (w 0x13dc23482fa92db 0x262e0c5845e92ff 0x263e76185a50f8d 0x2940558e3f10e9) (w 0x1a3c78849918016 0x73448b499b8e46 0x15624d2c05f122f 0x1ad435d89f10e42)) (q (w 0x5ac4d287ee934f 0x17046a849a59d92 0x2b024e3c4fd08ca 0x1de43c887d118d2) (w 0x50433c87be93a3 0xe5442e82d50e3a 0x230c3f741419502 0x1fba3dfc46308de))))) (q (q (q (q (w 0x25623b8095117e 0x16c44e386b10281 0x31f46cb851e8283 0x19dc501451f8016) (w 0x2224468467786ee 0xe646158bbf1caa 0x1c343478a8d0eea 0x30cc3c287830e46)) (q (w 0x4b4266439985a2 0x2462358cf4b17ba 0x10bc1cc87838b0e 0x271c33b8dbf0856) (w 0x24a40cc862d1246 0x345c40988ef11ae 0xe6628f893706ee 0x36fc27e84650b29))) (q (q (w 0xf9c358442f86ee 0x2ec45f388030b96 0x10ac23483e791de 0xe6433b842f0842) (w 0x235c49481990c5a 0x23bc28f8937093a 0x3e221cccd171026 0x248a2cac3cd0dea)) (q (w 0x1cdc2ca86778afe 0x1cac3b6877113fe 0x13f423287630a66 0x235c4948dbf09e2) (w 0xb2c4b681aa89e3 0x11bc60341ab8e9a 0x165647787ef1e96 0x133c27b86b18356)))) (q (q (q (w 0x345c409851f126e 0x357c0f889188e57 0x1af43be89ff0ee6 0x1cd43998739024a) (w 0xfa417280190e7a 0x6ac5f388030fde 0x24a43168bb10e9a 0x204c477849d11ae)) (q (w 0x7c628f89371a2e 0x11a40f883e71245 0x1cac27884210856 0x18b44778399116e) (w 0x345c409849d0332 0x22da0f8c51f126e 0x101c07b83999b06 0x147c1f4c93713ce))) (q (q (w 0x1c820f8c67103e2 0x30e2278c68b0cd2 0x154c1b7801905c6 0x1cae2ca8eab0912) (w 0x22dc20d81b9111d 0x11c41cc441b9b06 0x127408788850836 0x16e4395441b81ee)) (q (w 0x1e942798be70472 0x4ac27888b7094a 0x3dc20d881305ce 0x23bc68c84ad1806) (w 0x24dc24e88d71252 0x2eda238c8330a3e 0x1d5c68c8be70076 0xee005849d08e2)))))) (q (q (q (q (q (w 0x62238c0250e35 0x129624e810f0d9e 0x227a01dc1f10075 0x305c4c4865b0a32) (w 0x151c07641f18016 0xd443ab83bd1e5a 0x2604173812b0f4a 0x19c401d40ed893a)) (q (w 0x4ae4bc88128077 0xb9e6b98ab11349 0xfec317873f0e69 0x1e4c48c85451c36) (w 0xebc21f8465079a 0x1a0458e87430936 0x3ec07b8103152a 0xb442418aaf05ce))) (q (q (w 0x235c49484b5116e 0x248c41984e109ce 0x24d4275812b11de 0x10fc59f43bd8076) (w 0x3ec5d989950082 0x26946b78ae51966 0x1cf439c86bd0ee6 0x11bc58e83af07fa)) (q (w 0x1e40e687ef1e96 0x13641e48419038e 0x2abc291838b02ba 0x127446b8929096a) (w 0xef418288ef126e 0x4ac41984e109ce 0xec49a84eb126e 0x28744e988028257)))) (q (q (q (w 0x127438a8951031e 0x15fc095418f8016 0x13ac4198937031e 0x204a095c03b126a) (w 0x308a1dec49d161e 0x360c6ee89c70206 0x146c358449b86ee 0x15a228cc3bd09e6)) (q (w 0x19e454a854505ee 0x1c743a180ef13fe 0x9c408180fb0e32 0x5041ca89c7150e) (w 0x126c309836f1ca6 0x1041f8462f8016 0x1d0c2d38a95089e 0x271c543810301f6))) (q (q (w 0x50624d86130282 0x25ec3b98ca90e59 0x1cf439987390e46 0xde458e83af07fa) (w 0x3d2c237814106e6 0x62c0e687490fde 0x18bc0e481c700f2 0x146426683c90832)) (q (w 0xef424d88b702ba 0x235c49484b51246 0x2c4778613093a 0x367c081889080f3) (w 0x5061bb8d831bba 0x215a03cc57f00f1 0x42e08d81cb0216 0x22dc2aa874d0031))))) (q (q (q (q (w 0x300c08588130282 0x191433780791a5a 0x235c49485290256 0x13ac41984e109ce) (w 0x19c401d8935093a 0x42e6c188b88077 0x394c13782e1063d 0x148c02d412b8016)) (q (w 0x7d44ec405b8016 0x1e443e185e107e3 0x19441ba83710ef2 0x15dc491822715d2) (w 0x16c45b82251232 0x5841938077093a 0x2462227c92911ae 0xbdc00c8af51abe))) (q (q (w 0x3dc07d8bb30082 0x19e47bd8adf02d6 0x1dc46b84b5149e 0x3d9415b892e85ef) (w 0x1dc4627839b1e4e 0x22dc3a682f70e3a 0x24a422789370282 0x5061de88ef11ae)) (q (w 0x3e9445b874d0add 0x63c4d889371246 0x161469689191806 0x50600588330282) (w 0x85e0fe821710c5 0x23242ac444f91ce 0x7f44f88721122a 0x3a8423286b50d76)))) (q (q (q (w 0x126e03b8ebb02d6 0x2d9c2a887c91969 0x23cc47386130a8a 0x3c5c24d88bd11d2) (w 0x148c290851b01ee 0x29145d589e709e6 0x3b4224dc00b0af6 0x195450686030e8a)) (q (w 0x15ec1c5815d08a6 0x1e4461444cd8cc2 0x2b7c07d8bb30cc6 0x15141498ea10c7e) (w 0x138424d81408a33 0x126e01d84eb09ce 0xeec64c851b1e59 0x2c24e8a451756))) (q (q (w 0x203224dc49b0a37 0x20aa2aac82d0236 0x347a2acc80b0236 0x85c2ac856f8a42) (w 0x279c1d780f70aaa 0x2c2bd8a451756 0x139c27081410936 0x1dc20a0c03b09d6)) (q (w 0x11943a6853305ee 0x24a42178dbf116e 0x147c49b883311ae 0x10be01d8141126a) (w 0x122407b8c211be1 0x165475081cd015a 0x1dc2bb891903fa 0x20cc5f3800b11de))))))))) (q (q (q (q (q (q (q (q (w 0x50449a84f31246 0x25ac7a9449b8076 0x3dc45b812d05a2 0x279c20389b11232) (w 0x147c49b849b0b0a 0x50449a803b09e6 0x31f224dc9231066 0x12dc50345598016)) (q (w 0x2c1f085950b96 0x108421583e68b97 0x13dc29584fd1b7e 0xf842ac89370b96) (w 0x235c49489230936 0x20cc0a08935093a 0x1c8c35e844287c3 0x1d3c10e887287cf))) (q (q (w 0x1b34610856f06b6 0x12dc05685b90912 0x16542908be7039a 0x20cc0a0893509e6) (w 0x24d224dc00b0076 0x12de005814118fa 0x1fe423080510131 0xb0c063847f0ba6)) (q (w 0x2ec46f887931abe 0x25ec20a44618016 0x6435980bb11a6 0x494089816b1806) (w 0x22da089c16101ee 0x24645bb81fd1802 0x37c423083af04c2 0x10ba092c00b163a)))) (q (q (q (w 0x3dc0898ebb08d2 0x24d40b08595024a 0x12dc49b80771066 0x5041f088ef0936) (w 0x4943f741138076 0x1af40b580f710d2 0x36fc21584030e7a 0x44c27b852b09fa)) (q (w 0x1dc24d84b7126e 0x235c494803b11de 0x20cc0b08141126a 0xebc657411387c2) (w 0x3dc45b84ab0a8a 0x16144f384071232 0xec41983e10226 0x15dc48c4113893a))) (q (q (w 0x23bc03b8f4d024b 0x279c54e89b087c3 0x66424e816107c2 0x24dc4e882fa87c3) (w 0x1aec35e851f0e42 0x24a4477807702d6 0xebc10b440791ae 0x101c2c289190956)) (q (w 0x138c08083e11246 0xec24e811309d2 0x22da089c141126a 0x24dc2b78ccb1096) (w 0x85c48c849d0a3e 0x12944918935075e 0x12b468c84ab01ee 0x204c0a0803b093a))))) (q (q (q (q (w 0x10e43d241138226 0x270c458815d0662 0x3b8431d87c90c22 0x3dc2c18e931526) (w 0x279c68c860f09e6 0x199c24e8a451756 0x15ec0f889270b16 0x50401d89250016)) (q (w 0x24721f0c1130af6 0x160c19482170b3a 0x183c1d780f70236 0x6645568bab13ce) (w 0x25ec4a344078016 0x218c0af8d610ef6 0xebc43d88b91676 0x346477783f709e6))) (q (q (w 0x205424e8a451756 0x10e43cf44158016 0x10be005858b0a12 0x44c5678407082a) (w 0x345c1f0803b0282 0x29142b78baa880f 0x10bc00584159236 0x345c20381410226)) (q (w 0x279c68c80ec880f 0x2472076c57b093a 0x380c2c18e951096 0x3b420a81f10cce) (w 0x3dc10b41f18016 0x7c45d589e7075e 0x44c0a0803b080e 0x148c266403b87c2)))) (q (q (q (w 0x5062b789048227 0x12d40a085831b81 0x76c78a87e883e3 0x19b472686e111d2) (w 0xbc448386fd0b16 0x3dc0f881fd042e 0x29145d589e7075e 0x76e338800b0af6)) (q (w 0x50648382170281 0x2c4a0f8c03b03b5 0xf866d382f18d6e 0x3e2bd800f0549) (w 0x5020f8c1f101d9 0x3dc33883af0af6 0x2c5228bab13ce 0x50601d81f11982))) (q (q (w 0x26fc33581a91c99 0xddc51341a993ce 0x11ec6bb880283e3 0x5c2af89cd090e) (w 0xa960a0803b121a 0x248c2888d19140d 0xec486849d054a 0x17e2152c00b0282)) (q (w 0x140c79644078782 0x10560e7858f0cca 0x150c29e848707c5 0x24447e442f8cd6) (w 0xdf43da8f2c88c3 0x12b20e2c66b038a 0x2bfc1cc437d953a 0xa9441988130202)))))) (q (q (q (q (q (w 0xe660a0803b121a 0x24dc24e837d1345 0xdf60a082a50732 0x129431185d90fc9) (w 0x279c6ab82191976 0x141c286866b002e 0xf8c2dc842f0a6e 0x114450800b038a)) (q (w 0xa9432281c507c6 0xec0a0890d06fa 0xec288890c802f 0x1a7c45b403b8282) (w 0xdf4494803b1b0e 0xa944198017126a 0x299c12040178282 0x7a424584871e5a))) (q (q (w 0x25e449b403b90fa 0x5041be8017008b 0x50615f8e48802f 0x7a61e683d30b3d) (w 0x866232899d1021 0x9063058ba102d1 0x23bc3f78f4b1081 0x141c2868dfa854b)) (q (w 0x1b8439c8400857f 0xe660058a4486fb 0x2b221f1ca171ae5 0x23bc3f78f4b08de) (w 0x10be63b88028803 0x2b641cd82771c55 0x4bc38d86b51306 0x7c1fc83e30266)))) (q (q (q (w 0x148c63e89350756 0x24a400b84f1126e 0x204c419810111ae 0x3d845ba43ab8016) (w 0x1de407183950a5e 0x1aec35e89f10e42 0x39c36243e38d6a 0x10c0368bb305aa)) (q (w 0x4041f1816702d6 0x14bc2798c7c8937 0x1af41fc8779126a 0x12de00580170d6a) (w 0x67c49a86af15d9 0x2ecc29180e718fa 0x2c46b8017096a 0x59c0b5804300da))) (q (q (w 0x12d424d8937096e 0x40446b8929002e 0x243440988330756 0xddc5c1404391de) (w 0x1dd4234853481cf 0x29f45d08721185e 0xeae1bb81b3072a 0x24d45d889a50206)) (q (w 0x24a400b80e715c2 0x2692073c2d111ae 0x126e34286b5155e 0x1de4297819d0a69) (w 0x1aec35e895d0e42 0x264463b419d8d6a 0x6240448f2d1806 0xb2c55781cd0ff2))))) (q (q (q (q (w 0x14d43f784f308c6 0x133600b884d0a5e 0x30b42918c611245 0x18d41b783750c22) (w 0x25746ca839517fa 0x1de43b787230e1a 0x3dc08180fb099a 0x24dc28f89350936)) (q (w 0x235c494801701ce 0x39e47782d1121a 0x217a0d5cbb10355 0xdcc4cd84f709fa) (w 0x1f0c5298a5506f2 0x24d453a86131456 0x24a400b84010356 0xff224dc8ef11ae))) (q (q (w 0x1af439b8d6f0096 0x213423787790ee2 0x12d40d587ef1e96 0x311445b88ef11ae) (w 0x13dc23480788097 0x19bc3098a5314aa 0x40c07d804b126a 0x5c322849b01ee)) (q (w 0x39c45b88ef121a 0x118c1628b768097 0x17c297853509e6 0x1004342816b0ede) (w 0x2c00b88d7033a 0x1c8c4ae87fc80f3 0x5c26687790ede 0x24dc00a89351252)))) (q (q (q (w 0x1e407b800b116e 0x12c49b8015126a 0x39c45b88ef121a 0xe1440980430016) (w 0x12dc1f18936802b 0x5c477807702d6 0x243400a88d71252 0x22da021c8130202)) (q (w 0x147c49b8d8317d2 0x20cc02188130202 0x1e623385308097 0x1afc0518001030d) (w 0x2c4c1cd8c870d2a 0x2ff43ec86350c2a 0x1abc3e1819f0346 0x316c576871b0d1e))) (q (q (w 0x7f4025893507f2 0x40402185851232 0x204c49480171066 0x24da000c015121a) (w 0x14d428f846512fe 0x6743908779126a 0x1ecc0b586bb0d7a 0x24a400b88ef00ee)) (q (w 0x63c1f4404391ae 0x243440980430097 0xeaa021c001002a 0x23bc46b892905a2) (w 0x14d46d8897e8147 0xbdc38e87710a5e 0x24dc05188b70e9a 0x235c49480170a3e))))))) (q (q (q (q (q (q (w 0x1c8c4bf40a391de 0x295452987c308ca 0x2462073c61314ea 0x2e3c1128c770f26) (w 0x16c4c88a99116e 0x39c49b8aaf0a46 0x2ae409687ef039a 0x28c49a819d15be)) (q (w 0x127446b8929002e 0xc9c025800b11de 0x402180f70206 0x600a890d1026) (w 0x136430480530649 0x2c13740158832 0x12e0058a848087 0xd5a029c00b06b5))) (q (q (w 0x2c1c1405b8016 0x63e00583588147 0x179a0cfc00b1711 0x2c37d41ab8016) (w 0xaae00582aa84df 0x394a17bc00b1039 0x2c2ff43578016 0xd6e0058e5886b3)) (q (w 0x2daa1c1c00b1d45 0x2c1b143e38016 0xfa60058e8c86c7 0x12121fec00b1be1) (w 0x2c49f44018016 0x126e0058e3e890b 0x27ba156c00b0559 0x2c5fc44b78016)))) (q (q (q (w 0x138e0058b8e899b 0xca22ac00b08a9 0x2c76940338016 0x1426005877e8a0f) (w 0x20ea286c00b1ad1 0x2c43a45218016 0x14d600585b48a63 0x10e2151c00b0545)) (q (w 0x2c3a444398016 0x14f600588648a6f 0x26ca005c00b0ba1 0x424e8d571376) (w 0x167644d8f2c8b1f 0x22da0d4c1a90001 0xec49b8aff15c2 0x6a449a8001002e))) (q (q (w 0x14440e240018b1e 0x12b468c84a48353 0x163e00a81c6894b 0x22dac10f1109) (w 0x127425245cb9982 0x3f40828004894b 0x8b44ac8d8305a2 0xddc3458a290e32)) (q (w 0x235c25a851f126e 0x20cc168800102c2 0x24a434f8044800b 0x1449a422d8002) (w 0x248c002c833045a 0x15bc10b8918845b 0x12ac07b83af0836 0x127428f8937095a))))) (q (q (q (q (w 0x261a003c0070002 0xdbc3f78c3903a2 0x257c666846f1436 0x1546b0883311de) (w 0x1c49a84f31666 0x1b9c6c38151093a 0x248c11688b70002 0x12944868001008a)) (q (w 0x2fa4003c5cb0002 0x15f44918005116e 0x163446c4005800e 0x5841de40078af2) (w 0x163a000c001000a 0x1adc4bf400582ba 0x1560ae87a4808b 0x1dbc0968dd30a5d))) (q (q (w 0x5aa116c68502ce 0xed40de43bd833a 0x22c45708924837b 0x39c492441b924e) (w 0x5aa252c8cd124e 0x119403b87b3008a 0x294c32389c8808b 0x28ac53a83a1074a)) (q (w 0x2b22073c0e70c26 0xeaa1d0c077008a 0x22e449682d10932 0x26321d5c0f11236) (w 0x13dc32389ff03d2 0x22bc3db8469045a 0x28ac0ce8a530b62 0x2b843098a7514aa)))) (q (q (q (w 0x106c07884b50756 0x10e402a422d8af6 0x156000857b0f3e 0x131446d8adb0089) (w 0x8b432f84a501ce 0x424e857b002e 0x1b743a0867c808b 0x303408180fb178a)) (q (w 0x2d4c3098a191456 0x23a447388f103fa 0x15402288bd11d6 0x433885830af6) (w 0x2b6c7724045802e 0x127402288f3123a 0x11600086710b06 0xca4073cd251159))) (q (q (w 0xeae57f8904845b 0x407681db0001 0x2b6c50c4045808a 0x205c02a88150c26) (w 0x114405867103fa 0x424e80170b06 0x19c40898328808b 0x402286610c1e)) (q (w 0xea2022c0010b16 0x1561988eb50372 0x10ec45080d704ad 0x10dc0b884ab0c86) (w 0x15ec3338b5b0b72 0x24e206bc4ad0236 0x27c51e40ed8216 0x207c3ee81a30912)))))) (q (q (q (q (q (w 0x35cc2b089268217 0x1abc589810b14a2 0x3b43428aed0e36 0x3dc08d80d700aa) (w 0xf2420c8013095a 0x1e943dc835109e6 0x15ec24e8a211666 0x4e13d814b0ce2)) (q (w 0x22c402ac2591249 0x4e4bc801281af 0x4a076c1fd1ee9 0x5c00080450b16) (w 0xc5c3bb81c68003 0x5e0c580428027 0x73c022c48b0a75 0x13cc085c4fb121a))) (q (q (w 0x52e7338d2e8227 0x2e4c2068f8d1dfd 0xd4c0b341719d72 0x182c7c6847883b7) (w 0xc5427c837f081a 0x2f400b4257879e 0x329c72d88d908be 0x5e23f80c10ada)) (q (w 0x966207847b0a7d 0x7ec0fa89ff1105 0x223475086b30bf6 0x9ee080807714b6) (w 0x27c44a989851275 0x37f218bc6b50d66 0x1de43b6899b178a 0x5ac56c860b186a)))) (q (q (q (w 0x4d408084fb062e 0x3ab218bcb5f0262 0xea649b83518cba 0x22dc49488d7062e) (w 0x204c4778b5f026e 0x32fa20dc00111fe 0xfe40b5876f0c16 0x4c420d893506a6)) (q (w 0x24a446b810116be 0x204c00088ef11fe 0x35647c08f3c8837 0x118c23e87f901be) (w 0x15141528867039a 0xf3c46b85871232 0x10de77788ff11de 0x14c311838106a9))) (q (q (w 0x22dc21b82c10a6e 0x14e47f828d09f6 0xd566cb8da50a0d 0x14e49a8053126e) (w 0x3e34036835315c9 0x139c20681711266 0x13ec57d82191d72 0x2e4c3de43818c26)) (q (w 0x120c08180fb1f1a 0xb44173813716f2 0xc541c08937155e 0x447f88ef079e) (w 0x20cc40988d71252 0x42173c9230836 0x2a2c1e281191cb6 0x31d440185cf15c6))))) (q (q (q (q (w 0x463a6838b155e 0x46602f89171e95 0x3dc48c84f30021 0x235c0ed84d3129e) (w 0x23bc47f83cf1252 0x14c49b8aaf0232 0x243420d88330002 0x173c69f40119026)) (q (w 0x139c234880314aa 0x235c27982570842 0x447788ff1252 0x106c4198813155e) (w 0x95e23e891683b7 0x4d409881db054a 0xb9c45b874d0022 0xc541c08937155e))) (q (q (w 0x235c20d883300a6 0xf3c409890d1252 0x23bc00088ff1246 0x1c4c273819c8023) (w 0x4dc5bc8e2b02d2 0x23fc49488d7116e 0x42029c8130002 0x3e343d940118afe)) (q (w 0xb9e2348425081a 0xb9c43583e70eb9 0x3ae44a78a430262 0x1dc0b983cf09f6) (w 0x10961b18c7887cf 0x106c41983e7126e 0x25dc491894d116e 0x23fc49488d7126a)))) (q (q (q (w 0x2434409800111de 0x14ac0ce441b8022 0x10de03b8adf15de 0x10dc09a813103b5) (w 0x24dc4a688b7079e 0x243449483650b5e 0x204c20d800111fe 0x76e46b88ef0022)) (q (w 0x290c234859f08f1 0xc540b981db1d72 0x24a446b8923079e 0x4403b800111fe) (w 0x243420d881311de 0x40427583bc83b7 0x4dc15b8adc877b 0x13d440988b700a6))) (q (q (w 0x14e00088ff09f2 0xd9448c857703b5 0x4420d88ff1252 0x204c000890d11de) (w 0xf14545401191ae 0x19f40c3802483b7 0x2f1427f83730d7e 0x1c8409f80e3126e)) (q (w 0x1ad435d88b713e2 0x39ec09b81350262 0x235c0808b5f14b6 0x25dc49188ef1252) (w 0x34cc3f78f4b11fe 0x204c008800109e6 0x3ba42818f18830f 0x4433581871066)))))))) (q (q (q (q (q (q (w 0x213a0c3c93509e6 0x1ad435989f112a6 0x17641868e6686cb 0x5bc1658d33164e) (w 0x1fbc02f81d50922 0x4fc1b28a5b02d6 0x4045af8137116e 0x4433588131066)) (q (w 0x24d44bb8923079e 0x61c477800111fe 0x399c7748802827f 0x2ebc594893682df) (w 0x18442df89191b2e 0x121c65d85f10b0e 0x964160816f0b72 0x19ac477813f0706))) (q (q (w 0x24d44bb89230022 0x4fe0c3800111fe 0x20cc080836502d5 0xc36409800111fe) (w 0x73c12c8e7902dd 0x4fc03b830d0cd6 0x25dc49183cf030e 0x447788ff126a)) (q (w 0x307209fc0111026 0x140453a884301c6 0x1acc4bd895d09fe 0x40478586bb0e42) (w 0x2462071c6b513e2 0x195c2df8587175e 0x15fc332838b1246 0x1acc4ff80e3126e)))) (q (q (q (w 0x44477892911ae 0x40478988b709e6 0x204c00088ff1066 0x1abc0d1416f827e) (w 0x14043a184ed15da 0x2bc41a418789fe 0x24dc33284cd0716 0x182c06f809f030e)) (q (w 0x17c0ea84910596 0x59c0b587ef0262 0x24a446b816f14b6 0x22dc279801111de) (w 0x23fc41981011e26 0x5be09f88130002 0x377449b8aaf0829 0x447f88b7026e))) (q (q (w 0x1bc20c3c0111026 0x68e1cd880104ee 0x29d4319860d189e 0x1aec4ae897b0e42) (w 0x96630986b50d66 0x2c343148289066d 0x34da13bc9b51cfe 0x2004543430d870e)) (q (w 0xd6c1388bc51456 0x108413b8803061a 0x4d4499867d081a 0x2b9407b80fb025a) (w 0x24a446b816b02d2 0x440e7862d1026 0x4fc30984f3030e 0x447f850109fe))))) (q (q (q (q (w 0x313c42181a2866f 0x25ec3908a750c66 0x1ad435986bb12ba 0x235c3098501066e) (w 0x4fc00088ff1252 0xe2c28188348347 0x396c1ad43378cca 0x3ac24882c5164e)) (q (w 0x24dc0d1805f1e96 0x13cc4098187066e 0x5be008816f039e 0x3dc3a6827704ad) (w 0x404071816a84af 0x23fc49488d71066 0x5bc03b813f0002 0x18ca13bc81311de))) (q (q (w 0xd6e3098a750ec2 0x23bc03b81a304ed 0x2e320d1c16f1026 0x1ce42db8923119e) (w 0x1ae42668deb1c0a 0x5ac48c81f3116e 0x4047a68f571e26 0x13cc00088ff1066)) (q (w 0x204c477816f00ee 0x440d189370cca 0x61e19b818682df 0x440d1893702de) (w 0x24ec33b416f89e6 0x1acc4f88953130a 0x20cc080816b0d6a 0x204c00088ef11fe)))) (q (q (q (w 0x39d42b541a382de 0x1a1454187211e22 0x5ac35a86bb13e2 0x34c22280b883e7) (w 0x25ec34d8c9f019a 0x1e9c15c87190e3e 0x2ed41b983790dde 0x62473340cd8c26)) (q (w 0x27c06687ef04ae 0x1a5c37782711326 0x40c07d86750cfa 0xde41b981f301ee) (w 0x24a446b8eb9176a 0x68c0e7862d11de 0x132c45b86130022 0x23fc409813f02de))) (q (q (w 0x11f407540cd8002 0x61a075c1531cb6 0x33449b81538a2e 0x2272066c1a30022) (w 0xe3c0fd818786e6 0x3d5c5528eb9176a 0x24a446b88330202 0x3340b7881311de)) (q (w 0x4fc309800111fe 0x3e3c20585c48313 0xee460684ef193e 0x7d42d6897b0e6e) (w 0x1c6438d871d1286 0x321c7938bc5107e 0x19f43cd872f0eca 0x40c07d86751f1a)))))) (q (q (q (q (w 0x2ed41bc837303e6 0x6640d1c6131d72 0x23fc49488d70312 0x14a4409800111de) (w 0x3340b7813f0022 0x22dc09685908313 0x20cc0808f131dfe 0x5bc409800111fe)) (q (w 0x24dc33280cd064e 0x42066c0110312 0x3340c4893702a6 0x1f0c6268782819b) (w 0x2ed433e8bc51336 0x235c4198101154a 0x1b4032816f1252 0x204c47780cd00ee))) (q (q (w 0x4fc309800111fe 0x1b628583e280cb 0x19448b82c501d6 0x447f84cb116e) (w 0x1dc02f816f027e 0x3347a5849111de 0x3d2a032c0111026 0x24dc40980cd0f8a)) (q (w 0x34aa008c01100ca 0x10ac2cb40658cd6 0x1ac0fe82171432 0x15f41c289191246) (w 0x184c071816b0b0a 0x14044868065126a 0x24a446b84fb09fe 0x441f9800111fe)))) (q (q (q (w 0x204c419810109e6 0x30647a088b6819b 0x204c00088ff0cba 0x33449b883309e6) (w 0x32c2148c1081c7 0x1dd438d8a0b0fae 0xef457686850d5e 0x40427a84f909d6)) (q (w 0x24647a6838481d7 0x4fe40980110b0a 0xe140388d1b0fdd 0x19944098011027e) (w 0x24d4075890d027f 0x20cc066893701c6 0x447f892911ae 0x33600883f31026))) (q (q (w 0x24d40898507126d 0x23fa071c4f311fe 0x4406684f30216 0x139c4d3410b8002) (w 0x1be45684113833a 0x1a454a837f09ce 0x2ffc54c84e282a7 0x4c40a987ef039a)) (q (w 0x5ac0b3812d026a 0x3c4c45b874d0226 0x13d4279892911ae 0x38c557847709f2) (w 0x33408589371026 0x54e008800111fe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,6247244621162274576897000398282756),(2,569519521387264314459261501481),(3,614073875866217661653094383761),(5,1148557008570081332),(6,14161658060),(7,9187446923794593243177),(8,136352864862261),(9,4665503911648129457602633107906601),(10,4665503919204469264050269549879337),(11,41210895595382668150459099492113334417),(12,9798992004),(14,6789194543930004275240),(15,4612122901679660310548),(16,689133216293068933),(17,7221270710536817952140875106910213),(18,1878030183618002949),(22,8412152194057900466201),(23,515044718533180521813973803150),(25,123707407442073),(28,1121514516997251124),(29,17114603735),(33,12483674284),(34,123709957939360),(35,9335079445721493610551),(37,140204578291884),(39,7674597723771606499463),(41,5030488237823707411834711841251336),(42,76170812710008775860723753),(44,896320791733747847),(45,103915527053364),(50,139103322226889),(54,68010157851480476206940305),(60,12986944728738600443921),(61,13758570629),(63,79723788034088),(65,84121834545192),(66,1117003218775326857),(68,79723788017704),(70,84121834528808),(71,138548733771828),(72,84122371432488),(74,9150566955790159380496),(75,110511187370024),(76,7379382251952721133609),(77,900803498022608937),(78,1204276),(81,140200551833772),(90,515044717463179285298995593348),(92,1216014784571498502),(94,71938096854073946101915783),(98,7637843850511506276487),(101,175927296401417),(102,1116978479696175157),(106,4259615216634682837613948536345555779667214380),(107,76170812957720502415564841),(109,140754602909879),(113,9150548941391650586719),(115,1121497474499608630),(116,123155570753623),(117,20771337609746380410824308784919453721),(118,1387190605624811561),(119,32946918338680239438708780),(120,1491011),(121,14362550358),(133,1116976278995198005),(134,828752501658509364),(136,118208037281844),(137,5699666615676054027702727021600788),(138,10000425012),(139,707149264204210309),(140,74961444497329386017726473),(142,1031424930250530868),(144,10268876852),(145,6936777500419930759220),(146,16644890724),(147,4612140935322240917521),(148,10000310324),(149,828762948428464278),(159,9408956494004718313501),(160,6457081081462711713832),(161,10268893316),(162,548888),(163,7261734054629727131314445970366503),(165,1117016416606322833),(166,9408848402116439638112),(167,1416267479735343670697610428981491993435193373),(169,9150269661035987640340),(170,4426842216587482886860787967758909355703238660),(177,49183464248426962298819205536252354581),(178,138555177050236),(182,689133765310586932),(184,144295842370696158860698991028647724523542),(185,436896997912944648),(190,828762947488784520),(194,1270064574820999191),(195,2576128482901691178553171251347460),(199,139100905914420),(205,1771072099553237975057),(206,1265580221278158914),(207,1153061707239112876),(209,11602063187184626294377348216447309143814460088328),(210,103915459944500),(211,5030594717594445920247897218326673),(212,16980386007),(213,828760199649271860),(217,34088551858198),(218,1148554809278390472),(219,631424986422453832832372605068),(221,6715321992092735422480),(222,30528992835899746945236997),(226,139103322226903),(237,138004078428293),(240,71946615422695656987404639681611186180),(241,8458527413569567915109957092343828),(242,1121500773101920308),(243,982999348172499781774869766169),(244,17614360255191490793514664174337335317),(245,7674624745369370665000),(246,876646),(247,95118829854772),(248,27649892407),(249,20771337532982914156803583276543442950),(251,24741763153925),(252,172884213733456389944582322237235974709256),(258,10773132750418941878293),(259,391851654649405462),(260,1387138925357015081),(261,95118829191208),(262,95118829854760),(263,90718635196456),(264,125905154768936),(265,136901614051380),(266,125905692565556),(268,38387896242242555669504073),(269,1026915284114505769),(270,1026911433608568873),(274,32040260790883575384055833),(277,4686022490508392587311),(278,75262347570453419945009193),(279,3579091728799552012305),(280,93702598165064096694992915),(281,572010485298888759),(282,100617059360808),(283,100616522227752),(284,127005875298344),(288,983009018693486864887382687748),(289,1035923583015108649),(290,828760198978109492),(291,1116994424627699753),(292,563008784071827497),(293,8449437548705657290792),(295,1540278906820091926),(298,8539149489011801589452036743962649),(300,695760690085319935588718723138),(301,940872212478506147679471943739),(302,6490633543660682701473053613244474),(303,38085074311363111413989420),(305,140204444491933),(308,84122639941766),(309,1148536114761842854),(310,53332622934064),(311,1148515222295814196),(314,136901614297140),(316,1387168612170965012),(317,17614360213099715810746817313272700945),(318,846774597487591476),(320,1265581320588156950),(321,17047003262),(323,7674683292164526555269),(325,69219341984059482428383380),(326,4685936918815998140441),(329,3133424859191332728320037192084254459007631385),(331,125908175331380),(332,1008906931979452512),(334,1022615550695096432278163087401),(335,1720444885033271343),(337,472950223541218124266982146088),(338,74960780162308171616534553),(341,8191061518541202309268),(342,140754603188446),(350,19084547268777612254327993814042157657671331695553347957497862),(351,125909182701783),(352,11879702568),(354,7674624743720103247912),(355,11879686184),(357,11879456808),(358,1116994424628510761),(364,1396163716931960851),(365,12282388532),(366,12550823988),(367,12013690932),(370,12101501001654058819601),(371,92797499480925784956904158197163502211151017717997574),(372,103372308125991632708026390),(374,391842307055493139),(375,9408668240538688847912),(376,18857926673),(377,846777896022474804),(378,103916265185332),(379,109411407282228),(380,29319661214948087363190792),(381,792320012448531250890679009321),(382,12349120564),(383,1153060608130220220),(384,101717106917416),(385,101717107744820),(387,6493974569610130808872),(389,1022632168001088806074351689766),(390,8301967178909223223446),(391,707147614802567220),(393,2924897),(394,563003285842878534),(395,21103644623548494313389134762993754137),(396,828762948495523990),(397,123159664394264),(403,1116994422614433833),(404,833265996822650921),(405,140202162569366),(406,101717107744808),(407,846820508001935232743575568406),(409,138551149953077),(410,136901613223976),(411,1148541614937268381),(412,139100905775156),(413,1139511322648936488),(414,14094114868),(415,1387224147104800804),(416,846777897297674292),(417,140204511314097),(418,1148548762098712766),(419,828762946817654836),(420,572025878663061559),(421,1878056574447427625),(422,454892702778392617),(423,1013423726082072711),(424,140204713115831),(425,5699666615676275420161756730138644),(426,140204713115805),(427,12819292332),(428,1148513574035103796),(429,7707630123940456252785615486599196),(430,1121496923536261172),(431,140200014716980),(432,115461875507252),(433,1148557005885464733),(435,828760199582089268),(436,76169374120717993496444980),(438,2287643989510923296790),(445,1878070867561734170),(446,8620613410834464142582690921914376),(447,119687567288493311217205314),(448,172884213733461341704850207277022378893337),(449,140754468323485),(450,1646632),(454,140204511453359),(455,328789163828781076),(457,14020966716627682312237),(460,1818839),(462,7563885725885284810792),(464,2576128492271936299822959005212692),(465,1121500773102043188),(467,122609976574048),(468,139104865411198),(469,1026938924822200416),(470,905307647808536721),(475,1459208065542299652),(479,115462211051653),(483,1026932878649892996),(485,140204443902004),(492,807160482324201356930176049158),(493,563003285104361501),(494,1842148177978671145),(496,22541666254865),(497,8191178622027387027601),(498,1040442027123286151),(499,1416266117775047627491371833609860220050440217),(500,1153060609606402205),(501,1715930838569099332),(502,1035945575865450695),(503,963883583378350223),(504,29140078370824),(506,31133049917346786107006998),(507,38387195256937462955843609),(508,15385147560757058314260),(510,1139506373773656209),(512,13490167961),(513,12101424440460393652249),(515,8449622213886727463047),(516,9335079406134445023319),(518,15053020595190753755202),(520,31133566412661803815411720),(521,9408956471466475569206),(523,14094147636),(524,126457260597391),(526,38388006882169101574660118),(527,8744788131264694026292),(530,140204712583325),(531,114860939934234693262360653),(535,74961444515354237941719180),(536,59485508650031222213458178638443257922),(537,126035128835749417312296977),(538,1026935627428962436),(539,2535541389538761922537201885978646),(544,13209409044479287631951),(545,53174799220554466331786296190658822150),(547,122112945239815046927032358),(551,564561108005467712557026713620),(553,140204444344510),(554,84121633194036),(555,14093884498192760496183),(558,633896634670517785849616531606),(560,7563885732483227066408),(566,140204712501300),(568,1445684619390435333),(569,262472305868950137102397882384),(570,123708951306400),(571,136354073288905),(572,170158797820741757707687475583432677031944),(576,31133566489222998286213145),(578,140754468323380),(589,17114325164),(593,123709756727431),(594,5152356030624469916346449436155945),(595,4685909891718528278550),(596,1153061708313116820),(599,1121496923066540180),(603,12282175540),(604,108202661326193491427246103),(609,1130498624762978356),(611,68916520251368111275745332),(612,446468079699694086255682271519898042122256),(613,4686035996358532849689),(614,1153061707239055532),(617,20937876489859058136833828505528745992),(618,194067963387921),(619,124826092304153396034289690),(620,999917328870719671),(622,1396185707164614678),(623,38388006895679899986894865),(625,12483698833),(632,2576128492271235292016912531398676),(642,13208332681420103868489),(644,77076695566629534834950196),(646,140754602811564),(649,1153061707440578720),(652,778601280548257691017956355788868466838126606893940154376),(653,1761481),(656,732916120596831347971469942792),(662,1751958533391704108),(664,67102393526067036201074820),(666,7932928714643803881604),(670,9408668240540165390376),(671,9445849982155896750237),(675,15436906723),(677,75320707457044),(678,9187302805305969246343),(679,328796860410282001),(680,4612235513113841410093),(681,1062963875027230853),(682,1035909834756816920),(684,17114833118),(685,10537312308),(686,882806693041438772),(688,93394131715169874986065961),(691,4685968447310246895654),(694,7674624745370176069774),(695,125909048418501),(696,572025878663118877),(697,7563957790077264994440),(698,8781690626611434561671),(700,828746454008995975),(703,1892392),(704,138555176222792),(707,1876008),(708,1012754948353606347544638758937),(713,905324690440110213),(714,74961333816857800760606745),(718,9224385462233481183389),(720,169328750534692),(721,1265581320789745743),(722,1387164214124494889),(727,172884213733461342611802763350782247247897),(730,689132665798303784),(739,1648386740299874350),(742,633896634412146261481529671855),(746,126034243279441138448408582),(747,77078171616918100075774004),(748,1144045712428351662),(749,1585335794821341257),(751,1153061707440701630),(754,77682302390743850795761800),(756,139104932773974),(757,136903559774294),(758,9482419175391788892296),(762,563003286044172317),(771,623991299749632836744430034969),(773,14647043593583743614985),(774,1720444885033345071),(782,32039854985043498058162197),(789,1603336999258169389),(792,973058653721318497156032217154),(795,20937876497285489741964483696322510914),(798,13134644785966536564809),(799,238713322655129605),(805,69125535169973456806631980914022957062),(817,71947041400352655986627024470765936658),(820,71282427402458384919758670520064876564),(824,2039848),(825,3948067158065498464297),(827,16643833896),(828,3449113),(829,140202833739933),(830,1823994134176776196),(831,3318039),(832,1842008532686258180),(833,84672462872628),(834,1878069770264682516),(835,14093884498193632993367),(836,435607954788804544791999896000321412022276),(837,21475876919),(838,3449175),(839,3547445),(840,69825297047590),(841,68725987065947),(844,3318031),(845,3481873),(846,2695441),(847,4686036002953455116317),(848,3252501),(850,421967749281364223386256700565464404918293),(851,905309846563332239),(853,3252503),(854,8296352310013454361379438493581316),(861,3514649),(862,3547417),(863,3318043),(864,3350811),(865,2629917),(867,932333093527847048),(868,14429659188),(872,1121496923536334900),(873,49183504813245866964854251157456994308),(874,3252519),(875,3800452665380647936007),(876,9408969982263881269300),(879,15238595941778422685775),(880,3481897),(881,2150098843603716459575852614696964),(882,3547433),(884,824242854515867700),(885,1783483730447679532),(886,14352044320389790793794),(887,1819512527466643500),(888,1842030525603495980),(889,32038674262801896899411984),(890,13208440770560342483014),(892,1589839394112970772),(896,1042469140390452431277776936985),(897,15237402456538739040278),(899,8376949633909195151592244694401028),(900,103367843513969610435272711),(901,8191286718313780134033),(902,3547447),(903,14499618272979467206722),(904,14794766178158820032578),(905,14942340130748496445506),(907,123622995624126565484666905),(913,3547457),(914,1117012568382734481),(916,3252551),(920,279249567927812104),(924,3481929),(925,1616836251590639624),(928,10920936384940078211079),(929,14610298737421724516418),(931,140754468315188),(933,402911936754039420039921973648824408883204),(934,12282208403),(936,119860593139845),(937,6789122479187865673780),(941,1544804499565822014),(943,4612122919274463797284),(947,905303799182205060),(948,963850593599782998),(949,77076548127799228436258961),(954,3514721),(958,3416421),(960,3481957),(963,123158792011872),(965,3449191),(966,3481959),(970,5172554243986944112202939708252212),(971,255039829302720546188015509512),(972,14362132566),(974,968374534258720808),(979,1819630179841818641),(980,1585320401457242185),(981,1040432681274671254),(982,140754468692168),(983,1878056574514536489),(984,1121496923267866772),(985,29319919527911915526496276),(989,762603103169222970812420751366),(991,614084151735684356859524358184),(992,4686022494356817502249),(994,17114603665),(995,4021840609816753848364),(1002,88520953921552),(1005,7708187255893969360900892949757981),(1014,77077507516134644034158792),(1019,9445804948358646071469),(1020,8043717261627418091656),(1021,68009087940328049276493959),(1024,15053034108739421585474),(1025,136354073264332),(1032,14093884496543895789647),(1036,140754468184116),(1037,1365185175439756402694),(1041,1116993323170717828),(1048,1711436586065436741),(1050,140202833707198),(1052,1585320400987480137),(1054,1004389038700986501),(1055,69827377856560),(1057,1720550988039823407),(1058,115461875343412),(1059,68725987041367),(1060,208915598680155),(1061,572013781216305193),(1062,1585320401322975249),(1064,1585320400987480081),(1065,123709689569484),(1066,1153045214631919776),(1068,14021128846212858519629),(1069,269902968788186869195566759985),(1071,17614238560735380225243086713983975468),(1072,21104029974474776529288369846882811928),(1073,13134545706772720951337),(1077,12618144960200965808201),(1078,29319919473868719998050326),(1079,140754199715892),(1080,5030594710340632617528804766785671),(1083,7010483408622471749767),(1084,103366375186484),(1087,8437796863928817633475094720487442),(1088,140752589676704),(1090,689131016530862120),(1091,123159664861280),(1093,13134969046239419998249),(1097,37783433282871452972195881),(1098,2576140869556192473976843096408108),(1099,136899398795288),(1100,38388006895661207014055961),(1105,139100570230836),(1106,17114833071),(1107,14942159953224739758086),(1114,1333121018059104264),(1123,53337808882163413455902989872970145817),(1125,8449410521610939695156),(1128,12987985061900783788040),(1130,1139537705760907317),(1132,136349240836228),(1134,123622995624126564679229460),(1136,900803498021822473),(1142,1040432681274720431),(1157,119860794851473),(1163,981871040161447976),(1168,8032705751221024314995693410861085),(1173,707149264069992583),(1177,15089828501747556081668),(1181,12618036868861838114889),(1182,77380587570812984449597492),(1184,3209981195944441618440),(1185,563017030408970281),(1186,10331005444217588883464),(1188,1720444885033271358),(1189,115465919361872275654205518),(1190,3800421132487614603289),(1191,3468379737509561810952),(1193,3383639),(1194,2810185),(1195,31133308234815862963617800),(1196,3383607),(1197,2287643984011888607240),(1198,3416445),(1200,4612235513113774637133),(1201,140754199961652),(1202,436899197472710678),(1203,153933305790469),(1204,423386195406520339),(1207,210564999929897),(1208,1540282755446104086),(1209,2056340),(1210,140754468831380),(1211,1139537709519003701),(1212,17114521753),(1213,3383679),(1214,4686035998008136097847),(1221,7637807833260030664854),(1223,762604010232545085105524555817),(1225,76168673036345256067563573),(1226,311992929939422362203222278210),(1227,103366442246196),(1228,3579091739247999860806),(1231,101715093651496),(1232,1612420065151172678),(1233,17114521750),(1236,1148519072331612310),(1237,2892097),(1238,34088417640484),(1239,1794196),(1243,1153060606586691772),(1244,14094541001),(1246,1148554809278128180),(1248,140202162593927),(1249,1720444884831944759),(1250,1445725305884565583),(1253,1992356458997280194564),(1255,7010469897823791005838),(1256,1945624864925425743),(1257,13758963860),(1258,9335083923479846879284),(1259,1860020734655873062),(1261,81922609283096),(1262,136349710721076),(1263,262470492037476332793191841836),(1264,14698094644),(1265,118210654609460),(1267,1761428),(1268,950360687451996212),(1269,13134536684179162431493),(1270,1540278906014343187),(1272,3416373),(1274,3579091736498750930966),(1275,100616321048628),(1277,138546787024920),(1278,1013396238090027144),(1279,3383655),(1281,1720444883154198590),(1282,950360688727212182),(1284,140202833739929),(1287,2547774),(1288,136349240819719),(1290,3121509),(1295,125908712833230),(1296,14899929238),(1297,1121498015665127448),(1298,1396185707164614694),(1300,69822679760934),(1301,69827377725502),(1302,311992928758686608703602655273),(1304,2629929),(1305,58488547095799759462933123253595029532),(1306,9298010288047657279635),(1307,628941247698974383220416757902),(1308,4612235508163019161636),(1309,314470321470415540720478142508),(1310,936832844864520327),(1311,1010196854899879905402200621122),(1312,3579082725450735730696),(1316,12618036865012607426579),(1317,3579082725450735714312),(1318,262473513798528459466831339524),(1319,3449129),(1322,563017030140919888),(1323,169328482099236),(1324,4612172462716038299684),(1326,12618144956902162448454),(1327,2576175538225075449395465035399212),(1329,13134536697924198768681),(1330,15369183365),(1332,3514711),(1333,31133049917338539434254358),(1335,29140413972516),(1337,279245718563242001),(1338,208915733127260),(1339,563009333559525456),(1340,1860038328989663302),(1341,2891838),(1342,53332622934078),(1343,563017030140674077),(1347,68727664902206),(1348,2576128492271973256361501207535641),(1349,16845930644),(1350,3514697),(1351,139104932274228),(1353,1067478469435760772),(1354,1787965337157812228),(1355,228700096462856),(1357,1261030437330010129),(1359,115457101795687044351639596),(1360,10920963413135516311560),(1361,1771072099553237975048),(1362,423386195674996755),(1363,14130701413051953504329),(1364,1878069771338817604),(1365,68726725247024),(1366,141303955308668),(1367,17114554525),(1371,1337624621243465764),(1372,436899746289098769),(1376,13209454080476299665487),(1377,846777896961876020),(1379,3579082721599223398417),(1384,1585335794821341201),(1385,140203706245310),(1386,1261038134985170951),(1388,1002816059322052934992117514246),(1391,1261048030589820950),(1392,69827377725495),(1393,1148555359906676919),(1395,10920927384338228887560),(1396,34088551882790),(1397,15385147562958699012137),(1399,2951807853050911178760),(1400,138555176222816),(1404,137454121574547),(1408,140203706269883),(1410,14905446627756126642193),(1411,7674552683927042113669),(1412,1071983720074371111),(1413,1212563),(1414,986391683225854100),(1415,14094147737),(1417,21475172369),(1422,14430011540),(1425,10920801280799883444249),(1427,936844940499099784),(1429,1040435979809603719),(1431,1040455223410835663),(1432,123709756727494),(1434,1117010917370028164),(1435,900799093062967305),(1436,1153061709118447806),(1440,122112945239815046994165782),(1441,14905469169393964777511),(1442,15237474527328594370598),(1443,31133566489232894025179177),(1446,12101519029247312207942),(1447,1153045214564835488),(1449,563005484932898857),(1450,10268778629),(1452,8781474434586324025489),(1453,16980582584),(1454,906280312266797301755026128942),(1456,1035942826683719814),(1459,229254952820777),(1463,138551150108828),(1464,1992356458997481521156),(1468,34088551882774),(1471,13208332683068834390054),(1475,1720444885033402430),(1478,1130533264211607716),(1480,140204713124047),(1481,436896997912944662),(1482,139104932864184),(1484,93393320049403090404974596),(1488,14647012062339038109700),(1489,86321931657268),(1490,1261030437598470149),(1491,13208364209366676987945),(1492,1148544363783618662),(1493,1761476),(1494,1585335794821480477),(1495,13208364209366677250121),(1496,139102919516317),(1497,25994340335139282386731012),(1498,69827176415294),(1500,69825297104955),(1501,1585336894333083677),(1503,1396149973036507155),(1506,1819524075560099884),(1508,136901412061238),(1509,108313439338637),(1510,13134536697924534214661),(1512,14429691956),(1515,58492522495126516876928237622786449452),(1516,13208332681418425950249),(1517,1720444885033271351),(1518,2951807851951399550984),(1519,4685909891718528278553),(1520,1540298698364862486),(1522,980480551374888635134881865794),(1525,13154623641),(1526,11437373169107428777991),(1527,62871559003799854209179781),(1529,12101519016052702519301),(1530,25503432811),(1534,208915598639163),(1535,74961075566961964667256977),(1537,136353871487108),(1542,1878069770264682532),(1543,563017030140936221),(1544,262470492148165809933201719312),(1546,2804229396311583113222),(1552,936844940499099788),(1554,1711436584656273453),(1555,1540282755445891091),(1556,1612345298024325127),(1562,8032705751221024315005589015511069),(1563,63473212927221098099327446318045315116),(1564,968378385771675814),(1566,210015244607582),(1567,12618036865013211799574),(1568,124825391327875845084078121),(1569,1612345298225651719),(1574,1711436586065633325),(1577,12101501009351378804744),(1578,19949194611138482535448580),(1579,108312969494662),(1580,1540284404982276118),(1584,1148555359436914878),(1585,10920927381589449711621),(1586,732917933985686871803571765256),(1587,628943060570866151695617171481),(1591,14093884496543492988990),(1592,1711436584052203597),(1593,55011880739633654970171446),(1594,15369609364),(1596,17114833084),(1597,855784546460033047),(1600,4685936919365754150934),(1601,122408425186410819356295234),(1602,3579091732646768836616),(1603,1819512527466668073),(1607,229252134248484),(1608,572025878663061566),(1609,572025878662799389),(1611,17047543934),(1613,22541666271249),(1614,14647106643980540108804),(1615,1720444885033402462),(1616,7564011834922329342097),(1618,1540282755446136851),(1619,7674638256168252850309),(1620,21475205137),(1622,1747456585514975276),(1624,17614096554156082120619024945135108102),(1625,1585320401457192977),(1627,140202833682585),(1630,139105000005857),(1633,31133418946813199999639560),(1635,139654687866952),(1645,1950092727203307561),(1646,101165338599559),(1647,720662261975376012),(1648,828750302635262087),(1649,4612122919274464075798),(1653,14698446996),(1659,99143871148959455724503044),(1660,8377105639140408215795171444056137),(1662,1261055727171215367),(1663,33249260510085932839911446),(1664,1544791303614152742),(1666,14905446623357744545814),(1668,1117016417277452492),(1670,4685936917166730846270),(1671,17614319690372887953074616392818409476),(1672,563003285842878486),(1674,108202661339699891323461673),(1676,1720453),(1678,1013423728363749521),(1682,16711950520),(1683,1153061707239112879),(1684,1117019166727536681),(1688,3854113441943198152676959230550089),(1690,1720444884832075831),(1691,8301967182757513920662),(1692,1153061709118496990),(1693,154489773064237),(1696,1013411083510292628),(1697,2576128491667288936085707345477676),(1698,140202833854665),(1699,3959873558),(1700,1860043277530087462),(1701,125908175454341),(1702,1153061708313141438),(1703,140754602811582),(1705,14899929286),(1707,1761413),(1708,7563957791726800871560),(1711,125908510998661),(1713,12617996332615961337863),(1714,140752589668509),(1719,1261048029516054545),(1720,16710697027),(1721,169328482099220),(1725,115465919361883271307444302),(1729,69822679785492),(1730,572013783833567273),(1732,130870131137938629398536230),(1734,1148518522240155798),(1735,17114833125),(1736,17114800312),(1739,17114833101),(1740,6789090952341408063624),(1742,31133566520765789206003734),(1743,69827377741886),(1745,1144037465621446861),(1746,140204377366732),(1747,1261030437329993745),(1750,7010555477762455486575),(1751,140754602959001),(1754,140752589103249),(1757,15235317908),(1758,193520556818509),(1759,307041169708493860410606764060),(1760,1026944425064693846),(1761,9187491968584946090036),(1763,4686035998007800291353),(1764,8449590684840776802444),(1765,6247229765881803170348101124898822),(1767,262470492037476332790507159556),(1768,1819630178432114729),(1772,13490135173),(1778,2150158273491163044391432973639684),(1780,2150190453584401461496005454520324),(1781,140203236532407),(1782,732949363068065805943653335046),(1790,124826276812127629019258942),(1792,1387164214124453908),(1793,140754199961753),(1794,1153061709118447799),(1795,1153061707439792191),(1797,454892702644117512),(1799,983009019209995691254937231378),(1800,15237474523479968129046),(1802,9408771827179080302737),(1803,1466516),(1804,38388006954235494054682697),(1807,1387137825308483604),(1809,7305658333200229924999),(1812,855785096552431751),(1813,1819512527802261548),(1814,973052910991602402545413726274),(1815,184667377609375761),(1818,9445881505702410117273),(1820,262470492037476332793191866409),(1821,3800421130838347161625),(1822,1148541614467727495),(1825,262474421489161483201370275844),(1826,1603338098971279396),(1830,140752589611168),(1837,136351724003460),(1839,21103644603738430964414112925221240876),(1840,136349710737540),(1842,7674764365205163180177),(1843,136354543165644),(1844,7563903741933061734533),(1847,172884213794315999365151217887529065201710),(1848,2951807853050911162376),(1850,762603104460553606615871422470),(1852,140752589529248),(1853,34086538346504),(1854,140752589643936),(1855,986376289861664908),(1863,6493961058811382956168),(1865,16710942820),(1871,981897982156275784),(1872,238710573137821704),(1875,1892424),(1877,572008833883742228),(1879,38387195238940657974698025),(1884,423386198627786759),(1890,9150274191577006022788),(1895,9150409305613543809165),(1896,1130507972356915350),(1902,1153057859149897888),(1904,1878056573507805204),(1906,3726571094801937276948),(1911,1286291),(1914,1540300898059345987),(1917,62568921720526574835605640),(1919,3468379728163712974868),(1920,1139548711078707401),(1923,139103322087625),(1924,175926021578769),(1925,169328750534676),(1929,391843407707971604),(1930,1333105624627838993),(1931,125908712800453),(1933,188022797295683),(1939,1819630179841818665),(1940,125908243038405),(1942,14631420108),(1943,16980385952),(1944,16980385945),(1946,122406174444905658178486278),(1948,1387164214258737193),(1951,75567014310889463180001434),(1952,391843407708004377),(1953,255046176679795866753950859272),(1954,3468379728163981434902),(1956,10330568524684251570193),(1958,3726481016211514793992),(1968,1585320400316342301),(1970,175930383654953),(1971,175925551816745),(1974,515045625780947561594479673489),(1975,5152286701149666038394332898271368),(1977,13209454080476500992079),(1983,21475205161),(1987,1365185175439622160390),(1989,446468079699696563647250176208109058965570),(1990,15089733919008555704326),(1991,99135717629532080812924953),(1993,1143996227424518168),(1994,855784546461073543),(1997,12618036868861837647879),(1998,124825649622825273462874167),(2002,4685936921012873895977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x390c15a87a116b9 0x1c84273839b0e26 0x1acc35d819d13fe 0x139c093416f8a8a) (w 0x5a44998127881a 0x2542bf892302de 0x13e427a892911ae 0x23fc0858937155e)) (q (w 0x33407185851232 0x3ec08180110002 0xe6a0b7c81302a6 0x1c8427385a11c72) (w 0x1ad435d819d13e2 0x200c2e78ae28313 0x10344d484210c0a 0x6240b48717025a))) (q (q (w 0x5bc19381fd00a6 0x13d4279892911ae 0x42c49b8aaf09f2 0x38c2c2891911fe) (w 0x444098001019a 0x1847c6812680a7 0x1c6c2738c0c824f 0xac47c6839b081a)) (q (w 0x2543fc806303fa 0x14c02f81270fde 0x2abc48c847702a6 0x235c27a84f90b0a) (w 0x38c40988ff1252 0x24dc0008011019a 0x351448640538216 0x13cc085893700a6)))) (q (q (q (w 0x2eec12e40538022 0x1c6c2998dbd0dbe 0x1bdc37f89f10eea 0x3aac1bc83731cea) (w 0x161448c83a900c7 0x441f9892911ae 0x3d0445b81350202 0x23fc41980531e8a)) (q (w 0x2eb2066c8130002 0x24d4071c4eb0df2 0x20cc0808053019a 0x3c1c73340cd9026) (w 0x110c1c2406580ca 0x1bfc4f886bb0e36 0xde42c289191cea 0x24a446b89371d56))) (q (q (w 0x3bfc09881350022 0x23fc41980530202 0x20cc09f88130002 0x252066c0cd121a) (w 0x110c0658dbf099e 0x14cc6de852f0dbe 0x1aec3ba871b02d6 0x39d437b86ff13e2)) (q (w 0x3bfc755813506f2 0x3340cc892911ae 0x25a400885851232 0x14c00088ff1026) (w 0x3bfc09b88b68217 0x42c49b8c7906c6 0x24d447f80531026 0x14fa085c0cd0002))))) (q (q (q (q (w 0x2434245866b1e0e 0x33400889350216 0x1b7c62688948217 0x25ec3ba87c3193e) (w 0x39d437b86ff0d1e 0x184c1bc837312c2 0x24a446b89371b3e 0x14c77f81350d26)) (q (w 0x161448c800111fe 0x49e00888130216 0x32140b584670225 0xaf41cd41138d26) (w 0x257439087791c02 0x1ad435d86bd13e2 0x1c647218a78827f 0x17dc2fe868912c2))) (q (q (w 0x4c434982eb1e16 0x4fe77f8135027e 0x1dd438d80cb0a65 0x248a065c6ff13e2) (w 0x32c7008069027e 0x25446b89290226 0x23fc0668127155e 0x161448c80530002)) (q (w 0x4fe00888130216 0x4fc16782391b19 0x25408980cb05d6 0x22dc008892911ae) (w 0x49c557812d1e26 0x42c0298eff019a 0x32e409800111fe 0x1fbc17084e317fd)))) (q (q (q (w 0x32c19383e11352 0x1d340938aaf08ee 0x3c4c77f88b7025a 0x44409800111fe) (w 0x9e2065c0cd00a6 0xae438d883f13e2 0x2a5433e86eb0f4e 0xb14036406980d2)) (q (w 0x1b63f7848b012a 0x90c37582710f55 0x1ac1918871152a 0x1fbc593806d064e) (w 0x4d40f9805f00d2 0x235c77f8969025a 0x23fc008848b1252 0x243406681cf0002))) (q (q (w 0xdbc6c188b70196 0x204c755837306f2 0x1a649b80530216 0x334008848b0cf5) (w 0x1a603480cb121a 0x42035c3df0189 0x3054431406d870a 0x1de43c287091b7a)) (q (w 0x3ec0fe86630eba 0x25dc491806d012b 0x14c1f9892911ae 0x4403485851232) (w 0x204c00088ff126e 0x19f42d18cfc818b 0x1b44a18bc513be 0x1a4c4b0837906e6)))))) (q (q (q (q (q (w 0x31449a86131b3e 0x40c029892911ae 0x1a42c2891901f6 0x23fc49b80111026) (w 0x399c29d40538002 0x122c4e981cf018b 0x3340088053121a 0x332029c06901ee)) (q (w 0x1fe2065c05306aa 0x2504537805f0562 0x3b3c4c9410b85a2 0x2ffc16182c90256) (w 0x73408588b70e9a 0x334557847701ee 0x1b40fe832700a6 0x4403485851232))) (q (q (w 0x204c065800111fe 0x4b4167841280d3 0x1c464d8a6f1282 0x7f403487ef0576) (w 0x161448c806d064e 0x447f80530022 0x116c1f740119026 0x30405a4053946e)) (q (w 0x18cc213898e80d3 0x1b63db86f70eda 0x14c2065c88502e9 0x18646e740cd9cc2) (w 0x2ed44e28469020a 0x13ec34582331b06 0x129c09d813906ee 0x44e53d8cb28217)))) (q (q (q (w 0x127c2588587078d 0x2440a08917014a 0x44c3f783fd08c2 0x24d408d837709f6) (w 0x23bc08588330396 0x447f88d71252 0x1022089c011126e 0x46c0ba81278aee)) (q (w 0x1354659412b8396 0x91c491812b0fde 0x42c41981131d5e 0x235c47784a7025a) (w 0x23fc27d80111252 0x24d449b8377060a 0x2d0c32741138002 0x12430d897b0cfa))) (q (q (w 0x1c64101820101fa 0x360c3488b79176a 0xddc168868b135a 0x4ac20088328257) (w 0x235c08985851232 0x24dc27d80111252 0xddc430800111fe 0x13ec008816105a2)) (q (w 0x44e00088ff126e 0x9a209fc4fb1a19 0x54e05d8141821e 0x74404880dd02ea) (w 0x14cc15887ef08c6 0x1c643b683971966 0x23bc49b84fb1bfa 0x5241968cf882df))))) (q (q (q (q (w 0x2440a081748313 0x1db465987ef03a2 0xdbc19182370312 0x5242bf892302de) (w 0x23fc477893709f6 0x44c45b832d0002 0x1d34065416f8022 0x46c19681490396)) (q (w 0x1d42378cc28197 0x136c39280b48313 0x2ec0e381bf1b46 0x744087811f11b2) (w 0x7ec6438a6e816b 0x125c09e89cb0cfe 0x24ec0f9c2290bfa 0x24a44a98b4505d2))) (q (q (w 0x44c27d801102c2 0x23bc0b7813f06e6 0x80649b800111fe 0x3d845dd88390819) (w 0x80e38c876d07ba 0x85e65989ab1625 0xf4417580fd0279 0x27c452e84bd0bee)) (q (w 0x1e6c38d894b1af6 0x20e438786ab05f6 0x13ec7b08c351776 0x3f6101897b12a6) (w 0x2462119cb710f75 0x12ec57384931a96 0x8cc1e880670092 0x1a3c372801b0e0e)))) (q (q (q (w 0x66405a89531eca 0x22dc0a4839506de 0x80407e87790e46 0x24a40b081130406) (w 0x5bc10b87ef11ae 0x13ec294801111de 0x12600088ff126e 0x2462119c23f1c45)) (q (w 0x87c0128f170e96 0x12c419281810326 0x38425082e301ea 0x3bec02482330032) (w 0x1dbc4918199016a 0xe6c15883730dca 0x1c8c1ca836f00a6 0x80c10080fd0ef2))) (q (q (w 0x52446b892902c2 0x1fbc0e88113116e 0x13ec477816f042e 0x14a4008893711fe) (w 0x85c3f781270002 0x24d410182011246 0x4449488d70ae2 0x23fc477893709f6)) (q (w 0x3b12012c16f0002 0x35642174049810e 0x46c73f89930592 0xe1c7b740538022) (w 0x2ec0c589ce816b 0x2ac46c83570086 0x2d41fe8053014a 0x52408d874d0092))))))) (q (q (q (q (q (q (w 0x4410b87ef0faa 0x44c45b893709f6 0x14a400088ff11de 0x96012883302de) (w 0x6e40d889b91e7d 0x1ac1918a051e02 0x15c446c8935046e 0x5f40bd8833021e)) (q (w 0x24dc27d80cb0b26 0x25c196800111fe 0x22dc0088149004a 0x2d9c38d406b8226) (w 0x284403140f59626 0xeb407b810f023e 0x161448c80f50fde 0x24dc27d892911ae))) (q (q (w 0x941f9800111fe 0x22dc008814900d6 0x2140bb40638226 0x72c0a4874d0236) (w 0x44031883300d7 0x960128113116e 0x2932031c4f30ab2 0x30342198395020a)) (q (w 0x185c4ef87230d0a 0xae415a87790ede 0x13ac1ed884d14aa 0x24a446b8063126a) (w 0x23fc27c84f5116e 0x216477846f0002 0xe7207ac0af01bd 0x169c53b40fd8152)))) (q (q (q (w 0x29c1068463051e 0x654021411383d6 0x71c0e18803017e 0x3db2093c1d10e16) (w 0x177432c416f88fe 0x5bc4018625033e 0x66407e81130936 0x24d4275809103a2)) (q (w 0x1b0c1ca40fd8596 0x27c1b781810342 0x2ec18381c70382 0x200c057839c813f) (w 0x2fc0c881930086 0x74438581c70386 0x18f46e541138122 0x2a544f8877d06fe))) (q (q (w 0x17cc09d871b020a 0x6cc1ca801f04e2 0x44c1b7849b14fe 0x398404f801901c2) (w 0xccc27582cb01fa 0x1fbc0e88063126a 0x24a446b84f3010a 0xb440cc80250022)) (q (w 0x447f88ef116e 0x365c6d28558803f 0x1a3c6c48dca80c7 0x4e409d830904e6) (w 0x29f4136875f0ef2 0x24d42758bad19c6 0x24a446b801f00c6 0x23fc45b82d1004a))))) (q (q (q (q (w 0x224c42f401f8002 0xdd4630861114aa 0x2de46a3892306de 0x9449488d714d6) (w 0xb4400088ff11de 0x3742042c93509d6 0xdfc3898c9d08e2 0x1240c988030842)) (q (w 0x2ec0c0814102ea 0x235c38581c70386 0x13e427a84f31252 0x440e8800111fe) (w 0x7ec371409f825a 0x26b457482710c2e 0x27c1b7849b14fe 0x2ae43f780850272))) (q (q (w 0x13e42ac893509d6 0x24a446b84f309ea 0x23bc45b82d1004a 0x7c123800111fe) (w 0xdd40fd81e0810b 0x1d7c30b87790272 0x303c5d68ce314fa 0x214031893509d6)) (q (w 0x9449488b7003e 0x2b8a00fc00111fe 0xc7c3028e350bba 0x2160a4832d0716) (w 0x3694059811f1cd1 0x14f4046820d010a 0x2160a4832d05de 0x2a424485e515c5)))) (q (q (q (w 0x2fc26681270096 0xe2c0a481d1038e 0x178c569409f810e 0x29c0cb80df01b6) (w 0x21c04f82650592 0x5240e881c30012 0x87414740098716 0x4c05785bd0aee)) (q (w 0x363402184e31006 0xb8c0c881931352 0x2fc05d80090032 0x74470a81c70386) (w 0xccc2758ab90fde 0xe2c0cc8559126a 0x9400f80850292 0x97a004c8ef0022))) (q (q (w 0x9b430b8295056e 0x24d42758c0f14fa 0x21400484f300c6 0x44494801f060a) (w 0x2662004c0250c8a 0xe6a009c4eb0bea 0x8c200fc395160a 0x32740838497187e)) (q (w 0x27c46b98a57004e 0x1c6438d895912a6 0x1c4c35086d5003e 0x7e27c84f506fe) (w 0x1c3434286a51819 0x1de43b785a90b5a 0x9e27385db14ee 0x3e1a042c091122d)))))) (q (q (q (q (q (w 0x35cc52b8ca51ac6 0x1de43b6868f12a6 0x2143f7801f0a66 0x235c55787bf004e) (w 0x9400881611252 0x23fc004883311de 0x5541bf401f8002 0x29bc27381f503f6)) (q (w 0x13d416882bb1572 0x206c682402789f2 0x2fb41048d7314ae 0x1c6438d895913e2) (w 0x332042c2d11ba2 0x336c583856d06de 0x200c3bc847f0182 0x1fbc38984210bb6))) (q (q (w 0x13cc27a84f9004e 0x2abc0e588ef11ae 0xd5449a801f010a 0x2445b80251066) (w 0x447f801102c2 0x337c00340279252 0x2e4c401812d015a 0x1e08d81cb087e)) (q (w 0x1dbc09d881b0d09 0x139c2ed8ce30ebe 0x1a4c3f780070e26 0x2abc0428027042e) (w 0x440b0892911ae 0x24d400f824711de 0x23fc004883306aa 0x1e45b8001004a)))) (q (q (q (w 0x4400488330196 0x1a6c05b80d0803f 0x2c4c279871f038e 0x1d423782bb042e) (w 0x1240568052804f 0x1d3401387ef0ed6 0x440e5838b0292 0x20cc003842511de)) (q (w 0x1e00f80250012 0x277c715861714fd 0xe1400340098e26 0x33740a0817e803f) (w 0xaec3f7809303a2 0xb4400f8247069a 0x161448c8011116e 0x54c06e4053800e))) (q (q (w 0x27e0a481d102ee 0x1fbc1588093091e 0x303438d8b130736 0x7f4008883309d6) (w 0x1c2c28919003e 0x940298351126a 0x14c003801100d6 0x7e34f8934800f)) (q (w 0x960bc808d1cc1 0x74c3328edd1411 0x14c34f893680a7 0x22dc4948f31126a) (w 0x1ae0088007121a 0x399c73f8d090a75 0x2fac0ec807b006e 0x3bbc44240378236))))) (q (q (q (q (w 0x243401b8e6113fa 0x1ac4198011000e 0x1ae0c682aa806f 0x74c6a085b502f9) (w 0x1c4868037065a 0xf3c3cb40378022 0x24340e9801080f7 0x3cbc00f40af800e)) (q (w 0x24344948833015e 0x91c019401f800e 0x243445b8037003e 0x243200fc011000e) (w 0x24dc008800700a6 0x1ac401401f803e 0x13b406a406b9cce 0x183453a8aa109ca))) (q (q (w 0x25ec4ae8b67149e 0x20fc38c871b0e3a 0x24d430982bb1626 0x243449488d71e5e) (w 0x24dc49180af000e 0x23bc01b80751066 0x17bc04f40af8fde 0x7c0878049013f)) (q (w 0x243400884911b6a 0x31d469440b3800e 0x124401b814b0166 0x2be003890d015e) (w 0x2c4c38d8b670249 0x2caa059c0370fde 0x17c63240b78ff6 0x2dc0a081771c2e)))) (q (q (q (w 0x1b743e4864d06de 0x13cc48c81fd16ce 0x524309853b0aee 0x24d449b801f0922) (w 0x447f803711aa 0x243405780b303ba 0x42057c011000e 0x1c48680af00a6)) (q (w 0x1ac23d853a815f 0x24640a483c11cce 0x7645f5811b1c16 0xdc15d88ef00ea) (w 0x7c003890d015e 0x1244fe406b8022 0x2bc00f81490e9a 0x1fbc003890d0022))) (q (q (w 0x145c19b404980d6 0x274c076891880d7 0xe6c38d89f10b0a 0x74c0228e670576) (w 0x24340088049006e 0x150a01bc7ef000e 0x24c246801f013e 0x243401b81dd0092)) (q (w 0x22c2003c011000e 0x360c45988a9062e 0x2a5a008c0f10202 0x7e080807707f2) (w 0x244a01bc1fb0c7d 0x247c49385850256 0x116003857b01e2 0x2402024c0f3100d)))))))) (q (q (q (q (q (q (q (w 0x254c62c40938bd2 0x2be519852e813f 0xd6a059c1590031 0x11a452040b78f6e) (w 0x3dcc20640cb89ce 0x1ad43b787890e2e 0x2163898084819b 0x1c7206ac95d06b5)) (q (w 0xaec58980e184aa 0x3f627e821881db 0x2240528e7f122d 0x41e33880068113) (w 0x23dc2d7858511c5 0x15ec47c88fb1182 0x40038093020e 0x238c03b8518821f))) (q (q (w 0x7f442588fb1182 0x2fbc3b380dc8227 0xac424786a7039a 0x1c6c589839b0fc6) (w 0x209c3a6811316ce 0x22ac08781fd1132 0x41c2bd88f91096 0x43e00080070126)) (q (w 0x41c47d82250bd5 0x4003858b11c6 0x78c159839a8227 0x6744f8872109ce) (w 0x5ac0fa86b50d76 0x46e03b8ee51d42 0x8a43a08d490db5 0x15141498adf1766)))) (q (q (q (w 0x7a42c188f703fa 0x44c01b84e709c2 0x230447d811b01f6 0x15ec47c858b11c6) (w 0x40038093020e 0x154c2de8992823f 0x10424480ad0ed2 0x114c0e68bb31e5a)) (q (w 0x230406d838b0e9a 0x22ac00386610bd2 0x2ae456f87e30002 0x3dc07d811f033a) (w 0x7c41381130236 0x240c2c588e3006e 0x24c08388c1021e 0x150200fc001000e))) (q (q (w 0x24e24881d51102 0x2d9c38d8b130fc6 0x19b4083858311ee 0x4003801f11ea) (w 0x3ee45283e8803f 0x2392044c0890031 0x187c07d410f8b16 0xf3c18a838081f7)) (q (w 0x21545a78f2c8227 0xf9a08dce791cfa 0x2f7c45888b30226 0x461f980f10022) (w 0xca44838b9501ad 0x7c083801102c2 0x39a08fc0070af6 0x15ec008811f129a))))) (q (q (q (q (w 0x7c0b081070652 0x162c4744011800e 0x1c08fc57b01cf 0x7c1468bc8824b) (w 0x49e0088125000e 0x4ae5788b95021d 0x22b447283f70f0d 0x4409381251a4a)) (q (w 0x1c0b081070652 0x365c5d482ac8023 0x160c1128912824b 0x1c2bd891f1162) (w 0x139c51c4127820e 0x1bbc6f4840d0c2e 0x181c1f88173062a 0x8a4340867d01f6))) (q (q (w 0xbb4081881f0446 0x7f47728f4d1e86 0x22ec3308583115e 0x49c4a683cf1166) (w 0x44003857b01e2 0x3ee0838077003e 0x1c2bd8d91124d 0x49c4a6822c824f)) (q (w 0x584003832901f6 0x460088107003e 0x247207dc007023e 0x239a093c8f30b0a) (w 0x2f220a4c5830b16 0x4400f81490902 0x4607d8107000e 0x21b4359809f05cd)))) (q (q (q (w 0x3ae47a28b9315be 0x40454483a0813f 0xa1c05e801881f7 0x63479684510ba6) (w 0x2fc1f181bf1b46 0x8bc3f481cd0586 0xd5c3a6891303fa 0x4b413082670b06)) (q (w 0x18b4333809f0706 0x14a432280110002 0x247c07d882d09f6 0x15ec00f8107119a) (w 0x2714793409f800e 0x24cc098840d0cfa 0x139c270803702e2 0x3ae404f8925094a))) (q (q (w 0x2334322810709f6 0x7c003857b123e 0x2f60e7811a813f 0x19b47498f4d105a) (w 0x15ec03b809f120e 0x15ec0738007020e 0x160c003409f800e 0x297410f8d0081cf)) (q (w 0xb3c2fd85fd064a 0x3ee07d83e682a7 0xe7c77a89551f1d 0x166c5538c3c82ab) (w 0x44c07d416f8b32 0x3ee27d815502de 0x3e3c79384230e25 0x1ae435d87390e42)))))) (q (q (q (q (q (w 0xf3c03b8aef02d2 0x39ea089c50109fe 0x4041c78037030e 0x3594415415580ee) (w 0x4d40aa80e7120a 0x3ec27981130262 0x199c00f8107013e 0x2f44154171800e)) (q (w 0x4c40aa80e7120a 0xf3c0b88eb9129e 0x41c04f80fb00ee 0x5c60038667003e) (w 0x3e3c43586f517c9 0x1cf43ae8791152a 0xbb433182290206 0x5c40fe8f431dca))) (q (q (w 0x7c1e7810700ee 0x46c4824171813e 0x55406a871a82fb 0x96409881350886) (w 0x3ec27f85010226 0x68c098815481ab 0x1dc06a8eb9129e 0x1f1a06ac0fb079e)) (q (w 0x210c4a48aa106e6 0x25743e786331062 0x1d5453487230dca 0xf3c4ab84c10eba) (w 0x35457841138c26 0x27c07d800702e2 0x232206ac01f020e 0x1cd42c1877d14c6)))) (q (q (q (w 0x7c1cf83a51f1e 0x245207dc007020e 0x35433981558b06 0x1c08383cf01f6) (w 0x239a06ac09f003e 0x5c6003858b01ce 0x2541768ee110fd 0x35404f817103fa)) (q (w 0x25600f810709f6 0x16143aa834b1191 0x23aa0b8c8bd1dea 0x41c0b880950b16) (w 0x25600380d5003e 0x1c6c58980930fc1 0x23942c188e716ce 0x1c08386670b16))) (q (q (w 0x192a0b8c09501aa 0x59c27681310d0a 0xa0c0ccfd0202 0x3d941cd8443056e) (w 0xd6c3e187230d1e 0x33f438b840d0302 0xdc27f850104b2 0x1d747cd867c8007)) (q (w 0xbb45da8663178a 0x7c30980370006 0x1514083855103fa 0x184c04f80d50292) (w 0x1c04a817115e2 0x2bc40a48d710492 0x41c06a809502e2 0x12543564003800e))))) (q (q (q (q (w 0x33dc393872f0dda 0x11944a987391492 0x39c435986b908d2 0x404772803702d6) (w 0x3cb204ac3cf00ee 0x3a4c003409f9b92 0x1b746478c8681ab 0x33f4369839b0cfa)) (q (w 0x24941498037118e 0x3d34176882d084a 0x247c49380d503fa 0x7c003857b119a) (w 0x1dc0018011060a 0x10dc4a740d5820e 0x39c48e417180ee 0x55404a41818006))) (q (q (w 0x1c00f810701aa 0x246c212882a812b 0x10320aac01101ce 0x1cd4065895d17ea) (w 0x5cc499872f19ee 0x18b418a8171006e 0x2540aa417180ee 0x41c06a83cf02e2)) (q (w 0x169204ac181003e 0x1b9434788b51bd2 0x1e446298b5c82ab 0x1a043d181550e7a) (w 0xbb411182290206 0x15147a186731dca 0x1dc001809503fa 0x7c06a83cf020e)))) (q (q (q (w 0x4b42798146812b 0x2b7c78d85650ad2 0x1ccc35e895313fe 0x237c7c7838b0e7a) (w 0xf3c04a839f074a 0x44083801f01aa 0x1ac41640958006 0x241c2c189131e9a)) (q (w 0x1c008857b124e 0x25408380770006 0x40e2c1891c81ab 0x754415827b0fcd) (w 0x2454482817d00d6 0xc08186610b06 0x41c00880d5079e 0x1ae0038095003e))) (q (q (w 0x20dc05ec66d0179 0x268432941479222 0x4b40aa8ed10f22 0x19cc2a284d3006e) (w 0x1dc7a1821f079e 0x114c7968d9715e2 0x51c330838b01b6 0x3540358f4d0022)) (q (w 0x41c0018077012a 0x35407d8007003e 0x1c0018cc700d7 0x40407580e2812b) (w 0x187206ac8bd11d6 0x17543d786d709f2 0x47c2c188e7019a 0x41c21088bd11d6))))))) (q (q (q (q (q (q (w 0x3cb46cb88f1108e 0x162c06d838b08a6 0x1c00880950cc2 0x113a066c01f00d6) (w 0x122405683b7013e 0xd4c46e8b370e5e 0x35441280cd08f2 0x10846cb88f1006e)) (q (w 0xe2c06d84531e5a 0x23ac08f8107003e 0x254330858b117a 0x4603580070022) (w 0x7544128b371e99 0x1ac083811b04c6 0x239400386610b16 0x1ac0a48cc70b16))) (q (q (w 0xe00880070006 0xb441758f8714ad 0x272c08281bc8023 0x130462185fd092e) (w 0x80c4a989ff14ba 0xf3c40784fb028a 0x151400080491d5e 0xc003857b101a)) (q (w 0x33fc10f8dac803f 0xde2a283cf1b3a 0x3d0c2e9821f16b1 0x368c02f818d1e5a) (w 0x4b41f180b5037e 0xe1c16180bf006e 0x1fd40e6838304c2 0x199c073880b003e)))) (q (q (q (w 0x1f4c75787ff0a52 0x1c2bd880d0312 0xc000804909f6 0x13844bd8c36803f) (w 0x169451c85a90dee 0x12427d814514b2 0x7f430980010006 0x297c5758754806f)) (q (w 0xdc2fe82d314ba 0x1240a285450aa2 0x170c30980010006 0x39470f406b8b82) (w 0x96c0778a9500da 0x18cc21384e10e86 0x1a3c4ae876d0c6a 0x1bc3ae875512a6))) (q (q (w 0x51408984c100ce 0x17042e1861309f6 0x1241e78e1900d6 0x28e2033c0010006) (w 0x4f40fd86a90c62 0x96a04ac1451396 0x1edc3b6806d084e 0x125c04a8229168a)) (q (w 0x13ec0a2886b14ba 0x17042e186131d5e 0x1241e78e1900d6 0x25603380010006) (w 0x1b43e783731291 0x13ec04a895314d2 0x12470c85c30c26 0x1d6a036c0010006))))) (q (q (q (q (w 0x17f40a98a5d06de 0x2054033812d00da 0xf3c75787ff003e 0x1c2bd880d101e) (w 0xc02484fb020e 0x2d54549401f8002 0x72c0bb89750966 0x4b4416855501ce)) (q (w 0x380c45884a70216 0x1241f981450cce 0x247c00f80010006 0x12ba04ac0070af6) (w 0x24942b8882d0aaa 0x41c2bd809501ae 0x4001804909f6 0x297204ac007003e))) (q (q (w 0x254c5a2832f03e6 0x207c09f820306e6 0x514003857b0376 0x62475783cf07e6) (w 0xc02484fb02de 0x5043d8409f8002 0x1fc405ac1d119ba 0x27c70183310cce)) (q (w 0x12427d8189000e 0x32c204fc0010006 0x29d42138c2909c2 0x254c4ae878d0eda) (w 0x170452e87550eb2 0x38642fd85fd05aa 0x27c309806700da 0x2541e78eaf02de)))) (q (q (q (w 0x12427d8107028a 0x7e00f80010006 0x380c45d8b470205 0x249c0008049155a) (w 0x1c00188170af6 0x1eec79a8e2a80cf 0x2ba42b083750412 0x3e2a036c22709d6)) (q (w 0x1ce42738c410a56 0x4437b86fd0ac2 0x4e409d801180da 0x5141688b4714d6) (w 0x15ec49383cf1262 0x40018049000e 0x19e083801f00ce 0x2c4c3f983310169))) (q (q (w 0x160c48e8b670e36 0x7c40b80671176 0x7e0018007020e 0x19842bd81251249) (w 0x212033c007003e 0x51427a84f90fb6 0x16a40008049123e 0x1c6c0fe82d114b2)) (q (w 0x1a3c3e18b670ede 0x380c45880671e72 0xc4068e93020e 0x1c00f86610af6) (w 0x216585801880db 0x8433e812d1681 0x155449580850036 0x1b46528bad105a)))))) (q (q (q (q (q (w 0x1dbc5898bed0fd2 0x16ac38d87050eaa 0x7f40338a5916ce 0x380c4588e9305a2) (w 0x5142bd891f101a 0x198400080030092 0x860838007003e 0x1c5a385831015)) (q (w 0x19e00080030092 0x36c036cb911e59 0x1ffc04acd970cc2 0x27e001800700ce) (w 0x1a3c3d783af067d 0x10c430187910f12 0x13cc27a84f90caa 0x40018049028a))) (q (q (w 0x7f400386610c8a 0x13045b38754816b 0x40018049079e 0x1e04445843c819b) (w 0x169452c86fd0b4e 0x13c12140d583fa 0x4b406a82cf1b1a 0x7340568c21019a)) (q (w 0x4c3e987f50912 0x3cb421080b50312 0x15ec1c580db08a6 0x1241e780070cc2) (w 0x202c03387ff0002 0xc04f881501ce 0x365c3d6806c809f 0x4448d40678cc2)))) (q (q (q (w 0x29ac09c813b00ce 0x514457891505a2 0xc02483cf07e6 0x160c3308e030002) (w 0x1c0838021009e 0x13e42184011803e 0x124c587406d89ea 0x1b4009893b103e)) (q (w 0x1cd43aa8789169a 0x2d1c1e7814516ce 0x1b600080030092 0x2d1c03680671171) (w 0x1240278e030022 0x19141f980010006 0x41c003801f0cc2 0x13ec66340118042))) (q (q (w 0x1c00080030092 0x1c0018896803f 0x114200882c8043 0xc14003857b11d2) (w 0x445148126808b 0x13e083822705a2 0x1140278fa5198d 0x41c00f8021000e)) (q (w 0x380c5e4401f8022 0x4400f80210cce 0x440038581000e 0x15ec02a8926803f) (w 0x1b740114021800e 0x36245b38b990f0a 0x49c0fe80239e72 0x84113884b1262))))) (q (q (q (q (w 0x18b400180010092 0xb5409e89708043 0x2f1401b83d70cfe 0x327c4a4881100d6) (w 0x13ec30985511086 0x151400080030092 0x1d543e48cc70492 0x47c0a48b670e36)) (q (w 0x44003801f0042 0x89c011401f820e 0x239c19881fd1152 0x183c08f88eb100a) (w 0x7c33085830b16 0x4400380010092 0x46a008c1070006 0x24c3e9401f83a6))) (q (q (w 0x7f45b386dd1e2a 0xc33685831016 0x19b400f4021800e 0x41c00380210047) (w 0x400180110636 0x8401188968043 0x400180110636 0x160c0234001800e)) (q (w 0xc1407886688007 0x4611a831c800f 0x1c4a010c48710a5 0x3d845dd8c830f52) (w 0xfec2168638806f 0x30e2022c46909ce 0x139c51f404f86ae 0x135c613818280ab)))) (q (q (q (w 0x254c27a84950c2a 0x25cc006859c80cf 0x1ae0e789d308ea 0x3a7a036c1311529) (w 0x27e73e8e790a26 0x366205ac6651b5d 0x158c69a40918122 0x12cc79484ac819b)) (q (w 0xd5c4c5804281ab 0x35e060847f0ada 0x36e5868ca11e59 0x2941ab88770031) (w 0x1d340c68e7f0156 0xf8c6dd828a814b 0x29605285271e2e 0x1ba2055c07d0031))) (q (q (w 0x436440e382a2 0x419c864081cb 0x39c19c841e81cf 0x23ba075c34f0002) (w 0x248a07dc001151e 0x40e75781018aee 0x4162c3858501f6 0x1482083c001151d)) (q (w 0x2d140ba86db00be 0xdbc191821f03a2 0x4744118303027e 0x15dc49181890fde) (w 0x22dc085c00109f6 0x48407d8107020a 0x3ee00085870b0a 0x3ec0838d8f126d))))))))) (q (q (q (q (q (q (q (q (w 0x3ac22a40fb81e6 0x12cc256897314ca 0x48407d888701aa 0x404780e50002) (w 0x105c304827c811f 0x356000855b0672 0xa845e580d903bd 0x6404c82430222)) (q (w 0x1400a805916c2 0x12741e2856f09b2 0xb6c027835702ba 0x25cc07340058002) (w 0x3662c18934802b 0x2362075c1291abd 0x355c5d58115080e 0x204a07dc90d13ce))) (q (q (w 0x58a082c08f0b06 0x20cc278868b1462 0xddc166895b1146 0x23c2a48305044e) (w 0x41403b88d71252 0x15dc491800b126e 0x161c2c288ef01b2 0x232c00241138002)) (q (w 0x23c08ec55b13c6 0x161c2c285770a52 0x408988b705b6 0x275400284b0824b) (w 0x16142c3849d011e 0xb6c06c85770a52 0x44e0008113116e 0x27445dd8f6105f5)))) (q (q (q (w 0x1aec35e87210ef2 0x5ac07b8112824f 0x248c0928833024e 0x3640058577126e) (w 0x161c03b88d71252 0x42c288ef020a 0x160c000849d01f6 0x42ad80148017)) (q (w 0x1bac5e28bb8802b 0x1af47bf8f6515b2 0x2a9461a87790e46 0x24a427d8eb903ce) (w 0x253408040d991ae 0x24dc1a888b701f7 0x16cc00a883301b2 0x23c409858511de))) (q (q (w 0x161c49a800b11fe 0x248c070839a820b 0x174c2f885770562 0x188449e8f1708f6) (w 0x19ac65e84850c06 0x23bc46b85490b66 0x23fc04788130b0a 0x41448685870016)) (q (w 0x2e2c18001126a 0x23a4472828d1151 0x3861408ade811f 0x41602480e51025) (w 0x44e08283490015 0x20c00e805702f5 0xdac1e2827f0032 0xcc086836105ba))))) (q (q (q (q (w 0x267c17989e9048a 0x844005862d0242 0x44c18d88130002 0x3ca019c105096a) (w 0x4187405781ca 0x161408188ee8107 0x11ec0e980c48207 0x31d400089e11e5a)) (q (w 0x408180e90242 0xce409803300ae 0x1f428485731215 0x1e540a180830032) (w 0x2abc0e5812104de 0x2c2418840578002 0x1b24024407d8e06 0xaec03d40c58002))) (q (q (w 0xc2a03dc46f00ea 0x89c1ca871912b2 0x1e6c7168a5481d3 0x3e745ec85c70be6) (w 0xc5418280f113fe 0x1144ef4103879e 0x1c643db87331efe 0x3a41ba83710206)) (q (w 0x13ac009831509f2 0x1ec3f780571066 0x24a418280f1079e 0x2c0808045926e) (w 0x161425a888711de 0x161c49b80c500a6 0x3aa019c8130066 0x300c4d140538002)))) (q (q (q (w 0x124c20b40c5926e 0x5a43598953097e 0x20cc2ad89af0232 0x81a075c001026e) (w 0xf62081c3cf026e 0x125c16c89ed049e 0xc140788729152a 0xafc510410d826e)) (q (w 0x4960008bd08227 0x2b646e8413d9066 0xc1407887190d66 0x65a097c133025e) (w 0x189c31286d9022a 0xdbc0e4812f053a 0xcac1e4841901d2 0x148c2af8199025a))) (q (q (w 0x176c65640e98002 0x25743bc852d0c72 0x256c35a86bd1a76 0xb3449b80e902d2) (w 0x24a40b0830515c2 0x89c27588ef00ee 0xcc09e800b0a92 0x23fc08085870b0a)) (q (w 0x134442d8a8681d3 0x1a44398844b09da 0x3c41bb87c115c2 0x4063098227060a) (w 0x31447780771252 0x161c019800b0a92 0x23fc029813d0b0a 0x128c17b8b30818b)))))) (q (q (q (q (q (w 0x248c5978a1f095a 0x1274074890d018a 0x161a062c00111fe 0xcc06288ef01f6) (w 0x48407140338b0a 0x57c00c40c58002 0x14e089805302ae 0x416d823b1f29)) (q (w 0x36c04d805c81c7 0xc3411d80c307da 0x156c0d6818b0086 0x1760008159039e) (w 0x92c2c2810b11dd 0x31447f89370606 0xcc45b81210bae 0x350418d409b8002))) (q (q (w 0x48406283030136 0x44098033116e 0x160028b1c8137 0x58416d811d1065) (w 0x22dc02985770b0e 0x42c2809b0066 0x1fdc22e85d88187 0x90c02785b70592)) (q (w 0x36e00082db0aee 0x9f415485570be1 0x9845b782c3009e 0xf4c520846301b6) (w 0x3e45d9812d0082 0x2e9456f87ef01ee 0x13ac0938ab902d6 0x191433780c30332)))) (q (q (q (w 0xb6c46b89290c5a 0x248c477858700ee 0x161404d849d0aee 0x22dc47f8053121a) (w 0x106000800b0066 0xbdc12182610009 0xe2c135832b00b2 0xb6c2bb858502ba)) (q (w 0x22dc029809b02c2 0x10449b80010066 0x5a002c8ff0b0e 0x2941ab80d70586) (w 0x7342ad88cb0106 0xa942df8833025a 0x13ec70c80d9129e 0x14a425a82db0c8a))) (q (q (w 0x15dc49183cf0016 0x1dc0028033116e 0x26c2c288ef0b0e 0x76c46c40178002) (w 0xd6440180e3071a 0x232c63a89af0e9a 0x22dc1c582db0ab6 0x18e2020c0010066)) (q (w 0x1ad469d895d01de 0x10441984eb0b12 0x1d0c2a48017126e 0xf3c0658315081a) (w 0x2c0b9892911ae 0x161c03b85771246 0x161447780050136 0x17409188d8802f))))) (q (q (q (q (w 0x40e7874d05b6 0x14c400682968083 0x156c63a81cf1a6e 0x124c708404f8002) (w 0x5a41e288450d66 0x16c027812d1cb6 0x31d41ab8e670082 0x248c16d855b1196)) (q (w 0x161c03b81610aee 0x161400284b511de 0x243401988b70136 0x200a020c001002e) (w 0x7540e18d1d032a 0x13b4638404f9cce 0x140427f847312ba 0x5a44a78aef0d6a))) (q (q (w 0xd5c027804280a7 0x346a580988087 0xa2405d80c101be 0x854164827d005e) (w 0x161463a8e650086 0x58401988b705b6 0x40ea84910136 0x13241d98f8e805f)) (q (w 0x1ce433e886b0882 0xdcc643895313fe 0xe3c73886b30d72 0xbc07b816b1cf6) (w 0x14c0968131026a 0x10441980ed0fde 0x235c494800b0a92 0xf3c04d858700ee)))) (q (q (q (w 0x248c2c288ef000a 0x1600b890d0aee 0xe2c5c683c11069 0x133410a85b71c0a) (w 0x1449b85170cca 0x5c4868033116e 0xc42002c5830002 0x2e09b8227141e)) (q (w 0x2f1200bc3cf07e9 0x10344998bb503ee 0xc54065894f0e26 0xf3c03b84fb01fa) (w 0xac1ff402f8c26 0x1ccc36d806f04a2 0xce01b8dd08057 0x275a01bc7230eea))) (q (q (w 0x29fc1ca87190bee 0x40e685088083 0x33843a980188087 0x13e0008ba303ae) (w 0x14e040808b0031 0x7ba02ec0010349 0x4122406f8002 0x22e000827c8103)) (q (w 0x156a04dc00105e5 0x408a40a58002 0x32e00082f48187 0xb7a06bc0010251) (w 0x408440d98002 0x38e00082da81b7 0x2772074c0010671 0x41a040ed8002))))))) (q (q (q (q (q (q (w 0x3ee00083a281df 0x288a07ec001068d 0x402d41098002 0x42e000835c80b7) (w 0xd9a089c00106bd 0x41b441158002 0x4a6000818e823b 0x1b62088c0010221)) (q (w 0x4236412f8002 0x4fe00084c6827b 0x315204ec0010139 0x401641418002) (w 0x51e00081aa805b 0x2b0a0a8c00103c9 0x443741538002 0x55e000868282ab))) (q (q (w 0x9ba0acc0010da1 0x43a3415d8002 0x58e000881882bf 0x12120b7c0011f25) (w 0x44a241718002 0x5f6000896282eb 0x265a0c0c0010679 0x44de41838002)) (q (w 0x62e00084b6830f 0x370a0c7c00113b5 0x44f141938002 0x65e00089e8832b) (w 0x27ea0cec00113ed 0x40b6419f8002 0x68600089e082db 0xc0a090c0010241)))) (q (q (q (w 0x413a41a38002 0x6ae0008212834b 0xbf20d6c0011745 0x419a41b18002) (w 0x6ee000899e8373 0xc020dec001041d 0x410541bf8002 0x71e00083ca8387)) (q (w 0xcea0e4c00110f1 0x42ae41d98002 0x776000820483b7 0xe20efc0010f39) (w 0x426140398002 0x6000812283c3 0x6b40bb81170155 0x45e02787ee8157))) (q (q (w 0xdec360818509b9 0x48e4ef840d05ae 0x5de402819311dd 0x5420c2caf11269) (w 0x2dbc121419386de 0x7040c6891683c7 0x7340ad80bb00fe 0x7744f580da80ff)) (q (w 0x182c14d816b144a 0x1d0c09186a30d96 0x31342ed87110dda 0x2efc5018b8718de) (w 0x1df44ae86790eea 0x1c74390895912f6 0x24a434587190e36 0x246453f851b11de))))) (q (q (q (q (w 0x36e002861306ee 0x5ac1e3801b0281 0x36fc09986bd0842 0x13f45258bdd0e7a) (w 0x165423782e509ee 0x4641d781cd0fde 0x6645d88195027e 0x24d44778929093a)) (q (w 0x48e49a80e9000a 0x3d8407f82411241 0x20ca003c775000e 0x19e45df80070246) (w 0x1c6438e872112b2 0x146c47780db0d16 0x3c445b892906ee 0x23fc0028105005a))) (q (q (w 0x14074813e800f 0x29403f808881b7 0x1c486407f8222 0x60c0a98018800f) (w 0x30c06b80188113 0x35c0de808081ff 0x6406180fc8223 0x6fc0ef8111166a)) (q (w 0x38c0628813005a 0x222003c005000e 0xc8c11a82370252 0x6fc07181d906ae) (w 0x243400388fe8187 0x33c03080b8800f 0x1dbc019406181a6 0x6f404d40338e36)))) (q (q (q (w 0x60c0c780190137 0x6406b809a8173 0xf410d409b8306 0x18f418985da807b) (w 0x33e3388006818b 0x3f4190823701fd 0x1fd464987fe81a7 0x6ac06bc02d033e)) (q (w 0x162c0034123800a 0xb407288048267 0x4ce00280cf0266 0x14d2091c1a50245) (w 0x35c07180398072 0x274067812301ca 0xf1a06bc005000e 0x2eac68c80cb136e))) (q (q (w 0x199c002849d095a 0x49406b8b5b07e6 0xe206bc133000e 0x22b407181a5001e) (w 0x1a442d4814e801f 0x184c5438ae10ace 0x190a01cc22706ee 0xe9c25685b90196)) (q (w 0x183c333849d1442 0x239403b895b025a 0xe4487858b0cce 0x23144828377044e) (w 0x1c2bd89071212 0x39440481251052 0x3c00280cf01ae 0x1e00380d7019e)))))) (q (q (q (q (q (w 0x33c079802d100d 0x1e002800711ea 0x204a007c0051231 0x4a405c40cf8376) (w 0x10240e88579164e 0x14cc65984630fde 0xe144778dfd0eda 0x33c27d812106ee)) (q (w 0x67c4098005000e 0x27465981168173 0x25f206bc38511de 0x1dd406b883309d6) (w 0x33c27d84570f9e 0xa3405c8813000e 0xc6205cc677000e 0x38a206bc1bf046a))) (q (q (w 0x30a072c1bf046e 0x30e07181111cb6 0x2e449a88b7037e 0x2a4c21a85cc81e7) (w 0x51c16083850966 0x6fc0718111014a 0x22dc6078833000a 0x3cc31686130cde)) (q (w 0x1c27d86450172 0x16ec10d40b98ce2 0x3614753892281e7 0x16ec01e411787e6) (w 0x1400a80d50966 0x22c00080f2802b 0x36c301860901ce 0xf60e5800501d2)))) (q (q (q (w 0x6cc27489c51bc9 0x18645e68a7d072a 0xddc27d85f70be6 0x1f3a019c0330efa) (w 0xcc4e187d1006e 0x45c477803d1066 0x3b448c892909f6 0x34a2019c005000e)) (q (w 0x248a01bc0050abe 0x86c6ec803711da 0x7240ce81150252 0xcc45b80e30346) (w 0x5140cf881301da 0x1d0a019c0050172 0xde6de80af1c1e 0x13ec15b8a8904d9))) (q (q (w 0xde41b986ea807b 0x13ec5448a7c815f 0x1dd4501803681ab 0x1c844e2897b0cf2) (w 0x1bac7b287190e3a 0xf427d8aa51772 0x13ec0f3803d015e 0x5201bc92911ae)) (q (w 0x24d401b8833014a 0x5605c8033000e 0x75c09680830155 0x137c1bb87ef083a) (w 0x303c419881301da 0x22da019c61309f6 0x1c40980330316 0x1db2019c0150172))))) (q (q (q (q (w 0x28ec52f852f00ce 0x6c036403789f6 0x111400c8cfd13ea 0x2a7c59585a30892) (w 0x235c34380371246 0x22dc071894312c2 0x13ec48c8c0f1b8e 0x248a01bc0050c26)) (q (w 0x3dcc3f7801907ca 0x19f402a84670036 0x33f4613852f0a66 0x1af4346878b0eea) (w 0xdc3e887cb0f9e 0x1bac37886bf0e9a 0x32441b78373178a 0x22dc4a1892911ae))) (q (q (w 0x246460788331b8e 0x6e002861309f6 0x7e201bc96f053d 0xdc00d88ef00ee) (w 0x235c49489191286 0x14003861309f6 0x5600a80b90066 0x201200dc1150435)) (q (w 0x57c1ab4033820e 0x4243ff80e31a62 0x202c40686671d5e 0x67c2c58033020e) (w 0x15ec05c800709f6 0x23a019c005002a 0x13ec182813701c2 0x37f43594037800e)))) (q (q (q (w 0x1dc698817506de 0x22e447880e3034a 0x15ec27d891b124a 0x2f1406a4067800a) (w 0x2a9401e812715b2 0x22cc458881f1d72 0x5f427d80f11152 0x19c2bd866702c6)) (q (w 0x1c019858b006e 0xce00a857b0172 0x1a01bc58b0029 0x6243ee403d8692) (w 0x31cc45488b1009e 0x153462b84b2809f 0x27402780e3033a 0x86a027c57b0242))) (q (q (w 0x2940ac81150362 0x1ffc0718c0f0fea 0xdc01e8109009e 0x5405c800709f6) (w 0xde00280330c26 0x22a4459802f1161 0xba01ecdc701e2 0x2094410882d105e)) (q (w 0x13e30984fb181e 0x1fac3f487df005d 0xa841538e8f0fc2 0xc464d836f063a) (w 0x86c0968bb5006a 0x5640a3811501fa 0x38c0d2804f014a 0x13ec01b858b007a)))))))) (q (q (q (w 0x542bd80b9000e 0x5600280330c26 0xc6c1bb8103021d 0x24342bd8907096a) (w 0x343a017c015000e 0x1bd47c78bf30452 0x1ce4524886b16fe 0x1acc35c895313fe)) (q (w 0x4ac03b83cf02ea 0xbc45681a50ce2 0x231425a831b120a 0x24342bd89071212) (w 0xbe0028015000e 0x25ec38180cd0621 0x5418d813712b2 0x7c41bb8007096a))) (q (q (w 0x184c00a857b120e 0x38c0694033805e 0x38c00a81110532 0x12e44a44037834a) (w 0x3ec190836f043e 0x27fc0d280e3025a 0x9640b4403d92f6 0x254c01e8c810982)) (q (w 0x242446284b50636 0x1c1e789050a8a 0x1400a857b120e 0xf43598174807b) (w 0xdc2c588e500ee 0x243401988ad034a 0xbc00384b50636 0x7802a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,846774597219229829),(1,9335174021313668390967),(2,229),(3,1835135),(4,170158797699029966205144363584085859598365),(5,3800421126440300650521),(6,14161658060),(7,2031716),(8,7010591510958326538280),(9,4612122919274128392221),(11,3800421132487614603286),(12,9798992004),(13,68915560921584441387679785),(14,6789194543930004275240),(15,17181712537),(16,15101280465),(17,16711950489),(18,74960189938586196898816040),(19,57429880065391748173864977),(21,15200445917995127324677),(22,1026874047126118425),(28,172884213733461342913997383313087411855389),(29,17114603735),(32,4612122901679794602013),(33,1148532264726044808),(34,41209171390000423397837845416104091689),(35,9335079445721493610551),(36,14362001432),(37,140204578291884),(41,110510717673609),(42,123315045764145496264917058),(43,140198269886609),(44,896320791733747847),(45,12685000861),(46,12684992669),(48,5517483923995862828783346542321676),(49,17114833144),(50,139104865755337),(52,515045625780875495203341926532),(53,123708548292756),(55,11611185285),(60,12986944728738600443921),(61,31133418915280304348667921),(62,8377402761072106501554490648748054),(63,8191322730618393075752),(64,101167016476820),(66,9933209732),(68,103366442500230),(69,103366039732372),(70,84121834528808),(72,6789090952341408063528),(73,17181712529),(74,140204713124023),(75,110511187370024),(76,7379382251952721133609),(77,103366442139688),(78,147),(79,9445881507352751112264),(81,140200551833772),(82,1286293),(89,100615448576132),(90,17114603673),(91,8356667231257309706351927527751708),(94,16711950493),(97,1139547057516109864),(98,4612140935872332275785),(101,12685090965),(103,136351857311768),(107,100617059221544),(108,1466515),(113,1499315),(114,104465886666792),(117,614078708986578098847333187609),(118,16644251797),(119,103366442541220),(120,1491011),(122,62871706577759590912499848),(126,101167351906452),(127,1220742),(128,2576175536713918188367085050241032),(130,16643702808),(133,136901479923860),(134,65969876642460020214227671083705745412),(136,101167016222760),(137,17114259609),(138,101167016550548),(140,74961444497329386017726473),(141,17181712544),(142,9298019301845458190484),(143,16710942792),(144,1253525),(146,1761437),(151,1148555906038071444),(158,17114833069),(159,8412661163497083895965),(160,2435096331165020241924),(161,10268893316),(162,548888),(163,101167016558749),(164,16710926408),(165,1117016416606322833),(166,9408848402116439638112),(168,136901949841543),(170,17181909145),(171,10335994003),(172,136901479923869),(174,140199612096657),(177,17181941917),(178,138555177050236),(182,84122774085765),(183,139647976980504),(184,17181941934),(185,436896997912944648),(187,123708480487448),(190,17181909175),(192,1720473),(194,16912449632),(195,140204444491959),(197,1499289),(201,136901479686207),(203,116010826104980),(205,1771072099553237975057),(206,12282265753),(207,16912449560),(208,1794201),(209,12416639129),(210,16711622839),(211,5030594717594445920247897218326673),(212,16980386007),(213,16711622809),(214,10537345173),(216,1507461),(218,1148554809278390472),(219,631424986422453832832372605068),(220,16711622696),(221,12416393256),(222,11074052136),(223,12416639016),(225,11611185192),(226,139103322226903),(227,17114800281),(237,107764488896660),(240,138000320405637),(241,76170812989267693664256041),(246,876646),(269,1026915284114505769),(277,4686022490508392587311),(283,100616522227752),(310,53332622934064),(321,17047003262),(323,7674683292164526555269),(337,472950223541218124266982146088),(355,11879686184),(358,1116994424628510761),(376,18857926673),(380,29319661214948087363190792),(383,1153060608130220220),(394,563003285842878534),(417,140204511314097),(418,1148548762098712766),(424,140204713115831),(427,12819292332),(438,2287643989510923296790),(446,8620613410834464142582690921914376),(450,1646632),(457,14020966716627682312237),(460,1818839),(469,1026938924822200416),(470,905307647808536721),(479,115462211051653),(483,1026932878649892996),(496,22541666254865),(501,1715930838569099332),(512,13490167961),(513,12101424440460393652249),(518,15053020595190753755202),(520,31133566412661803815411720),(536,59485508650031222213458178638443257922),(547,122112945239815046927032358),(571,136354073288905),(589,17114325164),(596,1153061708313116820),(613,4686035996358532849689),(617,20937876489859058136833828505528745992),(625,12483698833),(642,13208332681420103868489),(646,140754602811564),(675,15436906723),(677,75320707457044),(679,328796860410282001),(684,17114833118),(698,8781690626611434561671),(714,74961333816857800760606745),(749,1585335794821341257),(751,1153061707440701630),(756,139104932773974),(758,9482419175391788892296),(771,623991299749632836744430034969),(774,1720444885033345071),(789,1603336999258169389),(795,20937876497285489741964483696322510914),(798,13134644785966536564809),(824,2039848),(827,16643833896),(828,3449113),(830,1823994134176776196),(844,3318031),(845,3481873),(846,2695441),(861,3514649),(862,3547417),(867,932333093527847048),(874,3252519),(880,3481897),(882,3547433),(885,1783483730447679532),(888,1842030525603495980),(889,32038674262801896899411984),(896,1042469140390452431277776936985),(897,15237402456538739040278),(902,3547447),(913,3547457),(924,3481929),(925,1616836251590639624),(929,14610298737421724516418),(934,12282208403),(936,119860593139845),(954,3514721),(958,3416421),(966,3481959),(972,14362132566),(982,140754468692168),(985,29319919527911915526496276),(994,17114603665),(1005,7708187255893969360900892949757981),(1014,77077507516134644034158792),(1024,15053034108739421585474),(1054,1004389038700986501),(1059,68725987041367),(1060,208915598680155),(1062,1585320401322975249),(1064,1585320400987480081),(1068,14021128846212858519629),(1107,14942159953224739758086),(1114,1333121018059104264),(1128,12987985061900783788040),(1136,900803498021822473),(1157,119860794851473),(1185,563017030408970281),(1190,3800421132487614603289),(1193,3383639),(1196,3383607),(1198,3416445),(1202,436899197472710678),(1203,153933305790469),(1210,140754468831380),(1212,17114521753),(1213,3383679),(1226,311992929939422362203222278210),(1248,140202162593927),(1257,13758963860),(1263,262470492037476332793191841836),(1267,1761428),(1279,3383655),(1290,3121509),(1298,1396185707164614694),(1301,69827377725502),(1302,311992928758686608703602655273),(1304,2629929),(1306,9298010288047657279635),(1310,936832844864520327),(1317,3579082725450735714312),(1319,3449129),(1332,3514711),(1337,279245718563242001),(1339,563009333559525456),(1347,68727664902206),(1349,16845930644),(1350,3514697),(1354,1787965337157812228),(1357,1261030437330010129),(1361,1771072099553237975048),(1362,423386195674996755),(1364,1878069771338817604),(1365,68726725247024),(1367,17114554525),(1371,1337624621243465764),(1372,436899746289098769),(1376,13209454080476299665487),(1379,3579082721599223398417),(1384,1585335794821341201),(1385,140203706245310),(1386,1261038134985170951),(1391,1261048030589820950),(1392,69827377725495),(1393,1148555359906676919),(1404,137454121574547),(1408,140203706269883),(1417,21475172369),(1425,10920801280799883444249),(1427,936844940499099784),(1429,1040435979809603719),(1436,1153061709118447806),(1449,563005484932898857),(1482,139104932864184),(1488,14647012062339038109700),(1491,13208364209366676987945),(1494,1585335794821480477),(1495,13208364209366677250121),(1498,69827176415294),(1506,1819524075560099884),(1510,13134536697924534214661),(1515,58492522495126516876928237622786449452),(1517,1720444885033271351),(1520,1540298698364862486),(1527,62871559003799854209179781),(1534,208915598639163),(1535,74961075566961964667256977),(1543,563017030140936221),(1544,262470492148165809933201719312),(1552,936844940499099788),(1554,1711436584656273453),(1584,1148555359436914878),(1585,10920927381589449711621),(1587,628943060570866151695617171481),(1597,855784546460033047),(1600,4685936919365754150934),(1603,1819512527466668073),(1611,17047543934),(1619,7674638256168252850309),(1620,21475205137),(1625,1585320401457192977),(1627,140202833682585),(1648,828750302635262087),(1649,4612122919274464075798),(1653,14698446996),(1662,1261055727171215367),(1672,563003285842878486),(1674,108202661339699891323461673),(1682,16711950520),(1683,1153061707239112879),(1684,1117019166727536681),(1692,1153061709118496990),(1697,2576128491667288936085707345477676),(1698,140202833854665),(1699,3959873558),(1702,1153061708313141438),(1703,140754602811582),(1705,14899929286),(1708,7563957791726800871560),(1719,1261048029516054545),(1734,1148518522240155798),(1739,17114833101),(1743,69827377741886),(1747,1261030437329993745),(1760,1026944425064693846),(1772,13490135173),(1781,140203236532407),(1782,732949363068065805943653335046),(1795,1153061707439792191),(1799,983009019209995691254937231378),(1803,1466516),(1815,184667377609375761),(1821,3800421130838347161625),(1822,1148541614467727495),(1826,1603338098971279396),(1830,140752589611168),(1837,136351724003460),(1839,21103644603738430964414112925221240876),(1840,136349710737540),(1847,172884213794315999365151217887529065201710),(1853,34086538346504),(1884,423386198627786759),(1924,175926021578769),(1942,14631420108),(1944,16980385945),(1956,10330568524684251570193),(1971,175925551816745),(1983,21475205161),(1991,99135717629532080812924953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733144 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x43200ac4ed1cdd 0xbe09b8ad512ce 0x23dc0038dc10389 0x14a41d54033800a) (w 0x14019891a806f 0xf64a681488067 0x6ac0dc88af1016 0x15ec5ca8913034a)) (q (w 0x1c48d8033001e 0x8c48c4033800a 0x8e00280071016 0x1dc08081251055) (w 0x349448988e70372 0x8c48c857b0b16 0x23dc0198915000e 0xdc0034023800a))) (q (q (w 0x23dc01188af000a 0x2340a14023800a 0x74c019c17902fe 0xde09080070376) (w 0x35a027c0a500d5 0x4440a3874d0166 0x7c405406781c6 0x7e00280070cda)) (q (w 0x15ec489803d0ce1 0x8c48c8005003e 0x5f4457401f800a 0x2464003866d003e) (w 0x19ac0b1401f800a 0x14a40d481848047 0x17a447f403d800e 0x1c2948185007a)))) (q (q (q (w 0x1c2888398807b 0x1b6336817c80d7 0x1c03580bd11fd 0x1c29480388107) (w 0xf404188270ce2 0x1e6447d88c1003e 0x1c47f806d1156 0x484019403980d6)) (q (w 0xdc409403383a6 0x11c03288ee806f 0x140df88b7007b 0x2a1c00a8bb480d7) (w 0xe44198d4715c2 0x184c1bb88d71252 0x1c0c05b4015803e 0x132c64083cf09fe))) (q (q (w 0x540cc804f11de 0x1c29485450456 0xe409b88d71252 0x19dc00f861306ee) (w 0x12d403589350107 0x6fc45b80070072 0x30c45b406b806e 0x6141c288ef008e)) (q (w 0x1425a80070a52 0xdc0358083008f 0x28d40ab40838072 0x26c07f8019022a) (w 0x152c00e408d8222 0x4740e182c701ee 0x8dc072836f06ae 0x4440338e5b011a))))) (q (q (q (q (w 0x18b404188b701c6 0xe401b806b008e 0x5e40b68084803b 0x4840e9817f19c2) (w 0x11e304813e806f 0x86a01bc1a3006d 0x6bc000808b050a 0x1a000c005014a)) (q (w 0x13cc29d40679e62 0x6840e980211b3e 0xddc033819f000e 0x1a033c8b71026) (w 0xde4098067006e 0xdb201ec0050079 0x561bb80150566 0x1402d8047028d))) (q (q (w 0xf1c10d81da808f 0x2fc6108287015a 0x1244023826104ce 0x13c0528a730fde) (w 0x24d400a8005039e 0x1c1bb82cd007a 0x4dc0b0801d096a 0x5601c8037116e)) (q (w 0xf609f86090001 0x6e002801b0101 0x1924222844d01a1 0x1394276840d1a86) (w 0x25ec4ae869b0c6a 0x2c4c38c871b0e3e 0x1bc430980710576 0x101402c80fe808f)))) (q (q (q (w 0x52c02989d30776 0x11c3f780e3013a 0x1661b7837906e6 0x1c7440087010e85) (w 0xe5428084ff0b52 0xe45da8a871456 0x164033c01f0c26 0x20cc49a86131286)) (q (w 0x7c245804f00ca 0x235c494801d0072 0x13e00a8007006e 0x38c2a78c7b14e5) (w 0x2cac6944059870e 0x2fc5938ca70132 0x38c24881d50586 0x38ba032c005070e))) (q (q (w 0x2f1454a88a703fe 0x3dfa035c3730dd6 0x1aa040c8b51462 0x7c01c8aa51d72) (w 0x100c34e806080d7 0x350c23583b10142 0x2f1434c806b0a02 0xaec02c83730102)) (q (w 0xa4441980650fde 0xe433581710046 0x1c0b088d71252 0x23bc03b801f002a) (w 0x8e00e8037009e 0x318c6b78cfd0281 0xf8438e8a4f0cf2 0x69a02cc2bb1626)))))) (q (q (q (q (q (w 0xe1c02c87ef0922 0x20cc0e7800100b6 0x37b2000c0e311ae 0xed43be86e11c8a) (w 0x2a5435a86b903fe 0x1dc5528eb91c1e 0x4c470740598daa 0xec455486b502d2)) (q (w 0x1bac02c8d430b52 0x4033837906e6 0x8c49a86131286 0x7c02788ef00ee) (w 0x235c494801d0072 0x540038305006e 0x200ac6710003 0x183472f401d8b16))) (q (q (w 0x18f41c98a2517b6 0x1df44ae87cd0c26 0x1e340b287230e1a 0xddc00187910f12) (w 0x1ffc2a28d15044e 0x5dc0aa880d101e 0xe425a801f003a 0x1c000866d0af6)) (q (w 0x32001c0f1002a 0x25d425685b90a2a 0xbfc01080cb0a72 0x143368b950f5a) (w 0x15ec00588e8801b 0x24c3f4400b86ee 0xddc005894d14e6 0x1c336857b026e)))) (q (q (q (w 0xde41b980468017 0x75440f87dd00ce 0x22cc4a1811b017a 0x340b286130016) (w 0x19b401c801f003a 0x3c400a80070002 0x1c000806d0006 0xe012817e8003)) (q (w 0x54418e81e30111 0x1e0d280e30af6 0xefa005c1b9019d 0x24da006c1bd032e) (w 0x398200ac00100c6 0x6ec04b817b001a 0x14742ac400d81da 0x197409e850d1e5a))) (q (q (w 0x5449a401d9b2e 0x32cc5608636802b 0x12b200fc001109a 0x23fc24e89c101fe) (w 0x8e00089370043 0x3c22012c3710729 0x1cec282403786ea 0x24a402a8595079a)) (q (w 0x2e846b7403991de 0x292c3bc80290d7a 0x1bac01c884d158e 0x11bc65480370de2) (w 0x9447789290192 0x1fbc0e6807e8073 0x148c08c8039008f 0x542a280f1155e))))) (q (q (q (q (w 0x3c47f88b7126e 0x13e00081050046 0x1dd400f8523008d 0x13c38c872113fe) (w 0x23fc49b892901e2 0x23bc0078545018a 0x7e00080150046 0xe647780730071)) (q (w 0x1bcc3158a151849 0xe6c012803906ea 0x24a42a280f1072a 0x3c01188ff116e) (w 0x7c41984eb020a 0x2b044ca4025802a 0x25743ba8849175a 0x1c6438d872113fe))) (q (q (w 0x7c41980250002 0x542a280f1018a 0x3c01188ef1252 0x116433284a8803f) (w 0x38f407f850f1aa6 0x157c24e87ed093a 0x23fc00f890d0046 0x243200fc001126e)) (q (w 0xf5400940238066 0x72c001402589f2 0xe0058813035a 0x1c8c4ae87750fb5) (w 0x10c43c887890f1e 0x4c01284f5018a 0x4e00083cf0a8a 0x242006c00d1025)))) (q (q (q (w 0x21345f087ef025a 0x257453487750c6a 0x31421887890f1e 0x20cc2758025108e) (w 0x542a280f10006 0x23bc1e7800f0016 0x204c090801f001a 0x204c00580230002)) (q (w 0x18e421183ea8007 0x29da005c5a914ee 0x13ac0048c110b56 0x403984d2801b) (w 0x6641e780ea8047 0x22dc001838511de 0x1f1449b4033803e 0x20cc009890d0002))) (q (q (w 0x23bc01187ef0066 0xc45b8137070a 0x3c40078015003e 0x640978af88007) (w 0x38c1c48010802b 0x3fc00a4011837e 0x70c15180ee802b 0xc8418e804d0146)) (q (w 0x4440a38015046e 0x24dc00881bf01c6 0x42af85470006 0x122001c677000a) (w 0x19c4001401193ce 0x5629183988007 0x4479858b126d 0x7c00e819e803f))))))) (q (q (q (q (q (q (w 0xce20088ee8047 0x6a01cc57d1245 0xcc409404781b2 0x7c01088ee8067) (w 0xeb46ec81428043 0xdd41108040809b 0x13e403c40418006 0x2ff431a861513be)) (q (w 0x2aac4ae87750b52 0x2c4c15d871b0e42 0x13e00184eb16a6 0x104027804d0fdd) (w 0x48449488ef1066 0x84486800f028a 0x22dc01180331026 0x162c0e38804801f))) (q (q (w 0x44c00f800f0043 0x14c021400f803e 0x3c4094023891e 0x5da007c01f0042) (w 0x3e00f800f196e 0x3c402858b1025 0xc15d819a801f 0xc002802c8043)) (q (w 0x1fbc02f80428067 0xc09b8f4902d2 0x32a442889de809b 0x34446a38ad1006e) (w 0x1de435d8721026e 0x2fbc02340378d7a 0x1fbc0ae81cd17fe 0x2abc23b804d006e)))) (q (q (q (w 0x7449a8929014a 0xba01bc0030b16 0x1edc38686bd12a6 0x342d486390f86) (w 0x338c02786eb09f2 0x20cc275804116a6 0x24d46a38d11006e 0x3c40b082cd003a)) (q (w 0x4dc2c589191252 0xc007801f0066 0xbe2c588b7000a 0xbc019c58b1219) (w 0x162c1a88934805f 0x9342a28ab6806f 0x7fc014821f1246 0x4b40a08d8d0afa))) (q (q (w 0x38c67e8a9b1b4e 0x1c40cc88d71232 0x162c3a680230fde 0xaec17880050006) (w 0xb43a680230fde 0xc00f858b001e 0x2c3a14023800a 0xe442384eb004a)) (q (w 0x24a409880259c1e 0x162c016891911ae 0x92014c0050006 0x24a4014816701f2) (w 0x162c016891911ae 0xe52012c0050006 0x1c845fe839b145a 0x9435a86bb12ba))))) (q (q (q (q (w 0x8c41984eb16a6 0xc142c589291232 0xc00f8037001e 0x1a011c0050002) (w 0x8c01740258716 0x356448540238066 0xa60e6815d0086 0x1de44ef885917ad)) (q (w 0xacc3be895d0e42 0x1ad435d86bd056e 0xb409b81691546 0xa2017c0050006) (w 0x2c0064029955e 0xa441284eb0082 0x351c688802f00be 0xf543f0801d11e2))) (q (q (w 0x4dc1138e3b0042 0x239c45e88eb1152 0x47c472800f005a 0xc011801f11de) (w 0xd441e400b800a 0x6c07e83891a4e 0x19840ac80a5028e 0x3600181a501c6)) (q (w 0x2c012c095004a 0xc00f802311de 0x7c28b8d448017 0x199404f40238016) (w 0x75401087e0805f 0x6d44718137005e 0x3c477811f044e 0x8c454800b003e)))) (q (q (q (w 0x61c477400f8006 0x7c0058023001e 0x3e7b380028017 0x24dc0d581970301) (w 0x4141881702de 0xb464b8c66803f 0x22ec48883f3003e 0x8600280030002)) (q (w 0x3dc07f81931cf5 0x205c03b89370216 0x840018001033a 0x86000800b0506) (w 0x21425680510ae9 0x37454583428047 0x48451e80bb0876 0x10ec06f402f8912))) (q (q (w 0x55c0c884b109c6 0x50c01780190942 0x2b4c79684890242 0x122407a40198b92) (w 0x33ac796402f8592 0x6424d802f078e 0x1a200cc0050242 0x8c00c840f08fe)) (q (w 0xfa00cc5c90242 0x17b2011c3c30152 0x34e424d84e3014e 0x14743128ad31602) (w 0xa1a017c5c91e5a 0x11fc29280c11602 0x640438023005e 0xd0a011c5c90242)))))) (q (q (q (q (q (w 0x122459380df0096 0x1bc363849b005e 0x8c00c8031006a 0x8e32e81628033) (w 0xc02e849b004d 0xc002803c804f 0xfcc7308027005f 0x2a2c0db40318396)) (q (w 0xf0c058805b004e 0x2941f98f2d005e 0xd141be4027955e 0x174589849b0e3e) (w 0xc40138525005e 0xaec03d89230b92 0x22dc024807508de 0x71c4bc87ef121a))) (q (q (w 0xc1f980570396 0x460528010804f 0x19f402f844704a5 0xa438686e50056) (w 0x1e444ff813b0272 0x34541e780170fa6 0x2034113801100f6 0x20243ff88130af6)) (q (w 0x514013880b101e 0x62008c0050006 0x2ae449187ef03a2 0x20cc02484eb008a) (w 0x71c4bc890d116e 0xc00e819f07e6 0x4c02440178002 0x204c2bd880d002a)))) (q (q (q (w 0x5c40588090fea 0x2c00e819f0022 0x4600281450042 0x4408980251025) (w 0x6a008c0030042 0x2940d880031c2e 0x277a00bc003059a 0x1de445a88d1001e)) (q (w 0x1af437087390e42 0x7b448986b90d76 0x2b7c17c8d471a22 0xb403b8137129a) (w 0x2f32007c0050006 0x10c454a87890efa 0xc5409881350e86 0xf3c2698173018a))) (q (q (w 0x22cc45788b10a8a 0x5c2bd8607001e 0x3c403b8161005a 0x1400080030046) (w 0x25340a688f4802f 0x22b4486857b120e 0x840088161002e 0x176a00bc0030016)) (q (w 0x2b7c00486bd0ef2 0x204020896502e6 0x22dc49a8833026e 0x3c403b89291232) (w 0x260028003005a 0x22bc40f80131161 0x242bd8607001e 0xc00280f1005a))))) (q (q (q (q (w 0x241c4a688f48013 0x22b4486857b002a 0x2c00b801d0012 0x2600180110042) (w 0xaa007c09506a1 0x36344ff8a95043e 0x4c409a84310e86 0x134c0628315025a)) (q (w 0x38c4918545079e 0x24640b988d71252 0x14000800300ee 0x8f42f782ae8027) (w 0x2b8c0f0804b018e 0x2143a885251a9e 0x2cac2e480a5155e 0x321a00ac38b01c6))) (q (q (w 0x1ecc13688a70c2e 0x31842798eb9181e 0x20cc25684eb0c06 0x4c595801501fe) (w 0x38c49488d7126a 0xc016838b001e 0x340034013800a 0xe2c0078013000f)) (q (w 0x1c486400d8006 0x24007838b001a 0xc010800b0022 0x2601d8048800f) (w 0x7543e988e10821 0x15ec40683cf0236 0x2d440587ff1026 0xfcc00f86650012)))) (q (q (q (w 0x1400180070016 0xa0c0ce88168013 0x62c409400d8002 0x1c004800d030e) (w 0x1fcc1e484108013 0x393428881d51aa6 0x19b44938c671206 0xfcc45d89370af6)) (q (w 0x4001891d00ee 0x1b449b400d800a 0x24003800b001a 0x381c1c840018002) (w 0x27fc38f8ba7001b 0xaec59186db0dc2 0x89c08d81d50fc6 0x1994455879911ee))) (q (q (w 0x3e00280030076 0x1acc1b7895900f9 0x34e40b48d4d0c02 0x4dc33289230b92) (w 0xdbc2ef40118a2e 0x1aec15d87210722 0x46c0ea81690fd2 0x253428b80110af6)) (q (w 0xc3328077026e 0x2ebc2df84a88023 0xebc5458b388027 0x2a341c88f8f06de) (w 0x4c3c8878f0e46 0xaec28b8da701ee 0x345d740138006 0x1acc35d89ff0e42)))))))) (q (q (w 0x7543ee82bb0026 0x22dc2bd88b10236 0x19940078011115e 0x2400580050006) (w 0x34a2004c0070002 0x14001818707e6 0x1c000800b1bd6 0x12)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h30 h32 h44 h52 h58 h59 h64 h79 h96 h106 h108 h110 h116 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733144 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3926,(R u1 Z5 1),(R u1 Z5 1)⟩,Z901,(R (R Z1843 u44 44) u52 52),(R u121 Z2939 121)⟩,⟨⟨Z174,Z4028,Z174,Z174⟩,(R u85 Z1105 85),Z2048,Z3327⟩,⟨⟨Z471,Z4131,Z471,Z471⟩,(R Z1339 u122 122),Z2399,Z3570⟩,⟨Z618,(R u79 Z1591 79),(R u116 Z2682 116),Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3947,(R u1 Z38 1),(R u1 Z38 1)⟩,Z941,Z1905,(R u121 Z3137 121)⟩,⟨⟨Z262,Z4048,Z262,Z262⟩,(R u85 Z1156 85),(R u121 (R u106 Z2100 106) 121),Z3415⟩,⟨⟨(R u106 Z501 106),Z4149,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1391 u123 123),(R u79 Z2426 79),Z3618⟩,⟨(R (R Z695 u16 16) u30 30),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3824⟩⟩,⟨⟨⟨Z88,Z3985,Z88,Z88⟩,Z984,(R u37 Z1959 37),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u79 Z335 79),Z4083,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1215 120),(R (R Z2195 u44 44) u59 59),Z3449⟩,⟨(R Z538 u15 15),(R Z1446 u96 96),(R Z2486 u108 108),Z3663⟩,⟨(R u79 Z772 79),(R u106 Z1755 106),Z2823,Z3878⟩⟩,⟨⟨⟨Z146,Z4008,Z146,Z146⟩,(R u85 Z1060 85),Z2009,(R u120 Z3295 120)⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,(R u121 Z1274 121),Z2332,Z3512⟩,⟨Z565,Z1545,Z2607,Z3742⟩,⟨Z830,Z1799,(R u120 (R u116 Z2892 116) 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R u65 Z21 65),(R u65 Z21 65)⟩,Z908,(R u37 Z1875 37),(R u121 Z2944 121)⟩,⟨⟨Z179,Z4033,Z179,Z179⟩,(R u85 Z1110 85),(R u120 Z2053 120),Z3334⟩,⟨⟨(R Z484 u42 42),Z4135,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1358,Z2411,Z3577⟩,⟨(R u79 Z645 79),Z1597,(R u116 Z2687 116),Z3786⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,Z946,(R u37 Z1909 37),(R u121 Z3150 121)⟩,⟨⟨Z286,Z4053,Z286,Z286⟩,(R u85 Z1168 85),(R u106 Z2152 106),Z3424⟩,⟨⟨(R u106 Z505 106),(R Z4156 u60 60),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1423,Z2435,Z3635⟩,⟨Z709,(R u101 (R u65 Z1698 65) 101),Z2770,Z3835⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3993,(R u1 Z102 1),(R u1 Z102 1)⟩,Z990,(R u37 Z1970 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z353,Z4087,Z353,Z353⟩,(R u120 Z1224 120),(R (R Z2220 u108 108) u123 123),Z3458⟩,⟨(R u79 Z544 79),(R u85 Z1478 85),Z2541,Z3670⟩,⟨(R u79 Z776 79),Z1765,(R u120 Z2837 120),Z3882⟩⟩,⟨⟨⟨Z152,Z4014,Z152,Z152⟩,(R u85 Z1068 85),Z2022,Z3302⟩,⟨⟨(R u65 Z434 65),Z4107,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2344,Z3519⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1549 u96 96),(R (R Z2618 u52 52) u59 59),Z3755⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,(R u120 (R u116 Z2897 116) 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R u101 Z1890 101),Z3105⟩,⟨⟨Z184,Z4038,Z184,Z184⟩,Z1129,(R u120 Z2057 120),Z3341⟩,⟨⟨Z491,Z4140,Z491,Z491⟩,(R (R Z1366 u28 28) u59 59),(R u79 Z2415 79),Z3591⟩,⟨(R u79 Z656 79),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R u116 Z2693 116),Z3792⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3956,(R u65 Z64 65),(R u65 Z64 65)⟩,Z959,(R u37 Z1915 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z291,Z4058,Z291,Z291⟩,Z1182,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3430⟩,⟨⟨Z516,Z4160,Z516,Z516⟩,Z1430,(R (R Z2459 u16 16) u64 64),Z3645⟩,⟨(R u79 Z753 79),Z1724,(R Z2777 u56 56),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3999,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1986 101),(R Z3258 u123 123)⟩,⟨⟨(R Z378 u16 16),Z4092,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u57 Z1239 57),(R u37 Z2278 37),Z3496⟩,⟨Z548,(R u85 Z1490 85),(R (R Z2563 u52 52) u58 58),Z3706⟩,⟨(R u79 Z808 79),Z1774,(R u120 Z2841 120),Z3886⟩⟩,⟨⟨⟨Z158,Z4018,Z158,Z158⟩,Z1076,(R Z2034 u56 56),Z3317⟩,⟨⟨(R u65 Z449 65),Z4112,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2354 u42 42),Z3525⟩,⟨Z603,(R u32 Z1554 32),(R u116 Z2626 116),Z3760⟩,⟨(R u85 (R u65 Z875 65) 85),Z1814,(R u120 Z2909 120),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z930,(R u101 Z1896 101),(R u57 Z3117 57)⟩,⟨⟨Z191,Z4043,Z191,Z191⟩,(R u21 Z1140 21),(R u57 Z2083 57),Z3388⟩,⟨⟨Z497,(R Z4145 u60 60),Z497,Z497⟩,Z1378,Z2420,Z3614⟩,⟨Z671,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u37 (R u21 Z2716 21) 37),Z3817⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3981,(R u65 Z69 65),(R u65 Z69 65)⟩,Z971,(R u101 Z1937 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4063,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u32 Z1196 32),Z2188,Z3436⟩,⟨⟨Z528,Z4167,Z528,Z528⟩,Z1440,(R (R Z2482 u108 108) u110 110),Z3656⟩,⟨(R u79 Z760 79),(R Z1737 u42 42),(R u120 Z2793 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),(R u101 Z1996 101),(R Z3263 u123 123)⟩,⟨⟨Z402,(R Z4098 u60 60),Z402,Z402⟩,(R u57 Z1251 57),(R u101 Z2316 101),Z3506⟩,⟨(R u79 Z555 79),Z1533,(R u116 Z2583 116),Z3721⟩,⟨Z816,Z1788,Z2858,Z3900⟩⟩,⟨⟨⟨Z164,Z4024,Z164,Z164⟩,(R u21 Z1083 21),Z2044,Z3322⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,Z1331,Z2387,Z3564⟩,⟨(R Z614 u108 108),(R u32 Z1562 32),(R u116 Z2675 116),Z3764⟩,⟨Z896,Z1825,(R u57 Z2926 57),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3927,(R u1 Z9 1),(R u1 Z9 1)⟩,Z903,(R (R Z1844 u44 44) u52 52),(R u121 Z2940 121)⟩,⟨⟨Z175,Z4029,Z175,Z175⟩,(R u85 Z1107 85),(R u120 Z2049 120),Z3328⟩,⟨⟨Z473,Z4132,Z473,Z473⟩,(R Z1340 u122 122),(R Z2404 u15 15),Z3572⟩,⟨(R (R Z639 u5 5) u15 15),Z1592,(R u120 (R u116 Z2684 116) 120),Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3948,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,(R u37 Z1906 37),(R u121 Z3138 121)⟩,⟨⟨(R Z270 u5 5),Z4049,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1157 85),(R u121 Z2102 121),Z3417⟩,⟨⟨Z502,(R Z4151 u60 60),Z502,Z502⟩,(R Z1392 u123 123),(R u79 Z2427 79),Z3619⟩,⟨(R (R Z697 u16 16) u30 30),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101),Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3986,(R u1 Z90 1),(R u1 Z90 1)⟩,Z985,(R u37 Z1960 37),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u79 Z343 79),Z4084,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u120 Z1218 120),(R Z2196 u59 59),Z3452⟩,⟨(R u79 Z539 79),(R u21 Z1461 21),(R (R Z2487 u108 108) u110 110),Z3665⟩,⟨(R u79 Z773 79),(R u106 Z1756 106),Z2824,Z3879⟩⟩,⟨⟨⟨Z149,(R Z4011 u60 60),Z149,Z149⟩,(R u85 Z1061 85),Z2011,Z3296⟩,⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1277 121),Z2333,Z3514⟩,⟨Z567,Z1546,Z2613,Z3746⟩,⟨(R u21 (R u1 Z836 1) 21),Z1800,(R u120 Z2893 120),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3932,(R u65 Z22 65),(R u65 Z22 65)⟩,Z920,(R u37 Z1879 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z180,Z4034,Z180,Z180⟩,(R u85 Z1111 85),(R u120 Z2054 120),Z3335⟩,⟨⟨Z486,Z4136,Z486,Z486⟩,(R (R Z1363 u28 28) u59 59),(R u79 Z2412 79),Z3578⟩,⟨(R u79 Z647 79),(R u79 Z1598 79),(R u120 (R u116 Z2690 116) 120),Z3787⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,(R u37 Z1910 37),Z3155⟩,⟨⟨Z287,Z4055,Z287,Z287⟩,(R u85 Z1169 85),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3425⟩,⟨⟨Z506,(R Z4157 u60 60),Z506,Z506⟩,Z1424,Z2437,Z3637⟩,⟨(R Z719 u110 110),(R u101 (R u65 Z1703 65) 101),Z2771,Z3840⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3994,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1001,(R u37 Z1972 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z372,Z4088,Z372,Z372⟩,(R u120 Z1227 120),(R (R Z2221 u108 108) u123 123),Z3488⟩,⟨(R u79 Z545 79),(R u85 Z1481 85),Z2551,Z3672⟩,⟨(R u79 Z804 79),Z1770,(R u120 Z2838 120),Z3883⟩⟩,⟨⟨⟨Z155,Z4015,Z155,Z155⟩,(R u85 Z1069 85),Z2024,(R u120 Z3304 120)⟩,⟨⟨(R u65 Z437 65),Z4108,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2345,Z3521⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z1550 u96 96),(R (R Z2619 u52 52) u59 59),Z3756⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,(R u120 (R u116 Z2898 116) 120),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3937 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z926,(R u101 Z1891 101),(R u57 Z3106 57)⟩,⟨⟨Z185,Z4040,Z185,Z185⟩,(R u21 Z1130 21),Z2064,Z3351⟩,⟨⟨(R u106 Z492 106),Z4141,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1368,Z2416,Z3596⟩,⟨(R u79 Z657 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u116 Z2697 116),Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3958 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z962,Z1931,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z292,Z4059,Z292,Z292⟩,(R u32 Z1187 32),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3432⟩,⟨⟨Z520,Z4161,Z520,Z520⟩,Z1434,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3652⟩,⟨(R u79 Z754 79),Z1725,(R u120 Z2790 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1987 101),(R Z3259 u123 123)⟩,⟨⟨(R Z379 u16 16),Z4093,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u57 Z1242 57),(R u37 Z2287 37),Z3500⟩,⟨(R u79 Z550 79),(R u85 Z1493 85),(R (R Z2565 u52 52) u58 58),Z3716⟩,⟨(R u79 Z810 79),Z1775,(R u120 Z2842 120),Z3895⟩⟩,⟨⟨⟨Z159,Z4020,Z159,Z159⟩,(R u21 Z1077 21),(R Z2035 u56 56),Z3318⟩,⟨⟨(R u65 Z450 65),Z4113,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1325,Z2382,Z3545⟩,⟨Z605,(R u32 Z1557 32),Z2639,Z3761⟩,⟨Z883,Z1818,(R u57 Z2923 57),Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,Z3943,Z35,Z35⟩,Z932,(R u101 Z1898 101),(R u57 Z3118 57)⟩,⟨⟨Z192,Z4044,Z192,Z192⟩,(R u21 Z1142 21),(R Z2086 u42 42),Z3395⟩,⟨⟨(R u106 Z498 106),Z4146,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1384,(R u79 Z2421 79),Z3615⟩,⟨Z678,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R u37 (R u21 Z2719 21) 37),Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3982,(R u65 Z70 65),(R u65 Z70 65)⟩,Z979,(R u101 Z1938 101),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u79 Z331 79),Z4064,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1199 32),(R (R Z2191 u44 44) u59 59),Z3437⟩,⟨Z532,(R Z1441 u96 96),(R (R Z2483 u108 108) u110 110),Z3658⟩,⟨(R u79 Z761 79),(R u106 Z1749 106),(R u120 Z2794 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1046 21),(R u101 Z1997 101),Z3291⟩,⟨⟨Z403,Z4099,Z403,Z403⟩,(R u121 Z1265 121),(R u101 Z2317 101),Z3508⟩,⟨(R u79 Z556 79),Z1536,Z2586,Z3722⟩,⟨Z818,Z1791,(R u120 (R u116 Z2886 116) 120),Z3901⟩⟩,⟨⟨⟨Z165,Z4025,Z165,Z165⟩,(R u21 Z1086 21),(R u120 Z2045 120),Z3323⟩,⟨⟨Z462,Z4127,Z462,Z462⟩,(R Z1336 u122 122),Z2388,Z3566⟩,⟨(R Z615 u108 108),Z1566,(R u120 (R u116 Z2678 116) 120),Z3775⟩,⟨Z897,(R (R Z1839 u44 44) u52 52),(R u57 Z2927 57),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z904,(R Z1866 u108 108),(R u121 Z2941 121)⟩,⟨⟨Z176,(R Z4031 u60 60),Z176,Z176⟩,(R u85 Z1108 85),Z2050,Z3331⟩,⟨⟨Z476,Z4133,Z476,Z476⟩,Z1341,(R Z2408 u15 15),Z3574⟩,⟨(R (R Z640 u5 5) u15 15),(R u79 Z1595 79),(R u120 (R u116 Z2685 116) 120),Z3783⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3949,(R u1 Z41 1),(R u1 Z41 1)⟩,Z944,(R u37 Z1907 37),(R u121 Z3143 121)⟩,⟨⟨Z284,Z4051,Z284,Z284⟩,(R u85 Z1166 85),(R u121 Z2106 121),Z3418⟩,⟨⟨(R u106 Z503 106),Z4152,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1393 u123 123),(R u79 Z2428 79),Z3620⟩,⟨Z698,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101),Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3991,(R u1 Z91 1),(R u1 Z91 1)⟩,Z986,(R u37 Z1961 37),Z3211⟩,⟨⟨(R u79 Z344 79),Z4085,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1220,(R (R Z2217 u108 108) u123 123),Z3454⟩,⟨Z541,(R Z1470 u30 30),(R u57 Z2490 57),Z3666⟩,⟨(R u79 Z774 79),(R u106 Z1758 106),(R Z2829 u56 56),Z3880⟩⟩,⟨⟨⟨Z150,(R Z4012 u60 60),Z150,Z150⟩,(R u85 Z1062 85),Z2016,(R u120 Z3298 120)⟩,⟨⟨(R u1 Z414 1),Z4105,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1282,Z2339,Z3515⟩,⟨(R (R Z586 u16 16) u28 28),(R Z1547 u96 96),(R (R Z2615 u52 52) u59 59),Z3749⟩,⟨(R u21 (R u1 Z842 1) 21),Z1801,(R u120 Z2894 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3933,(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,(R u37 (R Z1888 u5 5) 37),(R u116 Z3096 116)⟩,⟨⟨Z181,Z4036,Z181,Z181⟩,(R u85 Z1112 85),Z2055,Z3337⟩,⟨⟨Z488,(R Z4138 u60 60),Z488,Z488⟩,(R (R Z1364 u28 28) u59 59),Z2413,Z3579⟩,⟨(R u79 Z648 79),(R u79 Z1599 79),(R u120 (R u116 Z2691 116) 120),Z3789⟩⟩,⟨⟨⟨Z61,Z3954,Z61,Z61⟩,Z956,(R u37 Z1911 37),Z3158⟩,⟨⟨Z288,Z4056,Z288,Z288⟩,(R u85 Z1170 85),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3427⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1428,(R (R Z2456 u44 44) u64 64),Z3639⟩,⟨(R Z720 u110 110),(R u101 (R u65 Z1704 65) 101),Z2773,Z3841⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3997,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1010 u28 28),(R u37 Z1974 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z374 u16 16),Z4089,(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1229 u96 96),(R Z2222 u123 123),Z3491⟩,⟨Z546,(R u85 Z1482 85),Z2560,Z3689⟩,⟨(R u79 Z805 79),Z1771,(R u120 Z2839 120),Z3884⟩⟩,⟨⟨⟨Z156,Z4016,Z156,Z156⟩,(R u85 Z1073 85),Z2026,(R u120 Z3307 120)⟩,⟨⟨(R u65 Z440 65),Z4109,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1312 u28 28) u58 58),Z2349,Z3522⟩,⟨Z596,(R Z1552 u96 96),(R u116 Z2623 116),Z3758⟩,⟨(R u85 (R u65 Z868 65) 85),Z1812,(R u120 (R u116 Z2902 116) 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,Z927,(R u101 Z1892 101),(R u57 Z3111 57)⟩,⟨⟨Z186,Z4041,Z186,Z186⟩,(R u21 Z1131 21),(R u57 Z2076 57),Z3378⟩,⟨⟨(R u106 Z495 106),Z4142,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1373,(R u79 Z2417 79),Z3610⟩,⟨(R u79 Z660 79),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2700,Z3813⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3959,(R u65 Z67 65),(R u65 Z67 65)⟩,Z967,(R u101 Z1932 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4060,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1190 32),Z2170,Z3433⟩,⟨⟨Z521,(R Z4165 u60 60),Z521,Z521⟩,Z1435,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3653⟩,⟨(R u79 Z756 79),Z1728,(R u120 Z2791 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4001,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1988 101),(R Z3260 u123 123)⟩,⟨⟨Z400,Z4094,Z400,Z400⟩,(R u57 Z1245 57),(R u37 Z2291 37),Z3501⟩,⟨(R u79 Z551 79),Z1496,(R (R Z2567 u52 52) u58 58),Z3718⟩,⟨(R u79 Z812 79),Z1782,Z2850,Z3896⟩⟩,⟨⟨⟨Z160,Z4021,Z160,Z160⟩,(R u21 Z1079 21),Z2042,Z3319⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,Z1326,Z2383,Z3546⟩,⟨Z612,(R u32 Z1558 32),(R Z2646 u123 123),Z3762⟩,⟨Z894,Z1819,(R u57 Z2924 57),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3944,(R u1 Z36 1),(R u1 Z36 1)⟩,Z933,(R u101 Z1901 101),(R u57 Z3124 57)⟩,⟨⟨Z193,Z4045,Z193,Z193⟩,(R u21 Z1143 21),(R u121 (R u106 Z2093 106) 121),Z3399⟩,⟨⟨Z499,Z4147,Z499,Z499⟩,(R Z1389 u123 123),(R u79 Z2424 79),Z3616⟩,⟨(R (R Z692 u16 16) u30 30),Z1659,(R u37 (R u21 Z2720 21) 37),Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,Z980,(R Z1957 u110 110),(R Z3206 u122 122)⟩,⟨⟨Z332,Z4079,Z332,Z332⟩,(R Z1205 u56 56),(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨(R Z533 u15 15),(R Z1442 u96 96),(R (R Z2484 u108 108) u110 110),Z3660⟩,⟨(R u79 Z763 79),(R u106 Z1752 106),(R u120 Z2795 120),Z3876⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,(R u21 Z1052 21),(R u101 Z1998 101),(R u120 Z3292 120)⟩,⟨⟨Z404,Z4100,Z404,Z404⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3509⟩,⟨(R u79 Z557 79),Z1543,(R Z2592 u122 122),Z3724⟩,⟨Z821,Z1796,(R u120 (R u116 Z2890 116) 120),Z3902⟩⟩,⟨⟨⟨Z172,Z4026,Z172,Z172⟩,(R u85 Z1103 85),Z2046,Z3325⟩,⟨⟨Z465,Z4128,Z465,Z465⟩,(R Z1337 u122 122),Z2390,Z3568⟩,⟨(R Z616 u108 108),Z1571,(R u120 (R u116 Z2679 116) 120),Z3776⟩,⟨Z898,(R Z1840 u44 44),(R u57 Z2928 57),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,(R u37 Z1873 37),(R u121 Z2942 121)⟩,⟨⟨Z178,Z4032,Z178,Z178⟩,(R u85 Z1109 85),(R u120 Z2051 120),Z3333⟩,⟨⟨(R Z481 u42 42),Z4134,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1355,Z2409,Z3575⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1596 79),(R u120 (R u116 Z2686 116) 120),Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R u37 Z1908 37),(R u121 Z3144 121)⟩,⟨⟨Z285,Z4052,Z285,Z285⟩,(R u85 Z1167 85),(R u121 Z2109 121),Z3420⟩,⟨⟨(R u106 Z504 106),Z4153,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1422,Z2429,Z3632⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),Z2753,Z3833⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3992,(R u1 Z92 1),(R u1 Z92 1)⟩,Z989,(R u37 Z1969 37),Z3231⟩,⟨⟨(R u79 Z346 79),Z4086,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1221 120),(R (R Z2219 u108 108) u123 123),Z3456⟩,⟨(R u79 Z543 79),(R u85 Z1475 85),Z2537,Z3668⟩,⟨(R u79 Z775 79),Z1761,(R Z2830 u56 56),Z3881⟩⟩,⟨⟨⟨Z151,Z4013,Z151,Z151⟩,(R u85 Z1066 85),Z2020,(R u120 Z3301 120)⟩,⟨⟨(R u1 Z417 1),Z4106,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1288,Z2343,Z3517⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z1548 u96 96),(R (R Z2616 u52 52) u59 59),Z3752⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R u120 (R u116 Z2896 116) 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,(R u101 Z1889 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z182,Z4037,Z182,Z182⟩,Z1128,(R u120 Z2056 120),Z3339⟩,⟨⟨(R u106 Z489 106),Z4139,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R Z1365 u28 28) u59 59),Z2414,Z3589⟩,⟨Z651,(R Z1601 u96 96),(R u120 (R u116 Z2692 116) 120),Z3791⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3955,(R u65 Z62 65),(R u65 Z62 65)⟩,Z957,(R u37 Z1913 37),Z3166⟩,⟨⟨Z289,Z4057,Z289,Z289⟩,Z1180,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3428⟩,⟨⟨Z515,Z4159,Z515,Z515⟩,Z1429,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3641⟩,⟨(R Z723 u110 110),Z1712,(R Z2776 u56 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1985 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4090,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1235,Z2276,Z3495⟩,⟨Z547,(R u85 Z1487 85),(R (R Z2562 u52 52) u58 58),Z3690⟩,⟨(R u79 Z807 79),Z1773,(R u120 Z2840 120),Z3885⟩⟩,⟨⟨⟨Z157,Z4017,Z157,Z157⟩,(R u85 (R Z1075 u69 69) 85),Z2029,(R Z3313 u96 96)⟩,⟨⟨(R u65 Z441 65),(R Z4111 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1313 u30 30) u58 58),(R Z2351 u42 42),Z3524⟩,⟨Z599,Z1553,(R u116 Z2624 116),Z3759⟩,⟨(R u85 (R u65 Z873 65) 85),Z1813,(R u120 (R u116 Z2903 116) 120),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,Z929,(R u101 Z1895 101),(R u57 Z3112 57)⟩,⟨⟨Z187,Z4042,Z187,Z187⟩,(R u21 Z1133 21),(R u57 Z2080 57),Z3384⟩,⟨⟨Z496,Z4143,Z496,Z496⟩,Z1375,(R u79 Z2418 79),Z3613⟩,⟨(R Z669 u69 69),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R u37 (R u21 Z2710 21) 37),Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3960,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,(R u101 Z1934 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z300,(R Z4062 u60 60),Z300,Z300⟩,(R u32 Z1193 32),Z2183,Z3434⟩,⟨⟨Z522,(R Z4166 u60 60),Z522,Z522⟩,Z1436,Z2470,Z3654⟩,⟨(R u79 Z757 79),(R Z1734 u42 42),(R u120 Z2792 120),Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1036,(R u101 Z1995 101),(R Z3262 u123 123)⟩,⟨⟨Z401,(R Z4097 u60 60),Z401,Z401⟩,(R u57 Z1248 57),Z2299,Z3505⟩,⟨Z554,Z1532,(R u116 Z2580 116),Z3719⟩,⟨Z814,Z1785,Z2852,Z3898⟩⟩,⟨⟨⟨Z161,Z4022,Z161,Z161⟩,(R u21 Z1080 21),(R u120 Z2043 120),Z3321⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,Z1328,Z2385,Z3563⟩,⟨(R Z613 u108 108),(R u32 Z1560 32),(R u120 (R u116 Z2674 116) 120),Z3763⟩,⟨Z895,Z1822,(R u57 Z2925 57),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3945,(R u1 Z37 1),(R u1 Z37 1)⟩,Z936,(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121)⟩,⟨⟨Z247,(R Z4047 u60 60),Z247,Z247⟩,(R u21 Z1144 21),(R u121 (R u106 Z2096 106) 121),Z3412⟩,⟨⟨(R u106 Z500 106),Z4148,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1390 u123 123),Z2425,Z3617⟩,⟨(R (R Z694 u16 16) u30 30),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3823⟩⟩,⟨⟨⟨Z87,Z3984,Z87,Z87⟩,Z982,Z1958,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u79 Z334 79),Z4080,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1214,(R (R Z2194 u44 44) u59 59),Z3447⟩,⟨(R Z534 u15 15),(R Z1445 u96 96),(R Z2485 u110 110),Z3661⟩,⟨(R u79 Z771 79),(R u106 Z1753 106),Z2806,Z3877⟩⟩,⟨⟨⟨Z141,Z4007,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1999 101),Z3293⟩,⟨⟨Z405,Z4101,Z405,Z405⟩,(R u121 Z1271 121),(R Z2325 u110 110),Z3510⟩,⟨Z558,Z1544,Z2594,Z3733⟩,⟨(R Z829 u96 96),Z1798,(R u120 (R u116 Z2891 116) 120),Z3904⟩⟩,⟨⟨⟨Z173,Z4027,Z173,Z173⟩,(R u85 Z1104 85),(R u120 Z2047 120),Z3326⟩,⟨⟨Z470,(R Z4130 u60 60),Z470,Z470⟩,(R Z1338 u122 122),Z2394,Z3569⟩,⟨(R Z617 u108 108),(R Z1579 u15 15),(R u120 (R u116 Z2680 116) 120),Z3778⟩,⟨Z899,(R (R Z1842 u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
