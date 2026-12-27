import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2752651 : Store4 := (node (node (node (node (node (lf 155655) (lf 4228341787) (lf 8255135803) (lf 155655)) (node (lf 13892706439) (lf 8486466157489704943750) (lf 3391797) (lf 13892706439)) (node (lf 855771900466610318) (lf 1744981) (lf 3424615) (lf 855771900466610318)) (node (lf 7315267629) (lf 15839568068) (lf 2031811) (lf 7315267629))) (node (node (lf 4630814725) (lf 69823216672815) (lf 3227907) (lf 4630814725)) (node (lf 1946329093) (lf 745549) (lf 3473729) (lf 1946329093)) (node (lf 55528357437477) (lf 119311441764553) (lf 3375485) (lf 55528357437477)) (node (lf 7449468967) (lf 57731273498697) (lf 126458870415456) (lf 7449468967))) (node (node (lf 1122313) (lf 46734412161093) (lf 3211535) (lf 1122313)) (node (lf 3691175955) (lf 5436465223) (lf 3178833) (lf 3691175955)) (node (lf 30239321546759) (lf 123709890928845) (lf 12214255651) (lf 30239321546759)) (node (lf 11879653521) (lf 15906676909) (lf 11879653521) (lf 11879653521))) (node (node (lf 110512261111941) (lf 125908377247941) (lf 3309863) (lf 110512261111941)) (node (lf 1270046982634954770) (lf 53331750363153) (lf 3293535) (lf 1270046982634954770)) (node (lf 10920940892388331913224) (lf 17114587355) (lf 139650057355316) (lf 10920940892388331913224)) (node (lf 846777897163456660) (lf 2089209) (lf 846777897163456660) (lf 846777897163456660)))) (node (node (node (lf 1597573) (lf 104466222637210) (lf 3113068) (lf 1597573)) (node (lf 10035244958226898321416) (lf 57729796874249) (lf 3522869) (lf 10035244958226898321416)) (node (lf 10805813393) (lf 186922681532436) (lf 3309933) (lf 10805813393)) (node (lf 12685025453) (lf 129757741613220) (lf 123158724870216) (lf 12685025453))) (node (node (lf 11074117765) (lf 17114325167) (lf 3326211) (lf 11074117765)) (node (lf 5704425477) (lf 1794253) (lf 3178821) (lf 5704425477)) (node (lf 55528894341157) (lf 136903762026697) (lf 3473789) (lf 55528894341157)) (node (lf 8781505959783715618958) (lf 893035) (lf 139653010145376) (lf 8781505959783715618958))) (node (node (lf 1140924421) (lf 46734143692805) (lf 3375385) (lf 1140924421)) (node (lf 5838921751) (lf 7449731143) (lf 3391829) (lf 5838921751)) (node (lf 56628540137479) (lf 1008927827197264028) (lf 1925283) (lf 56628540137479)) (node (lf 3959873587) (lf 13503584176538449985582) (lf 3959873587) (lf 3959873587))) (node (node (lf 42333143965709) (lf 1630279) (lf 3457321) (lf 42333143965709)) (node (lf 14698127515) (lf 14027448465) (lf 3440993) (lf 14698127515)) (node (lf 792726454291169416) (lf 23623114846) (lf 123157516910646) (lf 792726454291169416)) (node (lf 1396149973036711958) (lf 2089191) (lf 1396149973036711958) (lf 1396149973036711958)))) (node (node (node (lf 1335443) (lf 103916332482716) (lf 1720444884831944766) (lf 1335443)) (node (lf 7674638256168252850312) (lf 12101532530700077006856) (lf 3473719) (lf 7674638256168252850312)) (node (lf 303139) (lf 120960574849172) (lf 3342703) (lf 303139)) (node (lf 15906218149) (lf 57731273252903) (lf 123159530176596) (lf 15906218149))) (node (node (lf 4764803079) (lf 21475344432) (lf 3457285) (lf 4764803079)) (node (lf 99516339626131) (lf 1679437) (lf 3408201) (lf 99516339626131)) (node (lf 99517145063557) (lf 6376087635) (lf 3383707) (lf 99517145063557)) (node (lf 3288703017) (lf 1941739) (lf 15435915366) (lf 3288703017))) (node (node (lf 4899086345) (lf 97926090784102505085681668) (lf 3490073) (lf 4899086345)) (node (lf 14429642899) (lf 13893165199) (lf 3359063) (lf 14429642899)) (node (lf 100616656707719) (lf 53332690001999) (lf 17046986878) (lf 100616656707719)) (node (lf 169328347856916) (lf 130857723101360) (lf 169328347856916) (lf 169328347856916))) (node (node (lf 112710479126669) (lf 47833655336967) (lf 3195179) (lf 112710479126669)) (node (lf 156132597514260) (lf 14027399313) (lf 3375461) (lf 156132597514260)) (node (lf 876591) (lf 6913040483) (lf 15772074038) (lf 876591)) (node (lf 12819308727) (lf 1892535) (lf 12819308727) (lf 12819308727)))) (node (node (node (lf 1409359877) (lf 4228309039) (lf 17047683296) (lf 1409359877)) (node (lf 1220629) (lf 936859236700815496) (lf 3350935) (lf 1220629)) (node (lf 1368227) (lf 1540282755446358086) (lf 3252619) (lf 1368227)) (node (lf 3288719399) (lf 13208337187768711561254) (lf 126458199326806) (lf 3288719399))) (node (node (lf 11208302727) (lf 680003) (lf 3178761) (lf 11208302727)) (node (lf 117110136348821) (lf 7315497029) (lf 3195211) (lf 117110136348821)) (node (lf 6641602578041397330052) (lf 122060556427418) (lf 16644177936) (lf 6641602578041397330052)) (node (lf 11879702673) (lf 7315693613) (lf 2031851) (lf 11879702673))) (node (node (lf 110510650499207) (lf 125907840344261) (lf 3490077) (lf 110510650499207)) (node (lf 18790662164) (lf 53331750412361) (lf 3490135) (lf 18790662164)) (node (lf 1384489) (lf 69825364418639) (lf 139649252048936) (lf 1384489)) (node (lf 103366442524836) (lf 811091) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 96216999387271) (lf 98531217785703672605851654) (lf 3178801) (lf 96216999387271)) (node (lf 6936696433977169445004) (lf 5704933395) (lf 3506533) (lf 6936696433977169445004)) (node (lf 1053944579064430754) (lf 13134568226422340206628) (lf 15033172035) (lf 1053944579064430754)) (node (lf 136901614297257) (lf 1040507) (lf 136901614297257) (lf 136901614297257))))) (node (node (node (node (lf 9518817198302440767492) (lf 11585104751532957909018) (lf 25502367852) (lf 9518817198302440767492)) (node (lf 13892968591) (lf 1646665) (lf 3424565) (lf 13892968591)) (node (lf 999903581619568790) (lf 186922681647172) (lf 3457383) (lf 999903581619568790)) (node (lf 7315234853) (lf 15839568036) (lf 17046683715) (lf 7315234853))) (node (node (lf 78582687194285503361908741) (lf 12819325111) (lf 3252619) (lf 78582687194285503361908741)) (node (lf 3557007381) (lf 12175328519692063703106) (lf 3506497) (lf 3557007381)) (node (lf 29139809902597) (lf 136903762043093) (lf 3391869) (lf 29139809902597)) (node (lf 4228243471) (lf 57731273498665) (lf 15033262176) (lf 4228243471))) (node (node (lf 1140924423) (lf 55530505183301) (lf 3457297) (lf 1140924423)) (node (lf 5838659603) (lf 6376005711) (lf 3211601) (lf 5838659603)) (node (lf 56628540153895) (lf 123709890928797) (lf 1597603) (lf 56628540153895)) (node (lf 3691421747) (lf 1957999) (lf 3691421747) (lf 3691421747))) (node (node (lf 110512261177481) (lf 125908377182341) (lf 3375401) (lf 110512261177481)) (node (lf 1270064576834265106) (lf 12396576851988690042896) (lf 3318163) (lf 1270064576834265106)) (node (lf 97318121808009) (lf 9371954918371161194702) (lf 12214362166) (lf 97318121808009)) (node (lf 1499191) (lf 2040039) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1204359) (lf 103916399665309) (lf 2089087) (lf 1204359)) (node (lf 10035389090457605734408) (lf 12101532530700077023300) (lf 3359031) (lf 10035389090457605734408)) (node (lf 15100813469) (lf 120960776315076) (lf 3342701) (lf 15100813469)) (node (lf 11879686285) (lf 1892455) (lf 126457259802696) (lf 11879686285))) (node (node (lf 7231862348606289805445) (lf 21475344432) (lf 3350935) (lf 7231862348606289805445)) (node (lf 5704687637) (lf 1794255) (lf 3227973) (lf 5704687637)) (node (lf 55528894275589) (lf 1117015867454570708) (lf 3506557) (lf 55528894275589)) (node (lf 1450033) (lf 909419) (lf 126459138850916) (lf 1450033))) (node (node (lf 2751537157) (lf 55530236715013) (lf 3408153) (lf 2751537157)) (node (lf 47832446984211) (lf 7449862223) (lf 3424597) (lf 47832446984211)) (node (lf 88859811084653856798556166) (lf 1826911) (lf 2031651) (lf 88859811084653856798556166)) (node (lf 3691405331) (lf 17114718415) (lf 3691405331) (lf 3691405331))) (node (node (lf 9887797121270329483268) (lf 47834058006599) (lf 3506473) (lf 9887797121270329483268)) (node (lf 12550627475) (lf 14027432137) (lf 3490145) (lf 12550627475)) (node (lf 828755251310133384) (lf 193520556818512) (lf 125356540198966) (lf 828755251310133384)) (node (lf 1396146124410372118) (lf 2089175) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 1597587) (lf 1564735) (lf 2089209) (lf 1597587)) (node (lf 7674638256168252833928) (lf 114912455614601) (lf 3506487) (lf 7674638256168252833928)) (node (lf 319523) (lf 990910679573102740) (lf 3482023) (lf 319523)) (node (lf 12684992653) (lf 61029808136231) (lf 16644735060) (lf 12684992653))) (node (node (lf 2617434119) (lf 2621488) (lf 3514795) (lf 2617434119)) (node (lf 117108525670547) (lf 5436448837) (lf 3424585) (lf 117108525670547)) (node (lf 125906229469349) (lf 8255168603) (lf 3408255) (lf 125906229469349)) (node (lf 3288702993) (lf 1958123) (lf 16644882534) (lf 3288702993))) (node (node (lf 4899282953) (lf 97926681079912863791333380) (lf 3522841) (lf 4899282953)) (node (lf 12282159239) (lf 14966972559) (lf 3408215) (lf 12282159239)) (node (lf 100617059360903) (lf 69825498701911) (lf 117659019165736) (lf 100617059360903)) (node (lf 1387137825643986964) (lf 1007715) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 918828892453707908) (lf 56629748359175) (lf 3244331) (lf 918828892453707908)) (node (lf 156132597514252) (lf 15101206673) (lf 3391845) (lf 156132597514252)) (node (lf 10994736881380318609442) (lf 1876069) (lf 16644489270) (lf 10994736881380318609442)) (node (lf 12416639127) (lf 1761463) (lf 12416639127) (lf 12416639127)))) (node (node (node (lf 4630585349) (lf 8523341879) (lf 3162371) (lf 4630585349)) (node (lf 1946329107) (lf 972888033719779464) (lf 3375425) (lf 1946329107)) (node (lf 1351717) (lf 1540282755446358038) (lf 3449251) (lf 1351717)) (node (lf 4228259887) (lf 13208364209916567142438) (lf 16644751446) (lf 4228259887))) (node (node (lf 13355786375) (lf 1614019) (lf 3211529) (lf 13355786375)) (node (lf 117110136283269) (lf 7315496973) (lf 3244363) (lf 117110136283269)) (node (lf 8412490009117514285188) (lf 123709890978005) (lf 139647641436176) (lf 8412490009117514285188)) (node (lf 97318390276241) (lf 7315497005) (lf 17046683755) (lf 97318390276241))) (node (node (lf 110512261111943) (lf 125908377215173) (lf 3522845) (lf 110512261111943)) (node (lf 153933104447496) (lf 53331750412305) (lf 3539287) (lf 153933104447496)) (node (lf 10920940892388331929636) (lf 12913288357382577635406) (lf 117659824472116) (lf 10920940892388331929636)) (node (lf 103366442524820) (lf 811059) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 11745239183) (lf 127007486189767) (lf 3211569) (lf 11745239183)) (node (lf 8117288054694580748428) (lf 6107619411) (lf 3539301) (lf 8117288054694580748428)) (node (lf 1417261) (lf 13134550210374361710628) (lf 15033983072) (lf 1417261)) (node (lf 136901614280873) (lf 1007707) (lf 136901614280873) (lf 136901614280873))))) (node (node (node (node (lf 1106053) (lf 12819341499) (lf 25502367852) (lf 1106053)) (node (lf 26939175837705) (lf 40136939708425) (lf 3473717) (lf 26939175837705)) (node (lf 999903581619568782) (lf 186922681647124) (lf 3506535) (lf 999903581619568782)) (node (lf 7315234829) (lf 15369535652) (lf 17047249022) (lf 7315234829))) (node (node (lf 9463472261) (lf 17114325179) (lf 3260675) (lf 9463472261)) (node (lf 5704491029) (lf 1695949) (lf 3522881) (lf 5704491029)) (node (lf 55528894308389) (lf 123709622493385) (lf 3416479) (lf 55528894308389)) (node (lf 7449600047) (lf 57731273269289) (lf 15772418144) (lf 7449600047))) (node (node (lf 2751537159) (lf 42336097181701) (lf 3277077) (lf 2751537159)) (node (lf 3691175943) (lf 7449747535) (lf 3342673) (lf 3691175943)) (node (lf 56627600613383) (lf 123709890863261) (lf 14362632278) (lf 56627600613383)) (node (lf 3959857203) (lf 69826438291535) (lf 3959857203) (lf 3959857203))) (node (node (lf 900812293645844612) (lf 8412634141899923931268) (lf 3408169) (lf 900812293645844612)) (node (lf 10537361555) (lf 12396644407632502292496) (lf 3375457) (lf 10537361555)) (node (lf 6789194545579406164104) (lf 1843297) (lf 109963377180726) (lf 6789194545579406164104)) (node (lf 34638307581975) (lf 2040023) (lf 34638307581975) (lf 34638307581975)))) (node (node (node (lf 1335431) (lf 103915996946589) (lf 1720444884832075870) (lf 1335431)) (node (lf 7674566190327676371080) (lf 12101532526851584983048) (lf 3408183) (lf 7674566190327676371080)) (node (lf 15100813457) (lf 120960776315028) (lf 3211631) (lf 15100813457)) (node (lf 12684992677) (lf 61029942616135) (lf 16644636744) (lf 12684992677))) (node (node (lf 1543577607) (lf 2621502) (lf 3416479) (lf 1543577607)) (node (lf 46732801187861) (lf 1794243) (lf 3293509) (lf 46732801187861)) (node (lf 88255274414894044026257412) (lf 1117015867454570696) (lf 3539325) (lf 88255274414894044026257412)) (node (lf 3288719401) (lf 876643) (lf 16644866148) (lf 3288719401))) (node (node (lf 4899020805) (lf 55531042086981) (lf 3424537) (lf 4899020805)) (node (lf 47832446984199) (lf 14027448519) (lf 3490133) (lf 47832446984199)) (node (lf 88859811120685952352403462) (lf 53332690034775) (lf 2031779) (lf 88859811120685952352403462)) (node (lf 1482805) (lf 1941713) (lf 1482805) (lf 1482805))) (node (node (lf 86321394720901) (lf 56630151028807) (lf 3522857) (lf 86321394720901)) (node (lf 14698373275) (lf 14027432081) (lf 3514795) (lf 14698373275)) (node (lf 828759099802173576) (lf 23623114832) (lf 126456051843126) (lf 828759099802173576)) (node (lf 1396149973036613654) (lf 2089143) (lf 1396149973036613654) (lf 1396149973036613654)))) (node (node (node (lf 873787397950718084) (lf 4228341815) (lf 2089185) (lf 873787397950718084)) (node (lf 1543675923) (lf 972891882211819716) (lf 3522871) (lf 1543675923)) (node (lf 417827) (lf 1761367) (lf 3391859) (lf 417827)) (node (lf 15906349229) (lf 13208364209916567371846) (lf 139652204838996) (lf 15906349229))) (node (node (lf 4764917767) (lf 565315) (lf 3547567) (lf 4764917767)) (node (lf 117110136283283) (lf 7315529805) (lf 3457353) (lf 117110136283283)) (node (lf 125906229502117) (lf 6376087579) (lf 3441023) (lf 125906229502117)) (node (lf 3288670225) (lf 1941613) (lf 139653412798566) (lf 3288670225))) (node (node (lf 79791760605864921497911300) (lf 97926681115943859833552900) (lf 3293467) (lf 79791760605864921497911300)) (node (lf 14429642887) (lf 8781650092566125265038) (lf 3424599) (lf 14429642887)) (node (lf 8486285992611741450374) (lf 69825498701903) (lf 123156577386536) (lf 8486285992611741450374)) (node (lf 169328347742228) (lf 1007699) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 1216014783430647814) (lf 56630687948871) (lf 3309867) (lf 1216014783430647814)) (node (lf 156132597465100) (lf 5839167571) (lf 3424613) (lf 156132597465100)) (node (lf 1433773) (lf 59930430971973) (lf 139650191573046) (lf 1433773)) (node (lf 855785096552431766) (lf 2040025) (lf 855785096552431766) (lf 855785096552431766)))) (node (node (node (lf 2483200005) (lf 8523341871) (lf 3187075) (lf 2483200005)) (node (lf 3556941843) (lf 972891882211819656) (lf 3408193) (lf 3556941843)) (node (lf 29140078370853) (lf 1540278906820018198) (lf 3187075) (lf 29140078370853)) (node (lf 7449485359) (lf 13208364209366475784230) (lf 139652339056726) (lf 7449485359))) (node (node (lf 11208351879) (lf 1630403) (lf 3244301) (lf 11208351879)) (node (lf 810733704834072708) (lf 14832738501) (lf 3293515) (lf 810733704834072708)) (node (lf 1368103) (lf 123709890977949) (lf 16644276252) (lf 1368103)) (node (lf 11879686313) (lf 13429720636300764741676) (lf 17047576702) (lf 11879686313))) (node (node (lf 92918464454789) (lf 117111478853765) (lf 3178789) (lf 92918464454789)) (node (lf 18790662152) (lf 53331750395977) (lf 3391835) (lf 18790662152)) (node (lf 10920940888539839889416) (lf 15101321435) (lf 123157382692916) (lf 10920940888539839889416)) (node (lf 101167217803412) (lf 679987) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 13892722831) (lf 113812943986823) (lf 3309873) (lf 13892722831)) (node (lf 8117414157133615939732) (lf 5839151123) (lf 3359079) (lf 8117414157133615939732)) (node (lf 3288703013) (lf 13134568224772871192612) (lf 15435874371) (lf 3288703013)) (node (lf 136351858475176) (lf 1007675) (lf 136351858475176) (lf 136351858475176))))) (node (node (node (node (lf 1335429) (lf 12685107355) (lf 3113082) (lf 1335429)) (node (lf 44533509398537) (lf 44535120453641) (lf 3506485) (lf 44533509398537)) (node (lf 999903581619536014) (lf 1531270608053633044) (lf 3539303) (lf 999903581619536014)) (node (lf 11879686309) (lf 129757741613220) (lf 117661166649416) (lf 11879686309))) (node (node (lf 10000343173) (lf 12819292335) (lf 3293443) (lf 10000343173)) (node (lf 3556941829) (lf 1679555) (lf 3547567) (lf 3556941829)) (node (lf 55528088969221) (lf 136904298930389) (lf 3441021) (lf 55528088969221)) (node (lf 12819243183) (lf 57731139051561) (lf 16644833376) (lf 12819243183))) (node (node (lf 4899020807) (lf 55531042054213) (lf 3293461) (lf 4899020807)) (node (lf 5838659591) (lf 6375989319) (lf 3375445) (lf 5838659591)) (node (lf 56628540203047) (lf 121510330736797) (lf 15033720928) (lf 56628540203047)) (node (lf 3557187603) (lf 69826438291503) (lf 3557187603) (lf 3557187603))) (node (node (lf 1155085) (lf 8412670172895966150788) (lf 3424553) (lf 1155085)) (node (lf 12550643867) (lf 14027448521) (lf 3408225) (lf 12550643867)) (node (lf 828759099802173604) (lf 193520556818512) (lf 117659958689846) (lf 828759099802173604)) (node (lf 1396149973036711974) (lf 2039991) (lf 1396149973036711974) (lf 1396149973036711974)))) (node (node (node (lf 1597575) (lf 103916332548268) (lf 1720444884832075838) (lf 1597575)) (node (lf 7674638256168252850316) (lf 12101532530700077023240) (lf 3424567) (lf 7674638256168252850316)) (node (lf 123705863938193) (lf 118761551593620) (lf 3285391) (lf 123705863938193)) (node (lf 11611185293) (lf 61029942616103) (lf 139651399532616) (lf 11611185293))) (node (node (lf 2617319431) (lf 21475344432) (lf 3449251) (lf 2617319431)) (node (lf 83418980840616371454885892) (lf 1053962173398220994) (lf 3227975) (lf 83418980840616371454885892)) (node (lf 99517413531813) (lf 1794139) (lf 3359103) (lf 99517413531813)) (node (lf 3288719377) (lf 1007723) (lf 139653278580836) (lf 3288719377))) (node (node (lf 2751602697) (lf 55531042021381) (lf 3473689) (lf 2751602697)) (node (lf 12282159251) (lf 16040714439) (lf 3539285) (lf 12282159251)) (node (lf 100617059377319) (lf 69825498701915) (lf 17046683683) (lf 100617059377319)) (node (lf 169328347856932) (lf 1941681) (lf 169328347856932) (lf 169328347856932))) (node (node (lf 95118293082253) (lf 56630687899719) (lf 3162411) (lf 95118293082253)) (node (lf 1286173) (lf 15101206729) (lf 3539297) (lf 1286173)) (node (lf 828759099802157192) (lf 8302034753247350751392) (lf 12214689846) (lf 828759099802157192)) (node (lf 11437260579116744491030) (lf 1892567) (lf 11437260579116744491030) (lf 11437260579116744491030)))) (node (node (node (lf 872488965) (lf 8523341883) (lf 2040033) (lf 872488965)) (node (lf 84672462880915) (lf 7969930299079227113608) (lf 3522875) (lf 84672462880915)) (node (lf 1351843) (lf 52232641372183) (lf 3539315) (lf 1351843)) (node (lf 15906218125) (lf 13208364209916567371814) (lf 123159664394326) (lf 15906218125))) (node (node (lf 10134560903) (lf 581699) (lf 3383707) (lf 10134560903)) (node (lf 99516339626117) (lf 5436448781) (lf 3162443) (lf 99516339626117)) (node (lf 125906229436549) (lf 12765696389844703002650) (lf 3539327) (lf 125906229436549)) (node (lf 11215841098488869093392) (lf 7315693645) (lf 2031723) (lf 11215841098488869093392))) (node (node (lf 92918464454791) (lf 117111747322053) (lf 3391773) (lf 92918464454791)) (node (lf 1543675913) (lf 1712209) (lf 3473751) (lf 1543675913)) (node (lf 8486322024707295297670) (lf 69825364451415) (lf 16644374568) (lf 8486322024707295297670)) (node (lf 103915996881045) (lf 1007667) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 9731956871) (lf 56630687883271) (lf 3326251) (lf 9731956871)) (node (lf 103914386186381) (lf 6107603027) (lf 3457381) (lf 103914386186381)) (node (lf 1532079) (lf 13134568226422340206660) (lf 14362894422) (lf 1532079)) (node (lf 101717107974313) (lf 2039993) (lf 101717107974313) (lf 101717107974313)))) (node (node (node (lf 4630683653) (lf 69823216705591) (lf 3195139) (lf 4630683653)) (node (lf 5704425491) (lf 972891882211803272) (lf 3440961) (lf 5704425491)) (node (lf 24741763391493) (lf 1540282755446259734) (lf 3219847) (lf 24741763391493)) (node (lf 4228243495) (lf 130857387475110) (lf 125359358771296) (lf 4228243495))) (node (node (lf 7305658333200028598407) (lf 1613893) (lf 3326221) (lf 7305658333200028598407)) (node (lf 1237015) (lf 1695823) (lf 3342667) (lf 1237015)) (node (lf 30239724216359) (lf 121510733455517) (lf 139648446742556) (lf 30239724216359)) (node (lf 11879686289) (lf 15906676941) (lf 17047683198) (lf 11879686289))) (node (node (lf 110510650499205) (lf 125907571875973) (lf 3227943) (lf 110510650499205)) (node (lf 18790645768) (lf 53331750395921) (lf 3211615) (lf 18790645768)) (node (lf 10920940892388331929608) (lf 15101321423) (lf 16644472884) (lf 10920940892388331929608)) (node (lf 103366241058964) (lf 1666398938913718322) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 11745222791) (lf 118210990497927) (lf 3375413) (lf 11745222791)) (node (lf 8117414157133615890572) (lf 6107586579) (lf 3408231) (lf 8117414157133615890572)) (node (lf 3288702989) (lf 13134568226422339960868) (lf 2031683) (lf 3288702989)) (node (lf 136351858458792) (lf 8523833403) (lf 136351858458792) (lf 136351858458792))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc622e0c26f0631 0x13a22e1c27506a2 0xda42e2c44d0a36 0x17261fc84108b8f) (w 0xc0a2e5c2f50635 0x13ca2e6c40307aa 0x134418f44f38a4a 0x3742e7c449086e)) (q (w 0x174e29884d08ba3 0x11242eac5310915 0x176629285228baf 0xda420185db89ce) (w 0x32406c45dd876e 0x17862e984488bbf 0xf5c0f445e38636 0x10cc29a84930822))) (q (q (w 0x179626a84d9085e 0x14ba2f3c3dd0635 0x17ae29085e98a62 0x17b61ee80a303a1) (w 0x115a2f7c3710729 0x14c426344578a4a 0x149424e45f189a2 0x17d628f84b88be7)) (q (w 0x14bc2fbc53109c9 0x17ee28d84828bf3 0x135e281851309ad 0x13222fec3d906f5) (w 0x180627385ff8a4a 0x13aa2fbc5f709a1 0x17cc24044eb89da 0x181628d84ca8c07)))) (q (q (q (w 0x1042303c2570615 0x14c424d46098436 0xc4e12b83128c17 0x1672306c48b03cd) (w 0x18461f0860f87ca 0x12f222cc43308b1 0x5cc151847509c6 0x185605a81da8c27)) (q (w 0x11da13fc27f0029 0x120223bc1730856 0x160400a46178a4a 0x13b424345818a9a) (w 0x182e305852e8c33 0x13f213fc23d04fd 0x11d40b944fd8a62 0x10dc24581ea88eb))) (q (q (w 0x7442fd85268a63 0x149a2fdc0a3080e 0x104c2ce461b8a36 0x187e1fc84068c3b) (w 0xf42310c3470625 0x17542904623876a 0x189e20985948c4b 0x86c203862503cd)) (q (w 0x86c0f3462587f2 0x17ce2f985228c53 0x146c24f462b845a 0x96c1c2462d88ce) (w 0x95c175829e8c5f 0x10dc272836884af 0x101a268c31909a2 0x146c26a46318a42))))) (q (q (q (q (w 0x18ce18c853509ab 0x13a4259c51b0965 0xdac31bc28f0c6b 0x14d428d848e8c73) (w 0x18ee28c8420891f 0x119a31ec00308e6 0x18ec25d44678a36 0x101a31dc2a30006)) (q (w 0x101a31fc42d0a46 0x70c0e746418bb6 0x191629184048c87 0x12c2323c3530631) (w 0x10a2258c4c90a4a 0xf5420344298856 0x10b426485230606 0x19262e985208857))) (q (q (w 0x124e24984ed09b1 0x101a26cc5db06d9 0x180c11645db8c56 0x19041b4460383a2) (w 0x192e2f984048c83 0x124c0f5464d8466 0x191621686448c9f 0xc0a229c43508a5)) (q (w 0xb5c1b64651848e 0x181630285268ca7 0x195620383d50609 0x10bc2198527099a) (w 0xa219c483090e 0x1832210c4230842 0x132c1824423886e 0x74429383dd085e)))) (q (q (q (w 0x40a217c433080e 0x13c06e448381ce 0x10be055842e8997 0x1272266c2b90805) (w 0xfe4118860d8c7e 0x11b621a846c8c7f 0x122224ac4350929 0x18f40b94435886a)) (q (w 0x18f609a81d88913 0x74232bc63506d9 0x2ac1eb84338866 0x104c2b0442f885e) (w 0x11ce23981728cb3 0xc1232dc3db03cd 0xf4c1bb465d8c0a 0x197e029828c87a7))) (q (q (w 0x5e225dc4bb0545 0xa2a105c20d0416 0xce231ac36d0c6a 0xd861b0833981d2) (w 0x198624085250895 0x12d2331c18d03b5 0x199622784b58a26 0x1822333c4b1060d)) (q (w 0x122c297862907ae 0x127c1184437886e 0x37c2e2836c8917 0x18a61eb84108a5f) (w 0x112a2ebc5d701b9 0xc1e18386698bfe 0x106e20e841b0005 0x113c20ec51308d1)))))) (q (q (q (q (q (w 0x19ae2f0831c88d3 0x101a327c64f0639 0x19be0f5866d87ae 0x19c6182866901b1) (w 0x10b426485230ca9 0x19ce06280dc8993 0x127c226c51b0899 0x37a33bc0d90ceb)) (q (w 0x70c0f54679809a 0xc741ee81ea8cf7 0x19fe20985588cfb 0x176a340c05301b9) (w 0x37a341c3f90436 0x19b40e84685814e 0x10b424085230d0f 0x12062098574885b))) (q (q (w 0x742291c1ab0c45 0xdaa30cc4510c32 0x372311c31f0bee 0x6fc04746658cca) (w 0xd4c1fc86408d13 0x1a3607280968d17 0x121c343468f8166 0x2b421946878a56)) (q (w 0xa8c2fa84de8867 0x81c10744df86b6 0x83e0da8232840f 0x7bc249c4930639) (w 0x17d60c6821083df 0x8ca348c4170b51 0x14c0af46778cee 0x1a5603d80908d27)))) (q (q (q (w 0xa4234bc51b0a69 0x186c27a44b18962 0xc1234cc4050c37 0x101a2f8c5cb0be2) (w 0x1a6e1fc865d8cba 0x3fa34ec4d70639 0xbbc14f469f831e 0x13d628d84f48d43)) (q (w 0x140a34bc6970a01 0x144c27b45038a26 0x76c10285f489ef 0x39c10445f583ba) (w 0x1a8e11f82968413 0x41a214c4290005 0x1dc04846a580f6 0x5de0bb82108d4f))) (q (q (w 0xe5a354c13703b9 0x198c0ee46ab86e2 0x1ab620a85be8cc7 0x24a252c4a70949) (w 0xa407f46af85e6 0x9bc1b883988053 0x140628d85008d63 0x146e1df82590701)) (q (w 0x103a2f8c2f50be1 0x8f414046b387f2 0x99e11d82668503 0x55a132c23b04c9) (w 0x4640aa41578232 0x4ee08b813a8233 0xef209cc1170271 0x44c0a641558752))))) (q (q (q (q (w 0x52e089814a829b 0x94a12ac23504a9 0x8dc13c4253846a 0xef61d583c884f3) (w 0x4b2128c23504a1 0xe8435841118222 0xf262138002825b 0xa20fc41f0005)) (q (w 0x10c40114003884a 0x109623781728047 0x80a0b9c47102e5 0x12dc1514203892e) (w 0x10c625c82a2884f 0xa8a237c4bd0545 0x137419b42a3897e 0x11c628a83de866f))) (q (q (w 0xcda1efc51707bd 0x149423843378a4a 0x110e289844288e3 0x1142011c5130045) (w 0x129c22d445189da 0x80e253820288b7 0x109a212c51d0849 0x147c20f44278a3a)) (q (w 0x5ce28f8172883f 0x117a218c51f0861 0x1464255445f8a32 0x129e28c84ae892f) (w 0x111a001c50f0005 0x138c22a444789c6 0x12ae27184ac88ab 0xf22256c4e309c1)))) (q (q (q (w 0x138c23743c989c6 0x10fe24c843e88df 0x5211dc23b0029 0xa9c00a423d847a) (w 0xab61568014854f 0x5224cc5850029 0x15ec00a44af8aee 0x4e00982ae802b)) (q (w 0xaba25bc543055d 0x3c15740098012 0xabe2a484b6801f 0x12ba24cc5510931) (w 0x151c00a44af8a8a 0x71c0e28488802b 0x3c00985808913 0x7a225bc5b90012))) (q (q (w 0x184a25cc537092a 0xdec1d481810572 0x91c2c744bd86f2 0x12a412844bf8b5e) (w 0xbe417b863a89bb 0x138e32b829089c3 0x37c226849f0465 0x143e05080de89db)) (q (w 0x25a289c1430d55 0x145605880e501a2 0x145e02580450851 0x7a228cc5f906d1) (w 0x11dc21481c90182 0x49c0908141027e 0x7a20a0c16102be 0x50223bc0c10396))))))) (q (q (q (q (q (q (w 0x7a20a0c4770a2e 0xc222451787ba 0x30404d80d88007 0x14762528232888b) (w 0xa4228fc09b0791 0x24a148c053048e 0x1a9a292c06d00be 0xebc201454380b2)) (q (w 0x101c1fd84de8a8b 0x15261fe84068a8f 0x150e29285430b01 0x34606880d50b01) (w 0x3560cd819d081d 0x8e611c82350605 0x13021bfc01f06fd 0x13061718427884e))) (q (q (w 0xde22a8c01f01bd 0x6640f643ad875a 0x49c0ae45778336 0x15161d485448af7) (w 0xacc1e9c3d30805 0xc0574585876e 0xd601a83988007 0x18ee0ce81990d55)) (q (w 0x195e02580a901bd 0xc14184824d09c1 0xb2c1ca42398472 0x12c2a842cb858e) (w 0xce01980348aa3 0xdfa01ac37106ed 0xb14206437f824e 0xeb2353c35506d6)))) (q (q (q (w 0xee420243ad8752 0x1ad610b822c8d63 0x19ca001c0950005 0x740ae4673808a) (w 0x1ade0c08408803b 0x1ae6093804b02c1 0x131235dc45101b1 0xadc03582e3087e)) (q (w 0x13161ff840e887f 0x552133c52504cd 0x372292c46f0a12 0x11d22e2c3690b8a) (w 0x104235ec1ad0362 0x150a208c49b0bd2 0xbc428a85438212 0x1afe0da85390356))) (q (q (w 0x37c2a88095015d 0x14c14884e301ba 0x73407786bf0b1a 0x13a425984ef08a6) (w 0x17642a486bd088e 0x152c2db836d09ce 0xd6c25686bc815f 0x116c11680f30402)) (q (w 0xadc204852d094a 0x3be16182a1076e 0xdb4079c51d09dd 0x15cc1f9859a8403) (w 0x15242f986b48523 0x8c4316815e8543 0x111e2ec861e86b7 0x28407844ad893a))))) (q (q (q (q (w 0xfec22a83c901c6 0x11142a484070d7a 0x114c22d85d90ce6 0x80a071c4ef09ce) (w 0x5cc29682150392 0xfec19a84c3080e 0xb0c07784df05c6 0x1afc29e80e306da)) (q (w 0x15fc2db854b0b1a 0x6c40d681b50b36 0x2bc071853c81df 0x15fc2db854b06da) (w 0x11cc2bd8420815f 0x37410a80c103ca 0x114c236822d0ce6 0xfec203852d094a))) (q (q (w 0x2bc16182dd09be 0x6b40d880ef00a6 0xa442bf85b70a96 0x151a077c5ad0b36) (w 0x127427985d90b0a 0x3cc1b682c30466 0x16b4077857f0b6e 0x15442fe833681df)) (q (w 0xfec21080e1024e 0xb6406e846f0182 0x14f435f858d00a6 0x38c239858508aa) (w 0x6b40d880af0d7a 0x13cc2bf85b70a96 0x152427784530ce6 0x3cc1b484e70bb2)))) (q (q (q (w 0x166c2d680ef06d2 0xdfc01140af8522 0xacc15b81270096 0x11dc339836d0842) (w 0x125422984f509d6 0x14b429385290a56 0x11cc30983b70806 0xa8a011c1ad0362)) (q (w 0x119c2018141076e 0x127424f85d50bb2 0xd3c01182310936 0xa8410d83f906aa) (w 0x8c28c86088047 0x152c14880af07f2 0x8e2d6857f0b6e 0x16ca057c40b0831))) (q (q (w 0x8c2d683a307de 0x129411640238b36 0x38e31b836c81c3 0x8b2077c4110459) (w 0x37a078c44d093e 0x175c0f640f38cea 0x144c16483988283 0x7960a183710746)) (q (w 0x80e17382eb096d 0xc3418782bd04c9 0xa86315861e84cb 0xda215ec3b70805) (w 0xf9401143358586 0xdfe07880de866f 0x141a1f7c0f30461 0xd3c2374411892a)))))) (q (q (q (q (q (w 0x108c231434f86aa 0x11162f485c88833 0x11560af846901b9 0x23a234c2df06d9) (w 0x17540f4446d8372 0x8b41eb84e38936 0x17cc11944e98bb6 0x147620980228a33)) (q (w 0xa72245c44d0915 0x126a2a3c05905e2 0x2d41874445888a 0xd6e0a1835a8aa3) (w 0x15ee1b486010609 0x23a2c2c3f90819 0x76a2ebc1b900f6 0x159a2f9c0b90416))) (q (q (w 0x8c19b85fd87ce 0xcdc28e859d0d06 0xcde31d82308047 0xdde12183b706ed) (w 0x1422165c2cb06d5 0x94e0aa82530956 0x17fc1db824d0b99 0xcd41b645098bb2)) (q (w 0x8640a381e6866b 0x17360a481ea8a3b 0x180616282c10729 0x14341de42cb8596) (w 0x244012808e8c57 0x1ad60d982328c6f 0x1afe12780a90611 0x1ca360c25b0275)))) (q (q (q (w 0x960478091004a 0xc6a238c4710a65 0x1902299c3690bee 0xf5429945f787aa) (w 0x97436046c38c82 0x136626c84088d83 0xe0a362c06f0125 0xe621e0c3c1026a)) (q (w 0x1a5c20744d789ae 0x18f6106863c8d2f 0x14ca363c0b70d51 0x8ca364c34d05f6) (w 0x32418e46cb8d6e 0x1b3e0e181d08d9b 0x36235dc6bb090d 0x105c2bc46d188a6))) (q (q (w 0x20e04181068af3 0xc3a369c2630621 0xd7c04146d584b6 0x5b60e0816c8107) (w 0x182236bc4e30459 0x14406e460987f2 0x1b6e10d81e88db3 0x158c20986830b05)) (q (w 0xbb403880928ac7 0x158e2b1857e85db 0x7aa14bc05f052d 0x89410446dd8bce) (w 0x6e40bc820b0413 0x2d404b46df837e 0x3242f381e8812f 0x7420f4c5d30baa))))) (q (q (q (q (w 0xd0430344898912 0x1b8607880d88c0f 0xfba34ec69d0731 0x152a1f7c04f036a) (w 0x89c0fa46e387ce 0x1b9e02780de8dcb 0x44c20986250a9d 0x44e3718541022a)) (q (w 0x4561fc83530819 0x152a2a0c2e106d9 0xf5432341138226 0x144a2a5c6a70582) (w 0x18c29c45138746 0x28428f454f8aae 0x10d40e740a18226 0x10640ad451f8386))) (q (q (w 0x50c1d1863b034a 0x2541e444198a26 0xdec0f5801f0066 0x185c27985d503a6) (w 0x158c0e1846508c6 0xe8c092837103c6 0xf7a019c1130286 0xf2412883fb05f2)) (q (w 0x12f400d82850572 0x147c27d837b06f2 0xcc0ae815b0062 0x78c2b184750956) (w 0x50c1d1839903ca 0x4940e1841906e2 0xce08985130756 0x25620082ff07bd)))) (q (q (q (w 0xff412884e107bd 0x44c15c84bb092e 0x106c17b84dc84a3 0x944200809507be) (w 0xa1415c81810066 0x147c27d837b06f2 0xeac0f281e30ac6 0x574018815b0a26)) (q (w 0xdc40a183a30732 0x12c418140338226 0x1b7204ac2f5048e 0xc720adc5d50ba6) (w 0x9bc0f2c2fd0186 0xa162f085ca84a3 0xbfe1eb83dd0cb9 0xe521efc65b072d))) (q (q (w 0x10661b8840184de 0x7aa232c26f0639 0xc0a0e5c0cb0396 0x12ae2ec85ff099a) (w 0x8aa088c17d0221 0x97414b44b189c6 0xd5c1ac8612852f 0x44c25e44cd8226)) (q (w 0x106e089841a897b 0x10a220fc113083d 0x44c21044298226 0xf2608983c88843) (w 0x11ca23ac11308e9 0x44c21244738226 0x5ce0898172884b 0x184a11cc1130471)))))))) (q (q (q (q (q (q (q (w 0x44c35e44dd8226 0xe089800289c3 0x52a089c1130911 0x13720a5c3c908c2) (w 0x14da230c4c10366 0x61c1e840e181c2 0x106c21c41878322 0xf8c2da419180aa)) (q (w 0x10a415143e187c2 0x8cc10a84e08873 0xf6c1cb4489845a 0x1254271c4fd03d6) (w 0x147e09281d28a27 0x6560cb819501fd 0x12ea0cbc1f703b1 0x10e22e5c351069a))) (q (q (w 0x2ec18845e18482 0x184e22980da8623 0x1b322d2c4170b49 0x104c2dc45178a2e) (w 0x6ac10d863e8c4b 0x18941f385710b7a 0x111c27345718b72 0xecc1e882d706da)) (q (w 0x104c2de85710762 0xf6420043b18b4a 0x14d426a85010b82 0xc0a08ac353022a) (w 0x179c25c43b385ea 0x100606486090bca 0x181432844b98436 0x4940e745718806)))) (q (q (q (w 0xd6e10d835a8b4b 0x16f6119862d02c1 0x73a2f2c0c101b1 0x7240f341c5838a) (w 0xd541e2840c83cf 0xbec1ab83188c0b 0x6c40b0462584de 0x109c17241218242)) (q (w 0x109e067868e85cb 0x10a231dc2dd06d9 0x19f231fc0c3018e 0xc60648031005e) (w 0x191e10e821708e9 0x1022255c2f50955 0x3342104651856a 0x67c0d283968cb7))) (q (q (w 0x6961d885b8833f 0x36e02280c701b5 0x1612126c24d0605 0xb261ac83190592) (w 0x24416880770501 0x6640a642d18532 0x103a0a6c15d02c2 0x4440af41998436)) (q (w 0x4a40ea411182ba 0x7600c801c82bb 0x55203ac1a300e9 0x9e20aac4090572) (w 0x6940bc415f8286 0x68e0d2820a82f3 0x3a004c1a50011 0x694009400f834a))))) (q (q (q (q (w 0x82e0d285f28027 0x7d20d2c1a50dbd 0x86423a427981a6 0xec61da84088607) (w 0x5e21bcc37106f1 0x1b401545b98452 0x101c1eb81ce8057 0x19761b8837a8be7)) (q (w 0x65a33ec04301b9 0x88c0bc41978266 0x4a40e74223844e 0x73e12485e08253) (w 0x178604f80a90851 0x1a3e111848302f1 0x1a9e06980cf0b01 0x1a6a35ec0a50a79))) (q (q (w 0x7dc2af46dd85ea 0x1af434d41f783f2 0xcf619e84b683f3 0x177a104c20902f1) (w 0x135c36646698cd2 0x19a6334830489af 0x8be10c81af045d 0x1ab234dc35f096d)) (q (w 0x17ac30446df8436 0x105c2c445eb880e 0x182630984da8b13 0xffc0e484710989) (w 0xd4c1fc85ea88e3 0x17ae3458568898b 0x188a309c4130b69 0x10542d346e384ea)))) (q (q (q (w 0x122e24580dc8dd3 0xcf2375c4b5051d 0x9641c4433d868a 0xb341404259877e) (w 0xe7a14dc29b053e 0x1a5c35542cd8786 0x120e1128482868b 0x10e234bc0e901f5)) (q (w 0xb32355c27704ea 0x70c36d42cd84d2 0xc0e10a83028db7 0xa8a0e7c235039d) (w 0x1fc0bc423586ae 0x97c09b838480ff 0x1bbe33081d48ddb 0xde234ac1b90d29))) (q (q (w 0x182c31443798746 0xb3609e82cc8c17 0xdaa112c2250b71 0x11406e45b985b6) (w 0x13b602984ec8c53 0x822305c60b0c05 0x8dc35542098346 0x87e10f8470846f)) (q (w 0x1062019c1250065 0x105c2b444198742 0x1aae02880de88e3 0x1a3a34dc35d0d35) (w 0xe62352c2230d4a 0xbd42bd43998822 0x14c629884488823 0x193a2bdc60b0459)))))) (q (q (q (q (q (w 0xf6e06484d707b6 0xa62245c04f0915 0x37214cc0dd0082 0x17542e9844d0062) (w 0x36226bc49b093e 0x1aec0e945e38bc6 0x178a0e3c1c70186 0x3620e9c2fd0186)) (q (w 0x4ac08945cf8b9e 0x8b2095c15d03aa 0x1f4083415d8c8e 0x69c0bc435f86be) (w 0x3ce02080f2834f 0x8ca2f1c6eb089d 0x8ea305c1d502fa 0x984157800f0026))) (q (q (w 0x9c42e8423b84c6 0x31c3144261808e 0x986063826084e3 0x8cc116821709c1) (w 0x18a603b808c855f 0x1aee06c86610d9d 0x185c2e985e703a1 0x74606c844b0892)) (q (w 0x132a18cc3d90631 0x1442c645e78192 0x178c06f46eb8a72 0x1bbe37780de8bc7) (w 0x362332c665051d 0x18660e180a30c32 0x193c0f583d90731 0x1aea1ccc3db07ba)))) (q (q (q (w 0x3241cc43db8192 0xe621eec1430733 0x145a327c14304de 0xe7c2ea85d304d2) (w 0x50406e813d0892 0xe94327439f8192 0xda416e85ca8d77 0x5d40dc80248de3)) (q (w 0x6b60d682308de7 0x8740d646f58432 0x23c0c98024835b 0x1bde0dc8178804b) (w 0x143a37cc04b0c7d 0x12c342450f8096 0x174c2a5836a8df7 0x1ec379436b8bd2))) (q (q (w 0x1bce0d882328a97 0xa62254c41b0951 0xa8a14cc269062e 0x32c32d431785ba) (w 0xeac20c85b08197 0x10c40d0862a8cb7 0x4b632d8419025a 0xa3c145801b04a9)) (q (w 0x29c04e84288343 0x56c1c8831e8517 0x45c317415b8ba6 0xc7e137865e822f) (w 0xa521c8c0c90db5 0x173201dc29f0076 0xc0c23983c90196 0xbac00440cb842a))))) (q (q (q (q (w 0x19e41e4441985ce 0x109423c40a18142 0xbec2684425836e 0x49434c83ac85f7) (w 0x1aa21d6c3af0752 0x104c34843af8176 0x1ae15d806a88f3 0xaee30082c30631)) (q (w 0x88611081470689 0x3d201ac2470069 0x115c277836d056e 0xc6606c844b08a6) (w 0x2a406f801b0611 0x139c2ff84ef08a6 0xd1619f83608037 0x6606e801901b1))) (q (q (w 0x10a21b0c1b10b79 0x175422684770032 0x10e222bc49b093e 0x6406e8469005e) (w 0x13ac23b81ed06a2 0x128c2ea81e9089a 0x1b24116849b093e 0xb411c402f8192)) (q (w 0xb635f80d901be 0x1302075c0eb0421 0xb8431c41af835e 0x8461fc863083d3) (w 0xddc23283310259 0xb0c27985d309fa 0x374332844b0892 0xe841b8838b0ba2)))) (q (q (q (w 0x105c2c8423984de 0x174c2f6846485c3 0x36422584490c2e 0x9cc1cd43318146) (w 0x70c36b42738292 0x27c05483c88737 0x164603780f888ef 0x6541c3818d0d3d)) (q (w 0xe1e1ea831c832b 0xcda2dec09d083d 0x10220cfc371033e 0x173624e83378bb2) (w 0x18441f0864f0ae9 0x17642f9460187ce 0x176433685a48be7 0x185c2f945a58c2e))) (q (q (w 0x170c0cf84dc8be7 0xfec1fe84170b52 0x101c1dc83b707aa 0x174c27e85290812) (w 0x13ec27884f7094a 0xdc42c185bb06f6 0x8641db846086f7 0xdb41a884090a92)) (q (w 0x13ac294822d0466 0x13e427b84a502b6 0x115a278c4fb09e2 0xc0c11681ed0292) (w 0x56c1a8846f0546 0x11820adc0c90baa 0x15241b482190586 0x1394116823306da))))))) (q (q (q (q (q (q (w 0xedc0ad849b0a42 0x1b24278837d0772 0xa0c1bd84170b52 0xc3c13280c9047e) (w 0x16ec1f386110aea 0xf8c2da83710b06 0x1adc0ad423f8b5e 0x112c22483190bb2)) (q (w 0x16a406c86c90cee 0x18442ba84170192 0x16d42c185bb07ce 0xb2c25e415b87c6) (w 0x86410a84f309de 0x1b8433b844b08a6 0x160c364837101b2 0x18441f385750192))) (q (q (w 0x994368850684cb 0x15d406484170b52 0x16d408d861107ce 0x2e429f815b07c6) (w 0x4c408d823f0132 0x4b20adc1330b5e 0xb74224834d09fa 0x199406e85d105b2)) (q (w 0x8fe13783a10716 0x104028816d0a75 0x3241cc813d047e 0x16a42b081fb0b06) (w 0x9bc2d783a1064e 0xca42c783230b3a 0xf9c2ba416d8b2a 0x16fa0b6c16d047f)))) (q (q (q (w 0x5b42da826587c6 0x15842ca813302b6 0xe94300415b8b7e 0x156418786c10b1e) (w 0x16d41fa818d03ae 0x17420b6c5bf04ca 0x18ea0c6c35104d6 0x1aec2c741d789de)) (q (w 0xf840a1866e861f 0x112c22485d90baa 0x3240ed809901b2 0x8fc2ac85610b7e) (w 0x56c0b683f70c1e 0x56e2ca85bf0ac2 0x15d406481430cf5 0x12341f3861107c2))) (q (q (w 0x5b62ac811b0be6 0xdb218cc3e70b7d 0x5b42df43238de2 0xa7e20c829e82db) (w 0x174c29683870805 0x188a193c47f086a 0x3721bdc35105b2 0xe1e02381490a62)) (q (w 0xf64281819d0739 0x8640f784910962 0x67606481470a3a 0x15420283d508c9) (w 0x32c21d86b50302 0x274018814b083e 0x7ac06c80dd0032 0x174c2ea81c30192))))) (q (q (q (q (w 0x14b4243845108fe 0x8b4119819b086a 0x16ec3218617093a 0x56408d860f0b06) (w 0x56c0b683e70aea 0x28c0ea40318b7e 0x31c33e81b680ab 0x11d40b983c908f6)) (q (w 0x52e119822d0336 0x3fa0adc32506dd 0x9520b6c0fb040e 0xcfc18641818566) (w 0x56e1a1815a83df 0x81e15282ab0691 0x13e212ac5cd0465 0x1405e42ab89d6))) (q (q (w 0x125428083de800b 0x14b42898520817b 0x14dc05e8534861b 0xd4c20040bd881e) (w 0x8ec1df838087ab 0x1340238420877f 0xd5416c836687b3 0xd9e086836e86ab)) (q (w 0x1219cc33f0671 0xcfc34b40058016 0x23e03b808e8017 0xdbe27985d907a5) (w 0xaea1e9c0a70b79 0xd4c1b542bb8582 0x8140c481a68583 0x4b61c5812c8313)))) (q (q (q (w 0x2b621980ad05fd 0x10240cd82b509b9 0x1b2c2a48233045a 0x69e05180de8337) (w 0x81628782710841 0xad619d8341096d 0xbd4064849303d9 0xcee073810485ff)) (q (w 0xd7a035c18500d5 0xc943034185821a 0xc7e1d2831e86bf 0x1a92019c1c30065) (w 0x9ac1bd436b8212 0xe2e0da848a86f7 0x6ba0e3c09d038d 0x3141c3417182e2))) (q (q (w 0x5c60b88460835f 0x5da0cdc5450335 0xfec203417582ea 0x37406285e082ef) (w 0x17842f2438781be 0xe1c02680470852 0xf7e0648532870f 0x38610d80e10331)) (q (w 0x9c42ef84770911 0x11b21fac453094a 0x60414643f785e6 0x73c1464181851e) (w 0xa3e0278454851b 0x185c28f80a70065 0x1244281841d091a 0x199c18f403383d6)))))) (q (q (q (q (q (w 0x12a40c041eb85ea 0x114c27782c08303 0x147406544018892 0x9dc066869c8197) (w 0xbdc17c81ce881f 0x37a0e7c309060a 0x95217bc0d90df2 0x15c217cc1b10772)) (q (w 0x72436b4305876e 0xc2606484d68393 0x10662ea85d30a2d 0x11d220fc1bf0ded) (w 0x1464358443388ee 0x1a2c2ae443b8362 0x13ac1604455882e 0x156a160c49b0946))) (q (q (w 0x115632c83e508aa 0x18ea08fc11f06c1 0x191c150436189ce 0xb64135863888af) (w 0xd86284836084d7 0x9b616c826d0c69 0x1a2217dc34d05f5 0x66c1b6446180de)) (q (w 0x115622a855e88cb 0x175a0abc03902ad 0x1ec084810501ee 0x11b620b85ac81ef) (w 0x1042019c1430065 0x70c019441186a6 0x94e15c82528067 0xa5215cc3410625)))) (q (q (q (w 0xcd4016431384fa 0x40c1698100805b 0xe401b81f485a7 0xae619282b88073) (w 0x1e60a980790351 0x139a0a9c18303a9 0x11520c1c3690be6 0x17cc24e40238046)) (q (w 0x111c22541a98466 0xcd6345856683ab 0xda41a0c63b069d 0x1116222822c869f) (w 0x1a1a23dc4510d0d 0x12461b4848b89d6 0x11442ec84a30d95 0x8540e444938896))) (q (q (w 0x12a620b85968393 0x41603d82290209 0x41410481a30b21 0x822114c0b101ca) (w 0x3e608280f900de 0x86c1cf83c301c1 0x62c03940e187f2 0x11d2039c091011a)) (q (w 0x17fc0e7408d8dea 0x73e20b85a28317 0xe461c884470919 0x19320fdc1fb08a9) (w 0x86c1cd439f87f2 0x70c10d8602888f 0x12c613486a2891b 0x7b225ec41f0c6d))))) (q (q (q (q (w 0x52421944d7828e 0x5dc0cd4433828e 0x2e605c845482ef 0xf942a9868b0cfd) (w 0x13462fb84d089cb 0x1902278c47b01bd 0xb7c26c44f987f6 0x14b432a42df876e)) (q (w 0x116c07a44fb899e 0x83422a445b89f6 0x4be0978454841b 0x11520ecc1d908a9) (w 0x76c22a41dd83ba 0x77e0ef845483b7 0x11520f0c1e108a9 0x2c422a40b7816e))) (q (q (w 0x2d605a84548163 0x115205dc0bb08a9 0x4cc22a41318262 0x4d609a84548267) (w 0x7fa09bc13708a9 0x73409c41ff839a 0x68e0d184548273 0x115227dc66308a9)) (q (w 0x145422a45018bea 0x82e10584548a07 0x1152284c63d08a9 0x25c22a450f8d8e) (w 0x6960d28454812f 0x1152188c31108a9 0x65c22a42098412 0x144e3768454832f)))) (q (q (q (w 0x11520b6c1cd02d9 0x185422a45158aa2 0xf061e084548a2f 0x1152002c1cd0009) (w 0x8a422a41cd875e 0x3e607c84548453 0x17ea0d3c051034d 0x4140d143af87f2)) (q (w 0x70c1d740f981f2 0xebe04d81d2820b 0xebc2bf85c70409 0x14661f6857288ab) (w 0x160228ec5f707be 0x13ac1a7451f882e 0x12b415784070a56 0x86c05e434f87f2))) (q (q (w 0x98c18840bd8286 0xc461e6838084c7 0xf3612d829504b6 0x16fa013c0270da9) (w 0xfac29e8573020a 0xec2082c3e507e6 0x58c21a83d10a5a 0xb3c0c3813900aa)) (q (w 0xa6c1408293004e 0x14f408283cd04b6 0xfa401841398236 0x9ec15a85a70d16) (w 0x166c1e683010272 0x81a09cc62f020a 0x4e41f18281082e 0x1b52082c3cd020a))))))))) (q (q (q (q (q (q (q (q (w 0x96c1858105000a 0x41612d830a800b 0x4e600782e70625 0x2cc11e83110529) (w 0xcfc09c81170daa 0x96c0028105068e 0x2cc013829e8167 0x96c0028105067e)) (q (w 0x1405c86d4800b 0xc2c1778348804f 0x45c11e82a7052a 0x9c12d80050a2a) (w 0x4e4175803a804f 0x14289825b004e 0x2ce27e839c804f 0x9c15683110075))) (q (q (w 0x45c00285150a26 0x6ac119400584b6 0xda419b84e6804f 0xee1f685bf06a6) (w 0xea082c3ed0b7d 0xc842cd8381076a 0xc9419485a704b6 0x7941e4403b800a)) (q (w 0x122433980190532 0x148425284530ba6 0xe041da84090a5a 0x15fc26285bf0a3a) (w 0x4cc2ab80c90b6e 0x96c01d85730c5e 0xc942d383210b36 0x194a08bc0050652)))) (q (q (q (w 0x14e4265845309de 0x4cc2ab811705e2 0xec2b980c90c5e 0xca42d383210b36) (w 0x14e201dc005064a 0x15cc23484270a86 0x714321853d02e2 0x66c296843500aa)) (q (w 0x8cc1b681ab05ae 0x12742738351069a 0x18bc08d85f30306 0x169c2db857f0506) (w 0xc84194859b064a 0xa2a002c03b000a 0x77a01dc2f704e2 0x105c2ab4117826a))) (q (q (w 0x155427285568237 0x2dc07f411b8236 0x20401f413980da 0x2061618176807f) (w 0x19a2043c0870465 0x1aa0b1c2f5014a 0x3242e7406b887a 0x1bec1e482ae82e3)) (q (w 0x17402b858082ef 0x125c0d041878236 0x46a0cdc4bb05ca 0xe8401a4197832e) (w 0x304062841a806b 0x29c02586ee8183 0x3160b7811a8097 0x822099c1330235))))) (q (q (q (q (w 0x5be34a81a50d8a 0x1b5c24e83d70c89 0x5ac08d41a1845a 0x1a6c038862882d7) (w 0x1184111836b0072 0x716179854d00ee 0x1ec1fb80710d35 0x2c407e407b81ee)) (q (w 0x1dc08040fd81ca 0x81e15283be8203 0x882104c0070979 0x5242074221878e) (w 0x96e1d48524847b 0x8a2135c35104d5 0x42407c42298022 0x6ee0dd811a81f3))) (q (q (w 0x46a0dec1bd0235 0x70408d412f825e 0x18e031811a8383 0x46a02ec05d0235) (w 0x16c08d405780ae 0x4c6098811a80b7 0x46a0fbc1f70235 0x18408d414f829e)) (q (w 0x5460a8811a80c3 0x46a0fdc1fb0235 0x59408d416782ce 0x46e0b4811a82cb) (w 0x4ea08cc1590231 0x5640fe413b82b2 0x1960ac806482d3 0xb20acc15903fd)))) (q (q (q (w 0x4cc1c2402d814a 0x7f61f28580814b 0x12620aec6b502b9 0x147c00a84130d16) (w 0x136200ac1fd095e 0xc0c0fec2dd0776 0x16020ffc3c90546 0xacc11b4015802a)) (q (w 0x13bc1d986cd06da 0x27c05484cf09b6 0x1b2417a867107ea 0x43c357427b8192) (w 0x16c2087c06d0382 0x52140c5b707c6 0x26009800f0012 0x602007c2a9040d))) (q (q (w 0x1a4c0b081450042 0x9bc26a846704a2 0x4e259831f00a6 0x6d4009849f041d) (w 0x18402d80148027 0x16e20985a68043 0x52019c0c90065 0x41c07280e700fe)) (q (w 0x4cc0ee40618206 0xc74163831a80ff 0x5161ba8408820f 0x6c4270830303cd) (w 0x404e811282c3 0x9dc33580da8003 0x1f400440db818e 0x1c00680148227)))))) (q (q (q (q (q (w 0x97c01540078022 0x1bc0dd8092801b 0xa40ef40118212 0x83408b4029816e) (w 0x4dc02f800c8057 0x35c22e8110801b 0x10aa00ec01d0182 0x94a060c5d902aa)) (q (w 0x13242158409003e 0xb640c5401f8bb2 0xf2423b85e481af 0x16e2088c1e30ac6) (w 0x39400a411786a2 0x1c402b805d01f6 0x15e0e082ed068e 0x24202ec1330235))) (q (q (w 0x1c608482ed0226 0xba400440918382 0x3ee0e082ed00e2 0x182089c0e705a5) (w 0x1c036806f044a 0x129421a860a8237 0x3ee08480fa82ab 0x1aac06f85390082)) (q (w 0x153c04885388303 0x19840c040918406 0x105c2d041818d9e 0x1b9c33a820e8317) (w 0x3ce079822c8377 0x163429c86eb03d1 0xd1c19f800883cf 0xda4040836c83d3)))) (q (q (q (w 0x114c2ec84a309de 0x164a040c44b08a2 0xfac2df4207885e 0x94e1f98572844b) (w 0xa4e1f585bf0d06 0x15ca14ac08101bd 0x1c0bc42998d06 0x68e00381a282f3)) (q (w 0x692105c0070415 0x1c11141a5800e 0xa6e003868e8447 0x62214fc00706d5) (w 0x1c20f4189800e 0x3e600380f8854b 0x5ba13fc00704fd 0x1c030416f800e))) (q (q (w 0x18142fc8354800f 0xa9e217859480c3 0x3160b381570189 0x55e2be834f0b69) (w 0x1a02154c1bf053d 0xf9414942ad8102 0x39e07381788527 0x362163c69b06cd)) (q (w 0xa2c27842cf88f6 0xd442e582a307b2 0x39a16cc26f05f6 0x1a9c2c082d300f2) (w 0xba403e84610c6e 0x81403580f480f3 0x114422c804f06f2 0x121c377804b09ee))))) (q (q (q (q (w 0x71c0518055090a 0xf64191404f824a 0x11ec21680df09ce 0x15fc05183310186) (w 0xa4c2c6859b0b6e 0xa2c1bd81fe80ab 0xe6c0d780a7013a 0xd140e181810192)) (q (w 0x9bc17d868b0b7e 0x16dc149859b0b1a 0x14f421785930afe 0x1baa02ac5b300aa) (w 0x3ea035c04101f6 0x4142b940e7830e 0x166c2d3868b00aa 0x1a2c2cd40558526))) (q (q (w 0x20406e41818526 0x166c2bf85730192 0x32436141c78526 0x7fe149859b0ae6) (w 0x604169c3e90b7d 0x146202ac5a700aa 0x16dc1a785bf0d76 0x154149859b0b4e)) (q (w 0x1562d9857f0b1a 0xb4a0c0c0a30529 0x169c2cd805506a6 0xfc40ff42958526) (w 0x1562d38055052a 0x7fe02a81d50d59 0xa56343845901e9 0xbcc0e0809300ce)))) (q (q (q (w 0x37c29c8041021a 0x1542c681ff034e 0x1ab20d3c53d0146 0x166c2b980c9088e) (w 0x20a0ffc0550526 0x5ec22b4083844e 0xce425b80830536 0x164c1e482a30562)) (q (w 0x27405f80c70c7e 0x37c06e86850156 0x15408585b70afe 0xd641ab834b03fe) (w 0x20e0ea82930b36 0x4434a86a70535 0x104375810f05e6 0x7fc20a85bf0106))) (q (q (w 0x1540d3810b0696 0x109c19c80e6834f 0x37a073c0ab0b26 0x14c29e80a303aa) (w 0x14c041858d034e 0x15435681a70b1a 0x69e1f885b28107 0x185c2e985ed0b82)) (q (w 0x37c2b9844b0892 0x166c29e80a307b6 0x7fe04182930b1a 0x22404582c500e9) (w 0x12842f484430b0a 0x11d40ae81b30936 0xfe40778217043a 0x39c02b869a80eb))))))) (q (q (q (q (q (q (w 0x5b403380750a72 0x11041a1847502f6 0x2741e985930792 0x13c404c80ab014e) (w 0x984077821d042e 0x42c2c685b70afe 0x15cc1fc805503fe 0xa4c2cd80830972)) (q (w 0x1a9c0c3810e80af 0x15c3564067819e 0x4742f9405780aa 0xf241578647093a) (w 0x3bc27880a7013a 0x15fc03ac3f904c2 0xa4c2c6859b0b6e 0x15435680570106))) (q (q (w 0xed41e183d080af 0x14b429b84050b0a 0x3bc1e4864702aa 0x15fc29e80a3075e) (w 0x13402380830b6e 0x1bac0e0805505e6 0x166c2c6805700a6 0xa7a023c3f90526)) (q (w 0x44033804d86ba 0x12e42b9804701f6 0x10404182930b36 0x1bac179858d00a6) (w 0x154356805500ae 0xa8c0348294808f 0xd641ab80490c7e 0x15605181d501be)))) (q (q (q (w 0xb1c039807d0569 0x97402a8539021a 0x164c19286a104ae 0x10417780ad01b2) (w 0xd4c2d381d501be 0x28c2bf85b7008e 0x156149859b0a7a 0xdb404382b70981)) (q (w 0x1164275849d01ea 0xd440c08687085a 0x16fc37480a3069a 0x16dc2bf853d00aa) (w 0x11c14182930b36 0x42c0ad820680ab 0x166c1a985a705de 0xa4c02380550696))) (q (q (w 0x172c245846880af 0xa92033c0490842 0x14e408485430906 0x2fc06380c300ce) (w 0x109c04080df01b2 0x16dc2bf83db0ae6 0x164c1a282030696 0x15402b85bf085e)) (q (w 0x19e02382930b36 0x71a034c2df0545 0x1ce02b85bf07da 0x10e021828b00d1) (w 0x1c409281ab0351 0x10402185390122 0x16b4101806700e6 0x10bc2c98005068a))))) (q (q (q (q (w 0x16dc2bf834d06a2 0xa4c02380550b36 0x1ab202ac0570b7e 0x15602a85a700ae) (w 0x14f405180578922 0x10141e1852280cf 0x127429685850466 0x11fc30b84350bd2)) (q (w 0x164c00285ad0256 0xfe42bd821d015a 0xbbc2db857f0b7e 0x31c02380670b4e) (w 0x14f402a80a303a2 0x169c20a82930b36 0x7042a1406780ce 0x185c0a9406985e2))) (q (q (w 0x5740d9849d073e 0x12421083c908e6 0x244008804c8093 0x462008c53905de) (w 0x5640fa81c507e2 0x12429c86950022 0x2fc06384f10082 0x16dc2bf81d103a6)) (q (w 0xa4c2cd804705de 0x15c2d380670216 0x874109848d0ae6 0x16fc02a857b042e) (w 0x4402b86e88023 0xfe13e803e8023 0x12626281a70ae5 0x171431182db0085)))) (q (q (q (w 0x15fc02482370087 0x13e404e80a70b6e 0x166c2df83f90bba 0x142d680550526) (w 0x11c00880ab0b26 0xa8c160815c8093 0x124063863f0792 0x16dc2bf80690a72)) (q (w 0x177427c809d014e 0x142d6805507f2 0x15cc0338427008e 0xa4c2cd85bf098a) (w 0x12600880ab0b26 0x13741e4840104e1 0x85c024843b0c8e 0x111427c85dd043a))) (q (q (w 0x1542db857f07f2 0x142d6809d014e 0x11c00880ab0b26 0x126149859b0b7e) (w 0xae4085869b02b5 0x11c02485a705de 0x2ac2c9809900ce 0x15436140118022)) (q (w 0x1462023c2930b36 0xa4c2cd80470192 0x13e402140478022 0x4402386e88087) (w 0x11e319840c8023 0x137418183fd0bb5 0x12b4107404988de 0x12e091804a809b)))))) (q (q (q (q (q (w 0x37202ac0d30029 0xa2c18b40578322 0x5c40d7837b0c46 0x11ca033c1c30192) (w 0x27421082d903fa 0x6bc0ce81c9014e 0x1a60e180c907b6 0x8dc16f808100ad)) (q (w 0x11fa02bc6c904ee 0x4a40a483bd0166 0x10c426e84210a1a 0x1c61b881c30b96) (w 0x4a429684950195 0x70c1db83270812 0x20616e80e280e7 0x17f2041c30f0b69))) (q (q (w 0x4414980878d06 0x22600882930c3a 0x9bc03486c900cd 0x158c2da85bb0b52) (w 0xe442f540678192 0x1a60088089082e 0x130c311804305c5 0xafc039843100e2)) (q (w 0x7bc2d7800900ae 0xca400282190c42 0x14fc04c80a7013a 0x1b242c781c90dae) (w 0x3240338619059e 0x16a42da85bb0386 0x10bc03485950aea 0x105c20983e30ac6)))) (q (q (q (w 0x222021c0890022 0xf9c02140578d16 0xf8400840438022 0x1aec240406780d2) (w 0x224034801100ce 0x142d740718086 0x22e20980738b1e 0x22404580330901)) (q (w 0x10c008807100d2 0x104c153403380ce 0xce019801100d2 0x16c420581570085) (w 0xf8c0c5801107c6 0xd4c0c140678022 0x16ac20b81250b42 0xf8c033858b000a))) (q (q (w 0x19e04480110086 0xc7c15782b308dd 0x113c22884b50946 0xe94029866501ba) (w 0x1a61ac835704de 0x30c06384ad02ed 0x14c03a806903aa 0x1a6044804300ce)) (q (w 0x1a2038c5790021 0x443458071039e 0x151c00a40698112 0x2038c2f1052e) (w 0x6b411981770362 0x187c29684a5086a 0x602581d504e2 0x167a03ac0050b11))))) (q (q (q (q (w 0x222045c075082e 0x15e41d680430002 0x1a402b808b0746 0x6008804300ce) (w 0x15c00082e10021 0xf1413a80468003 0x10bc000404786b2 0x441f186130003)) (q (w 0x18fc04082a280af 0x9ac17d804b055a 0xe9402980010b76 0x22402b826f0086) (w 0x12c20980108097 0x12c1f685828097 0x11e2025c0010066 0x4402580578002))) (q (q (w 0x17bc13480708097 0x14ec28883bd084e 0x67c107803b0596 0x127422584e709fe) (w 0xdc402785a50a7e 0x163c03983290746 0xf8402185830b2a 0x4401980010096)) (q (w 0x600884130112 0x10bc00080570021 0x14ec0e081668003 0xe4c0cc4011827a) (w 0x88c08981788067 0xee03e82e908c2 0x1b411181010029 0x109c074800b00de)))) (q (q (q (w 0x8ec0ca829e8017 0x2e00581e906c6 0x11cc32383ff01dd 0x114c37981ad0142) (w 0xebc1b484ef094a 0x16dc1a9826108aa 0x2d40ee40438afe 0x1bac0e0805c8097)) (q (w 0x892027c0010082 0x1a0c3564057815e 0x15e2cd805700bb 0x18ec033c49309b9) (w 0x114c20c84ef0432 0x7bc03580dd0892 0x78c2b1853d0172 0x72418a832d0b6e))) (q (q (w 0x1634064837b0d92 0x19a034c0010b4e 0x51c02780dd0102 0x78c2b18399027a) (w 0xdec36481c90b6e 0x13e2c6826f0192 0x12942ec86b70295 0xdb410084ef09ce)) (q (w 0x6406c82890136 0x7240f1856301ba 0x18ec12d40678192 0x124c2ec84ef0812) (w 0x13c033844b08a6 0xfa42d9826f00d2 0x16dc0f1856306e6 0xdec36484c50b7e)))))))) (q (q (q (q (q (q (q (w 0x142c680570192 0x4025404f8b4e 0xed406481a08097 0x15c09986df0706) (w 0x57a027c001009e 0xbf40e581e5020e 0x78c2b184a70842 0xd040b040678192)) (q (w 0x11ac2ea843709d6 0x50406f801d08c6 0x50c1d2835b01e2 0x86c02981e30ac6) (w 0x3842d9401d8002 0x163402980570d76 0x16cc169804f000a 0x163402780570d76))) (q (q (w 0x62401c404f800a 0x5440fb816702d6 0x12c0e685810002 0x15cc09981f7032e) (w 0xa4201cc001009e 0x6e403c404b809e 0x1a3400582230076 0x2fc08480b90056)) (q (w 0x17440f383c30a7a 0x102c1a981150086 0x9bc1b28315074a 0x13c2b983f10b66) (w 0x163401c80530096 0x1462005c001000a 0x2e00585bf009e 0x42c1a18263000d)))) (q (q (q (w 0x98c353403b8002 0x3c111869b0076 0x15cc05c802b0686 0x400585a7009e) (w 0x10e07684b68077 0x10a009c3a50025 0x1a6c0868103030a 0xb942ec86508087)) (q (w 0x1994225835906ae 0x5e202bc0dd0ba2 0x192021c2230086 0x1f404982b50da6) (w 0x77c012819300ee 0x152c0218135037e 0x13c2b98005001e 0x3e000810d05e6))) (q (q (w 0xaec0cd8245063d 0x13f425a83c90c4a 0x113c10b84e10ba6 0xdfc27685e30892) (w 0x31c007809901be 0x14e402b80bf0186 0xc041b9803b0026 0xe94029857f0b6e)) (q (w 0x1634025826f0072 0x15cc1f885b3000a 0x1ab400585a7009e 0x2f2005c00b0b4e) (w 0xfe41d2801d0756 0x4e1f2800a801f 0x2e40ba83cf0189 0x7ec0ec81dd0706))))) (q (q (q (q (w 0x400583e30266 0x167400784a8803b 0xdcc00284130b0e 0x7400583e30b32) (w 0x772007c0130ace 0x1d400540138132 0x9435d818a804b 0x2c00e83d507c6)) (q (w 0x20a012c21b001e 0x7401280050826 0x9600583e3001e 0x191a01cc5d509c5) (w 0xa8c31f80ef023e 0xbec04085d108de 0x9bc029835300c2 0x158c23883f9074a))) (q (q (w 0x12041f1856d0ade 0x7400780050aca 0x2a002c00b004a 0x108a002c00507ce) (w 0x176c116849b07ae 0x3e00083c08017 0xfc01e83cb05a9 0x34400a827f0012)) (q (w 0x137c12f8021065e 0x16dc18a80a50a06 0x4cc12c834b0b7e 0xc2435a40098002) (w 0x11bc15185e10606 0xbd41a6802f0ce2 0x11a4004859b0192 0xdb416182d70b6e)))) (q (q (q (w 0x163400283690b26 0x4240b740098d06 0x14e42a7801d8002 0x1a0c2df858d0012) (w 0x61a004c36d05ae 0x14e400e81090452 0xb5c1a580090a82 0x1a0c2df836d06d2)) (q (w 0xdcc00f40098002 0x30200fc0050b26 0x1b2c00f83870a16 0x139c25284530bb2) (w 0x164c1b9800909de 0x72426e4009800a 0xd3401784930432 0x158c2cd80c90bce))) (q (q (w 0x83a00fc5730b6e 0xc5426f83330c1a 0x16dc2b18469003e 0x7e1b683690586) (w 0x69408482290a85 0xb5c1a5801f0a72 0x1a0c2df836d06d2 0x42b985630012)) (q (w 0x1524365808c803f 0x114c2ec86730222 0x13bc273801b094a 0xdc08d808e8037) (w 0x143c00a40218212 0x7408482290042 0x16342a08539034a 0xda400f82d70696)))))) (q (q (q (q (q (w 0x1a0c2df801b06da 0x5a42db80050b26 0x42b985630012 0x761f5859a8013) (w 0x16fc002859302c6 0x15cc004853d0d06 0x1434186268013 0xbd40098670803f)) (q (w 0xf94341859d0192 0x7c09981fb0826 0x9ec30840138002 0x1a0c1f185bb0b6a) (w 0x4e209801f0026 0x104c1f283350ae9 0x242b180130012 0x14bc06b844a8013))) (q (q (w 0x4006401381be 0x16402f8014801b 0xeac1868544803f 0x860a180c904f6) (w 0x772012c0010419 0x40ed40378002 0xf600081de8077 0x2e201fc00103c1)) (q (w 0x405a40438002 0x13e00080ba8097 0x68a02bc001026d 0x427d40598002) (w 0x186000850080bf 0x8a001c0010005 0x410540238002 0x1a6000850880cb)))) (q (q (q (w 0x25a035c0010a1d 0x40ec406d8002 0x1c6000851280df 0x2c2039c0010a2d) (w 0x407c40758002 0x1e600080b680ef 0x7ea040c0010271 0x409840898002)) (q (w 0x23600080fc8117 0x4ba047c00103ed 0x403f40918002 0xae000802a80ff) (w 0x1ab2000c0010051 0x1a0c2d440298dba 0x242d380090826 0x24c20b805c8127))) (q (q (w 0x24e03c801480bb 0x1742b484170ae5 0x182412840098012 0x189202ec4290c7e) (w 0x17415184070c92 0x36c0f582490482 0x14c17a83f9008e 0x25e1f9800880bb)) (q (w 0x2400283e70b25 0x169c20881048137 0x23c03f80990b36 0x25c00483e70012) (w 0xa42cd409d8136 0x24047807f0132 0x105c04d8097013a 0x142c94029813a))))) (q (q (q (q (w 0x16fc1f68008800b 0x26401586bc80ff 0x25e04b859a8137 0x25a04ec3e70011) (w 0x169a04bc00907ce 0x1a050c0970d16 0x1a6c00340a38216 0x7cc038851b001e)) (q (w 0x1e085800903e2 0x1d429c81bf0a85 0x88c04d802b07de 0x3e01480090426) (w 0x14e41da864b041d 0x97c03c800d0712 0x1894146400d80ae 0x114c2e984b304e2))) (q (q (w 0x101c29685210a4e 0x14c137805d013e 0xfe417a80470052 0x28c28d869a8057) (w 0x1ac03486a7008f 0x16341778007001e 0xfc42d9857f0056 0x2840fc85b70012)) (q (w 0xae002809705ea 0x11a006c00d0051 0x34353800700d2 0xe942c682ef001e) (w 0x2842d981f90056 0xa400483f107f2 0x1fc04b800505ea 0x13c00a4005813a)))) (q (q (q (w 0x22c01b40078096 0xb2006c04f0013 0x128c2ff844d09d6 0xfa007c49d093e) (w 0x1cc00a804f0116 0xae03a80928053 0xb61bb82ab0c75 0x99a01bc3e5015d)) (q (w 0x70417882d105da 0xdc043403f8212 0x140114037815e 0x12e00285ac808f) (w 0x13e047814f0dc9 0x15e047815104f1 0x7b202ec68b006d 0x17542f484190066))) (q (q (w 0x84410d80370192 0xfe402e83e30b42 0xcc1f385688067 0x19a019c05d0b4e) (w 0x6606486730032 0xde002846d0065 0x1942138055009d 0x105c0194055801a)) (q (w 0x100c30d803480bb 0x1a0c20b8252806b 0x1742cd40658066 0xb34359405d80ca) (w 0x17542f4841903da 0x19e047829880cb 0x10640f683930d65 0x6da034c5d50bd2))))))) (q (q (q (q (q (q (w 0x11bc115847d02ba 0x148426386b1049a 0xdc11080690936 0xbd41fc821b0192) (w 0x17425c835706b2 0xe3c1c682fe80d7 0x133424a84d680e3 0x1c40cc821f0a6e)) (q (w 0x1a429086b1057a 0xfe410d80c906e2 0x17425c82f5006e 0x17c075806c80d3) (w 0x340148007002a 0x2640798164800f 0x88c0308091037a 0x1c0a880570426))) (q (q (w 0x15cc00680550d4e 0x1aa003c0670d06 0x123c2bb400d80d2 0x8ac0ae81b701aa) (w 0x86c02e80c907f2 0xaf4358846f08fa 0x16cc032849b0a42 0x12e41ac8357001a)) (q (w 0x16dc01b80c90436 0x1c2c983f90afe 0xac01d400d80ba 0x24353401580ae) (w 0x540158059009e 0x94037400980ae 0x15cc00482230122 0x164c17a81f9001a)))) (q (q (q (w 0x1e02e8067000e 0x401e818f0275 0x6002804301fe 0x18da004c35f058d) (w 0x14b435384a5004e 0xad430f807d030a 0x13429c810d0012 0xbbc19282a10426)) (q (w 0x2614c8033000e 0x36090862d0de5 0x1ae436c82710005 0x6ec24f8467089a) (w 0xe1d381b5041e 0xc29c82f300f5 0xd0c0008059044e 0xc042bf853d0216))) (q (q (w 0x107432e814c8003 0x113c093824b09e6 0x98410284210896 0x117c02983a7075e) (w 0x37406182048007 0xedc121836f0896 0x85c2398003099a 0x10ec00082a1043a)) (q (w 0x16341d3805307f2 0x1c02e80370012 0xcc0f1857f0b6e 0xb2411a40018532) (w 0x174c2f484ab0b92 0x31c24d849d0852 0xe2c11880a9013e 0xfe417a81b507de))))) (q (q (q (q (w 0x1a9c15485428007 0x3da004c081011a 0x1a9a00ac059044e 0x88c14f833b0412) (w 0x2419e807d08c2 0x14e4222834b002a 0x42c2bf85b70006 0xcc17782f503f2)) (q (w 0x5614280dc8013 0xf2412783070cad 0xbd406380c308ee 0x17c40228476804b) (w 0x9c423b4015802a 0x133425586710896 0x85c3238025002a 0xfe421d82f5043a))) (q (q (w 0x25200ac03700ba 0xe9c029830505ca 0x241ac83570b1a 0xfe400a8003088a) (w 0xa64000859305ea 0xd9400385b70afe 0x105c02e80370066 0x742df40018066)) (q (w 0x85411640038002 0x5c161843e800f 0xdb41b4817f010a 0x112c273823301be) (w 0x16dc264845b001e 0x262c9853d0d7a 0x3e1a8827509a1 0x12942ec84eb08c9)))) (q (q (q (w 0x4b428384ff0a0a 0x1344007834d005a 0x413783a106e2 0x17640a2842a802b) (w 0x9dc11e831d09a6 0x5e17a8371019a 0x761a882db0dc5 0x13741dc85cd0d69)) (q (w 0xbc10c801d05be 0xee426c401d8192 0x1092012c0490982 0x13d4119837d02fa) (w 0xacc2968527094a 0x941db84d90812 0x72400e84e90432 0x3241b8800f0d92))) (q (q (w 0x12c2b186e9001f 0xc2b985bf0b6e 0x10e200ec0010506 0x2a4364801705be) (w 0xd440648671013e 0x1ab200bc2f507be 0x8e2013c5a70002 0x9a014c00100a2)) (q (w 0xc00e858d002a 0x408285630096 0xc16985b28007 0x3c2d440038002) (w 0x16d42dd8563082e 0x16742d7857507c6 0x14000800307ca 0xe640148010801f)))))) (q (q (q (q (q (w 0x32400783a104de 0x158c04483e50b3a 0x16bc00183e30b6a 0x1400080310aea) (w 0xfa007c0030826 0x5c29f853b00c6 0x158c1f2859d02c6 0x16bc2dd800f0602)) (q (w 0x15d400183e30b6a 0x4a008c001000a 0xd414383b90866 0xfec1398395072e) (w 0x67c28882a3077a 0x13fc003838706da 0x10ac24e844b09ce 0x163c1d0826d06c2))) (q (q (w 0x16bc1b88011097e 0xf8c2ba85bb0b6a 0x400785630006 0x1e0018413000a) (w 0x104c007c0010d21 0xa003c003000e 0x16fa001c00707ce 0x104c2c940078002)) (q (w 0x86409f800a8023 0x45c26e400b8006 0x152420383fb0027 0x9542ec84eb076e) (w 0x83c0da849d0946 0x165200bc00305f2 0x6d414740118022 0x18ac01c401d8006)))) (q (q (q (w 0x112410c821502e6 0x10406e8141001a 0x7429d82f1053a 0x50c1ee826904ea) (w 0xf8c19485b50746 0x16ec01180c90b7e 0xc000858f0b5e 0xc642ba401d800a)) (q (w 0x16fa00ec001003a 0x3e000801d001e 0x4a00ec0470005 0x724234822f0d6a) (w 0x114425180c90d92 0x62009c45309de 0x148424a84530ba6 0x941db84090a5a))) (q (q (w 0x1b0c00b847306a2 0x724364800b05f2 0x104c2d685b70ac6 0xc007801d0192) (w 0x3c2098573000a 0x3a00bc00f00b6 0x3a00bc01707da 0x40088017082a)) (q (w 0x4637a8002801f 0xa0c01182650105 0xc00085750b52 0x418c4017800a) (w 0x137200bc00f002e 0x13bc090863b0022 0x114c1d3841d0946 0xa042d5844f08a2))))) (q (q (q (q (w 0x1a040c681c90d92 0x8c02980c90d76 0x75a008c0050006 0x9ac340804908a6) (w 0x324006800b0d92 0x16dc2d68573074e 0xc011856300a6 0x542b6400b800a)) (q (w 0x2c1f180110ad6 0xc00285630046 0x168435d85968017 0x15a42d383e307ca) (w 0xfb4001800f0016 0x105c2df400b802e 0x2c20a80010016 0x8c00985e68017))) (q (q (w 0x169a006c0050006 0x3e00180050046 0x12c2008c3010015 0x3941d986cd003e) (w 0x1dc16b84cf09b6 0x26429c836d07ea 0x3400d832b0696 0x32400483df0ce2)) (q (w 0x1634007831505ea 0x169c2d6857f0b6e 0xc00580070ae6 0x133a004c0050022) (w 0x91c00783b307ea 0x15fc2db85730012 0x1400580030b5a 0x1c20a800707da)))) (w 0xf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,127),(1,40),(2,229),(3,248),(5,84),(16,257522661590274384081174585385),(287,139654687866934),(329,215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2752651,get4 s2752651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2752651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (w 0x16bc1d185830041 0x167400383e30b6a 0x2c00180010526 0x1c2d4823f000a) (w 0x600384130002 0x8417000d 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h16 h28 h30 h32 h44 h46 h58 h59 h62 h64 h79 h116 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752651 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1461 21),(R u57 Z3124 57),(R u1 Z9 1)⟩,⟨(R u79 Z344 79),Z1817,Z3564,(R u79 Z344 79)⟩,⟨(R u79 Z771 79),Z2117,Z3787,(R u79 Z771 79)⟩,⟨(R u21 Z1080 21),(R (R (R Z2588 u113 113) u116 116) u122 122),(R Z4098 u60 60),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1571,Z3321,(R u1 Z45 1)⟩,⟨(R u12 Z470 12),(R u37 Z1875 37),Z3617,(R u12 Z470 12)⟩,⟨Z896,Z2251,Z3873,Z896⟩,⟨(R u21 Z1142 21),Z2650,Z4134,(R u21 Z1142 21)⟩⟩,⟨⟨Z141,Z1723,Z3384,Z141⟩,⟨(R u12 Z515 12),(R u37 Z1959 37),Z3689,(R u12 Z515 12)⟩,⟨Z944,Z2366,Z3985,Z944⟩,⟨(R u120 Z1227 120),(R u120 Z2792 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨Z183,Z1755,Z3505,Z183⟩,⟨(R (R Z639 u5 5) u15 15),Z2029,Z3755,(R (R Z639 u5 5) u15 15)⟩,⟨(R Z1015 u28 28),(R u79 Z2424 79),Z4049,(R Z1015 u28 28)⟩,⟨(R Z1340 u122 122),(R u123 (R u121 Z3026 121) 123),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1496 u89 89) u125 125),(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64),(R u65 Z23 65)⟩,⟨(R Z374 u16 16),Z1837,Z3570,(R Z374 u16 16)⟩,⟨(R u79 Z805 79),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3816,(R u79 Z805 79)⟩,⟨(R u85 Z1104 85),(R (R Z2593 u116 116) u122 122),Z4105,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u79 Z1599 79),Z3327,(R u65 Z67 65)⟩,⟨(R u12 Z474 12),(R u101 Z1891 101),Z3632,(R u12 Z474 12)⟩,⟨Z901,Z2263,Z3877,Z901⟩,⟨Z1180,(R u37 (R u21 Z2710 21) 37),Z4140,Z1180⟩⟩,⟨⟨(R u12 Z152 12),Z1727,Z3432,(R u12 Z152 12)⟩,⟨(R u12 Z522 12),(R u37 Z1970 37),Z3708,(R u12 Z522 12)⟩,⟨Z956,(R Z2379 u126 126),Z4008,Z956⟩,⟨(R u57 Z1248 57),(R Z2830 u56 56),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z262,Z1765,Z3512,Z262⟩,⟨(R u79 Z648 79),(R u120 Z2047 120),Z3760,(R u79 Z648 79)⟩,⟨(R Z1038 u116 116),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z4056,(R Z1038 u116 116)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u123 (R u121 Z3036 121) 123),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1550 u96 96) u126 126),(R (R Z3234 u59 59) u64 64),(R u65 Z31 65)⟩,⟨Z404,(R Z1844 u44 44),Z3577,Z404⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2168 u105 105) u122 122),Z3825,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1109 85),Z2604,Z4115,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3334,(R u1 Z92 1)⟩,⟨Z491,Z1905,Z3653,Z491⟩,⟨Z923,(R u37 Z2287 37),Z3881,Z923⟩,⟨(R u32 Z1193 32),(R u101 (R u85 Z2736 85) 101),Z4148,(R u32 Z1193 32)⟩⟩,⟨⟨(R u12 Z159 12),Z1734,Z3437,(R u12 Z159 12)⟩,⟨(R u79 Z551 79),(R u101 Z1997 101),Z3716,(R u79 Z551 79)⟩,⟨Z970,Z2387,Z4016,Z970⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u120 (R Z2908 u116 116) 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z288,Z1774,Z3519,Z288⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R u120 Z2056 120),Z3775,(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u21 Z1052 21),(R u57 Z2490 57),Z4060,(R u21 Z1052 21)⟩,⟨(R u123 Z1374 123),(R u123 (R u121 Z3040 121) 123),(R u123 Z1374 123),(R u123 Z1374 123)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1558 32),(R u128 (R (R Z3313 u96 96) u126 126) 128),(R u1 Z37 1)⟩,⟨Z459,(R Z1867 u116 116),Z3613,Z459⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2191 u44 44) u59 59),Z3854,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1130 21),(R Z2618 u59 59),Z4126,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 (R u1 Z1677 1) 37),Z3351,(R u65 Z117 65)⟩,⟨Z504,(R u37 Z1911 37),Z3663,Z504⟩,⟨Z930,(R (R Z2325 u105 105) u125 125),(R Z3915 u60 60),Z930⟩,⟨(R u120 Z1218 120),(R u62 Z2771 62),(R Z4157 u60 60),(R u120 Z1218 120)⟩⟩,⟨⟨Z174,Z1750,Z3456,Z174⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z2016,Z3722,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z989,Z2399,Z4033,Z989⟩,⟨(R (R Z1336 u89 89) u122 122),(R u57 Z2926 57),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨Z332,Z1788,Z3545,Z332⟩,⟨Z718,(R u57 Z2074 57),Z3782,Z718⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2563 u58 58),Z4085,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1429,(R u62 (R u57 Z3106 57) 62),Z1429,Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1470 u30 30),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R (R u1 Z18 1) u5 5)⟩,⟨(R u79 Z346 79),Z1818,Z3566,(R u79 Z346 79)⟩,⟨(R u79 Z773 79),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3789,(R u79 Z773 79)⟩,⟨(R u21 Z1083 21),(R (R (R Z2589 u113 113) u116 116) u122 122),Z4101,(R u21 Z1083 21)⟩⟩,⟨⟨Z61,(R u79 Z1591 79),Z3322,Z61⟩,⟨(R u12 Z471 12),(R u37 (R Z1888 u5 5) 37),Z3618,(R u12 Z471 12)⟩,⟨Z897,Z2252,Z3874,Z897⟩,⟨(R u21 Z1143 21),Z2651,Z4135,(R u21 Z1143 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1724,Z3395,(R u12 Z146 12)⟩,⟨(R u12 Z516 12),(R u37 Z1960 37),Z3690,(R u12 Z516 12)⟩,⟨Z945,Z2368,Z3992,Z945⟩,⟨(R u57 Z1239 57),Z2806,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z186,Z1758,Z3508,Z186⟩,⟨(R (R Z644 u5 5) u15 15),(R Z2034 u56 56),Z3756,(R (R Z644 u5 5) u15 15)⟩,⟨Z1027,Z2429,Z4051,Z1027⟩,⟨Z1341,(R u123 (R u121 Z3027 121) 123),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1532,Z3211,(R u65 Z25 65)⟩,⟨(R Z379 u16 16),(R Z1839 u44 44),Z3572,(R Z379 u16 16)⟩,⟨(R u79 Z807 79),(R (R Z2164 u105 105) u122 122),Z3817,(R u79 Z807 79)⟩,⟨(R u85 Z1105 85),Z2594,Z4107,(R u85 Z1105 85)⟩⟩,⟨⟨Z87,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z3328,Z87⟩,⟨(R u12 Z475 12),(R u101 Z1895 101),Z3635,(R u12 Z475 12)⟩,⟨Z903,(R Z2272 u76 76),Z3878,Z903⟩,⟨Z1182,(R u37 (R u21 Z2716 21) 37),Z4141,Z1182⟩⟩,⟨⟨(R u12 Z155 12),Z1728,Z3433,(R u12 Z155 12)⟩,⟨Z528,(R u37 Z1972 37),Z3710,Z528⟩,⟨Z959,Z2382,(R Z4011 u60 60),Z959⟩,⟨(R u57 Z1251 57),(R u120 Z2840 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R Z270 u5 5),Z1770,Z3514,(R Z270 u5 5)⟩,⟨(R u79 Z656 79),(R u120 Z2049 120),Z3762,(R u79 Z656 79)⟩,⟨(R Z1039 u116 116),(R (R (R Z2460 u16 16) u44 44) u64 64),Z4057,(R Z1039 u116 116)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u123 (R u121 Z3037 121) 123),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1553,(R u128 (R u120 Z3295 120) 128),(R u65 Z32 65)⟩,⟨Z405,Z1851,Z3578,Z405⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2169 u122 122),Z3830,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1110 85),Z2613,(R Z4121 u60 60),(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z3337,(R u1 Z102 1)⟩,⟨Z492,(R u37 Z1906 37),Z3654,Z492⟩,⟨Z924,(R u37 Z2290 37),Z3882,Z924⟩,⟨(R u32 Z1196 32),(R u101 (R u85 Z2742 85) 101),(R Z4151 u60 60),(R u32 Z1196 32)⟩⟩,⟨⟨(R u12 Z161 12),Z1735,Z3439,(R u12 Z161 12)⟩,⟨(R u79 Z555 79),(R u101 Z1999 101),Z3718,(R u79 Z555 79)⟩,⟨Z979,Z2388,Z4024,Z979⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z2923 57),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R Z298 u69 69),Z1775,Z3521,(R Z298 u69 69)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R u120 Z2057 120),Z3776,(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2541,(R Z4062 u60 60),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u123 Z1377 123),(R u123 (R u121 Z3041 121) 123),(R u123 Z1377 123),(R u123 Z1377 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1560 32),Z3317,(R u1 Z39 1)⟩,⟨(R u12 Z460 12),(R Z1868 u116 116),Z3614,(R u12 Z460 12)⟩,⟨Z883,(R (R Z2193 u44 44) u59 59),Z3861,Z883⟩,⟨(R u21 Z1131 21),(R Z2619 u59 59),(R Z4130 u60 60),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 (R u65 Z1692 65) 101),Z3352,(R u65 Z118 65)⟩,⟨Z505,(R u37 Z1915 37),Z3665,Z505⟩,⟨Z932,Z2356,Z3917,Z932⟩,⟨Z1220,(R u62 Z2773 62),Z4160,Z1220⟩⟩,⟨⟨Z177,Z1752,Z3458,Z177⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z2020,Z3724,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R Z1011 u28 28),(R Z2408 u15 15),Z4040,(R Z1011 u28 28)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u57 Z2927 57),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u79 Z334 79),Z1797,Z3546,(R u79 Z334 79)⟩,⟨Z719,(R u57 Z2076 57),Z3783,Z719⟩,⟨Z1076,(R Z2565 u58 58),Z4086,Z1076⟩,⟨Z1435,(R u62 (R u57 Z3111 57) 62),Z1435,Z1435⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1475 85),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),(R u65 Z19 65)⟩,⟨Z365,Z1822,Z3568,Z365⟩,⟨(R u79 Z774 79),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3791,(R u79 Z774 79)⟩,⟨(R u21 Z1086 21),(R (R (R Z2591 u113 113) u116 116) u122 122),Z4102,(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z62 65),(R u79 Z1595 79),Z3323,(R u65 Z62 65)⟩,⟨(R u12 Z472 12),(R u101 Z1889 101),Z3619,(R u12 Z472 12)⟩,⟨Z898,Z2260,Z3875,Z898⟩,⟨(R u21 Z1144 21),Z2657,Z4136,(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1725,Z3417,(R u12 Z149 12)⟩,⟨(R u12 Z520 12),(R u37 Z1961 37),Z3696,(R u12 Z520 12)⟩,⟨Z946,Z2370,Z3998,Z946⟩,⟨(R u57 Z1242 57),Z2823,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R Z191 u76 76),Z1761,Z3509,(R Z191 u76 76)⟩,⟨(R u79 Z645 79),(R Z2035 u56 56),Z3758,(R u79 Z645 79)⟩,⟨Z1036,Z2435,Z4053,Z1036⟩,⟨Z1358,(R u123 (R u121 Z3028 121) 123),Z1358,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1543,(R (R Z3232 u59 59) u64 64),(R u65 Z26 65)⟩,⟨Z401,(R Z1842 u44 44),Z3574,Z401⟩,⟨(R u79 Z812 79),(R (R Z2166 u105 105) u122 122),Z3820,(R u79 Z812 79)⟩,⟨(R u85 Z1107 85),Z2600,(R Z4111 u60 60),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z3331,(R u1 Z90 1)⟩,⟨Z478,(R u101 Z1898 101),Z3639,Z478⟩,⟨Z908,(R Z2274 u76 76),Z3879,Z908⟩,⟨(R u32 Z1187 32),(R u37 (R u21 Z2719 21) 37),(R Z4145 u60 60),(R u32 Z1187 32)⟩⟩,⟨⟨(R u12 Z156 12),Z1729,Z3434,(R u12 Z156 12)⟩,⟨Z532,(R u101 Z1985 101),Z3713,Z532⟩,⟨Z962,Z2383,(R Z4012 u60 60),Z962⟩,⟨Z1288,(R u128 (R u120 Z2899 120) 128),Z1288,Z1288⟩⟩,⟨⟨Z284,Z1771,Z3515,Z284⟩,⟨(R u79 Z660 79),(R u120 Z2053 120),Z3763,(R u79 Z660 79)⟩,⟨(R Z1040 u116 116),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z4058,(R Z1040 u116 116)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u123 (R u121 Z3038 121) 123),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1554 32),(R u128 (R u120 Z3298 120) 128),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z408 1),(R Z1865 u116 116),Z3579,(R u1 Z408 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2170,Z3835,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1111 85),(R Z2615 u59 59),Z4123,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1666 1) 37),Z3339,(R u1 Z103 1)⟩,⟨Z495,(R u37 Z1908 37),Z3656,Z495⟩,⟨Z927,(R u37 Z2291 37),Z3883,Z927⟩,⟨(R u32 Z1199 32),Z2753,Z4153,(R u32 Z1199 32)⟩⟩,⟨⟨Z164,Z1737,Z3447,Z164⟩,⟨(R u79 Z556 79),Z2009,Z3719,(R u79 Z556 79)⟩,⟨Z985,Z2390,Z4025,Z985⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2924 57),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1782,Z3524,(R (R Z326 u5 5) u15 15)⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R u57 Z2067 57),Z3778,(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u85 Z1060 85),Z2553,Z4064,(R u85 Z1060 85)⟩,⟨(R Z1388 u89 89),(R u128 (R u123 Z3084 123) 128),(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1562 32),Z3318,(R u1 Z43 1)⟩,⟨(R u12 Z462 12),(R Z1869 u116 116),Z3615,(R u12 Z462 12)⟩,⟨Z894,(R (R Z2194 u44 44) u59 59),Z3866,Z894⟩,⟨(R u21 Z1133 21),(R Z2620 u59 59),Z4132,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 (R u65 Z1698 65) 101),Z3375,(R u65 Z126 65)⟩,⟨(R Z506 u76 76),(R u101 Z1936 101),Z3668,(R Z506 u76 76)⟩,⟨Z936,Z2359,(R Z3958 u60 60),Z936⟩,⟨(R u120 Z1221 120),(R Z2776 u56 56),Z4161,(R u120 Z1221 120)⟩⟩,⟨⟨Z179,Z1753,Z3488,Z179⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z2022,Z3735,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1013 u28 28),(R u79 Z2412 79),Z4041,(R Z1013 u28 28)⟩,⟨(R (R Z1338 u89 89) u122 122),(R u57 Z2928 57),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R u79 Z335 79),Z1798,Z3550,(R u79 Z335 79)⟩,⟨Z720,(R u57 Z2080 57),Z3784,Z720⟩,⟨(R u21 Z1077 21),(R Z2566 u58 58),Z4089,(R u21 Z1077 21)⟩,⟨(R (R Z1445 u76 76) u96 96),(R u62 (R u57 Z3112 57) 62),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1481 85),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64),(R u65 Z22 65)⟩,⟨Z372,Z1825,Z3569,Z372⟩,⟨(R u79 Z775 79),(R (R Z2141 u44 44) u58 58),Z3792,(R u79 Z775 79)⟩,⟨(R u85 Z1103 85),(R (R Z2592 u113 113) u122 122),Z4104,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u79 Z1596 79),Z3325,(R u65 Z63 65)⟩,⟨(R u12 Z473 12),(R u101 Z1890 101),Z3620,(R u12 Z473 12)⟩,⟨Z899,Z2261,Z3876,Z899⟩,⟨(R u85 Z1157 85),Z2663,(R Z4138 u60 60),(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z150 12),Z1726,Z3418,(R u12 Z150 12)⟩,⟨(R u12 Z521 12),(R u37 Z1969 37),Z3707,(R u12 Z521 12)⟩,⟨Z954,Z2373,Z4000,Z954⟩,⟨(R u57 Z1245 57),Z2824,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z247,Z1763,Z3510,Z247⟩,⟨(R u79 Z647 79),(R u120 Z2043 120),Z3759,(R u79 Z647 79)⟩,⟨(R Z1037 u116 116),(R (R (R Z2456 u44 44) u46 46) u64 64),Z4055,(R Z1037 u116 116)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u123 (R u121 Z3029 121) 123),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1548 u96 96) u126 126),(R (R Z3233 u59 59) u64 64),(R u65 Z27 65)⟩,⟨Z403,(R Z1843 u44 44),Z3575,Z403⟩,⟨Z818,(R (R Z2167 u105 105) u122 122),Z3823,Z818⟩,⟨(R u85 Z1108 85),Z2601,Z4113,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z3333,(R u1 Z91 1)⟩,⟨Z484,(R u101 (R Z1904 u69 69) 101),Z3645,Z484⟩,⟨Z920,Z2276,Z3880,Z920⟩,⟨(R u32 Z1190 32),(R u37 (R u21 Z2720 21) 37),Z4147,(R u32 Z1190 32)⟩⟩,⟨⟨(R u12 Z158 12),Z1732,Z3436,(R u12 Z158 12)⟩,⟨(R u79 Z550 79),(R u101 Z1996 101),Z3715,(R u79 Z550 79)⟩,⟨Z967,Z2385,Z4015,Z967⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u128 (R u120 Z2900 120) 128),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z287,Z1773,Z3517,Z287⟩,⟨Z671,(R u120 Z2054 120),Z3764,Z671⟩,⟨(R Z1041 u116 116),Z2483,Z4059,(R Z1041 u116 116)⟩,⟨(R Z1367 u59 59),(R u123 (R u121 Z3039 121) 123),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1557 32),(R u128 (R u120 Z3307 120) 128),(R u1 Z36 1)⟩,⟨(R (R Z455 u89 89) u105 105),Z1866,Z3596,(R (R Z455 u89 89) u105 105)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2188,Z3841,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1112 85),(R Z2616 u59 59),Z4124,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u37 (R u1 Z1672 1) 37),Z3341,(R u65 Z116 65)⟩,⟨Z502,(R u37 Z1909 37),Z3661,Z502⟩,⟨Z929,(R Z2299 u46 46),Z3886,Z929⟩,⟨(R Z1205 u56 56),(R u62 Z2770 62),(R Z4156 u60 60),(R Z1205 u56 56)⟩⟩,⟨⟨Z173,Z1749,Z3452,Z173⟩,⟨(R u12 Z567 12),Z2011,Z3721,(R u12 Z567 12)⟩,⟨Z988,Z2394,(R Z4031 u60 60),Z988⟩,⟨Z1331,(R u57 Z2925 57),Z1331,Z1331⟩⟩,⟨⟨(R u79 Z331 79),Z1785,Z3525,(R u79 Z331 79)⟩,⟨Z705,(R u57 Z2070 57),Z3780,Z705⟩,⟨(R u85 Z1066 85),(R Z2562 u58 58),Z4084,(R u85 Z1066 85)⟩,⟨Z1422,(R u128 (R u123 Z3085 123) 128),Z1422,Z1422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1566,Z3319,(R u1 Z44 1)⟩,⟨(R u12 Z463 12),(R Z1870 u116 116),Z3616,(R u12 Z463 12)⟩,⟨Z895,(R (R Z2195 u44 44) u59 59),Z3868,Z895⟩,⟨(R u21 Z1140 21),(R (R Z2643 u113 113) u116 116),Z4133,(R u21 Z1140 21)⟩⟩,⟨⟨Z139,Z1712,Z3380,Z139⟩,⟨Z512,Z1958,Z3670,Z512⟩,⟨Z941,Z2362,Z3960,Z941⟩,⟨(R u120 Z1224 120),(R u120 Z2791 120),(R Z4166 u60 60),(R u120 Z1224 120)⟩⟩,⟨⟨Z180,Z1754,Z3501,Z180⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z2026,Z3752,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1014 u28 28),(R u79 Z2417 79),(R Z4047 u60 60),(R Z1014 u28 28)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u79 Z343 79),Z1800,Z3563,(R u79 Z343 79)⟩,⟨Z723,(R u57 Z2083 57),Z3786,Z723⟩,⟨(R u21 Z1079 21),(R Z2567 u58 58),(R Z4097 u60 60),(R u21 Z1079 21)⟩,⟨(R (R Z1446 u76 76) u96 96),(R u57 Z3118 57),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
