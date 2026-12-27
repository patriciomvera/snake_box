import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2678221 : Store4 := (node (node (node (node (node (lf 57349) (lf 846776247694688404) (lf 1876069) (lf 57349)) (node (lf 7674638256168252833928) (lf 1153027620096835744) (lf 2056371) (lf 7674638256168252833928)) (node (lf 123708011454609) (lf 7315497029) (lf 3162407) (lf 123708011454609)) (node (lf 7315234853) (lf 52232641372183) (lf 126455112319016) (lf 7315234853))) (node (node (lf 10000375941) (lf 4094124083) (lf 61029808136231) (lf 10000375941)) (node (lf 117110136283283) (lf 117111478853765) (lf 17181909224) (lf 117110136283283)) (node (lf 99517413499013) (lf 7449747535) (lf 3227973) (lf 99517413499013)) (node (lf 4228243495) (lf 4501428942933745877018) (lf 125356540198966) (lf 4228243495))) (node (node (lf 13356032135) (lf 12953559221) (lf 128108608430249) (lf 13356032135)) (node (lf 1269787) (lf 12027736546106405347334) (lf 8188182622) (lf 1269787)) (node (lf 100617059377319) (lf 123709085573321) (lf 3342673) (lf 100617059377319)) (node (lf 35737416572945) (lf 14832804045) (lf 126457259802696) (lf 35737416572945))) (node (node (lf 112711552868493) (lf 12953575599) (lf 1648378493358686254) (lf 112711552868493)) (node (lf 122058542678158) (lf 43985364615176) (lf 3326211) (lf 122058542678158)) (node (lf 26391030841352) (lf 14698602707) (lf 98965710602256) (lf 26391030841352)) (node (lf 11289668611578937106450) (lf 1843297) (lf 126459138850916) (lf 11289668611578937106450)))) (node (node (node (lf 1106053) (lf 34638307581975) (lf 55531914428452) (lf 1106053)) (node (lf 3025491222364862709779) (lf 55531042054213) (lf 1126035161941164210) (lf 3025491222364862709779)) (node (lf 29139809902597) (lf 14832771277) (lf 3326247) (lf 29139809902597)) (node (lf 11879686285) (lf 51682885550102) (lf 105565196386356) (lf 11879686285))) (node (node (lf 13221666949) (lf 12819325083) (lf 60480052314150) (lf 13221666949)) (node (lf 117110136283269) (lf 125908377182341) (lf 2056411) (lf 117110136283269)) (node (lf 1026915284316102788) (lf 14027448519) (lf 3211591) (lf 1026915284316102788)) (node (lf 12819243183) (lf 1810525) (lf 109964048269376) (lf 12819243183))) (node (node (lf 40134925950981) (lf 35738356244535) (lf 136904835670185) (lf 40134925950981)) (node (lf 4093911067) (lf 127008023060679) (lf 17249018081) (lf 4093911067)) (node (lf 127005875314855) (lf 1008921229322191048) (lf 3342691) (lf 127005875314855)) (node (lf 106114751783057) (lf 6510338135) (lf 123159530176596) (lf 106114751783057))) (node (node (lf 96216999387271) (lf 35738356260913) (lf 1007699) (lf 96216999387271)) (node (lf 6510092321) (lf 1044949476249747592) (lf 3211535) (lf 6510092321)) (node (lf 1044928033423917192) (lf 50583239802948) (lf 116557896908816) (lf 1044928033423917192)) (node (lf 12550856883) (lf 53332488618016) (lf 136354877866086) (lf 12550856883)))) (node (node (node (lf 1409359877) (lf 34088551759894) (lf 128108474179749) (lf 1409359877)) (node (lf 5704425491) (lf 46734412128261) (lf 16577781975) (lf 5704425491)) (node (lf 55528894275589) (lf 15906480325) (lf 3309867) (lf 55528894275589)) (node (lf 15906218149) (lf 135254360342726) (lf 126455917625396) (lf 15906218149))) (node (node (lf 4764803079) (lf 4094124085) (lf 9076843046387410583718) (lf 4764803079)) (node (lf 1252030384766599174) (lf 1630279) (lf 15906611389) (lf 1252030384766599174)) (node (lf 30239321546759) (lf 13893165199) (lf 3162443) (lf 30239321546759)) (node (lf 12819226767) (lf 53332555767885) (lf 125357211287616) (lf 12819226767))) (node (node (lf 13490004103) (lf 4362592303) (lf 1941613) (lf 13490004103)) (node (lf 6241624097) (lf 127008023044231) (lf 3162371) (lf 6241624097)) (node (lf 1035923583082487942) (lf 5839167571) (lf 3211631) (lf 1035923583082487942)) (node (lf 106114751733905) (lf 123710025195735) (lf 123159664394326) (lf 106114751733905))) (node (node (lf 927837190414786694) (lf 35738289143840) (lf 679987) (lf 927837190414786694)) (node (lf 1581217) (lf 181425459019852) (lf 3326231) (lf 1581217)) (node (lf 163831125229612) (lf 121510330785941) (lf 126453501706256) (lf 163831125229612)) (node (lf 32988906012708) (lf 1153045214564941984) (lf 32988906012708) (lf 32988906012708)))) (node (node (node (lf 4630814725) (lf 135252212596902) (lf 1062975421309026468) (lf 4630814725)) (node (lf 5704687637) (lf 11953940565911115702276) (lf 140754200477928) (lf 5704687637)) (node (lf 99517413531813) (lf 8707854109071898083468) (lf 3309875) (lf 99517413531813)) (node (lf 1433647) (lf 6376104027) (lf 109963377180726) (lf 1433647))) (node (node (lf 11208302727) (lf 4094074925) (lf 128108608659657) (lf 11208302727)) (node (lf 1310868) (lf 47833655336967) (lf 137454792966332) (lf 1310868)) (node (lf 56628540137479) (lf 53331750395977) (lf 3293515) (lf 56628540137479)) (node (lf 35737416622097) (lf 15101305051) (lf 116561655005256) (lf 35737416622097))) (node (node (lf 11342585993) (lf 106115691405495) (lf 130307430383788) (lf 11342585993)) (node (lf 14966841505) (lf 40136939708425) (lf 3252619) (lf 14966841505)) (node (lf 22542605918217) (lf 5839151123) (lf 3342703) (lf 22542605918217)) (node (lf 3959857203) (lf 15101321423) (lf 125359358771296) (lf 3959857203))) (node (node (lf 6493974569610265067656) (lf 869299194305052832) (lf 2023635) (lf 6493974569610265067656)) (node (lf 15101075617) (lf 5436448837) (lf 3195173) (lf 15101075617)) (node (lf 4094042157) (lf 117112082825364) (lf 100066832859176) (lf 4094042157)) (node (lf 103915996881045) (lf 6913040483) (lf 103915996881045) (lf 103915996881045))))) (node (node (node (node (lf 155653) (lf 103366241058964) (lf 59930162520101) (lf 155653)) (node (lf 1204243) (lf 1613893) (lf 1859795) (lf 1204243)) (node (lf 1351717) (lf 5167947789) (lf 3211559) (lf 1351717)) (node (lf 7315365933) (lf 51682885648454) (lf 1376296) (lf 7315365933))) (node (node (lf 11074117765) (lf 4228341811) (lf 60480052543558) (lf 11074117765)) (node (lf 12147925125) (lf 125907571875973) (lf 2056315) (lf 12147925125)) (node (lf 125906229502117) (lf 6375989319) (lf 3293509) (lf 125906229502117)) (node (lf 7449468967) (lf 14967070875) (lf 126456051843126) (lf 7449468967))) (node (node (lf 1122313) (lf 12953559213) (lf 136904835899593) (lf 1122313)) (node (lf 1270064576834265106) (lf 12027736550504854511622) (lf 8188182590) (lf 1270064576834265106)) (node (lf 96218610196615) (lf 123709085573265) (lf 3318163) (lf 96218610196615)) (node (lf 11215908654132681342992) (lf 1826911) (lf 1638472) (lf 11215908654132681342992))) (node (node (lf 112161729912964) (lf 12819325111) (lf 16040902862) (lf 112161729912964)) (node (lf 1318945) (lf 1044949476249747652) (lf 3350935) (lf 1318945)) (node (lf 26391030824968) (lf 14430134419) (lf 100065222246416) (lf 26391030824968)) (node (lf 12282405043) (lf 53332622934096) (lf 1867876) (lf 12282405043)))) (node (node (node (lf 1204359) (lf 34088551858214) (lf 59380406452260) (lf 1204359)) (node (lf 10403094675) (lf 46734143692805) (lf 16712130791) (lf 10403094675)) (node (lf 55528894308389) (lf 15906513101) (lf 3162411) (lf 55528894308389)) (node (lf 15906250925) (lf 1108007568553951430) (lf 109963242962996) (lf 15906250925))) (node (node (lf 13221798021) (lf 1548349) (lf 9076870068535266394310) (lf 13221798021)) (node (lf 954862087049461892) (lf 954875284611965060) (lf 2056379) (lf 954862087049461892)) (node (lf 1368103) (lf 14966989007) (lf 3227975) (lf 1368103)) (node (lf 12819226791) (lf 53332555817045) (lf 116561118134336) (lf 12819226791))) (node (node (lf 9740205138888510980100) (lf 4362592315) (lf 1117020816129425576) (lf 9740205138888510980100)) (node (lf 6241624091) (lf 118210990497927) (lf 17249018049) (lf 6241624091)) (node (lf 127004935774343) (lf 941365585509941392) (lf 3178861) (lf 127004935774343)) (node (lf 106114751766697) (lf 6510338127) (lf 126458065109076) (lf 106114751766697))) (node (node (lf 11745239183) (lf 35738356162593) (lf 1007667) (lf 11745239183)) (node (lf 53330676293649) (lf 1044949476249731208) (lf 3211543) (lf 53330676293649)) (node (lf 1044931881915957384) (lf 50583239802900) (lf 117657408552976) (lf 1044931881915957384)) (node (lf 12282388627) (lf 123710025212065) (lf 2031736) (lf 12282388627)))) (node (node (node (lf 4630585349) (lf 104465887019174) (lf 1062977070778040516) (lf 4630585349)) (node (lf 46732801122323) (lf 55531042021381) (lf 16577781943) (lf 46732801122323)) (node (lf 10773132750418941878276) (lf 13758931085) (lf 3326251) (lf 10773132750418941878276)) (node (lf 12684992653) (lf 135254830145734) (lf 1474612) (lf 12684992653))) (node (node (lf 2617434119) (lf 35738221977645) (lf 9076870068535266164902) (lf 2617434119)) (node (lf 1252047976952643590) (lf 47834058006599) (lf 140754267504860) (lf 1252047976952643590)) (node (lf 56628540153895) (lf 14966972559) (lf 3195211) (lf 56628540153895)) (node (lf 1450033) (lf 6510321749) (lf 126456722931776) (lf 1450033))) (node (node (lf 9731907717) (lf 4228341815) (lf 200118431744044) (lf 9731907717)) (node (lf 6241624085) (lf 1035941177416278150) (lf 3187075) (lf 6241624085)) (node (lf 1035927981531652230) (lf 6107603027) (lf 3244399) (lf 1035927981531652230)) (node (lf 797232803100295312) (lf 15101321435) (lf 125358687682646) (lf 797232803100295312))) (node (node (lf 2951695233922430500872) (lf 35738289045536) (lf 67076786634802) (lf 2951695233922430500872)) (node (lf 1843361) (lf 1794255) (lf 3277083) (lf 1843361)) (node (lf 1532077) (lf 121510330671253) (lf 1179664) (lf 1532077)) (node (lf 32988906012692) (lf 1153045214564843680) (lf 32988906012692) (lf 32988906012692)))) (node (node (node (lf 10000343173) (lf 135252682399910) (lf 1892455) (lf 10000343173)) (node (lf 46732801122309) (lf 117111747322053) (lf 140754200477928) (lf 46732801122309)) (node (lf 125905692598437) (lf 1695823) (lf 3211583) (lf 125905692598437)) (node (lf 3288719399) (lf 8255152219) (lf 116560447045686) (lf 3288719399))) (node (node (lf 13355786375) (lf 12953559227) (lf 128108608659625) (lf 13355786375)) (node (lf 1212552) (lf 56630687948871) (lf 140753327849660) (lf 1212552)) (node (lf 10846928735012546469894) (lf 53331750363153) (lf 3342667) (lf 10846928735012546469894)) (node (lf 35737416605737) (lf 14832853205) (lf 117661166649416) (lf 35737416605737))) (node (node (lf 13490069641) (lf 12953575611) (lf 1957999) (lf 13490069641)) (node (lf 104464343318670) (lf 43985364631620) (lf 3260675) (lf 104464343318670)) (node (lf 26940786663433) (lf 14430150867) (lf 3252619) (lf 26940786663433)) (node (lf 3557187603) (lf 14967070935) (lf 126458870415456) (lf 3557187603))) (node (node (lf 7674566190327676371080) (lf 1153027620231151792) (lf 2023603) (lf 7674566190327676371080)) (node (lf 12953329809) (lf 6241787981) (lf 3227941) (lf 12953329809)) (node (lf 7315267629) (lf 990909030104334484) (lf 105564391079976) (lf 7315267629)) (node (lf 103366241173668) (lf 194620404039779) (lf 103366241173668) (lf 103366241173668))))) (node (node (node (node (lf 155655) (lf 1499191) (lf 59380406698052) (lf 155655)) (node (lf 1543675923) (lf 46734412161093) (lf 1859763) (lf 1543675923)) (node (lf 29140078370853) (lf 7315628109) (lf 3227943) (lf 29140078370853)) (node (lf 3984766962290204639244) (lf 51682885648406) (lf 136350717116456) (lf 3984766962290204639244))) (node (node (lf 13221601413) (lf 8254873627) (lf 60480052543526) (lf 13221601413)) (node (lf 14295408773) (lf 125908377247941) (lf 1007707) (lf 14295408773)) (node (lf 125906229436549) (lf 7449731143) (lf 3342661) (lf 125906229436549)) (node (lf 7449600047) (lf 16846119067) (lf 1490998) (lf 7449600047))) (node (node (lf 22541129293831) (lf 12685058221) (lf 136904835899561) (lf 22541129293831)) (node (lf 119859250946194) (lf 118211393167559) (lf 8188051518) (lf 119859250946194)) (node (lf 127005338443943) (lf 123709085556937) (lf 3162467) (lf 127005338443943)) (node (lf 106114751783081) (lf 53332690034775) (lf 136352864600136) (lf 106114751783081))) (node (node (lf 1216014783430647814) (lf 12819292335) (lf 16040706222) (lf 1216014783430647814)) (node (lf 4362346513) (lf 936859236700815496) (lf 3178761) (lf 4362346513)) (node (lf 128104447385737) (lf 1744981) (lf 105562780467216) (lf 128104447385737)) (node (lf 12550840499) (lf 53332622934048) (lf 136354743648356) (lf 12550840499)))) (node (node (node (lf 9798992004) (lf 34088551858198) (lf 130307766132933) (lf 9798992004)) (node (lf 1220629) (lf 55530236715013) (lf 16712130775) (lf 1220629)) (node (lf 55528088969221) (lf 14027432077) (lf 3195179) (lf 55528088969221)) (node (lf 12684992677) (lf 122060220809414) (lf 123157382692916) (lf 12684992677))) (node (node (lf 1105927) (lf 35738222026805) (lf 9076870068535266394278) (lf 1105927)) (node (lf 47832446984211) (lf 1026932878649892996) (lf 17249034461) (lf 47832446984211)) (node (lf 30239724216359) (lf 16040730831) (lf 3293511) (lf 30239724216359)) (node (lf 11745419407) (lf 6510321755) (lf 117660629778496) (lf 11745419407))) (node (node (lf 9731907719) (lf 35738356211759) (lf 1049465172316979368) (lf 9731907719)) (node (lf 4093911061) (lf 127007083520135) (lf 17248821441) (lf 4093911061)) (node (lf 127005875364007) (lf 1008921229322190992) (lf 3309933) (lf 127005875364007)) (node (lf 97318390276241) (lf 6376087639) (lf 1736788) (lf 97318390276241))) (node (node (lf 13892722831) (lf 292768064666468384) (lf 811091) (lf 13892722831)) (node (lf 1297089473536073744) (lf 647245) (lf 3277079) (lf 1297089473536073744)) (node (lf 1044931881915941000) (lf 46734747664404) (lf 123154966773776) (lf 1044931881915941000)) (node (lf 1482805) (lf 141302345490593) (lf 1482805) (lf 1482805)))) (node (node (node (lf 2483200005) (lf 1107989974220161190) (lf 1062977070778040484) (lf 2483200005)) (node (lf 3556941829) (lf 11953868503918762827780) (lf 16577650871) (lf 3556941829)) (node (lf 10773348923201055662084) (lf 15906611405) (lf 3178801) (lf 10773348923201055662084)) (node (lf 15906349229) (lf 1108007568553951430) (lf 136351522422836) (lf 15906349229))) (node (node (lf 4764917767) (lf 4362575925) (lf 9076870067985174806694) (lf 4764917767)) (node (lf 10738630792) (lf 56630151028807) (lf 140754267504828) (lf 10738630792)) (node (lf 56627600613383) (lf 1712209) (lf 3244363) (lf 56627600613383)) (node (lf 35737416622121) (lf 6510321741) (lf 1572928) (lf 35737416622121))) (node (node (lf 11342520453) (lf 4228309039) (lf 15906676941) (lf 11342520453)) (node (lf 270233571573268492) (lf 1646665) (lf 3195139) (lf 270233571573268492)) (node (lf 1384489) (lf 5704933395) (lf 3285391) (lf 1384489)) (node (lf 1466419) (lf 123710025162959) (lf 126458199326806) (lf 1466419))) (node (node (lf 2951695242168969052172) (lf 35738154827808) (lf 2056439) (lf 2951695242168969052172)) (node (lf 12953329809) (lf 14631420108) (lf 3211553) (lf 12953329809)) (node (lf 12483674284) (lf 120960574963908) (lf 136349106503696) (lf 12483674284)) (node (lf 29140413874196) (lf 1153045214430625952) (lf 29140413874196) (lf 29140413874196)))) (node (node (node (lf 11074084997) (lf 1107989974220161190) (lf 61029808365639) (lf 11074084997)) (node (lf 12147925139) (lf 125907840344261) (lf 17181909238) (lf 12147925139)) (node (lf 99517145063557) (lf 5436465223) (lf 3350935) (lf 99517145063557)) (node (lf 4228259887) (lf 6376087635) (lf 117659958689846) (lf 4228259887))) (node (node (lf 11208351879) (lf 12685107381) (lf 136904835915977) (lf 11208351879)) (node (lf 1310856) (lf 56630687883271) (lf 8255168575) (lf 1310856)) (node (lf 10847144907794660253702) (lf 12396576851988690042896) (lf 3178833) (lf 10847144907794660253702)) (node (lf 26941055115281) (lf 15101305045) (lf 123158724870216) (lf 26941055115281))) (node (node (lf 13490266249) (lf 106115691372719) (lf 7449927759) (lf 13490266249)) (node (lf 122056529363086) (lf 40136872591368) (lf 3293443) (lf 122056529363086)) (node (lf 26391030841380) (lf 14698586323) (lf 3187075) (lf 26391030841380)) (node (lf 3959873587) (lf 14967038159) (lf 1835104) (lf 3959873587))) (node (node (lf 7674638256168252850316) (lf 1153027620231151776) (lf 2056419) (lf 7674638256168252850316)) (node (lf 15100813457) (lf 7315529805) (lf 3309861) (lf 15100813457)) (node (lf 4094009381) (lf 120960574849172) (lf 109962437656616) (lf 4094009381)) (node (lf 103366241173652) (lf 15504023779) (lf 103366241173652) (lf 103366241173652))))) (node (node (node (node (lf 141838207991812) (lf 30239992635415) (lf 59380406698020) (lf 141838207991812)) (node (lf 3422740499) (lf 55530505183301) (lf 1728691) (lf 3422740499)) (node (lf 55528357437477) (lf 14027432133) (lf 3309863) (lf 55528357437477)) (node (lf 11879686309) (lf 47834259308566) (lf 100067638165556) (lf 11879686309))) (node (node (lf 11074183301) (lf 4501284810151336230938) (lf 56631426072614) (lf 11074183301)) (node (lf 14295670933) (lf 125907840311429) (lf 1007675) (lf 14295670933)) (node (lf 810742502202318980) (lf 7449862223) (lf 3162439) (lf 810742502202318980)) (node (lf 11879702695) (lf 9224371956933029675162) (lf 136351656640566) (lf 11879702695))) (node (node (lf 40134925950983) (lf 1564735) (lf 128108474212521) (lf 40134925950983)) (node (lf 2214813717) (lf 113812943986823) (lf 7382745150) (lf 2214813717)) (node (lf 100616656707719) (lf 123709085556881) (lf 3309923) (lf 100616656707719)) (node (lf 97318524493969) (lf 6510338139) (lf 117661971955796) (lf 97318524493969))) (node (node (lf 9731956871) (lf 1581121) (lf 1007715) (lf 9731956871)) (node (lf 6509830161) (lf 1044945627757707400) (lf 3326217) (lf 6509830161)) (node (lf 792726454291169416) (lf 51132995510293) (lf 109960827043856) (lf 792726454291169416)) (node (lf 12148170899) (lf 53332622835744) (lf 1884262) (lf 12148170899)))) (node (node (node (lf 1089541) (lf 30239925518358) (lf 130307766132901) (lf 1089541)) (node (lf 3556941843) (lf 55531042086981) (lf 16712130743) (lf 3556941843)) (node (lf 55528894341157) (lf 14832738501) (lf 3244331) (lf 55528894341157)) (node (lf 11611185293) (lf 135254830145746) (lf 125356405981236) (lf 11611185293))) (node (node (lf 1543577607) (lf 4362575931) (lf 8781695141208057757862) (lf 1543577607)) (node (lf 47832446984199) (lf 1026937276964839556) (lf 17248788669) (lf 47832446984199)) (node (lf 56628003282983) (lf 14966972615) (lf 3342663) (lf 56628003282983)) (node (lf 16040452263) (lf 6241869909) (lf 123158187999296) (lf 16040452263))) (node (node (lf 11342520455) (lf 4362592311) (lf 1117020816129196200) (lf 11342520455)) (node (lf 6241394709) (lf 127008023109831) (lf 141303889002688) (lf 6241394709)) (node (lf 127005875298439) (lf 1728595) (lf 3342701) (lf 127005875298439)) (node (lf 106114751766673) (lf 6376054863) (lf 136353669906516) (lf 106114751766673))) (node (node (lf 13892706439) (lf 35738289143856) (lf 811059) (lf 13892706439)) (node (lf 1319057) (lf 745551) (lf 3293463) (lf 1319057)) (node (lf 385069) (lf 50583239688212) (lf 125353990062096) (lf 385069)) (node (lf 33538661720085) (lf 1013431976714698912) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 4630683653) (lf 135252682399922) (lf 1044961022799544484) (lf 4630683653)) (node (lf 5704425477) (lf 11953940561512800755716) (lf 2039929) (lf 5704425477)) (node (lf 10773348927599370608644) (lf 14832738445) (lf 3227955) (lf 10773348927599370608644)) (node (lf 15906218125) (lf 1794139) (lf 105565330604086) (lf 15906218125))) (node (node (lf 4765048839) (lf 4362575917) (lf 136904835916005) (lf 4765048839)) (node (lf 10738630792) (lf 56630687899719) (lf 140754267373756) (lf 10738630792)) (node (lf 56628540203047) (lf 53331750412361) (lf 3260747) (lf 56628540203047)) (node (lf 26941189333009) (lf 6241820749) (lf 136352327729216) (lf 26941189333009))) (node (node (lf 13490004101) (lf 11732417495893935570990) (lf 15906676909) (lf 13490004101)) (node (lf 414364153214615564) (lf 44535120453701) (lf 3227907) (lf 414364153214615564)) (node (lf 26940786663461) (lf 6107619411) (lf 3309935) (lf 26940786663461)) (node (lf 3691421747) (lf 15101321431) (lf 1753174) (lf 3691421747))) (node (node (lf 114910844690577) (lf 141300197744829) (lf 2023651) (lf 114910844690577)) (node (lf 15100813457) (lf 1679437) (lf 3178789) (lf 15100813457)) (node (lf 3288703013) (lf 120960574963860) (lf 98967321215016) (lf 3288703013)) (node (lf 32988905898004) (lf 1859683) (lf 32988905898004) (lf 32988905898004)))) (node (node (node (lf 13221568645) (lf 4228358203) (lf 56631493189671) (lf 13221568645)) (node (lf 14295408787) (lf 125908377215173) (lf 16712122600) (lf 14295408787)) (node (lf 125906229469349) (lf 6376005711) (lf 3178821) (lf 125906229469349)) (node (lf 7449485359) (lf 8255135771) (lf 123157516910646) (lf 7449485359))) (node (node (lf 13355835527) (lf 106115557138605) (lf 136904835915945) (lf 13355835527)) (node (lf 10738630792) (lf 12027664488512367419398) (lf 7449862207) (lf 10738630792)) (node (lf 10847144912193109417990) (lf 12396644407632502292496) (lf 3211601) (lf 10847144912193109417990)) (node (lf 35737416605713) (lf 15101305037) (lf 125357748158536) (lf 35737416605713))) (node (node (lf 7379454313395251101828) (lf 12953575607) (lf 7449927727) (lf 7379454313395251101828)) (node (lf 122058542678170) (lf 43985364631560) (lf 3318163) (lf 122058542678170)) (node (lf 22542538801160) (lf 14295916691) (lf 3219847) (lf 22542538801160)) (node (lf 3691405331) (lf 1008928926708973774) (lf 136354475212896) (lf 3691405331))) (node (node (lf 7674638256168252850312) (lf 1153027620231053472) (lf 2056403) (lf 7674638256168252850312)) (node (lf 15101075617) (lf 6241755205) (lf 3326245) (lf 15101075617)) (node (lf 3020201997) (lf 1761367) (lf 123156577386536) (lf 3020201997)) (node (lf 99517749035156) (lf 15436906723) (lf 99517749035156) (lf 99517749035156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86a2f6c2b70705 0x85a109c21308f6 0xd441c2421b83c6 0x17c623484c48bdf) (w 0x5c412a812d0415 0x136427b850f022a 0x1c26884d709a6 0x17d6235820c8be7)) (q (w 0x17de1ec83d305e9 0xdda2fcc4710709 0x8322fdc4b308fe 0xd441b545fd83ae) (w 0xe3423c83928bff 0xe4e1ea82c5071b 0x5d2300c0f30179 0x2f212dc25b04c2))) (q (q (w 0x29c1bb426181e2 0x181622484a08c07 0x2da303c3510705 0x9842d7460981e6) (w 0x1022305c0bd01e6 0x11142d8460d88da 0x10c2307c57b0b6e 0x89406146118592)) (q (w 0x125410b4225873e 0x184e1648390873f 0xe3a30ac01103e9 0x11a4260461787ae) (w 0xdd230dc3830c33 0xd441b6461d8536 0x1886165838c8c3f 0x7f2311c24f0989)))) (q (q (q (w 0x13ac059462588f6 0x18a60e581748c4f 0x127a315c1d703e9 0x29c2e7462d891e) (w 0x137c277462f8b2a 0x164c05385cc89bf 0x14442a1853889df 0x1272318c17105e2)) (q (w 0x123c24e4633891a 0x18de224849e8c6b 0x144a31cc2cb0019 0xdda289c17109c6) (w 0x51c109463b86b6 0x102231fc25f0c7b 0xac41c1464188de 0x191625581748c87))) (q (q (w 0x191e173830705d1 0x5d2278c4e309e1 0x7ac0064649830e 0x163407f85888c97) (w 0xfb61f684b68c9b 0x1882327c4510975 0xf5c1c6462187a2 0x194e25284c48ca3)) (q (w 0x195623c84870431 0x2d232bc46b0989 0x14440b8465981e2 0xb3432582188a23) (w 0x131a325c1490926 0x125410c465b88b6 0x197e08581f68cbb 0x7ca330c24f04e1))))) (q (q (q (q (w 0x16c05b466383ae 0x122625684888ccb 0x75c256c24f0415 0x19a608581f08ccf) (w 0xe0a1d1c3a307bd 0x11c40f9466b8792 0x12b423586228cdb 0x8d413a466f8792)) (q (w 0x143c2ad84d68ce3 0x9140ba4673800e 0x640af4675847a 0x19e60eb81f08cef) (w 0x7fa33dc55b0a69 0xecc1f4467d83c6 0x1a0622a84128cff 0x82a341c46f0415))) (q (q (w 0x42c204468583ae 0x138627184e08d0f 0x138e1b4846d0809 0x7f4131818d02e9) (w 0x1a260f1821b03fe 0xf24345c0e907c9 0x1a3e085815c8d1b 0xdaa348c1e902e9)) (q (w 0x1a561d986938132 0x16a224cc48b0931 0xda234bc5b10512 0x135c00346998512) (w 0x11c41b544d789b2 0xa242c744d983ea 0xa242cc469b8b16 0x1a4410b469d8b42)))) (q (q (q (w 0x7ea34fc14d0d23 0x19cc0b846a183c6 0x1a8e09186a08ce7 0xbc2287c50f02e1) (w 0x6340fe45358a6a 0xf0c1d983e28d4b 0x1aa622b84148d4f 0xf9232fc2350cbd)) (q (w 0x134400346ab8766 0xecc2ff44d189a6 0x1ab61d9836a89a7 0xdf2357c3510cd5) (w 0xecc34646b18552 0x1ace04c84d28d1b 0x2e235ac0ef0179 0x38c05c46b7811a))) (q (q (w 0x1aee1ad838e8d73 0x2fa35ec1ad00e1 0x70413a46bf80ba 0x1b0e1eb83ee8d83) (w 0xde2362c32907dd 0x11bc20346c786b6 0x103c0fd46c983ea 0x127423a847b096a)) (q (w 0x61c0fd440f8942 0x1b2e0c584b50902 0xe42366c06b00fd 0x1a5c1b646cf86c6) (w 0x79409481fa8da3 0x10410c46d382e6 0x1b5e23684268dab 0x54236cc43d093d)))))) (q (q (q (q (q (w 0xe405e46db8356 0x85c36a86da8dbb 0x7fa36dc3910432 0x1b7e05180bf003a) (w 0xfd2370c4670845 0xdb2371c3bf068a 0xb541a8869b8d36 0x1b9e1eb83f28dcb)) (q (w 0x2e221ac2b10869 0xdf2374c0bd0036 0x10dc24f46eb8752 0x73c12d46ed8916) (w 0x7f2377c27d0502 0xea404684b70902 0xa02378c36906da 0x53410a46f38316))) (q (q (w 0x1bd636b8386842b 0x5d237bc2b70711 0xa0c17246f984b2 0x6c00e82028df7) (w 0x1bfe15b83868dfb 0x10c2324c1a90c91 0x79432447018076 0x1c0e14081fd0406)) (q (w 0x7ea382c0a706f1 0xd6c3824707890a 0x1c2e18583f48e13 0x7fa270c4e1000d) (w 0x6ac10c470d824a 0x10920d5c1e30436 0x124c10d470f87f2 0xb3616682e88e23)))) (q (q (q (w 0x84a352c6a503fd 0x7042b94713848e 0x1c5e15b85b28e2b 0x99410981ad01c1) (w 0x84a38dc0f30e33 0xfe4213471d834e 0x1a22390c2b70e3f 0xf403c46898356)) (q (w 0x96c13f47238072 0xef41bb472581f2 0x90c11d81748e4f 0x97438e827e8e53) (w 0xbc433d85208e3b 0x11f420c467b852e 0x904381827c8e57 0x8c0c781288e07))) (q (q (w 0x1af601e86bc8e5b 0x127a397c48f0935 0x123c10b4731891a 0x1b6624586d88e67) (w 0x1a7a365c2450d95 0x3d4377469f8926 0x137626e80068ddf 0x1a26ac4d5000d)) (q (w 0x142c0b8400789b6 0x5c6286817089b7 0x782285c51703c1 0x14c417841e18a32) (w 0x145e29982f08a1b 0xbc228cc53705e1 0x14ec17845318a72 0x14ce2a483fa85e3))))) (q (q (q (q (w 0xfea29bc54707f5 0x157428043fb8a8a 0x149e2ae85268a03 0x143226dc55d09b5) (w 0x15741fd450d8aba 0x13e62af84f887f7 0x5c226ac55f09a9 0x157c28b41718abe)) (q (w 0x13ee2ad84fa8a2f 0x1482282c55b0a09 0x156c29545218ab6 0x142e2ad850a8a57) (w 0x1462003c555000d 0x150c29145198aaa 0x14b62a1852c8a47 0x14c226ec54309b9))) (q (q (w 0x147427f45318a86 0x142628e850889ff 0x84a273c51d09cd 0x125436d451d8d3e) (w 0x14ee08586c88a73 0x150e085864103e1 0xdf41af82a10019 0x19ca2a2c3bd06ee)) (q (w 0x4242a3c1db03b2 0x4a22a4c1f703e6 0x15560ff86a5003a 0x156e0a484930861) (w 0x65622c8195096d 0xddc1be831108fe 0xdb22aec3bd0bf6 0x294006455f8132)))) (q (q (q (w 0xae426b45fb813e 0x1a7e1c2838906b2 0x32364c1950965 0x1be236dc60306be) (w 0xa0413e81c9039e 0x1cd612e827e8df3 0x1be637c87290392 0x1c8e24a87230431)) (q (w 0x1cde0d481b100f1 0x79439cc02703f5 0x40c20446d38da6 0xda4046846d0406) (w 0x64422c473b86de 0x12d425b81fb062a 0x191239ec47508f6 0x191625d84b70316))) (q (q (w 0x1cfe09781350ce5 0x7f401381910251 0x12ec25b848103f6 0x1d0e13384ce8e83) (w 0x1b4e0f286d303f9 0x7260e781c902e9 0xe420e7c3c70ca5 0x77c106474588fe)) (q (w 0x78c12f82168e8f 0x1d2e1d583688e93 0xeac3a6c3c707c9 0x1f6036807c8757) (w 0x4a23a6c3ad0e99 0xc4c0314187830e 0x1d3e01582ac8627 0x4cc21347518622))))))) (q (q (q (q (q (q (w 0xf0430e475387f2 0x1d5605483768c3b 0x1d5e1ee83db05e9 0x83a3acc46b0415) (w 0xea41b5475b8262 0x1d7e12f82788ebb 0xe323b0c08d06ed 0x67c261476387ba)) (q (w 0x152c2294765833a 0x1d9e0bd854b8a1a 0x6740cd87590ec9 0x70c26d85148eb3) (w 0xcf4286853c8387 0x14f6129820a8a2b 0xe2e24882c90715 0x14f23b4c17b08a5))) (q (q (w 0x1384292453d83ba 0x7f23b5c017052a 0x11bc213476d83c6 0x6740cd82108edf) (w 0x1dce0ce820a8ee3 0x1c3a3bac035084d 0x802387c19f0336 0xfe420347778482)) (q (w 0xc9e19384228ef3 0x1dd23bdc2410ed9 0xbe414a47758066 0x1df61fc8404852b) (w 0x1a823bfc3370a69 0x144c2a747818482 0x129c262454f8ed2 0x10aa3c1c24b0ed3)))) (q (q (q (w 0xfe43ba47858592 0x1e2619084c08f0f 0x323c5c3cb07ce 0xd6c309478d8056) (w 0x1e4612384c48f1f 0x138a3c9c3c30719 0x1e4a3cac2f905fa 0x154c23047938562)) (q (w 0x1e5e25384c28aa7 0x1e660da81bb0a21 0xe323cdc495071d 0xfe4204479d8eae) (w 0x1e860bd84068f3f 0xab23d1c2b10719 0x1e961bb8379061e 0xf1e1e583c70a61))) (q (q (w 0xbd23a5c3530e95 0xb241c647a7858a 0x191c15782e68f53 0xba400f82e2855f) (w 0x1ce639c81fc85c7 0x8523d5c3630019 0xad4193421584ca 0x1eb609b820a864f)) (q (w 0x108a3d7c139041d 0x7fa3d8c321063a 0x13b405847b38206 0xcec1f347b5800e) (w 0x1ee607486aa8f6f 0xfca3ddc12b0425 0x6c403847bd8682 0x12720d8c0df01ba))))) (q (q (q (q (w 0xc5c03147bf8992 0x1ec03f81890042 0x1ee028800c8043 0x62602b80a3017d) (w 0xfb218bc4cd0e05 0x123c3df43eb87d6 0x1f061de837c87db 0x17e055800b00bd)) (q (w 0x1f0e37480b9017a 0x9f23e2c18b03a5 0x97c38e87c78e52 0xa043e284ba8f93) (w 0x1f2e2aa80be8f8b 0xf543e6c03b05a5 0x1c023e7c38f0722 0xe405d47018072))) (q (q (w 0x114420247d18432 0x1f4e02980be880b 0xe423eac4cb0939 0x110c24f46558caa) (w 0xe3c19782d28faf 0x1f6e1b183910fb3 0x13435a47dd891a 0x1f7e02980ba8d6b)) (q (w 0xf923f0c04d0179 0x104409447e38752 0x147c14b47e58056 0x1a9409447e789a2) (w 0x6b424981508fd3 0x1fb619282c08fd7 0x3823f7c4570971 0x1b5c2f6407180e2)))) (q (q (q (w 0x1fc613287328daf 0x126a3f9c35b0721 0x126e2458437886e 0x1f923fac35b06e9) (w 0xa2420447f78d4a 0x9e23fcc3f90813 0xdd207ac0f50392 0x96432447fb853e)) (q (w 0x40437c47fd8d42 0x1be6144836e8203 0xe761cc839d06d5 0xdda3ffc24f0419) (w 0x1e32400c3750052 0x1e3610181fd03ce 0x3cc1f8480386f6 0x187e04c861e900b))) (q (q (w 0x8d4403c0e90cc1 0x202e08f82029013 0x7ca362c3d50d89 0x3c405c480d8132) (w 0x20462488390901f 0x2ea409c191024d 0x1244309481580ba 0x205e14f83788c27)) (q (w 0x9f21f9c34307e5 0xcbc1c8481981e2 0x3fc05c432f871e 0x199607786649037) (w 0x18ea40ec4750fa9 0x16405a481f8782 0x10f424c482181de 0xddc18783788933)))))) (q (q (q (q (q (w 0x208e0e08272861f 0x1aea412c3b30d31 0x122c24e4827891a 0x20ae053855c9053) (w 0x19ba416c0990bfd 0x8d40f9466f8266 0x18761ad861c905f 0xe9625583a50189)) (q (w 0x9e2255c0a7101d 0x13341f8483184b6 0x1c2c25d483381fe 0x20d611a86628e17) (w 0xb9241bc0e504e1 0xdf241cc345053a 0x20f6053883b853e 0x20e41c9862105e9))) (q (q (w 0x205a1c9c0510596 0xff420b462186be 0x20fe127826e9073 0x12ca420c0f307e9) (w 0xc1c185837508fe 0x1ffe0eb87fe860f 0x37a421c43f093d 0xd8c3094845848e)) (q (w 0x212602e8554908f 0xb92425c0e904e1 0x21361c680510656 0xe3a427c0a70c75) (w 0x2f2428c36107b6 0x91c10e485381b2 0xd8c309853890ab 0xd841c7453983d6)))) (q (q (q (w 0x216607186aa90af 0x104a42dc1eb0431 0x204e24184171026 0x2f2310c09f0c41) (w 0x125410e485d80a2 0x2186095842690bf 0x862431c3bd06e9 0x29c0ff48658292)) (q (w 0x7c01480ba90cf 0xe401d8654803f 0x125435d4655892a 0x1f2626687c890d3) (w 0x123c3eb486b81fe 0x47c04e81fe90db 0x21c602e80bc90df 0x2ea439c0f30171))) (q (q (w 0x63c09348499092 0x21de08f867c90eb 0x21e604e80a30019 0xe341c782d10f55) (w 0x7940fd47ab8922 0x714314487b823e 0x18a61a88386838b 0xc16182839905e1)) (q (w 0x18c23c7c4910f1d 0x4ea43ec25304aa 0x4ee21184270346 0x5d243fc3fd0ab5) (w 0x99413186750fde 0x31611480c48fdf 0x8a61a0834505e9 0x3721a0c54703e5))))) (q (q (q (q (w 0x643da4345818a 0x7cc0fb81d703b6 0x10ec43f454786ce 0x83c01b838690ff) (w 0x3bc05a4881815e 0x1c36051870c9107 0x1fca442c48f0fa9 0x124c4324887892a)) (q (w 0x856249821490cb 0xe12444c2650425 0xef442746198c32 0x223624381fe9117) (w 0x205a447c0f10501 0x8ac25c481786b6 0xff43c2489188a2 0x224e24b84ce8f0b))) (q (q (w 0x219a155c3110555 0x20c244ac49f08f6 0x13c05a483181e2 0x226611a81f0912f) (w 0x1b32327c22b0c9d 0xcac1fa41c7838e 0xc74234866a8d9b 0x15405f466b8f16)) (q (w 0x1c2e1df870a817f 0x1c9a3c5c7a3084d 0x23440747a386b6 0xc1e18483069137) (w 0x4023eec00b0fb9 0x11dc2194101899a 0x79c437442f885e 0x11de17d87948867)))) (q (q (q (w 0xaba3cac3c90bd9 0x18aa437c2e70052 0xfe4343489d8216 0x2143ba86728d0f) (w 0x7d40f8819d043e 0x75c342820f02ba 0x5e40f8489f8266 0x4cc0eb889f02ba)) (q (w 0x4cc0af81d70c2a 0x4440fa461587f2 0x22861a88698913f 0x219a451c75d0965) (w 0x11e423d87050fee 0x10923fbc0a7093a 0x1a0e0cf819d0d06 0x104601584110559))) (q (q (w 0x108e1fc82b70845 0x2aa452c46d06d5 0x83a004c00b0012 0x45a453c0ad03be) (w 0x28c3e948a982ee 0x22ae04e80b88fa7 0x1fa605387e910cd 0xfc2456c33b0b85)) (q (w 0xcc05946cd8d9a 0xe32059c20d0416 0xec1c648af8082 0x12941e684c09163) (w 0x3de07b80dc9167 0xb022fac5f50985 0xf3c31848b58a5e 0xd0c17a48b7879a)))))))) (q (q (q (q (q (q (q (w 0x12ca45cc3470687 0xf9245dc6c908ae 0x179a45ec3e705f6 0x10e43c248bf88ba) (w 0x14540df86308f0b 0x52421d842c837f 0x1740b6442d87fa 0x134427248c18892)) (q (w 0x23161e784c69187 0xbc2463c04f0179 0x9243cc48c989c2 0x1e6a465c27104ea) (w 0x42c0fa48cd86c6 0x234624084b2919f 0x2da469c0ff07e9 0xb4c1c648b19162))) (q (q (w 0x7bc20548d58f56 0xe0a0f7c28906da 0x7c2205c3cf0566 0x67c23048d7821e) (w 0x203611a880c91b3 0xdf246dc2851191 0x10b246ec2a1014a 0x14ac160442d8926)) (q (w 0x4cc39048df8a6a 0x75c099820a8e43 0x238e05788c891c3 0x1f5a472c0e70cfd) (w 0x110c25047d7891a 0x23a6021826091cf 0x11ca45ac4e11169 0x2b41c248eb897a)))) (q (q (q (w 0x23be04f80ba91db 0x23c6014808b0019 0x14d23f4c1e30fd1 0x23ce26b83af076e) (w 0x180247ac6570415 0xe0410848f780ba 0x5f40c1840691f3 0x23f6099868e91f7)) (q (w 0x1dbe099876f0959 0x58a313c4d50c4d 0xadc36b48ff8212 0x230e461804a8daf) (w 0x1bd615e80af0de9 0x240608181d503f5 0x2da3c9c79311e9 0x23d23e6c3910f9a))) (q (q (w 0x4cc127876f11f2 0x240e02082d291f3 0x2262482c0a703f9 0x1ba43d549078216) (w 0xa0c375490981e6 0xfe01f82d28dd7 0x1302485c28906d9 0x109a486c3cb08ba)) (q (w 0x6ec0b1490f8e7e 0xaf438f4911820e 0x4c426b4913826a 0x133c25a49158a1e) (w 0x9441258510922f 0x18a63c386289233 0x246e0fb81050a91 0xbc248ec0cf04e1))))) (q (q (q (q (w 0x119c212491f864a 0x248e06786629243 0x10960d081a50849 0x7c2492c0a50175) (w 0x55e137868502ae 0x249e059800709d9 0x2382345c3a90d15 0x1741304929849e)) (q (w 0x1836144860c9257 0x1a52496c0eb1045 0x135a497c80d08e2 0x40c31549318136) (w 0xc401b81609267 0x8dc48c49358582 0x334137493784ea 0x2bc270493984e6))) (q (q (w 0x88c110826e9277 0xaf431441e183c2 0x18a649b82728447 0x24641e788d90f2d) (w 0x1e6249ec50f126f 0x11dc1f44937926e 0x4cc45388c8927f 0x1d2624987489283)) (q (w 0x57c0b1819b027d 0x251601b815e9287 0x1d0612084cd0e81 0x45c0b0816f027d) (w 0x1d7a0b7c9431152 0x1084261475f8482 0x1e64135815f094e 0x9ba4a3c4fd1152)))) (q (q (q (w 0x45c239817d097a 0x5840b181e1083e 0x137445a84fd128e 0x88423941178646) (w 0x129c3cb8271083a 0x7860dd87991232 0x137428184fd02dd 0xa1445a422189aa)) (q (w 0x23e4108813105e2 0xe1c19183cd049e 0x22a40b0494786a2 0xb643f3494982be) (w 0x1e64314494b8026 0x131a4a7c783129b 0xaec31849518842 0x24de0dd893692a7))) (q (q (w 0x43e119810f03ed 0x1314263839b123d 0x246248fc4dd1232 0x344025826f1222) (w 0x139c3cc894f01ca 0x24463c182f10a62 0x6244aac85d0019 0x23124abc08301e6)) (q (w 0x165c249821b048e 0xe0c15d85b3064a 0x1e840ae495986a2 0x82412a8511020e) (w 0x13044628467094e 0x1384178832512b2 0x16bc2d4895709ba 0xa4c1a88383006a)))))) (q (q (q (q (q (w 0x1ba44aa47a18512 0x85c24985c101e6 0x255614485a503c6 0x25542cf87110bb5) (w 0x91c12787b50106 0x244419282bb118a 0xe0c01a82ff0f42 0xa2414985ef06a2)) (q (w 0xdb41b583af0b26 0x1d042ee471186a2 0xea438885930802 0x11ca388c35106d6) (w 0xe6c45982c1083a 0x39402547a185de 0x19ec15d894f02de 0x149c27f84e70f42))) (q (q (w 0x147c29285230a02 0xbfc3f38297010e 0x5ba273c383006a 0x143429a84f70a0a) (w 0x1384056816e8a4f 0x244617884ff0a12 0x253e15982d9056e 0x25563f389570b51)) (q (w 0x255e23982071291 0xb6415b83af1221 0xbfc2c489550566 0x14240b74911806a) (w 0xfee1fd853309ee 0x21c16c82b708e6 0xd431187b509ce 0x2b427349558706)))) (q (q (q (w 0xe0c01a82ff0fce 0xbfc4aa839b129e 0x16ba273c383006a 0xe0c2f784e71222) (w 0x25442d944e786a2 0x84c10c82470926 0x10ba488c12b03c6 0x4cc2d984390cb6)) (q (w 0x16a448885970412 0xe0c15885890b62 0x254a217c12b06a2 0x143c285813f0f42) (w 0x131a09fc1710a06 0x4fc12788f90fda 0x1e0c0dd87990a5a 0x58c0af819b085e))) (q (q (w 0xc14580130032 0xe0c01a82ff09ce 0x149a09fc5ef06a2 0x21c1fd84730736) (w 0xe6c4ab43fb8442 0x14da217c53309fa 0xe6c16084730a5a 0x19dc3f342ef85de)) (q (w 0x139e4a582b70266 0x142e14582b31191 0xd441b5813f06d9 0x107c4a4413f8e22) (w 0xe6c292847309fe 0x1f9c33d8297010e 0xa02293c03505fe 0x196e07f84cd0482))))) (q (q (q (q (w 0x58c0d985930bba 0x17bc29386778032 0xd441c182bb056e 0x11cc20e88b28a4f) (w 0x252c33d80870736 0xadc15d85270026 0xd441c1803505fe 0x13fc0b740878bde)) (q (w 0xa5c28f85250a02 0xacc1fd42bb8cee 0xbfc1a882bb0516 0xe0c04388e9006a) (w 0x2312043c5ef06a2 0x81c17788df064a 0x1f9c00c815f0412 0xd405684e71296))) (q (q (w 0x137421742bb85fe 0xd44145850b09c2 0xd405684e71296 0xe0c04382bb05fe) (w 0xdb409f85ef06a2 0x21e388835106d6 0x21a09fc4e1123d 0x21e1a8836b0766)) (q (w 0x85a0a7c14f0861 0xaee23a84a30f22 0x97612c825d02e9 0x25c47942ef842e) (w 0x4400a81628737 0x131c192839a87f7 0xe0c01a8085049e 0x2c220ec5ef06a2)))) (q (q (q (w 0x2141fd879909be 0x1074217c7b5006a 0x21c04285b50f06 0x17bc1a88383006a) (w 0x1bc426685dc89bf 0x137c1a883670482 0x1ed226fc1ed010e 0x24e2273c383006a)) (q (w 0x14063c1824f0f32 0x16d2292c28505e1 0x21426e84e70a02 0xd426f8369002e) (w 0x21c2f783510706 0xd4427344df83da 0x3fc18b44e78bde 0x14063bd859f062f))) (q (q (w 0x21a0dbc1b70a1d 0x137e26f81ed1136 0x252428582090ca5 0x137427e8289050a) (w 0x17bc1a88383006a 0x41411981f68a4f 0x58c13486568cef 0x4c00c81f503ee)) (q (w 0xdb433b82ff027e 0x21401a842e827f 0x10c29342698f06 0xc9400b80b5116a) (w 0x1074263836901e6 0x214134824f11f2 0x21c2c68589011a 0xd441c1803509be))))))) (q (q (q (q (q (q (w 0x129417842698bde 0x107626384c5064a 0x139c0ed880d0b69 0x142c1298652885f) (w 0x42c08287e70be6 0xd40eb80ad0c56 0xdb417f85ef0706 0x10bc329c35106d6)) (q (w 0xc09f85b4885f 0xe0c01a836b085e 0x9a404c85ef06a2 0x5c1448220827f) (w 0x9a632686b68443 0x149a217c08704ce 0x149e1a8838305b2 0x10be26f842f027d))) (q (q (w 0x14ec0fb818308a5 0x42432941838216 0x120417744538c56 0x115c25b85a508ea) (w 0xbbe26684bb0bc6 0xbba25dc25f04f9 0x7cc08582ef8456 0xea427381db03ea)) (q (w 0x7da26fc35106d6 0x137c084829305de 0xd441b583a906da 0x1d446142ef88a6) (w 0x4142f9407582c6 0x264177445383ae 0x114a09fc42f027e 0x4fc2ee42ef8216)))) (q (q (q (w 0x21404b87b4827f 0x17bc1a88383006a 0xc7417c833c885f 0xda41f180e70a4e) (w 0x13841d986ab0a82 0x2141a88383006a 0x236218ec42f0bde 0x131c19285310aae)) (q (w 0x1d2c10481330762 0x541fd815f06d2 0x10bc18e8011002e 0xd441c185ef010e) (w 0x87c2624087827e 0x1a54043421f894e 0x6da043c13f06a2 0x230c0af413f837a))) (q (q (w 0x135c287813f0336 0xadc16c8220836f 0xdb417f87e6837b 0x424315422186d6) (w 0x14941b4431d8136 0x114e07680d6867b 0x142a262c1d90f31 0x251226fc2850572)) (q (w 0xbc0af44e78062 0x139e27383870066 0x8d440684c504dd 0x19dc17f85311232) (w 0xd4404c836b06da 0x131604383cf079a 0x17742da886b0b49 0x131604384c50792))))) (q (q (q (q (w 0x142e20c802310e9 0x7da292c23304dd 0x222293c1050472 0x8c406582ef015a) (w 0x75c0f98881063a 0x226315835106d6 0x32e10781331169 0x4cc47084bf0851)) (q (w 0x131404c8088863b 0x32e1c080ca8113 0x131615c804705b9 0x5ba214c1330851) (w 0x5be1c386ff05b2 0x167c2d787810b19 0x15061e4808685b3 0x38407b83a50fdd))) (q (q (w 0x39431440f780ce 0x3dc38a85730c53 0x78c079870d001a 0x18a207bc5a50bc6) (w 0x24643cb46298382 0xe1c0dd87990842 0x2c44a1816302be 0x141c00180190026)) (q (w 0x194e35a800c8007 0x3dc2b680ef0fa6 0xea404483c30b26 0xc27080830c52) (w 0xd44298851709d6 0xbfc04383cf05e2 0xdac1b68087073a 0x148c27e400386a2)))) (q (q (q (w 0xcc16f8949052e 0xc8c18f8387005e 0xcc1c340f78002 0x13f415c80471292) (w 0x407b85310cf6 0x9f43fe828081ef 0xc7e2da824101e2 0x1774275c4cd0b69)) (q (w 0xc7e2c985a5063e 0xc7a35bc03d0fd5 0xdac17f80f70006 0x21c044836d073a) (w 0xe04383c906a2 0x21427e850702dd 0x1ed40de838682df 0x14c40b7801706a2))) (q (q (w 0xd4400b828501ee 0x6f623e841282df 0xb0408b81e102c5 0x14a431483870096) (w 0x135426e87b509ca 0x24408184e709a2 0x78c1e7808d03fe 0xf3c00b816f06a2)) (q (w 0xe6a025c5a5079a 0x40c27381178122 0x78c046835103fe 0x5be2d2835106d2) (w 0x5ba0f0c4c5022d 0x12e2c983cf0096 0x9a428088730b5d 0x224043804b011a)))))) (q (q (q (q (q (w 0xe04383c90006 0x12e41f80d104e5 0x1d1a0b7c8330b11 0x24dc0b14269815a) (w 0x155c27080190026 0xf3c07b853105e2 0xc7e12788f904d2 0x104e0ef88eb04d1)) (q (w 0x138400c801302bd 0x196c2da447d914e 0x58c262c1b30bba 0x104c27080190026) (w 0xbc423e81330a6e 0xf3c1a880f70a62 0xbfc1ce8593063e 0x4e1a8836b06da))) (q (q (w 0x3de00b84df1169 0x4c418fc0311291 0x4c418f8386873b 0xc7e27c84d5015e) (w 0x1382272c2850581 0x9a44a382110262 0x6ec49e44f9849e 0x135c26e8939036a)) (q (w 0xc7c2a884f9015e 0x93c1348351002e 0x34c48e455191f2 0x93c2a883690de3) (w 0x224001801306a2 0x5dc0e14551810e 0x77427d8771027e 0x2204273839d126a)))) (q (q (q (w 0xc7c29480f709be 0x14c207bc01706a2 0x104c29b852d09ca 0xf341a880f7000a) (w 0x3de0098381079e 0xe1c05780850735 0x21c1e780890026 0xd440aa800306d2)) (q (w 0xfee26283fa8737 0x13ec3b881770a1d 0x139c1ce893503ba 0xc7c45a85291102) (w 0xda41e781e107f6 0x15441cd838106a2 0x21c04480030026 0x224009809102aa))) (q (q (w 0x7860aa80870006 0xea40f0816f0b19 0x2241e1835106d2 0x5be0aa80870aa2) (w 0x230c0ad853d027d 0x5e4229415b89ae 0x129c11281b7027e 0x56c4a4820708e6)) (q (w 0x1c27984d71152 0x61209fc4d109ee 0x1942888075019a 0x12f4105812d02b2) (w 0x1d626e8473094e 0x57408187770b69 0x3b20bcc1d5040e 0x5f403280d700e6))))) (q (q (q (q (w 0x58c0b085f3025a 0x11cc03a84a7044a 0xc04181813f02f2 0x23417882f9050a) (w 0x1c27984e106ce 0x14cc2c98017010a 0xc7c27084e909ea 0x3dc1c38085015e)) (q (w 0x4c1a8816f002e 0xf342a880890006 0x1e0aa8087079e 0x32c10584bf0851) (w 0x16d4120820103aa 0xa140ad815d0206 0xf34046855105e2 0x13dc4a4847d079e))) (q (q (w 0x4cc45386f509a2 0x2240098017000e 0x164c0aa8003010e 0xda2032c1550112) (w 0x4cc37a8065022e 0xd4400983cf000e 0x5540018089010e 0xe0aa80870792)) (q (w 0x1ed2003c1550a81 0xb041c34013810a 0x1ce249868880cb 0x38203ac7bb02bd) (w 0x97c10982170d6e 0xf3446f408583c6 0xd44048836a8197 0x165c03985b281af)))) (q (q (q (w 0x135c489880f0b12 0x35c1e683cf0a6a 0x2240438293051e 0xdac046800302aa) (w 0x1ce1a8836906a2 0x14056894100c9 0x4cc19180ca80cb 0x1405688a7070e)) (q (w 0x95445b400586a2 0x139c0ee8211020e 0x135c05788810262 0x141e683cf0a6a) (w 0x1a641b48293051e 0x554043835100e6 0x9c0c340058006 0x1d042cf82d90ebe))) (q (q (w 0x1632039c0f10a02 0x35e03980cb9066 0x3b605c809d0019 0x3cc07bc85d0312) (w 0x35c2c486970b5e 0x1f242c340d78802 0x1ce07880730b1a 0x3cc1b6808d0f95)) (q (w 0x16242cb85af03c6 0xd441e480d700e6 0x55404383c30112 0x141d480030802) (w 0x35e08b836c80e7 0x41e440890109cd 0xa4c144806509ad 0x14ac083811706da))))))))) (q (q (q (q (q (q (q (q (w 0xe641a883b70a6a 0xf3c0018073000a 0x32c1208155010e 0x141d483c30112) (w 0x16d40aa8087000e 0x2d4077856c800b 0x167c0f185550c52 0x24426b406582aa)) (q (w 0x78c0ff810309ce 0xf3c29a82930b4a 0x2341e68369051e 0x21c001835106d6) (w 0x18a42b0407382aa 0x14c4039858b0cca 0x23414783cd079e 0xd441b5869906d2))) (q (q (w 0x140018089010e 0x133c25b407382aa 0x37413283a50cea 0x34077806701c2) (w 0x18a404e80a30ada 0x167c1db853100ca 0x1961d48267092e 0x15ca065c1e30f95)) (q (w 0x274051800d0d6a 0x18a407985a50196 0xf0c03283b70a62 0xe6400380030802) (w 0x55404383cf00e6 0x5540448593000a 0xa3c47184f8800f 0xf3c1e680030526)))) (q (q (q (w 0x141278269010e 0xdb2001c00702aa 0x93c00183690de2 0xe1a88005000e) (w 0x9fa002c1d71101 0x46c0b64007838a 0x9640e240659062 0x1cd2039c28104fa)) (q (w 0x1cc11d8729038a 0x1bc1a280e080e7 0x21e3ba813a80df 0x4f2044c43b1071) (w 0x8cc28840cb883e 0xae41c34107845a 0x47c044411b815e 0x16a2044c2830d2e))) (q (q (w 0x32c239413b90e2 0x99413181748197 0x56e1328674827f 0xf920b1c09b0025) (w 0x5be2ff808d0d72 0x5e62c688770bb1 0xe0c0c2c0890e2d 0x61e16a835106d2)) (q (w 0xd4415984df01ad 0x78c43240d7875e 0x2194242855a8313 0x3fc07b41b78882) (w 0x15dc44d84d30afe 0x216405c41e18006 0x68409e42078792 0x15fa112c8a704d2))))) (q (q (q (q (w 0xc0468207062e 0x2b437f8224840f 0x141c2bc811b09c2 0x3c429882f1010a) (w 0x1602042c3c3079a 0x35a112c2b70e92 0xd41128579015a 0xa2c04285ef0706)) (q (w 0x81c1b6836b05fe 0x15dc0f0857d0816 0x21600183510af6 0x19d40f0c1411111) (w 0x22c06f42078eda 0x46409f863d001a 0x8960f186a10e72 0x83c25e82550195))) (q (q (w 0x3e403940cb841a 0x138419e4073899a 0x13c30540f9822e 0x28c04e83c9001a) (w 0x3e212cc085101e 0x3207cc0970122 0x3e43688433017e 0x1afc2d483510236)) (q (w 0x225c10380bf8b2e 0x16bc07983cf079a 0x56c31e411b8792 0x274051800d044a) (w 0x16cc05686fe82b7 0xdb4145808909c2 0xd442ff83b705e2 0x165c16a83cf079a)))) (q (q (q (w 0x34016813b02b6 0x46c046809d0146 0x21412c85af01e6 0x96a044c3c90786) (w 0x46e40c82810396 0x90c11d81c50e49 0x16240adc4cd0236 0xf24044858d0c9a)) (q (w 0xecc0b74089810a 0x28c463800c82df 0x214078880f013a 0x5bc07985ae838b) (w 0x2fa112c1c50112 0xebc44b82070816 0x1afc2d48351030e 0x21404481c5044a))) (q (q (w 0xe0c16a8184817f 0x2341a8813b06da 0x2140e28225017e 0x5bc32640bf8112) (w 0x2240b7858c830b 0x16240c2815b017e 0x2160428089017e 0xda2044c0030b05)) (q (w 0x14b414882c101ae 0x140c283851709aa 0x10840d18037027a 0xd441c385f50422) (w 0xdb400882dc817f 0xa2c46d40d78516 0x5bc07c836c82df 0x14242ac846081f3)))))) (q (q (q (q (q (w 0xc9421081a3027a 0xc12784c711ea 0x17bc1a88383006a 0xf3400180be827b) (w 0x2fe1278269079e 0xb720c2c6bf0b31 0x61e15c8387005e 0x81c2cf80f30309)) (q (w 0xd9c08b8187030b 0x2241e783c906a2 0x1c6433a876c830f 0xa242d2817901e6) (w 0x2241e483c30347 0x6141a8818706d2 0x84a0c3c0890792 0x68c0c241c5827e))) (q (q (w 0xf0c1a8818706da 0x4fa0c2c0890792 0x19d431e86a10232 0x28c04e800d030f) (w 0x10ec0b441a383c2 0x68c2d241e18296 0x18f41328186844b 0x23dc2cc4187801a)) (q (w 0x6120c3c1870b3e 0x3e20c2c089044a 0x214127826906a2 0x20542df40f9815e) (w 0x8ac35c827084b3 0xda414782591016 0x25c27082f1022e 0x3204bc0af06a2)))) (q (q (q (w 0x9c40718117912e 0x964219880b0456 0xbc4270800f0526 0x25c2ff836d05fe) (w 0x93c134808906a2 0x21405f80f9015e 0x25e1e683cf030a 0x5a42ed83f710c1)) (q (w 0x47c22381e1082e 0x13c2e186010bb2 0x13841498283001a 0x17fc1b682ff05e2) (w 0x25c046809d0146 0x9a41c080af01f2 0xf3c0c2824f017e 0x2141a883c9079a))) (q (q (w 0x2fe21780978112 0x2d444b80550019 0x5e60bc859e81f3 0x1ed404180f301f1) (w 0xf9a07cc03502f2 0xa2416b80f90d72 0xe0c05f836d0516 0x22404b85ef06a2)) (q (w 0x166207cc089044a 0x5e612c8877102a 0x100410388150d39 0xd4405f836d02f2) (w 0x166205fc0f90112 0x1a340c3417990e2 0x3e405f809d0146 0x25c09e80850112))))) (q (q (q (q (w 0x187c042c593010a 0x25e03985b28113 0x56a05fc15b0b2d 0x1cc09d40f981e6) (w 0x39419f82de827b 0x5fc1c380d5005e 0x4540b784df0186 0x20340fb81db03b2)) (q (w 0x2140018351046a 0x145c29f83670792 0xbc427f851909e6 0xa2c1e783cd05fe) (w 0x1cc2da402f8512 0xadc43f80968187 0xbc06140978562 0x88c2e040c38112))) (q (q (w 0x64432867b09ae 0x20340fb81d503b6 0x14d41b38085046a 0x21c4061813d05fe) (w 0xf3404483cf01e6 0x3563b2826e8187 0x4560878919116e 0x30e061882d0109)) (q (w 0x169406183c90bb9 0x2fe07980be8187 0x76400c8115052d 0x8d440681f708d6) (w 0x14c41b38085005e 0xf3c17f850d0a3e 0x13343e3402f879a 0x3cc2bd871904be)))) (q (q (q (w 0xbc34941158af2 0x224061857f022a 0xc1a883c30792 0xecc2cf402f810a) (w 0xd411a85468187 0x1b4208ac3510706 0x1cc16a8351012e 0x3fc2da407386ce)) (q (w 0xe0c08a8073027a 0xbc04283510bde 0x4542f740738112 0x6da04bc085005e) (w 0x1a542ee41158c96 0x13c006413d86a2 0x1cc09e808482b7 0x22404b80be80e7))) (q (q (w 0x20b403980c300e6 0x58c1b64073810a 0xe0c01a8085012e 0xbe01785ef06a2) (w 0x133438e87290f89 0xbc2bd80ff0202 0xea400180730af2 0xbe1a880850d26)) (q (w 0xd4401786950afd 0xbe0018073010a 0x11cc29981ef11ad 0x12f41298171060a) (w 0x83428185090342 0xe0415b80cb041e 0x1ce1e781d706a2 0x5bc17882fb05b5))))))) (q (q (q (q (q (q (w 0xe1c06b80ad09c2 0xd44002800300e6 0xf3c1e68085005e 0x11cc20f82c080e7) (w 0x83428384bd0a5a 0xf3c1c080cb041e 0x25e0eb880c8113 0x7d417f80191191)) (q (w 0xe1c056809906da 0xf341e780730112 0xd4400281d70006 0x1072001c02f010a) (w 0x138426b850f04aa 0x7d410f801902fa 0x157c1b382ff0a8e 0xc30385ef015a))) (q (q (w 0x2141a8800503ae 0x2141a88693005e 0x7f438d86748007 0x1652002c1e3011a) (w 0x16002802f87da 0xf2400282070b19 0x161e1808d0006 0x17a440a85ed0b89)) (q (w 0x1400183510312 0x123c3444005811a 0x16046800500e7 0x14017868d0b19) (w 0x1dec2db40058006 0x164c0468073011a 0x1fe2002c003000a 0x78c40a85c50f66)))) (q (q (q (w 0x6242f488770bca 0x1a22017c1a30006 0x78c10c814710f2 0x7f2017c02f091e) (w 0x111437240738cea 0x132431b872f0b16 0x14247868d0b1a 0x216001802f0b2a)) (q (w 0x1cbc22284490d35 0xc2ca83510996 0x1401780850b12 0xbe1a8890a800b) (w 0x5d2042c0030bd5 0x19d443d87070d52 0x2260b4816d034e 0x54a05fc25b1031))) (q (q (w 0x7fc0d3886f0082 0x17422488c102d2 0x30e31b848b08f6 0x17742e183511049) (w 0x11ec06bc7bf0197 0xc2c420410183fe 0x1d7409ec6c90966 0x13240b1c7bf08ea)) (q (w 0x234065817d86a2 0x212065c5e30202 0x3942b640d781ae 0x4f41d488a08203) (w 0x1a342ed417f8992 0x40c3fc85b302fe 0x904042848b08ea 0x594304417f8c4a))))) (q (q (q (q (w 0x1a342de84c90942 0x1894120817f0b52 0x35e04280cb01ae 0x1a342d484cb017d) (w 0x7e40be802f0b7a 0x32c08c80d7011a 0x1a342ec402f810a 0xbe01785e2817f)) (q (w 0x56a044c11f0111 0x1114219808900aa 0x1772017c085005e 0xabc15884c90d5e) (w 0x22425080c3023a 0xd94017844900ba 0x210a002c085000a 0xa4155402f8916))) (q (q (w 0xe1a014c417082a 0x4640ba4089857a 0x30e0fe820303ca 0x17b2002c0050b25) (w 0x18d42d240cb86a2 0xee41df82f481af 0x9f422b825a82fb 0x94406a417f896a)) (q (w 0x61636a800c81ab 0x179a0a9c1a702a5 0x2640024187887e 0x68635980048313) (w 0x7d4110801906d9 0x8ec12d80068347 0x1e078811b0486 0x115414e81bd0965)))) (q (q (q (w 0x21426485dc8237 0xfb42ed41a18342 0x5bc1b641a78b46 0x1ffc05780ad036f) (w 0x141a883cf079a 0x61c25041898312 0x35c2e181890196 0x32e0d080850c0a)) (q (w 0x35e30280070b51 0x183a0c3c1a1000d 0x61c04c84a11216 0x35c24b815506a2) (w 0xbba002c0050342 0x2bc0d140d78212 0x42c30a40ad815a 0x2260578088830f))) (q (q (w 0x8ec39281c900bd 0xc741c141898486 0xea440e84b68343 0x6f60f9836b0456) (w 0x1efa0f0c1a90c89 0x1bbc02f41ef8916 0xd440de405f8312 0x68a0c4c09903ae)) (q (w 0x16c20d1c89d03ae 0x122c1a8890b086e 0x2642d984990b52 0x68c15b81a0837b) (w 0x2240998099114e 0xd440c4857b037a 0x12c43794089800a 0x1b8c451813d08b2)))))) (q (q (q (q (q (w 0x167c2cc80ff0886 0x12843ea8475091e 0x17c05e418986a2 0x167c07f881b0dd2) (w 0x62416a81ed06ca 0x1404c86b3110a 0x18d42cb40058112 0x223a002c089000a)) (q (w 0x128422184590316 0x12dc25a858b062a 0x9042c9405f83fa 0x11d423d805f0113) (w 0x17e002808d0faa 0xd4423a875d096d 0x1402f80890faa 0x16443ca858c80bf))) (q (q (w 0x1cf4450858e8313 0x62407f817e8317 0x12dc1d4818b081e 0x1f54245847506a2) (w 0x16d4002805f0112 0x17e26585b4800b 0x193c29d4005800a 0x634093417f83ee)) (q (w 0x62607884ba824f 0x2120c5c25d0a39 0x3c438e4005800a 0x6860cc891a831b) (w 0x120d1c29d0d01 0x25c2d041bd8d1a 0xecc24c85bc83f3 0x18d42cf42078bfe)))) (q (q (q (w 0x17fc1d985db1252 0x81e04c8207000a 0x1682110c65f0009 0x88411a866307da) (w 0x160c04c8207000a 0x88609f851c840f 0x140de865f0bb1 0x88e04c82070992)) (q (w 0x1324111868d0afd 0x1522103c005040e 0x2b43ff422384a2 0xfb42cc80ad83ae) (w 0x141a888e70b7a 0x89610381bd0802 0x89212cc0d703e1 0x21b42de42258132))) (q (q (w 0x96c056859e84b7 0x10040028351037a 0xd400940ad8992 0x89404c80ac8027) (w 0x1b2201ac593040e 0x1372056c4b30616 0x6f42ee42078516 0x126c1f681f8837b)) (q (w 0x6f41a880051216 0x25e04b81a683f3 0x25c2f683c31009 0xf840fc85ff0752) (w 0x2640028351037a 0x69e34685dc812f 0x164c04b84c90379 0x941894035806a))))) (q (q (q (q (w 0x25e24687be804b 0x1c320fcc4910f09 0x5ec2a7422583c6 0x96e1eb890882f7) (w 0x1a0a005c00b00dd 0x120415d406f826e 0x1284206819484c7 0x12cc23c83750622)) (q (w 0x132424e8475077a 0x2e179800a832b 0x58e1a881630379 0x58c0d3c4c9034d) (w 0x140d388e7000a 0xca421541638b86 0xd4448580be834f 0x19d435140bf800a))) (q (q (w 0x2fc39987f1027e 0x1a342cf40bf83c6 0xfb405fc005017e 0x274005800c84d3) (w 0xee41df80b905ea 0xf0c07986df07e2 0x11ec24585a30bda 0x2fc26482690f7e)) (q (w 0x19bc2f340bf86a2 0x128213fc5dd04d3 0xb543df848b089a 0x3b2145c1bd0992) (w 0x3f4076c7d30d6a 0x103c115883f0e2a 0x2fc0de84c90516 0xd40b18583000a)))) (q (q (q (w 0xd40658004806b 0x12a41dc813c800b 0x160028084806b 0x2e2042c05105d1) (w 0x8f436940bf81de 0x1404688728197 0x19d40614005837a 0xee41e983f08187)) (q (w 0x58e02e85c2827b 0xd020bfc10b02fd 0x43e08781f70222 0x6f61dd83c105e9) (w 0x1ca2013c02706f9 0x16c20d0c22b0342 0x19ac1f3423d846a 0x13841e482f10517))) (q (q (w 0x872147c3ad076a 0x7cc12e814d03aa 0x124c11582430e52 0x97627387b48487) (w 0x1b4070832b00fd 0x115415284188523 0x9f40f082808527 0x8bc11b851083c3)) (q (w 0xd5c25283a08503 0x8e42884297879a 0xa3432042ab8462 0x7ca088c111113e) (w 0x10d41c1428d83b2 0xabe26385f108b6 0x8cc0fb817704e9 0x83c01b83888567)))))))) (q (q (q (q (q (q (q (w 0x116c30d4037815e 0xaee43f842d0562 0x154a15ec2a505e9 0xe2430c869f064a) (w 0xe140d285f08583 0x1e62160c2c10c32 0xb6613a82710496 0xe0a177c35d0579)) (q (w 0xf341ab82c10026 0xb0600a81f08027 0x1dfa17dc35911d9 0xbfe45e83e70e9a) (w 0xc0e12a812d0d09 0x9ba182c3b50c61 0x2192111c6770446 0x352137c1f303aa))) (q (q (w 0x3560f9891b08d6 0x9bc2c1800d005a 0x29404f808d046a 0x19c438a858284df) (w 0x1772185c0e301fa 0x782137c26f10e6 0x16d407f84cd0486 0x90e137808d077a)) (q (w 0x32137c4930fa1 0x121c3e0826f003e 0x1774121872706be 0x20d42d242438b26) (w 0x90c439808d04df 0x1a603480788627 0x16d418ac4cd03c1 0xc5218bc6630456)))) (q (q (q (w 0xc5c2bc85970342 0x3cc01680bd009e 0xc4c1de8243001a 0x21cc052809f011a) (w 0xfd418385f68343 0x6842c942439066 0x2be057875a8343 0x5fa0d0c1a10bb9)) (q (w 0x139c464417f811a 0x5c14380130816 0x150c0fb847103b6 0x1372009c10b0cd2) (w 0x218a00bc08f012a 0x6842e642ad855a 0x5c1554313800a 0x173218bc0af002f))) (q (q (w 0x75c334431d800a 0xc8e3fb84a0863f 0x1daa192c095113d 0xdd219ec1f703b6) (w 0x321a0c3bb06ba 0xccc1ef4351813e 0x1d8206fc0df01b6 0x17e41c281f3069e)) (q (w 0x36c1d180e08667 0x1c0a06dc06b0522 0x165a148c0f1014e 0xc5c3154367846a) (w 0x219a18bc1d70606 0x78c3f487c10056 0x2004156436d814e 0xc1c17a42ad877a))))) (q (q (q (q (w 0xef407f83f5006a 0x340268068806b 0xd2c04f81c900d3 0xddc012823b0e52) (w 0x12dc45d87fb1002 0xbd4254835d0682 0xef407f83f5060e 0xe0607f86cc804b)) (q (w 0xe0401a4387877a 0x11fc1564035877a 0x2b61de80ad060e 0x1de414388fb0a95) (w 0xfe408586870cd2 0x17b410485f0855b 0xbc2104c6d70dee 0xa5c1f18339066e))) (q (q (w 0xbfc06380cf0703 0x7c400a84e109ae 0x75c01b82fb0cc6 0xd5c22e82ac85ff) (w 0xab62f6842308e2 0xfa21ccc2811195 0x9ca1cdc339076a 0xe64126839d836a)) (q (w 0x1d34298894c849b 0x22f41f3866b0733 0xe861e4878301d2 0xddc05b835f00f5) (w 0x9441ce43a391ba 0xe7601080b684a3 0x2bc17d825304b1 0x1da406b425983ae)))) (q (q (q (w 0xbec12c81f1015e 0x63439440af83ae 0x17e404a825c831b 0x7dc23881d703b6) (w 0xb9212cc10b0cd2 0xe642c1425d8c86 0x1e0c1f388bd0cd6 0xe9607483998792)) (q (w 0x8ac057818d0b49 0x9042c185930792 0x5360a68212831b 0xc5a0c6c18d0b69) (w 0xdc17d821f01ae 0x2be1e480af03ae 0xa442c940d78b06 0x6340c485a501ae))) (q (q (w 0x13400640d78b6a 0x3a41cc80d68313 0x1ca206bc5dd01ae 0x35a0a6c277029a) (w 0x99c0c6c3e11126 0xbfc1568012843f 0x25414a40138792 0x152a13bc1830a86)) (q (w 0x14ec23582fd0f12 0x9da148c239119e 0xe8c3a840138026 0x121c07884b906f6) (w 0x90448282030902 0x9de002859309de 0x9dc0c180d30025 0x14c429a854d0a42)))))) (q (q (q (q (q (w 0xea400285e30cd6 0xf9445e8583075a 0x35c24b84cf07ce 0xa5c148401387c2) (w 0x34406680c907c6 0xcd403e40cd84b2 0xf8c17a81c90e5a 0xeec1e080cb0406)) (q (w 0x13bc13b82410752 0x16d42b980cd0b26 0x38c2c180050bc6 0x150a009c01301ce) (w 0x1f60858669067a 0x72425c81911061 0x34e0b980f4819b 0x24ea009c3c90025))) (q (q (w 0x17e401b417385f6 0x5ce17d84e102e6 0x9d2009c3a50025 0x246a0c1c2370376) (w 0xd6415584d70582 0x1bdc097803308e2 0x16920c8c6d70bda 0x4ac09985f10e26)) (q (w 0x6ee1e486d70bda 0x17c426081a508c1 0x115c11041a588d2 0x179c0a682630972) (w 0x16d405781910b4a 0x79406682028323 0x13bc12089050902 0xcec2b981910b26)))) (q (q (q (w 0x972066c5b5000a 0xdd4006834f00a2 0x170c14f88dd0c42 0xa2c29a8531019a) (w 0xcd41f283ad0752 0x4c2c183c907ce 0x22f20c8c3e101ae 0x3d20c8c1910792)) (q (w 0x90448280f583ca 0x17c40f982470b26 0x2bc2d2422188e2 0x536120814d0b26) (w 0x2d4243804d1005 0x9662c984ef120a 0x2bc0f981db0161 0x179c276814d04b2))) (q (q (w 0x17b41c285190572 0xed4110840b0706 0x141d680d1019e 0x2c6073857301c6) (w 0xce429880cd0a69 0x30406f40cd866e 0xe5c0e78297048e 0xdfc05883e3019a)) (q (w 0x692058c0e307c2 0xd5c29885570376 0x2d40f381888183 0x164c277800f120a) (w 0x1472007c0af02e6 0x3d2066c25f01a6 0x164c20e8905048e 0x3342d280af001e))))) (q (q (q (q (w 0x3041c185ed0bce 0x12bc1f18339066e 0x39c2b980b10752 0x64400980e3000a) (w 0xf241f080d70b06 0x2374329400f831a 0x1b41ce40af8c42 0xf041f182f5066a)) (q (w 0x15cc02d80af0752 0xd041e480e301ce 0x64400985c3053e 0x21c1c4400f801e) (w 0x4e2f682b708da 0xf92007c21f001d 0x1522043c3c5075a 0x8d433882b3036a))) (q (q (w 0x164c046802d0163 0x237441e837d001a 0x248a060c621053e 0x25408840cd81a2) (w 0xf9414785e3019f 0x344064838081a7 0x178c19282ff02e6 0xdc17d80d303ae)) (q (w 0xc9414740c983ae 0xdc17d83e50bc6 0x58c05e40d183ae 0x3c06480d101c6) (w 0x9e2064c4ab0b26 0x18fc2fd40d18e52 0x16407d80b501a7 0xf9c19d85a50ae6)))) (q (q (q (w 0x35c0b1826081af 0x16406d80d081af 0x39c2b9825f03a2 0x36e07183e10b4a) (w 0x35a06fc0e302f1 0x324007837f01b6 0x22f40b982f08193 0xf941d683e7066e)) (q (w 0x33c11e866281af 0x19ca067c0d7012a 0x540ce81770492 0x198c0f8827504e2) (w 0x3a409d40d783ae 0x13bc06140f581c6 0x71c06780c38b26 0xcec2b9805901de))) (q (q (w 0xcd4064800f000a 0x3242da40cf87ce 0xdc11a80d68223 0xde08882fb03ae) (w 0x35e0b184ef0175 0x33c01b800f000a 0x133c0cb88d0806f 0x3bc0e688650102)) (q (w 0x4c2f38149038a 0x16404385350a0a 0xcdc19d85a50ae6 0x3c0aa83e1092e) (w 0xf9c19a88bd0192 0x21e01b83e50752 0x2342f38787021d 0x4541388333033a))))))) (q (q (q (q (q (q (w 0x237411a86710176 0x16940b185c301ae 0x20842b340cf8bc6 0x33c2da40d7902a) (w 0xf941d48037010e 0xde064800f000a 0xdc06480e90b69 0x19421d85e6806f)) (q (w 0x1960e387290412 0x15cc0e8805901f6 0xf9c19d83350b6a 0x198a043c037001e) (w 0x71c0618235012a 0xbc402c80ef02e6 0xcec1d680870ae6 0xf9445e8335066e))) (q (q (w 0x21e007800507ce 0x74402c833500c9 0x38c066857307c6 0x3c255859301ce) (w 0x3a42da8087006e 0xaec2f34065810e 0x169417885090026 0xf9445e8337075a)) (q (w 0x16d2009c15507ce 0xdfc00980e901b6 0x4e0328037001e 0xa7c032c44705d5) (w 0x192043c1630b86 0x21a032c29f00ba 0xdc1f383350026 0x2bc2b040c3801e)))) (q (q (q (w 0x2be1d480cd0b16 0x2bc1f18335010d 0x30c07380f50956 0xde0098037001e) (w 0x37c09d80d301ad 0x30c07480e301ce 0xf240078013006e 0x1bdc1ac87b4801f)) (q (w 0x70447f40138bda 0x14fc290833f0532 0xb7c17c85170a6a 0xf3c1e6803785ba) (w 0xd5c3d88036810f 0xde04385ed08da 0x218a043c00f0bb9 0xb6c2f68283069e))) (q (q (w 0xfd41f883350786 0x170c15b83bd01fe 0x3fc12140af8b6a 0x21c05785b3077a) (w 0x164a057c08709d6 0xde15b8005006e 0x12fc3b385250a95 0x1de414388bf079a)) (q (w 0x42c3438423055a 0x2bc2c185930bc6 0xdb42d240c38b86 0x21c2c185e30e42) (w 0x204a061c5c30186 0xa0c05b8863014a 0x32616f82db0086 0x12402383c30025))))) (q (q (q (q (w 0x32419a803707de 0xadc20083bd001e 0x29c439401381e6 0x160c47c8013006f) (w 0x125c22780c30b86 0x1642009c0af010e 0xef4415855d02fe 0x4c2f340478bc2)) (q (w 0x1de4180807c8027 0x1260858687046a 0xd62da84cd0069 0x244c1b680490b25) (w 0x142f188f90b4a 0x21c2c1803505aa 0xe1c01240358026 0x195a012c5b5099a))) (q (q (w 0x3040f9822304d6 0x8d418583ef0786 0x2374006802d0452 0x2343fd835f09de) (w 0x49c25c40499076 0xb1c17a84550526 0x34028822905ca 0xa7c1a088dd107a)) (q (w 0x1fec1af848308fe 0x14024407d877a 0x941de829f0682 0x4c2c18087006a) (w 0x16042668046804b 0xd600780250bb6 0x8a404282c705e9 0x1f042a2835d0536)))) (q (q (q (w 0x29c2c840478e4e 0x16cc023808d0cbe 0x125c22585e1006a 0x942ed85810026) (w 0x942ed807d001e 0x56a009c00f0026 0x21cc37480bd013e 0x4e043801301e6)) (q (w 0x9605c86e906a1 0x3e00783130025 0x3e0078037010d 0x17aa009c05f0bd5) (w 0xd600780130942 0xde01a827f0b05 0x8d43ca847103e1 0x16142f485950216))) (q (q (w 0x3c2ef85c50bca 0x12631685a4808f 0x113401a8037008e 0xef40568840806b) (w 0x11e26485ea806f 0xd601a800f006e 0xd201bc00f0bd5 0x4a02fc0370646)) (q (w 0x4e007805f0e86 0x11e431284af06ed 0x113400980a7093e 0x18c2009c03500be) (w 0x11c02f40358496 0x2262009c00f0026 0x3ac3db404783ae 0x11e085804680bf)))))) (q (q (q (q (q (w 0x1f601b88290025 0x121c382830f0e9d 0x216053820303fa 0xdf424387e510cd) (w 0x21412284af0c06 0x122c24f81a1014e 0x1f601b807d0026 0x21607786b50049)) (q (w 0x1f41e4805f0ae6 0x1f542da407d8b86 0x4c01b80878916 0x42c204401380fa) (w 0x1f64818212806f 0x1f3a057c0571249 0x19b41b540c186c6 0x32609689148187))) (q (q (w 0x872067c3b91009 0xf4406740d38082 0x3fc266813c819f 0x36e1ea87bc81af) (w 0x175a06fc0ff05ea 0x43e2e680f5800a 0xef406b86e301be 0xbd206fc0ff099a)) (q (w 0x133437180df0d9a 0x1f0a06bc0ff01ae 0x26433140df81fe 0x3fc1eb83f08223) (w 0xefc1a14115899a 0x3fc37341278772 0x49c06f413b899a 0x45609d811506ca)))) (q (q (q (w 0x5f41ea83f301bd 0x37e07f84cd077a 0xd2a093c34705e9 0xf4409385cd060e) (w 0x37c46983f10d9a 0x37e07f84cd022a 0x74c17a83d507e5 0x1c2c0f081a90772)) (q (w 0x196c12086cb04fa 0x3e426680ff01be 0x36c06782f481bf 0x3fc26680df0dc6) (w 0x36e23a8744819f 0xc3a06fc25f073d 0x6e428a40f9890e 0x1674002859a822b))) (q (q (w 0xdc236890a824f 0x4ee1628762806f 0x4cc12787930edd 0x53622a8418827b) (w 0x75c049809b124d 0x24e04989308137 0x3720adc35506d5 0x3761c681b10662)) (q (w 0x11920b1c4cb0c65 0x5ce218842b035e 0x123c0f184890c69 0xf64079800a82f3) (w 0x636052837882ff 0x9b20c4c0530311 0x6461fc84250e1e 0x65e187841106f1))))) (q (q (q (q (w 0xda2075c0eb0d81 0xac013419d8c1a 0x68617c8298804f 0xaf20d2c3d110ad) (w 0xa840c641a987b6 0xd7c0508376831b 0x6c61eb88d48143 0x185a0dac32b0699)) (q (w 0xc2417541b9890e 0xf6c3d383908377 0x7161ad861d0d76 0xe520e3c2d1110d) (w 0x1dd43d741cd892a 0x10e40d7843083a7 0x119424882c907fa 0x15c03d41af88c6))) (q (q (w 0xb8401882c280f7 0xcdc1f141db85b6 0x64c03141e18796 0x64e168881080c7) (w 0xe3a104c49510b5 0x1094261421d8922 0xdd447883a6843f 0x88e127892c8443)) (q (w 0x53a11ec50b0631 0x5320a7c49305a2 0x53609282f5054e 0x138a121c3c10971) (w 0x7a432442498512 0x97623584ac84b3 0x22e2131c2cf0ca1 0xf5c434426b834a)))) (q (w 0x676144819c84db 0x6fa13bc32f0f99 0x1dcc0ae4115822a 0x6fe073856682bb) (w 0x12441fe84390c21 0x9fe051820284fb 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,712789),(3,17181450409),(4,116560313360519),(5,122059683528839),(7,14295179351),(9,1026937826451980375),(11,274748717414916102),(15,1613957),(16,66800826099900788803485832),(18,14295498886),(19,120960574595205),(20,70126147164364328548991125),(23,16711999657),(26,27203708975713965157236780),(27,3726625148993387438100),(31,1035941177416278159),(35,454899300183744553),(36,16712007734),(37,418870503634559024),(47,436900845800923153),(49,112162870763652),(50,1031441426616492201),(52,53199193144125696490176644),(55,56628540219439),(56,67102983902949884982067334),(57,99517749117076),(58,855784537266094088),(61,13490077833),(62,8486430125394151063735),(66,1745041),(67,16711999552),(68,12953559092),(73,1787975784867209222),(75,16711950551),(77,25995041347460474903633926),(80,120960574726291),(86,9445759910163684925640),(87,14295834757),(88,2398315442904628363270),(89,10256777048639016419346),(95,1212561),(96,74357424422001727719497865),(97,414377898989232148),(98,119859586490514),(100,17531453724441157293981700),(101,125356876406952),(102,51130982113313),(103,15101255873),(104,869299193499730080),(105,9076694405056833142919),(106,2398346974699693703174),(107,15101141185),(109,16846086342),(110,8191322730618191741062),(111,118210453495986),(117,436884902009708561),(118,12148015249),(122,1753173),(123,13490364576),(124,117111747141780),(128,1008885487811174433),(131,1819489987679658030),(135,1753300),(136,46733271162933),(138,222853690697250034379781521457),(139,761196307889143940),(141,9445777926761687392457),(147,117661972742198),(157,14430101705),(158,968330549096013865),(159,12819292332),(166,8449626719135353708677),(167,8560329705974398378119),(169,1035927981732978822),(171,19647332235249081842548777),(173,50583239294995),(174,2029367053930694230052),(177,16711868609),(183,27203967239142594794635270),(184,216057927548972),(185,9076843046387410649286),(188,9187496483733271666869),(189,490934144717955118),(190,15101305038),(191,15101190279),(193,35737148137504),(194,9076694401208206639236),(195,463926290647785513),(196,9799082121),(197,127006546518188),(198,117112082866309),(200,3800484178484686872608),(201,127008023134343),(202,16711950549),(203,8597142120531425009812),(206,454914145604149284),(208,11953940565911451246596),(209,1044961022799618249),(210,135255031505111),(211,74357719601440902302277839),(212,8449613206687674122437),(213,135252212621487),(215,1076486219453022409),(216,8302003220352303415428),(218,1008928926104912016),(219,222854899770652609344622968838),(220,135255031472307),(221,8560284658432313163912),(222,14832804046),(223,900799096821448737),(225,2361444477154332344336),(226,135254360367305),(227,1040449725718257799),(228,106115355779217),(230,999917328870719671),(231,6510305342),(233,463924641380319239),(237,98531217821736868141146180),(240,53332488609865),(247,16711999713),(252,1071983720276877513),(259,14942245545809868374022),(260,118209782268051),(265,12752183462),(266,127005875388591),(269,135252682399925),(270,127008492937426),(271,549499634591744047),(272,619037123143232547231437594758),(273,436884901674164241),(274,125906363785349),(276,123709689569481),(286,4787215711312213236697871265726632),(289,1126029663510569148),(292,486444291267928137),(294,1819489987276906528),(296,35737282355232),(300,860288146155643045),(301,15503990999),(302,67624327634982),(304,1581192),(305,127008694264015),(308,8485939170903367016489),(309,1108009217821384849),(310,123709488275639),(311,100059920637972),(315,74357424376962982666829972),(318,1040457422434017446),(319,103366241058949),(320,222105711386670),(326,32989308690452),(341,222105442885678),(343,74357461319966529617059902),(350,1031444175731146949),(358,8560329696077853819015),(364,1819489987612450848),(369,1044949476249747589),(375,1031441426817859781),(376,224306412503116),(385,30240126918697),(386,29319882625419318772744236),(387,140751784255693),(391,117112082899092),(393,127005673390167),(394,1013430875390967968),(398,1736791),(399,454896551404675113),(402,55528894382085),(403,463924644064911433),(407,135254360342735),(416,14698586308),(418,8191336258459906752654),(424,117107988676740),(435,864791188107345973),(451,1153045213960855745),(453,1040453574143393993),(454,14899929286),(457,1031448024156020871),(461,53331481927712),(464,53332152950825),(469,53332421550112),(483,222657614962764),(501,1126023616867565729),(514,130298906689604),(519,1153058409173975221),(571,55531042119757),(597,14295769269),(618,216055242866692),(620,414377898519330836),(621,213858904293420),(622,222652312633348),(624,224851335888900),(625,486444291267928132),(631,9999908916),(632,3350807),(647,217707194990636),(648,222105241501740),(649,224854020571180),(657,3318085),(659,29140078370836),(664,222657145061452),(668,968384433085546643),(673,454900949786730537),(760,6308913214),(765,14295408774),(766,34088551882774),(768,1843336),(770,140754200109225),(773,9127592000),(777,127008023134409),(782,118211795853513),(784,125908377215123),(785,67076518060087),(786,135802303979668),(787,387322213545590788),(789,30240126828564),(790,16712007863),(791,1116974629257904180),(792,3320765255823988736044),(793,17181909207),(794,17181909175),(796,968384434159108228),(797,120960709206164),(803,1044947826982305928),(808,15101255878),(809,9799082116),(810,118209782030471),(811,6308741171),(812,12953223304),(814,118209782366374),(816,35738154885152),(817,32989040254996),(818,13490094225),(819,35737819324454),(826,12685058222),(827,292763115857453076),(828,32989040255012),(830,100617461989524),(831,53332018855968),(834,34088551882790),(835,463926291520200745),(836,135252212621460),(837,121502545199169),(839,454892702644117542),(840,1107989974220128428),(842,53332018872373),(843,8412616123095850721344),(844,454914145604223049),(848,103366375415972),(850,99517749108884),(851,122602056753232),(853,53332622876704),(854,53332018872340),(856,1031445275242299525),(862,113260906021007),(865,1013430876867526816),(866,8302025743298712887456),(867,118211795779732),(869,140749636509869),(871,135254360244371),(875,463922444504735782),(876,16711999689),(877,990909028157669508),(878,11208491143),(880,67627347927110),(884,1310853),(885,117107921231941),(886,16711999717),(888,51131653275669),(892,454914145604149268),(893,936859236700323909),(894,103366240837765),(896,9076843046387410083975),(899,124807187701924),(900,118211795779765),(911,56631627399206),(913,532369531816794499237045960839),(915,123709354033300),(916,12953559214),(917,1130533264211607716),(920,16712007895),(923,7047444454062500708488),(925,6936790978778857381956),(926,1153057309595238581),(927,31131979875570177766735876),(934,6510305312),(937,463926291654434857),(938,990909030104211589),(939,14967038156),(940,3691388975),(945,14430101702),(946,8187682863),(948,6308741179),(951,463909248888660009),(954,56631425687559),(958,59380540940356),(965,999917321689251878),(966,887312492832915590),(967,127008023158985),(973,122060220809399),(974,14430077126),(975,56631627382820),(977,123709488275604),(978,8412674679794329354372),(979,981902929958609095),(980,127008492937417),(981,127008492937348),(982,463904850171019311),(988,53332622876737),(992,123709353918612),(1000,1107986125593673863),(1002,16712122561),(1003,136904567349449),(1004,74357424376962982667149446),(1005,9076834030390317572230),(1006,1121522765482492051),(1007,9933299845),(1008,10738606215),(1009,121502545199136),(1011,30225949719762040749342724),(1016,136901480038575),(1017,135254360367302),(1018,120960709206212),(1021,1031445275242807497),(1024,120960574963845),(1027,53330676514871),(1028,53330676473909),(1031,1581204),(1034,13490266260),(1035,1031442526463664276),(1039,118211795853460),(1040,11342610577),(1041,292768063391268881),(1043,136904097587413),(1047,35737685082132),(1048,106115489988780),(1051,35738289143825),(1055,35738154885168),(1058,122056529363007),(1059,127008023060627),(1060,1026931228107227284),(1061,53330676531260),(1062,7933032307332180639879),(1063,120960709206197),(1064,16510574807),(1065,14966841480),(1066,1107986125593821247),(1070,13490192519),(1071,968378385771675814),(1075,117110136520868),(1076,122060220833975),(1080,13490266272),(1081,1843348),(1084,12147925126),(1086,3320765255824324354092),(1089,9933299848),(1090,16711688375),(1093,123709488275637),(1094,116010624778388),(1096,137453718315069),(1098,1121523864859746468),(1102,454893802491289620),(1106,54432000286740),(1109,12148015251),(1110,109957673000977),(1111,122060220457095),(1112,999917325514866823),(1116,123709689569425),(1126,122060220588179),(1127,454892702778335252),(1134,120960574890117),(1136,463904850171043881),(1138,53332018855953),(1139,140754200338633),(1143,14295392392),(1146,51681207705638),(1150,3800484172986658979881),(1153,1035941177416278183),(1154,117110606307506),(1155,454899300049502249),(1158,67077122302031),(1159,255045269358174298333732028420),(1163,9224489059319769727164),(1164,222105711403052),(1168,67627347927078),(1171,25994192765705135744663556),(1172,463906499438485545),(1173,13490462889),(1174,436884902143926289),(1175,53332018733109),(1177,90713400713236),(1180,35738289045525),(1183,3726679202636424126496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678221,get4 s2678221 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678221 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6c2145c0e51045 0x3cc37480bd0076 0x3c2e541b18ca2 0x68416e428f800a) (w 0x23441741a185be 0x19e400b862a8523 0x28c04e81848527 0xd540b7418583c6)) (q (w 0x5be1b7836b06a6 0x2ca14ac1e30cb9 0xd54178887d09e2 0xf9a059c47106a6) (w 0xf0c3dc4297866e 0x94c0ee82268533 0xcc401f41dd894e 0x8e4190887c807f))) (q (q (w 0xbe433185f10982 0x1a541b7846906a6 0x89e1d983e30132 0x38c07380ed0ad5) (w 0x3b62e883b307ca 0xc341a4832b0015 0x19c026807f00f2 0x19e096815c8017)) (q (w 0x93c099825d0985 0x4b60f0816e80f3 0x219a0aec1930019 0x91c342425d83c6) (w 0x6cc18f822b04f6 0x160c2f3813311fa 0x239c302843d0bc6 0x170c2d284cb0942)))) (q (q (q (w 0x132c207873c84f7 0x9ec2c987d50482 0x9543d64241910a 0x9ee007831c84ab) (w 0x160a14dc0030b99 0xd3c30942a1902a 0x74c26e42a78d2a 0x642f382550556)) (q (w 0xdbc2368355054e 0xecc34a862b0cc6 0x9ec2eb81d70132 0xa0c34382a08033) (w 0x179c40b86c70bc6 0x224433142558f1e 0xa7c1b985e30efa 0xa9e04685e70506))) (q (q (w 0xd04172832b05e9 0xb2c1c680db054e 0x1e3c12a85fb00a2 0x175c00c85cd0c3a) (w 0x170c12085eb04f6 0x95606785dc8033 0x6412a827b0bad 0x3da00cc2410bd6)) (q (w 0x164c2e182a781e2 0x1e3436340198032 0x1ba429c800c8557 0x92156c85d10e2) (w 0xab42eb829b10ba 0x9042d285eb01e2 0x84a00cc0190b86 0x48413f40258072))))) (q (q (q (q (w 0xa3e14785d48243 0x95a0e2c4950389 0xb620b8c1710a36 0xfba083c251020e) (w 0xda12bc3d704d6 0xcc04d426b8132 0x26e0eb820d0416 0xfd20abc1d702ad)) (q (w 0x32056c3bd015a 0x7bc2ee420d8fc2 0x57604f815c83df 0xa6e1ad863b1002) (w 0x164a159c6990b51 0x1c0416642ab8556 0xae61678762856f 0x178a15dc2230ad1))) (q (q (w 0x73c31842c18dda 0x3ac05f85728587 0xb34115873a859b 0xa241d9826b0b26) (w 0x7bc2c185c30b9a 0x9ae160802f010e 0x207c1dd832f05e9 0x122c135835b0536)) (q (w 0xd6c0c985fa84d7 0x28c14c87aa8537 0xa6c2e680370b26 0x21c0f785830b86) (w 0x9ac04682c1005e 0x175a043c10f006f 0xbc01b80870026 0x4e36c82c10802)))) (q (q (q (w 0x1d5405480271119 0xbe4568572804f 0xdda01bc28510f9 0x21e25483bb0442) (w 0x2132054c2bd06e9 0x79c2c941ef858a 0x46608c859283cf 0x164a0fdc1fb0b25)) (q (w 0x86c2c941ff83fe 0x7f60fe85928437 0x164a110c23f0b25 0x8042c940a7814e) (w 0x80e10185928403 0x164a055c1ed0155 0x28c2c9409d813a 0x47608e85928147))) (q (q (w 0x164a0f1c1e30b25 0x47c2c941e583ca 0x48e0918592823f 0x164a092c1250b25) (w 0x1a842c9423f848a 0x9ae33e8592848b 0x164a14cc6fd0b25 0x1b2c2c9429b8e12)) (q (w 0xb063528592857b 0x164a162c6750b25 0x6ac2c942cd8d12 0xb4638385928357) (w 0x164a16cc73b0b25 0x222c2c942df8db6 0xbe643c859285d7 0x164a17dc8490b25)))))) (q (q (q (q (q (w 0x22542c942fd909e 0xc06255859285ff 0x22184c8ab0b25 0x8942c9400983da) (w 0x1ce0398592844b 0x164a185c6250b25 0x32c2c940f781ee 0xc3648285928197)) (q (w 0x164a189c1ed0625 0x5e42c940a18142 0x5360a6859282f3 0x164a0f6c1ed0479) (w 0x22342c9423d852a 0x9fe13f8592852b 0x164a0c2c1850b25 0x3b42c9425d84ba))) (q (q (w 0xa9e153859281db 0x164a090c1210b25 0x4c2e54027804e 0x29435843178b9e) (w 0xc6606785b2814b 0x16aa190c0190b69 0x11ec0ff43239252 0x83c0e986268657)) (q (w 0xd2107c47106aa 0x3a442582510306 0xcce12388e0806b 0xb9416380af0019) (w 0xcde310807b053e 0x188403d80a70175 0x1ec1b880ba8677 0x11540f6433d8c42)))) (q (q (q (w 0xcdc17a833b067a 0xd74241829f00ca 0x7b619482f480cb 0x7b2182c3ad0609) (w 0x68e24182e70346 0x17ac0f6c00f0bad 0xa7c0d1844306b6 0x18841ae806500f6)) (q (w 0xb9416381bc80cb 0x7b40f781bc8347 0x1fec0c68621001a 0x6f20f7c29f00ca) (w 0xb1e03287fb0652 0xb1c17384430bd5 0x188400681ef00a2 0x68c14f8065031a))) (q (q (w 0xa7c310800d00a2 0x19603287fb031a 0x13820c6c35d05e9 0x8b414640318062) (w 0x5de0bb86788347 0x24820f7c0990185 0x17f20cdc7650336 0xb32019c6850066)) (q (w 0x1d64140428d892a 0x101425c429f84e6 0xe1a163c4a308ce 0x33c08742e5899a) (w 0xc52172c2e50653 0xc56172817d01fe 0x724393809f00d1 0xc1c1a58063031a))))) (q (q (q (q (w 0xca405683f5014a 0x5f418a823b0e52 0x35c26682e501fe 0x1a619681a680c7) (w 0x79c056c08903f9 0x63608e820281af 0xe6c1e3829705e1 0x69e28885130e9a)) (q (w 0xb8416d80110061 0xc61d983168023 0xec3f980890615 0x160a11dc0a70176) (w 0x27406b416d82da 0x7960f281fa81af 0x175a08fc11f0b05 0x121c0fe41fb84aa))) (q (q (w 0x2740f381fe85b7 0x486110812083ff 0x88614483b305b1 0x15ba144c8e50acd) (w 0xbc144822111ca 0xe52110c1fb0112 0x3405a803b0d4e 0xc2c24381e7024a)) (q (w 0xbc04480ad0406 0xa241d9812c815b 0x274006802d005e 0x79e0fd808d0146) (w 0x79c05680e30cfd 0x175c0fd8221005e 0x834092827e815b 0x2b407d80d70112)))) (q (q (q (w 0x79e07d800a824b 0x9fc011873702e9 0x79c00682990242 0x49406581c904f2) (w 0x35c04481fb07c2 0x1732011c0ad01f6 0x8e2eb80230476 0xbe400682990cb1)) (q (w 0xa9c06b80890046 0x2b601783e88047 0x35c044818d022d 0x32e1d985cc8113) (w 0x3ec05641178602 0x3ee495811701c6 0x1732005c1d10015 0x2c05681bf025a))) (q (q (w 0x234051800d005a 0x35c49580fb0112 0x8c08b83e10602 0xb6c1c8400b83f6) (w 0x203a011c0bb0076 0x2e005800509de 0x1f72027c04f0b05 0x58c2eb40898026)) (q (w 0xf2436b40ad800a 0x9042f385dd0266 0x58c2c185d70026 0x132c00340d7832a) (w 0x1c06b85a4800f 0x2b42e684cb0c6a 0x16840328598800f 0x35e0b48582815b))))))) (q (q (q (q (q (q (w 0x1e9a07dc8470019 0xb2c1ad861d010e 0x15d40018568810f 0x1cc05380e50ad6) (w 0xe41328219091e 0x6c40f1804d004a 0x2f40bf80e310ba 0x4fc03a403981c6)) (q (w 0x78c13582c10206 0xe417c8872809b 0x14c07481008073 0xe407180a3016a) (w 0x160c021804c80a7 0x3942b680b51042 0x1c8a026c03901c6 0x2743294073831e))) (q (q (w 0xe4072856d009a 0x49a01cc0e900a6 0x5ba026c59d001e 0x2152029c09b0066) (w 0x123c3e84075892a 0x2d60cf819a8137 0x160a072c49504ad 0x4642c141018396)) (q (w 0x4660e88582822f 0x160a090c4450b05 0x10ec2c141258892 0x4b62238582824f) (w 0x160a0b1c4410b05 0x1742c1405980b2 0x15602a858280bb 0x160a08ec11d0b05)))) (q (q (q (w 0x50c2c141418282 0x5160a285828287 0x160a0a5c14b0b05 0x5942c141498292) (w 0x51e0a3858282cb 0x160a0b3c1670b05 0x5540a8416982d6 0x4a60aa812882a3)) (q (w 0xb9a0aac1550899 0x117c10f416b80ba 0x16a403285aa831b 0x78c186418f8b62) (w 0x67e0a482128337 0x6fe02a82090019 0x9605e80250019 0x8641238485055d))) (q (q (w 0x72624981490426 0x9820e5c04f0019 0xcbc03e41d1809e 0x1f624a835b0fe6) (w 0x320f3c0590179 0x6bc19682b705c6 0x12440fc843907fa 0x22bc0a841af8592)) (q (w 0x7ee090873083f3 0x121c1af809b0019 0x8263ec87f28137 0x982106c125093d) (w 0xfc070421f8caa 0x20ba11dc38d0443 0x211c0d7424183aa 0x95e154829a835f))))) (q (q (q (q (w 0x80a132c11f05fd 0x65a08ec0a3023a 0x18b4053825d0136 0x8261ad8208832f) (w 0x65a0dfc149037d 0x4841324197844a 0x5b40a980d6844b 0x86412c816882a7)) (q (w 0x49431641698426 0x5940ff800c824b 0x35a0b2c04f00aa 0x1140e1416982d2) (w 0x23c064868f02be 0x19c11c82310526 0xc9418f810b119e 0xecc26c404583ae))) (q (q (w 0xafa033c10b0132 0x1f9c294842705da 0x56c26a846d0e7e 0x1364084869506de) (w 0x26406182390462 0x70e11a81ee8193 0x7be02780550019 0xb3208bc1170489)) (q (w 0x8fc08b4259813a 0x8a611486c2822f 0x10606b804102a5 0x53c0a481bf02d1) (w 0x3ea0a7c12707fa 0xb240b1816b0546 0x54207dc27d0296 0xb44014414b835a)))) (q (q (q (w 0x9637480248053 0xaaa01ec03d0295 0xbf405384af0046 0x198c11582428047) (w 0xc3c1ba808d0622 0x1bc140414b8782 0xe44477863880df 0x2be1ad805d015e)) (q (w 0xc3a0a8c19f00f9 0x16920b5c35b014e 0x109c1698139039a 0x22941e182d7005a) (w 0xfa40f0836f02de 0x179c1d980990d56 0x5be1b082f30b9a 0xff42d28933082d))) (q (q (w 0xa0c2f1814f024e 0xecc04c836f0df2 0x53e0b784910b9a 0x1b42da811900fd) (w 0xbc417805901de 0x1a541f48471066a 0xbd42e683b30132 0x20c20a7c5c3029e)) (q (w 0x1fc030806b0e52 0x3bc2da81190102 0xcd4017882f00b2 0x26434a83e908e2) (w 0x1660a785cd0766 0x5040ba810101a1 0x97c06f821303d2 0x3a42d280e30b6a)))))) (q (q (q (q (q (w 0x164066806180b2 0xd4c11c803680b3 0x1a54088805306de 0xa1405940378132) (w 0xf2c1bf803680a7 0x89c03080590b86 0x18c201bc5cd00c2 0xd4c1188285031a)) (q (w 0x30c1b788a508d2 0x264293869503c2 0xdc2e185e70766 0x75403a865680b3) (w 0x106422b818a80c3 0x16d4141810307fa 0x24bc1b784d90bc6 0x16941d980670132))) (q (q (w 0x1b8202cc059006e 0x1ae486845d056a 0x149c34a805306dd 0xdfc1d981e10132) (w 0x14e2e1803700b2 0x198c2d3885302a1 0x1e6c33185a680b3 0x8d404f81ef00b2)) (q (w 0xd6c1bb808d06b6 0x1d5c043879c80b3 0x173c02c80758c3a 0x1fe1ad815c80b3) (w 0x1661d483b300b1 0x2f406c807d04dd 0x23404f820d03de 0x123406588270c76)))) (q (q (q (w 0x1661d480590026 0x832040c13f0d21 0xf740d44087891a 0x1e6c49485a68197) (w 0x1a1c2f2835b0196 0xdd403f85e90506 0x173c1ad83771002 0x3361d980590752)) (q (w 0x8d42a180cb0bc1 0x4c41387f50506 0x33402c83a90062 0x1a1c06585e28063) (w 0xea441387f50506 0xc406680590b9a 0x25c2ee40318766 0x3f40f340598062))) (q (q (w 0x2643d185ce819b 0x1b140d840d1811a 0x12540d280f30452 0xe3411a86630b4e) (w 0x177c1d480d107ae 0xd42018c03100b2 0xd6c1bb880103a2 0x16dc1d483b30b9e)) (q (w 0x88202cc5df0062 0x3c4065879d0666 0x19410f85a70bd2 0x75c46785e5054a) (w 0x1fc006821f0b4e 0x20041ba808d013e 0xea42e7835b06ee 0x1641d980310b6e))))) (q (q (q (q (w 0xc42db80cf0bbe 0x1fe00385b480b3 0xbd2018c03100b2 0xf442f405990a2) (w 0xf601f81cd090e 0xcbc42881bd0151 0xf407040a986b6 0x27e04f81ee807b)) (q (w 0x46a065c261101e 0x982068c29d0376 0x4b406840fd80ba 0x3cc1a2803c81a3) (w 0xfc4668495034a 0x254493403d871a 0x58201fc1d7011e 0x21a2047c12f016a))) (q (q (w 0x16d204ac07d10a6 0x4c04a85a51012 0x17ac003808903de 0x2ec04686f8812b) (w 0xc404a85cd0bc6 0x17ac04481ef03f6 0x170c2f580970bba 0x18b405481548113)) (q (w 0x4c49485e6812b 0x16d204bc0070b6a 0x1732054c0070386 0x25c2d280a9012a) (w 0x17ac018848d0026 0xb5419040318112 0x17ac3eb80308113 0x1fc406c81f8812b)))) (q (q (q (w 0x241c0ea82170432 0x1694156848d0026 0x178c0438089008e 0xc604a85eb0062) (w 0x7d2023c09f0179 0xf9a00bc1f1002e 0xf242e68085005e 0x3a401885d7000a)) (q (w 0x17742f580070b6a 0xbe01885d6800f 0xb5419088090b49 0x3ac2b94087800e) (w 0x4940448235010a 0x21c2f580050b9a 0x1e2ee802f000e 0x1732017c0630b69))) (q (q (w 0xc42eb8005032a 0x1732003c0070bd6 0x44297403180a6 0x14c2e5401183b6) (w 0xf1c14b8530810b 0x3a4043c39b0e9a 0x8cc0bb883e8113 0x22448c8270812b)) (q (w 0x7ca04bc0e9046a 0x172a04fc1d90462 0x170414785e1102e 0x2d602985b88153) (w 0x117c09789210981 0xb8c034817281d7 0x12441c587ab0906 0xfc41740698592)))))))) (q (q (q (q (q (q (q (w 0xce127803303ae 0x85a01fc25b0bad 0x40624a82470372 0x15c40808235106d) (w 0xcc2d140cd819a 0x175c01f8319019a 0x336189803f8bba 0xa3a023c0470171)) (q (w 0x1c01f837f019a 0x124c0a48168807f 0x1e3c0b1805d0b3a 0x4060df80ba819b) (w 0xf0c02f80bf0ac5 0x17ec0808599071e 0x175c248835b0326 0x17e20d803f019a))) (q (q (w 0xdfc1e481c90099 0x1c02f841b007e 0x17e1ad821c809b 0x13420d8809007d) (w 0x2fe0078006809b 0x17ec1bb832f0379 0x3361ad84910326 0x32c05f804d0b5a)) (q (w 0x175c13d8006809b 0x191c3ab8068817f 0xdc02e81630592 0x13420d803f017e) (w 0x13609d8058807f 0x2fc02cc37f0065 0xda034c5b50b4a 0x32e05f80fd0196)))) (q (q (q (w 0x95405f40fd80d2 0x1732034c06901fa 0x2fc0348495015e 0x1e6c1a786ac815f) (w 0x2bc07ec6ab0786 0x2ec04680bd01c6 0x2be05f806900ba 0x9c41238241042d)) (q (w 0x2bc30582350203 0x2f405d80e3011a 0x2fc034849500ba 0x1f406c8868815f) (w 0x1a401f8037008e 0x3040f74037817e 0x2fc0348495007e 0x38c0468100808f))) (q (q (w 0x1a424a80bd0176 0x1f6c0f7407d817e 0x16bc11a807d0caa 0x2fc0348495007e) (w 0x1f201fc0af006e 0xfc023860b046a 0x32c01bc0af006e 0x174023403f8bba)) (q (w 0xfc01b80ff017a 0xd9c022818e806f 0x2b201fc037046a 0xfc33181f70216) (w 0x23416a803706ca 0x166c15d85aa807f 0x166c40485aa808b 0xfe01f80ba808f))))) (q (q (q (q (w 0xfc023892f0b69 0x11b40e980c8807f 0x19c2d9859708e2 0x26449786ad0766) (w 0xdc1bf8075008a 0x34423805b05aa 0xfe01f805700a2 0x172428780931139)) (q (w 0x9f43c7822d0bb2 0x4ac09885db02ae 0x199c1818929049e 0xfc2cf85af012a) (w 0x2c401b403f806e 0x16a418181a6808b 0x149c04f80450b2e 0x38c04685fb005a))) (q (q (w 0xb601b80bd0176 0x21402983230b35 0x60c04b4045806e 0x1642cc805181d2) (w 0x52c3ab4057806e 0x684158838d01b6 0x41408485110a46 0x23840c3815f04a6)) (q (w 0x165c2d4808f0266 0xb402180570b66 0xdc022836506b6 0x1640438598805b) (w 0x17ec05c80e3020e 0x11601b835b0326 0x38c1f286eb05b9 0x2e41e182b10086)))) (q (q (q (w 0x124402f87f30176 0x16a41ad81930bf6 0xb601f802d008a 0xfc0168053008d) (w 0x167c01985ae805b 0x34a016c02d06fe 0x21a413b80f901b2 0x214417a82090fe6)) (q (w 0xfe24a835b065e 0x1fcc48180610522 0xf0c24a835b065e 0xbd2021c1c510d2) (w 0x71c2fd8851061e 0x12541ad832f0086 0x18400b4043805a 0x1c7c075812b026a))) (q (q (w 0x1e3c0c785b30216 0xf0c1b2803705aa 0x12543f982b110d2 0x5c41614017805a) (w 0xbdc0468527013e 0x3ac0358757007e 0xf0c01b82050b66 0x5c2d4802d10d2)) (q (w 0xc3c3ab40178086 0x21a400b81c70bf6 0x173200bc02d06b6 0x3f201fc017125e) (w 0x19942b280e70132 0x115439589168087 0x16c408182830456 0x19c26c836f0186)))))) (q (q (q (q (q (w 0x134021808d0766 0x125424b803f0b56 0x5c0038037005a 0x16ac0288036805b) (w 0x5c0168053016a 0x35401b40178bba 0x4237890e805b 0x19dc41785a30106)) (q (w 0xcc006802d0346 0x1ba401d808d046a 0x3cc12d86010172 0xdc00b86510562) (w 0x854038400186fe 0x37401e80c504c6 0x2dc458818900f6 0x69446680f3006e))) (q (q (w 0xf5c3cd8487092a 0x217c19886bc805b 0x233406e80c501c2 0x84036817c8067) (w 0x6c01980e51172 0x121c01680090156 0x9b4466879b034a 0x19440008009892a)) (q (w 0x600b83d701e6 0x34470808b1089 0x2e437485b30076 0x42cb825b0c02) (w 0xf5c0798651006e 0x3cc1eb8009002e 0x64000c0170ca2 0xa943fa400985aa)))) (q (q (q (w 0x177417a80310782 0x8ec06783dd07b6 0x23840c382470bc6 0x407880370012) (w 0x5e06685a50bce 0x2600b80090061 0x2600482550001 0x97c06f81eb0049)) (q (w 0x175c004800101e2 0x1f0417787268003 0x1c00780008013 0x6618283e4802f) (w 0x400180170b99 0xac43b14001800e 0xd9405680a90ede 0x417e81bd014e))) (q (q (w 0x5e1408034800f 0xce4128874d0112 0xea4074800707d2 0x417e81bd0636) (w 0x47c195832e800f 0x6e000835b014e 0x64c16786cf0019 0x1c2da40218922)) (q (w 0x10042ee80010016 0x6f4010801b05d6 0x41ad825705fa 0x1e00080a7051a) (w 0x4319848d0045 0x7b4003c0070bd6 0x17ac00082248037 0x403281968043))))) (q (q (q (q (w 0x17ac00982690b4a 0xb7a010c5d70042 0xef400480a502fe 0x405380210bba) (w 0x2403f85b68013 0x400580070036 0x125405382cc800f 0x1540a940098002)) (q (w 0x1dc0da401b801a 0x1040b682e9071a 0x4b402e80f701a2 0x86000811f01f6) (w 0x50c16281e502e9 0x13c0b680d7057a 0x51416240238002 0x6c02a811d01ae))) (q (q (w 0x40ff8023001a 0x22403782728047 0x93c2f380e9100e 0x8c09385a50b86) (w 0x133c2eb811f0042 0x8600083e104ce 0x8e07480890499 0x4f42f340258b76)) (q (w 0xb62eb8021035e 0xb4011c0230b85 0x42010c5a50042 0x16d2008c36f0122) (w 0x8600080210016 0xc72016c14301ad 0x860108031800e 0xce00387d7021d)))) (q (q (q (w 0x4842e6873101e9 0x8c03f4035800e 0x16940108033006a 0x1c01482028043) (w 0x1c2e640238002 0xa600081fc800f 0x28a019c0010139 0x408940358002)) (q (w 0xee00081e2806f 0x18ba01ec0010245 0x4277403f8002 0x10e00082448083) (w 0xb02022c0010535 0x416240478002 0x14e00081aa80a3 0xbea02ac00105b1))) (q (q (w 0x418440578002 0x17e00082cc80b3 0x282030c00101ed 0x40bc40658002) (w 0x1a6000814c80cf 0x8f2035c001014d 0x414a406d8002 0x1c6000818480df)) (q (w 0x3b203ac00104b9 0x417c40778002 0x9e000802680f7 0x2a03ec001023d) (w 0x401c400b8002 0x1fe00081fe8073 0x66a041c00102c9 0x412c40858002))))))) (q (q (q (q (q (q (w 0x23e00081168117 0x5aa048c0010401 0x410d40938002 0x4b41c9801a8003) (w 0xb204ac07d00fe 0x8c00d8051009e 0x12a00dc07d00fe 0x1dd40db4023849e)) (q (w 0x11bc23881df064e 0x4ac108820b11ea 0x1bc401181b302ce 0xdba011c24f075e) (w 0x24e4140815b040e 0x4e40b381b3107e 0xb6127812b026e 0x23d423783c30f15))) (q (q (w 0x93c011802d0416 0x6c041802f00fa 0x175c2ee80950b86 0x1c002841b0042) (w 0x18c09e85b48037 0x8400d85dd0bae 0x177200dc007000a 0x1a43d540218042)) (q (w 0x12441fe83d7034a 0x8400185d70572 0x179c00985eb000e 0x1f7a001c5a50036) (w 0x202003c7ab006a 0x14c0288043007a 0xc42eb8003092a 0x22414f884a8007)))) (q (q (q (w 0x15a00dc24f01d2 0x7c3d2804d08f6 0xd6c03580450126 0x862e6801f8006) (w 0x15ac012806b0cc9 0x1ac15040238446 0x9400d85ba804b 0x842ce85c70046)) (q (w 0x16ac00f85ac8043 0x7c2e440218042 0x1ea00fc0210ba2 0xec02f804300e6) (w 0x6cc2b480ef092a 0x9c41158273125a 0x4123813f011e 0x7c00484950072))) (q (q (w 0x16ec143817a8043 0x92c012879f080e 0xfe4138819104ea 0xe402f84930baa) (w 0x1d4081806b0ba6 0x8e00180850456 0x740e088830ad5 0x8ac011812904ea)) (q (w 0x1ac03a8085008e 0x171c00180390076 0x174200ec01f0042 0x7c00e85c90012) (w 0x16ac00485ac803b 0x452004c01f003a 0xfa413983cb08ee 0x201c00d822f0f72))))) (q (q (q (q (w 0x93c0e783b301d2 0xc00485e30037 0x24fa00ec5dd0b4a 0x38c030401f8762) (w 0xcc01a86388043 0x1aac1e180bb071a 0x862d7805d0042 0x136c04380c703b9)) (q (w 0xdc0cc84f709fa 0x540c0822b00a2 0x67427180550df2 0x16c401085a90d2e) (w 0x5600185af0766 0xd41b786390df5 0x199402d808d0066 0xf8c07383350aca))) (q (q (w 0x16ca010c3b307ca 0xe343d482b10ea6 0xc2d880210786 0x440ac820e8047) (w 0x100c059847705c2 0x1a640f08181021a 0x16a434b8249033a 0x16c41d980150046)) (q (w 0x2400e85af0b2e 0x1c41c640118006 0xf0c00ac49500be 0x4400487b9003b) (w 0x8415940238bba 0xc1d985b10be2 0x12540008247003a 0x4400480230b5e)))) (q (q (q (w 0x16b400d85d28003 0xc00085d10012 0x14403d80288023 0x4fc1098141028e) (w 0x5a00dc03b011e 0x7c03b83cb078e 0xeac2e9801b04a2 0x167400185d10072)) (q (w 0x2400085ad0022 0x9ec2f540018016 0x3402780ba8013 0x3a43f18065004e) (w 0x3d41e485b50082 0x3d42e6800106fe 0x62008c00106fe 0x198422f845d046e))) (q (q (w 0x3a412780790ed2 0x121c0818090802f 0xa0c2288375080e 0x128c23382c70972) (w 0x6411582708033 0x1a2c31180e9049e 0x1401f85e50792 0x660018001001e)) (q (w 0xdf200dc7e311b9 0x11c094802b0fc6 0x169c01d803900ea 0x3c2db803f0032) (w 0x400280110792 0xe842d5400f8006 0x40088005001e 0x1bc0238128800b)))))) (q (q (q (w 0xc46e8377090e 0x169404d8066801f 0x3c00d85e7002e 0x3a400983ff0792) (w 0x122007c06b0006 0xc009815504d2 0x140088001001e 0x2c000831d0b6a)) (q (w 0x1ba40e540018bba 0x40798059017a 0x15cc1eb80068007 0x409e85e70516) (w 0xe2eb8003049e 0xd41f586dd0019 0x5403680db00a2 0x14c02f808b00e2))) (q (w 0xc00085a5092a 0x2c2da40038bae 0x65400480038006 0x1831d0002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h28 h44 h52 h56 h58 h59 h62 h63 h64 h75 h76 h79 h92 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u126 := (R (R (R Z4163 u56 56) u62 62) u120 120)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2678221 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1339 u122 122),Z2541,(R u1 Z3 1)⟩,⟨Z405,(R Z1658 u92 92),(R u121 Z2941 121),Z405⟩,⟨Z823,(R u37 Z1911 37),Z3498,Z823⟩,⟨(R u21 Z1083 21),Z2188,Z4027,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1452 21),Z2613,(R u65 Z66 65)⟩,⟨Z495,Z1753,(R (R (R Z3104 u92 92) u108 108) u122 122),Z495⟩,⟨Z926,(R u37 Z1961 37),Z3635,Z926⟩,⟨(R u21 Z1140 21),(R Z2299 u173 173),Z4057,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u126 Z1539 126),Z2683,(R u65 Z130 65)⟩,⟨Z618,(R Z1788 u33 33),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z618⟩,⟨Z967,Z2042,Z3696,Z967⟩,⟨Z1199,(R u126 Z2372 126),Z4107,Z1199⟩⟩,⟨⟨Z289,(R u79 Z1587 79),(R (R Z2829 u53 53) u56 56),Z289⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3327,(R u79 (R Z775 u75 75) 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u121 Z2102 121),Z3901,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R Z1256 u17 17),Z2435,Z4141,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1358,(R (R (R Z2565 u52 52) u58 58) u178 178),(R u65 Z19 65)⟩,⟨(R Z429 u137 137),Z1726,(R (R u121 Z2945 121) u122 122),(R Z429 u137 137)⟩,⟨Z897,(R u101 Z1933 101),Z3506,Z897⟩,⟨(R u85 Z1105 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4035,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1487 85),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u65 Z70 65)⟩,⟨Z505,Z1758,(R u126 (R u121 Z3137 121) 126),Z505⟩,⟨(R Z932 u81 81),(R u101 Z1985 101),Z3644,(R Z932 u81 81)⟩,⟨(R u85 Z1157 85),Z2329,Z4067,(R u85 Z1157 85)⟩⟩,⟨⟨Z157,Z1554,Z2693,Z157⟩,⟨(R u14 Z674 14),Z1799,(R u126 Z3302 126),(R u14 Z674 14)⟩,⟨Z971,(R Z2058 u120 120),Z3774,Z971⟩,⟨Z1216,(R u63 Z2388 63),Z4115,Z1216⟩⟩,⟨⟨Z332,Z1608,(R u57 Z2924 57),Z332⟩,⟨(R u14 Z793 14),(R Z1869 u108 108),Z3384,(R u14 Z793 14)⟩,⟨(R Z1039 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3907,(R Z1039 u92 92)⟩,⟨(R u121 Z1274 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4151,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2583,(R u1 Z37 1)⟩,⟨(R u14 Z466 14),Z1730,(R u121 Z3039 121),(R u14 Z466 14)⟩,⟨Z903,(R u101 Z1937 101),Z3524,Z903⟩,⟨(R u85 Z1109 85),(R (R Z2220 u75 75) u108 108),Z4043,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u14 Z1506 14),Z2644,(R u1 Z92 1)⟩,⟨(R (R Z533 u12 12) u15 15),Z1765,(R u126 Z3204 126),(R (R Z533 u12 12) u15 15)⟩,⟨Z944,(R u101 Z1997 101),Z3661,Z944⟩,⟨(R u85 Z1169 85),Z2340,Z4071,(R u85 Z1169 85)⟩⟩,⟨⟨(R u76 Z176 76),(R u63 Z1562 63),Z2753,(R u76 Z176 76)⟩,⟨(R u14 Z687 14),Z1811,Z3317,(R u14 Z687 14)⟩,⟨(R Z985 u81 81),(R u57 Z2067 57),Z3820,(R Z985 u81 81)⟩,⟨Z1225,Z2409,Z4124,Z1225⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2928 57),(R Z349 u69 69)⟩,⟨(R u79 (R u76 Z809 76) 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3430,(R u79 (R u76 Z809 76) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2150,Z3911,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2484 u108 108),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1391 u75 75) u92 92),(R Z2592 u122 122),(R u1 Z45 1)⟩,⟨(R u14 Z478 14),(R Z1737 u33 33),(R (R Z3099 u108 108) u122 122),(R u14 Z478 14)⟩,⟨Z920,Z1957,Z3560,Z920⟩,⟨Z1129,(R u37 Z2278 37),Z4053,Z1129⟩⟩,⟨⟨(R u65 Z117 65),(R u14 Z1517 14),Z2676,(R u65 Z117 65)⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z1774,(R u126 (R Z3209 u122 122) 126),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨Z956,Z2022,Z3668,Z956⟩,⟨Z1190,(R u126 Z2358 126),Z4103,Z1190⟩⟩,⟨⟨(R u76 Z184 76),Z1580,(R (R Z2802 u117 117) u120 120),(R u76 Z184 76)⟩,⟨(R u79 Z760 79),Z1822,Z3322,(R u79 Z760 79)⟩,⟨Z992,(R u57 Z2080 57),Z3825,Z992⟩,⟨(R u57 Z1242 57),(R u79 Z2417 79),Z4133,(R u57 Z1242 57)⟩⟩,⟨⟨Z400,(R Z1653 u92 92),(R u121 Z2937 121),Z400⟩,⟨(R u79 Z813 79),(R u37 Z1906 37),Z3489,(R u79 Z813 79)⟩,⟨(R u21 Z1078 21),(R (R Z2167 u108 108) u122 122),Z4018,(R u21 Z1078 21)⟩,⟨Z1331,(R u57 Z2490 57),Z1331,Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1340 u92 92) u122 122),Z2548,(R u1 Z5 1)⟩,⟨Z406,Z1712,(R u121 Z2942 121),Z406⟩,⟨Z883,(R u37 Z1912 37),Z3500,Z883⟩,⟨(R u21 Z1085 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z4030 u56 56) u120 120),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1458 21),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u65 Z67 65)⟩,⟨(R u76 Z499 76),Z1754,Z3105,(R u76 Z499 76)⟩,⟨Z927,(R u37 Z1969 37),Z3639,Z927⟩,⟨(R u21 Z1142 21),(R u101 Z2317 101),Z4058,(R u21 Z1142 21)⟩⟩,⟨⟨Z141,(R u126 Z1541 126),Z2687,Z141⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1791 u33 33),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R (R Z644 u5 5) u15 15)⟩,⟨Z968,Z2046,Z3756,Z968⟩,⟨(R Z1206 u56 56),Z2382,(R (R Z4110 u56 56) u120 120),(R Z1206 u56 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u79 Z1591 79),(R (R (R Z2853 u117 117) u120 120) u127 127),(R (R Z298 u69 69) u78 78)⟩,⟨Z777,(R Z1865 u108 108),Z3328,Z777⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u121 Z2106 121),Z3902,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1265 121),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4144 u56 56) u120 120),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2567 u52 52) u58 58) u178 178),(R u65 Z25 65)⟩,⟨(R u65 Z437 65),Z1727,(R u121 Z3027 121),(R u65 Z437 65)⟩,⟨Z898,(R u101 Z1934 101),Z3517,Z898⟩,⟨(R u85 Z1106 85),(R Z2217 u108 108),Z4038,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1500,Z2641,(R u65 Z71 65)⟩,⟨(R Z510 u78 78),(R Z1760 u97 97),(R u126 (R u121 Z3138 121) 126),(R Z510 u78 78)⟩,⟨Z936,(R u101 Z1986 101),Z3645,Z936⟩,⟨(R u85 Z1166 85),Z2330,Z4068,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z163 u12 12),(R u63 Z1557 63),(R Z2695 u120 120),(R Z163 u12 12)⟩,⟨(R u14 Z681 14),Z1800,(R u126 Z3303 126),(R u14 Z681 14)⟩,⟨Z972,(R Z2060 u120 120),Z3810,Z972⟩,⟨Z1219,(R u63 Z2390 63),Z4117,Z1219⟩⟩,⟨⟨(R u79 Z334 79),Z1614,(R u57 Z2925 57),(R u79 Z334 79)⟩,⟨Z797,(R Z1870 u108 108),Z3424,Z797⟩,⟨(R Z1040 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3908,(R Z1040 u92 92)⟩,⟨(R u121 Z1277 121),Z2465,(R (R Z4162 u56 56) u120 120),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1388 u75 75) u92 92),(R Z2588 u122 122),(R u1 Z39 1)⟩,⟨Z469,Z1732,(R u121 Z3040 121),Z469⟩,⟨(R Z904 u17 17),(R u101 Z1938 101),Z3525,(R Z904 u17 17)⟩,⟨(R u85 Z1110 85),(R (R Z2221 u75 75) u108 108),(R (R Z4046 u56 56) u120 120),(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1511,Z2645,(R u1 Z102 1)⟩,⟨(R (R Z534 u12 12) u15 15),Z1770,(R u126 (R Z3205 u122 122) 126),(R (R Z534 u12 12) u15 15)⟩,⟨Z945,(R u101 Z1999 101),Z3663,Z945⟩,⟨Z1182,(R u14 Z2342 14),Z4072,Z1182⟩⟩,⟨⟨(R u76 Z178 76),(R u63 Z1566 63),(R (R (R Z2777 u53 53) u56 56) u62 62),(R u76 Z178 76)⟩,⟨(R u14 Z690 14),(R Z1814 u97 97),Z3318,(R u14 Z690 14)⟩,⟨(R Z988 u81 81),(R u57 Z2070 57),Z3821,(R Z988 u81 81)⟩,⟨(R Z1231 u120 120),(R u79 Z2412 79),Z4125,(R Z1231 u120 120)⟩⟩,⟨⟨(R Z376 u136 136),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z376 u136 136)⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1895 101),Z3446,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u85 Z1062 85),Z2161,(R (R Z3914 u56 56) u120 120),(R u85 Z1062 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2486 u108 108),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1392 u75 75) u92 92),Z2594,(R u65 Z63 65)⟩,⟨Z479,Z1749,(R (R Z3100 u92 92) u122 122),Z479⟩,⟨Z922,Z1958,Z3608,Z922⟩,⟨(R u21 Z1130 21),(R u37 Z2284 37),Z4054,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u126 Z1530 126),Z2677,(R u65 Z118 65)⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z1782,(R u126 (R Z3210 u122 122) 126),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨(R Z957 u17 17),Z2029,Z3670,(R Z957 u17 17)⟩,⟨Z1193,(R u126 Z2361 126),Z4104,Z1193⟩⟩,⟨⟨(R u76 Z185 76),(R u79 Z1582 79),Z2806,(R u76 Z185 76)⟩,⟨(R u79 (R Z771 u75 75) 79),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3323,(R u79 (R Z771 u75 75) 79)⟩,⟨Z995,(R u121 Z2093 121),Z3854,Z995⟩,⟨(R u57 Z1245 57),(R u79 Z2421 79),Z4134,(R u57 Z1245 57)⟩⟩,⟨⟨Z401,(R Z1654 u92 92),(R u121 Z2938 121),Z401⟩,⟨(R u76 Z820 76),(R u37 Z1907 37),Z3491,(R u76 Z820 76)⟩,⟨(R u21 Z1080 21),(R Z2168 u122 122),Z4019,(R u21 Z1080 21)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1341,(R (R (R Z2562 u52 52) u58 58) u178 178),(R u1 Z9 1)⟩,⟨(R u1 Z408 1),Z1723,(R u121 Z2943 121),(R u1 Z408 1)⟩,⟨Z894,(R u37 Z1913 37),Z3501,Z894⟩,⟨(R Z1102 u150 150),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4031,(R Z1102 u150 150)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1467 21),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u65 Z68 65)⟩,⟨(R u76 Z500 76),Z1755,(R u63 (R u57 Z3117 57) 63),(R u76 Z500 76)⟩,⟨Z929,(R u37 Z1970 37),Z3641,Z929⟩,⟨(R u21 Z1144 21),(R u101 Z2322 101),(R (R Z4061 u56 56) u120 120),(R u21 Z1144 21)⟩⟩,⟨⟨Z147,(R u126 Z1544 126),Z2688,Z147⟩,⟨(R (R Z669 u69 69) u78 78),Z1796,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R (R Z669 u69 69) u78 78)⟩,⟨Z969,Z2048,Z3765,Z969⟩,⟨Z1213,Z2383,Z4111,Z1213⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u79 Z1596 79),(R (R (R Z2856 u117 117) u120 120) u127 127),(R (R Z326 u5 5) u15 15)⟩,⟨(R u14 Z791 14),(R Z1866 u108 108),Z3351,(R u14 Z791 14)⟩,⟨Z1031,Z2117,Z3903,Z1031⟩,⟨(R u121 Z1268 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4145,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2579,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z459,Z1728,(R u121 Z3028 121),Z459⟩,⟨Z899,(R u101 Z1935 101),Z3519,Z899⟩,⟨(R u85 Z1107 85),(R (R Z2218 u75 75) u108 108),Z4041,(R u85 Z1107 85)⟩⟩,⟨⟨Z88,Z1501,Z2642,Z88⟩,⟨Z528,(R Z1761 u97 97),(R u126 Z3187 126),Z528⟩,⟨Z941,(R u101 Z1987 101),Z3649,Z941⟩,⟨(R u85 Z1167 85),(R u14 Z2333 14),Z4069,(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 Z172 76),Z1558,(R Z2696 u120 120),(R u76 Z172 76)⟩,⟨(R u14 Z683 14),Z1801,(R u126 Z3306 126),(R u14 Z683 14)⟩,⟨Z980,(R Z2061 u120 120),Z3816,Z980⟩,⟨Z1220,(R u63 Z2394 63),(R (R Z4120 u56 56) u120 120),Z1220⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1627 u28 28) u160 160),(R u57 Z2926 57),(R u79 Z335 79)⟩,⟨(R (R Z802 u12 12) u15 15),(R u37 Z1873 37),Z3427,(R (R Z802 u12 12) u15 15)⟩,⟨(R Z1041 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3909,(R Z1041 u92 92)⟩,⟨Z1288,Z2471,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1389 u92 92),(R Z2589 u122 122),(R u1 Z43 1)⟩,⟨(R u14 Z476 14),(R Z1734 u33 33),(R u121 Z3041 121),(R u14 Z476 14)⟩,⟨(R Z906 u17 17),(R u101 Z1939 101),Z3545,(R Z906 u17 17)⟩,⟨(R u85 Z1111 85),(R Z2222 u75 75),Z4047,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u14 Z1512 14),Z2646,(R u1 Z103 1)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z1771,(R u126 (R Z3206 u122 122) 126),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,⟨Z946,Z2011,Z3665,Z946⟩,⟨Z1187,(R u14 Z2344 14),(R (R Z4075 u56 56) u120 120),Z1187⟩⟩,⟨⟨(R u76 Z181 76),(R u63 Z1571 63),(R u126 Z2796 126),(R u76 Z181 76)⟩,⟨(R (R u14 Z692 14) u142 142),Z1818,Z3319,(R (R u14 Z692 14) u142 142)⟩,⟨Z989,(R u57 Z2074 57),Z3823,Z989⟩,⟨Z1235,Z2413,Z4126,Z1235⟩⟩,⟨⟨(R Z377 u136 136),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2935 121),(R Z377 u136 136)⟩,⟨(R u79 Z811 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3470,(R u79 Z811 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2164 u108 108) u122 122),Z3915,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2487 u108 108),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1393 u75 75),Z2606,(R u65 Z64 65)⟩,⟨(R u76 Z488 76),Z1750,(R (R (R Z3101 u92 92) u108 108) u122 122),(R u76 Z488 76)⟩,⟨Z923,(R u37 Z1959 37),Z3613,Z923⟩,⟨(R u21 Z1131 21),(R u37 Z2287 37),Z4055,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u126 Z1533 126),Z2681,(R u65 Z126 65)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z1785,(R u63 Z3227 63),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨(R Z959 u17 17),(R Z2034 u56 56),Z3689,(R Z959 u17 17)⟩,⟨Z1194,(R u126 Z2367 126),Z4105,Z1194⟩⟩,⟨⟨(R u76 Z187 76),Z1584,(R u63 Z2823 63),(R u76 Z187 76)⟩,⟨(R u79 (R Z772 u75 75) 79),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3325,(R u79 (R Z772 u75 75) 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u121 Z2096 121),Z3866,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1248 57),(R u79 Z2426 79),(R (R Z4137 u56 56) u120 120),(R u57 Z1248 57)⟩⟩,⟨⟨Z403,(R Z1655 u92 92),(R u121 Z2939 121),Z403⟩,⟨(R u76 Z821 76),(R u37 Z1908 37),Z3495,(R u76 Z821 76)⟩,⟨(R u21 Z1081 21),(R (R Z2169 u108 108) u122 122),Z4022,(R u21 Z1081 21)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u121 Z2516 121),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1355,(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u1 Z420 1),Z1724,(R u121 Z2944 121),(R u1 Z420 1)⟩,⟨Z896,(R u101 Z1932 101),Z3505,Z896⟩,⟨(R u85 Z1103 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4034,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1470 u157 157),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u65 Z69 65)⟩,⟨(R u76 Z501 76),Z1757,(R u63 (R u57 Z3118 57) 63),(R u76 Z501 76)⟩,⟨(R Z930 u81 81),(R u37 Z1972 37),Z3642,(R Z930 u81 81)⟩,⟨(R u85 Z1156 85),Z2325,Z4062,(R u85 Z1156 85)⟩⟩,⟨⟨Z151,Z1553,Z2689,Z151⟩,⟨(R u14 Z672 14),Z1798,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u14 Z672 14)⟩,⟨Z970,Z2052,Z3773,Z970⟩,⟨Z1214,(R u63 Z2385 63),Z4114,Z1214⟩⟩,⟨⟨(R u79 Z331 79),Z1606,(R u57 Z2923 57),(R u79 Z331 79)⟩,⟨(R u14 Z792 14),(R Z1868 u108 108),Z3359,(R u14 Z792 14)⟩,⟨(R Z1036 u92 92),Z2135,Z3906,(R Z1036 u92 92)⟩,⟨(R u121 Z1271 121),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4150 u56 56) u120 120),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2580,Z35⟩,⟨(R u14 Z465 14),Z1729,(R u121 Z3029 121),(R u14 Z465 14)⟩,⟨Z901,(R u101 Z1936 101),Z3521,Z901⟩,⟨(R u85 Z1108 85),(R (R Z2219 u75 75) u108 108),Z4042,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u14 Z1503 14),Z2643,(R u1 Z90 1)⟩,⟨Z532,(R Z1763 u97 97),(R u126 Z3200 126),Z532⟩,⟨Z943,(R u101 Z1995 101),Z3651,Z943⟩,⟨(R u85 Z1168 85),(R u14 Z2336 14),Z4070,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u63 Z1560 63),(R Z2698 u120 120),(R u76 Z175 76)⟩,⟨(R u14 Z684 14),Z1808,(R (R Z3315 u120 120) u127 127),(R u14 Z684 14)⟩,⟨Z982,Z2064,Z3817,Z982⟩,⟨Z1222,(R u63 Z2399 63),Z4121,Z1222⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2927 57),(R u79 Z344 79)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1879 37),Z3428,(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1044 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3910,(R u21 Z1044 21)⟩,⟨Z1305,(R Z2483 u108 108),Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1390 u75 75) u92 92),(R Z2591 u122 122),(R u1 Z44 1)⟩,⟨(R u14 Z477 14),(R Z1735 u33 33),Z3052,(R u14 Z477 14)⟩,⟨(R Z908 u17 17),(R u101 Z1940 101),Z3557,(R Z908 u17 17)⟩,⟨(R u85 Z1112 85),Z2276,Z4050,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u14 Z1514 14),Z2675,(R u1 Z104 1)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z1773,(R u126 (R Z3207 u122 122) 126),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨Z954,Z2016,Z3666,Z954⟩,⟨Z1188,(R u14 Z2347 14),Z4076,Z1188⟩⟩,⟨⟨(R u76 Z182 76),(R Z1574 u15 15),(R u126 Z2797 126),(R u76 Z182 76)⟩,⟨(R (R u14 Z695 14) u142 142),Z1819,Z3321,(R (R u14 Z695 14) u142 142)⟩,⟨Z990,(R u57 Z2076 57),Z3824,Z990⟩,⟨(R u57 Z1239 57),(R u79 Z2415 79),(R (R Z4129 u56 56) u120 120),(R u57 Z1239 57)⟩⟩,⟨⟨Z399,Z1636,(R u121 Z2936 121),Z399⟩,⟨(R u79 Z812 79),Z1905,Z3488,(R u79 Z812 79)⟩,⟨(R u21 Z1077 21),(R (R Z2166 u108 108) u122 122),Z4017,(R u21 Z1077 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2488,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1449 21),Z2610,(R u65 Z65 65)⟩,⟨(R u76 Z489 76),Z1752,(R (R (R Z3102 u92 92) u108 108) u122 122),(R u76 Z489 76)⟩,⟨Z924,(R u37 Z1960 37),Z3632,Z924⟩,⟨(R u21 Z1133 21),(R u37 Z2296 37),Z4056,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1537,Z2682,(R u65 Z127 65)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z1787 u33 33),(R u63 Z3231 63),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R Z962 u17 17),(R Z2035 u56 56),Z3690,(R Z962 u17 17)⟩,⟨Z1196,(R u126 Z2369 126),Z4106,Z1196⟩⟩,⟨⟨Z190,(R u79 Z1585 79),(R u63 Z2824 63),Z190⟩,⟨(R u79 (R Z773 u75 75) 79),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3326,(R u79 (R Z773 u75 75) 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u121 Z2100 121),Z3868,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1251 57),(R Z2429 u127 127),Z4138,(R u57 Z1251 57)⟩⟩,⟨⟨Z404,(R Z1657 u92 92),(R u121 Z2940 121),Z404⟩,⟨(R u76 Z822 76),(R u37 Z1910 37),Z3496,(R u76 Z822 76)⟩,⟨(R u21 Z1082 21),Z2170,Z4025,(R u21 Z1082 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
