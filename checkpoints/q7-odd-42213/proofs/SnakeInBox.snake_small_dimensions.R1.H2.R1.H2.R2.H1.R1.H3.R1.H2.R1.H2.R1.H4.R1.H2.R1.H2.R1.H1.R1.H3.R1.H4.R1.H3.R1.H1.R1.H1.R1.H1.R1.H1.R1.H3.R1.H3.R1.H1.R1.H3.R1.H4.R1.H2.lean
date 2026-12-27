import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s2749243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274616867) (lf 57349) (lf 57349)) (lf 1417261) (lf 1744981) (lf 8523833435)) (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 1387137825643986964) (lf 1135026967093543068) (lf 3178761)) (node (node (lf 1252047976952643590) (lf 16644882534) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 581699) (lf 13208364209366475784230) (lf 3408201)) (node (lf 417827) (lf 12249124497688531337228) (lf 140203907735783) (lf 3375473))) (node (node (node (lf 1409359877) (lf 15302156388) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 118211661586583) (lf 69827243663455)) (node (node (lf 18143082831881) (lf 15436636262) (lf 18143082831881) (lf 18143082831881)) (lf 2039991) (lf 140202833862871) (lf 3293467)) (node (node (lf 1220745) (lf 139654889193596) (lf 1220745) (lf 1220745)) (lf 125908377247941) (lf 136905372803301) (lf 3473749)) (node (lf 88255274414894044026257412) (lf 7449731143) (lf 13577312605488510795824) (lf 3219847))) (node (node (node (lf 2617319431) (lf 13087604776) (lf 2617319431) (lf 2617319431)) (lf 3288719401) (lf 16711950553) (lf 9408965512754617893054)) (node (node (lf 10134659219) (lf 15772319828) (lf 10134659219) (lf 10134659219)) (lf 8389091357) (lf 193520556818464) (lf 3506473)) (node (lf 1286173) (lf 127008023109831) (lf 68727060930661) (lf 3408225)) (node (lf 56628540137479) (lf 1712209) (lf 811091) (lf 3539327))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 14698586269) (lf 3187075)) (node (node (lf 10537312403) (lf 15033262176) (lf 10537312403) (lf 10537312403)) (lf 69823216705591) (lf 1603336999258325028) (lf 3424567)) (node (lf 1318945) (lf 647245) (lf 139104127590605) (lf 3359079)) (node (lf 1333091880732508168) (lf 123709085556881) (lf 16712130791) (lf 10940022812)))) (node (node (node (node (lf 9518817198302440767492) (lf 12214255651) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 368677) (lf 1531270608053633044) (lf 16980599003)) (node (node (lf 918828892453707908) (lf 16644489270) (lf 918828892453707908) (lf 918828892453707908)) (lf 34638307680279) (lf 69825498701915) (lf 3244303)) (node (node (lf 1499287) (lf 16108052592) (lf 1499287) (lf 1499287)) (lf 1630403) (lf 131407143297191) (lf 3539273)) (node (lf 1466531) (lf 14027432077) (lf 140203907735727) (lf 3482023))) (node (node (node (lf 4630814725) (lf 1925283) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 9076798002144061571222) (lf 1720444884832075838)) (node (node (lf 82209907429036952849055752) (lf 16107724912) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 136351657132200) (lf 17114603743) (lf 3178789)) (node (lf 1777801) (lf 1026937276964839618) (lf 1080992019110461608) (lf 3408215)) (node (lf 125906229502117) (lf 100949364644900102929432590) (lf 141303419363537) (lf 3391869))) (node (node (node (lf 4764917767) (lf 125355600674856) (lf 4764917767) (lf 4764917767)) (lf 62125695672361) (lf 12765696389844703002650) (lf 141304358969585)) (node (node (lf 12013756563) (lf 139652204838996) (lf 12013756563) (lf 12013756563)) (lf 368669) (lf 17248821471) (lf 3244331)) (node (lf 10537361557) (lf 1035945575865442498) (lf 68727060930605) (lf 3514795)) (node (lf 127005875314855) (lf 6510223437) (lf 2056439) (lf 100065222246416))) (node (node (node (lf 9740061023700435124228) (lf 12080472116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1080961228892078224) (lf 15101239453) (lf 3252619)) (node (node (lf 117110136283283) (lf 138553498501216) (lf 117110136283283) (lf 117110136283283)) (lf 17114325179) (lf 130307497435301) (lf 3277117)) (node (lf 1297089471455658000) (lf 1695949) (lf 9298240007368015970476) (lf 3506535)) (node (lf 11342749833) (lf 1728595) (lf 17114783927) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 1597603) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 1761367) (lf 9372081034554964132026)) (node (node (lf 9731956871) (lf 14228676692) (lf 9731956871) (lf 9731956871)) (lf 1396149973036711958) (lf 69825364451415) (lf 3178773)) (node (node (lf 14429642899) (lf 16913358972) (lf 14429642899) (lf 14429642899)) (lf 5704884293) (lf 9076843046387410583718) (lf 3260747)) (node (lf 55528357437477) (lf 1941709) (lf 140203773255855) (lf 3391859))) (node (node (node (lf 11074117765) (lf 2031779) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 136903762043093) (lf 141304358985951)) (node (node (lf 7674638247921714299016) (lf 16913031292) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819325083) (lf 140202699579599) (lf 3211559)) (node (lf 10537361555) (lf 5839118407) (lf 909419) (lf 3539287)) (node (lf 8412490009117514285188) (lf 14027448463) (lf 9445818464107210014896) (lf 3506557))) (node (node (node (lf 11208302727) (lf 131952670539816) (lf 11208302727) (lf 11208302727)) (lf 62125695639569) (lf 16846151899) (lf 141304224751841)) (node (node (lf 46731190509587) (lf 14362173526) (lf 46731190509587) (lf 46731190509587)) (lf 8389042205) (lf 6913040483) (lf 3457327)) (node (lf 12819062935) (lf 4765294601) (lf 110016382146554406048989228) (lf 3309923)) (node (lf 8486322024707362447522) (lf 7584096337) (lf 2056419) (lf 123154966773776))) (node (node (node (lf 9731907717) (lf 138550545711156) (lf 9731907717) (lf 9731907717)) (lf 3691405331) (lf 16980287693) (lf 3326211)) (node (node (lf 12147925125) (lf 15772450916) (lf 12147925125) (lf 12147925125)) (lf 17114325167) (lf 1062975421309026468) (lf 3440961)) (node (lf 1319057) (lf 1794255) (lf 62129856897071) (lf 3244397)) (node (lf 10994736881380318609442) (lf 6107619411) (lf 16712130793) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (lf 1062946280693858444) (lf 1540278906820018198) (lf 17249050875)) (node (node (lf 11745222791) (lf 15033983072) (lf 11745222791) (lf 11745222791)) (lf 105015642742935) (lf 123710025195735) (lf 3277079)) (node (node (lf 1237141) (lf 138554572243056) (lf 1237141) (lf 1237141)) (lf 5704818693) (lf 136904835916005) (lf 3359055)) (node (lf 55528894341157) (lf 5436465223) (lf 62129856946257) (lf 3252619))) (node (node (node (lf 13221798021) (lf 17046986878) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 16711885015) (lf 9445881521099734106302)) (node (node (lf 1204243) (lf 123159530176596) (lf 1204243) (lf 1204243)) (lf 483381) (lf 9371954918371161194702) (lf 3375401)) (node (lf 120407060603027) (lf 6912794631) (lf 1958123) (lf 3490139)) (node (lf 30239321546759) (lf 16040845519) (lf 9445818463007429755056) (lf 3408255))) (node (node (node (lf 11208417415) (lf 100067638165556) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 15101288661) (lf 1157564759124345056)) (node (node (lf 46732801122309) (lf 138552827412566) (lf 46732801122309) (lf 46732801122309)) (lf 8523341883) (lf 59930162520133) (lf 3506485)) (node (lf 999903581619568790) (lf 1477224662940811272) (lf 132507057823949) (lf 3424613)) (node (lf 22542605918217) (lf 132506252353743) (lf 1859763) (lf 16644177936))) (node (node (node (lf 9887797121271134814221) (lf 116560447045686) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 6863008549520194945170) (lf 1135030266031145164) (lf 3514795)) (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (lf 401441) (lf 1612349146651181126) (lf 3547567)) (node (lf 123705863938193) (lf 5436448837) (lf 69826438291503) (lf 3244399)) (node (lf 1433763) (lf 14295916691) (lf 1153058410315186392) (lf 131951865233436))))) (node (node (node (node (node (lf 155653) (lf 11275624488) (lf 155653) (lf 155653)) (lf 3288703013) (lf 186922681647172) (lf 8523833403)) (node (node (lf 112710479126669) (lf 12214689846) (lf 112710479126669) (lf 112710479126669)) (lf 12148056213) (lf 1135030265628426396) (lf 3178765)) (node (node (lf 1237139) (lf 138553901154406) (lf 1237139) (lf 1237139)) (lf 680003) (lf 131407277777095) (lf 3424585)) (node (lf 811043) (lf 14027432133) (lf 132507192058063) (lf 3408241))) (node (node (node (lf 2483101701) (lf 15435874339) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 122609976533143) (lf 69827243663423)) (node (node (lf 82208726765350394861289480) (lf 876611) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1482921) (lf 15101321431) (lf 3178785)) (node (lf 14563844233) (lf 117111747289221) (lf 132506789388457) (lf 3490133)) (node (lf 95119098552453) (lf 5302181903) (lf 1657386792661942320) (lf 3277179))) (node (node (node (lf 4764803079) (lf 116559507521576) (lf 4764803079) (lf 4764803079)) (lf 62125695688745) (lf 1117015867454570708) (lf 141304359002361)) (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (lf 434221) (lf 1585320401457250336) (lf 3522857)) (node (lf 1946378261) (lf 118211393151111) (lf 62129722662989) (lf 3440993)) (node (lf 88859811084653856798556166) (lf 6510223439) (lf 811059) (lf 85771570872336))) (node (node (node (lf 2751537159) (lf 123157382692916) (lf 2751537159) (lf 2751537159)) (lf 797232803100295312) (lf 16980336797) (lf 3195139)) (node (node (lf 12147925139) (lf 15772418144) (lf 12147925139) (lf 12147925139)) (lf 69823216672815) (lf 1603340847750348836) (lf 3473719)) (node (lf 2214830097) (lf 745549) (lf 139104127590573) (lf 3408231)) (node (lf 1333091880732491784) (lf 132505178579089) (lf 16712130775) (lf 92369446043676)))) (node (node (node (node (lf 1106053) (lf 12215148598) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 186922681532436) (lf 16980598971)) (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (lf 30239992635415) (lf 53332690001999) (lf 3408145)) (node (node (lf 1761431) (lf 2031723) (lf 1761431) (lf 1761431)) (lf 1728707) (lf 9076870068535266394310) (lf 3162443)) (node (lf 1859747) (lf 1679557) (lf 140203773452495) (lf 3506545))) (node (node (node (lf 78582687194285503361908741) (lf 16107044899) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 91277957943850287122137102) (lf 9076770979996205891734) (lf 1720444884831944766)) (node (node (lf 79724190736521) (lf 2031683) (lf 79724190736521) (lf 79724190736521)) (lf 516155) (lf 140202699612375) (lf 3227941)) (node (lf 972865490509791368) (lf 954875284410613892) (lf 1117020816129425576) (lf 3424599)) (node (lf 125905692565637) (lf 14027448519) (lf 141303419314385) (lf 3416479))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 7583703085) (lf 1827035) (lf 141304358969569)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 1024045) (lf 15101272273) (lf 3260715)) (node (lf 720662262378037388) (lf 963883583311200390) (lf 68726792429645) (lf 3539297)) (node (lf 127004935774343) (lf 7583965261) (lf 2023651) (lf 9664225296))) (node (node (node (lf 9731907719) (lf 15772057652) (lf 9731907719) (lf 9731907719)) (lf 1466419) (lf 16980385997) (lf 3260675)) (node (node (lf 10537312389) (lf 139653010145376) (lf 10537312389) (lf 10537312389)) (lf 12819292335) (lf 1062977070778040516) (lf 3350935)) (node (lf 1319069) (lf 1679555) (lf 1957999) (lf 3539303)) (node (lf 15637815465) (lf 5839167571) (lf 16577781975) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 14227767331) (lf 1204359) (lf 1204359)) (lf 11611185293) (lf 52232641372183) (lf 2072701)) (node (node (lf 11745239183) (lf 14362001475) (lf 11745239183) (lf 11745239183)) (lf 1396146124410372118) (lf 69825364418639) (lf 3227925)) (node (node (lf 118209782145171) (lf 17046683755) (lf 118209782145171) (lf 118209782145171)) (lf 6778626117) (lf 9076870068535266164902) (lf 3293515)) (node (lf 29139809902597) (lf 1679501) (lf 8855513644349823500462) (lf 3424627))) (node (node (node (lf 13221601413) (lf 16912449571) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 14564384981) (lf 141304358887647)) (node (node (lf 7674638256168252850316) (lf 17046683715) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550824091) (lf 14967038159) (lf 3227943)) (node (lf 12550643867) (lf 6912860231) (lf 876643) (lf 3359067)) (node (lf 1368103) (lf 14966972615) (lf 8892402629997261095088) (lf 3539325))) (node (node (node (lf 13355786375) (lf 16644374568) (lf 13355786375) (lf 13355786375)) (lf 7583703057) (lf 14967070875) (lf 141304224686305)) (node (node (lf 46732801122323) (lf 15772336214) (lf 46732801122323) (lf 46732801122323)) (lf 11658900732827557789724) (lf 106993846205060452603936802) (lf 3375413)) (node (lf 12819030159) (lf 5436399625) (lf 110016824881924623630434348) (lf 3342691)) (node (lf 8486285992611741450374) (lf 6510223377) (lf 2056403) (lf 125353990062096))) (node (node (node (lf 11342520453) (lf 139650057355316) (lf 11342520453) (lf 11342520453)) (lf 12550840499) (lf 14295867549) (lf 3350935)) (node (node (lf 14295408773) (lf 131956697071716) (lf 14295408773) (lf 14295408773)) (lf 1144019321196298414) (lf 1062977070777794724) (lf 3473729)) (node (lf 1843361) (lf 1794243) (lf 69826572574799) (lf 3309933)) (node (lf 1433773) (lf 5839151123) (lf 17249018089) (lf 125354795368476)))) (node (node (node (node (lf 1597587) (lf 15033172003) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 1540282755446259734) (lf 17249050861)) (node (node (lf 13892706439) (lf 15301640259) (lf 13892706439) (lf 13892706439)) (lf 9076653868811560468630) (lf 140202833862875) (lf 3293463)) (node (node (lf 1319063) (lf 139654083887216) (lf 1319063) (lf 1319063)) (lf 6778560517) (lf 128108608659625) (lf 3375445)) (node (lf 55528894275589) (lf 6376005711) (lf 62129722499121) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 98967321215016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 136904298930389) (lf 9445881521099733975230)) (node (node (lf 1543675923) (lf 125358553464916) (lf 1543675923) (lf 1543675923)) (lf 483357) (lf 1843297) (lf 3408169)) (node (lf 12550627475) (lf 56630687948871) (lf 1925347) (lf 3211615)) (node (lf 56628540153895) (lf 14966972559) (lf 1007715) (lf 3441023))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (lf 97318390276241) (lf 16980386011) (lf 1157564758855909600)) (node (node (lf 10182836931262867980292) (lf 139652339056726) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4228309039) (lf 59930162274341) (lf 3522869)) (node (lf 999903581619568782) (lf 180324605132808) (lf 132507057823917) (lf 3457381)) (node (lf 10920688686960707141640) (lf 123709085573265) (lf 1728691) (lf 138548129792016))) (node (node (node (lf 9887797121271134789636) (lf 117659958689846) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1482805) (lf 1008926177527169180) (lf 3522821)) (node (node (lf 47832446984211) (lf 15435915366) (lf 47832446984211) (lf 47832446984211)) (lf 175926021586976) (lf 1612349146651181094) (lf 3293511)) (node (lf 15100813457) (lf 7315529805) (lf 110620845065368920025317422) (lf 3285391)) (node (lf 1532079) (lf 14698602707) (lf 2056315) (lf 16644276252))))) (node (node (node (node (node (lf 548871) (lf 12080021539) (lf 548871) (lf 548871)) (lf 401453) (lf 1531270608053633044) (lf 114248139091603012690067514)) (node (node (lf 95118293049477) (lf 15772074038) (lf 95118293049477) (lf 95118293049477)) (lf 99517749035156) (lf 1826911) (lf 3293453)) (node (node (lf 14429642899) (lf 139653412798566) (lf 14429642899) (lf 14429642899)) (lf 811075) (lf 128108608413863) (lf 3457353)) (node (lf 1351843) (lf 1712333) (lf 132507192058031) (lf 3441009))) (node (node (node (lf 2483200005) (lf 15436374118) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 9076798002144061571270) (lf 69826438225983)) (node (node (lf 82209907429028706310520840) (lf 1925187) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 2039989) (lf 140202833862863) (lf 3211553)) (node (lf 1319049) (lf 125907840311429) (lf 136904835899561) (lf 3539285)) (node (lf 125906229469349) (lf 7449862223) (lf 1657386792527724592) (lf 3309947))) (node (node (node (lf 1543626759) (lf 117659019165736) (lf 1543626759) (lf 1543626759)) (lf 7583703087) (lf 1794139) (lf 141304359002353)) (node (node (lf 10403111059) (lf 16644735060) (lf 10403111059) (lf 10403111059)) (lf 434205) (lf 193520556703776) (lf 3162411)) (node (lf 2214830101) (lf 127007486173319) (lf 62129722662957) (lf 3473761)) (node (lf 88859811120685952352403462) (lf 7583965263) (lf 679987) (lf 92368640737296))) (node (node (node (lf 2751537157) (lf 125356405981236) (lf 2751537157) (lf 2751537157)) (lf 1080961229026328744) (lf 15101239501) (lf 3219847)) (node (node (lf 14295408787) (lf 131956428636256) (lf 14295408787) (lf 14295408787)) (lf 12819325111) (lf 128108474425541) (lf 3506487)) (node (lf 6509830173) (lf 745551) (lf 130307497500845) (lf 3424615)) (node (lf 11879653543) (lf 132506252353681) (lf 17114783975) (lf 98966515908636)))) (node (node (node (node (lf 1204357) (lf 548899) (lf 1204357) (lf 1204357)) (lf 892973) (lf 14295916741) (lf 17114816731)) (node (node (lf 1216014781417381894) (lf 139650191573046) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 34638307581975) (lf 69825498701911) (lf 3490065)) (node (node (lf 14429642887) (lf 2031851) (lf 14429642887) (lf 14429642887)) (lf 1859779) (lf 9076870068535266394278) (lf 3195211)) (node (lf 1351717) (lf 15906480325) (lf 140203773452463) (lf 3539313))) (node (node (node (lf 11074084997) (lf 16107462768) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 9076798002144061472918) (lf 1720444884026638398)) (node (node (lf 6493974569610265067656) (lf 2031811) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1007675) (lf 14967070935) (lf 3309861)) (node (lf 50029725442067) (lf 1026932878448541828) (lf 1117024664621465768) (lf 3473751)) (node (lf 125906229436549) (lf 14966989007) (lf 141303419314353) (lf 3441021))) (node (node (node (lf 9597689991) (lf 11275165736) (lf 9597689991) (lf 9597689991)) (lf 3288670225) (lf 2056411) (lf 141304358904033)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1024029) (lf 9445746397715736690848) (lf 3309867)) (node (lf 12819112087) (lf 1035941177349128326) (lf 68726792429613) (lf 3195235)) (node (lf 127005338427527) (lf 62128917192781) (lf 2023635) (lf 116557896908816))) (node (node (node (lf 92918464454791) (lf 131953475846196) (lf 92918464454791) (lf 92918464454791)) (lf 3691421747) (lf 15101173917) (lf 3293443)) (node (node (lf 12147990677) (lf 126459138850916) (lf 12147990677) (lf 12147990677)) (lf 140200551833775) (lf 1062977070778040484) (lf 3375425)) (node (lf 10805813393) (lf 1794253) (lf 69826572574823) (lf 3178861)) (node (lf 15637749897) (lf 6107603027) (lf 16577781943) (lf 116558702215196)))) (node (node (node (node (lf 1335431) (lf 14228414548) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 1540282755446358086) (lf 8389615725)) (node (node (lf 13892722831) (lf 14362894422) (lf 13892722831) (lf 13892722831)) (lf 1396149973036613654) (lf 12913288357932669026382) (lf 3162391)) (node (node (lf 14429642887) (lf 17047576702) (lf 14429642887) (lf 14429642887)) (lf 5167947781) (lf 9076870067985174806694) (lf 3342667)) (node (lf 55528894308389) (lf 15906480269) (lf 9372026984762365821102) (lf 3473779))) (node (node (node (lf 11074183301) (lf 16912769148) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 136904298930391) (lf 140203773386943)) (node (node (lf 7674638256168252850312) (lf 17047249022) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16845856923) (lf 17114587351) (lf 3309863)) (node (lf 14698127515) (lf 6912925767) (lf 1007723) (lf 3391835)) (node (lf 30239724216359) (lf 16040714439) (lf 9445818464107209818288) (lf 3359103))) (node (node (node (lf 11208351879) (lf 138549740404776) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 14698569883) (lf 141303956250849)) (node (node (lf 46731190509573) (lf 131955757547606) (lf 46731190509573) (lf 46731190509573)) (lf 1564735) (lf 15504023779) (lf 3391797)) (node (lf 855771900466610318) (lf 180325276237892) (lf 110016824868412175078228012) (lf 3375461)) (node (lf 1384489) (lf 7583965201) (lf 2056371) (lf 126453501706256))) (node (node (node (lf 11342585993) (lf 12214362166) (lf 11342585993) (lf 11342585993)) (lf 12148170899) (lf 16980287645) (lf 3416479)) (node (node (lf 14295670933) (lf 16644866148) (lf 14295670933) (lf 14295670933)) (lf 516145) (lf 1892455) (lf 3506497)) (node (lf 10805813393) (lf 1053962173398220994) (lf 69826572574767) (lf 3342701)) (node (lf 1532077) (lf 14430150867) (lf 17249018073) (lf 126454307012636)))) (node (node (node (node (lf 873787397950718084) (lf 15033720928) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 122610110881991) (lf 140754468946156)) (node (node (lf 13892968591) (lf 15302418532) (lf 13892968591) (lf 13892968591)) (lf 1499317) (lf 15101321435) (lf 3326231)) (node (node (lf 1237129) (lf 16913465468) (lf 1237129) (lf 1237129)) (lf 55531042086981) (lf 136905372803303) (lf 3391829)) (node (lf 88253503491431971867082756) (lf 7449747535) (lf 1657386792662171728) (lf 3187075))) (node (node (node (lf 1105927) (lf 100066832859176) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 15101272277) (lf 9445881521099197104318)) (node (node (lf 1812111379) (lf 126458065109076) (lf 1812111379) (lf 1812111379)) (lf 1024059) (lf 53332689952801) (lf 3424553)) (node (lf 14698373275) (lf 56630687883271) (lf 2056427) (lf 3318163)) (node (lf 56627600613383) (lf 16040714383) (lf 1007699) (lf 3473791))) (node (node (node (lf 13356032135) (lf 13087703092) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 15101288605) (lf 1157563659344281824)) (node (node (lf 10182981046450943836164) (lf 125359358771296) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8523341879) (lf 1603340847750594628) (lf 3359031)) (node (lf 999903581619536014) (lf 180325276237832) (lf 139104396091597) (lf 3506533)) (node (lf 1333091880732508196) (lf 132505178595473) (lf 1126035161941164210) (lf 139647641436176))) (node (node (node (lf 86321394720901) (lf 123157516910646) (lf 86321394720901) (lf 86321394720901)) (lf 3557187605) (lf 1135030266031145116) (lf 3547567)) (node (node (lf 47832446984199) (lf 15772467302) (lf 47832446984199) (lf 47832446984199)) (lf 1597507) (lf 1612345298024710182) (lf 3342663)) (node (lf 303139) (lf 7315497029) (lf 110621361578709332567638062) (lf 3309935)) (node (lf 1925295) (lf 14430134419) (lf 8523849851) (lf 138548935098396))))) (node (node (node (node (node (lf 548883) (lf 12080930868) (lf 548883) (lf 548883)) (lf 7315267629) (lf 186922681647124) (lf 17114833147)) (node (node (lf 112711552966797) (lf 131953610063926) (lf 112711552966797) (lf 112711552966797)) (lf 1499191) (lf 53332690034775) (lf 3211535)) (node (node (lf 1237127) (lf 16107044971) (lf 1237127) (lf 1237127)) (lf 1614019) (lf 127008828350631) (lf 3490121)) (node (lf 1368227) (lf 15906513101) (lf 140203907735759) (lf 3457393))) (node (node (node (lf 4630683653) (lf 1335403) (lf 4630683653) (lf 4630683653)) (lf 4228243471) (lf 8191327264458147414166) (lf 1720444884832075870)) (node (node (lf 82209907429036952849072136) (lf 16107044931) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 2039977) (lf 15101321423) (lf 3326241)) (node (lf 1777825) (lf 125908377182341) (lf 136905372803241) (lf 3359063)) (node (lf 99517413499013) (lf 7449731087) (lf 141303419363565) (lf 3375485))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 3288703017) (lf 8255168603) (lf 141304359002337)) (node (node (lf 12013723795) (lf 138552693194836) (lf 12013723795) (lf 12013723795)) (lf 1024053) (lf 15101321433) (lf 3195179)) (node (lf 1946329101) (lf 127008023044231) (lf 68727060930637) (lf 3490145)) (node (lf 127005338443943) (lf 62128917192783) (lf 1666398938913718322) (lf 98965710602256))) (node (node (node (lf 2751602697) (lf 126455917625396) (lf 2751602697) (lf 2751602697)) (lf 1080961229026295952) (lf 16980386005) (lf 3227907)) (node (node (lf 99516339626131) (lf 16644833376) (lf 99516339626131) (lf 99516339626131)) (lf 140200551866551) (lf 128108474179749) (lf 3522871)) (node (lf 6509830161) (lf 12175328519692063703106) (lf 8855504637150434525356) (lf 3457383)) (node (lf 97318121824393) (lf 1080987069898670284) (lf 17114783959) (lf 100066027552796)))) (node (node (node (node (lf 1335429) (lf 1335363) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 972894631594852500) (lf 17114816699)) (node (node (lf 1216014783430647814) (lf 14227767363) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1396149973036711974) (lf 69825498701903) (lf 3522833)) (node (node (lf 14429905047) (lf 16912449643) (lf 14429905047) (lf 14429905047)) (lf 1613893) (lf 8781695141208057757862) (lf 3244363)) (node (lf 29140078370853) (lf 13758931085) (lf 131407143362735) (lf 3359091))) (node (node (node (lf 13221568645) (lf 2031651) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 9076798001593970114710) (lf 14093884496544365527102)) (node (node (lf 7674566190327676371080) (lf 16912449603) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8254906427) (lf 17114587355) (lf 3326245)) (node (lf 1270046982634954770) (lf 1630279) (lf 893035) (lf 3490135)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 9445818464107210014928) (lf 3473789))) (node (node (node (lf 10134560903) (lf 15771959336) (lf 10134560903) (lf 10134560903)) (lf 7583703081) (lf 1794203) (lf 141304224751857)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 8389042221) (lf 1859683) (lf 3326251)) (node (lf 10403111055) (lf 5436399685) (lf 110016824881924623630630956) (lf 3228003)) (node (lf 6715398561535624495238) (lf 62127843418129) (lf 2023603) (lf 117657408552976))) (node (node (node (lf 11342520455) (lf 16644472884) (lf 11342520455) (lf 11342520455)) (lf 3959873587) (lf 16980385949) (lf 3318163)) (node (node (lf 14295474325) (lf 15301697636) (lf 14295474325) (lf 14295474325)) (lf 17114325175) (lf 1044961022799544484) (lf 3408193)) (node (lf 15100813469) (lf 1695939) (lf 62129856897103) (lf 3195245)) (node (lf 385069) (lf 5704933395) (lf 16577650871) (lf 117658213859356)))) (node (node (node (node (lf 1597575) (lf 14362001443) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 1540282755446358038) (lf 208915598884972)) (node (node (lf 113811198713999) (lf 15033172035) (lf 113811198713999) (lf 113811198713999)) (lf 11437260579116744491030) (lf 12913288357382577635406) (lf 3211543)) (node (node (lf 14429905047) (lf 16644964464) (lf 14429905047) (lf 14429905047)) (lf 6778691653) (lf 132506789404901) (lf 3391821)) (node (lf 55528088969221) (lf 1695823) (lf 1974385) (lf 3506547))) (node (node (node (lf 13221666949) (lf 17046683683) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 15101272279) (lf 9445881521099734106334)) (node (node (lf 7674638256168252833928) (lf 117661971955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1126004372998078618) (lf 17114587343) (lf 3326247)) (node (lf 102814874558611) (lf 5839052807) (lf 1941739) (lf 3440987)) (node (lf 56628003282983) (lf 13893165199) (lf 9445818464106941382832) (lf 3383707))) (node (node (node (lf 13355835527) (lf 139649252048936) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 16846119067) (lf 1157564759124410592)) (node (node (lf 46732801187861) (lf 16644751446) (lf 46732801187861) (lf 46732801187861)) (lf 4228341815) (lf 1876069) (lf 3473717)) (node (lf 999887088542466190) (lf 1477224662940811272) (lf 139104396091621) (lf 3391845)) (node (lf 26940786663461) (lf 62128917192721) (lf 1859795) (lf 131951059927056))) (node (node (node (lf 756683911430455428) (lf 13087719478) (lf 756683911430455428) (lf 756683911430455428)) (lf 12550824083) (lf 16980222109) (lf 3449251)) (node (node (lf 117108525670533) (lf 138553766936676) (lf 117108525670533) (lf 117108525670533)) (lf 516129) (lf 61029808136231) (lf 3522881)) (node (lf 15100813469) (lf 1679437) (lf 69826438291535) (lf 3211631)) (node (lf 1925293) (lf 14698586323) (lf 16712016089) (lf 10469859356)))) (node (node (node (node (lf 1089541) (lf 15301640227) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 122609976631495) (lf 2089087)) (node (node (lf 927837190414786694) (lf 15435874371) (lf 927837190414786694) (lf 927837190414786694)) (lf 1499305) (lf 123710025162959) (lf 3162395)) (node (node (lf 1777815) (lf 17047683198) (lf 1777815) (lf 1777815)) (lf 55531042021381) (lf 136904835915945) (lf 3424597)) (node (lf 88255274378863047984037892) (lf 6375989319) (lf 1657386792662171696) (lf 3195259))) (node (node (node (lf 1543577607) (lf 11274838056) (lf 1543577607) (lf 1543577607)) (lf 1450033) (lf 16711885013) (lf 9445881518900173848766)) (node (node (lf 5570207763) (lf 14227955796) (lf 5570207763) (lf 5570207763)) (lf 8389091381) (lf 193520556818512) (lf 3457321)) (node (lf 981886983818403986) (lf 98531217821735768159698950) (lf 1941613) (lf 3375457)) (node (lf 56628540203047) (lf 8781650092566125265038) (lf 1007667) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 116560312827956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833297) (lf 16980336853) (lf 3162371)) (node (node (lf 10182981059645553156114) (lf 126458870415456) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8523341871) (lf 1603340847750594596) (lf 3408183)) (node (lf 999903581216882830) (lf 180325276221448) (lf 139104396091565) (lf 3539301)) (node (lf 1333088032240467976) (lf 132506252353741) (lf 17114800375) (lf 10469269532))) (node (node (node (lf 95117487743109) (lf 125356540198966) (lf 95117487743109) (lf 95117487743109)) (lf 3557072917) (lf 1135030266031079580) (lf 3383707)) (node (node (lf 1252030384766599174) (lf 131956831289446) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 565315) (lf 1612349146650951718) (lf 3375433)) (node (lf 319523) (lf 7315496973) (lf 110621361574202983892762670) (lf 3342703)) (node (lf 1053944579064430754) (lf 8043744303020015894674) (lf 8389615707) (lf 139648446742556))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1052302c5350c09 0x122c20a4923866a 0x11d43fd49258676 0x72494c2c5124f) (w 0x1d0a495c06b00e2 0x17f4315492d8f36 0x24c61f58416925f 0x100a499c2130295)) (q (w 0x18aa49ac6170b7a 0x1eac3ab49378b7a 0x109249dc7831273 0x1c9a49ec5e70962) (w 0x1edc36e493f8f6e 0x250e3d587a89283 0xa3a4a2c6170e82 0x67c0f882e3036a))) (q (q (w 0x198433486a90d92 0x251e004865f0cce 0x18da4a4c56d0c51 0xa424a5c5cd0ba6) (w 0x1b944a6c62b0b7e 0x1cbc33b86790f76 0x12741ba494f8e56 0x171420b4951894e)) (q (w 0x25561f5840692a7 0x42c4abc5e70851 0x10a42f5834c92b3 0x1edc3da495b884e) (w 0x4c4073814a92bb 0x40c083801c92bf 0x109c2e6842c92c3 0x10b64a18782884f)))) (q (q (q (w 0x13e24b1c59d0c2e 0x1edc38d496589a2 0x1c324b4c72712cf 0x1edc39f496b8f42) (w 0x130c4b7c7b512db 0x25ce4b4840892e3 0x1e3e33f878f0b8d 0xa8c4bac2a510a5)) (q (w 0x25e632185f892ef 0x25ee3b387890e59 0x1c724bec5c109c1 0x26063a0897f8f56) (w 0x10544b6c96d0e4d 0x1d1e3a487469307 0x261e26189858dea 0x10a238fc79b0e3d))) (q (q (w 0x16f431349898946 0x21ba4c6c4151317 0x25dc4c7c83b054e 0x10161f5840492ef) (w 0x18aa4c8c6070c39 0x1edc376499385ba 0x3fe34b80fe932b 0xa3c4cbc9410dd9)) (q (w 0x5ac0aa499985f6 0x1f9407a87ec9337 0x267e0b58156933b 0x236a4d0c6dd051d) (w 0x1e024d1c5df0bc6 0x269e3b089a58f6e 0x26a643780f51189 0x1872337c66f0d35))))) (q (q (q (q (w 0x265c17d469b8baa 0x1b3439e87129357 0x7fa4d6c1f106ce 0x26324d7c5390b12) (w 0x1b3a1d1c3a3074e 0x10521d3c1f10ce6 0x12d44ac46cf926e 0x26360b5812a92b3)) (q (w 0x267407680ef10bd 0x130c4c282fa933b 0x1a76339869c9363 0x7236ac7ab0da9) (w 0x2222456c831115a 0x1b624d9c29f054e 0x26d614087230e92 0x26e613689b78812))) (q (q (w 0x1d6c4ddc7890e41 0x26fe2708409137b 0x7fa4e0c9810989 0x26543da42e785ce) (w 0x270e4e0840a932b 0x10aa4e2c7490e45 0x128c21349c78bb6 0x272e3db87609393)) (q (w 0xa9c42b49cd8eaa 0x2746300862a939f 0x1332366c6cd03e1 0x1ed24e9c1730952) (w 0x18b42d189a5934a 0x275e4d2862893ab 0x2766225838b06e9 0x25824edc937082d)))) (q (q (q (w 0x27760858819112a 0x2586448881512c1 0x277e07980e50039 0x235416e824f1331) (w 0x2666321864f11b6 0x1f3c05a811d02b9 0x103a4f0c16102ce 0x18424ecc9df13b2)) (q (w 0x7f40fd84510c62 0x24ae098892a8c63 0x27661fa89d90851 0x12d44ac85d30c81) (w 0x278e152885e93bf 0x279615082a510b1 0x17724f3c2a110f1 0x276408282790c32))) (q (q (w 0xb74147461987ea 0x3ac070801c93d3 0x1af43cd86f093d7 0xecc22984b893db) (w 0x1dda229c15d02aa 0x12e62bd836712d6 0x19e43dd872f0d9d 0xa3c37086e50cee)) (q (w 0x1caa367c2dd091a 0x27c63dd89ef8f36 0x17144c989f3882a 0x1b3e24686cf0b7e) (w 0x1d0c4fac79b0e05 0x130c4fcc35d13ef 0x27f6303863693f7 0x27fe3dd879b0dc1)))))) (q (q (q (q (q (w 0x199a500c62b051e 0x243648a038f32 0x13bc10a8568940b 0x1e6c35e4a0789d6) (w 0x774505c7851413 0x13bc29f818d0b4a 0x280c3874a0d89d6 0x12fa501c3670012)) (q (w 0xc9c5034945928a 0x28462468414941f 0x284e38e87ab0e01 0x19fc4d04a1586aa) (w 0x13b250bc6ff1343 0x170c1474a198ac2 0x2876136828e9437 0x18aa50fc19509c1))) (q (q (w 0xac41794a2192de 0x1bfa179c15d02ae 0x19cc3384a239282 0x19ce13a80cc8ce3) (w 0x1d5c20185c109b9 0x18a23abc6750e3a 0x1b8433b87bb0af6 0x1b86500828f091e)) (q (w 0x100c203831901b5 0x1ddc37085c504e2 0x1b1c33086650d22 0xaf416681f10d8a) (w 0x1c743d48617041a 0x12fa332c2dd0bfa 0x1d2439746e18e8e 0x772512c6e50f53)))) (q (q (q (w 0x11542ee4a27832a 0x130417b892e9453 0x19dc515c73f0f76 0x1054393872b0cfe) (w 0xb7450e467f87d6 0x1cae16e8a008e4f 0x101a516c6090bb9 0x260c2604a2f81ae)) (q (w 0x28c61f584149307 0x16ba519c3d10989 0x130251ac5b70422 0xbbc31c4a3792da) (w 0x18fc20e85f89473 0x28ee1d9834a883b 0x28f611681e5039d 0x7fa51dca3b0c7d))) (q (q (w 0x93c0f04a3f8c1e 0xd7438386790d82 0x2894149467987a2 0x290e36788869483) (w 0x1b04522c7490e0d 0x29260f0835d148f 0x102a525c4ad0851 0xc5c2014a4d862e)) (q (w 0x294638f87ac949f 0x199e33486670011 0xfac20389691421 0x294e1e085ae8cd3) (w 0x19fa52ac13302b1 0xe40d7467f891a 0x296618b886494af 0x21fa52dc3a70efd))))) (q (q (q (q (w 0xdf430b4a5d862e 0x19dc381835494bf 0x102a33bc4c50e86 0x24b435e4a61819e) (w 0x1b0e33e86c28d7b 0x285a373c67d0dcd 0xf441ae492d85ba 0x19f633e86da942f)) (q (w 0x131236dca0503e1 0xc3c2774a0593ee 0xf441aa4a63831a 0x1b2636481f094cb) (w 0xd9a533c5bb09b9 0x1e243c3470f8e1e 0x1694534c7450f0f 0xc5c33b4a6b898a))) (q (q (w 0xc5c1aa4a6d87a2 0x23dc32188f894df 0x190c324891894e3 0x2484327891a94e7) (w 0xf444e14a7594e6 0x29e61278a2694ef 0x1c1253dc9390d75 0x32413c4a7d8f12)) (q (w 0x29bc136892c8193 0x284c204492d87a2 0x19d438e840a94ff 0xade09982b68ceb) (w 0x1022540c56309d9 0x2a162778a83861e 0x22543c5bf0c55 0x1afa32fc6610cbe)))) (q (q (q (w 0x290420c46618f12 0x1902544c26d0d7f 0x1d045194a8b85de 0x28fe29e8a3e9467) (w 0x28de2468a371421 0x28f2546c6070c71 0xfac5084a3d830e 0x2a46184834a951f)) (q (w 0x8a42bd82d914b5 0xa4a52dc6270c56 0xf4446a4a9384da 0x2a5e19384ee952b) (w 0x10a254cc19503bd 0x1e7434f4a9b890a 0x2a561a08a948d3f 0x2a7620d896d0985))) (q (q (w 0x215a54fc25f0165 0x332550c845091a 0xba43204aa38262 0x2d404183e6954b) (w 0x1312553c175015a 0x2aa617d8985930a 0x1f1c55387e502ca 0xf4433c806100ce)) (q (w 0x1b3c16e88610682 0x8d44368873049e 0x21c40e7864f0c86 0xa941538977147a) (w 0x61c0d982a113ca 0x2aae25d805d065e 0x1f74556c1710169 0x2abe33c806100ce))))))) (q (q (q (q (q (q (w 0xecc4fe86cf10e5 0xa941a5887110c2 0x2aac2fc843913ca 0xc2419785e10366) (w 0x2aae284850500ba 0x19a2558c0cb07fd 0x1d742714ab381ae 0x18c33c4ab58e92)) (q (w 0x2ae603880ae956f 0x19c33c4abb8066 0x211446a87cf157b 0x29bc5238a78957f) (w 0x2b0e0b587fc9583 0x61c2ee80c902a9 0x9b43954ac584f6 0x2b061e88ac08e57))) (q (q (w 0x2b142fd872b110e 0x13aa562c4850366 0x21fa50cca1914ae 0x158450c472b8e56) (w 0x6bc19584ee9433 0x18242ee8279001a 0x9e252bca1906ea 0x1842ee812b0186)) (q (w 0x23cc39586790bf6 0x107c2118ac514ae 0xc2419781b3090a 0x7f40fd81f304f6) (w 0x61c0e78233046a 0xe241f3472b80ba 0x19c3e980b5015a 0x12ec479867900c2)))) (q (q (q (w 0x295c1fd83748713 0x42c4ad4a199432 0x256c210815c92b7 0x7f430c82330e56) (w 0x8d4184827b03f6 0x108602e8187039e 0xe242108ac114e9 0x193c51e832f0366)) (q (w 0x17e430c8a19046a 0x73c0f981fb03fa 0x9ec21c82a700ba 0x29c21c4c1870612) (w 0x1fe2210ca751582 0x2b040b5872b858a 0x1c9c12789aa92b7 0x256c43f88f305ba))) (q (q (w 0x6cc1c4842102c2 0x186450c864f065e 0x7cc0fd81fd0bf2 0x10e4153805d039e) (w 0xe260c3830904f6 0x1b74210c7b70d71 0x1c9c4d5ca7912b7 0x22ec4f388c31192)) (q (w 0x190c32781b30712 0x7f42fc86191432 0x1740e781f303f6 0xc2413d8439054e) (w 0x24b44244389830e 0x210c41e885110ae 0x7f430c8a190712 0x190c0e781f303f6))))) (q (q (q (q (w 0xd042fc82a70c9e 0x17840c381b30872 0x141402e8309065e 0xa84555827b0a0e) (w 0x20f436788448713 0x24b652188d48c33 0x1840338aad0f91 0x266250cc6cf0cf2)) (q (w 0x266621f85f913c2 0x2c450680330655 0x19c56087cf119a 0x9b44cc88b700c2) (w 0x286443d8a950cf2 0xcbc2f0892d049e 0xeac1d983690612 0x193c2db492d876e))) (q (q (w 0x8b4119892d1333 0x6cc15381cf0c32 0x141c282832f030e 0xeac1508aab0a12) (w 0x17418483890696 0x215c1168aae8c33 0x190c53a82a7039e 0xa8419781870366)) (q (w 0xc241a583b70756 0x2af43ee492d80ba 0x215c4cc80b51236 0xa9c51e81270252) (w 0x186449689fd0bf2 0xd2c1d983ab076e 0xcbc2f081b30712 0x1424282805d0612)))) (q (q (q (w 0x24ac09543898542 0x18663ed810b02aa 0x93430c492b82ce 0x61c4f5892b05f6) (w 0x236416e805d0612 0x1edc376832f0d9e 0x18660d987270dba 0x5d417d824d0fb5)) (q (w 0xb143fe861902c2 0x73c42a82350466 0x10e43db86ed054e 0xb7439388d90dba) (w 0xcbc0c381b30d9e 0x1f6a30cc88b00ba 0x19e40308067154e 0x28f40e78855046a))) (q (q (w 0x61c0d98341054e 0x29d425d805d065e 0xe2430c89210c92 0x1f6a495caab0542) (w 0x2af41d58061016a 0x215411a834b0cf2 0x6cc1538a3d039e 0x174184832f030e)) (q (w 0x2aac150861914ea 0x18660b583891256 0x24ae1f589c1145d 0x24b609f80cb0bb9) (w 0x2aac30c82c50ff9 0xecc0ae43898712 0x73c1a582350466 0xa9c21c8127023e)))))) (q (q (q (q (q (w 0x17840c383890bf2 0xa84282805d0612 0xcbc0d986ce8713 0x270606784068c33) (w 0x17724f0c5410c2d 0xac406486111562 0x27ae184845302ae 0x28a2496c6111259)) (q (w 0x115e0b5892d08ae 0x2762496c2a7039d 0xe224ecc3090682 0xacc2ee4a0d858e) (w 0x18c42ee42b5856a 0x5540ae80c9083e 0x27aa20fc1fb0216 0xb4407c87ff02d6))) (q (q (w 0xcbc0c381b30d7e 0xfac48a827b0c26 0x223413688c911b6 0x27ae4b684be8c63) (w 0x125c1b3896b0e75 0x25ae03e8ab8892f 0x27a307c60f1549 0x289420c4a19846a)) (q (w 0xd2a14bc297144b 0x277a514c309076e 0xa8415381cf0466 0x107a4efc439030e) (w 0x3e4242815f08ae 0x27a414a862b04d6 0x19943d586df0f72 0x7ec10d82350466)))) (q (q (q (w 0x279415382dd039e 0x1740c381b30542 0x17f4434880510d6 0x184c32c859710e6) (w 0x1744ef82a50976 0x217c08589d882bf 0x10e4152886b02be 0x1742f084f5030e)) (q (w 0x28341c485090a0e 0x1f1c0308aac82bf 0xd2c1d58abd0cf2 0x19244368309065e) (w 0x73c11a86cf10e6 0xa9c4bb8a3d10c2 0x6cc15089e5054a 0x283402e832f030e))) (q (q (w 0x61c496415f82be 0x26942cf441f80ba 0x17f44c944578c4e 0x17e24ecc48d0ccb) (w 0x186443c49df887e 0x10e42fc461993be 0x277c30c88b7141b 0xc2420e8a3a8c33)) (q (w 0x277c30c88c8883b 0x2d433f8abe8c33 0x16dc21c81270252 0xcbc21c834b0756) (w 0x8d40d985f90612 0x174119841d0c32 0xa8420f822d038e 0x1784282850902be))))) (q (q (q (q (w 0x18c443941c78712 0xd2c1b883b3054a 0x10740e385f90872 0x107c11a823313be) (w 0x12ec1c4815f0542 0x141402e83090bc2 0x17e20afc5090a0e 0x24b20e3c8eb0882)) (q (w 0x71c20e82330542 0xa520e3c05d030e 0x17e21a5c2fb132e 0x17840e343898bc2) (w 0x71e0af85090a0a 0x194420ec2c71241 0x107e0e3815f11d6 0x107c282c2a510e5))) (q (q (w 0x141e5288402883f 0x142647482c710c5 0x142230cc6c303b9 0x192c0af8643054a) (w 0x103a0e3c1c7083e 0x1edc3aa441f87ea 0x167a318c6dd0a13 0x16ec317467f93ae)) (q (w 0x170427c46dd89f2 0x24c05a492d8832 0x275e2b68626932f 0x1eea284c5090f69) (w 0x13542884a2f8f36 0xd7a51dc5e10a32 0x127c2124a439426 0xfec24c842494af)))) (q (q (q (w 0x24c44b48406952b 0x2aae3a48768954b 0x1062556c4a90c75 0x2ac627f8aaf92f6) (w 0xd6c27e8aab0e0d 0x2aae3d587628e0f 0x26b255ec3b50b29 0x13f255fc5770af2)) (q (w 0x1e6c3c24ac18b82 0x2b1e3b2859f158b 0xb8417184911359 0x189c1cd837b0a92) (w 0x1eec2d1859f0c52 0x1d943db879b0f02 0x17f40dd84ff0ec2 0x1e042d14ac98ada))) (q (q (w 0x2b1e56384fa9597 0x13f2566c93b0b3d 0x1cbc2e187490ed2 0x2b3e2dd84f88e5f) (w 0xa5e20c872f052d 0x168a397c79b0eb1 0x26f426e475986a6 0x2b4629f861c937b)) (q (w 0x1ed2517ca2f0ec9 0x21ac4a847b592ce 0x1e243b3495190ba 0x1c76555871c8ecf) (w 0x259e1f58a590811 0x1332555c3d90999 0x127c2664ad38946 0x10843b04ad587b2)))))))) (q (q (q (q (q (q (q (w 0x1d8619785148843 0x2b660d98ad78ad6 0x1d6a391cab50e45 0x2b14381475b8f12) (w 0xf541af85a50e07 0x1640e74ab580ce 0x187214cc2330532 0x14c2884ac58aae)) (q (w 0x2b7607a840e95b7 0x10b630b842d0b49 0x145456fc5d10c71 0xf541af4ae18bca) (w 0x2b961fa8adc95c7 0x10b2338c6710011 0x12842134ae78bfa 0x1c144dd840295d3))) (q (q (w 0x26ee033835e8e0b 0x572575c335052d 0xbb41734aed8126 0xbb64ca862c85cf) (w 0x255a4cac4d109f5 0x29fc1ad4aef8942 0x1c0e38185a294ff 0x2bc6127824d0fad)) (q (w 0x169237bc6f90ded 0x134427e4af387aa 0x83c1324af5866a 0x14402a80ac95ef) (w 0x2bee517862c95f3 0x142a3b2c79b0ec9 0xfac5524afd89aa 0x2bfe017840e954b)))) (q (q (q (w 0x18a2391c7230805 0x162451f4b018bfa 0x18ea581c63f0c76 0x16fc2fd829105aa) (w 0x2c1e37b82fa960b 0x28fc0ff82e90c75 0x18f42e4863e9613 0x18fe18b88f68c7b)) (q (w 0xa6250cc0551431 0x61c0e84299830e 0x9e60c4827883a3 0x164a308c53d0c21) (w 0xc241a445938a72 0xd36184834c8693 0xffa194c3070651 0xc1c19543ff8616))) (q (q (w 0xcb6183832c8657 0x74a0e7c187039d 0x14e42ca41d3830e 0x159e29b85668b2b) (w 0x6c22b4c5370ad1 0x6140d741b1830a 0x32615980c8835f 0x2af2159c43315c9)) (q (w 0x14bc2aa4abd8a72 0x154e29785528aab 0x153a2a8c52f0aa1 0x5fc0e2454f8a5e) (w 0x70e0bf81c2838b 0x67219fc301067d 0x14c42be419d82fa 0x15fe298857e8afb))))) (q (q (q (q (w 0x134a2bdc5310af5 0x5f40cf44d38a66 0x6860be81a0833f 0xe8a4b5c17512d5) (w 0x94455a43a38926 0x2afe2988abe956b 0x224a3c17d128d 0x198c004466d8cda)) (q (w 0x2633580088cc7 0x7c2015c67b0055 0x1b1c0f8466b8d8a 0x7c636581f08cf7) (w 0xd9a115c6d10455 0x1c341b346c58e16 0x1b2e38883668d8f 0xd9a368c71306cd))) (q (q (w 0x1c5c1c043678e2a 0xea638c83a88703 0x1122385c7330891 0x1ce4224470d8e6a) (w 0x112639b84488e23 0x134a389c74f09a5 0x1d3426947158ea6 0x134e3a884d28e2f)) (q (w 0x171a38cc7910b8d 0x1e5c2e347338f26 0x171e3ca85c68e6b 0x181239bc7a30c09) (w 0x1e9430247398f3e 0xea63db83a88c0b 0xe02385c7b70e15 0x1eac38643818f56)))) (q (q (q (w 0x1c663d587188e1b 0x1cca115c7890455 0x1d2434647338f36 0x1c463a487108d1b) (w 0xaa347c6f90d1d 0x1e7434a402b8df2 0x19ae3ce866a8d2b 0x1dba362c79d0d89)) (q (w 0x1e8433146f98f42 0x19ee3d0867a8cc7 0x1c5a363c7a10d8d 0x1e8439c47178f42) (w 0x1a4e3cc86928e73 0x1aca355c7990d55 0x1e6438946b38f32 0x263bd80088e27))) (q (q (w 0x1b2a0f8c77b03e1 0x1cf434246cb8ef6 0x1a8639e86a08d0b 0x19b237dc73d0df5) (w 0x1cf4368466d8e7a 0x1abe37586ae8da3 0x1a9a35bc6eb0d6d 0xdbc00e46a78dd6)) (q (w 0xc2e185801c86df 0x72183c3070039 0xc2400e42fd85fa 0xc36186801c8613) (w 0x721b5c36b0039 0x210400e437386e6 0x1cf644e801c8dd7 0x723a4c8910039)))))) (q (q (q (q (q (w 0x22d400e474d9162 0x1d46454801c8e9f 0x723a9c8950039 0x228400e476f90ee) (w 0x1e2644c801c8ef7 0x723c8c85d0039 0x6c1ba401d8fd6 0x1e4e40883748037)) (q (w 0xdd2008c01106e9 0x20a43c94017802e 0x3260c480c886eb 0xc3217ec80f05f9) (w 0x60c38a430d8316 0x134e0c184d28e2b 0x1c4a38bc1830e2d 0x200c37547138306))) (q (q (w 0x1cf6410873c8dd7 0x1d323a4c8150e91 0x20e43a7474d906a 0x1d4641687508e9f) (w 0x1dba3a9c8190ea5 0x20943bd476f9016 0x1e2640e87888ef7 0x723c8c8070f21)) (q (w 0x654271401d8fc2 0xb1416387fc8f27 0x5c00d88ac8f2b 0x14423cbc90d0022) (w 0xa420e4c1c90bda 0x1e6e3e087998dce 0x1e762ac83df0b5d 0x1e7e129854115e5)))) (q (q (q (w 0x199a3d0c33510cd 0x105c20d83f3066e 0x21b42b688668f47 0x1eae18b88f88f4b) (w 0x1ede16382cd0fc9 0x264a3f5c94f1261 0x8e405648118c06 0xf442d24829845e)) (q (w 0xfbc1f68a029083 0x21de1e8835e90bb 0x78a448ca0506bd 0x6f436d48958d86) (w 0x181c31d41bd836e 0x22762b5859e9133 0x13442b681bb09f5 0x22a624489d09143))) (q (q (w 0x22c61e383cd06cd 0xada45ac1bb1329 0x121431b49d184e6 0x14c42cf4a038ad6) (w 0x5f40ee4ae58a5e 0x4440664af382fe 0x4c413a8b0b87fa 0x1dcc2aa4b0d81ce)) (q (w 0x25bc2604b0f8da2 0x2c4e24488a91623 0x1c6258ac2710521 0x122426044d989b2) (w 0x179c25a8898962f 0x2c6e2f388989633 0x131258ec4ab0f2d 0x7c43744b1f8e8e))))) (q (q (q (q (w 0x6ec27e41f185a6 0x12cc256879685a7 0x2c862b684f88dd3 0x16fc1474b2389a2) (w 0x2c9e0dc8292964b 0x245400880170e9d 0x2cae1e684c49653 0x1cfc373895d1299)) (q (w 0x150426e494d8e96 0xbfc182889b115e 0x2cbe29a8616965b 0x1902598c4b3084d) (w 0x4544564b338bce 0x8843144b358222 0xbfc2014b37843e 0x1db42a94b398606))) (q (q (w 0x81c1bd86c58d8a 0x14bc36242078a5e 0x8745928b368d8b 0x19144fe4b37843e) (w 0x2cf617788989677 0x13f259fc53309bd 0x14bc5974b418b86 0x152c18e8756965f)) (q (w 0xde453386169687 0x12427e4b458a96 0x88410e8994968f 0xe7c1d284f89693) (w 0x2d1e0238b469697 0x16da5a6c2d5051d 0x134426e4b4f8b02 0x14d4298862696a3)))) (q (q (q (w 0xb64301862a96a7 0x2d5e26784de96ab 0x123c261839d0c4d 0x2cfe2978b3e96b3) (w 0x6c25adc039060d 0x940ef41b18abe 0x6c00b873c96bb 0x160432e4b5f8022)) (q (w 0x2d6a5b0c63b0c82 0x12142134b5b830a 0xde41bd875696c7 0x2d8e1978b6296cb) (w 0x18a25b3c7790af5 0xe2c23f4b698c06 0x161c4fe4b6b881e 0x2dbe2af899096db))) (q (q (w 0x2ce04a83dd0165 0xde61bc837b1269 0x2dc636887730aa1 0x1b325b9c77f0af5) (w 0x2dba5bac241048e 0x5c3a94b778c8a 0x2de6469801b0022 0x2dee26189f706bd)) (q (w 0x27b617d89ed03c1 0x13125bec5d10c81 0x2d544d649f993f2 0x2e061f6840296ff) (w 0xbea5c1c95d0c59 0x118c3cb42ed85da 0x1ba42134b8588ee 0x10840f04b87966a))))))) (q (q (q (q (q (q (w 0x138453d81de9713 0x1b3253dc4d10376 0x25c05a4b8b85c6 0x103c1c5832c812f) (w 0x11fc0b680ae971b 0x2e3e1b8809507ba 0x24ba5c8c60b0c39 0x8ec5844b119622)) (q (w 0x2dbe5b78b1b13fa 0x2e4e0ff855f0c39 0xcb24bec97d0805 0x103c1c58b958022) (w 0x18dc2e8850c972f 0x2e6628e86490b02 0x57c31b85d10a15 0x192428e8b990b02))) (q (q (w 0x2e6e373876a9733 0x1b42581c2f11605 0x1c3a5cec48f0912 0x1ae25cfc48f0912) (w 0x6c59449a19342 0x2e0c39f4b29922a 0x2e863e0862c9707 0x13f25d1c4b51165)) (q (w 0x2e2626881bb1712 0x1d5a5d2c6431321 0x16925d3cba50a7e 0xed43204ba98a82) (w 0x2eb61d583e69757 0x5360a9814d015d 0x1d5a0a9c3d316f5 0x24e426e4baf8a82)))) (q (q (q (w 0x6c00b87509763 0x8dc0e74bb39212 0x130a5dac5110a16 0x10ac24280f9129a) (w 0x26042054bb7884a 0x2eee35e81e09773 0x27b2074c0e9081d 0x26042034bbd8376)) (q (w 0x2f0611d8592977f 0x2e9258dcb1b13fa 0x75c2cf4bc38722 0x2f163c384df132a) (w 0x18e25e3c3fd0615 0x17e25e4c58905e2 0x24ba5e5c5df0c92 0x2ce44474bcd92de))) (q (q (w 0x1b2435981c29673 0xc0417f8354979f 0x2d2e5a584c297a3 0x100a1abc32f06ad) (w 0xa3a5e9c75d138a 0x13e25eac2db037e 0x2d2c1cec39d0732 0x2f5e2be89949697)) (q (w 0x14325ecc4ab0849 0x187c28581c7838e 0xed41a64bdb8bbe 0x11f25efc50317bb) (w 0x130223ec48306da 0x8e404f448382ca 0x1ee211cc15902ae 0x17f422b4be18e32))))) (q (q (q (q (w 0x17f433f44578ada 0x17a4546467f8a82 0x2f965ef863697c7 0x26225f3c0530699) (w 0x13ca5f4c4370216 0x14456d4beb8a7e 0x2fb62ac84f295b7 0x2fbe260896d082d)) (q (w 0x2fc612983d714d5 0x2fce21483b30699 0x2fd62f183fd0856 0x13125fbc56d0c59) (w 0x2fee2d18bf994d2 0xcd44918a0309f1 0x2ff604080b69407 0xe842ba86031359))) (q (q (w 0x257420a862d0c56 0x269c27f4bff927e 0x2b0656089229803 0x300e2ad81a909d9) (w 0x24aa391c3170e45 0x3ac375492b82ca 0x57c2864c0581c2 0x25a4527415f8a16)) (q (w 0x13b2604c923180f 0x13542754c0b89aa 0x8b40564c0d8a32 0x10aa607c1cf0126) (w 0x28842604c1187ea 0x146426a815e9443 0xe8c1d44c138bc2 0x257449f85730662)))) (q (q (q (w 0xea64bd84f88747 0x226260ac9a50b39 0xc5c4df4c178bbe 0x272c4964c1989a2) (w 0x28bc314492d927e 0x30764de84089837 0x2fba60fc4d109bd 0x6041474c2187e2)) (q (w 0x13542ee4c2382fe 0x309e0858428984b 0x253a614c97f0805 0x216a615c48d05ba) (w 0x30be1638c2d854a 0x30ce3288c31915e 0x120a61ac56b1825 0x162431e4c37891a))) (q (q (w 0x18f411e815c8b13 0x30ee49f8a109873 0x299617f830114c9 0xb143f44c3d948a) (w 0x17942c08636987f 0xfd421989589883 0x6c00882fc9887 0x22941c283d905fb)) (q (w 0x13341d8815c988b 0x31261e98890988f 0x287a625c5eb0855 0x6ba626c30505fe) (w 0x162c28a4215842a 0xc1418082d2989f 0x314e254863c98a3 0x31562c384b70c79)))))) (q (q (q (q (q (w 0x20fa62bc7990e61 0x18643af4c59854e 0x10a41d9842a8c33 0x178c218842898b7) (w 0x262621a898898bb 0x305a62fca4f1135 0xe2c2074c178c86 0xa94168885a98c3)) (q (w 0x13823f4c8af0fd2 0x109a631c6d70eb6 0x93417d4c658872 0x252451784f898cf) (w 0x28be18283010ada 0x31a62f0851d0bf1 0xe22635c2dd0c51 0x177c2fc4c6d8a32))) (q (q (w 0x16c2144c6f8c96 0xd0c2134c71884a 0x178c5064c73822a 0x7341dc859498eb) (w 0xcaa0e6c5110a16 0x19542fc4c7788ee 0x73463cc5e3086a 0x16421a8ae9084e)) (q (w 0x2ba62f183470a22 0x167263dc55709d9 0x6ba49dc4dd1276 0x31fe2778c7d8aca) (w 0x226c42d8c4d107d 0x15ac60982a5054e 0x320616e8290989b 0x2f4c50f4c8384da)))) (q (q (q (w 0x321618282ff0606 0xf44127870306a9 0x304c2b58581114e 0xa9c41f8c851136) (w 0x10fc220888f112e 0x216c381c2ff0602 0x2f0431d4c85854a 0x321e2ef8bc18c6e)) (q (w 0x1dac644c6e713d1 0x1404646c5bf1917 0xc14180856d145e 0x28be41f82dd0376) (w 0x1da2367c1bb0d9d 0x10ba61ecc51187a 0x174c6384c8f8686 0x9b438c4c918b92))) (q (q (w 0x32562348b389927 0xbf2622c0171889 0x155c5c842fd802e 0xf644528c449723) (w 0xbf264bc385188b 0x129c26642fd914a 0x4aa452cc9705fa 0x85c2b44c97819e)) (q (w 0xeb41d7863c9933 0x11ac23687e89937 0x92c1278bce993b 0x1600288a3101a) (w 0x203628e8c51113d 0x30fa451cc9d1155 0x287c3ae89c5192a 0x146444d82a510b6))))) (q (q (q (q (w 0xc1417f8c51113e 0x31644e588ab10ea 0x2c8444f4bcf9156 0x2c862ef85e11166) (w 0x15b428081bb18b1 0x177c2f088b3113e 0x2f3c2fc83050602 0x140645588751396)) (q (w 0x28ba5e7c3891155 0x227c4558875054e 0x177c4594a2f979e 0x28be45585f9145e) (w 0x168a5e7c9d31165 0x1f2c61fc25307aa 0x129c17e4c9582f6 0x15b464a84cd0896))) (q (q (w 0x14043c088a3179e 0x30b650f8c2c979f 0x146428f889b107e 0x1d545178bcf113e) (w 0x22ac18282ff0a02 0x133424e88a48a03 0x228c28088a702e6 0x31c2280c8ab1866)) (q (w 0x11743f448a387f6 0x227c51d8b2c8fd3 0x272c0f08c510366 0x1c0437f86c31272) (w 0x94403383590e12 0xf6c1d588a70f96 0xbfc18082fd188a 0x1fa2452c6130782)))) (q (q (q (w 0x22ac28088a50c26 0x28ec62f47e990ea 0x78462881b3113e 0x1bfc361897f1396) (w 0x19c1ac87090e02 0xeac45387cb04a2 0x223c17e8c4507b6 0xc0c180846708b6)) (q (w 0x140443a83c105fe 0xbf645587e9115e 0xbf441f82a71155 0x1f2e5228bd085fb) (w 0xc1418084f90ed2 0x27d437847e98ada 0x14041c282fc914b 0x2c8217ec8ab0882))) (q (q (w 0x225a280c3050602 0x28be53e82fd14ca 0x21d417e8c3d112d 0x287c3e5875c94cb) (w 0x299444f85191136 0xc1417f82a510b6 0x1f2e17e889707a2 0x22cc2b58ba313f9)) (q (w 0x272c5968b2309f2 0x2f4438086ff1272 0xf4418283010bc6 0x149444d82fd112e) (w 0x1f2c41f851f113e 0x2cb43038a0294cb 0x1bfc2ef89391396 0x28445e888b30e02))))))))) (q (q (q (q (q (q (q (q (w 0x149444f8a651126 0xf443e5883f0a3e 0xc0c1808a2f0e5a 0x149617e8897060a) (w 0x22cc44f8c850bf1 0x272c5088c510a02 0xf445e886ff127e 0xc0c18082a7107e)) (q (w 0x149417e889710ea 0x1f2e12785a28a03 0x14942808c751125 0x14964e584fc8a03) (w 0x27a2501c6e71741 0x168c2df8245000a 0x21d416e862916d2 0x2574522878b189a))) (q (q (w 0x24e438486e70dfe 0x1fa444f8bd10e02 0x22cc17e889707a2 0x140461788af0c86) (w 0x14064b8862c800b 0x20343b189391859 0x149c41f830510ea 0x1445385211136)) (q (w 0x193c618452785fe 0x17e4002c005114e 0x1b3c44f47e98a4e 0x1fa42ef85e11166) (w 0xbf444b88750602 0x17e23f4c2a7107e 0x143f488930bc6 0x1c0c44f40058a4e)))) (q (q (q (w 0x272c5088c511166 0x224c1818301127e 0x1417e88970872 0x1c6c59c42fd90ea) (w 0x10fc152885b05fa 0x2da002cc59000a 0x16c217ec3e30106 0x2dba293c5b9075e)) (q (w 0x42c09547038c8a 0x203607c82928fd3 0x292a002c0051155 0x6cc0f0487587f6) (w 0x226e1fd84289127 0x856277821509d5 0xa84455489f8bae 0x25c6177829a914f))) (q (q (w 0x2a2a517c5ef0535 0x9340f14a4b8bd2 0x2a2e16a8b0694cb 0x6ba583c4a516d9) (w 0x229c0024b218426 0x2cb609c80cc914f 0x1d224b8c5e912e1 0x230400b80110036)) (q (w 0x28fc17489d09183 0x97c12c81ff13a3 0x10a41a38bc69673 0x16525b6c5eb084e) (w 0x179428542318462 0xcd40ec835a96df 0x17942894ba195ea 0xb8c4d64ba38b02))))) (q (q (q (q (w 0x10ec2fc4bc785c2 0x2f4601c81ae979f 0x19c20e4c4d50391 0x4fa616c0d301b2) (w 0xb9c5f1413f8562 0x24240088bb297c7 0x179c1fd8bd89767 0x30be083898c97b3)) (q (w 0x109a09fc13f02ad 0x13c2618c10f086e 0x146c0e44c338aca 0x3f4593819e8393) (w 0x1b34364866d0d56 0x8f41de8592987b 0xb7424689da988b 0x3146220881a989b))) (q (q (w 0x1c6262cc31709c1 0x205c2f1842907d2 0x1b7c5008485091a 0xa8440489e905ba) (w 0x17f40c1818102fe 0x1e3c3998a2a98bf 0x205c409848d07d6 0x17f462f8439087e)) (q (w 0x4aa399c1830302 0x76c17d806102c2 0x1b8c4a086610dda 0x202412789e905ba) (w 0x5fc15382a11002 0x33c515c17d0302 0x20cc327882b0bea 0xb1c40247338e66)))) (q (q (q (w 0x31d641982a518bf 0x1ccc642c8370c86 0x325615388008e67 0x192c4158a2b106d) (w 0x1ccc40d84410caa 0x31346424733819e 0x1b9c3e086e50f52 0x28ae0c0817f0526)) (q (w 0x28ac40d865118e9 0x4240858809102e 0x2bca399c73301f2 0x2abc27e4a2b849e) (w 0x313619a84fc955f 0x2b7263ac18302fe 0x43c2154add887e 0x60c0be8c58990b))) (q (q (w 0xf940bd80b4993b 0x262e4c58416993f 0x2a02650cc890e61 0x17945464ca38352) (w 0xa944174ca58b02 0x32a6515882a994f 0x168a57dcafb09f5 0xf441278af31416)) (q (w 0x32ae1e885a29417 0x10ba656c38d0655 0x275a657c6410ba6 0xf4c2624cb1890a) (w 0x32d61da8a909967 0x329c62f4cb78a1a 0x32e63308a2a98bf 0x327265dc58117b5)))))) (q (q (q (q (q (w 0x207c4118af5139a 0x32f60bf85210a3a 0x32fe1ca82170acd 0x72641181c9103d) (w 0x2bca660c4430255 0x1b0c6118cc385ea 0x31d663a876b0dce 0x18e4415856b1415)) (q (w 0x1c9c16a8837194a 0x329c402817f1846 0x207c5628ca89417 0x1b8c4bf8661149e) (w 0x1c9a505ca0b0dbe 0x181c38c88370dbe 0x60c0c0817f0bf6 0x31420c1cca7100a))) (q (q (w 0x208c2f085f91416 0xfac0c1882f18ea 0x206a411cc5f1066 0x305c55684850982) (w 0x1c9c16a82f7106e 0x1b044a087471846 0x17c44158a2b0d72 0xa9c4008823197a)) (q (w 0x20140c1882f02fe 0x317c41983eb194e 0x17c665c86e28307 0x20bc0c182a11011) (w 0x60439982808307 0x208e653880502fa 0x208c36b866115e5 0x722505c82b049e)))) (q (q (q (w 0x202419783171246 0x27143938a8f0812 0x1b4c36c8941127e 0xfac0bf88230e66) (w 0x20042468ca7100a 0x193c40d88371416 0x20bc0c186510c86 0x1c9a0c1cc5f1066)) (q (w 0x1f7a0e4c76b0dce 0x60414080d708de 0x5f6653880502fa 0x60616284750fbd) (w 0x60c4098ca7100a 0x18720c1cc5f1066 0x180438c47338ba6 0x208e1878c0c8fbf))) (q (q (w 0x2872505c51d1975 0x1d7c37386c31986 0x1484404881f193a 0x5fc21c85f90542) (w 0x20040c188170bc6 0x60e6538805054e 0x193c40bc2c71065 0x60e65388050306)) (q (w 0x201416381811065 0x60c4098181994e 0x1b5c3308ca90307 0x17c4393481f992a) (w 0xa8415388091002 0x20ac653880502fe 0x210440d417f8306 0x1b0c0be853f0f1a))))) (q (q (q (q (w 0x93c41b8af3174a 0x20ac153880102fe 0x207c0c088130306 0x5f66538805102e) (w 0x13320bfc0390655 0x17720c0c17b07ca 0xad406481350c22 0x5f60be882e8193)) (q (w 0x1c4a0c1c30509a5 0xc1438a42b5860a 0xc16182871689a7 0x31722f8c3951931) (w 0x1914652461187ea 0x1c562f28b988e27 0x26220afc5e102bd 0x178461247178bc6))) (q (q (w 0x81e2cd82069003 0x2c3a2cdc01317e9 0x179c58d48058a5e 0x204e1b48b8e9013) (w 0x2d821d1c4930745 0x7cc13448178bca 0x172c289426784ce 0xf141d142698a1e)) (q (w 0x143e2f387028747 0xf0c031885d0805 0x3641aa835b0792 0x134450f451382fa) (w 0x2ec5a386da8e07 0x774140821f0556 0x1b0c33e8a1d0526 0x5f40dd826d0dce)))) (q (q (q (w 0x87c10281dc843f 0x772102c1bb0d86 0x6ec5a482291342 0x2ec336421f916a) (w 0x13841498027168e 0x1b5449c89410502 0x1413686bb0d72 0x6ec0ca84d1050e)) (q (w 0x8414046db82fa 0x14136867d040a 0xd442704205850e 0x77c40dc2050ebe) (w 0x6ec27e86cd0db6 0x654136821f09a2 0x87e0be88b50a62 0x77c45a85311035))) (q (q (w 0x1b6e26881bb09fa 0xaac3648abf0569 0x24bc313820d0452 0x1c343df8b2f0c2e) (w 0x1ca43d489430e32 0x9c407d80bd1262 0x5f41f58287000a 0x8a415586c88e1b)) (q (w 0x185c4978627041a 0x1ea44a187bf165e 0xcdc07e84190e52 0x1434886930cbe) (w 0x2e2a40dc17d050e 0x185c497820d0556 0x1ea44a187bf165e 0x1b2240fc17d0e52))))))) (q (q (q (q (q (q (w 0x1e9c5a98617041a 0xb8c38c878f0f72 0x20ae0be82890556 0xd9c06d81430e21) (w 0x250c38c8b2f04fa 0x20ac31587b90f7e 0x1054198833509a6 0x199c3368671103e)) (q (w 0x206c143800501fa 0x50c097427d82fa 0x15442b986d10892 0xaac171866b0eda) (w 0x185c4978627041a 0x250c3df86a1165e 0x1ca43d489ef103e 0x14386827d1262))) (q (q (w 0xc6418b83eb050e 0x1e3a0a1c17d0622 0x3ec144867109a6 0x105c4978337066a) (w 0x1449f895d082a 0x101a13ec17d050e 0xc6413e871b0286 0x15ea0a1c3eb062e)) (q (w 0xe9c3bf84d30a82 0xaac171820d0e6a 0x185c19883350512 0x105c497862716a6) (w 0x24fc4ae87b1082a 0x50c201871b138a 0x100a0a1c17d07d6 0xfac18b827d9486)))) (q (q (q (w 0xaae32389fc8513 0x11262af825f0b71 0x1382350c71d15e9 0x29f43ad870d9742) (w 0x293c38d87211396 0x5fa38ec4d107d6 0x318c140417f8716 0x206e2f48b3c8e6b)) (q (w 0xcb240fca1b09f5 0x13e2273c03909ce 0x20be268882b866a 0x1252419c8f116bd) (w 0x106224ac6c70e76 0x2e6c14946c7866a 0xfec217473b95ea 0x9c414948378bce))) (q (q (w 0x297c201484181f6 0x15fa4c4c94312fe 0x1a4406d49a1844a 0x68206dc17d0cbe) (w 0x1aa40d04a1b8406 0x290e2c686409457 0x36a4fec64313f9 0x168a55fc0fb01fa)) (q (w 0x40210ec21d044a 0x2bce148828f008e 0x13e0278053084d 0x26b2587c11116d9) (w 0x138426f837d0a8a 0x12443134b1b82fa 0x124c4d64b2f8c02 0x4259ec17d0922))))) (q (q (q (q (w 0x17e25a4c3e107b6 0x296a5afc5e30c9e 0x5f45644a5b82fa 0x6f60be81bc9593) (w 0x2232fc17d0cbd 0x5f4331400982fa 0x21760be885c8cc7 0x199a338c17d0ce1)) (q (w 0x5f4336466782fa 0x1b360be86cc8cdb 0x1b221d3c17d074d 0x5f433546c982fa) (w 0x19ee0be867a8cd7 0x2dfa3d1c17d0f45 0x5f44d64b6182fa 0x2dd60be8b74935b))) (q (q (w 0x2ffa0f8c17d03e1 0x5f45e34b7f82fa 0x2e3e0be8c2c9717 0x235a0bec17d1879) (w 0x13725ccc43f0866 0x22da5d0c9ad0626 0x193c4614bc78872 0x10fc4614bf5918e)) (q (w 0x38407588ac97ff 0x19b435a81c29847 0x15ec3338778984b 0x248c50883a1066e) (w 0x2f1e5cc8bc68ef3 0x2752616c5df13f9 0x123431649d587a2 0x177c2f08904987b)))) (q (q (q (w 0x4400b878898a3 0xd9a62ec8e30036 0x1241cc8c5f8ce2 0x12fc013831d0176) (w 0x101c20184151262 0x1efc4bf89ef0e8e 0x12341f587b90f76 0xf0c19883548093)) (q (w 0x318e2e184fa8733 0x11ee30e860908f5 0x4aa63ac1950501 0x134a64ac10d009e) (w 0x326619a8337171e 0x36a07fc66301fd 0x121c3874c9d8176 0xc4462f4ca58916))) (q (q (w 0x32a60d98760994f 0x32e629b853d0c39 0x143265dc0531521 0x6540f14cbd8a2e) (w 0x143402e850a9987 0x331e29d8539198b 0x50e2fe848d0285 0x287265cccb91221)) (q (w 0x17f44a44cc98376 0x33362a489ac9997 0x1e2a667c5c31055 0x83410f46e18dc2) (w 0x272c4a08cc905c2 0x1aec49c84df0d72 0x137a668c4d1032a 0x25ec49146198c32)))))) (q (q (q (q (q (w 0x335618b871c99a7 0xd5266bccd103b9 0x179431c4cd9866a 0x13b45e884ea99b7) (w 0x14ec29b81f717a3 0x337e07d841699bb 0x73a3ccc0f90f31 0xf942d74ce180b2)) (q (w 0x14e40af88e30caa 0x106a671c53b0a6e 0xc22672c48d1856 0x5d409580eb01c2) (w 0x98c671890c99cf 0x338e0fe81f704ca 0x2432674c2c71971 0x7dc1328ce30a3a))) (q (q (w 0x7942864ce383fa 0x14e448685e10a3e 0xa520f2cce30a76 0x940ce4ce38826) (w 0x82410684de99d7 0x33be153890c99db 0xe9a678c56d1955 0x335a679c2b90586)) (q (w 0x21aa66bc1bb032a 0x33de66b8cf5854a 0x79447e823f11e2 0xa9466e4cf9909e) (w 0xa844424cf999f2 0x33e66778cf919f7 0x2432381c3170e05 0x19342d74cf999f2)))) (q (q (q (w 0x33f629b853907ca 0x234a560c3351581 0x22140dd8ac1096a 0x24fc0f288fd090a) (w 0x1cfc17788d39396 0x18dc2428639097e 0xf0429c853d0bbe 0x14e429b86490b5e)) (q (w 0x245467e88e3121a 0x213c131826519f2 0x98e0fe81f719de 0x14e429e85df1471) (w 0x7740ca8cf49473 0x221446981bb0d72 0x79447e823f1472 0x994131852111e2))) (q (q (w 0x18dc0fe81f703aa 0x243429c853d0bbe 0x14f40f5884e8a7b 0x7ac132453d84c6) (w 0x7f4131853d0b5a 0x1aac364453d83ee 0x234e2ff86168d57 0xa3a0a6c14d0c81)) (q (w 0x1b9c4e58a399682 0x23f411f8cf69683 0x14f448a8cfb03ca 0x99429088f1109e) (w 0x7ac13181fd03ee 0x42c21341e584c6 0x4aa0fbc43903d7 0x2432131c42b17ce))))) (q (q (q (q (w 0x6f40ee41e583ca 0x14f606980fe84cb 0x74a5f3c6e719c5 0x2b020f3c05103ce) (w 0x1dfa671c93f1396 0xcac2784cef874e 0x33de2b889ac99eb 0x17842868cc7039d)) (q (w 0x307c4e6821e998f 0x14e4663421f832a 0x87a0fec53b03fa 0x23c42a082cf057e) (w 0xa94427886b19ba 0x32e415381fd11fa 0x14e40f285b11212 0x79615088850a6e))) (q (q (w 0x21ac1278cd711e1 0xa94442884f19ba 0x190c48a82a1054e 0x57c47e864f1212) (w 0x14e40f2865111c6 0xb1c43541e58a76 0x7960f28911054a 0x2f120fec66d0d69)) (q (w 0x1eb43d789cb0e5e 0x280210fc4d10f4e 0x123425f42bf973a 0x100a29cc3d10a6f) (w 0xbd44a4453b87d6 0x1d9c3c087bd0b3e 0x17f42b685411396 0x22164d3882a909f)))) (q (q (q (w 0x238e20780ef08fd 0x1514478c5431359 0x253c4a9879a91fb 0x2944527479b8cca) (w 0x27cc4eb49098c2e 0x24564278b229223 0x20aa4a7c3cb0b49 0x24443dd85c10eca)) (q (w 0x20ae19a856d13ae 0x17cc1528ce910d5 0xb745de41e583ca 0x244602b834c90d7) (w 0xa3a4a9c3170811 0x15dc31349cd84de 0xc5c5c04a51891e 0xfc424884149647))) (q (q (w 0x19ac3b64bbd866a 0x32e63368b74978b 0x331e0c8824703c5 0x33760cb831f09c1) (w 0x2da2674c3c90989 0x2d942d24cf985b2 0xf4425f4cfb8a86 0x1b240dc866699fb)) (q (w 0x340612785a499ff 0x275a681c37b0aa9 0x19ec3584d058bfa 0x1b32684c1c31a0f) (w 0x572685c2df05b2 0x2b3c4a44d0d9432 0x17b62f685149a1f 0x30ba0f2c1e51219)))))))) (q (q (q (q (q (q (q (w 0x6cc14a490d80d6 0x344e2dd84fa9a23 0x338a68ac1650989 0x3f43334d178376) (w 0xbdc59589ac9a33 0x2434c4d1b85b6 0x6e4336400995e6 0x134410281de8d33)) (q (w 0x59c6334205832a 0x347606c866698cf 0x1b4468fc1910d99 0xe941cd85a29a43) (w 0x348e07e86708737 0x254a692c31d0805 0x12c0ef4d2787d6 0x34ae18883669a53))) (q (q (w 0x286e0ef8a1b03c1 0x17942c682f11519 0x75e0eb89949a5b 0x317a4cac26f0d99) (w 0x1e3a697c3190662 0x845ae4d31855a 0x8401281e296bb 0x14d4299878e804b)) (q (w 0x34d61a881e09a67 0x14f645380d90a79 0x18ac1d0860106cd 0x18043c74d378c5a) (w 0xc5c1888d2f1932 0x3fa64cc0d307d6 0x15d431640ff914e 0x9b40c789469a73)))) (q (q (q (w 0x24402f4d3b832a 0x160426a8b6e9a7b 0x1b440c14b6f8a2e 0x92412186c89a7f) (w 0x237423787f28493 0xb0c15c82649a83 0x3fe05d80fe84cb 0xcd41b386b70389)) (q (w 0x34ac20146b78662 0x89e113808e9a57 0xabe14782af0f1d 0x2eca6a1c5bf0c2d) (w 0x35163fc846308ee 0x34be18883371a5d 0x351e0ae83bd0c81 0x77a694c0431a51))) (q (q (w 0x34a420c8047007e 0xdf61be85a49a53 0xd9a018c0311641 0x34a21bec8b106fa) (w 0x2c861b38b8f04fe 0x6ec664862509fd 0x352618884028c4b 0x352e3fa846f11bd)) (q (w 0x179426a85811979 0xcdc031835a997b 0x353e0dd84fe9a9b 0x2c526a8c51709d5) (w 0x158c0d74b1581f6 0x354626a8d509aa7 0x283a0ffc1e503fd 0x7945034a0f83ca))))) (q (q (q (q (w 0xb9e0f282e6940f 0x42584c1e51611 0x79400b401183ca 0x6e0f2801a802f) (w 0x2e4a287c1e50a1d 0x7945cb4b9383ca 0x2e560f28b94972f 0x2ce25f1c1e517c5)) (q (w 0x7945a44b3983ca 0xabe13782ae83cb 0x16742d282210afd 0xc1439c878e8443) (w 0x1ce61378d30860b 0x1e3e0ee820b0341 0x1e425a4c1030e99 0xb6c3664d318022))) (q (q (w 0x355e4bf8a4e9aab 0x1dba6accb8b0929 0x1d326adc0110036 0x19b468f4d5d8036) (w 0x6c00b877a9a3f 0x174431b4d5f8022 0x25a64b486c69ac3 0x34c600d80171a61)) (q (w 0x358e008801b0dd5 0x16225e4cbc91611 0xbc40ff458985e2 0x359e09f815c9acb) (w 0x19026b4c1070136 0x26be2ea8273135e 0x35726b5c07d0075 0x1b326aec011002e)))) (q (q (q (w 0x10626b6c2b90586 0x28a6b7c0fd066e 0x134427040a3828e 0x35ce622815c9ae3) (w 0x7fc2f282e90c7a 0xbc461c4d759612 0x35d42b1861c9873 0x191c30381731872)) (q (w 0x35e6178863c9aef 0x290e2f282f11485 0x183e320860f1ac9 0x8826bdc56b0c79) (w 0x88620c86c7069e 0x1fc21a7cc391ae9 0x1f0a6bac16b02e6 0x1f8a3e1c16b02e2))) (q (q (w 0x24c0564d7d82d6 0x38407587889aff 0x95c12e81fe8f13 0xbac17281fe84af) (w 0xb9650a840884bb 0x72175c0931335 0x266e008801b002e 0x285625784b718b9)) (q (w 0x15fc4d082db1439 0x1b3416b8a1c9343 0x30fc0b44d818386 0x358e00b8d629b07) (w 0x70a6adc0171ab5 0x210458a82238446 0x3443388d2a9b0b 0x8940e14d2b81aa)))))) (q (q (q (q (q (w 0x329e18c8ca69b0f 0x362e2048d8985fe 0x1f7a6c6c5750c51 0x25fc69247df89a6) (w 0x97452a81fe9b1f 0xa04104819e9b23 0x28746c3862c833f 0x329c33887de9b0f)) (q (w 0x14423efc319062e 0x143228fc51f196e 0x25ec3634cb7957a 0x29a653485a292f7) (w 0x2efe1f58bbf186d 0x219a519c97f1465 0x30d64eb8627186a 0x364e08181071159))) (q (q (w 0x1e5a6cac5850a19 0x27440ff4d9788ba 0x32ce0b38cb293a3 0x23c26ccc4a70f2d) (w 0xb2415d84910aea 0x1e1c4988c3f0b4a 0x1c6c390893f0746 0x94c1f58a4f07aa)) (q (w 0x3c46b488ac91e3 0x28cc5274d6981c6 0x366e25787969467 0x19c44bf8d251a6d) (w 0x12451b80d50e82 0x2efc61b8b13091a 0x28de0b283eb05ba 0x34de2468c2b1261)))) (q (q (q (w 0x25a61f58969149d 0x2b3a6cec4911a55 0x148c2764acf8ada 0x8bc0ae4d9f8aae) (w 0x368607d8ca6845f 0x1ec4533ca6713c1 0x150439089c50eb6 0x5945194da3949e)) (q (w 0x369e3338ca49b4b 0x1b1c1aa84871b41 0x35bc19a8923124a 0x1bdc3c6492587d6) (w 0x2f0c2b38ba49b53 0x2f4e5e984e08acf 0x14e26d5c56b0a19 0x36be5278dad9302))) (q (q (w 0x25b629c896d1421 0x20bc1aa856b14a5 0xdc6564a53866a 0xa5a01bc4ef09da) (w 0x2da2656c33d0382 0x2f86301826f17c2 0x59451b80fd17dd 0x28de24683eb01a2)) (q (w 0x122c1e3833b1539 0x15c40df84fa878f 0x33362a38ccc97df 0x6a6d8c1030f21) (w 0x100a6d9c45d08da 0x36a417d49bd937a 0x36d60b387c69b53 0x368a6dbc1d512ed))))) (q (q (q (q (w 0x16443204da3862e 0x36ee1958a069b73 0x1b72581cb031611 0x1cb43d487670f7e) (w 0xcec2498577082a 0x294c29f89bc8dbb 0x1c6c4e5831709a2 0xfac527872114fa)) (q (w 0x1214620890094a7 0x162c2f282aa9b7b 0x25a46dfc7971202 0x23d4254845b08d6) (w 0x135428d80369b83 0x365a01bc3351202 0x36f44984d9788da 0x293c38d893f12d2))) (q (q (w 0x12dc6cd496987d6 0x36f618b89bc9b37 0xa426cac2331b29 0x1cb43738767199e) (w 0x2f22667c6c70e62 0x34c25e4c807090a 0x26e26e1c45b08d6 0x27c45184dc58336)) (q (w 0x27c624983310cca 0x19025a4c1071691 0x2fc2622c15d188a 0xc5c60e4bf182ce) (w 0x2efe06b8bbe9b8f 0x248a604c3eb1811 0x25ce1f5831712e6 0xc5c1e8833505c9)))) (q (q (q (w 0x6cc1494dc987d6 0x373665384029b97 0x1ea44bf87bf1152 0x1b7407d80fd0e52) (w 0xfac16e8ce5151e 0xf1c4d64ce5866a 0xa4416b82c305ee 0x1afc39881bf0dce)) (q (w 0xf1e19a826d0d8e 0x1c8449f8a7d1249 0x2f142a849258e36 0xf444f58922978b) (w 0x248c2dd83a89b9f 0x12341d4c82b066a 0xb1c48e4dd18ada 0x29526eacdb71ba7))) (q (q (w 0x260425f4a5585d2 0x37526ebc4071303 0x133c5054dd5854e 0x147e2f0851e9bb3) (w 0xbea6edc3af190d 0x9142ba86a31b06 0x2c546b78c250cbe 0x1b9c49f87870e4e)) (q (w 0x1c6c39082c50dee 0x26e4204819b0e4a 0x1a8e16e831707d6 0xd6a0a9c16702a5) (w 0x1b9c53e89470046 0x1c9439082c30572 0x251e13689b90812 0x329c24886011055))))))) (q (q (q (q (q (q (w 0x333c07e80fb128e 0xfac19a856d0dba 0x1ac46c34ccf85ba 0x3776020835c9b07) (w 0x1c6436582b90e6d 0x375430983eb1b1e 0x1b2e2688db704da 0xb5c27b88fd0b3d)) (q (w 0xa445ea82930832 0x1b2c36f87290f06 0x9b41f5848b090e 0x181426c46cb9b6e) (w 0xae436885a50806 0x25fc17d8cfb097a 0x1b8c4a087870dda 0x26b226cc26d0522))) (q (q (w 0x136416b82db1a4a 0x227226cc97f0586 0xb5c16d864111fa 0x1b7c3c1829105aa) (w 0x1b2c48085e509b2 0xfac242848b090e 0x247c30388ab0c26 0x18166db826d1baa)) (q (w 0x1b2e0b3825305f5 0x239a39bc2c50ff5 0x1cdc6ea889d88de 0x54c3ec4cfb9b6e) (w 0x360a0a9c06100ea 0x66c373895d0cc6 0x10244dc87250e36 0x54c09580cf12e6)))) (q (q (q (w 0x5ac45581d5062e 0xb741f582c50ff6 0x3ec07e80f9091a 0x325c4dc4d259a6e) (w 0x13ac0c681e9061e 0x148c48084d51b3e 0x349447a8ce50aae 0x187c69b865b01f2)) (q (w 0x12ec22188ab1baa 0x1fec208816b0802 0x36dc4d98cfb058a 0xfac5274ce587d6) (w 0x9144928d809a4b 0x19b420986b10c0a 0xb0c6b78a6f0cc6 0x1c84373893f14fa))) (q (q (w 0xfac69287250e36 0x34c1e888ab03aa 0x24c26c0cdb701b2 0x54c09580f9180e) (w 0x1fec0b580cf1b02 0xc5c1f58db7058a 0x181417a8290980f 0x12fc6db826d0826)) (q (w 0x1b9c53e874114de 0x1024392872112fe 0xf441f58317180e 0x122c1f58dcc8c0b) (w 0x3772603c0d3090e 0xcdc39686bf14fa 0x268461f4d839ade 0x249403486e70f0e))))) (q (q (q (q (w 0x1a0413e87250e42 0x197c6538c070efe 0x7541f58d83171e 0x121c24583d104da) (w 0x1a66db80d901a6 0x4ac653806104f9 0x34c03480f901fa 0xf446db83eb019e)) (q (w 0x70a034c4870916 0xa4414986b105b6 0x249415c86e7060a 0x75420487250e36) (w 0x9b46c18dd50c26 0x8820e1c3eb1b6e 0x1b9429f87870f52 0x146c6c284eb0dc6))) (q (q (w 0x2404359877d09aa 0x329c1e38ca50da2 0x360c0e1830f0622 0x9b445581d507d6) (w 0x122c47a83d11b6e 0x329c17241c3890e 0x70c07e80fb0826 0x22ac245848700d2)) (q (w 0x36dc16287fb02d6 0x70e30283d107d6 0x1cfc14882f70985 0x24c4398893f0dce) (w 0x36dc1e8822184da 0xc3c5f58bf085cb 0x7a403a81530fb2 0xb9407c812b03da)))) (q (q (q (w 0xb143fd816b019e 0x7a647a8db71366 0x4ac49f80371461 0x26e40a9871b031a) (w 0x12ec22183eb0812 0x101a01bc4010822 0x1aa40cf86d9138a 0x3ec01b83190cbe)) (q (w 0x7a411080f901fa 0xf4430288f50386 0x339448f8645122e 0xb1422187fb02d6) (w 0xfac2008cfb0976 0x10440ea88ab1baa 0xde6db89b304da 0x16720e1c97f080d))) (q (q (w 0x134436f87831342 0x150c18e89bd0eae 0x7a63bf88b106ce 0x2e3c338831f1b89) (w 0x1d0468d829083db 0x25fc16182b90dce 0x88613684090e4a 0x361c38d84f71875)) (q (w 0xfac02484030c5a 0x1ac416e81d50e4e 0x36469b80fd0cc6 0x1b7a024cdb701a6) (w 0x2e02182c3eb1852 0xc1402488a90f6a 0x315c498404985ba 0x59c4c386ca860b)))))) (q (q (q (q (q (w 0x13dc6c3431f87ae 0x24fc4ae8a8f0c5a 0x1b9c33187270d62 0x26e4392871b0336) (w 0x3f416e83eb0812 0x1fea1e3cd3701f6 0x11ac3cb451b88de 0xb1428d468188b6)) (q (w 0x36044b489168a37 0x247c40d88890c0e 0x121401b8dd5091a 0x70419e86be8d63) (w 0x25a411089168d67 0x1ac445583eb062e 0x222430384870916 0x3754246891f1036))) (q (q (w 0x1ac66db8485006e 0x24044b28bd50af9 0x7a448f89171882 0x1c9438d86e71396) (w 0x1dfc1b3831d0806 0x3ec0f6826d1156 0x2224358841301fa 0x121c48f86071036)) (q (w 0x121467d848d0916 0x22ac6ea8db707d6 0xa7c44441ed806e 0x24c439886e71906) (w 0x2a4428a457d923e 0x15f62be8db68d63 0x22643bec4771b35 0x19b435989010bca)))) (q (q (q (w 0x22ac1f580d301b2 0xb0c3668aa504da 0x1fec16a82d705b6 0x222413682c5060a) (w 0x37546db857d053e 0x122182c1ed006e 0x247c45589b3062e 0x26cc18b83c68093)) (q (w 0x247c4558db703aa 0x54c09540498092 0x12ec2008443062e 0xf1e16b8d5482a7) (w 0x104406780f902a5 0x36dc06b87fb02d6 0x24043be8c4082a7 0x375448b860712e6))) (q (q (w 0x36dc16287fb006e 0x100422186048afb 0x26cc2be84bb0822 0xc140a980490c3e) (w 0x2b12024c1ed19f6 0x1a448b41538c0e 0x5ac455811f02a6 0xb143fd804911ea)) (q (w 0x123448f881b1112 0x33ec24280371baa 0x158c4c840699b6e 0x30e452a81ff03db) (w 0xbd4357837c860b 0x1e1c148819f0442 0x1c8448b86e70cfa 0x7c20381530e4a))))) (q (q (q (q (w 0xc1407c8d9300d2 0x9b416287fb02d6 0x121c48f881b1112 0xfac242848d0916) (w 0x22ac6ea8db703aa 0x12447a80371062 0x33c660406999f6 0x149a0cfc4110802)) (q (w 0x148c2ab8b9104ae 0x3e40b5819e8443 0x1f6403a84bb1a6e 0x23d41108917063e) (w 0x1a441880370092 0x11dc231879705ba 0x36dc16287fb1baa 0x2dfa0cfccfb1366))) (q (q (w 0xb0c45484bf079a 0x1c6c4bf895d0e82 0x88448b819f080e 0xb7423b84630f2e) (w 0xdc41888ab1baa 0x1fec034804911ea 0x36dc67d89b3058a 0xb9448b419f87d6)) (q (w 0x1e5c182822101f2 0x247c23b84631b36 0xb143fd816b033e 0x37546db80691366) (w 0x12447a80371062 0x126153803799f6 0x2202034cabd1825 0x1c6c201419f8542)))) (q (q (q (w 0x95e22084cc8443 0x134a172c56d0751 0x16644b2431f8ce2 0x30a4380876314de) (w 0xea618b84d1183a 0x27f2291c0d70ffd 0x28c441784850ad6 0xc5c61487290ec6)) (q (w 0x149e19a85df07d6 0xcaa2bec18d1509 0x272c36d45998016 0x1abe0c98d3a8c0b) (w 0x1aca3beca41082d 0x189420a46b381fa 0x18964a0893f1396 0x1ed60ca8317136d))) (q (q (w 0x1c6c37387390d5d 0x1ee445446af8e4a 0x1ce620187df194e 0x1aba40dc9b5080d) (w 0x19f41408193063e 0x78a18fc26d0e4a 0xcdc35f46af8d7a 0xcbc35f46bd8372)) (q (w 0x20be286850b0366 0x163c1dc83bd05e5 0x8f42298a3a92cb 0x25a62ca82370476) (w 0x2b8a4c3c3eb1b5d 0xf4c4dd49a180ce 0xfac6d684069367 0x147429088ec936b)))))))))) (q (q (q (q (q (w 0x21fc29088869373 0x1d5436186049483 0x13440ca84df0ebe 0x29be0338a168c0b) (w 0x2262157c941055d 0x2a1630386390772 0x24e453e87670e19 0x284426887290e5a)) (q (w 0x20ec431886514b2 0x21b2386c33507d6 0x2a3e43388631ba2 0x2a964328a590e39) (w 0x15ac2428cd31a9d 0xcd430386391132 0x25a64b289688c73 0x26fa571ccb51769))) (q (q (w 0xc5c3da8beb8b86 0x7b458447b5832a 0x100a0f6c89905e2 0x7fa411c61b1046) (w 0x112c3cb4c078132 0x3f40dc877c983b 0x13ac6a984ee8efb 0x16602c85109853)) (q (w 0x1b6a61dc741097d 0x65437186610ece 0x11ec1c285b89983 0x32dc288447b8aae) (w 0x311e2538c468b73 0x334e2c085831651 0x157c672c2e903fd 0x33ee5d287131a5a)))) (q (q (q (w 0xa024cbc259132d 0x33046644d1b950e 0x18ea6a9c2dd1a77 0x2f8c1738587183a) (w 0x20c44c8855f0aba 0x15762f486450c0e 0x2f8e32785c91589 0x2f5442082d702f9)) (q (w 0x63c0c986e71992 0xfac203881b0e4a 0x6ba0bec1bb04da 0x83c2764c1d8016) (w 0x2574313420f97a2 0x144a6aac56b0e36 0xcd43ae8701138a 0x244c3d587031aae))) (q (q (w 0x229c1f588f9120a 0x1fd466a87f28a27 0x360e19a86689b03 0x23b2391c1950e45) (w 0x23e443f8cfb02fa 0xfac3da88ef1042 0x23e26c2c0050c9e 0x361e327882119f6)) (q (w 0x57a6cfc53f0e45 0x1744304847719a6 0x367c4c8861d0ffe 0x35c32783eb1b0e) (w 0xfac3914cd39b0a 0x35961748d649b0f 0x21fc47685df0c72 0x157c6c3882111f2))))) (q (q (q (w 0x36b632783eb0a7e 0x144e6d689910a25 0x334e6c2864f19a6 0x3614669851d0a25) (w 0x35540af45138c9e 0x18742e885fb149e 0x264a669c64f1b3e 0x220438d8d5592ba)) (q (w 0x18742fd8c09149e 0x334c604cd870a7e 0x334e246864f07d6 0xfac18fc31f12a9) (w 0x18b40da87789b0b 0x1b9c49f895d13d2 0x36439c87250e36 0x118c41983971b0a))) (w 0xb74477859709ea 0xfac246826d0efa 0x3ec5df87f308ee 0x7399a6e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,6287759922768338584462920419164164),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(18,1333091880732368901),(21,130868728892618215167950853),(24,98967322140813),(27,1116985623434682453),(36,92915846799445),(39,999917878961578119),(44,74357498236005667501695111),(52,628948804444721803116825395297),(75,62871780364736985262334088),(81,673453889661804481747838156808),(89,8892262985418631422092),(100,5152356035464600899818151333830811),(109,19949194611137382822494212),(116,7969952822025031950483),(127,243207025671061508),(159,549711270947254737214635131022),(161,4686035998007800537143),(166,42374213577183544972380203017915433096),(169,1153061709319905509),(175,9187550532977523703905),(190,17614360279953616567925543626128826388),(191,14228693157),(192,9445818456959444779153),(193,222108194734179),(206,10773132750418941878276),(207,136904633532470),(208,10773348927599370608644),(215,810742502202318980),(216,76473450488747290592059524),(222,2150190453584585897409895756611588),(225,229253879316500),(226,10847144912193109417990),(227,616568497283720817802066059390),(228,1616862088905793574),(230,5152341178370962201361577613508743),(231,819750800968704134),(232,1035927981531660455),(233,1035923583082487942),(235,108202919603131817482592293),(242,1013429776952729733),(243,1035925232752582793),(244,37269696852710776011423773145685025602453794906165),(245,122060287959238),(246,77380661434359820077220002),(248,37480611379034499618013212),(251,136904097587398),(254,1328598175166021636),(255,102266259734690),(258,71951727107389222510579413653704220710),(259,37480722203630075017445425),(263,71335183677961894102442152),(266,70126147164355531113824388),(270,1657386790648406055),(271,115154353777909426801123369),(272,226505100247108),(273,10847144917140509089798),(275,1216014784571498502),(277,128452426897000134244352014),(279,8191151602079091572878),(280,1144046262788145329),(284,67102983767830900373586054),(292,14610330271413866733609),(299,9445854485756463677600),(302,105015642783906),(305,4990042280206309504228330138943636),(306,49183586034495471698888844787342000132),(307,131953274978448),(308,1071984270166769830),(316,837769598330101906),(318,382851053672497160),(324,454911396825137160),(331,255041945254946268964603609110),(332,105014636109975),(341,9408979023553500029150),(343,15237452002731508555814),(345,118211795779765),(346,218259904036963),(347,1126004372998078621),(351,551278538381069840603236832342015021039654),(361,13208332681418425950249),(370,4685981958111276752978),(371,1148522920622260386),(373,7010550964266418225297),(374,4685968442362444513312),(377,76774980719648480066453646),(382,72845344589573134576918664),(386,5192928284427870871769937614184598),(387,887298196832829572),(388,896305396087570564),(389,950348591616016516),(390,124804368744580),(399,95042366051626081114018319597653572214656913696243718),(404,125358554316997),(405,116561924366468),(406,125358017388676),(415,12027736550504854511622),(420,126458200178887),(421,2287643989510319243286),(422,126457663250566),(423,633902377990552182424973082774),(427,1477290084553752584),(435,15053020595190753755202),(437,923326993851793540),(439,932334193106534532),(441,986377388634980484),(442,119860593524899),(444,14021056788617746849869),(446,67798091991571342324599619614803509296),(448,15385070990219155111948),(452,1153058409375654104),(460,1477234009930588228),(461,1657386791655301168),(462,1612345298024800335),(465,1860056472676393039),(467,1842030525603495980),(468,34155954888302755465183252),(483,1819512527802261548),(511,981902380739747986),(514,1531271707766587412),(526,139654889193525),(527,972895731307806868),(528,2941225),(531,999917878962077846),(534,4612235519711582486576),(548,77380587593332631719485585),(553,628941247698974383220416757902),(555,38388006967749042118574128),(573,5192923329041046983428678492749980),(574,138553499222172),(577,193520556818461),(586,311992929976338370547801489474),(587,311992929939422362203222278210),(604,2271904730338006202848682145497134),(617,224307217989731),(620,171550178179487354260650441217420504297900824996236923778426601494),(627,128106796458149),(640,38387453493361538668937248),(642,139654687866932),(643,209462670016580),(644,3137893),(647,9408979020803647135906),(649,344407132433983800680219748161542787866665),(653,139104865755189),(655,75264155684703894810968198),(657,9371648620261259255829),(658,1860043277530087462),(659,77078356174386845763428437),(667,1585336894333050960),(668,1585336895406874711),(669,186922815889476),(670,3136189716049103593478),(679,13429788193594314358828),(680,13429734148748914294828),(681,13429788193594314162220),(682,13429788191944442740780),(686,1148557009845362871),(691,9408979025202901713068),(692,1135039063399170220),(701,13503521126143398363182),(702,841869352861222881433045213204),(703,13503584176538181550126),(708,1153061708514443439),(713,1080995317645164718),(714,1144046262788145326),(716,116561924366471),(717,9187514495383337353363),(732,628947897750361596845895303334),(739,1909593318791725106),(758,8781690634857772146854),(760,138554573168781),(770,3984960646211910934569),(775,77078245480485829779751074),(776,1121518367436087446),(780,32644723813277031559643172),(786,8376949634211168329559221912117289),(792,2924855),(796,42540468506038254935415317876758208553),(798,1153061708313116862),(799,1135032458745126981),(815,1751936540138848260),(816,3481897),(817,1769950938648330244),(818,1720444885033271351),(819,1787965337157812228),(820,4685909891720541683732),(821,1751958533056086060),(822,1823994134176776196),(823,3318039),(824,1842008532686258180),(825,7748447747163028619411),(826,229253879201812),(827,436893149018226720),(828,4169401048307872350216),(829,1769972931565568044),(830,3547445),(831,38388006967750141495722032),(832,139104865755342),(834,3318029),(838,3514641),(839,3547409),(841,3252501),(842,3186967),(844,122406174453919455710953476),(845,140754468831411),(846,3350807),(847,3186971),(848,1535784104560877606),(849,1416251144686248541011434569485480117154414612),(851,3350817),(853,1319612968828518444),(855,1589797059492610056),(856,609138438938087858917432672390),(857,3800421137435417001991),(859,17614096576439003012277370320161398790),(862,26297162090371742964039687),(863,26297162157928486757777430),(865,3547433),(866,307042983687519092713074475052),(867,1540287703248683030),(868,1783483730447679532),(869,1441214009675595793),(870,1819512527466643500),(871,38387195238940657773371433),(872,14942340130748496445506),(874,3416373),(877,886454532439467932373360123940),(878,4685936913318104653886),(880,202866405654608),(883,3547447),(884,136354408882380),(885,756685010740740136),(891,3547457),(892,3219821),(893,3318087),(897,13134545706773861802025),(898,180875367694404),(899,3800470670435120627720),(901,15237560095721782919194),(902,4624944041178041267703990736035892),(903,14610298737421724516418),(904,15827855906080488570906),(905,1148557009375518910),(906,9408961006405741690977),(907,1121520016703504534),(908,1878068121400131634),(910,3800484190580992671785),(911,3449173),(913,3984951630218375110697),(915,1396185707164639270),(917,131951865233461),(919,3449189),(921,140754468831443),(922,30528992813381748808515604),(923,16644276277),(924,23112682194550117943124968805194437006162309586985),(925,31133566489222998084861974),(926,1026900988382969956),(931,3514721),(932,954843394345042004),(934,1134987379439861884),(935,1143994578694602878),(936,1080944183911415920),(937,963850593599782998),(939,1878060425020088388),(940,13577312605486027505673),(941,3481957),(944,9076870067985174544455),(946,3449191),(947,3481959),(951,819735405523927094),(957,1035908187637710950),(958,28412966863738020437499911),(963,3481969),(964,1008892638194090080),(967,6004316232610755275095886044381188),(968,810728206269186100),(969,13134568224770857803817),(970,16912711733),(971,136354073264332),(972,1950141655940522034),(973,38388006882169101574660118),(974,77380144857964065217847501),(975,1657393389933207569),(976,1035926876180766772),(977,119998505593084561080893444),(978,8855473082259450224692),(980,3514711),(981,1144039658134085701),(986,3726625153941189763092),(987,12080873597),(993,10804756496),(997,1657386792661942313),(1007,4649878254950370722153936976326051671744593926),(1012,972895727750643848),(1013,38386863152510234679238678),(1024,9224493560170953719986),(1026,307042076661112988414421516332),(1028,633902378470248625024578281678),(1030,1396198901304148006),(1032,1720444882952609847),(1033,76171218975285291726766216),(1035,631425591586668718407550746814),(1037,3136315816840482029588),(1039,108210298332287599078989862),(1041,841876909533142851469089349714),(1044,7047444454062500708488),(1045,4686022496006085263447),(1047,40878588658345834222172338505426288662),(1049,1026940575633997924),(1051,9408839397120100843670),(1056,1396163716931960851),(1063,13245334270803194994789),(1070,262468981064678267941168398340),(1077,38387195049768031000723464),(1082,1108005919353659542),(1083,1477242806694608904),(1090,1661888742552256599),(1096,436893148883714056),(1097,1333157302144147464),(1098,1950085029682249736),(1100,9445881522749001416894),(1101,9076798003793396162710),(1102,139104865198176),(1103,70126147096801536703266948),(1104,108203546837467422882455593),(1105,9076798003793396162695),(1106,2695489),(1107,67),(1108,1720444883154198590),(1110,136349240836228),(1112,123314603042287727034376258),(1114,13208364209366676987945),(1120,981901280825409620),(1129,208915598770267),(1137,623989487689483388551901577412),(1144,21103786607844569036668041866239983633),(1150,2292182188181463838263381710028846),(1156,4612235516962333696082),(1158,972863841108107399),(1160,126457663250575),(1162,4686036006804967432262),(1169,1540287703718486098),(1170,6916564149266967030471194399227959),(1171,139104865656860),(1172,139104865656885),(1173,3579060210201847570461),(1174,15237506057473788264470),(1175,1720444885033271358),(1176,1540282755446382614),(1177,6383316631413488566420),(1178,14021056788619290386500),(1179,1720444882952806462),(1180,3416421),(1181,34156213174253781957345348),(1182,9408812373322977894598),(1183,3383639),(1184,3383607),(1185,3416445),(1186,4612235516962065334352),(1187,11601851321936635515429769528364472150105564266502),(1188,14093884496544566927422),(1189,1153061708313116883),(1190,13023973324872827199510),(1191,1657386792527700016),(1192,1013432525396541492),(1193,1531279404348096532),(1194,186922815889428),(1195,9408839395470833500310),(1196,140202229817554),(1197,2548009),(1198,3383679),(1199,815239504021577868),(1200,116558367064148),(1201,4612235519711716933712),(1202,76775608129641511350698134),(1203,102767107193236858792738836),(1204,345768261881412394424427746118740122796182),(1205,936835043887792261),(1206,4685981954812272066630),(1207,3137889),(1208,1148518522240155798),(1209,3800484194429417725972),(1210,12148080680),(1211,426024),(1212,9408979025203304399064),(1213,1616848896913981462),(1214,13135613059885548732452),(1215,3416405),(1216,187473242865744),(1217,3579091736498885148704),(1218,176478126473248),(1219,4685981957011966451797),(1220,15385147574503101579341),(1221,115465033918161135642271766),(1222,972863841242349704),(1223,12080021544),(1224,140754603188460),(1225,1720444884831944759),(1226,14905446623357811671084),(1227,8892267488468502978696),(1228,76473745654672370307825840),(1229,981897982155915292),(1230,81919253839900),(1231,999885439275024526),(1232,1477242804748230673),(1233,136905774579798),(1234,3137905),(1235,3023207),(1236,136349441753140),(1237,11474383776134128279590),(1238,262470492037476332793191841836),(1239,5172623588276476207135381280620706),(1240,3579091732649252093984),(1241,1477234008655208465),(1242,4685981954812272091156),(1243,25692699239112873404039188),(1244,1121528814003601508),(1245,1477224662806372369),(1246,3984951637365402255428),(1247,30528992889958886600376340),(1248,186926976639058),(1249,3579051200253008281620),(1250,3514709),(1251,9076770979995400429718),(1252,1013428677844189334),(1253,3383655),(1254,1396149973305188390),(1255,139654687866920),(1256,9408654724793481052317),(1257,1153061707440652496),(1258,38387564232374426289029168),(1259,14093884496544566927454),(1260,14093884498192760496183),(1261,115465033918152339079282710),(1262,10134519894),(1263,1153058410315186389),(1264,1711436586065731685),(1265,136903425425460),(1266,16710549556),(1267,136903425425462),(1268,1396185707164614694),(1269,188572754493520),(1270,2287612460464636952584),(1271,3449175),(1272,4686035992510108131383),(1273,1724930340168548422),(1274,3449161),(1275,2892105),(1276,436893149017931784),(1277,3579091732649788833800),(1278,9408979025203304448222),(1279,3137847),(1280,38387896201690914952200230),(1281,1400689310483333182),(1282,180876172984352),(1283,76171182117838041390874820),(1284,3449129),(1285,1148554810352263394),(1286,1153058410315186391),(1287,623994323909329235074650570885),(1288,12618144956902162448454),(1289,2793801),(1290,1148541065248735328),(1291,1477242806694625288),(1292,113260906021007),(1293,732948758531360015135107252228),(1294,1396149973036736550),(1295,13134536697924198768681),(1296,4686022487209387999264),(1297,2695479),(1298,1400667318371532822),(1299,10920927384338698674214),(1300,117661100007558),(1301,14315123789751604518916),(1302,9335160511064878760114),(1303,7932955736241568268438),(1304,1540282755446382662),(1305,4169419077552741957664),(1306,9445818464106941382829),(1307,21103644618596734156301656859059920917),(1308,108210298300744259745538086),(1309,1121523316177813670),(1310,100067437764742),(1311,1148555905367113890),(1312,9187527987483609169974),(1313,1148555359436914863),(1314,3514697),(1315,2695465),(1316,2951794330158475034632),(1317,1148555359906676919),(1318,186923755413524),(1319,186923755413586),(1320,14093884496543895789647),(1321,77380144830871540362567765),(1322,9408839379524223475862),(1323,74357239914028594649227462),(1324,1026919676791791668),(1325,7748194942241286634894017040072748),(1326,1026920776303419446),(1327,1711436586065436741),(1328,186926976639044),(1329,1044961022798503973),(1330,1333088032106094600),(1331,114861087508182335874703428),(1332,1589832798251384880),(1333,4169450602749797728288),(1334,4169419077552741859360),(1335,12101573072442370629649),(1336,9482747975546707083364),(1337,1157565308677881968),(1338,1157562001888608368),(1339,4169401056556021448724),(1340,10920981453922841731110),(1341,31133566403654604560826376),(1342,3481929),(1343,3136315826187538694152),(1344,9335097462319832473764),(1345,1531332180906229780),(1346,9445881522749001294014),(1347,1720444882952634419),(1348,26297162157928486959104022),(1349,238057085599776),(1350,9445881522749001547966),(1351,594280740356562435908758552628),(1352,117661570228358),(1353,1396146124611698710),(1354,9076811514592278274246),(1355,8560320698775009263749),(1356,10920927384338228887560),(1357,9076770979996205498463),(1358,29319919505397767626555414),(1359,72845455256526777146785932),(1360,9371909852130196578344),(1361,7748434238013413949587),(1362,68915413009818994476482601),(1363,594278926303732229409510375560),(1364,436893148481191968),(1365,77380144799411771631329440),(1366,9445881521099733999806),(1367,31133455808773400576704534),(1368,33249260460539738727956502),(1369,38386973832974677473402909),(1370,508966136084504593),(1371,4169401048307872350215),(1372,7674566190327676371077),(1373,7674732831760427630725),(1374,1144046262788087982),(1375,215421516141055859897210675204),(1376,13209409044479757443110),(1377,138549270642716),(1378,1153060609606951141),(1379,34156213174254881468710950),(1380,172884213875445638383925584918761343156265),(1381,1855545176266244144),(1382,1607847196761096240),(1383,13208440781556264263750),(1384,140754468946029),(1385,9445746394417134698656),(1386,77380144799408473029337248),(1387,9076838540034976899143),(1388,9076838540031285583911),(1389,9076843046387410083975),(1390,1121513419298078901),(1391,9445881518900173889726),(1392,77380661366797577248817318),(1393,4990064567963310287404147288637574),(1394,202317723689008),(1395,4686036006805302804528),(1396,75264192600716641195188359),(1397,31133049957874784706805782),(1398,8191210148874247389329),(1399,9408852906269715611798),(1400,131951059410985),(1401,93702007797182400056147986),(1402,1612345298226176038),(1403,1080961229026295973),(1404,6494006103054195196039),(1405,38387453520385336395939878),(1406,9076870068535266418886),(1407,7969952822021810364549),(1408,1720444885033402430),(1409,77380661402831873436385442),(1410,767600205018338591858888204310),(1411,77380661434359820882550991),(1412,77380661402821424854696098),(1413,968371786755506323),(1414,118209647976595),(1415,69823657410009289765052548),(1416,4686035998008270110752),(1417,572010485097414688),(1418,1396163717401862163),(1419,1585336894333083680),(1420,1153061709319692478),(1421,484580867991042345405566264820243863289892),(1422,9408956492909435797708),(1423,235851754373152),(1424,31242898152532111563039309507887080898545924251669),(1425,186923755462741),(1426,1396183508611162150),(1427,11437229051169969717255),(1428,1144034165945630846),(1429,1585329197751574560),(1430,66196437058138960729112723),(1431,1720444884026613847),(1432,972895730905170070),(1433,9408965508355497582782),(1434,136353871487108),(1435,14094708658021262041135),(1436,77077913146324988097437841),(1437,9408979023553701462238),(1438,2576128491667288936085707345477676),(1439,195720251220004),(1440,130881457447797740938911782),(1441,1878069770868924493),(1442,14021128846212858519629),(1443,1612345298024325127),(1444,138548599619708),(1445,108211847827261846859669536),(1446,1396220891536703526),(1447,77380661380308928101482672),(1448,1603340847884836932),(1449,210015244607582),(1450,210015244501051),(1451,1603406269162233892),(1452,115465402853049207104331808),(1453,108312969494662),(1454,1333088032240345093),(1455,9335174030110970544343),(1456,63473212927221098099327446318045315116),(1457,972895727079120967),(1458,1878056575655616589),(1459,14610325770565971460142),(1460,1720444884026376251),(1461,623989487689483388551901184148),(1462,69823657410009289765077124),(1463,1148550411634647238),(1464,2271899778577775274351287710793772),(1465,15053047628335000698926),(1466,1819512527466668073),(1467,140204713058477),(1468,981902380337037398),(1469,3579091732649654616072),(1470,9408947493957323702462),(1471,4605276765716465124106420426129301742576713772),(1472,186923084324932),(1473,1589840494832894014),(1474,139104865599645),(1475,9150557956290641444996),(1476,31133566412661804285370376),(1477,2576128490155799620174094440783916),(1478,8412688192243149996164),(1479,15089819494550180372486),(1480,1153060609002873019),(1481,77380587633869974691758242),(1482,1026940575633998021),(1483,68916815471344631917691028),(1484,14564368470),(1485,2941239),(1486,122408425186410819356295234),(1487,119688342092277903713206338),(1488,484580037223544979833145699940831188074540),(1489,9408924972660920205478),(1490,140204713124076),(1491,126039925673850285035528260),(1492,13577366650332836921392),(1493,77078245480477032680317118),(1494,1080987069898653895),(1495,15385147569556373020740),(1496,1878060425020194884),(1497,1080983771162443888),(1498,609136625549358428175966994566),(1499,334873742567327700224651998179619003359264),(1500,194069507112980),(1501,1589797059492626440),(1502,1540300898462031959),(1503,4685909891720541544477),(1504,633902378359595187678180262094),(1505,140204713124045),(1506,277331515939669825596911108140),(1507,136903760986196),(1508,5192928283521803781935761187397684),(1509,1148554810352271576),(1510,1589840495839526974),(1511,9445854497302006997205),(1512,71335183677961894102401192),(1513,3726683702387559399460),(1514,1396172513025081391),(1515,7424248318089935559901143877664806),(1516,1148538315999994054),(1517,9408961004756541432034),(1518,131407076188294),(1519,131407277514886),(1520,38387453497858540018556983),(1521,1139547611500257509),(1522,633902378359595183829352505478),(1523,130869725246509817381969958),(1524,135255031472338),(1525,30528513261094473547677716),(1526,8892375604549394137252),(1527,13208377720165357772847),(1528,62129655521297),(1529,609136020532996765652402487430),(1530,9482747966750479745108),(1531,14093884491596093440062),(1532,202866405539872),(1533,4169459609949052469280),(1534,62870636653085369849487496),(1535,1121528263174127700),(1536,1661888742552027174),(1537,8892375604550803300525),(1538,756691059061342248),(1539,837764099563708551),(1540,2854839789386240343673091647814927575752810537),(1541,1062977070912282788),(1542,1121526065091354820),(1543,450660955346235410771977764998),(1544,9076770979996407218326),(1545,1121527164602982497),(1546,1724940787072729168),(1547,1148557009912316094),(1548,3800484189481279455252),(1549,1616862093402554430),(1550,810742502202318983),(1551,1603340847884836900),(1552,3579091738698243637270),(1553,136349979156614),(1554,252559716987521837668862312452),(1555,1108007568621101266),(1556,626467786025566774630070681732),(1557,12655038445049581330454),(1558,1148557009912447198),(1559,972863841108033671),(1560,1013431976379072695),(1561,8449626711987856973988),(1562,63475687685751986537701670216299954228),(1563,1585336894333050909),(1564,9445881505701805949078),(1565,228704928907344),(1566,14093884489946423287870),(1567,202317723713553),(1568,9445881521099398504670),(1569,17114521813),(1570,5172633493308612027649046307143830),(1571,77379554463060768196919446),(1572,436886549397905416),(1573,8523368657784919343254),(1574,1612345298024849446),(1575,77078097838972647616594086),(1576,136905774579814),(1577,1153061708313141438),(1578,1153061708514320574),(1579,1544768760739938326),(1580,1603336999258464292),(1581,9076770979996205965462),(1582,1008926177124515936),(1583,262470492037476332790507159556),(1584,972894631594926228),(1585,1612349146650796070),(1586,1121518367435964566),(1587,1441205211233591313),(1588,1153058409979633880),(1589,1720444884832075831),(1590,1153058409308528856),(1591,1148554809748234456),(1592,9076798002144061571207),(1593,999917878962151559),(1594,11363649242107862130708),(1595,1139527267179012228),(1596,1121528813937500375),(1597,9335137996365948010660),(1598,71637304344289428509073540),(1599,4807505549463016331527576549130372),(1600,1396185707164614678),(1601,1396185707164639254),(1602,9076770979996205891767),(1603,633902378359608698477062373582),(1604,1950128461331185702),(1605,1616862088905768998),(1606,1616862093469212710),(1607,74357129229057803783684231),(1608,1130525566757953671),(1609,15385134050509878386741),(1610,8191327264454791561351),(1611,972865490509692949),(1612,4605276764553005239723485886665544237253304326),(1613,1153061706366836926),(1614,19949194611138482535448580),(1615,8892344050210917433480),(1616,1544804494867841062),(1617,9335097462319832539309),(1618,119687567288493311217205314),(1619,262470492295739758674184388614),(1620,9076870067985173766183),(1621,1657386792662081584),(1622,31133049957874784706674695),(1623,631423777755100336306609701014),(1624,14094316844858177626215),(1625,23623114769),(1626,131406002446470),(1627,5152341178370962201361576002699430),(1628,262463237744567271133242507268),(1629,117661570228361),(1630,1148550411634647206),(1631,131957302001805),(1632,11474338740137988890665),(1633,10920927384338698674184),(1634,9076870068535266394247),(1635,1333121018059104264),(1636,11437445230550093045801),(1637,14093884498193834369086),(1638,2535581007852476998544656895000622),(1639,172882219891467665237624526801913298460692),(1640,89767428043307229095829545),(1641,2821383228899276424811077162694947652111867945),(1642,463926292795531305),(1643,38387195256937462955900969),(1644,1477237308465479748),(1645,9445881521099197178046),(1646,13134536697925339521029),(1647,12617996332616565317651),(1648,819750800968704151),(1649,1860043277261791270),(1650,1148522920018280610),(1651,534850247008262334054359171206),(1652,193520556679200),(1653,10773132750418941878293),(1654,195719848542253),(1655,1652879341253935148),(1656,13577375657532226019376),(1657,224857241853998),(1658,71335072983978957992132740),(1659,18777597050402363529304283675741339692),(1660,210015244632123),(1661,77380661434361470150041762),(1662,193521630584926),(1663,17613609726801645310645872814238875652),(1664,1657386792527724585),(1665,13429788191944442781740),(1666,14093884498193834369118),(1667,1328620168083259436),(1668,262474118076930293647676858374),(1669,1819524075560099884),(1670,67102983902946036691419280),(1671,945894393560868001294238400574),(1672,1396207697866973206),(1673,1612356293946564646),(1674,193520556703773),(1675,15237474527328594223145),(1676,119989097627488584571437060),(1677,945879281988037223644999745556),(1678,119989023840511190087385094),(1679,17614319630945720442027993338986151940),(1680,17614319690372888063741565640026431525),(1681,123615875086332472095555588),(1682,186923755429973),(1683,1531279404482338836),(1684,103374078441400680801665031),(1685,56494339979131811446129343967487238150),(1686,1153061709319823535),(1687,262470492369558261266127536146),(1688,981897982156111924),(1689,227056332455986),(1690,10920792285145970581542),(1691,4685909891720541560854),(1692,14093884491595489198127),(1693,3800484176835083935785),(1694,7305658333200229924999),(1695,262474119626695511910847709250),(1696,1139536056761974812),(1697,208915598770227),(1698,1139542660945412124),(1699,631424986976067851716553605270),(1700,186922681647181),(1701,1139537156407820316),(1702,1477228511097069575),(1703,13208364209364596613161),(1704,1085497268072390852),(1705,4685936921012873895977),(1706,1860056473280430135),(1707,229254953082962),(1708,17614218290707897049534109230584750124),(1709,981897982156128310),(1710,1135026966690889852),(1711,1035947774888738918),(1712,9445881518900173889758),(1713,981897982156013608),(1714,140200551743650),(1715,67103426489689768914469006),(1716,614085362912249989045933015189),(1717,59243416400319521383055493),(1718,222108462784558),(1719,1540278906819895303),(1720,1603338098971279396),(1721,72544367756494956485935254),(1722,10805313564),(1723,631425893449103168899063758998),(1724,1153061708313116847),(1725,1153061707239112815),(1726,92369781587996),(1727,6494042131851214160008),(1728,69521647045748165431336988),(1729,4685936918815998386196),(1732,32039855016569794759639046),(1733,6896281735733863701920082846433286),(1734,14093884496544566591535),(1735,1878056575655624781),(1736,549700692219197857197966205078),(1737,16644235396),(1738,74357830281905344559440047),(1739,136354543026333),(1740,1117016417613070540),(1741,140204377366732),(1742,3791299564806799759290253260256839179396358150),(1743,8744211601235439427625),(1744,17614096576441723353639437664293937158),(1745,563012082606973010),(1746,4169419077552741957661),(1747,2150175607069896720337864199553028),(1748,202864056467488),(1749,9076843046387410321519),(1752,810730955048255540),(1753,123708883837075),(1754,810727104273874977),(1755,1384500),(1756,77078245480477032680243375),(1757,623994323909329235074583462020),(1758,486444291670581330),(1759,631425893744233058030371569766),(1760,631425893744246570469728886806),(1761,1139534414608760884),(1763,3984951637365402255380),(1764,34155954888309352870617108),(1765,1396207697397170198),(1766,6896281735733863701920085933441030),(1767,4169428084752600719442),(1768,4685981958111478079570),(1769,16913465397),(1771,3579091735399373602836),(1772,1148554810352263267),(1773,5192928283521914457929043303710929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749243,get4 s2749243 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749243 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b23bcc3350d9d 0x334c43f87790e72 0x302239cc513000a 0x26e2604c48d07d6) (w 0x14746048a410ef2 0x144c32785970e72 0x26f46ec88668a27 0x157c3948bc91246)) (q (w 0x177c5d28ba70a7e 0x1ce632783eb0c0e 0x27a42b581b304d1 0x2844543862d065e) (w 0x1c6c373893f12ba 0x26e616e848d0e4a 0x219c28e89bd949e 0xfac39c88730e1a))) (q (q (w 0x216452c88650976 0x2e92289c2a10a26 0x11bc3ff470d9b3e 0x16ba5e4c8eb0e73) (w 0x133c2c1850b0756 0x1c8c5e98c5d0a7e 0x1c8e18b819508c6 0x1c8a604c23308a5)) (q (w 0x35c3f884770bc2 0x147432783eb0f6a 0x21f416e8d3b11be 0x1ed406b870d1792) (w 0x294c6a5472387d6 0x35c32784410712 0x294e39183eb0f6a 0x294c28e846f1b01)))) (q (q (q (w 0x1ed406b82a10e46 0x3502391c51307d6 0x144c3918a53858a 0x147422083888e47) (w 0x2f2455288669793 0x193c289872310c6 0x13ac0bf84ec8a27 0x155c3278ac50ba2)) (q (w 0x9740ae47238a42 0x10043918512954b 0x33ec4de88568a27 0x20f41f588030c9e) (w 0x284442b49bd8542 0xcd46ab85270e52 0x14744de452787d6 0x95a4dec5271096))) (q (q (w 0x10540b983c1090a 0x355c380872906aa 0x211c5e4884b066a 0x193c1f58317137a) (w 0x26f43918848937b 0x293a289c4010a26 0x2f261f589bd938a 0xd54444832f0bd9)) (q (w 0x289c1e481b3036a 0x1dd43648b750aa6 0x34a45c786670cda 0x1e5c49f8a7d0b06) (w 0x293c231871b0e42 0x3642cb861308ee 0x1ed406b87fb01a6 0x240426786c107d6))))) (q (q (q (q (w 0xae416184e30e06 0x2f2418b875d143e 0x22740ca890b1156 0xfac3da80d70ff6) (w 0xe463b847a8bdb 0x135427584ed041e 0x79a23dc5570a2e 0xb542da829b04b2)) (q (w 0x18ac09583dd0ad6 0x4243ec87970c4e 0x5840b384770f7e 0x260c3fd88890f52) (w 0x2efc3bc8a11019e 0x182448f8669091a 0x26442e485d50bf6 0x23d42ab83eb158a))) (q (q (w 0x100422188e70bda 0x11ec48083350822 0x214c20085ed11ea 0x31da0f3c51310de) (w 0x135427584ed0072 0x11ee2ab84010a2e 0x52c0aa808104b9 0x25ac035836f0262)) (q (w 0x1f6408480950256 0x33c0b081670782 0x19a44c184bf0f2e 0x123441883eb08ee) (w 0x110c2318bbf0ff6 0x222419a84110802 0x248c49f873f0ef2 0x2efc3fd847b1202)))) (q (q (q (w 0x21bc42985ed11ea 0x79c322891f091a 0x146c1f5851311ce 0x302a0aac51310de) (w 0xb7429e41e78a2e 0x144e2c98a8c88f7 0x2cfa28dcacd183d 0x35b2284cb530a12)) (q (w 0x256c50e45938cda 0x16d616d81b514f2 0x9b41f5877d0b25 0x1aec53c45ed8b6a) (w 0x2e3c07e81b909b2 0x17b4245848703d2 0x34c06c861307d6 0x164a0f4c24f114e))) (q (q (w 0x229c06984d981b2 0x6e44d58c828bdb 0x17b62da85ed01fa 0x304a334c2a110f9) (w 0xdec402495b92d2 0x13ba4d5c7cb0b3e 0x2202508c02f005a 0x2b362b5856d1826)) (q (w 0x76c04680a105f5 0x2504330822b0dda 0x15d40da87270dc6 0x19b43338d6d0d12) (w 0x2ed2046c2dd049e 0x1afc26a85e1065e 0x1acc07e81b911be 0x28643e8847007a)))))) (q (q (q (q (q (w 0x32220edc27f0119 0x8ae57d87c10b86 0x11dc18284af1765 0x47c2c582c50ff2) (w 0x14641c48c13024e 0x25fc4aa4689905a 0x248c5d9c72915f7 0x246c34488ff1817)) (q (w 0x307e1f587b511e6 0x2e9257dcafb0f05 0x334e2d28c898a7e 0xfac3da88f915f6) (w 0x2b8a67dc3d1049e 0x10241878c290016 0x15ac3e5878312fe 0x146426a8c130542))) (q (q (w 0xfac20885e119f6 0xfac6e74cfb87a2 0x34a45d289049a53 0x33ec57d85a50a7e) (w 0x307e60f83d1049e 0xfac344870d11e5 0xb5466446899236 0xa8444346398c72)) (q (w 0x1cc4373863919f7 0x177c34488ff1246 0x71231cc3eb1236 0x78c10e806303fa) (w 0x2f24360878b14f2 0x23e4489819503d2 0xf4445380d301b2 0x1e1c66941e9849e)))) (q (q (q (w 0x7a40fec4bf0e8a 0x1a2627a824f07a2 0x15ac370c6e10f95 0x1a261e886891826) (w 0x24126a0c4af1abd 0x93c3448d2903fa 0x18e660f863907a2 0x1c345d2856311e5)) (q (w 0x177c60b82f11612 0x12141f5882d1236 0x5ac08f89688d13 0x1ffc6368c130542) (w 0x1f2a60fc4bb11f2 0x352e4fe856b15f6 0xfac20887b5183e 0x1a241e8892b090a))) (q (q (w 0x135c60f4d818bc2 0xf44495841103d2 0x307e6c084f50d12 0x23bc6c2c5631611) (w 0x78c0318ca7104e 0x9fc5278403174a 0x1e343c186c312fe 0x15ac2c68d878f96)) (q (w 0x34c4538c1f13fa 0x12141f585e11b02 0x93c1e884870916 0x36842044c1f8d12) (w 0x6ec49286b30d7e 0x360619a83eb04da 0x36046cfc2a11119 0x22cc48989051b43))))) (q (q (q (q (w 0x36b61e884870916 0x12146d685df1a95 0x1acc6e64d4b87a2 0x34c1f5826d124a) (w 0x24146d6cd9f114e 0x36be243848b1226 0x305c2b5823b1b0d 0x229c6d785df13fa)) (q (w 0x93c60f8d4b01a6 0x122c243868907a2 0x18e61f58639090a 0x1a263a0897f1a49) (w 0x11dc2c584631ac5 0x12fc34488491826 0x1a261e8892b0fc6 0xfac3448dcf1095))) (q (q (w 0x162c293884a8d13 0x118c2b18d631092 0x8ec5848bc3174a 0x1a2424289fd182e) (w 0xf442ef892b0fc6 0x18e4401885110ae 0x18e62208c6c8a4f 0x1a261f587b511f2)) (q (w 0x1a2439cc0d70e71 0x1fca344c52711d6 0x1ed4529492b858a 0x118c62e4a5387d6) (w 0x162c23b846f183f 0x349628c84d517b6 0x11046a5c2c50fe1 0x294e5298c6d1a4a)))) (q (q (q (w 0x11bc1f5870d11b9 0x361c38687f29b0f 0x1fc26c3c0d707d6 0x361c6368d250882) (w 0x1a242938a5301ae 0x23e43d5871c8d13 0x294e07d85928e3b 0x367c48988b302f9)) (q (w 0x1a24482871d09ae 0x1c7629388eb0e72 0x5f42b182e710f9 0x10542428c17174a) (w 0x238446f83351766 0x1ed446e8897103a 0x144a0bec46f07d6 0xb143fa42e7950a))) (q (q (w 0x1ce61f58c0b0a27 0x33245d9c2c50fcd 0x1c9437382a10a26 0x121460b82d512aa) (w 0x19a20bec17d0e72 0x88239cc2d51992 0x2a1460f4d25994e 0x1cc437384770e72)) (q (w 0x361446e47398bbe 0x321c2c8870d174a 0x1ce4491848513fa 0x181c1f5881d11be) (w 0x27f2386c46f0bbe 0x110425489d31bb6 0x5f406b870d0fe2 0x1a2438e86070bbe))))))) (q (q (q (q (q (q (w 0xb143f1417d8a4e 0x149c423846f0d13 0x26d4479417d82fa 0x256a293c3eb0f6a) (w 0x31b4150811f024e 0x1c7630f84110e1b 0x360c47f45278a4e 0x1f7a293c527136a)) (q (w 0x2a444a386df072e 0xcbc02e80fb0e4e 0x1434285882f0366 0x21f413680a112d2) (w 0x1354150811f024e 0x13d42f08c6d0a32 0x225c30f83eb0822 0x26aa050c8dd11c2))) (q (q (w 0x93c39087870586 0x237c66786688e73 0x225c47080a1105f 0x1ed40be852711ca) (w 0xcac61440a187d6 0x2824a3c00b0a4f 0x18e449549ab88de 0x2841f587b51356)) (q (w 0x2b9444288fa9357 0x3282299c5310a66 0x221c491826d0376 0x2cbc39c488591fe) (w 0x25741d185130ada 0xfac3da86130e36 0x11bc3958955114e 0x2860be80a11356)))) (q (q (q (w 0xb0c52d83971a89 0x1efc3ae84e10b76 0x23cc0ca83171792 0x241c472848d0e3a) (w 0x14f238ec4f501ae 0x100c4988c9904da 0x1cfc19b897f127e 0xfac29c896d0e82)) (q (w 0x23bc29ec48d114e 0x17b43344739930e 0x1ce447088dd12db 0xedc604471d8e3a) (w 0x142c02e8a91039e 0x47c09389690a1a 0x31b428c84d50542 0x1c742f0861f0822))) (q (q (w 0x221238ec17d0142 0xfac472848d0542 0x93c299853c8e73 0x25a63598d24910b) (w 0xa8443e826d0c4a 0xb9424984911357 0x14cc44288df066a 0xfac38e8739049e)) (q (w 0x28445380d302fa 0x221623787f88e3b 0x17b43f34c0981ae 0x302423787f70fe6) (w 0x5f422082a118da 0x17b638e80a101ae 0x1894249849112d1 0x1f9c19a82e504da))))) (q (q (q (q (w 0x93c299846f0fea 0x1c742f682a1110a 0x28406b80d3114e 0x2122050c17d07d6) (w 0x26d442345338e1a 0x1a8c42445ed90a2 0x11041508c6d107a 0x20fc27a85ed0976)) (q (w 0x17b60be80a110a2 0xea466782a11079 0xfac2f6884b066a 0x284428883f109a) (w 0x261c29943a982fa 0x214430f8411108e 0x14ce06b87e308de 0x212c6e8846f108d))) (q (q (w 0xea406b87e30a66 0xfac0be80a110a2 0x1e0c4bf88228143 0xfac609856b0f96) (w 0x1944475861314ea 0x121c6d0417d8c86 0x5f44828d290916 0x22cc1f587b511f2)) (q (w 0x184c53a83d11226 0x5f6321865111d6 0x34bc1d4c063142d 0x12fc2458487194e) (w 0x25fc4fa87470806 0xfac3c187850f16 0x7a2299c0d307a2 0x36b20f4c4f51826)))) (q (q (q (w 0x2414694856f090e 0x14cc655856b03d2 0x244c12783d102fa 0x184c53a88eb1166) (w 0x34da0bec6430ca2 0x256c44381e981f2 0x2394208816b0542 0xe644fb8b588a67)) (q (w 0xb0c3158a5b05ee 0x1efc3ae84e10b76 0x23cc0ca83171792 0x1fe439c84f50a66) (w 0x241c472848d177e 0x2840be86430ca2 0x14ce3688d6c8733 0x102403088950e49))) (q (q (w 0x204187818d016e 0x13b45e8820f02ea 0xf0429f87d1181a 0x2bec3e5859f187e) (w 0x135428c824f07d6 0x1ed44da88dd1a96 0x15f40ee45ed87d6 0x1cc439486c312fe)) (q (w 0x36440d58a808afb 0x4c4119836f05e6 0x5046ba899f08a6 0xedc1d9805d103a) (w 0x106407c8d4b0c4b 0x17454881b30afa 0x15ac285850d065e 0x178428c84d50bda)))))) (q (q (q (q (q (w 0x237412786430822 0x1ed4328817d136a 0x225c470882f07d6 0x19441f587b5136a) (w 0x2694572457d82fa 0x93c246853d16a6 0x14f4470896c8a7b 0x15cc56545ed8ca2)) (q (w 0x2f421e2c3c50746 0xf2c29f88050402 0x1a8e12787cb0b3e 0x24c4316833708f5) (w 0x1e0449f895d082a 0x229c30983eb0d46 0x329a23dc24f078a 0x1b0c11081e100c6))) (q (q (w 0x6cc20a8731127e 0x15ac285850d065e 0x229c06983eb08f6 0x88626a824f078a) (w 0xcbc1a988931475 0x27bc3c384150f96 0x1f043dd87bd0d86 0x189223dc24f165e)) (q (w 0x1b9c393887d0212 0x6cc20a8a910e62 0x142c286832f00ba 0x1354110847b0ad6) (w 0xb9446f85e10a32 0x1fc447083eb0822 0x88629e88dd01ae 0x1b0c45383eb1641)))) (q (q (q (w 0x11ee3c0893f0f1a 0x1c362098c830cd1 0x1c3438ec3cb06a9 0x1b9c4fa847b0622) (w 0x1354351878d0f0a 0x238445386130a32 0x124412783c511ba 0x15f429e85ed0442)) (q (w 0x5f432886430732 0xcd44d5447b8142 0x238445380d307d6 0x424544887c8d47) (w 0x6cc548862501f2 0x142c286832f00ba 0x146426a847b0ad6 0x124435188df0bc2))) (q (q (w 0x17b446e83c50442 0x15f406b853d0fe2 0x10440be8399049e 0x284321865107d6) (w 0x20f40f4895a82fb 0x215c2088d7d0542 0x3744424884b108e 0x215c4238bbf130e)) (q (w 0x1944321817d10a2 0x3402050c3eb0142 0x5f639087871912 0xbea0f4c4d712cd) (w 0xc1416a87e502ca 0x1bdc0fe8485182e 0x1f2c08f81270f1a 0x201c6368c130ad6))))) (q (q (q (q (w 0x219a0fec643049e 0x272c6a742219b9e 0xbbc3e588590f02 0x12144fe8c170ad6) (w 0x177c43387a10442 0x370a110c3d110e6 0x12a44e989fd075e 0xc1622085df0c86)) (q (w 0x21921ccc63910c9 0x21cc0be81fd149e 0xfac436822107a2 0x5f4182886282fb) (w 0x554050883b10e6 0x275416e89e482fb 0x261c4328c130ad6 0x12ec547848d049e))) (q (q (w 0x21da0fec3eb10da 0x960128221948e 0xf6c6e143058042 0x5ec2358951099a) (w 0x29f44d087c70882 0x194418b81e90e42 0x218c328886d0732 0x7a6050883b03fa)) (q (w 0x194412b846b12a1 0x184144447b82e6 0xa2606780f90256 0x370c47883db0f8d) (w 0xf04144846f0fca 0x21a4220817308f6 0x7f4431886d10b6 0x218c32881e90732)))) (q (q (q (w 0x7a6050883b03fa 0xf046a789a70f95 0x1e84150847b10b2 0x218c0f487a510ce) (w 0x21b441d817d03fa 0x292a050c1550142 0x11dc3cb8d9b0b16 0x33da0bec60708c6)) (q (w 0x35cc52541e98ade 0x9920fec2ef0212 0x5f4154426584fe 0x21bc16287fb123e) (w 0x5ac0fe417d8142 0x122c2438d811112 0x242c1e88d29090a 0x247c30389171156))) (q (q (w 0x227416287fb1202 0x5540be82c50ff6 0x7f6050886f10a6 0x21c109808519e9) (w 0x7f44da889c810f 0xb143fd8155122e 0xffa0fec0a110de 0x782065c0cb08aa)) (q (w 0x2adc473428980c6 0x15c46b6846f0cda 0x6f435c89cb09fe 0x5f4480833504ca) (w 0x214c12788ab1216 0x34c06c8155122e 0xb0c0fe80d70ff6 0x5f6050886f0572)))))))) (q (q (q (q (q (q (q (w 0x2272132c06b1159 0x1fec42989170a7a 0x3f435e439981ae 0x5541cc817c87ff) (w 0xe66050886f03fa 0x27404c823d0d61 0x27625588368133 0x217211ec647160d)) (q (w 0x12d428744558606 0x36e45380da8a1f 0x26ba2bec8a71939 0x162c4b245ed8b9e) (w 0x18e62978ccc8c4b 0x32b2351c52f11f9 0x14c40f446b181fa 0x26611a809883d3))) (q (q (w 0x1b6a170c2e117c1 0xcdc35b46bd832a 0x1b6e1b88d688d6f 0x296a386c4a91aed) (w 0xbfc1be473996a6 0x1ed659f8b1a86fb 0x17b217fc2ff0fbd 0xc0435b41898312)) (q (w 0x1ade07686da8bdb 0x2821becae506f9 0xba45c940a1854a 0x1f7e13d89e48db7) (w 0x1a861f586a112a5 0x1b12411c4a903d9 0x82c24584870792 0x37244b989251b8e)))) (q (q (q (w 0xfac4a984d11832 0x15b41158bf6905f 0x20de3bc88dc8457 0x21761e5806518bd) (w 0x2216472877911fd 0x33744df81b51a3d 0x16fc2dd860313d2 0x170c0ec89e88c07)) (q (w 0xd9c1bd8dc709c6 0x29fc1aa80650ce2 0x29f439286e7062e 0x224e4a987210eb6) (w 0x28244ac1bb0d41 0x175414d4897854e 0x12746cc489d8b92 0x242c01b81fc9167))) (q (q (w 0x23c614e81fd912e 0xda47ec8971112 0x2bb46c849259216 0x180c4c9425d84ba) (w 0x256e373895d0eb6 0x13544dc8a8309d5 0x256c390496587d6 0xc5c4a987250e36)) (q (w 0x155c28b896492b7 0x1de4480895b11ea 0x242c1f582a310a6 0x3ec24681fd1156) (w 0x239c48f8d3701fa 0x245a4adc8fd112e 0x247c473895b136a 0xe2c195495b912e))))) (q (q (q (q (w 0x13540f384eb035a 0x1c6a4b2c5570a2e 0x1f624b3c7251682 0xf961e083e51376) (w 0x116c45986b70f2d 0x1dcc2a98377050a 0x33740c681910cda 0x9ac2e184e11b8e)) (q (w 0x1c843ad88ab0c26 0x1ade0b9831712a6 0x331c271837f0aa5 0x198c03281970056) (w 0xa3a1bfc6c30df2 0xcc42bd82250d6e 0x256c0fe8a310c5e 0x1ddc485860312ba))) (q (q (w 0x1c6c49f8d6f06fe 0x247c16e86e7162a 0x1c94390875b11fa 0x22ac18b83eb12a6) (w 0xa421bfc613112e 0x124444984130d6e 0x22ac485837f0926 0x1c943738b1503fa)) (q (w 0x24fc6b7891f05ba 0xfac4a988fd0e36 0x23f444a889712b6 0x15ee01b885286ff) (w 0xdfe44b890b06fe 0xcd40dd8967080d 0xa8c4b288531202 0xfac200837f11ea)))) (q (q (q (w 0x247c47e82dd03fa 0x13f2151c897122e 0x34d4518437f9736 0x1b0c17f89ef0516) (w 0x264c3e087b90f76 0x3ec1f58d890c02 0xa2e16e87eb01fa 0x199c17fc06504f9)) (q (w 0x2dfc36486038796 0x15d423787fb0592 0x264c3168b550c02 0xa2c204871b12ba) (w 0xfac3f580fb01fa 0xf1416e88ab1216 0x23f44ad82a3049e 0xd9a145c897123e))) (q (q (w 0x1c843388a7d0e3a 0x362453f840900ca 0xfac07d80fd0826 0x70e0e186de8c5f) (w 0x2cf217fc3cb05fd 0x1fec16486c90c06 0x6e40da8d8908de 0x2c54148829504de)) (q (w 0xa2c248862f0386 0xb74455890b07d6 0x93c1e288fd12b6 0x70e44b891f0546) (w 0x6ec248862f052d 0xfac0e1833505ca 0x23f416e88ab1216 0x247c151824f078a)))))) (q (q (q (q (q (w 0x21741ad41c3912e 0x70c2bd428b86aa 0x1c4a0e1c8971216 0x19143038d2d0db6) (w 0xa5c6058900852f 0x225c0e1883107d6 0x1a8456288f48547 0x121462089010376)) (q (w 0x222432286070546 0x225c0e189170aba 0xa8c49288528547 0xe444c842a3912e) (w 0x15ee677857e8abb 0x83416b82db0662 0x248c5188cab1a02 0x1bdc49f878705f6))) (q (q (w 0x130c3a5873f0e8a 0x180e1e8824f07d6 0x20c0558d9b133d 0x1c4456895f0262) (w 0x1f64076812b00d6 0x5840b281670ff6 0x3624502828a8157 0x180c209848b090e)) (q (w 0x12ec1e884430156 0x22ac48584010822 0x3f407d80f90c3e 0x11ac66a8dbe8c5f) (w 0x1c3447a86a188b6 0x222431788e70952 0x225c41880f911e2 0xa8c2cb81c303fa)))) (q (q (q (w 0xfac4f584168d6f 0xb6c1d346db87a2 0x10141be820d05ae 0x1bdc4bf878705f6) (w 0x29ac3a587410e8a 0x20bc47a437d898a 0x17941428901035a 0x2bc1d786410b9e)) (q (w 0x2e140a5809502a2 0x364c076807100fa 0x59c05587fb0fb2 0x121c1be816102ca) (w 0x110c36d84850916 0x184c20884bb07a2 0x7f4455890b0802 0xa8c12781c30c0e))) (q (q (w 0x23f444b88530d6e 0x3c40d6828486fb 0x208c38685cf1b26 0x101632388311b82) (w 0x214c35b837d11ce 0x165c0e181fd112e 0x225c48580370546 0x7f609a81588387)) (q (w 0x1ae44ae86d51a35 0xdf60ca82a38d76 0x1d2c53586c30f1d 0x1a646b646b78d5a) (w 0x19e234cc5b514f2 0x51417d46f98376 0x55429e8916828b 0x14f642981c310de))))) (q (q (q (q (w 0x2f4c38d85bb1aa9 0x15f40cb8317149e 0x242c0e183eb146e 0x1fac07e827b1156) (w 0xa74444848d05ba 0x239c429891f0a7a 0x512389c0a111ea 0x1d2c37b82bb16ea)) (q (w 0x1c7606a8c370cda 0x145c26a8c7709d5 0x10042ab87791202 0x1c742be801f0ff6) (w 0x9ec48588ab0176 0xb743f581c301fa 0x1dde14e848d1112 0x1ddc48b824f0049))) (q (q (w 0x1c742be80270042 0x1fac05d80fd0e26 0x9ec14e888905ba 0x239c48f848d0a7a) (w 0x28448588ab10a6 0xa940be40258386 0x78a29ec0250c3e 0x366c6bc42218442)) (q (w 0x161c389c83113a2 0x19145bb8477170a 0x1b2a38ec61f02fa 0xf5e0b383d7130a) (w 0x54422180ab1465 0xf5c3ec80810296 0x162c4e8864105aa 0x181c20085e51486)))) (q (q (q (w 0x2e1425b816b1062 0x12dc1788db88157 0x1dde66a89008d97 0x104447a83eb0156) (w 0x70c067861f02fa 0x214c012871d122e 0xa5c3bb40ab8a7a 0xfac51942979062)) (q (w 0x1bdc1e381448e3b 0x3294260874b0592 0x1e3e0b286670cda 0x59414b871d122d) (w 0x9447a80ab0ff6 0x2b12055c53d10a6 0x4aa14bc6070c8a 0x99c0a8871d80e2))) (q (q (w 0x8640a586410656 0x6a4043858b09e2 0x27445c284770c36 0x1b6c24281ed1486) (w 0x10440b584430c5e 0x245c41886070802 0x33c14e8889052e 0x5f429e88530386)) (q (w 0x135401285e50c3e 0x9c406d40878156 0x19e435f806300ca 0x70c1f583350c5e) (w 0x21c48081bb04f6 0x245c14e88890282 0x5f442980ab052e 0x21e29e80250c3e))))))) (q (q (q (q (q (q (w 0x1bdc32082d50289 0x2fec242874b0ad6 0x17941e88603098a 0x242c303861f0386) (w 0x1ada0f6c165049e 0x1e3c3368b2b079a 0x59406880d5049e 0xcf42e18aae84cf)) (q (w 0x6ec13380fd0d66 0x21c3fd81ed1202 0xa5c48b829d1112 0x22ac42980ab09ae) (w 0x5f413d853d1216 0x9430f81c307d6 0x21c15288e6810f 0x96012861f02fa))) (q (q (w 0x135428c858b17b5 0x5146ab86ee810f 0x5f66c4828a8157 0x1faa0f6c1bb15d5) (w 0xa1c00283eb1b3a 0xcf606b87e684cf 0x148c439453d90b2 0x180e06b87f48a47)) (q (w 0x1a82317c46f0049 0x23d442980250952 0x93405146a18142 0x2543ec806702c6) (w 0x131c2c183bf0116 0x1a2c3fd832f0d02 0xfac6ab870107ca 0x9447a831710a6)))) (q (q (q (w 0x28e05081c30c5e 0x327c0b1c22f05e5 0x19c3ec8681012a 0x28c518835b090a) (w 0x1c043948129023e 0x214c35083eb1aae 0x5cc14e88f5062e 0x1ddc0508399004a)) (q (w 0x28e05088f510a6 0x11ac34088b31555 0x28401280a302e6 0xfac16e80aa8147) (w 0x8be14e88888157 0x1fec1cc88f50156 0x93c48f81c30c5e 0x245c055c0a110a6))) (q (q (w 0x28e05086a10146 0x194c48b86470155 0x28e05080250146 0x1cb437387671471) (w 0x367449140ab8e62 0x1b7435889670156 0xa7444482dd0376 0x1fec19a8991123e)) (q (w 0x155c4b2846f1202 0x70c1f5840102aa 0x28c42988ab1216 0x10120aac0a1004a) (w 0x20c4012870d01f2 0x34aa051c0a30142 0x104c0be43e58c02 0x99c1f2862b0922))))) (q (q (q (q (w 0x25744bf89f51ade 0x1bb437786f1127e 0xa7444482dd028a 0x11bc3fd80d1028b) (w 0xe64051891f078a 0xfac0aa8917049e 0x22ac48580250386 0x1b8a051c0a110a6)) (q (w 0x344c4a441558f0e 0xfac1e2814482fb 0x191c48f88ab1216 0x194c48b8853049e) (w 0x3441cc80250146 0x70c050862f0ff6 0x15e45018bd4804b 0x193c63440a185ba))) (q (q (w 0x5162ef89788147 0x225c48580370049 0xde1c1832a804b 0x2a8a0e1c1071b61) (w 0x1040e2426787f2 0x71653484c28083 0x19b41ccc2b916e9 0x53c0f280ae87cb)) (q (w 0x2540ae414f826a 0x2302202c4a703cb 0x2d2263c45b08d6 0x11c43cb462f875a) (w 0x89c053468188be 0x117c238899a844f 0x119c23787ec8d17 0x1f40b7814e8d43)))) (q (q (q (w 0xaec16486cc829f 0x1b6e1e88d008d6f 0xdd400b801b060d 0x1052386c3270642) (w 0x2d9a180c3010606 0x106c4c587a30742 0x105c11489368607 0x78a181c3031316)) (q (w 0x27fc4ed441584fe 0x123416e8c831856 0x24fc4ae83028eef 0x105636184148607) (w 0x162c3c7c4b71859 0x208e2388d308fd7 0xfc420b482f88be 0x1a4406e485d8922))) (q (q (w 0x337a06ec8a70cbe 0x11c33c465f87e6 0xcde19b80630836 0x37407f83f3082d) (w 0x3fe013830481bb 0xf1407e80bb03b5 0x229c127877701fe 0xb8c0da8a1c8177)) (q (w 0x93c12987c483b7 0xc16031866c85c7 0x2c9a20dc091015d 0xe9c5b9467981fa) (w 0xb1423a87f08d23 0x5a2449c46710c6 0xb1435046a78d4e 0x94449885f1172)))))) (q (q (q (q (q (w 0x224e07287508d43 0x1a040ff82e918a9 0x11c45bb8d9b0b12 0xfdc2ee48959062) (w 0x1a2e162868a912f 0x1e3a459c47518aa 0xbbc13c48f18b0e 0x177445982e985d2)) (q (w 0xc342ef83750616 0x6c3038011002e 0x22ce238845f11e2 0x17e247ecad10c09) (w 0x108454c492597c6 0x17041bf495b95ea 0x14421bfc6bf0526 0x126c62046bf9b96))) (q (q (w 0x257e0dd8af48937 0x1b1a4b2c4b70b11 0xb546bd46c787d2 0x277c3f5852892d3) (w 0x33223f5c5df054e 0x15ac16a8d4f1736 0x1b0c0dd820492db 0x25ce49c8b56840b)) (q (w 0x259662a896519c9 0x25e616284750fe9 0xbea4c2c4b71a81 0x268616d898b8482) (w 0x1ac3c849a78d6e 0x19c53249ab80e2 0xd7c10381e2935f 0x19b40cb806509c6)))) (q (q (q (w 0x26d636883131a9a 0x262a4dcc4d11695 0x19c4fc498b85be 0x96612c81fe93d7) (w 0xb9641585bd05c9 0x21da363c0f90d8d 0x348a415c0650636 0x130a180c3010cbe)) (q (w 0x135429649fd8786 0x14fc0c684f109e6 0x26ec2d281e3061e 0x224a128c25100ce) (w 0x3ec68c489381e6 0xcbc20986be9377 0x27fe2dd89d68d7f 0x2d441aa837b0d89))) (q (q (w 0x24b414684fe9407 0x65c015428d9396 0x24b621f81448057 0x23d4480860510dd) (w 0x181447c4a0590a6 0x181441b4a33920a 0x144e3448a330a26 0x20ec302c77910e5)) (q (w 0x144c41bc86710c6 0x144e502892d08ea 0x1de448f860711f9 0x23d4429890110de) (w 0x172430e492d91ce 0x144c29f892d13be 0x1b0c53c89168a27 0x6ec48f876b0c8a))))) (q (q (q (q (w 0x2404437877912be 0x24b647388f510a6 0x2144502c2e510ad 0x1044423884b1542) (w 0x257c2108a789467 0x10860dd88f914ea 0x221446e8cd114f1 0x10860dd84210ef2)) (q (w 0x78c046c0650119 0x3f407d83c5110b 0x1ddc05d824f0546 0x23fc246819505ba) (w 0x237c47d88ed120a 0x218a151c8a70842 0x28cc15188670c0a 0x144c49686430c9e))) (q (q (w 0x24a443742a38c26 0x144e23a8bb28843 0x1084150860590b2 0x193c45942a38546) (w 0x22cc4788d309167 0x14ac294845f08e2 0x11d434448b38546 0x19b40b289a68d13)) (q (w 0x1dac03287ff0dee 0x3ec4af895b08ea 0xdfc47c891301fa 0x229c19a81bb0ef2) (w 0x257a494c97904da 0x237447581bb0392 0x20dc344892911be 0x14ac15086051166)))) (q (q (q (w 0x123417241c98546 0x72623381c88547 0xb9648f86cf045d 0x25d419a88e7112a) (w 0x14ae0e482a50392 0x1b9c4d388410cd9 0x1dac03280630dee 0x22240dd895f1712)) (q (w 0xcd41278165053a 0x214c47a890b1156 0x239c23a87fb122e 0x1b3e15281c88c0b) (w 0x14ae0e4852b0c0a 0x191447382e510a5 0x14ac19a81c90c9e 0xd5426d8d0085cb))) (q (q (w 0x1b0c522878103ba 0x257c3b587691396 0x222412783350376 0x214c48b83d1053a) (w 0xb940e488e711ea 0x2d820e4c1c9054a 0x1b3c48042e58786 0x130a0e4c4670392)) (q (w 0x249a26dc0670d5e 0x22a44da452b82ca 0x25744fa80fb134e 0x253437b86c31272) (w 0x1d2c3a0873f0e86 0xb7434084c1072e 0x59448588ab0c26 0x8bc24684750ff6))))))))) (q (q (q (q (q (q (q (q (w 0x214c47a8895123e 0x4b438544218842 0x199c31186a307e6 0xbec19b882b1a02) (w 0x24fc4fa87870d92 0x15d416482bb0dee 0x1d2c39f87430e8a 0xf440b284c3038a)) (q (w 0x4b612783c5091a 0x23d448588ab124e 0x12140e24337922e 0x181c66d88990ad6) (w 0xb5455443f38bca 0xfce29583f30c0b 0x93c1f98337123d 0x724210891707a2))) (q (q (w 0x15fa19bc85311ce 0xe9c3bf8681072e 0x1f2c16482bb0452 0x1d1437b878705f6) (w 0x1314127890b0e96 0x1fec1e884f502ca 0x8a642988e708ea 0x245c114861f0cb5)) (q (w 0x136a114c3370392 0xfce0b3824d07a6 0xb6402082c31a0d 0x65417d81e3144e) (w 0x10637b898b0d86 0xbd454380dd18e9 0x1d2c33e848d058a 0x19439f895d127e)))) (q (q (q (w 0x180439c40dd80c6 0x2a6418983310bda 0x91c06e8b7b13f6 0x1bdc246898b0082) (w 0x1cfc4ae874b0d86 0x2d8206ec48d0986 0x91c16cc7390c02 0x1bdc020895d1316)) (q (w 0xf24260874b0e7e 0xa1c01280dd0786 0x13d4455890b0b2e 0xaa447a848d0a56) (w 0x10642981c904f6 0x1bdc4ae898b05b1 0x1cfc189833101bb 0x130c5bd89fb0e96))) (q (q (w 0x37439f42d9891a 0x262c35b40dd8e96 0xc0c180822e8843 0xd9c21086ed127e) (w 0xf2406e8b170da2 0x65c0c882d90786 0x23d44298165091a 0xb92180c8ab1216)) (q (w 0x33a42618b170482 0x28243a381e3198e 0x1bb437886f512ba 0x1b4421042e582ca) (w 0xf0c1e480dd162e 0xb240b2848d05b2 0x242c455830105ca 0x376246885311ea))))) (q (q (q (q (w 0x8be48f82dd045d 0x1b2432f89bb1855 0xb24210866d0576 0xb660b2848d1316) (w 0xb6437a87470981 0x194031829d1112 0x242c45584f501ba 0x59448f848d10a6)) (q (w 0x21bc0e484750ff6 0x165c322891f0082 0x10647383370452 0x1784327851d13bd) (w 0x34c206ec1c90082 0x117c23887eb0d16 0x10406e82a508ea 0x8a623a87fe8393))) (q (q (w 0xa940e48873058a 0x3ec44241c98082 0x1ddc05d837d01fa 0x229c3f383c505ba) (w 0x12340ca8509049e 0x654284812d0177 0x1f9216cc8a7091a 0xb6443482e5825a)) (q (w 0x24ac43242d9914e 0x1cac43642d985b2 0x1a2441d42d985b2 0x11d415082d90603) (w 0xa940e4804101ba 0xb1443141c98082 0xb6623a87f1054a 0x1020e4c0410392)))) (q (q (q (w 0xb7441e430385b2 0x2b64655433790ae 0x1c043c18a2706aa 0x21ca1bec3d10d76) (w 0x2ea210c7ff058a 0x654284812d0542 0x1cac495848d114e 0x21a4172886c8177)) (q (w 0x11d421080bb10ca 0xcda05dc8a70c86 0x11d43f1412d8542 0xa9405d830085cb) (w 0x1040e480dd0606 0xc5c5d7404188ce 0x37622784788177 0x2dc0a583850996))) (q (q (w 0xc0628e8bca8393 0xc5c39a85c5137d 0xa844414303832a 0x160c57e44219216) (w 0x1f941668870889f 0x6d467f44cb854a 0x2462284c28f09b7 0x132a295c8e90caa)) (q (w 0x133c276457f8f2a 0x1d9c0ee84fb031a 0x97c0ff45ed8cc2 0x2540ab8c9f0562) (w 0x5ec1ec8997080a 0x142c02e81ce8563 0x173c15b44058a1a 0xc644db42b78b92)))))) (q (q (q (q (q (w 0x191c40446238326 0x217c01288608d13 0x1abe49c8b508d17 0x3212367c31716a1) (w 0x94460470b8bde 0x175c28a473596f2 0xaaa39cc5eb084a 0x5c1a642ab8bce)) (q (w 0x15cc31647eb8756 0x16a41f34809891e 0x20de320863b075e 0x221616582bd1679) (w 0x178426a85190a15 0x1d940eb84de912b 0x115c3dc87bb1272 0x15042688d050ada))) (q (q (w 0x2dbc02e8cbc83af 0xc24185842488af 0x249e32a8c689167 0x1d34162846f0039) (w 0x9443c4929858e 0xf54128492d90f6 0xe9c3ba855484a3 0x253628c84ee8aab)) (q (w 0x1c3a4bac9f514dd 0xe8c20b87a307e2 0x251439f8547127e 0xe8e1e885fd0a72) (w 0x24821f8cc011955 0x17044a947a38e2a 0x12ac69849b58606 0x148410a49bf8962)))) (q (q (q (w 0xdd622e8374842b 0x42c6168bdf084d 0x5421c8145096a 0x28ce163883493f7) (w 0x64152879113f6 0x1e424fdc015001e 0x5451bc2a5058e 0x1dba51cc019001e)) (q (w 0x3c00c8a478542 0xa9c4014a4b802a 0x150c26d82be94b7 0x138c07f80d30b76) (w 0x1b5449c8c75143e 0x11d440a831706fa 0x35b415c881d0fc2 0x24a441282c3058a))) (q (q (w 0x62c0ca85b519ae 0xb742f18827101e 0x292c152879104da 0xa9c375882d049e) (w 0xafe00c8015001e 0x7e40c380691475 0x33240aa87ca80d3 0xf44034877b0ada)) (q (w 0xb7400a800f0032 0x13fa034c82d1072 0x1d9c3c381e10eb2 0x6ec66486e30cc2) (w 0x1944636877b0ada 0xafc4108069103a 0xb7421c882d049e 0x292c15287911072))))) (q (q (q (q (w 0x5400782a70dd6 0x34ec39e40698032 0x2d7c05185210ef6 0x1e4415386eb00d2) (w 0xb7451c8835054a 0x10e44fd88391496 0x1a600a800f0032 0xafe6648b9b12bd)) (q (w 0x543c880251465 0x28ca271c019001e 0xa9c27187490082 0x1e4426b80691032) (w 0x640078015054a 0x155c51944e39062 0x138c410852109da 0xa943c8818b030a))) (q (q (w 0x6400780151062 0x138e1538830830b 0x1b9c3b387c102f9 0x1bac0dd8cc90dc6) (w 0x15b452582dd09c6 0x3c00a82a50f22 0x20c40c2882d0032 0x1d662428ac089c7)) (q (w 0x15ac1638835185a 0x1d9c3d4833509fe 0x206466486e30dca 0x1e44271874f00d2) (w 0x640dd8831054a 0xb9a3f0c015001e 0xdfa173c5df0c86 0xb3c0c986c91376)))) (q (q (q (w 0x209c40786b903ba 0xb5c16d81bb04da 0x1d6431e42cf866a 0x24fc4e584ff0ad6) (w 0x18e42164759866a 0x20741e88923090e 0x192c2b785bb0b82 0x272c3ac84ff09fa)) (q (w 0x20d419a82cf127e 0xb5416d82d705ce 0x7e40dd824f0fc2 0x13d40c2882d101e) (w 0x138c3a780691032 0x6441882a50f22 0x20c452d8015001e 0x3c00a8831148e))) (q (q (w 0x5428f42cf8032 0x32da271c18b030e 0x10428c8a3b028a 0x20d40128749087e) (w 0x20942f084e3058e 0xa943c88185059e 0x61c41880691032 0x3c00c81f90316)) (q (w 0x155c0f34015802a 0x616236837480d3 0x11520c3c70d0659 0x1284155418b80c6) (w 0xe74199835483f3 0xb3e2b084f08557 0x9b406980d90011 0xedc1de8cae8013))))))) (q (q (q (q (q (q (w 0x2bca196c15d0bce 0x34c68e437587de 0x8e41db8156873b 0xeac1a64239884e) (w 0x13fe6d48caa89c7 0x147e1e880bb1875 0x24d231ccbb9097d 0x2af23acc3110a8e)) (q (w 0x146451d850d18de 0x45c12e47e18bc2 0x10dc08589c884bb 0x10ac21c88ac901f) (w 0x205600a830b0612 0x277440a85e31159 0x12d421748158822 0x207625a8c2c9033))) (q (q (w 0x190c58c48218ad6 0x142c11b8594904b 0x10c420742378a22 0x209e040814a8863) (w 0x3ec6c487050515 0x1d32382c3eb01fa 0x20545bc8025146e 0x541b5836f06e6)) (q (w 0x20d6163874c905b 0x119c00e82d10e99 0x1d24152879108d2 0x10441a401d905a) (w 0x1dec2f082370a32 0xc342cb874f0546 0x1d2415287910612 0x20545bc82a7105a)))) (q (q (q (w 0xdac1b7801d18ba 0x238a00ec01506e6 0xa8413c477b887e 0x146417482e703f6) (w 0x1043038c290bba 0x742ef8a370e9a 0xa944168749054e 0xc2c183830d0b2e)) (q (w 0xdac1b7881516f2 0x76456801506e6 0x225a173c49918e1 0x284c66c42e98c1a) (w 0x1b323a4c3eb0806 0x36f2416cd0b1a72 0xbea41ac5bd0b76 0x185a41ccb75078e))) (q (q (w 0x34045eb4835906a 0x1aa45a2819d03b2 0x26b430a85fd0efe 0x1c0f883a70cd6) (w 0x103a003c2ad0006 0x25f20cecc6109ce 0x113a0f8c97f1272 0x93c65544e78682)) (q (w 0x6ec26886188c2b 0x1416282891e8eff 0x2b244bc1bb1525 0x2482471c0b70762) (w 0x8a616382c50452 0x32ea494c24f03b9 0x18945da870d10ea 0x49626a812515b6))))) (q (q (q (q (w 0x13fa49ac2c50ffd 0xcd41bf497d849e 0xf0c54e49c98376 0xfd421849dd8916) (w 0xe401a843093f7 0x8a4282443187ea 0xecc38645059192 0xfd45b6842b0896)) (q (w 0xee42124a138bd6 0x109a519c5eb0a16 0x12fa1dcc3b50772 0x2ed251bc35516c6) (w 0x1184008405980b2 0xd0452b4a3988e6 0x3140a54a478bd6 0xfe40744a4b8182))) (q (q (w 0x126624c889a81d3 0x24924a6c4d51299 0x35aa492c5210c9e 0x71c44a4a57864e) (w 0x6ba0e3c4d518a2 0x19345a748959266 0x262c5ce86cc9267 0x2996082842a94b7)) (q (w 0x11fe1b4837108fd 0x112c1d683851a61 0x29d6150885894d3 0x34c4438845d0f6d) (w 0x29fe1ef83d91b86 0x21c44a8846d0f6d 0x5cc53f847b04ae 0x21c423487b688f7)))) (q (q (q (w 0x2ad43e34a7f88ce 0x34c412b83db14b2 0x5cc236845d12a2 0x217c4bb847b10da) (w 0x21942a087b714fe 0x682541c47b10da 0x8245ea82bd0d56 0x7840ee8d430046)) (q (w 0x1e0c37386c31286 0x6ec1278d010f1a 0x2fbc2e18bd48413 0x8c0d086a90cd6) (w 0x1b0c4e581e103ba 0x93c3c687810dce 0xf6c69840238376 0x11414a46ab87c2))) (q (q (w 0x2a405282f7011e 0x1ae436089410d1a 0x1160d0807b03ba 0xa542e18c4d0201) (w 0x89a03dc1bb051e 0x272c346807b05ee 0x435c86c11282 0x19c02281e10006)) (q (w 0x1a0c35486ab0f8e 0x19ec33586870d2e 0x7a42b78571088a 0x216c15e80230f96) (w 0x6ec12784d710d2 0x15ac62940018782 0x151c2a480008007 0x135c43483c10412)))))) (q (q (q (q (q (w 0x663688670282 0x412b846d12a1 0x5dc22082a110b2 0x21b4153883b0f6e) (w 0x119c34540018a42 0x4022c8710047 0x95c271842680f7 0x23e220849f18e6)) (q (w 0x109a052cdc310e1 0x19c43540a98756 0x5840bd88730f8e 0x11041dc808f03f2) (w 0x42c436824f10ce 0x4438807b014a 0x2164153883b0a42 0x62208c6d0542))) (q (q (w 0x8ac5648be70f81 0x11ec436824f1996 0x20ec0dd886910b6 0x21846368867054e) (w 0x21cc16e85f90bc6 0x1104150885918de 0x17e42f180450002 0x27a2000c4410002)) (q (w 0x25dc2b681bb18c6 0x1f0437387bb0eca 0x194443882dd1996 0x1954436864b10e6) (w 0x1a940b4407b8002 0x1ec4f2408f8cf6 0x12642368d3080f7 0x2ba45da83410216)))) (q (q (q (w 0xa8426a82a70bc2 0x1ec43384cb0a32 0x29600086510882 0xed42b481f30809) (w 0x281c5ad8a9109da 0x3426a805900b6 0x17c452541a188da 0x1e44062889509da)) (q (w 0x16408c805b0342 0x135415385e10caa 0x132c0bb85190542 0x4328807b10ce) (w 0x11a419540c5814a 0x146426a8655140e 0x194403d88670996 0x7cc3f041a18002))) (q (q (w 0xe345488bd100ba 0x7a61b484d50a32 0x8dc0f48c7f1819 0x192c32a81a106d2) (w 0x110415385e10002 0x1ec43384d50a32 0x284409540a5814a 0x5dc06280a501d6)) (q (w 0x219c28c84d50996 0x1104000865100f6 0x1f1c1ea8ae68003 0x1ee075812b00e2) (w 0x29636f894313c1 0x31616e85fd052a 0x136c13880a50521 0xb2c03d80f9018a))))) (q (q (q (q (w 0x5dc2fe8541057a 0x132c16e824f10e2 0x21cc436883b0ca2 0x249c153838910b2) (w 0x21a442d82a118de 0x7c00088650882 0x2964fa835880f7 0x2ed2062c65508f5)) (q (w 0x110463741a19522 0x82660d88b483d3 0xb7410480c50f49 0x4432897713ca) (w 0x21cc2fe807b10ce 0x178c011407b83d2 0x1ec43886510bf2 0x2e2443340238882))) (q (q (w 0x934033832f0682 0x5ec08d87c7084e 0xeac407407b893e 0x1a2c24f807b04ae) (w 0x21644bb84671b86 0x110443886510542 0x2a0a03dc00110ca 0x403d80230be6)) (q (w 0x13742e089088047 0x17f44f087ad0e5e 0x13240008a8280f7 0x2182022c411008a) (w 0x21c2022c0450946 0x291a062c0011506 0x17e4294879107fa 0x1a2c2f182a718e6)))) (q (q (q (w 0x422080c51b86 0x31653f80450046 0x3120bdc1050f21 0x4340bd40c588f6) (w 0xcbc48a886682f7 0x201c0bd842716da 0x25dc45089e482f7 0x217c1f5890883d3)) (q (w 0x21842fe854108d2 0x192c439887102f6 0x8c022865510da 0x15fc220800110ca) (w 0x132a000c0c50ca2 0x27aa011c45f08c2 0x2ae43e3816707a6 0x11619783b70756))) (q (q (w 0x3160b380671121 0x303c32c858b04d1 0xf4c062417b9026 0x2184020817b0f8e) (w 0x114085883b10c6 0xc3c19380331a62 0x218c2078c610046 0x2c153883b0002)) (q (w 0x10fc2fc82a10386 0x8e2f0811b023a 0xfd402c8cb502bd 0x218c15080230bae) (w 0x2c15385e10002 0x2fc43e340238386 0xeac23f804592d6 0x218c0058a91076e)))))))) (q (q (q (q (q (q (w 0x219443885410002 0x31628e886d0a32 0x11208dc48d0745 0x145414c86410776) (w 0x1162f0800110c6 0x11414c8a69106d 0xda423f858b0a2a 0x1eda022c5e10002)) (q (w 0x21cc0228d3108e6 0x21c42a080c50236 0x174c2eb83f70082 0x216c4fd840f10c2) (w 0x10fc15380f910d2 0x146443281c3003e 0x218c011851d10da 0x16ec5d840458002))) (q (q (w 0x15042ce89630f06 0x1134225814c818b 0xc8c2f08b9707ce 0x21cc2068033005e) (w 0x3e40e1801f0236 0x2ad43e3885b10d2 0x3142b5883b0a82 0x10fc153804110e2)) (q (w 0x218c1e88045061e 0x219428e886d0002 0x14520a6c0230a32 0x303c25b817b9ac2) (w 0x11fc0ba82a10be6 0xbc00585e1029a 0x7c08d88730066 0x216c43480f90386)))) (q (q (q (w 0x20ec2a08ab50f8e 0x10443880c50ad6 0x11418782a710c2 0x21b4000886307a2) (w 0x8c28c88650a3a 0xedc4b5847e818b 0x1f1c0628a91175a 0x1044388541156a)) (q (w 0xa9c41d800110c2 0x21b428c88650016 0xc8c18780230a3a 0x8e08581c3008a) (w 0x7a416e8c8d0411 0x27944bb81bb0ada 0x13446448ac6808b 0x21cc41081bb049e))) (q (q (w 0x46e1538040818b 0x31b20a6c87109ae 0x12dc41141c3887e 0xfc42b58c2d095e) (w 0x25dc3d081bb049e 0x70c433800110c6 0x21c4321814d10ca 0x310c08d8860829b)) (q (w 0x2b14436411b90e2 0x21c43218607029a 0x46e08d8c4310c2 0x177c41782ef1509) (w 0x21c408d88590c86 0x5361278bfa8237 0x7a642c82ef1049 0x2c22113c2a71075))))) (q (q (q (q (w 0x26fc60b8c2d0476 0x177c40385610ac6 0x21c408d868b0c86 0xa645d288708533) (w 0xc8e31a881c8533 0x314433850303d5 0x1a2c506883b10b2 0xa6443285df0c86)) (q (w 0x21c4616861f0236 0x21b417783230872 0x21c4153811b0d16 0xa3c2e28a4e818b) (w 0x1dac3b186e712fe 0x219c2b581bb116a 0x2834191851d185a 0x219442f85df10b2))) (q (q (w 0xa9c41d82d50532 0x21c434580c50c86 0xa1c0f440c58236 0x21c408d868b018a) (w 0x190c08d868b1632 0x271c14d40c590e2 0x13ec27c81b3065e 0x6ec59282088237)) (q (w 0x7a645a876b0dce 0x82616e81bb0455 0xa8c436843f1249 0x1a2c02080c510e6) (w 0x2752115c8710822 0x279416e886d049e 0x304c0e1856b0c9e 0x20ec020822b10ce)))) (q (q (q (w 0x1a2c0628873091a 0x70e15388710822 0x2da42de8d491359 0x1cfc4bf895d1292) (w 0x131412582450e82 0x14042478b1317f6 0x22ca115c3d10ada 0x4465b681150222)) (q (w 0xa660e1810b10c1 0xfd414c8c5b105d 0x21842f188710872 0x1e9430a42998386) (w 0x24dc527429b90da 0x24944f2886505ba 0x25fc4ae87870536 0x13043a0873f0e8a))) (q (q (w 0x31443982a71076 0x2184438843902ca 0x1f9414c885f0386 0x6ec4b38a4e8647) (w 0x24944f2886505ba 0x219c14c885f10e2 0x10a41f482a71076 0x42c213832f0bc6)) (q (w 0xc8c24280c510e6 0xc8e0e188610872 0x21b43d283d10299 0x21cc153883b0646) (w 0x5363f28165018a 0x150c0c5c18b10ed 0x219452c8da51056 0x15ac2b989f51826)))))) (q (w 0x13145fd8a6b0e86 0x28c43683d1049e 0x59414c885f029a 0x21c443487e50872) (w 0x70c43080c510e6 0xa6c2a71076 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136904298627124),(1,1153061707440439407),(2,1491011),(3,156341414927823568975759145102826793465119272742647742852333985801),(4,6287759928510883833112947195027462),(8,119860593524869),(10,163),(11,119860593524871),(13,119860593524883),(14,80273342496881),(17,75264155626138406749372468),(18,16979255381),(21,1072086601907026440054445768709),(24,98967322140813),(27,116562259910788),(32,1139536064345866327),(34,9187050567989352767540),(36,92915846799445),(39,999917878961578119),(44,609136625549358428175966994583),(52,1139543212379906212),(61,38388006967749041984282692),(67,1148554809681158351),(70,1416251145350395969196933573133678177364811782),(71,262472304688200871703444946960),(75,62871780364736985262334088),(76,9076838540038198648975),(78,1148538315932745878),(80,4685936917164583174191),(81,1139547611097522392),(82,1896059428286267400),(84,8191327264458080379030),(85,12654930343813439741990),(89,8892262985418631422092),(93,1878069771674361941),(98,1148554806257745972),(100,5152356035464600899818151333830811),(101,117661972979867),(109,1918587496001439842308),(110,1135030265628426395),(116,972894630655205523),(127,4169401036213244305413),(136,74357461301979627019059332),(141,59487942818992567368045211258117218402),(146,2743317007914340745002796029902430271750455433),(150,1144051205824569384),(159,549711270947254737214635131022),(161,4686035998007800537143),(162,1148557009912398040),(166,9187289282410512654388),(167,68007870329103000978653317),(169,1153061709319905509),(170,3023159),(175,9187550532977523703905),(177,76774980719650129333895310),(189,633902378211985201343145492646),(190,945894393560868001294238335014),(191,14228693157),(192,9445818456959444779153),(193,222108194734179),(194,123708883886237),(195,8043739796121383903364),(196,77077913330979720920457388),(197,446469242895887330048086857586608108281860),(206,8597155632980245651604),(207,136904633532470),(208,4990047236500344315688310736748678),(215,810742502202318980),(216,76473450488747290592059524),(222,2150190453584585897409895756611588),(225,9187289264816514588724),(226,34156213124710336557350944),(227,75264413966151874383954022),(228,41875083675048617705681449295421735048),(230,5152341178370962201361577613508743),(231,819750800968704134),(232,1035927981531660455),(233,1035923583082487942),(235,38388006967746293205286953),(237,11437553313092724973609),(242,8191286718314249896081),(243,1085497268072390820),(244,38387453520386983515840553),(245,122060287959238),(246,31133049957874784706830358),(248,1878056575655510052),(251,136904097587398),(252,1148557009174143191),(254,8191340761509778399382),(255,102266259734690),(258,1072164276793168497290850508841),(259,37480722203630075017445425),(260,4685981958111276490793),(263,71335183677961894102442152),(266,616566985794377865346520776836),(270,1657386790648406055),(271,115154353777909426801123369),(272,34155733378734739530481672),(273,10847144917140509089798),(275,136901277679656),(276,139652271947829),(277,2576145826152975325746182941556768),(279,139654621208639),(280,1144046262788145329),(283,628947897750361596845895565510),(284,549710667369788644338594611334),(286,9408979023553701355727),(292,14610330271413866733609),(296,61151141169391593414703981282243977233),(299,9445854485756463677600),(300,8892168410377017901201),(302,549710363957796167558135783569),(305,4990042280206309504228330138943636),(306,1116972981668618372),(307,7859114702455671259283),(308,1071984270166769830),(316,837769598330101906),(318,382851053672497160),(324,1333091880732508167),(325,446469242895869996771437017549746372493318),(326,124825649622825273462874167),(331,140204713058533),(333,911196412949529751741056581673),(337,572019281996030039),(341,13209345994085242626116),(343,15237452002731508555814),(344,596755109204193318312871075976),(345,118211795779765),(346,218259904036963),(347,135802438246557),(351,31133566489226846711226409),(359,9335083949870273822884),(361,13208332681418425950249),(364,1139547609956524128),(368,4685968444562810036279),(369,92368641335345),(370,1139527814987710492),(371,74357239927539943622721671),(372,9408947487359716991154),(373,7010550964266418225297),(374,4685968442362444513312),(377,76774980719648480066453646),(382,72845344589573134576918664),(383,34155290719943310015012869),(384,1148554810352263384),(385,3726683702385613021204),(386,14942159959821339664388),(387,887298196832829572),(388,896305396087570564),(389,950348591616016516),(390,124804368744580),(399,95042366051626081114018319597653572214656913696243718),(404,125358554316997),(405,116561924366468),(406,77077212323189069018562710),(411,1144014372185038888),(414,6715317451105015078933),(415,12027736550504854511622),(420,126458200178887),(421,2287643989510319243286),(422,126457663250566),(423,633902377990552182424973082774),(427,1477290084553752584),(435,15053020595190753755202),(437,923326993851793540),(439,932334193106534532),(441,986377388634980484),(442,767606847874621819445362221106),(444,14021056788617746849869),(446,566270737003108190863321081952349697998889),(447,31133049903827740552118294),(448,15385070990219155111948),(452,1153058409375654104),(460,1819512527131123753),(461,1657386791655301168),(462,14647097636781151133702),(467,1842030525603495980),(468,12101573072442370629639),(476,1076479072627450006),(482,572019280922140720),(483,1819512527802261548),(491,62128917037073),(498,262463237560099830396146991108),(504,34156213151733582917926950),(505,436900843653201937),(511,3210102794234831904775),(514,609138438975003871658447847592),(522,15975119085003753037832),(525,7674566190327542120583),(526,139654889193525),(527,972895731307806868),(528,876598),(531,999917878962077846),(534,4612235519711582486576),(536,1121514519010779269),(548,77380587593332631719485585),(551,74357830281905344760897734),(553,628941247698974383220416757902),(554,32039670540121858879045636),(555,1148550411634647175),(574,138553499222172),(577,193520556818461),(586,311992929976338370547801489474),(587,311992929939422362203222278210),(589,77380661420846272550281435),(604,2271904730338006202848682145497134),(611,1139534415011627092),(613,138555176484916),(617,224307217989731),(620,262468980437376362948665163782),(621,2150098843603716459575852614696964),(625,126457864577158),(627,74357830281905344760963279),(639,4169459609947844509728),(640,38387453493361538668937248),(642,17046683732),(643,209462670016580),(644,421967748591700400767235875257951832915972),(647,1148557009375387810),(649,1139527815927349301),(653,34156213174254881670037540),(655,4612194980717128302677),(657,9371756723147742289941),(658,1860043277530087462),(659,5132024103121443089840328007811204),(661,9482761497890326970464),(665,32039854985043497655377966),(667,1585336894333050960),(668,1585336895406874711),(669,186922815889476),(670,6715425576530815139861),(679,13429788193594314358828),(680,13429734148748914294828),(681,13429788193594314162220),(682,307042076882518952194490089516),(686,140754603188429),(691,9408979025202901713068),(692,1135039063399170220),(701,311994441502579288907440308268),(702,1918587497101152796676),(703,16913473692),(708,1153061708514443439),(713,32038969428721473016610820),(714,1144046262788145326),(716,116561924366471),(717,9187514495383337353363),(730,4169419054460850004009),(732,628947897750361596845895303334),(739,1909593318791725106),(758,8620608459376649271554172371935270),(769,8486204891529061244949),(770,860240860510814240),(775,77078245480485829779751074),(776,1121518367436087446),(780,32644723813277031559643172),(785,25692699171557229121929221),(786,8818584112558756855958),(791,67405252188283597323616392),(792,2924855),(796,3579091735399239286804),(798,1153061708313116862),(799,1135032458745126981),(815,1540282755446136851),(816,3481897),(817,1769950938648330244),(818,1720444885033271351),(819,1787965337157812228),(820,136904230830134),(821,1751958533056086060),(822,1823994134176776196),(823,3318039),(824,1842008532686258180),(825,7748447747163028619411),(826,229253879201812),(827,436893149018226720),(828,11437373169107428777991),(830,3547445),(831,38388006967750141495722032),(832,139104865657038),(834,3318029),(836,631425893449107672498691563726),(838,3514641),(839,3547409),(840,277332120402588641210264829996),(841,3252501),(842,3186967),(844,49183728018800916076862599784019673092),(845,140754468831411),(846,3350807),(847,3186971),(848,139100301295703),(849,279807395833728110513388732462),(851,1842025026367488016),(855,1878060425154437188),(856,3800421137435886804999),(857,3800421137435417001991),(859,222108462727197),(862,108209781791927237838544937),(863,51512574883901990418802218112551149618),(865,3547433),(866,307042983687519092713074475052),(867,1540347081171722327),(868,1783483730447679532),(869,1148555360443424943),(870,1819512527466643500),(871,1603340847884836949),(872,14942340130748496445506),(874,3416373),(877,1657386792527863849),(878,4685936913318104653886),(880,4169459609949992255529),(883,3547447),(884,136354408882380),(885,756685010740740136),(891,3547457),(892,34155954870280108806316040),(893,3318087),(897,13134545706773861802025),(898,153825243944840627208798966500423153033239),(899,3800470670435120627720),(901,972895731106496695),(902,1031444175731146949),(903,14610298737421724516418),(904,15827855906080488570906),(905,633902378285772162791825047709),(906,9408961006405741690977),(907,1121520016703504534),(908,1878068121400131634),(910,7969714098256210960517),(911,3449173),(913,1139547611097506004),(915,1396185707164639270),(917,131951865233461),(921,140754468831443),(922,9335034403677772824780),(923,16644276277),(924,71939609662750368669941926),(925,31133566489222998084861974),(926,1026900988382969956),(931,3514721),(932,463918596079878212),(934,1134987379439861884),(935,1143994578694602878),(936,1080944183911415920),(937,963850593599782998),(939,1878060425020088388),(940,14021056788619625930829),(941,3481957),(944,9076870067985174544455),(946,3449191),(947,3481959),(951,819735405523927094),(955,4685909891718528278550),(956,4685936918815998140457),(957,623997043697225916068012851396),(958,28412966863738020437499911),(959,32644797613767974040444964),(963,3481969),(964,1008892638194090080),(967,1148557009912447183),(968,810728206269186100),(969,13134568224770857803817),(970,16912711733),(971,136354073264332),(972,1950141655940522034),(973,38388006882169101574660118),(974,77380144857964065217847501),(975,1657393389933207569),(976,1035926876180766772),(977,623997044324473766311457947745),(978,8855473082259450224692),(980,3514711),(981,1144039658134085701),(986,59152937974807478921969944492704645156),(987,12080873597),(993,10804756496),(997,1657386792661942313),(1007,16711589942),(1012,972895727750643848),(1013,1035947775090065607),(1024,9224493560170953719986),(1026,307042076661112988414421516332),(1028,14093884491595690663998),(1030,1396198901304148006),(1031,15101255878),(1032,1720444882952609847),(1034,118207298977924),(1035,631425591586668718407550746814),(1036,9408947481311798935702),(1037,3136315816840482029588),(1039,108210298332287599078989862),(1043,6383294111765882896529),(1044,7047444454062500708488),(1045,12101573074643205824517),(1046,1000371008844342418965220769836),(1049,1026940575633997924),(1050,1711436585126109269),(1052,1000352269719127415096804188192),(1056,1396163716931960851),(1063,13245334270803194994789),(1070,1540300897656692758),(1077,38387195049768031000723464),(1082,1108005919353659542),(1083,1477242806694608904),(1090,314474552821487180410968883246),(1096,436893148883714056),(1097,1080981018557595760),(1099,11437445226701668032534),(1100,9445881522749001416894),(1101,9076798003793396162710),(1102,1130507972356915350),(1103,70126147096801536703266948),(1105,9076798003793396162695),(1106,2695489),(1107,67),(1108,1720444883154198590),(1110,136349240836228),(1112,123314603042287727034376258),(1120,981901280825409620),(1129,208915598770267),(1137,7637744768020833730696),(1144,1148557009912471759),(1150,633901773896041289189075361833),(1156,4612235516962333696082),(1158,972863841108107399),(1160,126457663250575),(1169,1540287703718486098),(1170,1139547611097506008),(1172,1333127614860410916),(1173,125354795368501),(1174,1139528367697477686),(1175,1720444885033271358),(1176,1540282755446382614),(1177,77077913376038260135559344),(1178,139648446742581),(1180,3416421),(1181,34156213174253781957345348),(1182,9408812373322977894598),(1183,3383639),(1184,3383607),(1185,3416445),(1186,4612235516962065334352),(1187,5132024103121443089840328007811207),(1189,1153061708313116883),(1190,1121523316177797284),(1191,1657386792527700016),(1193,1531279404348096532),(1194,186922815889428),(1195,9408839395470833500310),(1196,140202229817554),(1197,31133566489221897969254408),(1198,3383679),(1199,13208332683068834242601),(1200,116558367064148),(1202,9445881516149313994914),(1203,12581143367518601535526),(1204,1153061707238465599),(1206,72240364842119498454966313),(1207,3137889),(1208,1148518522240155798),(1209,1878125846431834148),(1210,15532667470152347230225),(1211,426024),(1212,1139537163856953397),(1213,1616848896913981462),(1214,4169459609947844452384),(1215,3416405),(1216,187473242865744),(1217,3579091736498885148704),(1218,1148544363783618662),(1219,4685981957011966451797),(1220,15385147574503101579341),(1221,1441221702901375008),(1222,972863841242349704),(1223,12080021544),(1224,140754603188460),(1225,1720444884831944759),(1226,14905446623357811671084),(1227,8892267488468502978696),(1228,76473745654672370307825840),(1229,981897982155915292),(1230,81919253839900),(1231,999885439275024526),(1232,1441182120482775072),(1233,136905774579798),(1234,3137905),(1235,122113314174696520581120029),(1236,136349441753140),(1237,810728207007424564),(1238,262470492037476332793191841836),(1239,162730472669201),(1240,3579091732649252093984),(1241,1477234008655208465),(1242,12544240880417660805140),(1243,25692699239112873404039188),(1244,108211847827263496127111200),(1245,14647106643980540108804),(1246,235852022849618),(1248,186926976639058),(1249,3579051200253008281620),(1250,3514709),(1252,3800421122591674408982),(1253,3383655),(1254,1396149973305188390),(1255,139654687866920),(1256,9408654724793481052317),(1257,1153061707440652496),(1258,38387564232374426289029168),(1259,14093884496544566927454),(1260,14093884498192760496183),(1261,115465033918152339079282710),(1262,3579060206902641426454),(1263,1153058410315186389),(1264,1711436586065731685),(1265,136903425425460),(1266,16710549556),(1267,136903425425462),(1268,1396185707164614694),(1270,2287612460464636952584),(1271,3449175),(1272,4686035992510108131383),(1273,1724930340168548422),(1274,3449161),(1275,2892105),(1276,436893149017931784),(1277,1121514519011033236),(1278,1585320401457242144),(1279,14093884491596093481054),(1280,38387896201690914952200230),(1281,3969979116409157010045403607611708896453345324),(1282,76772988160501108053827624),(1283,76171182117838041390874820),(1284,3449129),(1285,1148554810352263394),(1286,1153058410315186391),(1287,623994323909329235074650570885),(1289,4685803660271455890614422785409156),(1290,1148541065248735328),(1291,1477242806694625288),(1292,113260906021007),(1293,732948758531360015135107252228),(1294,1396149973036736550),(1295,13134536697924198768681),(1296,4686022487209387999264),(1297,2695479),(1298,1400667318371532822),(1299,10920927384338698674214),(1300,117661100007558),(1301,14315123789751604518916),(1302,9335160511064878760114),(1303,7932955736241568268438),(1304,1540282755446382662),(1305,574474002033400409435856822470),(1306,9445818464106941382829),(1307,871608927544077909353602613316),(1308,117111814070405),(1309,1121523316177813670),(1310,100067437764742),(1311,1148555905367113890),(1312,9187527987483609169974),(1313,1148555359436914863),(1314,3514697),(1315,8523409190731657134287),(1316,2951794330158475034632),(1318,186923755413524),(1319,186923755413586),(1320,14093884496543895789647),(1321,2150150839503218125311801078890500),(1322,9408839379524223475862),(1323,567040919343837847599174451333),(1324,1026919676791791668),(1325,435582533303409925842092692377595275452448),(1326,1026920776303419446),(1327,1711436586065436741),(1328,186926976639044),(1329,1044961022798503973),(1330,9076770979996205891731),(1331,114861087508182335874703428),(1333,4169450602749797728288),(1334,4169419077552741859360),(1335,12101573072442370629649),(1336,9482747975546707083364),(1337,1157565308677881968),(1338,136901277696052),(1339,4169401056556021448724),(1340,10920981453922841731110),(1341,31133566403654604560826376),(1342,3481929),(1344,9335097462319832473764),(1346,9445881522749001294014),(1349,238057085599776),(1350,9445881522749001547966),(1352,117661570228358),(1354,9076811514592278274246),(1355,8560320698775009263749),(1356,10920927384338228887560),(1357,9076770979996205498463),(1359,72845455256526777146785932),(1360,9371909852130196578344),(1361,7748434238013413949587),(1362,67102135271651103980306574),(1363,594278926303732229409510375560),(1364,436893148481191968),(1365,77380144799411771631329440),(1366,9445881521099733999806),(1368,33249260460539738727956502),(1369,38386973832974677473402909),(1371,4169401048307872350215),(1373,7674732831760427630725),(1374,1144046262788087982),(1375,215421516141055859897210675204),(1377,138549270642716),(1378,1153060609606951141),(1379,34156213174254881468710950),(1382,616563357282479176532825481270),(1383,13208440781556264263750),(1385,9445746394417134698656),(1386,77380144799408473029337248),(1387,9076838540034976899143),(1389,9076843046387410083975),(1390,1121513419298078901),(1391,9445881518900173889726),(1392,77380661366797577248817318),(1393,4990064567963310287404147288637574),(1395,4686036006805302804528),(1396,75264192600716641195188359),(1399,9408852906269715611798),(1400,131951059410985),(1401,93702007797182400056147986),(1402,1612345298226176038),(1403,1080961229026295973),(1404,6494006103054195196039),(1407,7969952822021810364549),(1408,1720444885033402430),(1409,77380661402831873436385442),(1410,767600205018338591858888204310),(1412,77380661402821424854696098),(1413,968371786755506323),(1414,118209647976595),(1415,69823657410009289765052548),(1416,4686035998008270110752),(1417,572010485097414688),(1418,1396163717401862163),(1419,1585336894333083680),(1420,1153061709319692478),(1422,9408956492909435797708),(1423,235851754373152),(1425,186923755462741),(1428,1144034165945630846),(1430,66196437058138960729112723),(1432,972895730905170070),(1433,9408965508355497582782),(1434,136353871487108),(1435,14094708658021262041135),(1436,77077913146324988097437841),(1437,9408979023553701462238),(1438,2576128491667288936085707345477676),(1439,195720251220004),(1441,1878069770868924493),(1443,1612345298024325127),(1444,138548599619708),(1446,1396220891536703526),(1448,1603340847884836932),(1453,108312969494662),(1454,1333088032240345093),(1455,9335174030110970544343),(1457,972895727079120967),(1458,1878056575655616589),(1461,623989487689483388551901184148),(1462,69823657410009289765077124),(1463,1148550411634647238),(1464,2271899778577775274351287710793772),(1466,1819512527466668073),(1467,140204713058477),(1470,9408947493957323702462),(1472,186923084324932),(1473,1589840494832894014),(1474,139104865599645),(1475,9150557956290641444996),(1476,31133566412661804285370376),(1477,2576128490155799620174094440783916),(1478,8412688192243149996164),(1479,15089819494550180372486),(1480,1153060609002873019),(1482,1026940575633998021),(1483,68916815471344631917691028),(1484,14564368470),(1485,2941239),(1486,122408425186410819356295234),(1487,119688342092277903713206338),(1488,484580037223544979833145699940831188074540),(1489,9408924972660920205478),(1490,140204713124076),(1491,126039925673850285035528260),(1492,13577366650332836921392),(1493,77078245480477032680317118),(1494,1080987069898653895),(1497,100066027552821),(1498,609136625549358428175966994566),(1499,334873742567327700224651998179619003359264),(1501,1589797059492626440),(1502,1540300898462031959),(1504,633902378359595187678180262094),(1505,140204713124045),(1506,277331515939669825596911108140),(1507,136903760986196),(1509,1148554810352271576),(1510,1589840495839526974),(1511,9445854497302006997205),(1512,71335183677961894102401192),(1514,1396172513025081391),(1516,1148538315999994054),(1517,9408961004756541432034),(1518,131407076188294),(1521,1139547611500257509),(1522,633902378359595183829352505478),(1524,135255031472338),(1525,30528513261094473547677716),(1526,8892375604549394137252),(1528,62129655521297),(1529,609136020532996765652402487430),(1530,9482747966750479745108),(1531,14093884491596093440062),(1532,202866405539872),(1533,4169459609949052469280),(1534,62870636653085369849487496),(1535,1121528263174127700),(1537,8892375604550803300525),(1538,756691059061342248),(1539,837764099563708551),(1542,1121526065091354820),(1543,450660955346235410771977764998),(1544,9076770979996407218326),(1545,1121527164602982497),(1546,1724940787072729168),(1547,1148557009912316094),(1550,810742502202318983),(1552,3579091738698243637270),(1553,136349979156614),(1554,252559716987521837668862312452),(1555,1108007568621101266),(1556,626467786025566774630070681732),(1558,1148557009912447198),(1559,972863841108033671),(1560,1013431976379072695),(1561,8449626711987856973988),(1562,63475687685751986537701670216299954228),(1564,9445881505701805949078),(1566,14093884489946423287870),(1568,9445881521099398504670),(1569,17114521813),(1570,5172633493308612027649046307143830),(1571,77379554463060768196919446),(1572,436886549397905416),(1573,8523368657784919343254),(1575,77078097838972647616594086),(1579,1544768760739938326),(1580,1603336999258464292),(1581,9076770979996205965462),(1582,1008926177124515936),(1584,972894631594926228),(1586,1121518367435964566),(1587,1441205211233591313),(1589,1720444884832075831),(1590,1153058409308528856),(1591,1148554809748234456),(1593,999917878962151559),(1594,11363649242107862130708),(1596,1121528813937500375),(1597,9335137996365948010660),(1598,71637304344289428509073540),(1600,1396185707164614678),(1601,1396185707164639254),(1603,633902378359608698477062373582),(1604,140204713123949),(1605,1616862088905768998),(1607,74357129229057803783684231),(1608,1130525566757953671),(1609,15385134050509878386741),(1610,8191327264454791561351),(1611,972865490509692949),(1613,1153061706366836926),(1617,9335097462319832539309),(1618,119687567288493311217205314),(1620,9076870067985173766183),(1621,1657386792662081584),(1624,14094316844858177626215),(1625,23623114769),(1628,262463237744567271133242507268),(1629,117661570228361),(1630,1148550411634647206),(1631,131957302001805),(1632,11474338740137988890665),(1633,10920927384338698674184),(1634,9076870068535266394247),(1635,1333121018059104264),(1636,11437445230550093045801),(1640,89767428043307229095829545),(1641,111230584383571078450642992),(1642,463926292795531305),(1648,819750800968704151),(1649,1860043277261791270),(1651,534850247008262334054359171206),(1652,193520556679200),(1653,10773132750418941878293),(1654,195719848542253),(1656,13577375657532226019376),(1657,224857241853998),(1660,210015244632123),(1661,136905304703030),(1662,193521630584926),(1664,1657386792527724585),(1665,13429788191944442781740),(1668,262474118076930293647676858374),(1670,67102983902946036691419280),(1671,945894393560868001294238400574),(1672,1396207697866973206),(1673,1612356293946564646),(1674,193520556703773),(1675,15237474527328594223145),(1680,17614319690372888063741565640026431525),(1683,1531279404482338836),(1688,981897982156111924),(1689,227056332455986),(1690,10920792285145970581542),(1693,3800484176835083935785),(1694,7305658333200229924999),(1695,262474119626695511910847709250),(1697,208915598770227),(1699,631424986976067851716553605270),(1700,186922681647181),(1701,123155772080181),(1703,13208364209364596613161),(1704,1085497268072390852),(1705,4685936921012873895977),(1707,229254953082962),(1708,17614218290707897049534109230584750124),(1709,981897982156128310),(1710,1135026966690889852),(1711,1035947774888738918),(1713,981897982156013608),(1714,140200551743650),(1715,67103426489689768914469006),(1717,59243416400319521383055493),(1718,222108462784558),(1719,1540278906819895303),(1720,1603338098971279396),(1727,6494042131851214160008),(1732,32039855016569794759639046),(1733,6896281735733863701920082846433286),(1734,14093884496544566591535),(1735,1878056575655624781),(1737,16644235396),(1738,74357830281905344559440047),(1739,136354543026333),(1741,140204377366732),(1743,139654687866934),(1745,563012082606973010),(1746,4169419077552741957661),(1747,2150175607069896720337864199553028),(1749,9076843046387410321519),(1753,123708883837075),(1754,810727104273874977),(1755,1384500),(1757,623994323909329235074583462020),(1767,4169428084752600719442),(1769,16913465397),(1771,3579091735399373602836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749243 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a452c818b149d 0x1d5c2a188651056 0xf4451b874112fe 0x2a6a0c5ca5910ca) (w 0x1d1452784bf07d2 0x62c3808a7d12fe 0x15ac2b98c1310ca 0x21842f180c510e6)) (q (w 0xf44153883b0386 0x31b430d8c0c8317 0x1d1c51b830f14b2 0x1f2c3c2878b13ea) (w 0x11d4085885f0316 0x70c43088710872 0x20ec43683d1029a 0x10e4051418b854e))) (q (q (w 0x21c40e188610316 0x1b9c3b2881e8317 0xcbc6a789e48533 0x70c430810b084e) (w 0xa9c41d818b10ce 0x70c21c88608647 0xc8c24282088747 0xa6c3c089cb13ca)) (q (w 0xe8c492886d0f4a 0x219c43882a71076 0xa6e06288730316 0x2194433804510e5) (w 0xa6c0c580c510da 0x26e467486c4808b 0x1d146638b810d9e 0x1b0c4bf89391396)))) (q (q (q (w 0x1c2438086ff14fa 0x137415787548647 0x81c19c8455135a 0xd7c1ad81970792) (w 0x27b41918a7b0406 0x1a101c1bb09a2 0x1d9c3c38c5919da 0x1b8c49c89430e32)) (q (w 0x134413889e90dbe 0x1c06d89c2800f 0xcbc1a98bb707d2 0x1e16e8b1310d2) (w 0x24e45228ced1405 0x1c27e87630ed2 0x2c4c101806500c6 0x6ec268886910b6))) (q (q (w 0xb740f485770af2 0x1d041a98a36800f 0x1c844bf896714fa 0x18409580cf0816) (w 0x80e0b082dd0376 0x109c25984771a61 0xcbc383420788c6 0x1c0858203040e)) (q (w 0x11d40dd885f14b2 0x21cc0a6814113ca 0x1344153883b018a 0x62c433829b10ca) (w 0x178c02283a30b2e 0x1e43881c310c2 0x1c022c00110c5 0x1cfc4ae8c34800f))))) (q (q (q (q (w 0x17f428f84bf10ca 0x3292062c3d1000e 0x2b7c0af414d9376 0x9bc26d418b8bbe) (w 0x1f0414c87ba8387 0x31442f42038c52 0x143402e8a3c818b 0x32c064405d8a16)) (q (w 0x32e099814a8193 0x1772066c2770199 0x304061842908a2 0x284c06385dc8183) (w 0xfd4060840f089a 0x139a060c4d50bd6 0x15646a840c38bd6 0x302103c70d018f))) (q (q (w 0x228c1a64299801a 0x17bc217429b97b2 0x115c54842af822e 0x42c44d432396de) (w 0xe8e4a5893c86a7 0xe8a206c00110dd 0x20ea226c3af0756 0x10e41a944518092)) (q (w 0x257468743538bc6 0x7aa23dc56d1396 0x12cc698447f890a 0xcbc27c4499895a) (w 0x139e1f485c1084a 0x2cea27cc4a10d11 0x161c25884fd8bce 0x30e28b80c28a07)))) (q (q (q (w 0xcfa285c06b0835 0x147e1aa835f0086 0x12fa12ec16d04b9 0x100a2eec48f0786) (w 0x362420145f188aa 0x18d61a38c4a8c2b 0x61a33dc0f315fd 0x3944fd8c610896)) (q (w 0x10ac62d80530f22 0x21bc2f186110cf6 0x61e085843307ea 0x2632341c6af0f05) (w 0x10a2343c7e5133a 0x100434346898bd6 0x1a1c0a087b68d0f 0x61c085886f000e))) (q (q (w 0x45431a41878866 0x4ee09d8b0a8d0f 0x106a345c16d0f6d 0x454647469780a6) (w 0x1aae16e8c66822b 0x15b410185bb158d 0x5d404446af85ba 0x167a044c0b1016a)) (q (w 0xcaa341c56d0d06 0x2152360c033071e 0x6cc6d54707854e 0x153a397c1e10b3e) (w 0x2eaa2a7c66b0eda 0xa123b2ca910766 0x743a847e18352 0x1d461fd8a2c803b)))))) (q (q (q (q (q (w 0x6b40088325059d 0x204e0d48c32859f 0xba62c582e9002d 0x207642180251089) (w 0x235a275c70d09d5 0x253240fc8c5004a 0x135438684eb18fa 0xe3c60648218a32)) (q (w 0x5fc0344395872a 0x71a034c5571aa2 0x17146b7417f8a32 0xa441118292838f) (w 0x208e1a0880e8447 0x131a412ca250529 0x12a450a44c788ce 0x5fe27a817e905f))) (q (q (w 0x4ea1a9c4ad06a5 0x145c227413b84ee 0xb9e1fd82e684ef 0x1132227c3fd14c9) (w 0x12dc196444d8962 0x15562978554865b 0x28ca07bc0f714ad 0x17ac08848378682)) (q (w 0xe8e25883a28223 0x1a422a7c52f0a9d 0x541a746918a62 0xcc619889dc869f) (w 0xac20f8c31703e1 0x316c13142b1894e 0x188e06c862284c7 0x2208dc5ef0235)))) (q (q (q (w 0x7541284009914e 0x1434116840484a3 0x183424d44058b66 0x8b4286449b8c9a) (w 0x22562f285d1147e 0x721dfc3d9077d 0x4d409888a18022 0x34cc69f87189167)) (q (w 0xc2c385876e8e33 0x9445d470b8612 0xb7410148b5919a 0x69401b8404922b) (w 0x79c26a85eb035a 0x31e201bc5171aa2 0xe1456941a58a42 0x249616388f6880b))) (q (q (w 0x225c44549279a76 0x7f244bc0f90212 0x24f6257893782d6 0x2ab430683851ab9) (w 0x311c49085df13a6 0x5cc22082d505ba 0x332428a89029293 0x357438383af0756)) (q (w 0x25462ef85d10c1a 0xebc6ae845d0f29 0x274c1c289510c6e 0x6cc22085df0952) (w 0x1a4a4c949143a 0x1e544384951854a 0xd4c6ae4963854a 0x95c1c2844d12d7))))) (q (q (q (q (w 0x5cc21a84a10c96 0x26e61c284cc84af 0x1224dfc1770f29 0x1e643e04049921e) (w 0x16f41f48c6b0856 0x35b23ccc2dd0b8a 0x11b43fe49c783b6 0x12742538d5d058a)) (q (w 0x2ac491449d92a2 0x248e1f581bb066a 0x258e463846912c5 0x33c4eecadb185d) (w 0x135428c8407176a 0x1064481832f0bc2 0xfac14381d503da 0x28a45da41ed8ffa))) (q (q (w 0x14640648adb133e 0xd6a064c5e109aa 0x1b8c2488a7d1b12 0xcd466489230dba) (w 0x1ff403080c91206 0x243c06780d70256 0x187c143841103aa 0x21c413683ff0802)) (q (w 0x32607d80f907d6 0x1b744b384911b15 0xfac0dd83351246 0x243c07d80c9063e) (w 0x21c413683ff115e 0x23dc0b9870707d6 0x1ea416281ec8193 0x320c36f86e512fe)))) (q (q (q (w 0x127438388f70192 0x326152887105ba 0x271c0ca81f10dbd 0xc5c4db80d30cda) (w 0xffc31180c9032a 0xfac152887104da 0x258c38388af121e 0x355c36f40c98882)) (q (w 0xb5464d41ed87d6 0x117423682911aba 0x274c4a487fd01f2 0x9b40ca89b701ae) (w 0x192c383844112a2 0xc5c1f580c91242 0x225c4a441ed83da 0xc7e32589510e0e))) (q (q (w 0x7840308c97080d 0x1b8c0b9897f0cc2 0xc7c07c824f0dbe 0x14840dd89c91232) (w 0x31b4637826d1206 0x7b447b844112a2 0x2484325870707d6 0x2364150888b0192)) (q (w 0x11a43ca41ed84ae 0x7b64a881ed118e 0x101456983ab1ab9 0x5cc220880f06a6) (w 0xa84064888a84af 0x1276150888a863f 0x7b4490831f11b1 0x32446c41ed84ae))))))) (q (q (q (q (q (q (w 0x2484084888b0193 0x95e08581ed0c96 0x1d341fe84c90851 0x11042f1825703da) (w 0x13261a08902863f 0x1b7657485d70c69 0x93c357853f0bd9 0x1b8c47b856d0376)) (q (w 0x1b744818cc91aa6 0x17cc07080eb0e9a 0x1104383812b0afe 0x248416e89bf04ae) (w 0x12ec0f6852b0c96 0x22cc49384c88a57 0x17cc11c84ef08da 0x1c4017802d0afe))) (q (q (w 0x128c02985d7063e 0x1c1c295880f0e2e 0x26fc12b86550882 0x7b4325892105ba) (w 0x7b432589210192 0x7a2064c951093a 0x124c6c441ed8ada 0x2fac4db42578922)) (q (w 0x173c2ea8636863f 0x14ae064891c8993 0x8ec548805b08a5 0x16e55e83b50132) (w 0x2ed41b4800b1b75 0x2b0a11dc4d5046e 0x8ec197805b1566 0x104428c8c1309aa)))) (q (q (q (w 0x24742f082870802 0x8ee29588e90c3e 0x23dc295898711d1 0x21c448185970476) (w 0xcbc2cc8bb48477 0x178414384011462 0x114e26a891d0a32 0x10245c788b10b39)) (q (w 0x1ca4396897f0f0e 0xe346ae844508a6 0x13b42b5830f0a7e 0x146460984d5129a) (w 0x6340ca88f7010e 0x1df448e88af121e 0x23a442a826d07d6 0x8342d044458a56))) (q (q (w 0x9240ee84db07a2 0x304c649856b055a 0x22bc48788f709a6 0x34c33386991206) (w 0x1e1c1408b8f01b2 0x1ca439686c30cfa 0x2474457890f0e62 0x215413683eb0efa)) (q (w 0x2484222852b11d2 0x243c34c42499206 0x16d46b642ad915e 0x243c06c866d08a7) (w 0x18fc4db44d3915e 0x134e13684d709a6 0x304c2b583d10dc1 0x92432f84d311ee))))) (q (q (q (q (w 0x23a41f5877d088a 0x240c13688550a56 0x52a124c921123a 0x357450381350d82) (w 0xd9c3fe837702d6 0xa040678b8f01ae 0x111620088af121e 0x1afc6a4814d0831)) (q (w 0x1b644a0893f138a 0x6820a6c3eb0da6 0xe361c6832b0016 0x11140c6894d09da) (w 0x13541ff8623029a 0x22bc48780870a32 0x21541f584010822 0x24742f0826d050e))) (q (q (w 0x14ac47484870916 0xab46ab86ba829b 0xfac63a80d901a6 0x9240a688f704da) (w 0x21542cb89031242 0xab44de86d8855b 0x2484124814d11ee 0x21c41f589030476)) (q (w 0x3524652414d8b2e 0x1ae44bf8ce30477 0x199c49483eb0d76 0x243c4e4862301f6) (w 0x1acc42a81bb115e 0x23a4438826d029a 0x248a124c3eb0a56 0x19b41e389670476)))) (q (q (q (w 0x272419a80fb1376 0x21540dd88af121e 0x14ac474826d0d66 0x21540c9818f07d6) (w 0x21c40a68249031f 0x63e0c78870829b 0xa040ee80d907c9 0x1b7c37186d50cc2)) (q (w 0x21540dd88af121e 0xfac438826d0d66 0xb0c1e34193831e 0x22bc06c866d121e) (w 0xc446d38ce28477 0x26dc14086d30632 0x243c0c98cc90476 0x1acc42a81bb115e))) (q (q (w 0x14ac474887104da 0x27220c7c18f07d6 0x9b442a818f01f6 0x2e8c490418f90e2) (w 0x10640d9848d065e 0x250449f88410cbe 0x3ec06982810da6 0x9b429588e907d6)) (q (w 0x1e8a0c9c91d0a3a 0x14ac4748485091a 0xfac40d4249923a 0x6d426c82ad84da) (w 0x64c457890f0372 0x7721f2c8711206 0xa3c37186610732 0x243c06c823b0cda)))))) (q (q (q (q (q (w 0xf94156826d115e 0x9b41f5877d0326 0x24640c789030492 0x64e42a8871029a) (w 0x79c4a685830719 0x65447b8c1309aa 0x178428e8193031a 0x53448c818f1206)) (q (w 0x23a4200841110e2 0xa1c42a891d0a56 0x27b20a6c91d054a 0xa9448e418f849a) (w 0x19242c0818a8327 0x24740a6849c8317 0xdf42678c58829b 0x654390897f0eb6))) (q (q (w 0x1240a6423b862e 0x1c4035874c8093 0x434082874c829b 0xab629588e88493) (w 0x10646ae832f189d 0x17941f485d707ee 0xfb41f78d8886fb 0x2bba1c6c40b080e)) (q (w 0xe6621b810507fa 0xaa1f2c3ef1a91 0x1a74579402b80f2 0xfb41f783671716) (w 0x83c2d840798b8a 0xffe003886e841f 0x218c43983d115cd 0x18dc2f9815e888b)))) (q (q (q (w 0x12fc69884850b16 0x103c23984610bae 0x1374187899d087e 0x17ec2dd89390e8e) (w 0x169421687830f16 0x11143db814107a2 0x150442f840d10c6 0x21bc2f0824f07fe)) (q (w 0x2ec3c1440d90ce 0xffc05dc5410b4a 0x10b41e88044885b 0x116437840d049e) (w 0x21bc00086db10c5 0xb4a206c3ff0a82 0x2d444f281bb1a6a 0x1e0436189391396))) (q (q (w 0x21bc206878d0f06 0x13441ff8541049e 0x6dc27d4045808a 0x152c48441b78ae2) (w 0x96612f825887ff 0x4aa206c5f317c9 0xfa420380cf1356 0x1a2c227810b0856)) (q (w 0x1bdc4bf86ab0f8e 0x199442f87c10f72 0x218c25a8873030e 0x20ec2f180070002) (w 0x10b653a8485054e 0xd6c1f7806301b5 0x27d45278a4d032e 0x1d043a1897f03e2))))) (q (q (q (q (w 0x218c52c84c1059a 0x20ec26b80070002 0x10b41978485054e 0x52a222c18710be) (w 0x1e44269c13101c2 0x1a5c4038ce700e2 0x1f1c3f283e30106 0xd4c0b381651a62)) (q (w 0x114436844502c2 0xa9c41d800110c6 0x20e21684230766 0x1db405e869f025d) (w 0x1e42a88711080e 0x185c2ee837716e2 0x1d1c24c82bd0596 0x1efc373897f1286))) (q (q (w 0x216433287c10f72 0x21a406282cd0542 0x1044000886310b6 0x61c42f85fd090a) (w 0x20c00384b510e6 0x1f0437b86aa80f3 0x1c46da89f88107 0x109c2cd830b065e)) (q (w 0x218c2f188070852 0x1e402780610002 0x443183d10216 0x21cc2f9894a809f) (w 0xf445fd856b0f4a 0x178c214800110c6 0x11443285190216 0xa9c41d886d049e)))) (q (q (q (w 0x58c55340bd80f2 0x339c1a18057190e 0x1f1c3f282a10be6 0x2f40b0816702ca) (w 0x42c21484270ba6 0x178c0008863100e 0x219428c804f00f2 0x21b4153883b008a)) (q (w 0x272c16989e4809f 0xfa41978a4f0e36 0x217c0858429084e 0x219443384d1030e) (w 0x178c02785210a3a 0x13e03c82a71076 0xf242a684bd14b5 0xd5415e88350cca))) (q (q (w 0x257453e87b110e6 0x1c844e28bcb0dee 0x293c43687250e36 0x21a44328a59008a) (w 0x218c153883b10b6 0x2f602780070002 0x5c44f838f015d 0x5d4005834300ae)) (q (w 0x1841e087c719ce 0x201c1ad83551366 0x1c8453e832f1076 0x443182a70806) (w 0x1c30984cb1136 0x109c19780bd009e 0x1e42f1842907d2 0x2632062c18710be)))))))) (q (q (q (q (q (q (q (w 0x13bc44f802d006a 0x132c05e80c5061e 0xfa42eb832f13ca 0x1c3098429084e) (w 0x13c03c82a70bc6 0xd6085818710be 0x362438282711391 0x373c3a4848b090e)) (q (w 0x216c43488670f42 0x443183d107d6 0xd442be8418809f 0x25fc49f840312aa) (w 0x15ac65587830f02 0x21940278c13059a 0x1940318045049e 0xd443083eb14ea))) (q (q (w 0x1144003800110c6 0x1e601a886110d2 0x219405ec5211795 0xc044bb886719aa) (w 0x50c439807910da 0x4431800714ea 0xb4a03cc03510c2 0x27242e185c512f6)) (q (w 0x8c43387a1018b 0x26740ba812b01f2 0x1f1c4f282cd0fca 0x1e442f822700ce) (w 0xd4430800700c2 0x219c3d086f880f3 0xd4430800110c6 0x4be4f2897700f2)))) (q (q (q (w 0x61e65d8adb1769 0x27d40f18a6310ed 0x32ac3c687850d86 0x146426a8c130ad6) (w 0x1e40008863025e 0x25dc0228865049e 0x20e04189d8825f 0x2c24290855b0b61)) (q (w 0x8fc432856b0b12 0x78457a8d4f090a 0x1bfc36189cb19c6 0x177c03c88070e12) (w 0xd443087a10c92 0x279418088670376 0x1ea4363422792ee 0x26743b4840f0256))) (q (q (w 0x219452c895f10be 0x1f1c5e581750a42 0xd741ad83d3061e 0xc0443387a1044e) (w 0xd4430800110c6 0x21b44f2897700f2 0x4aa1c7c7e5025e 0x267443387c30046)) (q (w 0x50c3bc808310be 0x4431838f10e6 0x25dc01a8861000e 0x494609402393ca) (w 0x1e441fc8b8d081e 0x178428e807100d6 0x20c42f88670f8e 0x443181430ef2))))) (q (q (q (q (w 0xa9c01a8861000e 0x4744f282a112ee 0xfe4207411d8242 0x14843c88a5910be) (w 0x1f1c5e5807100d6 0xd741ad83d3061e 0x21cc18082270f42 0x21b40118121023a)) (q (w 0x21840008863025e 0x1c1668079006a 0x13c0dd8ab68047 0x8a01ac8670f42) (w 0xd4431404f8bee 0x217c21c88610002 0x1c6201ac023087e 0x122c2438271160a))) (q (q (w 0x9c06d8abf090a 0x25542018d6f097e 0x25fc49f87471a92 0x1e0c3c0878b0dce) (w 0x304c2b58cab0f1a 0x93c166803509ea 0x218c003885b07a2 0x10fc42f83eb0002)) (q (w 0x135c011843910c2 0xd60438322804f 0x18dc2ad85d1041d 0x260a03ccc391612) (w 0x4761f5892305ee 0x3f407d897f0c29 0x15ac6a78ab10ec6 0x1214245848700f2)))) (q (q (q (w 0x219c3d081bb023a 0x47c013886d006a 0x7544348807024e 0x218421f885f07d6) (w 0x443180230872 0xf0451a4027809e 0x1d042428d65097e 0x25fc38a85810316)) (q (w 0x114527886710da 0x201c013886519aa 0x218421f885f07d6 0x443180230872) (w 0x279401185f5009e 0x1c0a189e4804f 0x10fc42f800110c6 0x6011843910c2))) (q (q (w 0x44398027131d 0x2d0c3a08ce8800f 0xf0c19986768047 0x177c0008872804f) (w 0x20454f4001800e 0xd0424f8c30800f 0x116303865c806b 0x185a027c0eb0e39)) (q (w 0x19aa03cc4bf06f6 0x17141ba411d85b6 0x6000886e8243 0x2aaa092c3b71221) (w 0x145c601412f894a 0x71c33c420f89aa 0x4ac03a82a8838f 0x12cc2568832844f)))))) (q (q (q (q (q (w 0x26b46c68b7086eb 0xdee4978629074a 0x94466847706e9 0x2c721bac2c711ee) (w 0x2b5c2d1438f8962 0x2b3c4eb43a586aa 0x70e13881c287c7 0x108e46c8049118d)) (q (w 0x230a216c58102fd 0x12ac44d4445804a 0x10fc49644518bce 0x13b419085688933) (w 0x6bc28c84d5129a 0x127e1638000835f 0x13663ef84cb9116 0x13761a380590c69))) (q (q (w 0x356c38680e91041 0x20dc405876f0182 0x146415383f509ba 0x2a5a074c5e109aa) (w 0x146426a80e90862 0x10c6163888a81d3 0xee46ad84770fcd 0x27940858353058a)) (q (w 0x13540af8401125a 0x1364636865110fa 0x3bc4ee44ef8a32 0x59402d87e7176a) (w 0x17841e881c502c2 0x20f412784d502be 0x193c4438acd054e 0x21e4074887b091a)))) (q (q (q (w 0x31b4328887d09de 0x146426c8145111a 0x1d420e2c43f01d3 0x7cc5e844d984f2) (w 0x10e449644ef8b2a 0x16da074c0e9038a 0x3a4265405d80ba 0x71621c887a81d3)) (q (w 0x3032074c2a501d1 0x135450783270722 0xebc1f344cb8a32 0x3a615080e889f7) (w 0x420fec4af03f9 0x324474452b864a 0x144e289888a8a97 0xd041d1454d858e))) (q (q (w 0x15344f243a38b16 0x15462378bb28a9b 0x19c4d984150e11 0x4ac03082208ab7) (w 0x14f42ad87c902ea 0x21f411d89b5019e 0x178452e810b0aa2 0x10e4152854d10f2)) (q (w 0xb1c445824f032a 0x2794153883d110e 0x3a643d80e910fe 0x9402482c713c9) (w 0x3a62a6887901d2 0xe9a11dc3eb1b45 0x943f743a78596 0x12cc217453d8fda))))) (q (q (q (q (w 0xb1c46c454d8682 0xc0c2e0831e8aa3 0x9402088b88607 0x3a615080e8863f) (w 0x15a6236845d0021 0x224fc2a5093d 0x104424c457f854a 0x127c44580e90146)) (q (w 0x127c44580a3038a 0x65418140e981d2 0xa8407441c5862e 0x118c23b88c081d3) (w 0x88e07c82228607 0x52a24cc6d11071 0xb1c02440dd81ba 0x446d8599804a))) (q (q (w 0x3426c45a1854a 0x2f442b085271652 0x13540f981fb0b1e 0x2ed41b48946801b) (w 0x1a426a8abd0b2a 0x178428c817f001a 0x168420080e9050e 0x5fe0ba87e8801b)) (q (w 0x19c06785230fba 0x9ec11081c500c2 0x24d226cc24f032a 0x246c26c88eb08de) (w 0x23e43d584390146 0x7541638921001a 0x15fc4e7827b0b42 0x13661628000801b)))) (q (q (q (w 0x4ac027806b0615 0x163e0858c5a8a47 0x150449c894314cd 0x16c616289508b43) (w 0x127c49084750ffe 0x2e32006c00d1192 0x12d408845b79472 0x2602380088bdb)) (q (w 0x19f464187270502 0x17d613682dd0dce 0x2414745f78f82 0x1b9c004c26d0522) (w 0xc5c25f86390e96 0x12142fb862c8c47 0x43400e463996da 0xb7416d857a8c7f))) (q (q (w 0xa440e182948cbf 0x320e1c287000a 0x152a335c0e905ba 0x12a460b8677858e) (w 0x19e616a82a50002 0x2c6418fc31f1195 0xa9400082c70a96 0x9433b468b98da)) (q (w 0x10fc2bf88cb1172 0x19e416a868b0872 0x19da33cc2a70cd6 0x19ac33c857f0c86) (w 0x30b42c58c5c8cd7 0x2f0c3f8882f08c6 0x4163854b058a 0x127c2a54679854a))))))) (q (q (q (q (q (q (w 0x232a345c8b9004a 0x28c21c82a50d42 0x9416c88b88d2f 0x13b429f872e85b3) (w 0x23740c681d909aa 0x22e41ce8c750502 0x1fc402386c908ea 0xb0c641872703b6)) (q (w 0x413682c50572 0xa1c00285e1054a 0x19f436186e711c2 0x1f0412787bd0f0e) (w 0x18464b41d981d2 0x320c6618c7501f2 0x58421c857f04da 0xc7c140c24f05f6))) (q (q (w 0x19f40ec851911ba 0x1f0437b86e70d86 0x23720ecc84701d2 0x19c0178cc3181a) (w 0x3ac3e8812b0c36 0xcfc1ac431f809e 0xf3c03b8311007a 0x18447284f50fa2)) (q (w 0xf2c1ab844e867f 0xcfc03588150622 0x10e447285e100c2 0x175c0e6433f9196) (w 0x1e240e6c635068e 0x1bec4d6833f0256 0x20b430085750ae6 0x2db4242862b0c5a)))) (q (q (q (w 0x11d445c810b063e 0xb1415c82c30fe2 0x178415283890002 0x7644708287000a) (w 0x3416c88cb0872 0x5843718a7d0cc2 0x93c4a086ed05f6 0x3a4423869711ca)) (q (w 0x26b4351894e867f 0x18042ba857319da 0x2044315862d0b76 0x18721abc287000a) (w 0x174c2f98c5d0722 0x226c21384290682 0x42c1acc4390bc2 0x146446e8357090a))) (q (q (w 0x1b8c49c8787067e 0x76407488e10dbe 0x239412782d91196 0xcfe00688470d2e) (w 0xd5e07c8c830afd 0xa021e7cced1741 0x1d7c37b86c30cfa 0x15d42b986a3079e)) (q (w 0x18ac31685bb0c02 0x23741ac84851022 0x238414380050a32 0x2db2140c0e906ae) (w 0x4ac18f8789039a 0x78c17d806102c2 0x1b5c36a86610dde 0x2394127819518ea))))) (q (q (q (q (w 0x413683890d2e 0x3a42f08439054a 0x226c0088b6c839b 0x18b45e884850ac2) (w 0x16e41a0856b03e6 0x237426a8a3b0a1a 0x11d445c839d039a 0x1fc436481b30372)) (q (w 0xae4161872703b6 0xa041528001058a 0x232c21c833f06ae 0x142f081d905b2) (w 0x3a400688e1050e 0x152c423869711ca 0x541538679093e 0x208c29e41cd8cd6))) (q (q (w 0x11ac23782c51336 0x184c4a8846708b6 0x162c1d5817a83b3 0x7340ec867682f7) (w 0x76631f8b6c839b 0x9e20e6c1cd0afd 0x159460e41f383ea 0x253450381a1054a)) (q (w 0x135428c8087181a 0x21e07482870bc2 0x1c020eccb0f03b1 0x30ba0fac9b303e2) (w 0x57c2c18ae3030e 0xa9c07482870bc2 0x2cc2140c51d039a 0x35c0e242d98216)))) (q (q (q (w 0xcfe0088526863f 0x142a0dcc1b90719 0x7cc174435782e2 0x169c32c81af03e7) (w 0x13b419582a513be 0x3a414385e1129a 0x146426a84bb054e 0xba600981cd1826)) (q (w 0xa1c2f08ae317b5 0x62c006435981d2 0x73407482d505ba 0x3e468843898a3a) (w 0x10321e7c42b04d2 0x10365ec84ab1146 0x10341d18bc31065 0x23dc53881450c0e))) (q (q (w 0x10e430f849f0bc2 0x1ff40858ce6881b 0x29bc16280610fb6 0x1e1419789f5142e) (w 0x93c00585a3176a 0x29cc00081d907a2 0x5142b586330e0e 0x14646098c6d054a)) (q (w 0x10e4180840d09aa 0xa9c07482870bc2 0x103624f8015039a 0x6bc190801303e5) (w 0x108c265808706b2 0xa1c2f082a5028a 0x135424f82a701d2 0x10b40e68c130a32)))))) (q (q (q (q (q (w 0xe2c61440878c3e 0x108c00582a50a4e 0x1464043843f06b2 0x21e24f82a709aa) (w 0x51601280411175 0x21c47b81af919a 0x21e24f82a7081a 0x16fc14880f90c49)) (q (w 0x584373895d0c52 0x32ac4be878d0f02 0x73412782dd050e 0x15ac0748087001a) (w 0xc8621c82d883e7 0x5c417182ed1542 0x3416e862502c2 0x1642b581cd010e))) (q (q (w 0x1784074828709aa 0xa9c4248519076a 0x84c54041f383e6 0x8fc57880b10112) (w 0x123419088d48163 0x2c4312816105da 0x1645da80510016 0x23cc26a85191476)) (q (w 0xebc0f9891910a2 0x15ac2c183bd076a 0x127c15382870bc2 0x21c00680e905ba) (w 0x22d2028c369039a 0xb6202cc439087e 0x51446681f38682 0x14460988f700b2)))) (q (q (q (w 0x1460e6849f054e 0x4843108c9312a1 0x1d1c34e81830986 0x1bd41b386d11282) (w 0x2c4c2b986ed0dde 0x1427a897d05f6 0xddc47782dd050e 0x93c1e880511066)) (q (w 0x212402c80a311e6 0x7340748087001a 0xa9c24f88f7028a 0x41ba81108243) (w 0x1fcc3e982a5009e 0x4840b0816502ce 0x51446680150216 0x127c47b8059054e))) (q (q (w 0x11c445d4059839a 0x127c47b883300b2 0xe443bd405980a2 0x1c3427583f50c36) (w 0x146426a81cd0976 0x13ba090c43918da 0x231c2b081838146 0x10e415281211182)) (q (w 0x144043849f054e 0x164609851909aa 0x1aac3e64121839a 0x1f041c186f706ae) (w 0x20742b08c3d181a 0xb7424f8423116e 0x304c2b58087001a 0x135428c81a1039a))))) (q (q (q (q (w 0x3a41438051054e 0x2082109c3950bc2 0x2c00b8213054a 0xa1c2f081210342) (w 0x135402882a701d2 0x60a090c0590a32 0x60e28c84d5054a 0x1cd42b0838b1819)) (q (w 0x164028849f0846 0x60a109c1210802 0x63431c42d98ac2 0x169c19284ed0492) (w 0xa9c16c8659018e 0xb7424f80150976 0x1354043800d01d2 0x10440e68c130ad6))) (q (q (w 0xa94000843918da 0xcfc6ae42d98a32 0x100410982a505b2 0x16426a85190242) (w 0x14624f82a700a2 0xa9c47b81af06a6 0x9e44004059893e 0x149c2ca83f703f6)) (q (w 0x3a414380a30c12 0x146426a836d06e2 0x1aac1ab87da8243 0x16a401887c10dee) (w 0x215432c82e9187a 0x31b4152812111b2 0x3416e849f0976 0x304c2b5836d010e)))) (q (q (q (w 0x6840058013039a 0xdc402c84d50a32 0x3a414382a700a2 0x25d43e740138bc2) (w 0xbec24686f111aa 0x58402d403185da 0x15c04480b10062 0x8dc11884fb065e)) (q (w 0x149c6068ca30aae 0x10fc211881d0656 0x6840c3800b0026 0xa9c25d82870bc2) (w 0x21c00682dd093e 0x1441b6837101d2 0x304c2b5851909aa 0x60a009c1cd00b2))) (q (q (w 0x1441b880870c36 0x31b415381cd1826 0xc602c80130872 0xe45ad80c10655) (w 0x19642d384ed181a 0xfec63684dd0062 0x146460980130872 0x1441b6805909aa)) (q (w 0x3a414385e1010e 0x540e684bb054e 0x127c2c1896a8027 0x35740708b2c8063) (w 0x92431a8c5b0e9a 0x31642fa875e8073 0xf3a028c195118e 0xc3c1a08a1f0c62))))))))) (q (q (q (q (q (q (q (q (w 0x3ac028841f0b6e 0x17642eb84cf0072 0x135c2f0803102be 0x3416287fd0a3a) (w 0x407483890602 0xa9c42a80130326 0xc6208849f039a 0x175c2678b9700a1)) (q (w 0x17dc314403989ae 0x65446380510b76 0x1441fa85b680a3 0x135c01c815f0ad6) (w 0x3416287fd0a3a 0x4c07483890602 0x127c0e682a710aa 0x71446340398822))) (q (q (w 0xe2028c0cf01de 0x144018836906da 0x64c00082c50ffa 0xa9c24f801310aa) (w 0x13c2eb8b8c8063 0x1f6c3e180f90502 0x236424683f30eee 0x1ff402880310846)) (q (w 0x734180800d058a 0x40ca80e909ae 0xa9c42a80130326 0xfe40a64031893e) (w 0x1f6c027812b171a 0x12343bb83f301f2 0x122c24385328073 0x1f6c11083f30626)))) (q (q (q (w 0x14095852300c2 0x93c0ca890f050e 0xb143fe816b0b6a 0xb5462b837c80af) (w 0x12dc365864119c2 0x2d2451c83690b16 0x174c1fc805701f2 0x215416287fd050e)) (q (w 0x17cc134405784da 0x2aec60783ab02f6 0x88403387db012a 0x2c33d830f0066) (w 0x2e34207858b096e 0xe400680570b6e 0x178421188d902d6 0x65426b8015050e))) (q (q (w 0xb143fe8051049e 0x64c00080311232 0xa9c24f801310aa 0x16da019c1cd01d2) (w 0x135c2f083f50b1e 0x416287fd00a2 0x127c00988550326 0x1f6a01cc033054e)) (q (w 0x8842ad806102fe 0xe44638317038a 0xb143fe80510066 0x6540188919049e) (w 0x73442a81930002 0xc6009849f054e 0xce2288bc3002d 0x34c06c830508a5))))) (q (q (q (q (w 0x140ca81c50442 0xc5c4214039850e 0x2bc42ad87d680a3 0x17d4384835a80af) (w 0x17b4227800d065e 0x15c038806b003a 0x230c0ca8317038a 0x540e685e110a2)) (q (w 0x28c00980e9054e 0x15e03084110062 0x20240ed88a91359 0x150c5d2800d05ba) (w 0x1e3459f8d010a7e 0xae449c894112ba 0x1aec35c86c30586 0x1412781951986))) (q (q (w 0x7341e880e9050e 0xfbc61240598026 0x66c023821d12a6 0x17d464187270012) (w 0x1b9c143800505ba 0x16c5d3800c80b7 0x1c04522897f0f16 0x210c028835f0e12)) (q (w 0x73427a83d100b2 0x104400980e9054e 0x4ac000806100ae 0xc4085816b054a) (w 0x1fe418f895080af 0x127c15388511186 0x16e01880a30026 0x1fdc3f683170071)))) (q (q (q (w 0x93c2bf8087858a 0x15c02d81cd01d2 0x1ad411140898026 0x1d2c336842b0dce) (w 0xfbc197804301aa 0x224426285c507d2 0x5946d28a6d1386 0x22442187e300a2)) (q (w 0x142f084f507a2 0x4c07482a7050e 0x15e0e6805700b6 0x11c422f81f31729) (w 0x4c26b8057083e 0x1a1c44940578062 0x7144a8405b87ea 0xa9c428805b1186))) (q (q (w 0xc40518013093e 0x348202dc057019e 0x16ec2d284df079a 0x22a44c988110d46) (w 0x15cc4ae89390f0e 0x1bbc37985310aea 0x1417d82ed0dda 0x22616e824f050e)) (q (w 0xe618b80390afd 0x2240b287f70fda 0x16c1278013039a 0x21c00040b181d2) (w 0x2c424281d901e2 0x73402b80e9002a 0x93c01880a30026 0x16ec3da408780b6)))))) (q (q (q (q (q (w 0x1d6c45488091326 0x121436986d712ba 0x65415c85b518ea 0x3ac00081d904da) (w 0x1416e808701da 0x33c0748015050e 0x28c00981cd00ae 0x2052043c05b0062)) (q (w 0x46407080eb0066 0x1fb2019c6430746 0x25441628033038a 0x4c24f8087001a) (w 0xce02b80cf0062 0x1022043c1651385 0x43431a83e91302 0x3ac0ec86eb090a))) (q (q (w 0xf4404387e301c2 0xa9c019884300a2 0xc40518013002a 0x73402d8057019e) (w 0x394343801c8067 0x15c01983f501e6 0x1fba019c0310146 0x10407780f509b2)) (q (w 0x127c2d8405789ae 0x21e0e288b680b7 0x1f3469e83450605 0x21c012896100ce) (w 0x29e40f181b300c2 0x65463a86d70cc2 0x3ac000801d04da 0x16c29e80ed01c2)))) (q (q (q (w 0x15c40e80cf049e 0x4c153803301d2 0x2352058c0310146 0xa9c02b80b1088a) (w 0xcc01880a30026 0xc0c0a88a8480af 0x1ddc00686430296 0x1f3407c896100fa)) (q (w 0x16403080670256 0x28c01288c30bc2 0x278c0b580e9039a 0x15c012805b0a7a) (w 0xa9c0188033103a 0x2c63c18d0080af 0x3065d28ba70a7e 0x235445b824f0071))) (q (q (w 0x73440e805711a2 0x28c00980e9054e 0x1fba01cc0330062 0x127c4a882c508ea) (w 0xc401980390082 0xc600984d7054e 0x1d7c62c85c1149d 0x40ca85f50e4a)) (q (w 0x20740098bc7054a 0xc421c843f0846 0xce07482a7093e 0x8fc13481b30c31) (w 0x266429f83b3099e 0x25430e815700ba 0xc0c30581330b06 0x1124094899703fe))))) (q (q (q (q (w 0xf445ff8bf50a3a 0x73414385e10782 0x108c40e80e9002a 0xa9c24f8439087e) (w 0x14fc4b940398026 0x160c30e874100ba 0x7fc181860b0a6e 0x15e0128449132e)) (q (w 0x4a402b83dd0605 0x17845ff8bf50a3a 0x4c00a80e9050e 0x10fc2118025039a) (w 0x16202bc49f0872 0x1402b83c5011a 0x3f407d88bf050e 0xfcc3e187cd0072))) (q (q (w 0x3e4162853d091a 0x65407481cd0eee 0x9400982a7103a 0x127c21c843f0846) (w 0x2341278056811b 0x14f43e187cd0072 0x1ddc16283f301f2 0x12340748025032a)) (q (w 0x10fc211881d039a 0x4c153849f0872 0x108c019802513c6 0x127c0188439087e) (w 0x108c01289e28067 0x127c0188439087e 0x84447183028073 0x1f345d28567197e)))) (q (q (q (w 0x14f4030806702d6 0x135c2cb82c500b2 0x34153881d0026 0x10e421180250066) (w 0xe4018843f093e 0x62c5bb8d648073 0x9401c8bff0a3a 0x10fc2118015039a)) (q (w 0x3424f80310872 0xae428440398066 0x31643af86e70586 0x141c48a0b099e) (w 0x654074826d050e 0xf4406040578026 0x34c06c805711aa 0xcc00681cd010e))) (q (q (w 0x10fc211881d11a2 0x2f1c18b82a7093e 0xc421c80390026 0xbc40ad400d8afe) (w 0x209c4e840138126 0x39c09880138026 0x15a46d983088063 0xe600b88a08067)) (q (w 0x15e2368db308ba 0x1ea01cc01b0071 0x15cc28040598a82 0xc7428389e080f7) (w 0x16618b8058810f 0x23624385ff1289 0x3082051c5c513d1 0x2e0c26040c1890e))))))) (q (q (q (q (q (q (w 0x2f0c225803881cb 0x3a64bf838c81cf 0x48623184770071 0x53622f84710071) (w 0x1eda0a8c4ad18b9 0x5dc240415b84f6 0x57e1b88369099a 0x146a0bdc6510bf1)) (q (w 0x5fe12585450332 0x4720c1c1bb1251 0x178c54a411d85ae 0x62e02d87e2830f) (w 0x214424284a91409 0x68656a8d628337 0x7920d7c4b71a8d 0x12d458141cd896e))) (q (q (w 0x15fc163885483c7 0x2154163897683f7 0x3b607680008423 0x10e42cd852304c5) (w 0x59c3f187c50216 0x34401816102ca 0x5c438e42138bc6 0xdc4255829a843b)) (q (w 0x88e13a80008443 0xd9a009c0130001 0x69c00042318d4e 0x3d607a8000834f) (w 0x211bc2850001 0x3c400040e381c6 0x926141800081e3 0x213ac29d0001)))) (q (q (q (w 0x6a4000427384e6 0x6b60d680008353 0x213cc27b0551 0x2c3400042818566) (w 0xa1633980008507 0x214dcb390001 0x274400041898312 0xa966518000853b)) (q (w 0x1a82154c7130001 0x8bc00042b384f6 0x85613d8214845f 0x216ccadd0001) (w 0xb3c00042e39026 0xba63f08000859f 0x201bc0370001 0x9ec11341938326))) (q (q (w 0x83e1078000844f 0x22f2000c0310001 0x882018c8c5001a 0x32a41ae427b886e) (w 0x3ac6b542ed83c2 0x118423980388603 0x1904022863c860b 0x9446740458bca)) (q (w 0xc742d043138062 0x15044a188d3135a 0xc861398236863f 0x7aa192c2bd074d) (w 0xa2433641eb896a 0xe143cb428989b6 0xb6c529433f8896 0xafc39d803f00ca))))) (q (q (q (q (w 0xfe13681bb12b6 0xa9c421888f117e 0x14840bd4359918a 0x8f4263436d97c6) (w 0x22dc2f18d531192 0x11041b688bb06b2 0x15fc46282a71086 0x170c1694359918a)) (q (w 0x1221b6c9cb051e 0x42c2174049804a 0x7b616e81ec86eb 0x23621bec24f19e1) (w 0xb1416387ef08de 0x344a1c1c8d70afe 0xb7410185bf1916 0x80c3b38d128713))) (q (q (w 0x1c9c2b683918dc6 0x6ec48a439585ba 0xe9e15388d68747 0x235a115c2dd0455) (w 0xed60b587ef00b6 0x39a1dec2a111ad 0xb5407c8c45035e 0x1e343738a1d0526)) (q (w 0xed41c188cb1956 0x9b400688cf0376 0x181c4d183bd10f6 0x235412788d711b6) (w 0x334a149c3a7108a 0x3324371878707a2 0xa4c2b58a8d05aa 0x3446788d5049e)))) (q (q (q (w 0xe9c42283831196 0x190c4d183bd10f6 0x54a149c8d711b6 0x23f446641538c86) (w 0x181c321829302a6 0x235c00688cf11b6 0xef443d83a7108a 0x2f8c4ef872282a7)) (q (w 0x193c35e88cd0a42 0x1b8c46a86610ece 0x6ec0a98727072a 0x3446783bd10f6) (w 0x15441d3884511ae 0x33220a9c8d70afe 0x99a149c1bb0722 0x9c408042678446))) (q (q (w 0x13c410b803a8723 0x172c5be41ab8356 0x8961128690842f 0x2ca1dac0430ce1) (w 0x9e21dec29b00fa 0x148402043c585de 0x214a1e6c64f0bf2 0x16e10882e500b6)) (q (w 0x18b2172c49f10a5 0x214c2b6861f025a 0x92c106859e825b 0xf3e13589e88497) (w 0x2da1f9c10d1a79 0x31cc6b143f78d82 0x1f8c21c8353180a 0xddc115821302ca)))))) (q (q (q (q (q (w 0x210c41f884d0aaa 0x834108861300b6 0xa4407c8c64841b 0x11ec635832f0b7e) (w 0x1e343c086e712ba 0x214c19b820d0b3a 0x212c2b6861f107a 0x33c109420d87a2)) (q (w 0x836150820c8457 0x10d40c382e70699 0xcbc0fb41878bc6 0x914655878108f6) (w 0xd520fbc56d05be 0x309a122c3110792 0x207410842df8bc6 0xd36166804885cf))) (q (q (w 0x359a1fcc05b1086 0x42c40783fd024a 0x21142f1835317d2 0xfe600687e307f2) (w 0x21142bf82d10091 0xb4602d8843034a 0x61e0068371030d 0x2112168c2d10fc5)) (q (w 0x128c006884b0336 0x5cc1fc419b85a2 0x4940ae419b8336 0x66e0cd885285a3) (w 0x66e0cd846f0421 0x10ba1fcc03d0719 0x44e2f783fd0226 0x11f4360838b01b9)))) (q (q (q (w 0xe2e2bf885281bb 0x267c0a482130789 0x58404a810b02ba 0x12c465984c50f8a) (w 0x32242ce414987a2 0x1e1c4298c2d0ad6 0x21441e881490e8a 0x11dc6b184b10a06)) (q (w 0xe2c16287e308c6 0x211442a819b108e 0x16c42182e50092 0x33e40fb820c8293) (w 0x212c096856d090a 0x1cfc4ae8853001a 0x16c4218049108a 0x7dc15c820c825b))) (q (q (w 0x124422800d1096 0xb9409684bf090a 0x16c42183d109ae 0x52442b819b108e) (w 0xe741c6412d90a6 0x148421c8b5e8293 0x2114096885110a6 0x215402d88430092)) (q (w 0x8da096c97705ca 0x32c4273419b94c2 0x7ea0fbc56d0b7a 0x14a42f1843502f6) (w 0x214c0968597001a 0x26b41f482e082f7 0x1214247848905be 0xcdc1ca81bf0c46))))) (q (q (q (q (w 0x20fc42682a1107a 0x24ec2a1817f0822 0x16c42188570ada 0xf44006884b09a2) (w 0x5fe21c812d1092 0x8440bf86431419 0x14a41c5817b108e 0x165c429800d0bc6)) (q (w 0x4b4424805b00a2 0x179c5bb81e282f7 0x214440186490422 0x20f20bfc85302f6) (w 0x1d7c20882a10bea 0x3442584d109c2 0x16c421812d1092 0x212402d80510716))) (q (q (w 0x5fc42b8853025a 0x2e740508cf2837f 0x9b42a987750ee6 0x188c197847e8143) (w 0xcdc05083c9048a 0x213421c82a1107a 0x16c4218411107e 0x212c09688490c26)) (q (w 0x1e620fdc857001a 0x9146a4832f09ee 0x9b45ea87270a66 0x213421c82a1107a) (w 0x178c02d8843107e 0xaac5c0800d1096 0x1d7437389cb138a 0x7ec367875f0eaa)))) (q (q (q (w 0x1440df838b0332 0x5ec108805b1086 0x212c096884909a2 0x5fc42b8853001a) (w 0x33a41158a4c8333 0xe2c150883d0142 0x1d143678d710416 0x1c0453e897f1272)) (q (w 0x214c006884b0332 0x5fc42b82110c26 0x144421883f109a 0x5ec096884900b6) (w 0x5bc23681a080a3 0x61c0bd88510caa 0x214c0288847086a 0x29da028c05b05ce))) (q (q (w 0x1440c5405b82ca 0x346af405190a6 0x6c430e40a18f2e 0xa24366412d958a) (w 0xaca0bdc287000a 0x5fe6db83a70976 0xc440f803f0afd 0x940208145117e)) (q (w 0x14414380050706 0x119c40f403f82fe 0x186c41889648083 0x179c0f141458abe) (w 0x20c40a28681103e 0x1220a2c55f0c36 0x25740be41438286 0x63a0bec56d1396)))))))) (q (q (q (q (q (w 0x841da417f80ce 0x36a0c5c35f06aa 0xd7c1aa80210086 0x232401288da8043) (w 0x442958bec804b 0x63e2e8861c8087 0x177c54280e7182d 0x305431440e78c86)) (q (w 0x18c025835a8333 0x6c60b881e48343 0x7d20dfcb9b05a5 0x32445e041e3862e) (w 0x7d62f38c7303b2 0x4b2029c05303d5 0xb343fd412d8c8a 0x4b40c9816b03f7))) (q (q (w 0x36dc00585d3046e 0x14e08680530256 0x64c32281451321 0x25642ed8052825b) (w 0x12d40a9405382a6 0x15ac152860e828b 0x29b41f8852d11ea 0xcbc32e81610376)) (q (w 0x324464a89010bae 0x7644ab842703ea 0x14c48b824f028a 0x36dc086800b002a) (w 0x179c13a888912ee 0x255a005c4bb02a6 0x14e1fa8c61071e 0x51625081731929)))) (q (q (q (w 0x23140a2800b11cd 0x2e0a9810d00a6 0x2b46b2808103f5 0x9343ec809102ba) (w 0x125c2604053847e 0xb34010414599d2 0xde46a48311017e 0xaf424c894312fe)) (q (w 0x25fc4fa82cb071a 0x1d2c3a087430dee 0xf448588a7028a 0x6d41a540bf8c3e) (w 0xb342be824105b6 0xaf41658319178a 0xe345c08b2311a6 0x5161b1897f1286))) (q (q (w 0x57405a825f1ac9 0x32cc1e087d90122 0x51405f41f5898a 0x2fe2cb803d1216) (w 0x29a029c05305f5 0x2443ec824d00ce 0x14c16a815d0116 0x1bdc34780bf0786)) (q (w 0x540fa874b0e82 0x14e4bb8153021a 0x4d405fc3dd0f2d 0xbf40098091016a) (w 0x59c3fd87d90536 0x49c094805302ca 0x231421b88e7002a 0x54c13a88890866))))) (q (q (q (q (w 0x54c00584b5025a 0x32ac4b482fa80a7 0x36dc3c38051049e 0x13143a587450dee) (w 0x11e2096c91707a2 0x20409a841b070a 0x1f64035834f0026 0x5840b281670ff6)) (q (w 0x54309865d025a 0x4b647384b5021a 0x176c57c8af7046d 0x3594217805f0102) (w 0x1e5c0ae83430d96 0x118c6db806b0122 0x59c3fd87d908ee 0x43400a816102ca))) (q (q (w 0x18120a2c6070bce 0x244028815d049e 0x1a343c541f59b6e 0x22c2b580a70f96) (w 0xf5c16a815d0c82 0x94c1e8805100ce 0x4340fa87d91b6e 0x181c48b83d10bce)) (q (w 0x14c0968193028a 0x10dc4738433096a 0x2c09381530016 0xa6c5fe829c8017) (w 0x1bc0284053932e 0x22e0dd8a4880df 0x1af2053c19503c5 0x1c0c66887551396)))) (q (q (w 0x34082859a821b 0x117c00b41058872 0x12cc0a8412d88e2 0x5464c58cf2828b) (w 0xc1a0f1c4750605 0x46421541f5802a 0x10cc20f88ad0bc6 0x54185830903ea)) (q (w 0x3304393874e8233 0x1dbc39e85df0376 0xa840288215079a 0x1e5c05082a7087e) (w 0xc3400e81190ea6 0xdac1b9836f03ea 0x8cc74d002a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,631416521395998294261552521268),(1,1153061707440439407),(2,1491011),(3,72845455256526777952116878),(4,93694924242954495960981525),(5,9408956451672380063796),(6,2040039),(8,119860593524869),(9,5172564143276018026594486747013172),(10,163),(11,119860593524871),(13,119860593524883),(14,131951194325124),(16,99134868993724749696901138),(17,4612140935321771155488),(18,1144053407936053374),(19,463924093235265568),(21,4828476134962264234462901205556925385846882309),(24,14227914836),(25,8301962684104816435334),(26,1040455223410811063),(27,4888650045273899197649841059971124),(28,131956026753228),(31,1139536065151549495),(32,139104865755350),(33,72846340952475784269037701),(34,631424382291869186307911303358),(36,8322211925),(39,7969714102104635875461),(40,1376296),(41,5172611198900231597101911209214004),(43,131956496515229),(44,572025879736918101),(45,4169401056556021424148),(46,5192905997880718362548362532225206),(52,1139543212379906260),(55,9195020328),(60,114860939934234693262360653),(61,314470925711982435748956061728),(65,38388006895679899986894865),(67,37783433377473435775156301),(68,314470925859569906832485195808),(69,31132791649410708484202504),(70,4612172460519565484112),(71,262472304688200871703444946960),(75,62871780364736985262334088),(76,9076838540038198648975),(78,1148538315932745878),(80,119860593524838),(81,1396185709043703846),(82,1896059428286267400),(83,3726679198785985650705),(84,8191327264458080379030),(85,12654930343813439741990),(88,1873559574641508393),(89,8892262985418631422092),(93,4612194980716322881584),(94,1148554810352247000),(95,9150670547930928742545),(96,436899197472735254),(97,1085494519158989007),(98,3800421130838347161622),(99,1085494519158907076),(100,138555177050236),(101,842261101785809036),(102,7748474768760792842387),(109,1918587496001439842308),(110,9298167936027599306900),(113,10000425012),(114,4685968444013859553312),(115,1148557009912463550),(116,15385061985768746156038),(118,10537312308),(120,10000310324),(122,14295408692),(123,69218862224589580804358277),(127,4169401036213244305413),(130,16711868563),(134,38387195256953955764576297),(136,8523395679932774629508),(137,999917328065290387),(138,9076798001593970188423),(140,7858970574622003527733),(141,7261637493191042687327402715832418),(142,1751958533391704108),(144,139104328728733),(146,15436669071),(150,139102516789383),(151,77380661380305078804144288),(157,118210050556051),(159,549711270947254737214635131022),(161,572010484829167671),(162,1008928926507565152),(164,983027153798351774229889196038),(166,139104328786126),(167,68007870329103000978653317),(168,123624471543818437576171552),(169,1753174),(170,3023159),(173,10470006837),(175,633901470742785173434417152207),(177,76774980719650129333895310),(189,49183585923077543432724233529443106820),(190,15237582624166085378086),(191,279245719435739153),(192,9445818456959444779153),(193,10920981455022487576612),(194,123708883886237),(195,136904298946775),(196,77077913330979720786182196),(197,123624766480033544593907730),(199,140754468831459),(201,16912449588),(204,38387896287285699708321854),(205,12544587701021825335348),(206,8597155632980245651604),(207,136904633532470),(208,1477218063924649991),(210,1121528813736173783),(211,95118829854772),(212,125905692565556),(213,69219341984059481622904965),(214,125905155432500),(215,77078245480468785201938582),(216,999912929481638033),(219,13208377720165357707305),(220,841831266384576178145414406164),(222,2150190453584585897409895756611588),(223,11474338738489728098345),(225,767554863178799545422083964932),(226,454910295165706260),(227,12618969110134265290759),(228,41875083675048617705681449295421735048),(230,9408771827179080302737),(231,819750800968704134),(232,1035927981531660455),(233,1035923583082487942),(235,38388006967746293205286953),(236,72544072572557683257000068),(237,11437553313092724973609),(241,139102046625876),(242,8191286718314249896081),(243,1085497268072390820),(244,38387453520386983515840553),(245,140202229817542),(246,4685981958111746252841),(248,229254953082916),(249,127008090284239),(250,108311694327940),(251,7748766908019974302307960992096339),(252,1148557009174143191),(253,16644276349),(254,9408825870374608806038),(255,102266259734690),(257,38387896273771049448300582),(258,1072164276793168497290850508841),(259,72846304058987637320040653),(260,4685981958111276490793),(263,1085494519158644788),(266,616566985794377865345715175477),(267,1148548762098712766),(270,972859992817410181),(271,115154353777909426801123369),(272,9408947489558740271319),(273,12013690932),(274,33854018585804027250180135),(275,614083548195143307569361199157),(276,139652271947829),(279,139654620241972),(280,2150173129678328833665702167805968),(283,97867541938228),(284,549710667369788644338594611334),(285,563012082606989397),(286,9408979023553701355727),(292,11074183220),(293,202317723713581),(296,7464738912279247243005853398540305),(299,314468810017979611403778146310),(300,1085469776657268881),(302,67103315912816914985099409),(305,609136020532996765649785241748),(306,1116972981668618372),(307,7859020123015071555636),(308,1071984270166769830),(313,12550823988),(314,1499188),(315,9076883578784258318534),(316,136351657033781),(317,9408947489559142949079),(318,382851053672497160),(320,118211795779636),(321,118208037281844),(322,7748326147773932134452),(325,446469242895869996771437017549746372493318),(326,124825649622825273462874167),(329,38387453520365542569320489),(331,140204713058533),(332,571997517233665424539738456211),(333,77077913128302342915104820),(334,9408623198495906701364),(337,572019281996030039),(340,633902378285772162791220944948),(342,16912449632),(343,999917328870719671),(344,72846082598948770449334408),(346,218259904036963),(347,135802438246557),(351,31133566489226846711226409),(359,76473007717344430653481012),(360,8486502182437828952214),(361,13208332681418425950249),(364,1121513419298078772),(369,8449626711987856973876),(372,1031422182813761588),(373,7010550964266418225297),(374,54504352029562670621589363097424175112),(377,76774980719648480066453646),(382,72845344589573134576918664),(383,34155290719943310015012869),(384,7231862353554427674757),(386,131955691208861),(388,896305396087570564),(389,950348591616016516),(390,124804368744580),(393,1139537163924963430),(399,567611759503734255396903468784800263159852),(400,102815344263220),(401,9408924972111030304974),(402,224858517356590),(404,125358554316997),(405,116561924366468),(406,9408807865323961450646),(408,436896997912608790),(414,6715317451105015078933),(415,136354408833230),(420,126458200178887),(421,2287643989510319243286),(422,5839167517),(423,77380661375799826956157078),(425,16711901399),(427,114358941220999),(428,76473450434695294607851575),(435,15053020595190753755202),(437,923326993851793540),(438,1022632168001088806074351689766),(439,932334193106534532),(441,986377388634980484),(442,1108007568553951430),(445,34894767858756870265132534910787480476180216758316),(446,13577375657532226019369),(447,31133049903827740552118294),(448,15385070990219155111948),(452,572017632728244262),(454,12544263398417475207174),(455,1148554259388358860),(456,10256777044790457065478),(458,4685981958108659228710),(460,140202833797267),(461,1657386791655301168),(462,14647097636781151133702),(465,4686022494356817502249),(466,61151141045592451034640000539163131952),(468,12101573072442370629639),(476,1076479072627450006),(478,5172611198598000142198253915512884),(479,72846562295392469364818062),(483,1819512527802261548),(487,1396214299298816038),(491,62128917037073),(497,115465624213973144219402310),(498,186922681606163),(504,34156213151733582917926950),(505,7932991755690523558023),(507,64080743172415903786737800),(508,12544394014352011280404),(511,4612235513112969232461),(514,9445746394417134674080),(522,15975119085003753037832),(525,7674566190327542120583),(526,139654889193525),(527,972895731307806868),(528,876598),(529,138552828133500),(531,999917878962077846),(536,138550679355445),(550,9445881502405955821775),(551,1108004270018969747),(554,32039670540121858879045636),(555,1148550411634647175),(573,15237582624166085443646),(577,193520556818461),(586,311992929976338370547801489474),(589,1148550411634614491),(590,138555176222774),(591,2039933),(604,2271904730338006202848682145497134),(612,1153061708313116851),(617,87971467518092),(621,2150098843603716459575852614696964),(625,126457864577158),(636,77078356133924276428005582),(638,9408979020804720935127),(639,4169459609947844509728),(640,38387453493361538668937248),(641,1148557009375387855),(642,17046683732),(647,1148557009375387810),(649,959366784509984821),(655,99143944944950097314693188),(657,4381522934052738601692297142878353),(658,1860043277530087462),(661,1031444175261311109),(668,1585336895406874711),(669,186922815889476),(670,1139528367697264668),(677,138555176222816),(678,9076838533990616522902),(679,37480832969673354212917292),(681,13429788193594314162220),(682,37480722248663321169739820),(686,140754603188429),(701,311994441502579288907440308268),(703,2039860),(708,1153061708514443439),(713,32038969428721473016610820),(716,5839167541),(739,1909593318791725106),(750,193522570109007),(758,9408879927867479441540),(760,841831266384576189692098166788),(769,8486204891529061244949),(776,1121518367436087446),(778,841831266569075158925791346694),(786,8818584112558756855958),(791,67405252188283597323616392),(798,1153061708313116862),(815,274854729019061315146927759404),(816,3481897),(817,1769950938648330244),(818,1720444885033271351),(819,1787965337157812228),(820,136904230830134),(822,1823994134176776196),(823,3318039),(826,229253879201812),(827,138555175993397),(831,38388006967750141495722032),(833,38387564223370526038982704),(834,3318029),(835,1040450275608510599),(836,8523395679932775022742),(837,1121519466745430103),(840,33854018585804027250196524),(841,3252501),(842,3186967),(845,140754468831411),(849,279807395833728110513388732462),(853,11806488217656794357777),(856,3800421137435886804999),(859,222108462727197),(862,108209781791927237838544937),(864,14228693133),(865,3547433),(866,307042983687519092713074475052),(868,1783483730447679532),(870,1819512527466643500),(872,14942340130748496445506),(883,3547447),(884,136354408882380),(891,3547457),(897,13134545706773861802025),(901,65289927088805083517845558),(903,14610298737421724516418),(911,3449173),(915,1396185707164639270),(917,131951865233461),(921,140754468831443),(922,9335034403677772824780),(923,16644276277),(924,71939609662750368669941926),(926,1026900988382969956),(931,3514721),(932,463918596079878212),(934,1134987379439861884),(935,1143994578694602878),(939,1878060425020088388),(940,14021056788619625930829),(941,3481957),(944,9076870067985174544455),(946,77078245480472634096861318),(947,3481959),(956,4685936918815998140457),(959,32644797613767974040444964),(963,3481969),(967,1148557009912447183),(969,13134568224770857803817),(970,16912711733),(971,136354073264332),(973,38388006882169101574660118),(974,77380144857964065217847501),(975,1657393389933207569),(993,10804756496),(997,1657386792661942313),(1013,1035947775090065607),(1026,307042076661112988414421516332),(1030,1396198901304148006),(1031,15101255878),(1035,631425591586668718407550746814),(1036,9408947481311798935702),(1039,139104865665236),(1042,26297162157932335384018966),(1044,7047444454062500708488),(1045,12101573074643205824517),(1056,1396163716931960851),(1063,13245334270803194994789),(1070,1540300897656692758),(1077,38387195049768031000723464),(1082,1108005919353659542),(1090,314474552821487180410968883246),(1098,631425288912419899384035377314),(1100,9445881522749001416894),(1102,1130507972356915350),(1106,2695489),(1107,67),(1108,1720444883154198590),(1110,136349240836228),(1114,1139536064413335652),(1137,7637744768020833730696),(1144,1148557009912471759),(1150,633901773896041289189075361833),(1158,972863841108107399),(1170,138553766740021),(1173,125354795368501),(1174,1139528367697477686),(1176,1540282755446382614),(1177,77077913376038260135559344),(1179,999919526551462038),(1182,1148538314254688406),(1183,3383639),(1184,3383607),(1185,3416445),(1194,186922815889428),(1195,9408839395470833500310),(1196,140202229817554),(1198,3383679),(1199,13208332683068834242601),(1202,9445881516149313994914),(1203,12581143367518601535526),(1206,72240364842119498454966313),(1207,3137889),(1208,1148518522240155798),(1211,426024),(1212,1139537163856953397),(1215,3416405),(1218,1148544363783618662),(1220,15385147574503101579341),(1221,1441221702901375008),(1224,140754603188460),(1225,1720444884831944759),(1226,14905446623357811671084),(1227,8892267488468502978696),(1231,999885439275024526),(1232,1441182120482775072),(1234,3137905),(1235,122113314174696520581120029),(1236,136349441753140),(1238,262470492037476332793191841836),(1239,162730472669201),(1240,3579091732649252093984),(1241,1477234008655208465),(1244,9445746397715736666272),(1245,14647106643980540108804),(1248,186926976639058),(1253,3383655),(1254,1396149973305188390),(1257,1153061707440652496),(1258,38387564232374426289029168),(1260,14093884498192760496183),(1261,115465033918152339079282710),(1265,136903425425460),(1267,136903425425462),(1268,1396185707164614694),(1270,2287612460464636952584),(1271,3449175),(1272,4686035992510108131383),(1273,1724930340168548422),(1274,3449161),(1275,2892105),(1276,436893149017931784),(1278,1585320401457242144),(1279,14093884491596093481054),(1280,38387896201690914952200230),(1284,3449129),(1292,113260906021007),(1293,732948758531360015135107252228),(1294,1396149973036736550),(1296,4686022487209387999264),(1297,2695479),(1299,10920927384338698674214),(1301,14315123789751604518916),(1303,7932955736241568268438),(1306,9445818464106941382829),(1310,100067437764742),(1312,9187527987483609169974),(1313,1148555359436914863),(1315,8523409190731657134287),(1319,186923755413586),(1320,14093884496543895789647),(1322,9408839379524223475862),(1327,1711436586065436741),(1333,4169450602749797728288),(1334,4169419077552741859360),(1342,3481929),(1349,238057085599776),(1352,117661570228358),(1355,8560320698775009263749),(1356,10920927384338228887560),(1361,7748434238013413949587),(1362,67102135271651103980306574),(1363,594278926303732229409510375560),(1364,436893148481191968),(1365,77380144799411771631329440),(1385,9445746394417134698656),(1386,77380144799408473029337248),(1392,77380661366797577248817318),(1395,4686036006805302804528),(1401,93702007797182400056147986),(1408,1720444885033402430),(1412,77380661402821424854696098),(1416,4686035998008270110752),(1417,572010485097414688),(1418,1396163717401862163),(1419,1585336894333083680),(1423,235851754373152),(1425,186923755462741),(1433,9408965508355497582782),(1434,136353871487108),(1435,14094708658021262041135),(1438,2576128491667288936085707345477676),(1443,1612345298024325127),(1446,1396220891536703526),(1454,1333088032240345093),(1455,9335174030110970544343),(1457,972895727079120967),(1458,1878056575655616589),(1461,623989487689483388551901184148),(1462,69823657410009289765077124),(1463,1148550411634647238),(1464,2271899778577775274351287710793772),(1466,1819512527466668073),(1467,140204713058477),(1472,186923084324932),(1474,139104865599645),(1475,9150557956290641444996),(1476,31133566412661804285370376),(1478,8412688192243149996164),(1479,15089819494550180372486),(1480,1153060609002873019),(1484,14564368470),(1486,122408425186410819356295234),(1487,119688342092277903713206338),(1492,13577366650332836921392),(1494,1080987069898653895),(1501,1589797059492626440),(1502,1540300898462031959),(1506,277331515939669825596911108140),(1510,1589840495839526974),(1511,9445854497302006997205),(1518,131407076188294),(1524,135255031472338),(1528,62129655521297),(1529,609136020532996765652402487430),(1531,14093884491596093440062),(1532,202866405539872),(1533,4169459609949052469280),(1539,837764099563708551),(1544,9076770979996407218326),(1553,136349979156614),(1558,1148557009912447198),(1564,9445881505701805949078),(1568,9445881521099398504670),(1569,17114521813),(1570,5172633493308612027649046307143830),(1572,436886549397905416),(1581,9076770979996205965462),(1584,972894631594926228),(1587,1441205211233591313),(1589,1720444884832075831),(1593,999917878962151559),(1597,9335137996365948010660),(1600,1396185707164614678),(1601,1396185707164639254),(1603,633902378359608698477062373582),(1608,1130525566757953671),(1610,8191327264454791561351),(1621,1657386792662081584),(1625,23623114769),(1628,262463237744567271133242507268),(1630,1148550411634647206),(1632,11474338740137988890665),(1634,9076870068535266394247),(1636,11437445230550093045801),(1642,463926292795531305),(1652,193520556679200),(1653,10773132750418941878293),(1661,136905304703030),(1662,193521630584926),(1664,1657386792527724585),(1665,13429788191944442781740),(1668,262474118076930293647676858374),(1670,67102983902946036691419280),(1674,193520556703773),(1675,15237474527328594223145),(1683,1531279404482338836),(1694,7305658333200229924999),(1697,208915598770227),(1700,186922681647181),(1701,123155772080181),(1703,13208364209364596613161),(1707,229254953082962),(1708,17614218290707897049534109230584750124),(1714,140200551743650),(1718,222108462784558),(1727,6494042131851214160008),(1732,32039855016569794759639046),(1734,14093884496544566591535),(1735,1878056575655624781),(1737,16644235396),(1738,74357830281905344559440047),(1739,136354543026333),(1741,140204377366732),(1743,139654687866934),(1746,4169419077552741957661),(1767,4169428084752600719442),(1769,16913465397),(1771,3579091735399373602836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749243 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d408c82d91159 0x206208cc0150616 0x2032106c5e70216 0x6ec39e826d1982) (w 0x14410a870b0856 0x7d418682a70872 0x74050830b0612 0x46439a87970bc6)) (q (w 0xdbc1b5874d06e6 0x31ca00ec57f002a 0xeb419f40a18966 0x51625181448233) (w 0x13a0cfc00d033d 0xda4103404f82ea 0x81e2f3822083eb 0xc02019c1850065))) (q (q (w 0x34643418580e2 0x84e2f3827a8423 0x15ea0ecc01503b1 0x14bc5e242158a62) (w 0x8ae00688168443 0x12e2117c00d045d 0x14bc5b842458a62 0x97e298865e84a7)) (q (w 0x213dc9f10091 0x3402240018032 0x1164e089a88033 0x4a144c1750a45) (w 0x3c1de401382da 0xa961538050801f 0x14212dc25b00a1 0x98402841a38346)))) (q (q (q (w 0x95612a805084c3 0x14203ac07500a1 0x1b4028407380e6 0xa7e14f805080db) (w 0x742028c1cb00a1 0x7540e741cb83aa 0x7460ea81d2839f 0x14a20e9c1d50a59)) (q (w 0x75403b42a783aa 0x7560ea827880ef 0xdea128c59704a1 0x7445642798a5e) (w 0xaae11981ce803b 0x72159c0631971 0x343200ec8ad093e 0x45c4b882ef065a))) (q (q (w 0xbc42c6801885b3 0x242c00688fa85bf 0xb960ca81f085c3 0xace54c82b3144d) (w 0x1fec38783971709 0x242c163891d01ae 0x154c3c942e7838a 0x147c39083d10eb6)) (q (w 0xc5c17383651702 0xacc0de82c70e02 0x34c15c82c30d76 0xe743b880d91216) (w 0xb9e0e28b8f0dfa 0xb9c1b083c90a3d 0x1c0418b8b8f0dfa 0xb0c35d82b3037a))))) (q (q (q (q (w 0x36448580d30572 0xae415981a1038a 0x36406983171216 0x229c38086bb038a) (w 0x2e6446280d385ca 0x3660a9843711ce 0x5742e9812506e9 0x42c2f384b5188a)) (q (w 0x4400e41a182d6 0x742008c01b002e 0x1940f0401b8122 0x121419783e2837b) (w 0x41c081801c8567 0x33609b80cc8207 0x18da083c4b505b1 0x12d408582110772))) (q (q (w 0x11d42a541378bbe 0x170c5a68b3285b3 0x272c6a782d30ad6 0x3042169c1bb1282) (w 0xc9c20f42e797e6 0xb4616884268603 0x11ea0dfc1bf1991 0xc0e4ae8bf716c6)) (q (w 0x3c2183c3270501 0x1bb2184c12b03aa 0xfd4173430d8606 0x4cc603801c85cf) (w 0xc9e0ac815d0262 0xbd43b586c3144d 0xafe0dd82bf12be 0x15fc16382d91a95)))) (q (q (q (w 0xf2c40242d98d16 0x145c1ee805c85eb 0xb64473405d89aa 0x10641cf841685b3) (w 0xb5410b8760866f 0x2dd41e389cc842f 0x4a40574247848e 0xb3415e808e867f)) (q (w 0xd0e0dd8394811f 0xd7e235845b0021 0x57a0e0c1c10719 0x145c3ce415f87b2) (w 0x24cc51a889486c3 0xf6400843638b02 0xdae56a801086cb 0x4200dc0930035))) (q (q (w 0x721b7c459094e 0x3112039c06f00e6 0xdce2f484b505de 0x10921bcc2d91195) (w 0x18f42e98c9117ba 0x143a1bdc5e70c76 0xbf40084383802a 0xcb40fe80108717)) (q (w 0x102c06780dc83fb 0x274a1cec97f061e 0xe7e32384f9089a 0x4211ec23d06bd) (w 0x84c0af81771372 0x57e250864d086e 0x8f2109c0950021 0xc146423d8bce)))))) (q (q (q (q (q (w 0x734008400385aa 0x66a0e6c171127a 0x13cc276830f0bb2 0xa362e085248337) (w 0x238c10c838707cd 0x97a10cc081016e 0x96c05b425f85ae 0xfca1c3c16d0102)) (q (w 0x1b61a3805100da 0x28621d3c3390751 0xcb40ae889d0036 0xb4a00dc11706e6) (w 0x10a421385d3065e 0xbbc00d42d38bce 0x74611a81d08037 0x1db43e58d030b3d))) (q (q (w 0x63419042358ad6 0x6cc11981ff03ba 0x47411a8b32865b 0x93c17d82c905aa) (w 0x18345238010846b 0x6c44543738ba6 0x18dc2ea82e88037 0x12bc09a80128753)) (q (w 0x74602a81d0875b 0x7208ec11d1455 0x18c6c443b580d6 0x32f422b82aa877b) (w 0xf2e6a1828e878b 0x4430684ab0455 0x30c1e280370ab2 0x4240e6422b8b02)))) (q (q (q (w 0x3c038838a8213 0x126c1b08010801f 0x420e6c5810c9a 0x10cc0ec436188be) (w 0xf8e0ba82fc879b 0xfd421980f518c1 0x384075874e87cf 0xf8c10980b481c3)) (q (w 0x1d413080eb82da 0xfce1ee80108427 0x3ae13082fd01d6 0x118c01c84b304b9) (w 0xe600a85610ac6 0x976482870311f1 0x2a92130c23305e5 0xf7404a80070966))) (q (q (w 0x1e00a816d022e 0xf2425e815106cd 0xef41ae41178912 0x6340c2415186aa) (w 0xf4025830b03be 0x100c1878d8906a2 0xcbc217811307d2 0x1214244811702a2)) (q (w 0x12e00a810f0bde 0x118c00384770021 0x15d41218caa800f 0x1ee247807a821f) (w 0x44e2b982f913a9 0x1f40408d65064d 0x118c0754081802a 0x5840b387d900ea))))) (q (q (q (q (w 0xf0c2bb850081d7 0x84c3ec4117891e 0x22220a8c3c107a6 0x7d43cb4213853e) (w 0x104406941f58186 0x90e25a82de81a7 0x72a003c00703a9 0x2f446e422d845a)) (q (w 0xd0c33442f991d6 0xf6c1f080108617 0xd56166891c86a3 0xd7609284e3015d) (w 0x66212ac2551afd 0xeec31741998ada 0x198453e82ec8777 0x11cc230801085db))) (q (q (w 0xfb41888252877b 0x250c203840b0c2e 0x744517425392fe 0x74609282af0bb6) (w 0x2c220ffc01503fd 0x545b642af802a 0xa6e00a829a8787 0xac214ec0150539)) (q (w 0x5408842b1802a 0xa6600a82988223 0x22521f0c0151ac9 0x5412c43fb802a) (w 0x102600a85ec84b3 0x4a144c0150511 0x540294013802a 0x103600a896480a7)))) (q (q (q (w 0xd8a193c015064d 0x541964363802a 0x5600a83ac865b 0x43a14cc2990039) (w 0x5720aac1db02aa 0x3cc18041d183a2 0x2e6434381f50532 0x1e5a079c3f50822)) (q (w 0x2dc0928385013a 0x4944cf409d815a 0x42c1fe8131085e 0xeac69e88ac816f) (w 0x4c441480b500fa 0x6c40ab82f302c6 0x42c0b584b3012a 0x1f6403a8b85016b))) (q (q (w 0xe541eb891d0366 0x247c44482dd058e 0x240448b829f0e6e 0xf94025415791ce) (w 0x52424487d90e1e 0x12fc1d38cb3118a 0x242c45584330bba 0xd0c44483d10e6e)) (q (w 0x25fc3c686c30dee 0x1d1c3c289f50f06 0x27fa025c37d0f16 0xb540e8811b090a) (w 0x272c4ae804b0606 0xd0c1be88890f02 0x15b40b5810b02ae 0x245c4808737123e))))))) (q (q (q (q (q (q (w 0x238c04e404b91ce 0xf5c3ec808104b6 0xb541f080b700e6 0x5ac0d0810b096a) (w 0x12c2f389170e6e 0xbbc0ea409d91ce 0x12c04e87370342 0x29444b785dc8097)) (q (w 0x1ba449b8796813b 0x98c1fe8288816f 0x45c00481c08237 0x84c0abc2dd0e4e) (w 0x1d2c3a086e712fe 0x3ac2318151098a 0x247c480890b0822 0x374c39b8433118a))) (q (q (w 0x70614381d48343 0xce4199841501d1 0x32cc4fc874b0e82 0x19c1e9824d02ce) (w 0x1f64003873683a3 0x1e6e9890b03a2 0x240421988c50342 0x1ba409882388343)) (q (w 0x11cc113807300de 0x5ac085829f0256 0x55a037c73701de 0x1d2c3a086e712fe) (w 0x3ac2318151098a 0xa7c44482c7123a 0x242c208806f118a 0x11d46e9406f8e6e)))) (q (q (q (w 0x1c46240738e6e 0x247c0d0806f00e6 0x140c5c240079202 0x12c00387371ba6) (w 0x11bc6e9400791ce 0x482003c737000e 0xd1c028805f0136 0x7fa025c1231846)) (q (w 0x862028c2550196 0x1f4028825b0346 0xd04259837480a3 0x14445683fd0242) (w 0xb741eb87d900da 0x239c2f5829f1112 0xb741eb4051922e 0x1d414f87d91112))) (q (q (w 0x1c025805080bf 0x247c02f873702d6 0x12e6e988e7122e 0xb741eb806d0fb1) (w 0xa7c09588891846 0x247c025816b00be 0x239c48b80070e6e 0x1460b587368097)) (q (w 0x96c05683b10241 0x29540ff8081070e 0x1b623b81fc80bf 0xf5c3ec807500bd) (w 0x90c25a806d05aa 0x245c47380070e6e 0x42c6e980510096 0x2cdc0238d088097))))) (q (q (q (q (w 0x257417d8c8313d2 0x1d2c39f86f70dce 0xb0c15c8151098a 0xb1c48e80eb08c6) (w 0x1cdc485891f05ba 0xa7c444826d09ea 0x1b7c0044047800e 0x12d427e8dd280a3)) (q (w 0x12c47380470b02 0x6e450e4047800e 0x1d04373897f0012 0xf4403d84c50e96) (w 0x12e3c382508013 0x44a02fcbcd19f9 0xfb418889ad173a 0x101c20582b91ada))) (q (q (w 0x10ba036c97f0586 0x4841a084b30e66 0xbb201cc5eb0072 0x32cc5fd87450ad6) (w 0x93c1e8806702ce 0x11dc177810880df 0x70444480390cb6 0x135403787d90e6e)) (q (w 0x245c20880d911ea 0x42c00385eb11ce 0x11dc37440399ba6 0x1c085804f0786) (w 0x14fc0c740738e6e 0x1cc3ec8bf100de 0x1ce00389170bd6 0x10242ed804f020d)))) (q (q (q (w 0x1d6085816b12b2 0x1d432d80731ba5 0x239c003873703aa 0x2da01cc0470072) (w 0x1a447a40738216 0x1cdc23a8039000e 0x239c06980468073 0x1cdc23a88c50072)) (q (w 0xd046cb40399ba6 0xe40038737101e 0x19041558738800f 0x17ac01a858b0682) (w 0xc9a01ac4a1086e 0x158c1f0403987c2 0x244c16e8198808f 0x1d629785350842))) (q (q (w 0x25e203dc2a5000d 0xb1c48140ad801a 0x2b600680ad016f 0x32e05683430451) (w 0x257460882b30c21 0xdf43c0810b1396 0x178c006888d1102 0x32e06582a10872)) (q (w 0xddc15c85550161 0x5c0e282c300da 0x46c00e80cf0142 0x1f540858353009e) (w 0xf5c3fa80090f86 0x55416e82c7058a 0x104447d8905117a 0x41421c85e3001a)))))) (q (q (q (q (q (w 0x1cfa004c3d1114e 0x12fc6eb832f051a 0x58c11684851a7a 0x1ac0488171154e) (w 0x46c07080cf0142 0x1f740b882c50ffe 0x6ec464810b03a2 0xa1c00480750686)) (q (w 0xf4400684390bc6 0x5245cf40098196 0xe9c25f85dd1a92 0x25744fa874703ee) (w 0x1e143c5897f1396 0xf441be87830f02 0x10844f3819f1b3e 0x10e42f180cb0012))) (q (q (w 0xc2c4754009914e 0x26006800911be 0x42c251817305a1 0x2b4c20287ea80db) (w 0x194403ac173101e 0x2c60c38439001a 0xb1c06440cb800e 0x1c065c0cb01a7)) (q (w 0x38618682fa81b3 0x1c03d80cb0011 0x33c1fc801c8013 0x230c085811b009e) (w 0xb143fc847502ea 0x25fc37686ab0fae 0xa4c36f89410aee 0x6ec16e891913d2)))) (q (q (q (w 0x10e42f1826d058e 0x241c00688ff020a 0x36448d88e519f6 0x2603d80070012) (w 0x10e43038643026d 0x366085811a8197 0x9fc031838d118d 0x15bc0c181e1058e)) (q (w 0xfc435c871b0a62 0x7ac25a832f05a6 0x3ae0dd824f0216 0x2dc07582c711d1) (w 0x3421c80cb1886 0x1f0c163801a81d7 0x10840e882c5096a 0x32c62180b713ce))) (q (q (w 0x3ac334800d01d6 0x6c1cf80d28037 0x246200dc439001a 0x2400d80cb058e) (w 0x1e52004c07b000e 0x5c63080ef025a 0x341fa82e718b6 0xd4c08584390bc6)) (q (w 0x7c402881c4802f 0x6e47688bd032a 0xcbc0df85bb1401 0x9b4214842b090a) (w 0x270414440518376 0x1aac45d892b0fa6 0x1d9c37683e90d7a 0x2504028897f0cc2))))) (q (q (q (q (w 0x6c66486df0dc6 0x46a00dc41105ba 0x33c19e87c90f86 0x29040e281d1058a) (w 0x6c210888110f2 0x41421c85e3001a 0x1d7c3b182048037 0x223447c825d05ca)) (q (w 0x6c48289131192 0xa942cb800d0a42 0x270200dc0170216 0x1f6c028811b07d2) (w 0x7444bf87950f86 0x231c48786df058a 0xb7405b82c71992 0x6c5af841d0862))) (q (q (w 0xa9421c85e3001a 0x5e15080170216 0x10e4006865500e9 0x56c2a5401b86a6) (w 0x514630812d01de 0xfd430882e718b6 0x42c21c85e3001a 0x43446e4051802e)) (q (w 0x2d7c150852110fa 0x19dc00688df0872 0x23ac15280511172 0x310c00bc0170036) (w 0x1ee0ba80d880a3 0x7143ea80cf0c06 0x178c45e88ed014e 0xa9405e8051001a)))) (q (q (q (w 0x4205bc439002e 0x81c32485030aba 0xb540df40cb801a 0x12d40f5837b065e) (w 0x34065892509a2 0x5c15280bd0c92 0x1f2205bc0b70872 0x29c067833d00f6)) (q (w 0x342f1887f038a 0x10e400b82a5017a 0x14602880b713ce 0x11dc0e280d70fe1) (w 0x8f400882f91172 0x310c103861f0a06 0x19dc0068439054a 0x2400b82a100a2))) (q (q (w 0x8041574007800e 0x121424582df135a 0xdfa004c5e50976 0x26200bc26d0376) (w 0x1462f28a430ba2 0x6ba03dc9f30c4d 0x11d440f40a78baa 0x1c16287fb123a)) (q (w 0x1c413240b7858e 0x24c09e81fe80e3 0x6c40ae81590f2e 0x191444c409382e2) (w 0x22e19a808a8197 0x1460268051013d 0x2ac2018bbd1b11 0x27e19a83eb12ce)))))))) (q (q (q (q (q (q (q (w 0x1fe43fa82a30ffd 0x54c05b800d058a 0x1c0a982d9000e 0x15ac3c7814c8157) (w 0xa9412781bb07e2 0x1fe43fa87e7066a 0x2ac15082c50a7a 0x2dc006800702a6)) (q (w 0x2da055c00706f2 0x2ac3ca40d3854a 0x3423383128157 0x84206bc0b7000e) (w 0x12a44e98c2d075e 0xd0c22080250c0e 0xa9406b8467125a 0x12ec05b854b0ca2))) (q (q (w 0x2ae05582c7000e 0x1cac05582a1016d 0x1942b885928157 0x3f404580fb07e2) (w 0xcd4453824f0376 0x11d405540d787a2 0xcd400b849c81b3 0x127200bc00d1206)) (q (w 0x34481801701ae 0x34c1bc80d9121e 0x5e00380b702a6 0x23f445a804701cd) (w 0x9430386431322 0xc4c4f380d30686 0x1240068017118e 0x5e00380b702a6)))) (q (q (q (w 0x5c48c84751185 0x1c0a980490156 0x5c23780c8802f 0x5e16380ab016e) (w 0xd82012c8f103c5 0x11e2388c2d0b0e 0x11641b78aab0021 0x1ea055c43b08ca)) (q (w 0x1ee24985770676 0x144a056c0ad016d 0xa8400381530ef2 0x34c05682c7016e) (w 0x22f43bc89e6815b 0x34c05b80ad001a 0x2b6282800702a6 0x240c2388985008d))) (q (q (w 0x5c056800d117a 0x42023c2c7016e 0x326238845f11e2 0x2dc21f80bd124a) (w 0x222a05ec017015a 0x2f415f82c70192 0x5c00381530542 0x11c06980b7015a)) (q (w 0x30b44b680ca817b 0x32605b85df002e 0x324065c2c70845 0x34c19a80ad090a) (w 0x2dc05e89e7008e 0x1fb2064c00702a6 0x1cfc06580250906 0x2f44f380c91a2e))))) (q (q (q (q (w 0x2dc05680d3008e 0x960038153002e 0x5c32a81730155 0x1c0128379016e) (w 0x279c1ac8676808f 0x941bc8047117a 0x1c00b80b7001a 0x1e00381530b32)) (q (w 0x5e28f818b0df9 0x1b42012c3df06c9 0x33a458b8b9d13fa 0x11c41b0404782ca) (w 0x2b625981e48157 0x310205bc1150039 0x116c03a40bd86c6 0xf6425280bc80eb))) (q (q (w 0x1a2205ec64d039a 0x42064c43307ea 0x5cc22c8465025e 0x25da065c64d087a) (w 0x113c00e40d3800e 0x35e2f586870682 0x40206cc0070afd 0x8fc1a5886b00c6)) (q (w 0x8dc337819d0b66 0x1c16e81bb0d6e 0x2e409d81ff0436 0x2e1c05084e3115a) (w 0x242c1fa841102ca 0xee42e782e91202 0x247c59a888918b6 0x155c14b80d90ff6)))) (q (q (q (w 0x34c23a83e701ea 0xfd418380ab01ae 0x382050c0070866 0x28448b824f05ba) (w 0x11d43fd81651112 0x2404069846711ce 0x316c2f3891f01ae 0xfd40558307166a)) (q (w 0x17bc00380d90866 0x2ac06c8b3518b6 0x64c21983f5060e 0x1bdc4c540a1800e) (w 0xb2415d874b0d22 0x2ac07284c1072e 0x2e623a87fb02ca 0x1de416e8597091a))) (q (q (w 0x1c13a40d781a6 0x39613a888881c3 0x35e00380d901ae 0x1fec11781651361) (w 0xf4415184751202 0x187c0698917049e 0x15fc00380d7091a 0xa5c48f40d7800e)) (q (w 0x29aa073c0d701b2 0x4740c140eb82ca 0x1bdc36182fb0592 0x1fec0b284c50e96) (w 0x135c045806508ea 0x34c1e8824f1216 0x9d444480e7122e 0x2a2c00c40ef800e)))))) (q (q (q (q (q (w 0x13146cd858b0e96 0x1fec0b284710156 0xf44077890108ea 0x34c48b891f049e) (w 0x54c07380d70976 0xde200cc0070afe 0x64c050801908ce 0x17ac2a64019800e)) (q (w 0x316c2e782368143 0xfd421980f5077a 0x46405440d7800e 0x35c0ce84e90b5e) (w 0x15ac16687fb077a 0x3cc48081bb0406 0xb7407a85fd166a 0xfd421983070502))) (q (q (w 0xe8a054c0070032 0x1ba41e640d78ada 0x2a448b80d71202 0x642fe83e7060e) (w 0x195c0698153000e 0x64309861f0976 0x39e23481fa8153 0x2a6054801911ce)) (q (w 0x2fa077c00704cd 0x58c09a899707c6 0x2fe0b8899f05e6 0x964134832d056d) (w 0x1741dd8345047e 0x145c10783bd0c4a 0x5c404880bf000e 0x1c07a80ef00e2)))) (q (q (q (w 0x1c0d680f680bb 0x195c143805c81e7 0x64309861f0976 0x3bc03880f3003a) (w 0x245a02ec00701ea 0x24043fd805d0a72 0x1b0c3a387790906 0x1f043df87d901f2)) (q (w 0xb744ec80830f36 0x6202ec019091a 0x2a402e82d901ce 0xf8c1f9405d81a6) (w 0x3bc00e806b00a6 0x3d414d800f0206 0x1ae003846102d6 0xfec2d9853f0c2d))) (q (q (w 0x16041d587650bf6 0x2dbc22b83c50bca 0x1c28b820f0646 0xe3c59a89568153) (w 0x2e641fa83e7060e 0x22a07bc00702a6 0xf4c080c067049a 0x41e4a0836c820b)) (q (w 0x4143ec806b03f5 0x6b454b4109923e 0x49c5b5410d800e 0x364c456815d01de) (w 0x1d941b885d3021a 0xc8c28b83b3076e 0x2dbc22b83c50bca 0x184c084890109aa))))) (q (q (q (q (w 0x247c07a82870032 0x426003841106f2 0x106c2398bad1a79 0x43661c80810396) (w 0x7408684b70609 0x1840798d9301de 0x13d4082808b0fb2 0x184c32e80f5050e)) (q (w 0xf4416687fb02d6 0x93c00c841106f2 0xaa2077c007122e 0xda425b858b0752) (w 0x3bc48085e5077a 0x42432e82cd0ff6 0x247c07a80190c26 0x247c07b80e7000e))) (q (q (w 0x6602e801901a6 0x265202ec2cb0d91 0x3be14a8291036a 0xa1c00286d11ab2) (w 0x21744ed81c3062a 0x1c00c80e481e7 0xcd4062401981b2 0x77c014835a818b)) (q (w 0xa637f86b900ca 0x27a4278839d0dbd 0x14fc11b826b0bb2 0x17f425d80190c2e) (w 0x2d1c30a40e5800e 0x22a42e185c504e2 0x257438f89e9052a 0x1e9c3d686e71396)))) (q (q (q (w 0x8207bc2dd0f66 0x17141f789e91446 0xc442fe82531312 0xe4414a4021800e) (w 0xf401086df13d2 0x6b433783c9003a 0x185c07286cd0442 0x15e407b82bd0596)) (q (w 0x135c0dd809d0746 0x64c2fe82dd059a 0x36540394021800e 0x79c190855903fe) (w 0x30c2f584d501da 0x1ce0038517041e 0x1ee4374839d018d 0x161402a8b0105e6))) (q (q (w 0xd1c66285110ad6 0x145c03981ad003a 0x8448084d50bd6 0x42c141816b01da) (w 0x247c16e82cd0ff6 0x64c462890b1112 0x34c25d80050032 0x269a010c0070b2e)) (q (w 0x1a202ac165008e 0x5d447140698032 0x29f44d9802f0fb2 0x1b8c18786c10656) (w 0x13c42d68477170a 0x176434d89e918f6 0x155c076823704d6 0xfda017c0070032))))))) (q (q (q (q (q (q (w 0x13c403882590b56 0x88c139869b18f6 0x1c2ab80190bb2 0x1d04188867480e7) (w 0x2c4c4d380550da2 0x1bba04ec2dd02ca 0x7401e809d01d2 0x1c06780f101c6)) (q (w 0x1c0398236807b 0x5fc3ec8171007a 0xbc3fd8165022e 0x6446282dd1216) (w 0x59c0bf402f8376 0x11dc37480be807b 0xa0c00e80710122 0x1401781ad166a))) (q (q (w 0x24040dd803d0fb2 0x222448f82dd00d2 0xf241c0403d800e 0x153c3a081470622) (w 0x262c04e82bb0da2 0x2c4c4d382c900aa 0x91a039c2dd02ca 0x28243a381dd008e)) (q (w 0x1bb437886f51282 0x1fec0b2811700e6 0x6ec017818d007a 0x247c16e80691202) (w 0x184c462890b1112 0x1400c84d70042 0x32ca010c59701a6 0xbe033824d1776)))) (q (q (q (w 0x20403880b30715 0x12d40858283002a 0x3b4190817504b2 0x25a01ec1fb000e) (w 0x4a417e801107ba 0x46c09c825903fe 0xff414280cd02ea 0x2c00e81fb000e)) (q (w 0x6a40d68249166a 0x6ec01787d9007a 0x22240c9822b1202 0x6401085e7052e) (w 0x235c00380d30976 0x12cc0d680b68043 0x48411b85c90ba6 0x3b4141869b0c3a))) (q (q (w 0x2694087403d800e 0x17f415e832504f2 0x151c1b385470a92 0x17c573848f0912) (w 0xcb202fc3d1049e 0x1e3404980b50d86 0x158468086e90022 0x118c038853f0ac6)) (q (w 0x1fec0768283007a 0x1aac17d87d902ca 0x222416e8917049e 0x42c25d861f0cb6) (w 0x34543fd4069800e 0x1d1c680853f007a 0x1a437986f50f0e 0xb7432d805f0326))))) (q (q (q (q (w 0x12ec00284d70c3e 0x245c1e888891216 0x3740d5403d800e 0x2c4ac801d0252) (w 0xd3c17485d90bb6 0x12d4085828302d6 0x1c07688d70032 0x64c32e82cd0ff6)) (q (w 0xd7202fc0070976 0x1f6410680a100e2 0x8dc63380850bb6 0x7f40d682d507c2) (w 0x2c23b801d0022 0x3b4231828302d6 0x1a600388d70216 0x1fec0b28bf90469))) (q (q (w 0x242c26b84b500d2 0x181c30983d111ae 0x13941d281d280d3 0x6140cd8a3d061e) (w 0x7400888e3035a 0x2c23b80710102 0x118c14184b50216 0x5840b287fb01da)) (q (w 0x34043ec853f098a 0x28243c3874704a2 0x1bcc37a897f13ea 0x17c03486ef0de2) (w 0xf4401e891f0bce 0x222446b8917049e 0x640698021118a 0x34400b4021800e)))) (q (q (q (w 0xf8417540178816 0x88c09882e9053a 0x2434007801d1b26 0x5ac076829b002a) (w 0x250c054400f800e 0x41465989010e82 0x22240a1891f0092 0xf62088019118a)) (q (w 0xf43ec800f03f5 0x12425d80d30886 0x23144448143123e 0x3e01084110032) (w 0x121c03180fb1b11 0x22c06287490916 0xf61e883eb1b9e 0xa7423c80dd05c5))) (q (q (w 0x17e00380150032 0xaf4165884102f5 0x2b8437386c30366 0x375c548874b01fe) (w 0x163424284b719fa 0x17c10d82df05e2 0x179403787d9121a 0xf4401e890109aa)) (q (w 0x1fec076816b0886 0x1974069824f059a 0x50c48f800f122e 0x222440f83eb0092) (w 0x12ec00c88c51216 0x3e00380210822 0x86003816d00a5 0xa7400885911665)))))) (q (q (q (q (q (w 0x1c303846307c2 0xf602481528023 0x14e003801913c5 0x3e003857f001d) (w 0x17e16e81bb02f9 0x14e00c80531189 0x8da034c007034d 0x1c078406f800e)) (q (w 0x216003822280e7 0x6a204bc00701bd 0x1c0d6409d800e 0x2a600389a88143) (w 0xa0a022c0070089 0x1c14d40b3800e 0x31e00380da816f 0x622066c0071435))) (q (q (w 0x1c14e40cf800e 0x36e00382ce81a3 0x3d206ec00705d1 0x1c01b40df800e) (w 0x38e0038192806f 0x4a072c007041d 0x1c0764013800e 0x6003800081d3)) (q (w 0x33aa005c0070015 0x1c00a40ed800e 0x1e00383e6802b 0x239c329843700e9) (w 0x1240a980d909ea 0x1d6071800f00a6 0x239446a80b1122d 0x124071800f00ea)))) (q (q (q (w 0x364473407580a6 0x13c1da40f1801e 0xf3a027c0e90256 0x78435c806f1282) (w 0x1dc3ec80a1049a 0x4ac0278c9500c2 0x3a408584a30166 0x7ec00d843702ee)) (q (w 0x7ea03bc01b0376 0x6c03b891f02be 0x1de30984f50032 0x31435880fb013d) (w 0x6ec06c890b04f6 0x3d60a982dd07d6 0x247c326812f1b2d 0x132207bc17701b2))) (q (q (w 0x3446cb80dd0b0e 0x247c32684a90b12 0x3de07480f70882 0x6041e081010fb1) (w 0x247c32684a913a6 0xf8404940ff81b2 0x28401d839300fe 0xac41a48d3d003a)) (q (w 0x41a01dc4a900e2 0xb045ba407f8376 0x4060c6806e8127 0xec042809303ba) (w 0x1ae406680670fb2 0xc3c33686ad00fe 0x2554201804501aa 0x6ec27a84d712ce))))) (q (q (q (q (w 0x3e419a890b07d6 0xee06280fb01fa 0x8040ee80cf0201 0x11433683c716ea) (w 0xc35c871b0052 0x72c01d82d505ae 0x3f407d84a90b12 0x1fec19a864d018a)) (q (w 0x3fc220890b123e 0x6ec27a80f501ee 0x1dc002815307d6 0x14c03a80d301e2) (w 0x1ec16e809e8007 0x3f41f581bb0bfa 0x245a014c0c501f6 0xe001803b81b2))) (q (q (w 0x3c46f800d11cd 0x16140ff40458006 0x240400c80e5006e 0x194c0a98b91034a) (w 0xde07180490aae 0x21d408880a10085 0x145c21b810b0946 0x69448085eb0186)) (q (w 0x1d606c8d968087 0x3a46c98aa30039 0xefa03bc5cf0b9a 0x129c2c1809b068a) (w 0x1dc050806e80f7 0x24042e7807500f6 0x209203ac0e901b2 0x73c119815d01f2)))) (q (q (q (w 0x143419783b70366 0x160c253827700f6 0xfac0bb80751b2e 0x2f448f82dd09aa) (w 0x36448080d30a2e 0xdc021815303f6 0x11406c800300a6 0x23fc0068916806f)) (q (w 0x2222001c003006e 0xbd2001c00301b2 0x167c300824b0736 0x82406b87810f96) (w 0xde127805f0ada 0x2402021c2bd1359 0x135c01b40458162 0x1140698003000a))) (q (q (w 0x36a01bc0f101c6 0x128c0f9811110ea 0x10dc2f584d50216 0xde07180f1006e) (w 0x6d46c685bf13d1 0x1164ae894105ba 0x17f406b80d91201 0x14e0698003006e)) (q (w 0x203c0f98c950065 0x5bc251843701d2 0x14c00680338ff6 0xde01b80f1059a) (w 0x95c201405391ae 0x17f41f5895d1326 0x198a02fc0fb01fa 0x23c35281b5037a))))))))) (q (q (q (q (q (q (q (w 0x1e0417d825102d2 0x1437686b90dfe 0xb2c001824f001e 0x95c53e828a80eb) (w 0x264c39084910826 0x1403a895d00be 0x9ec16e85fd1216 0x108c0698003059a)) (q (w 0x644628037103e 0x17e02980fb01fa 0xbec3ac82510461 0x1ae437f871b0f02) (w 0x3c00286ed0f4e 0x221203bc003049e 0x1140e180f305fe 0x1dc4a0893f12ba))) (q (q (w 0xb2c02f879b0922 0xfac16e827b059a 0x207c462890b0846 0x3c002801900a6) (w 0x36400180d3006e 0x5cc092813e806f 0x81c0f5806d0216 0x1161cc84370942)) (q (w 0x2844ac85db00dd 0x5dc64a801d00a7 0x10dc1cc84a101d2 0x3c47384f5008a) (w 0x14a022c037123e 0x11448081d900e6 0x165c21b891f0942 0x3c01b88e70006)))) (q (q (q (w 0xf54045404591ae 0x14ac0c2405380ce 0x2bc00e80950142 0xd44040807106ae) (w 0x14c3ec80150002 0x93c06280f90952 0x9f2029c17701d2 0x9ac14784db0632)) (q (w 0xaf403a806f1282 0x1241f580050596 0x231448580e90282 0xf5406980670032) (w 0x11407d80fd0006 0x198453e804a80bf 0x27405080388097 0x12a40bb80f900be))) (q (q (w 0x3c01b88e7123e 0xc645c086d08073 0xe40e180ef066e 0x242c1f580050596) (w 0x1ebc3ac872d0dc6 0x34c02587210092 0x6400188c5008a 0x162c0e785148073)) (q (w 0x14404c83b7009a 0x1362f2812b02ba 0xad433382710b8d 0x7c24a805d088e) (w 0x3e40818931066e 0xb5416d82d7009a 0x1cb40e387590072 0x12c37187af0e42))))) (q (q (q (q (w 0xfac00284d70fb2 0x12a426a81770092 0x242c07480531202 0x247c06980030822) (w 0x239c00c88c5008a 0x72025c00f006e 0x24340278071029e 0x5dc02580010026)) (q (w 0x239c48f80e90952 0x15a009c00f006e 0x26406880dd014e 0x12a42f284d502ba) (w 0xf6c040833e8097 0xe402b87d9012a 0x4c08f804b05aa 0x5dc02989010952))) (q (q (w 0xc2cb80d301d2 0x3c48f88e70822 0x1fea001c037008a 0x1144628003069a) (w 0x36444480d90032 0x8745c6400381c2 0x1fc37686ab0fb2 0x3242138901065e)) (q (w 0x1c08586e901a6 0xb741fa8b9901be 0x54c0018889118a 0xbca003c0e111ce) (w 0xf742598095132e 0x2bcc34a86a8801f 0x17141f7820b01da 0x100c205875703e2)))) (q (q (q (w 0x38a009c31712fe 0x1b9c00940199622 0x355a009c74b0e82 0x26ca01bc7410b7a) (w 0x17c201cc6ab114a 0x27b400f897f00c6 0xbec0da801d0dde 0x2fc5ba83250122)) (q (w 0x123c3688367057a 0x38c00c8023090a 0x2cc038800f170a 0xb74589890b000a) (w 0xe43ec81710216 0x187c44488f5062e 0x363c36840198006 0x130435b85bd0e82))) (q (q (w 0x7e16e8b131442 0x1d046c786e70145 0x1adc0238b9d0e96 0x6ec08b8579003e) (w 0x130200fc2dd03d2 0x5a011ca21006e 0x1b145b28ce913ee 0x25fc0f887570322)) (q (w 0x1d0402a4017862e 0xb3400b40378dde 0x7c011848f006e 0x1458980190ff6) (w 0x23d444482dd1216 0x5e001891701a6 0x17141f784db1401 0x7c420182bd032e)))))) (q (q (q (q (q (w 0xb7433287b912fe 0x96200cc5fd062e 0x1f40a581c90266 0x121405f8091003a) (w 0x2e1407182cb0032 0x42c038804f001e 0x5943fd80b301d2 0xe43ec801702c2)) (q (w 0x2224002840101a6 0x23d418b861f1216 0x2d2007c003122e 0x12cc04a80ad04c2) (w 0x42c0598071170a 0x34c01c87d90f86 0x5e444861f0282 0x1314554824f0025))) (q (q (w 0x38c00b87fb02ca 0xc5c007805907a2 0x222416e88f5000e 0x235c070800311ce) (w 0xc742a18756800f 0x1e06c8006801f 0x4e2b681bb0711 0x2e200bc00311e9)) (q (w 0x1c24682dd0ef2 0x7e07088888033 0x6606980e30032 0x1c00c80491189) (w 0x19418d802a8033 0x1a4c4dd8685012e 0x3ec45386c90d9a 0x1f041658083057a)))) (q (q (q (w 0x402011c48d0cca 0x6d450081dd04d6 0x1d1c03c80230482 0x1efc3cd86c31286) (w 0x199416e87c10f72 0xb3420080a91216 0xc2fe848d11ea 0x34c003801f0047)) (q (w 0x50c00f40198032 0x64003802b918a 0x594044401981b2 0x5c06984750ff6) (w 0x64003848d01c6 0x7c0038049118a 0x6401180068033 0x1c015801f01a6))) (q (q (w 0xb64003401981b2 0x36400b40078032 0x194c22d836a8033 0x245c21b817308d6) (w 0x8e00380e30162 0x2e2448081f31b2d 0x13c03087d9049a 0x10dc07480b30256)) (q (w 0xcbc08581730036 0x1c00d81fb101e 0xec06980190046 0x6c06c801e8037) (w 0xfc444401b82a6 0x2c041378224803f 0x25044ae8c81052a 0x104003402385ba))))) (q (q (q (q (w 0x11a4003402b8822 0x6c01580e303f6 0x78403289ba806f 0x1c9438d86c30046) (w 0x7bc12081b5149e 0x31ac248870f048a 0xffc13d82dd0c56 0xa400c83eb0bfa)) (q (w 0x242c4448037118a 0x6c069802b01c6 0x6d45ae40239156 0x2c8c0e38043018e) (w 0x27bc1658b151a4e 0x1eec37386c312fe 0xffc01187c10f72 0x17f4455890b04f6))) (q (q (w 0xb7401580e30032 0x222401b88c507d6 0x38c166801b01a6 0x66070801b0056) (w 0x6200dc003007d 0x4e009801981b2 0xc242ed802d00dd 0x17ac0888be900e6)) (q (w 0x34c08580131202 0x6c2518173086e 0x6e44480e3000e 0x4c48082cd0065) (w 0x6c0a9800701a6 0x23b200dc0e11112 0x8e001887f0026 0xc200dc0d90035)))) (q (q (q (w 0x8a009c8790026 0x8e00188f5001a 0x1c00d8411003d 0x39c156401f8006) (w 0x36400384bb003e 0x6dc52f8884800f 0x213c34181d7043e 0x220c440856d09a2)) (q (w 0x19940438b3c803f 0x15d42b9831f0f72 0xb7433f80298596 0xfac002890b1112) (w 0x12412782bd0bfa 0x6400d80070026 0x7a015c0d30046 0x15042fe824f000a))) (q (q (w 0x6c00380130092 0x3406980230032 0xb84014401f8056 0x7c16e81ed0cfe) (w 0x1241f585fd057a 0x34c12780230026 0x1400d8019000e 0x3c22a400781c2)) (q (w 0x131406a83390e82 0x369402d8a6d004e 0x2aa007c3d1062e 0x4e3228b77081a) (w 0x2dc01082fd07e5 0x2684069401982da 0x1c06c891e8037 0x2aa40d98216803f))))))) (q (q (q (q (q (w 0xf4c033802f13f2 0x34c2f28167049a 0x24042c083bd096e 0x239c4448153020a) (w 0x1ac06c8c430fb2 0x3640fd402181a6 0x7c010801301c6 0x364462401381c2)) (q (w 0x4e01d80130043 0x4c00f80cb0041 0x192c1538bce803f 0x34c001800d0bbe) (w 0x7c48d88c3122e 0x3aa006c0070026 0x1c48f40138d46 0x8e62188d6803f))) (q (q (w 0xf444af8b1f0ed1 0x20ac336402781a6 0x2aa43a183c713ea 0x93c07d80fd098a) (w 0x852014c0d307a2 0x93c27f834b036a 0x4a003c00701a6 0xcc4060800705b6)) (q (w 0x93c15d82c90052 0x242c069802707a2 0x5c23a87fb02ca 0x239c00f80231112) (w 0x3640718005001a 0x8c00f400581c2 0x6c6748008800f 0x136c1e540098986)))) (q (q (q (w 0x34c16582f7162a 0x257c41589010012 0x272c4fa8747057a 0x1e2c37b86e71286) (w 0x1e343c187810f0a 0x22242a08ba9011a 0x1c00f890b11ea 0x165c32e88a7049e)) (q (w 0x239c1e880050c26 0x38400180d3001a 0x38a002c02101b2 0x231400280e708ce) (w 0x1e200800581b2 0x3122004c39309a5 0x62006c0d300ce 0x4e074801500e2))) (q (q (w 0x4c3ec81670019 0x7c47a83170166 0xd52006c003000a 0x7c00687fb0706) (w 0xf5c0c287d8801b 0x7f400882d500d2 0x2c23b801d0652 0x3a408584b501c6)) (q (w 0xc46b80b302d6 0xf4405d400b800e 0x151412f4011800a 0x29ac5fd8aa90742) (w 0x1fec0b2800f14da 0x93c1e880110016 0x2224485800d122e 0x1400f88d711ea))))) (q (q (q (q (w 0x2e473800301a6 0x4c00080091b35 0xd34002400182e2 0x2400087fa8013) (w 0x245c53e89b30fb2 0x12429d823b0e42 0x239c47a83170016 0xc00280d3003e)) (q (w 0x162c1cf400981c2 0x2448e81f906be 0x94266400b803e 0x128421b817708ba) (w 0x3600f80090c9a 0x7ea007c23d1239 0x7c004800f001a 0x15c1b98034801b))) (q (q (w 0x6140c6877f1202 0x13c64a8329166a 0xe6421b80e908da 0x11bc15685410942) (w 0x5e447a89170976 0x1e003800301a6 0x1e7c1ea80a50f09 0x7ac3ec832f00ce)) (q (w 0x23d418b8437000e 0x11bc1568917049e 0x1400180d30976 0x7c00680091112) (w 0x10dc005400781c2 0x1fec166800d0012 0x4044d74007800e 0x1c9462086c30baa)))) (q (w 0x1f6466a8a4f1202 0x23d407484a90002 0x193400388d707d6 0x140698009003e) (w 0x8ec01e40018006 0xc00288d711ea 0x7ec0038001122e 0x3640028007007a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h12 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h92 h100 h110 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3981,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,Z2117,(R u57 Z3117 57)⟩,⟨⟨Z287,Z4058,Z287,Z287⟩,(R (R Z1312 u28 28) u58 58),(R u110 Z2380 110),Z3351⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4151 u60 60),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2620 u59 59),Z3653⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1931 u46 46),Z2837,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4002,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),Z2211,Z3225⟩,⟨⟨Z358,Z4090,Z358,Z358⟩,(R u92 (R u76 Z1430 76) 92),Z2414,Z3447⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4167,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1755,Z2684,Z3712⟩,⟨Z908,(R u37 Z1970 37),(R Z2882 u52 52),Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4021,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1187 32),(R u76 Z2268 76),Z3263⟩,⟨⟨(R u65 Z434 65),Z4119,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u30 Z1510 30),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3514⟩,⟨Z671,Z1808,Z2764,Z3759⟩,⟨Z956,Z2011,(R u57 Z2926 57),Z3886⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,Z1227,(R u110 Z2362 110),Z3318⟩,⟨⟨(R u76 Z486 76),Z4135,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1566,(R (R Z2565 u52 52) u58 58),Z3575⟩,⟨Z777,(R u37 Z1873 37),Z2796,Z3784⟩,⟨(R (R Z1014 u28 28) u52 52),Z2052,(R u121 Z3027 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3985,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u30 (R u21 Z1081 21) 30),(R (R Z2141 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨(R Z298 u69 69),(R Z4062 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1353,Z2385,Z3385⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4155,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u101 (R u65 Z1698 65) 101),Z2639,Z3660⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1935 101),Z2841,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),Z2219,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z379,Z4096,Z379,Z379⟩,(R (R u92 Z1442 92) u96 96),(R u79 Z2418 79),Z3488⟩,⟨(R u92 (R u76 Z611 76) 92),(R Z1759 u100 100),(R Z2696 u100 100),Z3718⟩,⟨Z927,Z1983,Z2893,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1195,(R Z2299 u46 46),Z3295⟩,⟨⟨(R u65 Z449 65),Z4123,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 (R u30 Z1514 30) 32),(R u110 Z2464 110),Z3521⟩,⟨(R u110 Z704 110),(R Z1812 u100 100),Z2768,Z3763⟩,⟨Z971,(R u36 Z2022 36),(R u121 Z2935 121),Z3902⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4044,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1234 u96 96),(R u110 Z2368 110),Z3322⟩,⟨⟨Z495,Z4139,Z495,Z495⟩,(R u79 Z1595 79),Z2586,Z3602⟩,⟨(R (R Z799 u12 12) u15 15),(R u101 Z1889 101),Z2803,Z3791⟩,⟨(R u92 Z1029 92),Z2064,(R u121 Z3038 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),Z2170,Z3155⟩,⟨⟨(R u79 Z331 79),Z4082,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1364 u28 28) u59 59),Z2394,Z3412⟩,⟨⟨(R u79 Z551 79),Z4159,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u36 Z1723 36),Z2644,Z3666⟩,⟨Z896,(R u110 (R u101 Z1939 101) 110),Z2852,Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4012 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),Z2252,Z3240⟩,⟨⟨Z402,Z4100,Z402,Z402⟩,(R u85 Z1487 85),Z2425,Z3500⟩,⟨(R u79 Z645 79),(R u36 Z1770 36),(R u37 (R u21 Z2716 21) 37),Z3724⟩,⟨Z932,(R u101 Z1988 101),Z2907,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1201,(R u101 Z2316 101),Z3302⟩,⟨⟨Z466,Z4127,Z466,Z466⟩,(R u30 Z1519 30),(R u57 Z2490 57),Z3540⟩,⟨(R u79 Z762 79),(R u36 Z1822 36),Z2776,Z3773⟩,⟨Z984,(R u36 Z2028 36),(R u121 Z2939 121),Z3909⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4048,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1251 57),(R u110 Z2372 110),Z3327⟩,⟨⟨(R u76 Z499 76),Z4143,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u79 Z1599 79),(R Z2592 u122 122),Z3616⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 Z1895 101),Z2813,Z3813⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),(R u92 Z3087 92),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1128 u94 94),(R (R Z2194 u44 44) u59 59),(R u110 Z3187 110)⟩,⟨⟨(R u79 Z343 79),Z4086,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1384,Z2409,Z3427⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4163,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u36 Z1727 36),Z2675,Z3680⟩,⟨Z901,(R u37 Z1959 37),Z2862,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),(R u76 Z2259 76),Z3259⟩,⟨⟨Z406,Z4115,Z406,Z406⟩,(R u32 (R u30 Z1501 30) 32),Z2429,Z3508⟩,⟨Z651,(R u36 Z1775 36),(R u101 (R u85 Z2742 85) 101),Z3739⟩,⟨Z944,(R u101 Z1998 101),Z2911,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,(R u110 Z2356 110),(R Z3314 u96 96)⟩,⟨⟨Z479,Z4131,Z479,Z479⟩,(R u32 Z1557 32),Z2547,Z3569⟩,⟨(R u79 Z773 79),(R (R u36 Z1841 36) u52 52),Z2791,Z3778⟩,⟨Z992,Z2045,(R u121 Z2943 121),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4054,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1282,(R u110 Z2376 110),Z3337⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,(R u32 (R u30 Z1620 30) 32),(R (R Z2615 u52 52) u59 59),Z3620⟩,⟨Z818,(R u37 Z1906 37),Z2824,Z3821⟩,⟨(R u85 Z1065 85),(R u121 Z2100 121),(R Z3099 u122 122),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3982,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1077 21),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z3118 57)⟩,⟨⟨Z288,Z4059,Z288,Z288⟩,(R u92 Z1328 92),(R u110 Z2381 110),Z3372⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4152,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u37 (R u1 Z1677 1) 37),Z2626,Z3654⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1932 101),Z2838,Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4003,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),Z2214,Z3226⟩,⟨⟨Z374,Z4091,Z374,Z374⟩,(R u92 (R u76 Z1434 76) 92),(R u79 Z2415 79),Z3469⟩,⟨(R u76 Z606 76),Z1756,Z2686,Z3713⟩,⟨Z921,(R u37 Z1971 37),(R (R Z2884 u52 52) u64 64),Z3870⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4023,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1189,(R Z2270 u100 100),Z3291⟩,⟨⟨(R u65 Z440 65),Z4120,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 (R u30 Z1511 30) 32),(R (R Z2460 u44 44) u64 64),Z3515⟩,⟨(R u30 Z677 30),Z1809,Z2765,Z3760⟩,⟨Z959,(R u36 Z2016 36),(R u57 Z2927 57),Z3896⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4041,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1229 u96 96),(R u110 Z2365 110),Z3319⟩,⟨⟨(R u76 Z488 76),Z4136,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1571,(R (R Z2567 u52 52) u58 58),Z3577⟩,⟨(R u32 Z791 32),(R u37 Z1875 37),Z2797,Z3786⟩,⟨(R (R Z1015 u28 28) u52 52),Z2053,(R u121 Z3028 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3986,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z300,Z4063,Z300,Z300⟩,Z1355,Z2387,Z3393⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4156 u60 60),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u101 (R u65 Z1703 65) 101),Z2641,Z3661⟩,⟨(R u85 (R u65 Z875 65) 85),(R u110 (R u101 Z1936 101) 110),Z2849,Z3831⟩⟩,⟨⟨⟨Z61,Z4009,Z61,Z61⟩,Z1154,Z2220,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z380,(R Z4097 u60 60),Z380,Z380⟩,(R u30 (R u21 Z1449 21) 30),Z2420,Z3491⟩,⟨(R u76 Z613 76),(R Z1760 u100 100),(R Z2697 u100 100),Z3719⟩,⟨Z928,(R u101 Z1985 101),Z2902,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1197 32),(R u110 (R u101 Z2304 101) 110),Z3296⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 (R u30 Z1515 30) 32),(R u110 Z2472 110),Z3522⟩,⟨(R Z718 u94 94),(R Z1813 u100 100),Z2770,Z3764⟩,⟨Z972,(R u36 Z2023 36),(R u121 Z2936 121),Z3904⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4045,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1235,(R u110 Z2369 110),Z3323⟩,⟨⟨(R u76 Z496 76),Z4140,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u79 Z1596 79),(R Z2588 u122 122),Z3613⟩,⟨(R u79 (R u76 Z804 76) 79),(R u101 Z1890 101),Z2806,Z3792⟩,⟨(R u92 Z1033 92),(R u57 Z2067 57),(R u121 Z3039 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1108 85),Z2188,Z3158⟩,⟨⟨(R u79 Z334 79),Z4083,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1365 u28 28) u59 59),Z2399,Z3415⟩,⟨⟨Z554,Z4160,Z554,Z554⟩,(R u36 Z1724 36),Z2645,Z3668⟩,⟨Z897,(R u110 (R u101 Z1940 101) 110),Z2855,Z3837⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4013,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u76 Z2253 76),Z3245⟩,⟨⟨Z403,Z4101,Z403,Z403⟩,(R u85 Z1490 85),(R u79 Z2426 79),Z3501⟩,⟨(R u79 Z647 79),(R u36 Z1771 36),(R u37 (R u21 Z2719 21) 37),Z3733⟩,⟨Z936,(R u101 Z1995 101),Z2908,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4031 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1202 32),(R u101 Z2317 101),Z3304⟩,⟨⟨Z469,Z4128,Z469,Z469⟩,(R u30 Z1525 30),Z2511,Z3563⟩,⟨(R u79 Z767 79),(R u36 Z1825 36),Z2777,Z3774⟩,⟨Z985,(R u36 Z2029 36),(R u121 Z2940 121),Z3910⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4049,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1268 121),(R u110 Z2373 110),Z3328⟩,⟨⟨(R u76 Z500 76),Z4144,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1601 u96 96),(R Z2593 u122 122),Z3617⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1898 101),Z2814,Z3816⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),(R u92 Z3096 92),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3999,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R (R Z2195 u44 44) u59 59),(R u110 Z3198 110)⟩,⟨⟨(R u79 Z344 79),Z4087,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1393,Z2411,Z3428⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4164,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u36 Z1728 36),Z2677,Z3707⟩,⟨Z903,(R u37 Z1960 37),Z2875,Z3861⟩⟩,⟨⟨⟨Z87,Z4017,Z87,Z87⟩,(R u85 Z1170 85),Z2261,Z3260⟩,⟨⟨(R u1 Z408 1),Z4116,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 (R u30 Z1503 30) 32),Z2435,Z3509⟩,⟨(R u79 Z656 79),Z1782,(R u101 (R u85 Z2745 85) 101),Z3752⟩,⟨Z945,(R u101 Z1999 101),(R u57 Z2923 57),Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1220,(R u110 Z2358 110),(R Z3315 u96 96)⟩,⟨⟨(R Z480 u12 12),Z4132,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u32 Z1558 32),Z2560,Z3570⟩,⟨(R u79 Z774 79),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2792,Z3780⟩,⟨(R Z1010 u28 28),Z2046,(R u121 Z2944 121),Z3916⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4055,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1288,(R u110 Z2377 110),Z3338⟩,⟨⟨Z528,Z4148,Z528,Z528⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2616 u52 52) u59 59),Z3649⟩,⟨(R u76 Z821 76),(R u37 Z1908 37),Z2829,Z3823⟩,⟨(R u85 Z1066 85),(R u121 Z2102 121),Z3105,(R Z3958 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3983,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u30 (R u21 Z1078 21) 30),(R (R Z2139 u44 44) u46 46),Z3129⟩,⟨⟨Z290,Z4060,Z290,Z290⟩,(R (R Z1339 u94 94) u122 122),Z2382,Z3378⟩,⟨⟨(R u76 Z542 76),Z4153,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u37 (R u1 Z1678 1) 37),Z2630,Z3656⟩,⟨(R u85 (R u65 Z862 65) 85),(R u110 (R u101 Z1933 101) 110),Z2839,Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4004,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1142 21),Z2217,Z3231⟩,⟨⟨Z376,Z4092,Z376,Z376⟩,(R u92 (R u76 Z1436 76) 92),Z2416,Z3470⟩,⟨(R u92 (R u76 Z608 76) 92),Z1757,Z2688,Z3715⟩,⟨Z924,(R u37 Z1972 37),(R (R Z2885 u52 52) u64 64),Z3871⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4024,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1191 32),Z2276,Z3292⟩,⟨⟨(R u65 Z443 65),(R Z4121 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 (R u30 Z1512 30) 32),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3517⟩,⟨(R u30 Z683 30),Z1810,Z2766,Z3761⟩,⟨Z962,(R u36 Z2017 36),(R u57 Z2928 57),Z3900⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4042,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1230 u96 96),(R u110 Z2366 110),Z3320⟩,⟨⟨(R u76 Z489 76),Z4137,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u79 Z1591 79),Z2570,Z3578⟩,⟨(R u32 Z793 32),(R u37 Z1879 37),Z2798,Z3787⟩,⟨(R u92 Z1020 92),Z2057,(R u121 Z3036 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u30 (R u21 Z1085 21) 30),(R u110 Z2148 110),(R u121 Z3143 121)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4064,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1358,Z2388,Z3397⟩,⟨⟨(R u76 Z547 76),(R Z4157 u60 60),(R u76 Z547 76),(R u76 Z547 76)⟩,(R u101 (R u65 Z1704 65) 101),Z2642,Z3663⟩,⟨Z883,(R u101 Z1937 101),Z2850,Z3832⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),Z2221,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z400,(R Z4098 u60 60),Z400,Z400⟩,(R u30 (R u21 Z1456 21) 30),(R u79 Z2421 79),Z3495⟩,⟨Z625,(R Z1761 u100 100),(R Z2698 u100 100),Z3721⟩,⟨Z929,(R u101 Z1986 101),Z2903,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1199 32),(R u110 (R u101 Z2310 101) 110),Z3298⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,(R u32 (R u30 Z1516 30) 32),Z2486,Z3524⟩,⟨(R u79 Z756 79),(R Z1814 u100 100),Z2771,Z3767⟩,⟨Z981,Z2025,(R u121 Z2937 121),Z3907⟩⟩,⟨⟨⟨Z173,Z4046,Z173,Z173⟩,(R u57 Z1239 57),(R u110 Z2370 110),Z3325⟩,⟨⟨(R u76 Z497 76),Z4141,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1597,(R Z2589 u122 122),Z3614⟩,⟨(R u79 Z805 79),(R u101 Z1891 101),Z2811,Z3810⟩,⟨(R u92 Z1035 92),(R u57 Z2070 57),(R u121 Z3040 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1109 85),(R (R Z2191 u44 44) u59 59),(R u30 Z3167 30)⟩,⟨⟨(R u79 Z335 79),Z4084,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1366 u28 28) u59 59),(R Z2406 u15 15),Z3422⟩,⟨⟨(R u79 Z556 79),Z4161,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u36 Z1725 36),Z2646,Z3670⟩,⟨Z898,(R u101 Z1941 101),Z2856,Z3839⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4014,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),Z2255,Z3257⟩,⟨⟨Z404,Z4102,Z404,Z404⟩,(R u85 Z1493 85),(R u79 Z2427 79),Z3505⟩,⟨(R u79 Z648 79),(R u36 Z1773 36),(R u37 (R u21 Z2720 21) 37),Z3735⟩,⟨Z941,(R u101 Z1996 101),Z2909,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,(R u101 Z2320 101),Z3307⟩,⟨⟨Z477,Z4129,Z477,Z477⟩,Z1553,(R u121 Z2516 121),Z3564⟩,⟨(R u79 Z771 79),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2778,Z3775⟩,⟨Z989,(R u36 Z2030 36),(R u121 Z2941 121),Z3911⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4051,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1271 121),(R u110 Z2374 110),Z3331⟩,⟨⟨(R u76 Z501 76),(R Z4145 u60 60),(R u76 Z501 76),(R u76 Z501 76)⟩,(R u32 (R u30 Z1608 30) 32),Z2594,Z3618⟩,⟨(R u76 Z814 76),(R u101 (R Z1904 u69 69) 101),Z2815,Z3817⟩,⟨(R u85 Z1062 85),(R u121 Z2093 121),(R u92 Z3097 92),Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4000,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),Z2201,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u79 Z346 79),Z4088,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u92 (R u76 Z1423 76) 92),(R u79 Z2412 79),Z3430⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4165 u60 60),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1729,Z2678,Z3708⟩,⟨Z904,(R u37 Z1961 37),(R (R Z2880 u52 52) u64 64),Z3866⟩⟩,⟨⟨⟨Z88,Z4018,Z88,Z88⟩,(R u85 Z1171 85),(R u76 Z2262 76),Z3261⟩,⟨⟨(R u1 Z411 1),Z4117,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 (R u30 Z1504 30) 32),Z2444,Z3510⟩,⟨(R u79 Z660 79),Z1785,(R u101 (R u85 Z2746 85) 101),Z3756⟩,⟨Z946,(R u101 Z2000 101),(R u57 Z2924 57),Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4037,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,(R u110 Z2359 110),(R Z3316 u96 96)⟩,⟨⟨(R Z481 u12 12),Z4133,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u32 Z1560 32),(R (R Z2562 u52 52) u58 58),Z3572⟩,⟨(R u79 Z775 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2793,Z3782⟩,⟨(R (R Z1011 u28 28) u52 52),Z2047,(R (R u121 Z2945 121) u122 122),Z3917⟩⟩,⟨⟨⟨Z284,Z4056,Z284,Z284⟩,(R u30 Z1294 30),(R u110 Z2378 110),Z3339⟩,⟨⟨Z532,Z4149,Z532,Z532⟩,Z1659,(R (R Z2618 u52 52) u59 59),Z3651⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),Z2830,Z3824⟩,⟨(R u85 Z1068 85),(R u121 Z2106 121),(R u57 Z3106 57),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3984,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1080 21),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u121 Z3132 121)⟩,⟨⟨Z293,Z4061,Z293,Z293⟩,Z1341,Z2383,Z3384⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4154,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u101 (R u65 Z1692 65) 101),Z2636,Z3658⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),Z2840,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1143 21),Z2218,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z378,Z4095,Z378,Z378⟩,(R u92 (R u76 Z1440 76) 92),(R u79 Z2417 79),Z3475⟩,⟨(R u92 (R u76 Z610 76) 92),Z1758,Z2691,Z3716⟩,⟨Z926,(R u37 Z1974 37),Z2887,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1193 32),(R u37 Z2290 37),Z3293⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 (R u30 Z1513 30) 32),(R u110 Z2462 110),Z3519⟩,⟨(R u30 Z688 30),Z1811,Z2767,Z3762⟩,⟨Z969,Z2019,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3901⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4043,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1233 u96 96),(R u110 Z2367 110),Z3321⟩,⟨⟨Z491,(R Z4138 u60 60),Z491,Z491⟩,Z1592,Z2583,Z3579⟩,⟨(R u32 Z797 32),(R u37 (R Z1888 u5 5) 37),Z2802,Z3789⟩,⟨Z1021,(R Z2058 u100 100),(R u121 Z3037 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3991,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1103 85),(R Z2167 u122 122),(R u121 Z3144 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4081,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1363 u28 28) u59 59),Z2390,Z3399⟩,⟨⟨(R u76 Z548 76),Z4158,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1712,Z2643,Z3665⟩,⟨Z894,(R u101 Z1938 101),Z2851,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4011 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),Z2222,(R Z3237 u59 59)⟩,⟨⟨Z401,Z4099,Z401,Z401⟩,(R u21 Z1462 21),(R u79 Z2424 79),Z3496⟩,⟨(R (R Z639 u5 5) u15 15),Z1765,(R u37 (R u21 Z2710 21) 37),Z3722⟩,⟨Z930,(R u101 Z1987 101),Z2906,Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4029,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1200 32),(R u110 (R u101 Z2311 101) 110),Z3301⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,(R u30 Z1518 30),Z2488,Z3525⟩,⟨(R u79 Z761 79),(R u36 Z1819 36),Z2775,Z3769⟩,⟨Z983,Z2027,(R u121 Z2938 121),Z3908⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4047 u60 60),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1248 57),(R u110 Z2371 110),Z3326⟩,⟨⟨(R u76 Z498 76),Z4142,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u79 Z1598 79),(R Z2591 u122 122),Z3615⟩,⟨(R u79 Z807 79),(R u101 Z1894 101),Z2812,Z3811⟩,⟨(R u21 Z1044 21),(R u57 Z2074 57),(R u121 Z3041 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),(R (R Z2193 u44 44) u59 59),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z336,Z4085,Z336,Z336⟩,(R Z1367 u59 59),(R Z2408 u15 15),Z3424⟩,⟨⟨(R u79 Z557 79),(R Z4162 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u36 Z1726 36),Z2674,Z3672⟩,⟨Z899,Z1958,Z2859,Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4015,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),(R u76 Z2256 76),Z3258⟩,⟨⟨Z405,Z4114,Z405,Z405⟩,(R Z1496 u94 94),(R u79 Z2428 79),Z3506⟩,⟨Z650,(R u36 Z1774 36),(R u101 (R u85 Z2736 85) 101),Z3737⟩,⟨Z943,(R u101 Z1997 101),Z2910,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4033,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,(R u101 Z2322 101),(R Z3313 u96 96)⟩,⟨⟨Z478,(R Z4130 u60 60),Z478,Z478⟩,(R u32 Z1554 32),Z2541,Z3568⟩,⟨(R u79 Z772 79),(R (R u36 Z1840 36) u44 44),Z2790,Z3776⟩,⟨Z990,Z2031,(R u121 Z2942 121),Z3914⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4052,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u121 Z1280 121),(R u110 Z2375 110),Z3333⟩,⟨⟨Z503,Z4146,Z503,Z503⟩,(R u32 (R u30 Z1609 30) 32),Z2613,Z3619⟩,⟨(R u76 Z816 76),Z1905,Z2823,Z3820⟩,⟨(R u85 Z1064 85),(R u121 Z2096 121),(R u92 Z3098 92),Z3955⟩⟩⟩,⟨⟨⟨⟨Z35,Z4001,Z35,Z35⟩,(R u21 Z1131 21),Z2207,Z3211⟩,⟨⟨(R Z349 u69 69),Z4089,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 (R u76 Z1428 76) 92),Z2413,Z3441⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R Z4166 u60 60),(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,Z1732,Z2682,Z3710⟩,⟨Z906,(R u37 Z1969 37),(R (R Z2881 u52 52) u64 64),Z3867⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4020,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1182,(R u76 Z2265 76),Z3262⟩,⟨⟨(R u1 Z415 1),Z4118,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u30 Z1507 30),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3512⟩,⟨(R Z669 u69 69),Z1791,Z2753,Z3758⟩,⟨Z954,Z2009,(R u57 Z2925 57),Z3885⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,Z1224,(R u110 Z2361 110),Z3317⟩,⟨⟨(R Z482 u12 12),Z4134,(R Z482 u12 12),(R Z482 u12 12)⟩,(R u32 Z1562 32),(R (R Z2563 u52 52) u58 58),Z3574⟩,⟨(R u79 Z776 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2794,Z3783⟩,⟨(R (R Z1013 u28 28) u52 52),Z2051,(R u121 Z3026 121),Z3941⟩⟩,⟨⟨⟨Z285,Z4057,Z285,Z285⟩,(R u30 Z1305 30),(R u110 Z2379 110),Z3341⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4150,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2619 u52 52) u59 59),Z3652⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1915 37),Z2832,Z3825⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2112,(R u57 Z3111 57),Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
